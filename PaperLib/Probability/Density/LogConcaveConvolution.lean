module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Statistics.Survival.DispersiveConv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.LogConcave

import PaperLib.Probability.Density.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Log-Concave Probability Densities, Convolutions, and Efron's Theorem

Analytic, tail, unimodality, and $L^1$-variation theory for 1D log-concave densities
(`ProbabilityTheory.IsLogConcavePDF`), convolution (`ProbabilityTheory.pdfConv`) and scaling
(`ProbabilityTheory.scaledPDF`), and Efron's theorem
(`ProbabilityTheory.deriv_pos_condMeanConvPDF`, `ProbabilityTheory.deriv_lt_one_condMeanConvPDF`,
`ProbabilityTheory.condExp_add_ae_eq_condMeanConvPDF`).

## References

* Martin Herdegen, Johannes Muhle-Karbe, Florian Stebegg, *Liquidity Provision with Adverse
  Selection and Inventory Costs*, arXiv:2107.12094 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Basic Analytic and Tail Properties of 1D Log-Concave PDFs -/

private theorem convexOn_neg_log_on_set {g : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hg_pos : ∀ x ∈ S, 0 < g x) (hg_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (g x))) :
    ConvexOn ℝ S (fun x ↦ -Real.log (g x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | _; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | _; · simp [show a = 1 by linarith]
  have hx₀ := hg_pos x hx; have hy₀ := hg_pos y hy
  have hle := hg_lc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  rw [ENNReal.ofReal_rpow_of_pos hx₀, ENNReal.ofReal_rpow_of_pos hy₀, ← ENNReal.ofReal_mul
    (by positivity), ENNReal.ofReal_le_ofReal_iff (hg_pos _ (hS hx hy ha hb hab)).le] at hle
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx₀, Real.log_rpow hy₀] at hlog
  simp only [smul_eq_mul] at hlog ⊢; linarith

private theorem finite_closure_sdiff_interior_convex {S : Set ℝ} (hS : Convex ℝ S) :
    (closure S \ interior S).Finite := by
  by_cases hsub : (closure S \ interior S).Subsingleton; · exact hsub.finite
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsub
  have hmid : ∀ {u v w : ℝ}, u ∈ closure S → w ∈ closure S → u < v → v < w →
      v ∈ interior S := fun {u v w} hu hw huv hvw ↦ by
    obtain ⟨u', hu', hu''⟩ := mem_closure_iff_nhds.mp hu (Set.Iio v) (isOpen_Iio.mem_nhds huv)
    obtain ⟨w', hw', hw''⟩ := mem_closure_iff_nhds.mp hw (Set.Ioi v) (isOpen_Ioi.mem_nhds hvw)
    exact mem_interior.mpr ⟨Set.Ioo u' w',
      Set.Ioo_subset_Icc_self.trans (hS.ordConnected.out hu'' hw''), isOpen_Ioo, ⟨hu', hw'⟩⟩
  set a := min x y; set b := max x y
  have ha : a ∈ closure S \ interior S := by rcases min_cases x y with h | h <;> simpa [a, h.1]
  have hb : b ∈ closure S \ interior S := by rcases max_cases x y with h | h <;> simpa [b, h.1]
  refine ({a, b} : Set ℝ).toFinite.subset fun c hc ↦ ?_
  by_contra hc'; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc'
  exact (lt_or_gt_of_ne hc'.1).elim (fun hca ↦ ha.2 (hmid hc.1 hb.1 hca (min_lt_max.mpr hxy)))
    (fun hac ↦ (lt_or_gt_of_ne hc'.2).elim (fun hcb ↦ hc.2 (hmid ha.1 hb.1 hac hcb))
      (fun hbc ↦ hb.2 (hmid ha.1 hc.1 (min_lt_max.mpr hxy) hbc)))

/-- Every `IsLogConcavePDF` is Borel measurable on `ℝ`. -/
theorem IsLogConcavePDF.measurable {f : ℝ → ℝ} (hf : IsLogConcavePDF f) : Measurable f := by
  set S : Set ℝ := {x : ℝ | 0 < f x}
  have hS_conv : Convex ℝ S := (by ext x; simp [ENNReal.ofReal_eq_zero, S] :
    Function.support (fun x ↦ ENNReal.ofReal (f x)) = S) ▸ hf.logConcave.convex_support
  have hφ_cont : ContinuousOn (fun x ↦ -Real.log (f x)) (interior S) := by
    simpa [isOpen_interior.interior_eq] using ((convexOn_neg_log_on_set hS_conv (fun _ hx ↦ hx)
      hf.logConcave).subset interior_subset hS_conv.interior).continuousOn_interior
  have hU_cont : ContinuousOn f (interior S) := (Real.continuous_exp.comp_continuousOn
    hφ_cont.neg).congr fun x hx ↦ by simp [Real.exp_log (interior_subset hx)]
  have h0 : ∀ y ∈ (closure S)ᶜ, f y = 0 :=
    fun y hy ↦ le_antisymm (not_lt.mp fun hpos ↦ hy (subset_closure hpos)) (hf.nonneg y)
  have hcont : ContinuousOn f (interior S ∪ (closure S)ᶜ) := fun x hx ↦
    (hx.elim (fun h ↦ hU_cont.continuousAt (isOpen_interior.mem_nhds h)) fun h ↦
      (continuousWithinAt_const.congr h0 (h0 x h)).continuousAt
        (isClosed_closure.isOpen_compl.mem_nhds h)).continuousWithinAt
  exact hcont.measurable_of_countable_compl ((by ext x; simp only [Set.mem_compl_iff,
    Set.mem_union, not_or, not_not, Set.mem_sdiff, and_comm] : (interior S ∪ (closure S)ᶜ)ᶜ =
    closure S \ interior S) ▸ (finite_closure_sdiff_interior_convex hS_conv).countable)

/-- Weighting Lebesgue measure by an `IsLogConcavePDF` yields an `IsLogConcaveMeasure`. -/
theorem IsLogConcavePDF.isLogConcaveMeasure {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    IsLogConcaveMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨hf.isProbabilityMeasure_withDensity, _, hf.measurable.ennreal_ofReal, hf.logConcave, rfl⟩

private theorem isLogConcavePDF_neg {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    IsLogConcavePDF (fun x ↦ f (-x)) :=
  isLogConcavePDF_iff.mpr ⟨fun _ ↦ hf.nonneg _,
    by simpa only [div_neg, div_one] using hf.integrable.comp_div (by norm_num : (-1 : ℝ) ≠ 0),
    by simpa only [div_neg, div_one, abs_neg, abs_one, smul_eq_mul, one_mul] using
      (Measure.integral_comp_div f (-1)).trans (by simp [hf.integral_eq_one]),
    hf.logConcave.comp_affineMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap⟩

open scoped Pointwise in
private theorem integral_Ioi_eq_integral_Iic_neg (f : ℝ → ℝ) (x : ℝ) :
    ∫ y in Set.Ioi x, f y = ∫ y in Set.Iic (-x), f (-y) := by
  have hsmul := Measure.setIntegral_comp_smul volume f (Set.Iio (-x)) (R := -1) (by norm_num)
  simp only [neg_one_smul, Module.finrank_self, pow_one, inv_neg, inv_one, abs_neg, abs_one,
    one_smul, show (-1 : ℝ) • Set.Iio (-x) = Set.Ioi x by ext y; simp] at hsmul
  rw [← hsmul, restrict_Iio_eq_restrict_Iic]

/-- The CDF `x ↦ ∫ y in Iic x, f y` of an `IsLogConcavePDF` is `TauCeti.LogConcave`. -/
theorem IsLogConcavePDF.logConcave_cdf {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (∫ y in Set.Iic x, f y)) := by
  rw [show (fun x ↦ ENNReal.ofReal (∫ y in Set.Iic x, f y)) =
      fun x ↦ ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (f (x - u)) from funext fun x ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
      ← lintegral_indicator measurableSet_Iic, ← lintegral_sub_left_eq_self
        (fun y ↦ (Set.Iic x).indicator (fun z ↦ ENNReal.ofReal (f z)) y) x,
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun u ↦ (le_or_gt 0 u).elim
      (fun hu ↦ by simp [Set.indicator_of_mem, sub_le_self x hu, hu])
      fun hu ↦ by simp [Set.indicator_of_notMem, show ¬x - u ≤ x by linarith, hu.not_ge]]
  exact (hf.logConcave.comp_affineMap
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap).setLIntegral_prod_right
    (fun _ hθ₀ hθ₁ ↦ TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁)
    (hf.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    measurableSet_Ici (convex_Ici 0)

/-- The survival function `x ↦ ∫ y in Ioi x, f y` of an `IsLogConcavePDF` is log-concave. -/
theorem IsLogConcavePDF.logConcave_survival {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (∫ y in Set.Ioi x, f y)) := by
  rw [show (fun x ↦ ENNReal.ofReal (∫ y in Set.Ioi x, f y)) =
      (fun x ↦ ENNReal.ofReal (∫ y in Set.Iic x, f (-y))) ∘
        (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
    from funext fun x ↦ by simp only [Function.comp_apply, LinearMap.coe_toAffineMap,
      LinearMap.neg_apply, LinearMap.id_apply, integral_Ioi_eq_integral_Iic_neg]]
  exact (isLogConcavePDF_neg hf).logConcave_cdf.comp_affineMap _

/-- Every `IsLogConcavePDF` satisfies global exponential decay `f x ≤ C * Real.exp (-ε * |x|)`. -/
theorem IsLogConcavePDF.exists_exp_decay_abs {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ C > 0, ∃ ε > 0, ∀ x : ℝ, f x ≤ C * Real.exp (-ε * |x|) := by
  obtain ⟨x₀, A, B, hA, hB, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density
    hf.isProbabilityMeasure_withDensity hf.logConcave rfl
  refine ⟨A * Real.exp (B * |x₀|), mul_pos hA (Real.exp_pos _), B, hB, fun x ↦ ?_⟩
  have hx := hbound x
  rw [ENNReal.ofReal_le_ofReal_iff (mul_pos hA (Real.exp_pos _)).le, Real.norm_eq_abs] at hx
  refine hx.trans ?_; rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [abs_sub_abs_le_abs_sub x x₀])) hA.le

private theorem tendsto_zero_atBot_of_decay {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto f atBot (𝓝 0) :=
  let ⟨C, _, ε, hε, hdec⟩ := hf.exists_exp_decay_abs
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).const_mul C)
    (Filter.Eventually.of_forall hf.nonneg) ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦
      (hdec x).trans_eq (by rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]))

private theorem tendsto_zero_atTop_of_decay {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto f atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_zero_atBot_of_decay (isLogConcavePDF_neg hf)).comp tendsto_neg_atTop_atBot

/-- Every `IsLogConcavePDF` is globally bounded above. -/
theorem IsLogConcavePDF.bddAbove {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    BddAbove (Set.range f) :=
  let ⟨C, hC, _, hε, hdec⟩ := hf.exists_exp_decay_abs
  ⟨C, Set.forall_mem_range.mpr fun x ↦ (hdec x).trans
    (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))⟩

/-- For every `IsLogConcavePDF f`, `x ↦ |x| * f x` is globally bounded above. -/
theorem IsLogConcavePDF.bddAbove_abs_mul {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ M : ℝ, ∀ x : ℝ, |x| * f x ≤ M := by
  obtain ⟨C, hC, ε, hε, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨C / ε, fun x ↦ ?_⟩
  have h2 : |x| * Real.exp (-ε * |x|) ≤ ε⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact (le_inv_mul_iff₀ hε).mpr (by linarith [Real.add_one_le_exp (ε * |x|)])
  nlinarith [hdec x, abs_nonneg x, h2, hC, div_eq_mul_inv C ε]

/-- Every polynomial moment `x ↦ x ^ p * f x` of an `IsLogConcavePDF` is Lebesgue integrable. -/
theorem IsLogConcavePDF.integrable_pow_mul {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * f x) volume := by
  obtain ⟨C, hC, ε, hε, hdec⟩ := hf.exists_exp_decay_abs
  refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos hε)).const_mul (C *
    ((p.factorial : ℝ) / (ε / 2) ^ p))).mono' ((measurable_id.pow_const p).mul
    hf.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf.nonneg x)]
  have hexp_pow : |x| ^ p * Real.exp (-(ε / 2 * |x|)) ≤ (p.factorial : ℝ) / (ε / 2) ^ p := by
    have h1 := Real.pow_div_factorial_le_exp (ε / 2 * |x|) (by positivity) p
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at h1
    rw [le_div_iff₀ (pow_pos (half_pos hε) p), Real.exp_neg, ← div_eq_mul_inv,
      div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]; linarith
  refine (mul_le_mul_of_nonneg_left (hdec x) (pow_nonneg (abs_nonneg x) p)).trans ?_
  rw [show Real.exp (-ε * |x|) = Real.exp (-(ε / 2 * |x|)) * Real.exp (-(ε / 2 * |x|)) by
    rw [← Real.exp_add]; congr 1; ring]
  nlinarith [mul_le_mul_of_nonneg_left hexp_pow hC.le, Real.exp_nonneg (-(ε / 2 * |x|))]

/-- Left-tail exponential decay for the CDF of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.cdf_le_exp_decay {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ C > 0, ∃ ε > 0, ∀ x : ℝ, ∫ y in Set.Iic x, f y ≤ C * Real.exp (ε * x) := by
  obtain ⟨C₀, _, ε, hε, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨max (C₀ / ε) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ε, hε, fun x ↦ ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · have hmono := setIntegral_mono_on hf.integrable.integrableOn
      ((TauCeti.integrableOn_exp_mul_Iic_iff.mpr hε).const_mul C₀) measurableSet_Iic
      fun y hy ↦ (hdec y).trans_eq (by rw [abs_of_nonpos (hy.trans hx)]; ring_nf)
    have htend : Tendsto (fun t ↦ (C₀ / ε) * Real.exp (ε * t)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).const_mul _
    have hcalc : ∫ y in Set.Iic x, C₀ * Real.exp (ε * y) = (C₀ / ε) * Real.exp (ε * x) := by
      simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦
        (((hasDerivAt_id' y).const_mul ε).exp.const_mul (C₀ / ε)).congr_deriv (by field_simp))
        ((TauCeti.integrableOn_exp_mul_Iic_iff.mpr hε).const_mul C₀) htend
    exact (hmono.trans_eq hcalc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_nonneg _))
  · exact ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
      hf.integral_eq_one).trans ((one_mul 1).symm.trans_le (mul_le_mul (le_max_right _ _)
        (Real.one_le_exp (mul_nonneg hε.le hx.le)) zero_le_one (by positivity)))

/-- Right-tail exponential decay for the survival function of an `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.survival_le_exp_decay {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ C > 0, ∃ ε > 0, ∀ x : ℝ, ∫ y in Set.Ioi x, f y ≤ C * Real.exp (-ε * x) :=
  let ⟨C, hC, ε, hε, hdec⟩ := (isLogConcavePDF_neg hf).cdf_le_exp_decay
  ⟨C, hC, ε, hε, fun x ↦ by
    simpa only [integral_Ioi_eq_integral_Iic_neg, mul_neg, neg_mul] using hdec (-x)⟩

/-- CDF and survival function sum to `1`. -/
theorem IsLogConcavePDF.cdf_add_survival_eq_one {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (x : ℝ) :
    (∫ y in Set.Iic x, f y) + (∫ y in Set.Ioi x, f y) = 1 := by
  have h := integral_add_compl (measurableSet_Iic (a := x)) hf.integrable
  rwa [Set.compl_Iic, hf.integral_eq_one] at h

/-- The CDF of an `IsLogConcavePDF` tends to `0` as `x → -∞`. -/
theorem IsLogConcavePDF.tendsto_cdf_atBot {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto (fun x ↦ ∫ y in Set.Iic x, f y) atBot (𝓝 0) :=
  let ⟨C, _, ε, hε, hdec⟩ := hf.cdf_le_exp_decay
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).const_mul C)
    (fun _ ↦ setIntegral_nonneg measurableSet_Iic fun _ _ ↦ hf.nonneg _) hdec

/-- The survival function of an `IsLogConcavePDF` tends to `0` as `x → +∞`. -/
theorem IsLogConcavePDF.tendsto_survival_atTop {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto (fun x ↦ ∫ y in Set.Ioi x, f y) atTop (𝓝 0) := by
  simpa only [Function.comp_def, integral_Ioi_eq_integral_Iic_neg, neg_neg] using
    (isLogConcavePDF_neg hf).tendsto_cdf_atBot.comp tendsto_neg_atTop_atBot

/-- The CDF of an `IsLogConcavePDF` tends to `1` as `x → +∞`. -/
theorem IsLogConcavePDF.tendsto_cdf_atTop {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto (fun x ↦ ∫ y in Set.Iic x, f y) atTop (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds.sub hf.tendsto_survival_atTop).congr
    fun x ↦ by linarith [hf.cdf_add_survival_eq_one x]

/-- The survival function of an `IsLogConcavePDF` tends to `1` as `x → -∞`. -/
theorem IsLogConcavePDF.tendsto_survival_atBot {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Tendsto (fun x ↦ ∫ y in Set.Ioi x, f y) atBot (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds.sub hf.tendsto_cdf_atBot).congr
    fun x ↦ by linarith [hf.cdf_add_survival_eq_one x]

/-- For a strictly positive `IsLogConcavePDF`, `Real.log ∘ f` is globally concave on `ℝ`. -/
theorem IsLogConcavePDF.concaveOn_log {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : ConcaveOn ℝ Set.univ (Real.log ∘ f) :=
  neg_convexOn_iff.mp (convexOn_neg_log_on_set convex_univ (fun x _ ↦ hpos x) hf.logConcave)

/-- Every strictly positive `IsLogConcavePDF` is continuous on `ℝ`. -/
theorem IsLogConcavePDF.continuous {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Continuous f := by
  have hlog : Continuous (Real.log ∘ f) := by simpa [interior_univ, continuousOn_univ] using
    ((hf.concaveOn_log hpos).neg).continuousOn_interior
  exact (Real.continuous_exp.comp hlog).congr fun x ↦ Real.exp_log (hpos x)

private theorem setIntegral_Ioc_pos_of_continuous_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ x, 0 < g x) (hg_int : Integrable g volume) {a b : ℝ} (hab : a < b) :
    0 < ∫ y in Set.Ioc a b, g y := by
  obtain ⟨m, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab.le) hg_cont.continuousOn
  exact (show 0 < ∫ _ in Set.Ioc a b, g m by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
    exact mul_pos (sub_pos.mpr hab) (hg_pos m)).trans_le (setIntegral_mono_on
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hg_int.integrableOn measurableSet_Ioc
    fun y hy ↦ hmin (Set.Ioc_subset_Icc_self hy))

/-- For a strictly positive `IsLogConcavePDF`, the CDF is everywhere strictly positive. -/
theorem IsLogConcavePDF.cdf_pos {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) : 0 < ∫ y in Set.Iic x, f y :=
  (setIntegral_Ioc_pos_of_continuous_pos (hf.continuous hpos) hpos hf.integrable
    (sub_one_lt x)).trans_le (setIntegral_mono_set hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg) (Filter.Eventually.of_forall Set.Ioc_subset_Iic_self))

/-- For a strictly positive `IsLogConcavePDF`, the survival function is everywhere positive. -/
theorem IsLogConcavePDF.survival_pos {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) : 0 < ∫ y in Set.Ioi x, f y := by
  simpa only [integral_Ioi_eq_integral_Iic_neg] using
    (isLogConcavePDF_neg hf).cdf_pos (fun y ↦ hpos (-y)) (-x)

/-- For a strictly positive `IsLogConcavePDF`, the CDF is strictly less than `1`. -/
theorem IsLogConcavePDF.cdf_lt_one {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) : ∫ y in Set.Iic x, f y < 1 := by
  linarith [hf.cdf_add_survival_eq_one x, hf.survival_pos hpos x]

/-- For a strictly positive `IsLogConcavePDF`, the survival function is strictly less than `1`. -/
theorem IsLogConcavePDF.survival_lt_one {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) : ∫ y in Set.Ioi x, f y < 1 := by
  linarith [hf.cdf_add_survival_eq_one x, hf.cdf_pos hpos x]

/-- The CDF of a strictly positive `IsLogConcavePDF` has derivative `f x`. -/
theorem IsLogConcavePDF.hasDerivAt_cdf {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) : HasDerivAt (fun t ↦ ∫ y in Set.Iic t, f y) (f x) x := by
  have hi (s : Set ℝ) : IntegrableOn f s volume := hf.integrable.integrableOn
  rw [show (fun t ↦ ∫ y in Set.Iic t, f y) = fun t ↦ (∫ y in Set.Iic (0 : ℝ), f y) +
      ∫ y in (0 : ℝ)..t, f y from funext fun t ↦ (le_total 0 t).elim
    (fun ht ↦ by rw [← Set.Iic_union_Ioc_eq_Iic ht, setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hi _) (hi _),
      intervalIntegral.integral_of_le ht])
    (fun ht ↦ by
      have h0 := setIntegral_union (Set.Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
        measurableSet_Ioc (hi _) (hi _)
      rw [Set.Iic_union_Ioc_eq_Iic ht] at h0
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith)]
  exact (intervalIntegral.integral_hasDerivAt_right ((hf.continuous hpos).intervalIntegrable 0 x)
    ((hf.continuous hpos).stronglyMeasurableAtFilter volume (𝓝 x))
    (hf.continuous hpos).continuousAt).const_add _

/-- The survival function of a strictly positive `IsLogConcavePDF` has derivative `-f x`. -/
theorem IsLogConcavePDF.hasDerivAt_survival {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) : HasDerivAt (fun t ↦ ∫ y in Set.Ioi t, f y) (-f x) x := by
  rw [show (fun t ↦ ∫ y in Set.Ioi t, f y) = fun t ↦ 1 - ∫ y in Set.Iic t, f y from
    funext fun t ↦ eq_sub_of_add_eq' (hf.cdf_add_survival_eq_one t)]
  exact ((hf.hasDerivAt_cdf hpos x).const_sub 1).congr_deriv (by ring)

/-- Reverse hazard rate `x ↦ f x / F x` is antitone for a strictly positive `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.antitone_div_cdf {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Antitone (fun x ↦ f x / ∫ y in Set.Iic x, f y) := fun a b hab ↦ by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ -Real.log (∫ y in Set.Iic t, f y))
      (-(f x / ∫ y in Set.Iic x, f y)) x :=
    fun x ↦ ((hf.hasDerivAt_cdf hpos x).log (hf.cdf_pos hpos x).ne').fun_neg
  simpa only [(hd a).deriv, (hd b).deriv, neg_le_neg_iff] using
    (convexOn_neg_log_on_set convex_univ (fun x _ ↦ hf.cdf_pos hpos x)
      hf.logConcave_cdf).monotoneOn_deriv (fun x _ ↦ (hd x).differentiableAt) trivial trivial hab

/-- Reciprocal reverse hazard rate `x ↦ F x / f x` is monotone. -/
theorem IsLogConcavePDF.monotone_cdf_div {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Monotone (fun x ↦ (∫ y in Set.Iic x, f y) / f x) := fun a b hab ↦ by
  simpa only [inv_div] using (inv_le_inv₀ (div_pos (hpos a) (hf.cdf_pos hpos a))
    (div_pos (hpos b) (hf.cdf_pos hpos b))).mpr (hf.antitone_div_cdf hpos hab)

/-- The hazard rate `x ↦ f x / Fbar x` is monotone for a strictly positive `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.monotone_div_survival {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Monotone (fun x ↦ f x / ∫ y in Set.Ioi x, f y) := fun a b hab ↦ by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ -Real.log (∫ y in Set.Ioi t, f y))
      (f x / ∫ y in Set.Ioi x, f y) x := fun x ↦
    (((hf.hasDerivAt_survival hpos x).log (hf.survival_pos hpos x).ne').fun_neg).congr_deriv
      (by ring)
  simpa only [(hd a).deriv, (hd b).deriv] using (convexOn_neg_log_on_set convex_univ
    (fun x _ ↦ hf.survival_pos hpos x) hf.logConcave_survival).monotoneOn_deriv
      (fun x _ ↦ (hd x).differentiableAt) trivial trivial hab

/-- `x ↦ -(Fbar x / f x)` is monotone for a strictly positive `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.monotone_neg_survival_div {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Monotone (fun x ↦ -((∫ y in Set.Ioi x, f y) / f x)) := by
  intro a b hab
  simpa only [inv_div, neg_le_neg_iff] using (inv_le_inv₀ (div_pos (hpos b)
    (hf.survival_pos hpos b)) (div_pos (hpos a) (hf.survival_pos hpos a))).mpr
    (hf.monotone_div_survival hpos hab)

/-- Quotient-rule formula for `deriv (fun y ↦ F y / f y)` when `f` is `C¹` and positive. -/
theorem IsLogConcavePDF.deriv_cdf_div_eq {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (hcd : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (fun y ↦ (∫ t in Set.Iic y, f t) / f y) x =
      (f x ^ 2 - (∫ t in Set.Iic x, f t) * deriv f x) / f x ^ 2 := by
  rw [((hf.hasDerivAt_cdf hpos x).fun_div (hcd.differentiable one_ne_zero x).hasDerivAt
    (hpos x).ne').deriv, sq]

/-- Nonnegativity of `deriv (fun y ↦ F y / f y)` when `f` is `C¹` and positive. -/
theorem IsLogConcavePDF.deriv_cdf_div_nonneg {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (_hcd : ContDiff ℝ 1 f) (x : ℝ) :
    0 ≤ deriv (fun y ↦ (∫ t in Set.Iic y, f t) / f y) x :=
  (hf.monotone_cdf_div hpos).deriv_nonneg

/-- Quotient-rule formula for `deriv (fun y ↦ -(Fbar y / f y))` when `f` is `C¹` and positive. -/
theorem IsLogConcavePDF.deriv_neg_survival_div_eq {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (hcd : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (fun y ↦ -((∫ t in Set.Ioi y, f t) / f y)) x =
      (f x ^ 2 + (∫ t in Set.Ioi x, f t) * deriv f x) / f x ^ 2 := by
  rw [(((hf.hasDerivAt_survival hpos x).fun_div (hcd.differentiable one_ne_zero x).hasDerivAt
    (hpos x).ne').fun_neg).deriv, sq]; ring

/-- Nonnegativity of `deriv (fun y ↦ -(Fbar y / f y))` when `f` is `C¹` and positive. -/
theorem IsLogConcavePDF.deriv_neg_survival_div_nonneg {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (_hcd : ContDiff ℝ 1 f) (x : ℝ) :
    0 ≤ deriv (fun y ↦ -((∫ t in Set.Ioi y, f t) / f y)) x :=
  (hf.monotone_neg_survival_div hpos).deriv_nonneg

/-- `(F x)^2 / f x → 0` as `x → -∞` for a strictly positive `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.tendsto_cdf_sq_div_atBot {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Tendsto (fun x ↦ (∫ y in Set.Iic x, f y) ^ 2 / f x) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hf.tendsto_cdf_atBot.mul_const ((∫ y in Set.Iic (0 : ℝ), f y) / f 0))
    (Filter.Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hpos x).le)
    ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦ by
      rw [sq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hf.monotone_cdf_div hpos hx)
        (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ hf.nonneg _))

/-- `(Fbar x)^2 / f x → 0` as `x → +∞` for a strictly positive `IsLogConcavePDF`. -/
theorem IsLogConcavePDF.tendsto_survival_sq_div_atTop {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Tendsto (fun x ↦ (∫ y in Set.Ioi x, f y) ^ 2 / f x) atTop (𝓝 0) := by
  simpa only [Function.comp_def, integral_Ioi_eq_integral_Iic_neg, neg_neg] using
    ((isLogConcavePDF_neg hf).tendsto_cdf_sq_div_atBot fun x ↦ hpos (-x)).comp
      tendsto_neg_atTop_atBot

private theorem rightDeriv_neg_log_hasDerivWithinAt {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) : HasDerivWithinAt (fun y ↦ -Real.log (f y))
      (derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi x) x) (Set.Ioi x) x :=
  (convexOn_neg_log_on_set convex_univ (fun y _ ↦ hpos y)
    hf.logConcave).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

private theorem hasDerivWithinAt_of_neg_log {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x)
    {s : Set ℝ} {x d : ℝ} (hd : HasDerivWithinAt (fun y ↦ -Real.log (f y)) d s x) :
    HasDerivWithinAt f (f x * (-d)) s x :=
  ((hd.fun_neg.congr (fun _ _ ↦ (neg_neg _).symm) (neg_neg _).symm).exp.congr
    (fun y _ ↦ (Real.exp_log (hpos y)).symm)
    (Real.exp_log (hpos x)).symm).congr_deriv (by simp [Real.exp_log (hpos x)])

/-- Right derivative `derivWithin f (Ioi x) x = f x * derivWithin (log ∘ f) (Ioi x) x`. -/
theorem IsLogConcavePDF.rightDeriv_eq_mul_rightDeriv_log {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) :
    derivWithin f (Set.Ioi x) x = f x * derivWithin (Real.log ∘ f) (Set.Ioi x) x := by
  have hlog : HasDerivWithinAt (Real.log ∘ f)
      (-derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi x) x) (Set.Ioi x) x :=
    (rightDeriv_neg_log_hasDerivWithinAt hf hpos x).fun_neg.congr
      (fun _ _ ↦ (neg_neg _).symm) (neg_neg _).symm
  rw [(hasDerivWithinAt_of_neg_log hpos
      (rightDeriv_neg_log_hasDerivWithinAt hf hpos x)).derivWithin (uniqueDiffWithinAt_Ioi x),
    hlog.derivWithin (uniqueDiffWithinAt_Ioi x)]

/-- Every strictly positive `IsLogConcavePDF` is everywhere right-differentiable. -/
theorem IsLogConcavePDF.hasDerivWithinAt_Ioi {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) :
    HasDerivWithinAt f (derivWithin f (Set.Ioi x) x) (Set.Ioi x) x := by
  have h := hasDerivWithinAt_of_neg_log hpos (rightDeriv_neg_log_hasDerivWithinAt hf hpos x)
  rwa [h.derivWithin (uniqueDiffWithinAt_Ioi x)]

/-- Every strictly positive `IsLogConcavePDF` is everywhere left-differentiable. -/
theorem IsLogConcavePDF.hasDerivWithinAt_Iio {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) :
    HasDerivWithinAt f (derivWithin f (Set.Iio x) x) (Set.Iio x) x := by
  have h := hasDerivWithinAt_of_neg_log hpos ((convexOn_neg_log_on_set convex_univ
    (fun y _ ↦ hpos y) hf.logConcave).hasDerivWithinAt_leftDeriv_of_mem_interior
      (x := x) (by simp))
  rwa [h.derivWithin (uniqueDiffWithinAt_Iio x)]

private theorem rightDeriv_div_eq_neg_rightDeriv_neg_log {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (x : ℝ) :
    derivWithin f (Set.Ioi x) x / f x = -derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi x) x := by
  have h := hasDerivWithinAt_of_neg_log hpos (rightDeriv_neg_log_hasDerivWithinAt hf hpos x)
  rw [h.derivWithin (uniqueDiffWithinAt_Ioi x), mul_div_cancel_left₀ _ (hpos x).ne']

/-- The log-right-derivative `x ↦ derivWithin f (Ioi x) x / f x` is antitone. -/
theorem IsLogConcavePDF.antitone_rightDeriv_div {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Antitone (fun x ↦ derivWithin f (Set.Ioi x) x / f x) := fun a b h ↦ by
  dsimp only; rw [rightDeriv_div_eq_neg_rightDeriv_neg_log hf hpos a,
    rightDeriv_div_eq_neg_rightDeriv_neg_log hf hpos b, neg_le_neg_iff]
  exact (convexOn_neg_log_on_set convex_univ (fun y _ ↦ hpos y)
    hf.logConcave).monotoneOn_rightDeriv (by simp) (by simp) h

/-- The log-right-derivative `x ↦ derivWithin f (Ioi x) x / f x` cannot be constant on `ℝ`. -/
theorem IsLogConcavePDF.not_const_rightDeriv_div {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : ∃ a b : ℝ, a < b ∧
      derivWithin f (Set.Ioi b) b / f b < derivWithin f (Set.Ioi a) a / f a := by
  obtain ⟨a, ha_lt, ha_neg⟩ := (((tendsto_zero_atBot_of_decay hf).eventually
    (gt_mem_nhds (hpos 0))).and (eventually_lt_atBot (0 : ℝ))).exists
  obtain ⟨b, hb_lt, hb_pos⟩ := (((tendsto_zero_atTop_of_decay hf).eventually
    (gt_mem_nhds (hpos 0))).and (eventually_gt_atTop (0 : ℝ))).exists
  have hφ := convexOn_neg_log_on_set convex_univ (fun y _ ↦ hpos y) hf.logConcave
  have ha_rd : derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi a) a < 0 :=
    (hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial ha_neg).trans_lt (by
      rw [slope_def_field]; exact div_neg_of_neg_of_pos
        (sub_neg.mpr (neg_lt_neg (Real.log_lt_log (hpos a) ha_lt))) (sub_pos.mpr ha_neg))
  have hb_rd : 0 < derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi b) b :=
    (div_pos (sub_pos.mpr (neg_lt_neg (Real.log_lt_log (hpos b) hb_lt)))
      (sub_pos.mpr hb_pos)).trans_le ((slope_def_field (fun y ↦ -Real.log (f y)) 0 b ▸
        hφ.slope_le_leftDeriv_of_mem_interior trivial (by simp) hb_pos).trans
      (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp)))
  refine ⟨a, b, ha_neg.trans hb_pos, ?_⟩
  rw [rightDeriv_div_eq_neg_rightDeriv_neg_log hf hpos a,
    rightDeriv_div_eq_neg_rightDeriv_neg_log hf hpos b]; linarith

/-- Global mode `xStar` of a positive `IsLogConcavePDF` with right-derivative sign change. -/
theorem IsLogConcavePDF.exists_mode_rightDeriv {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) :
    ∃ xStar : ℝ, (∀ x, f x ≤ f xStar) ∧ (∀ x < xStar, 0 ≤ derivWithin f (Set.Ioi x) x) ∧
      (∀ x ≥ xStar, derivWithin f (Set.Ioi x) x ≤ 0) := by
  obtain ⟨R₁, hR₁⟩ := ((tendsto_zero_atTop_of_decay hf).eventually
    (Iic_mem_nhds (hpos 0))).exists_forall_of_atTop
  obtain ⟨R₂, hR₂⟩ := ((tendsto_zero_atBot_of_decay hf).eventually
    (Iic_mem_nhds (hpos 0))).exists_forall_of_atBot
  set R : ℝ := max (max R₁ (-R₂)) 1; have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  obtain ⟨xStar, -, hxStar_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) (hf.continuous hpos).continuousOn
  have hmax : ∀ x : ℝ, f x ≤ f xStar := fun x ↦ by
    have h0 : f 0 ≤ f xStar := hxStar_max ⟨by linarith, hR⟩
    rcases lt_or_ge x (-R) with h1 | h1
    · exact (hR₂ x (by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0
    · exact (lt_or_ge R x).elim (fun h2 ↦ (hR₁ x (by
        linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0)
        fun h2 ↦ hxStar_max ⟨h1, h2⟩
  have hφ := convexOn_neg_log_on_set convex_univ (fun y _ ↦ hpos y) hf.logConcave
  have hright_star : 0 ≤ derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi xStar) xStar :=
    ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (rightDeriv_neg_log_hasDerivWithinAt hf hpos xStar)) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (neg_le_neg (Real.log_le_log
        (hpos y) (hmax y)))) (sub_nonneg.mpr hy.le))
  have hr_eq (x) : derivWithin f (Set.Ioi x) x =
      -f x * derivWithin (fun y ↦ -Real.log (f y)) (Set.Ioi x) x := by
    linarith [(div_eq_iff (hpos x).ne').mp (rightDeriv_div_eq_neg_rightDeriv_neg_log hf hpos x)]
  refine ⟨xStar, hmax, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hr_eq x]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hpos x).le)
      ((hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial hx).trans (by
        rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg_le_neg
          (Real.log_le_log (hpos x) (hmax x)))) (sub_nonneg.mpr hx.le)))
  · rw [hr_eq x]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos x).le)
      (hright_star.trans (hφ.monotoneOn_rightDeriv (by simp) (by simp) hx))

private theorem rightDeriv_measurable {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Measurable (fun y ↦ derivWithin f (Set.Ioi y) y) := by
  rw [show (fun y ↦ derivWithin f (Set.Ioi y) y) =
      fun y ↦ f y * (derivWithin f (Set.Ioi y) y / f y)
    from funext fun y ↦ (mul_div_cancel₀ _ (hpos y).ne').symm]
  exact (hf.continuous hpos).measurable.mul (hf.antitone_rightDeriv_div hpos).measurable

private theorem integrableOn_rightDeriv_Icc {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) (a b : ℝ) :
    IntegrableOn (fun y ↦ derivWithin f (Set.Ioi y) y) (Set.Icc a b) volume := by
  set f' : ℝ → ℝ := fun y ↦ derivWithin f (Set.Ioi y) y
  obtain ⟨M, hM⟩ := hf.bddAbove; have hanti := hf.antitone_rightDeriv_div hpos
  refine Integrable.of_bound (rightDeriv_measurable hf hpos).aestronglyMeasurable
    (M * max |f' a / f a| |f' b / f b|)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, show f' y = f y * (f' y / f y) by rw [mul_div_cancel₀ _ (hpos y).ne'],
    abs_mul, abs_of_pos (hpos y)]
  exact mul_le_mul (hM ⟨y, rfl⟩) (abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (hanti hy.2)),
      (hanti hy.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩)
    (abs_nonneg _) ((hpos 0).le.trans (hM ⟨0, rfl⟩))

private theorem intervalIntegral_rightDeriv_eq_sub {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, derivWithin f (Set.Ioi y) y = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hab
    (hf.continuous hpos).continuousOn (fun x _ ↦ hf.hasDerivWithinAt_Ioi hpos x)
    (integrableOn_rightDeriv_Icc hf hpos a b)

/-- The right derivative `x ↦ derivWithin f (Ioi x) x` of a positive `IsLogConcavePDF` is `L¹`. -/
theorem IsLogConcavePDF.integrable_rightDeriv {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : Integrable (fun x ↦ derivWithin f (Set.Ioi x) x) volume := by
  set f' : ℝ → ℝ := fun y ↦ derivWithin f (Set.Ioi y) y
  obtain ⟨xStar, _, hleft, hright⟩ := hf.exists_mode_rightDeriv hpos
  refine integrableOn_univ.mp (Set.Iic_union_Ioi (a := xStar) ▸ IntegrableOn.union ?_ ?_)
  · refine integrableOn_Iic_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun a ↦ (integrableOn_rightDeriv_Icc hf hpos a xStar).mono_set Set.Ioc_subset_Icc_self)
      tendsto_id ((eventually_le_atBot xStar).mono fun a ha ↦ ?_)
    have hae : (fun y ↦ ‖f' y‖) =ᵐ[volume.restrict (Set.Ioc a xStar)] f' := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
        Real.norm_of_nonneg (hleft y hy.2)
    rw [intervalIntegral.integral_of_le ha, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le ha, intervalIntegral_rightDeriv_eq_sub hf hpos ha]
    linarith [hpos a]
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun b ↦ (integrableOn_rightDeriv_Icc hf hpos xStar b).mono_set Set.Ioc_subset_Icc_self)
      tendsto_id ((eventually_ge_atTop xStar).mono fun b hb ↦ ?_)
    rw [intervalIntegral.integral_of_le hb, integral_congr_ae (ae_restrict_of_forall_mem
        measurableSet_Ioc fun y hy ↦ Real.norm_of_nonpos (hright y hy.1.le)), integral_neg,
      ← intervalIntegral.integral_of_le hb, intervalIntegral_rightDeriv_eq_sub hf hpos hb]
    linarith [hpos b]

/-- The total variation `∫ x, |derivWithin f (Ioi x) x|` equals `2 * sSup (Set.range f)`. -/
theorem IsLogConcavePDF.integral_abs_rightDeriv {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hpos : ∀ x, 0 < f x) : ∫ x, |derivWithin f (Set.Ioi x) x| = 2 * sSup (Set.range f) := by
  set f' : ℝ → ℝ := fun y ↦ derivWithin f (Set.Ioi y) y
  obtain ⟨xStar, hmax, hleft, hright⟩ := hf.exists_mode_rightDeriv hpos
  have hf'_int := hf.integrable_rightDeriv hpos
  have hIic_val : ∫ x in Set.Iic xStar, f' x = f xStar := by
    simpa only [sub_zero] using tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic xStar
      hf'_int.integrableOn tendsto_id) ((tendsto_const_nhds.sub
      (tendsto_zero_atBot_of_decay hf)).congr' ((eventually_le_atBot xStar).mono fun _ h ↦
        (intervalIntegral_rightDeriv_eq_sub hf hpos h).symm))
  have hIoi_val : ∫ x in Set.Ioi xStar, f' x = -f xStar := by
    simpa only [zero_sub] using tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi xStar
      hf'_int.integrableOn tendsto_id) (((tendsto_zero_atTop_of_decay hf).sub
      tendsto_const_nhds).congr' ((eventually_ge_atTop xStar).mono fun _ h ↦
        (intervalIntegral_rightDeriv_eq_sub hf hpos h).symm))
  have hae_left : (fun x ↦ |f' x|) =ᵐ[volume.restrict (Set.Iic xStar)] f' := by
    rw [← restrict_Iio_eq_restrict_Iic]
    exact ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ abs_of_nonneg (hleft x hx)
  have hu := setIntegral_union (Set.Iic_disjoint_Ioi (a := xStar) (b := xStar) le_rfl)
    measurableSet_Ioi hf'_int.abs.integrableOn hf'_int.abs.integrableOn
  rw [Set.Iic_union_Ioi, setIntegral_univ, integral_congr_ae hae_left, hIic_val,
    integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      abs_of_nonpos (hright x hx.le)), integral_neg, hIoi_val, neg_neg] at hu
  rw [hu, IsGreatest.csSup_eq (s := Set.range f) ⟨⟨xStar, rfl⟩, Set.forall_mem_range.mpr hmax⟩]
  ring

/-! ### Part 2: Convolutions and Affine Scaling of Positive Log-Concave PDFs -/

/-- Additive convolution density `(f * g)(z) = ∫ y, f (z - y) * g y` of two real densities. -/
noncomputable def pdfConv (f g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ y, f (z - y) * g y

/-- Definitional unfolding of `pdfConv`. -/
theorem pdfConv_def (f g : ℝ → ℝ) : pdfConv f g = fun z ↦ ∫ y, f (z - y) * g y := by rfl

/-- Pointwise evaluation of `pdfConv`. -/
@[simp, grind =] theorem pdfConv_apply (f g : ℝ → ℝ) (z : ℝ) :
    pdfConv f g z = ∫ y, f (z - y) * g y := by rfl

private theorem integrable_mul_id_of_lc {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    Integrable (fun x ↦ x * f x) volume := by simpa only [pow_one] using hf.integrable_pow_mul 1

private theorem bdd_abs_of_lc {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M :=
  let ⟨M, hM⟩ := hf.bddAbove; ⟨M, fun x ↦ (abs_of_nonneg (hf.nonneg x)).symm ▸ hM ⟨x, rfl⟩⟩

private theorem bdd_abs_mul_of_lc {f : ℝ → ℝ} (hf : IsLogConcavePDF f) :
    ∃ M : ℝ, ∀ x : ℝ, |x * f x| ≤ M :=
  let ⟨M, hM⟩ := hf.bddAbove_abs_mul
  ⟨M, fun x ↦ by rw [abs_mul, abs_of_nonneg (hf.nonneg x)]; exact hM x⟩

private theorem integrable_conv_sub_prod {p q : ℝ → ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    Integrable (Function.uncurry fun w y : ℝ ↦ p (w - y) * q y) (volume.prod volume) := by
  have hmeas : Measurable (Function.uncurry fun w y : ℝ ↦ p (w - y) * q y) :=
    (hp_meas.comp (measurable_fst.sub measurable_snd)).mul (hq_meas.comp measurable_snd)
  have hinner : ∀ y : ℝ, ∫⁻ w, ‖p (w - y) * q y‖ₑ = (∫⁻ u, ‖p u‖ₑ) * ‖q y‖ₑ := fun y ↦ by
    have hmp : Measurable fun w ↦ ‖p (w - y)‖ₑ := (hp_meas.comp (measurable_sub_const y)).eNorm
    simp_rw [eNorm_mul]
    rw [lintegral_mul_const _ hmp, lintegral_sub_right_eq_self (fun u ↦ ‖p u‖ₑ) y]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  simp_rw [Function.uncurry, hinner, lintegral_const_mul _ hq_meas.eNorm]
  exact ENNReal.mul_lt_top hp_int.2 hq_int.2

private theorem integrable_conv_slice {p q : ℝ → ℝ} {M : ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hq_int : Integrable q volume) (hp_bd : ∀ x, |p x| ≤ M) (w : ℝ) :
    Integrable (fun y ↦ p (w - y) * q y) volume :=
  (hq_int.norm.const_mul M).mono'
    ((hp_meas.comp (measurable_const.sub measurable_id)).mul hq_meas).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp_bd _) (abs_nonneg _))

private theorem continuous_conv_of_integrable_bounded {k h : ℝ → ℝ} {M : ℝ}
    (hk_int : Integrable k volume) (hh_cont : Continuous h) (hh_bd : ∀ x, |h x| ≤ M) :
    Continuous fun w ↦ ∫ y, k y * h (w - y) :=
  continuous_of_dominated (F := fun w y ↦ k y * h (w - y))
    (fun _ ↦ hk_int.aestronglyMeasurable.mul
      (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh_bd _) (abs_nonneg _))
    (hk_int.norm.const_mul M)
    (ae_of_all _ fun y ↦ (hh_cont.comp (continuous_sub_right y)).const_mul (k y))

/-- Convolution `pdfConv f g` of two `IsLogConcavePDF`s is an `IsLogConcavePDF`. -/
theorem isLogConcavePDF_pdfConv {f g : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hg : IsLogConcavePDF g) : IsLogConcavePDF (pdfConv f g) := by
  have hprod := integrable_conv_sub_prod hf.measurable hg.measurable hf.integrable hg.integrable
  have hone : ∫ z, pdfConv f g z = 1 := by
    simp_rw [pdfConv_apply]; rw [integral_integral_swap hprod]
    simp_rw [integral_mul_const, integral_sub_right_eq_self f, hf.integral_eq_one, one_mul]
    exact hg.integral_eq_one
  have hlc := ((hf.logConcave.comp_affineMap
      (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap).mul
      (hg.logConcave.comp_affineMap (LinearMap.snd ℝ ℝ ℝ).toAffineMap)).lintegral_prod_right
    (fun _ hθ₀ hθ₁ ↦ TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁)
    ((hf.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
      (hg.measurable.comp measurable_snd).ennreal_ofReal)
  obtain ⟨M, hM⟩ := bdd_abs_of_lc hf
  have heq : (fun z : ℝ ↦ ENNReal.ofReal (pdfConv f g z)) =
      fun z : ℝ ↦ ∫⁻ y, ENNReal.ofReal (f (z - y)) * ENNReal.ofReal (g y) := funext fun z ↦ by
    rw [pdfConv_apply, ofReal_integral_eq_lintegral_ofReal
      (integrable_conv_slice hf.measurable hg.measurable hg.integrable hM z)
      (ae_of_all _ fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (hf.nonneg _)
  exact isLogConcavePDF_iff.mpr ⟨fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (hf.nonneg _) (hg.nonneg _), hprod.integral_prod_left, hone, heq ▸ hlc⟩

/-- Positivity of `pdfConv f g` when `f` and `g` are everywhere strictly positive. -/
theorem pdfConv_pos {f g : ℝ → ℝ} (hf : IsLogConcavePDF f) (hg : IsLogConcavePDF g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) (z : ℝ) : 0 < pdfConv f g z := by
  obtain ⟨M, hM⟩ := bdd_abs_of_lc hf
  have hint := integrable_conv_slice hf.measurable hg.measurable hg.integrable hM z
  exact (setIntegral_Ioc_pos_of_continuous_pos (((hf.continuous hf_pos).comp
    (continuous_const.sub continuous_id)).mul (hg.continuous hg_pos))
    (fun _ ↦ mul_pos (hf_pos _) (hg_pos _)) hint zero_lt_one).trans_le
    (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ mul_nonneg (hf_pos _).le (hg_pos _).le))

/-- Derivative of `pdfConv` against a continuous bounded integrable function. -/
theorem hasDerivAt_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hf_pos : ∀ x, 0 < f x) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M) (hh_int : Integrable h volume) (z : ℝ) :
    HasDerivAt (fun w ↦ ∫ y, f (w - y) * h y)
      (∫ y, derivWithin f (Set.Ioi y) y * h (z - y)) z := by
  obtain ⟨M_h, hM_h⟩ := hh_bdd; obtain ⟨M_f, hM_f⟩ := bdd_abs_of_lc hf
  set f' : ℝ → ℝ := fun y ↦ derivWithin f (Set.Ioi y) y
  have hf'_int := hf.integrable_rightDeriv hf_pos
  set F : ℝ → ℝ := fun w ↦ ∫ y, f (w - y) * h y; set G : ℝ → ℝ := fun w ↦ ∫ y, f' y * h (w - y)
  have hG_cont := continuous_conv_of_integrable_bounded hf'_int hh_cont hM_h
  have hprod := integrable_conv_sub_prod (rightDeriv_measurable hf hf_pos)
    hh_cont.measurable hf'_int hh_int
  have hG_eq (w) : G w = ∫ y, f' (w - y) * h y := by simpa only [G, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun u ↦ f' u * h (w - u)) volume w).symm
  have hftc (a b : ℝ) (hab : a ≤ b) : ∫ w in a..b, G w = F b - F a := by
    rw [intervalIntegral.integral_of_le hab, show ∫ w in Set.Ioc a b, G w =
        ∫ w in Set.Ioc a b, ∫ y, f' (w - y) * h y from by simp_rw [hG_eq],
      integral_integral_swap (hprod.mono_measure (Measure.prod_mono Measure.restrict_le_self
        le_rfl)), integral_congr_ae (ae_of_all _ fun y ↦ show _ = f (b - y) * h y -
          f (a - y) * h y by rw [integral_mul_const, ← intervalIntegral.integral_of_le hab,
            intervalIntegral.integral_comp_sub_right f' y,
            intervalIntegral_rightDeriv_eq_sub hf hf_pos (sub_le_sub_right hab y), sub_mul])]
    exact integral_sub (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f b)
      (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f a)
  rw [show F = fun w ↦ F 0 + ∫ t in (0 : ℝ)..w, G t from funext fun w ↦ (le_total 0 w).elim
    (fun hw ↦ by rw [hftc 0 w hw]; ring)
    (fun hw ↦ by rw [intervalIntegral.integral_symm, hftc w 0 hw]; ring)]
  exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 z)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hG_cont.continuousAt).const_add (F 0)

/-- `C¹` regularity of convolution of a positive `IsLogConcavePDF` with a bounded `L¹` fn. -/
theorem contDiff_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hf_pos : ∀ x, 0 < f x) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M) (hh_int : Integrable h volume) :
    ContDiff ℝ 1 (fun z ↦ ∫ y, f (z - y) * h y) := by
  have hd := hasDerivAt_conv_of_continuous_bounded hf hf_pos hh_cont hh_bdd hh_int
  obtain ⟨_, hM_h⟩ := hh_bdd
  refine contDiff_one_iff_deriv.mpr ⟨fun z ↦ (hd z).differentiableAt, ?_⟩
  simpa only [show deriv (fun w ↦ ∫ y, f (w - y) * h y) =
      fun z ↦ ∫ y, derivWithin f (Set.Ioi y) y * h (z - y) from funext fun z ↦ (hd z).deriv]
    using continuous_conv_of_integrable_bounded (hf.integrable_rightDeriv hf_pos) hh_cont hM_h

/-- Bounded derivative of `f * h` for a positive `IsLogConcavePDF` `f` and bounded `L¹` `h`. -/
theorem bddAbove_abs_deriv_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hf_pos : ∀ x, 0 < f x) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M) (hh_int : Integrable h volume) :
    BddAbove (Set.range fun z ↦ |deriv (fun w ↦ ∫ y, f (w - y) * h y) z|) := by
  obtain ⟨M_h, hM_h⟩ := hh_bdd; have hf'_int := hf.integrable_rightDeriv hf_pos
  refine ⟨M_h * ∫ y, |derivWithin f (Set.Ioi y) y|, Set.forall_mem_range.mpr fun z ↦ ?_⟩
  rw [(hasDerivAt_conv_of_continuous_bounded hf hf_pos hh_cont ⟨M_h, hM_h⟩ hh_int z).deriv,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hf'_int.abs.const_mul M_h) (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_h (z - y)) (abs_nonneg _))).trans_eq
    (integral_const_mul _ _)

/-- `ContDiff ℝ 1 (pdfConv f g)` for positive `IsLogConcavePDF`s `f` and `g`. -/
theorem contDiff_pdfConv {f g : ℝ → ℝ} (hf : IsLogConcavePDF f) (hg : IsLogConcavePDF g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) : ContDiff ℝ 1 (pdfConv f g) :=
  pdfConv_def f g ▸ contDiff_conv_of_continuous_bounded hf hf_pos (hg.continuous hg_pos)
    (bdd_abs_of_lc hg) hg.integrable

/-- Global bound on `|deriv (pdfConv f g) z|` for positive `IsLogConcavePDF`s `f` and `g`. -/
theorem bddAbove_abs_deriv_pdfConv {f g : ℝ → ℝ} (hf : IsLogConcavePDF f) (hg : IsLogConcavePDF g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    BddAbove (Set.range fun z ↦ |deriv (pdfConv f g) z|) :=
  pdfConv_def f g ▸ bddAbove_abs_deriv_conv_of_continuous_bounded hf hf_pos (hg.continuous hg_pos)
    (bdd_abs_of_lc hg) hg.integrable

/-- `ContDiff ℝ 1` for the first-moment convolution `z ↦ ∫ y, f (z - y) * (y * g y)`. -/
theorem contDiff_pdfConv_mul_id {f g : ℝ → ℝ} (hf : IsLogConcavePDF f) (hg : IsLogConcavePDF g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    ContDiff ℝ 1 (fun z ↦ ∫ y, f (z - y) * (y * g y)) :=
  contDiff_conv_of_continuous_bounded hf hf_pos
    (continuous_id.mul (hg.continuous hg_pos)) (bdd_abs_mul_of_lc hg) (integrable_mul_id_of_lc hg)

/-- Global bound on the derivative of `z ↦ ∫ y, f (z - y) * (y * g y)`. -/
theorem bddAbove_abs_deriv_pdfConv_mul_id {f g : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hg : IsLogConcavePDF g) (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    BddAbove (Set.range fun z ↦ |deriv (fun w ↦ ∫ y, f (w - y) * (y * g y)) z|) :=
  bddAbove_abs_deriv_conv_of_continuous_bounded hf hf_pos
    (continuous_id.mul (hg.continuous hg_pos)) (bdd_abs_mul_of_lc hg) (integrable_mul_id_of_lc hg)

/-- Scaled probability density `scaledPDF c f y = |c|⁻¹ * f (y / c)`. -/
noncomputable def scaledPDF (c : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := |c|⁻¹ * f (y / c)

/-- Definitional unfolding of `scaledPDF`. -/
theorem scaledPDF_def (c : ℝ) (f : ℝ → ℝ) : scaledPDF c f = fun y ↦ |c|⁻¹ * f (y / c) := by rfl

/-- Pointwise evaluation of `scaledPDF`. -/
@[simp, grind =] theorem scaledPDF_apply (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    scaledPDF c f y = |c|⁻¹ * f (y / c) := by rfl

/-- Nonzero scaling preserves strict positivity of a density. -/
theorem scaledPDF_pos {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf_pos : ∀ x, 0 < f x) (y : ℝ) :
    0 < scaledPDF c f y := mul_pos (inv_pos.mpr (abs_pos.mpr hc)) (hf_pos _)

/-- Nonzero affine scaling preserves `IsLogConcavePDF`. -/
theorem isLogConcavePDF_scaledPDF {f : ℝ → ℝ} (hf : IsLogConcavePDF f) {c : ℝ} (hc : c ≠ 0) :
    IsLogConcavePDF (scaledPDF c f) :=
  isLogConcavePDF_iff.mpr ⟨fun _ ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (hf.nonneg _),
    (hf.integrable.comp_div hc).const_mul |c|⁻¹, by
      simp_rw [scaledPDF_apply, integral_const_mul, Measure.integral_comp_div f c, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hc).ne', one_mul, hf.integral_eq_one], by
      rw [show (fun y : ℝ ↦ ENNReal.ofReal (scaledPDF c f y)) = (fun _ ↦ ENNReal.ofReal |c|⁻¹) *
        ((fun x ↦ ENNReal.ofReal (f x)) ∘ (LinearMap.lsmul ℝ ℝ c⁻¹).toAffineMap) from
        funext fun y ↦ by
          simp [ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg c)), div_eq_inv_mul]]
      exact (TauCeti.logConcave_const _).mul (hf.logConcave.comp_affineMap _)⟩

/-- Law of `c * X` in terms of `scaledPDF c f` when `X` has density `f`. -/
theorem map_smul_eq_withDensity_scaledPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hX : AEMeasurable X P) {c : ℝ} (hc : c ≠ 0)
    (hPX : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    P.map (fun ω ↦ c * X ω) = volume.withDensity fun y ↦ ENNReal.ofReal (scaledPDF c f y) := by
  rw [show (fun ω ↦ c * X ω) = (fun x : ℝ ↦ c * x) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hX, hPX]
  let A : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv
  have hA : ∀ x : ℝ, A x = c * x := fun x ↦ by
    change (Units.mk0 c hc) • x = c * x; rw [Units.smul_def, smul_eq_mul, Units.val_mk0]
  have hdet : LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) = c := by
    rw [show (A : ℝ →ₗ[ℝ] ℝ) = c • LinearMap.id from LinearMap.ext fun x ↦ by simp [hA],
      LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  rw [show (fun x : ℝ ↦ c * x) = fun x : ℝ ↦ (0 : ℝ) + A x from funext fun _ ↦ by
      rw [zero_add, hA], Measure.map_affine_withDensity volume A 0 (fun x ↦ ENNReal.ofReal (f x))]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hsymm : A.symm (y - 0) = y / c := A.symm_apply_eq.mpr (by rw [hA, sub_zero]; field_simp)
  rw [hdet, hsymm, abs_inv, scaledPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg c))]

/-- Law of `U + V` for independent variables with `IsLogConcavePDF` densities `fU`, `fV`. -/
theorem IndepFun.map_add_eq_withDensity_pdfConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {fU fV : ℝ → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hUV : IndepFun U V P)
    (hfU : IsLogConcavePDF fU) (hfV : IsLogConcavePDF fV)
    (hPU : P.map U = volume.withDensity fun x ↦ ENNReal.ofReal (fU x))
    (hPV : P.map V = volume.withDensity fun x ↦ ENNReal.ofReal (fV x)) :
    P.map (fun ω ↦ U ω + V ω) =
      volume.withDensity fun w ↦ ENNReal.ofReal (pdfConv fU fV w) := by
  rw [show (fun ω ↦ U ω + V ω) = U + V from rfl, hUV.map_add_eq_map_conv_map₀ hU hV, hPU, hPV,
    conv_withDensity_measure_eq hfU.measurable.ennreal_ofReal.aemeasurable _]
  obtain ⟨M, hM⟩ := bdd_abs_of_lc hfU
  refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  have hfm : Measurable fun y : ℝ ↦ ENNReal.ofReal (fU (w - y)) :=
    (hfU.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hfV.measurable.ennreal_ofReal hfm,
    pdfConv_apply, ofReal_integral_eq_lintegral_ofReal
      (integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hM w)
      (ae_of_all _ fun _ ↦ mul_nonneg (hfU.nonneg _) (hfV.nonneg _))]
  exact lintegral_congr fun _ ↦ by
    dsimp only [Pi.mul_apply]; rw [mul_comm, ← ENNReal.ofReal_mul (hfU.nonneg _)]

/-! ### Part 3: Efron's Conditional-Mean Theorem -/

/-- Conditional mean function `E[U | U + V = w]` for independent densities `fU`, `fV`. -/
noncomputable def condMeanConvPDF (fU fV : ℝ → ℝ) (w : ℝ) : ℝ :=
  (∫ v, (w - v) * fU (w - v) * fV v) / (∫ v, fU (w - v) * fV v)

/-- Definitional unfolding of `condMeanConvPDF`. -/
theorem condMeanConvPDF_def (fU fV : ℝ → ℝ) : condMeanConvPDF fU fV =
    fun w ↦ (∫ v, (w - v) * fU (w - v) * fV v) / (∫ v, fU (w - v) * fV v) := by rfl

/-- Pointwise evaluation of `condMeanConvPDF`. -/
@[simp, grind =] theorem condMeanConvPDF_apply (fU fV : ℝ → ℝ) (w : ℝ) : condMeanConvPDF fU fV w =
    (∫ v, (w - v) * fU (w - v) * fV v) / (∫ v, fU (w - v) * fV v) := by rfl

private theorem condMeanConvPDF_num_eq_conv_mul_id (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, (w - v) * fU (w - v) * fV v) = ∫ u, fV (w - u) * (u * fU u) := by
  have h := integral_sub_left_eq_self (fun u ↦ fV (w - u) * (u * fU u)) volume w
  rwa [show (fun x ↦ fV (w - (w - x)) * ((w - x) * fU (w - x))) = fun v ↦ (w - v) * fU (w - v) *
    fV v from funext fun x ↦ by rw [sub_sub_cancel]; ring] at h

private theorem condMeanConvPDF_den_eq_symm (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, fU (w - v) * fV v) = ∫ v, fV (w - v) * fU v := by
  have h := integral_sub_left_eq_self (fun u ↦ fV (w - u) * fU u) volume w
  rwa [show (fun x ↦ fV (w - (w - x)) * fU (w - x)) = fun v ↦ fU (w - v) * fV v from
    funext fun x ↦ by rw [sub_sub_cancel, mul_comm]] at h

/-- `condMeanConvPDF fU fV` is `C¹` when `fU` and `fV` are positive `IsLogConcavePDF`s. -/
theorem contDiff_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : IsLogConcavePDF fU)
    (hfV : IsLogConcavePDF fV) (hfU_pos : ∀ x, 0 < fU x) (hfV_pos : ∀ x, 0 < fV x) :
    ContDiff ℝ 1 (condMeanConvPDF fU fV) := by
  rw [show condMeanConvPDF fU fV = fun w ↦ (∫ u, fV (w - u) * (u * fU u)) / pdfConv fU fV w from
    funext fun w ↦ by rw [condMeanConvPDF_apply, condMeanConvPDF_num_eq_conv_mul_id, pdfConv_apply]]
  exact (contDiff_pdfConv_mul_id hfV hfU hfV_pos hfU_pos).div
    (contDiff_pdfConv hfU hfV hfU_pos hfV_pos) fun w ↦ (pdfConv_pos hfU hfV hfU_pos hfV_pos w).ne'

/-- Conditional mean symmetry `E[U | U + V = w] + E[V | U + V = w] = w`. -/
theorem condMeanConvPDF_add_symm {fU fV : ℝ → ℝ} (hfU : IsLogConcavePDF fU)
    (hfV : IsLogConcavePDF fV) (hfU_pos : ∀ x, 0 < fU x) (hfV_pos : ∀ x, 0 < fV x) (w : ℝ) :
    condMeanConvPDF fU fV w + condMeanConvPDF fV fU w = w := by
  obtain ⟨MU, hMU⟩ := bdd_abs_of_lc hfU; obtain ⟨MU1, hMU1⟩ := bdd_abs_mul_of_lc hfU
  have hint1 : Integrable (fun v ↦ (w - v) * fU (w - v) * fV v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, id_eq])
  have hint2 : Integrable (fun v ↦ v * (fU (w - v) * fV v)) volume :=
    (((integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w).const_mul
      w).sub hint1).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hsymm : (∫ u, (w - u) * fV (w - u) * fU u) = ∫ v, v * (fU (w - v) * fV v) := by
    have h := integral_sub_left_eq_self (fun v ↦ v * (fU (w - v) * fV v)) volume w
    rwa [show (fun x ↦ (w - x) * (fU (w - (w - x)) * fV (w - x))) = fun u ↦ (w - u) * fV (w - u) *
      fU u from funext fun x ↦ by rw [sub_sub_cancel]; ring] at h
  rw [condMeanConvPDF_apply, condMeanConvPDF_apply, condMeanConvPDF_den_eq_symm fV fU w, hsymm,
    ← add_div, ← integral_add hint1 hint2, show (fun v ↦ (w - v) * fU (w - v) * fV v +
      v * (fU (w - v) * fV v)) = fun v ↦ w * (fU (w - v) * fV v) from funext fun _ ↦ by ring,
    integral_const_mul, mul_div_cancel_right₀ _ (by
      simpa only [pdfConv_apply] using (pdfConv_pos hfU hfV hfU_pos hfV_pos w).ne')]

/-- Efron's conditional-mean monotonicity lower bound: `0 < deriv (condMeanConvPDF fU fV) w`. -/
theorem deriv_pos_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : IsLogConcavePDF fU)
    (hfV : IsLogConcavePDF fV) (hfU_pos : ∀ x, 0 < fU x) (hfV_pos : ∀ x, 0 < fV x) (w : ℝ) :
    0 < deriv (condMeanConvPDF fU fV) w := by
  set rV : ℝ → ℝ := fun v ↦ derivWithin fV (Set.Ioi v) v / fV v
  set p : ℝ → ℝ := fun v ↦ fU (w - v) * fV v
  have hp_pos (v) : 0 < p v := mul_pos (hfU_pos _) (hfV_pos _)
  have hp_cont : Continuous p := ((hfU.continuous hfU_pos).comp
    (continuous_const.sub continuous_id)).mul (hfV.continuous hfV_pos)
  obtain ⟨MU, hMU⟩ := bdd_abs_of_lc hfU; obtain ⟨MU1, hMU1⟩ := bdd_abs_mul_of_lc hfU
  have hfV'_int := hfV.integrable_rightDeriv hfV_pos
  have hr (v) : rV v * fV v = derivWithin fV (Set.Ioi v) v := div_mul_cancel₀ _ (hfV_pos v).ne'
  have hN_deriv : HasDerivAt (fun z ↦ ∫ v, (z - v) * fU (z - v) * fV v)
      (∫ v, (w - v) * rV v * p v) w := by
    simp_rw [condMeanConvPDF_num_eq_conv_mul_id fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV hfV_pos (continuous_id.mul
      (hfU.continuous hfU_pos)) ⟨MU1, hMU1⟩ (integrable_mul_id_of_lc hfU) w).congr_deriv
      (integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring))
  have hD_deriv : HasDerivAt (fun z ↦ ∫ v, fU (z - v) * fV v) (∫ v, rV v * p v) w := by
    simp_rw [condMeanConvPDF_den_eq_symm fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV hfV_pos (hfU.continuous hfU_pos) ⟨MU, hMU⟩
      hfU.integrable w).congr_deriv (integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp only [p]; rw [← hr v]; ring))
  have hD_pos : 0 < ∫ v, p v := by
    simpa only [pdfConv_apply, p] using pdfConv_pos hfU hfV hfU_pos hfV_pos w
  have hquot := hN_deriv.fun_div hD_deriv hD_pos.ne'
  rw [← condMeanConvPDF_def fU fV] at hquot
  refine hquot.deriv ▸ div_pos ?_ (sq_pos_of_pos hD_pos)
  have hint_p := integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w
  have hint_wp : Integrable (fun v ↦ (w - v) * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ ↦ by dsimp only [p, Pi.mul_apply, id_eq]; ring)
  have hint_rp : Integrable (fun v ↦ rV v * p v) volume := (integrable_conv_slice hfU.measurable
    (rightDeriv_measurable hfV hfV_pos) hfV'_int hMU w).congr (ae_of_all _ fun v ↦ by
      dsimp only [p]; rw [← hr v]; ring)
  have hint_wrp : Integrable (fun v ↦ (w - v) * rV v * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) (rightDeriv_measurable hfV hfV_pos)
      hfV'_int hMU1 w).congr (ae_of_all _ fun v ↦ by
        dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring)
  set μ2 : Measure (ℝ × ℝ) := volume.prod volume
  set F : ℝ × ℝ → ℝ := fun z ↦
    ((w - z.1) * rV z.1 * p z.1) * p z.2 - ((w - z.1) * p z.1) * (rV z.2 * p z.2)
  set Φ : ℝ × ℝ → ℝ := fun z ↦ (z.2 - z.1) * (rV z.1 - rV z.2) * p z.1 * p z.2
  have hF_int : Integrable F μ2 := (hint_wrp.mul_prod hint_p).sub (hint_wp.mul_prod hint_rp)
  have hF_swap : Integrable (F ∘ Prod.swap) μ2 := ((Measure.measurePreserving_swap (μ := volume)
    (ν := volume)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hF_int
  have hΦ_eq : Φ = F + F ∘ Prod.swap := funext fun z ↦ by
    dsimp only [Φ, F, Pi.add_apply, Function.comp_apply, Prod.swap]; ring
  have hΦ_int : Integrable Φ μ2 := hΦ_eq ▸ hF_int.add hF_swap
  have hnum_eq : (∫ v, (w - v) * rV v * p v) * (∫ v, p v) -
      (∫ v, (w - v) * p v) * (∫ v, rV v * p v) = (1 / 2 : ℝ) * ∫ z, Φ z ∂μ2 := by
    have hswap := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding F
    have hsum := (integral_congr_ae (ae_of_all _ fun z ↦ congrFun hΦ_eq z)).trans
      (integral_add hF_int hF_swap)
    rw [← integral_prod_mul (fun v ↦ (w - v) * rV v * p v) p,
      ← integral_prod_mul (fun v ↦ (w - v) * p v) (fun v ↦ rV v * p v),
      ← integral_sub (hint_wrp.mul_prod hint_p) (hint_wp.mul_prod hint_rp)]
    dsimp only [Function.comp_apply] at hsum hswap; linarith
  rw [show (∫ v, (w - v) * fU (w - v) * fV v) = ∫ v, (w - v) * p v from
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _), hnum_eq]
  refine mul_pos (by norm_num) ?_
  have hanti := hfV.antitone_rightDeriv_div hfV_pos
  have hΦ_nn : ∀ z : ℝ × ℝ, 0 ≤ Φ z := fun z ↦ mul_nonneg (mul_nonneg ((le_total z.1 z.2).elim
    (fun h ↦ mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hanti h))) (fun h ↦
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hanti h))))
    (hp_pos z.1).le) (hp_pos z.2).le
  obtain ⟨a, b, hab, hrab⟩ := hfV.not_const_rightDeriv_div hfV_pos
  obtain ⟨m₁, _, hm₁⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (sub_one_lt a).le) hp_cont.continuousOn
  obtain ⟨m₂, _, hm₂⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (lt_add_one b).le) hp_cont.continuousOn
  set S : Set (ℝ × ℝ) := Set.Ioc (a - 1) a ×ˢ Set.Ioc b (b + 1)
  have hμS : μ2 S = 1 := by simp [S, μ2, Measure.prod_prod]
  refine ((show 0 < ∫ _ in S, (b - a) * (rV a - rV b) * (p m₁ * p m₂) ∂μ2 by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hμS]
      exact mul_pos (by simp) (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hrab))
        (mul_pos (hp_pos m₁) (hp_pos m₂)))).trans_le
    (setIntegral_mono_on (integrableOn_const (hs := by simp [hμS])) hΦ_int.integrableOn
      (measurableSet_Ioc.prod measurableSet_Ioc) fun z ⟨hz1, hz2⟩ ↦ ?_)).trans_le
    (setIntegral_le_integral hΦ_int (ae_of_all _ hΦ_nn))
  have h12 : (b - a) * (rV a - rV b) ≤ (z.2 - z.1) * (rV z.1 - rV z.2) := mul_le_mul
    (by linarith [hz1.2, hz2.1]) (by linarith [hanti hz1.2, hanti hz2.1.le])
    (sub_nonneg.mpr hrab.le) (by linarith [hz1.2, hz2.1, hab])
  exact (mul_le_mul h12 (mul_le_mul (hm₁ (Set.Ioc_subset_Icc_self hz1)) (hm₂
    (Set.Ioc_subset_Icc_self hz2)) (hp_pos m₂).le (hp_pos z.1).le) (mul_nonneg (hp_pos m₁).le
    (hp_pos m₂).le) (mul_nonneg (by linarith [hz1.2, hz2.1, hab])
    (by linarith [hanti hz1.2, hanti hz2.1.le, hrab]))).trans_eq (by dsimp only [Φ]; ring)

/-- Efron's conditional-mean monotonicity upper bound: `deriv (condMeanConvPDF fU fV) w < 1`. -/
theorem deriv_lt_one_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : IsLogConcavePDF fU)
    (hfV : IsLogConcavePDF fV) (hfU_pos : ∀ x, 0 < fU x) (hfV_pos : ∀ x, 0 < fV x) (w : ℝ) :
    deriv (condMeanConvPDF fU fV) w < 1 := by
  have h1 := (((contDiff_condMeanConvPDF hfU hfV hfU_pos hfV_pos).differentiable one_ne_zero
    w).hasDerivAt.add ((contDiff_condMeanConvPDF hfV hfU hfV_pos hfU_pos).differentiable
    one_ne_zero w).hasDerivAt).deriv
  rw [show (condMeanConvPDF fU fV + condMeanConvPDF fV fU) = id from
    funext fun z ↦ condMeanConvPDF_add_symm hfU hfV hfU_pos hfV_pos z, deriv_id] at h1
  linarith [deriv_pos_condMeanConvPDF hfV hfU hfV_pos hfU_pos w]

private theorem integrable_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) {d φ : ℝ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ x, 0 ≤ d x) (hPW : P.map W = volume.withDensity fun x ↦ ENNReal.ofReal (d x))
    (hφ_meas : Measurable φ) (h_int : Integrable (fun x ↦ d x * φ x) volume) :
    Integrable (fun ω ↦ φ (W ω)) P :=
  (integrable_map_measure hφ_meas.aestronglyMeasurable hW.aemeasurable).mp (by
    rw [hPW, integrable_withDensity_iff_integrable_smul₀'
      hd_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact h_int.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hd_nn x)]))

/-- `E[U | U + V] = condMeanConvPDF fU fV (U + V)` a.s. for independent `IsLogConcavePDF`s. -/
theorem condExp_add_ae_eq_condMeanConvPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {fU fV : ℝ → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hUV : IndepFun U V P)
    (hfU : IsLogConcavePDF fU) (hfV : IsLogConcavePDF fV)
    (hfU_pos : ∀ x, 0 < fU x) (hfV_pos : ∀ x, 0 < fV x)
    (hPU : P.map U = volume.withDensity fun x ↦ ENNReal.ofReal (fU x))
    (hPV : P.map V = volume.withDensity fun x ↦ ENNReal.ofReal (fV x)) :
    P[U | MeasurableSpace.comap (fun ω ↦ U ω + V ω) inferInstance] =ᵐ[P]
      fun ω ↦ condMeanConvPDF fU fV (U ω + V ω) := by
  set W : Ω → ℝ := fun ω ↦ U ω + V ω; have hW : Measurable W := hU.add hV
  have hlc := isLogConcavePDF_pdfConv hfU hfV
  have hpos_w (w) : (∫ v, fU (w - v) * fV v) ≠ 0 := by
    simpa only [pdfConv_apply] using (pdfConv_pos hfU hfV hfU_pos hfV_pos w).ne'
  have hgm_cont := (contDiff_condMeanConvPDF hfU hfV hfU_pos hfV_pos).continuous
  have hU1_int := integrable_mul_id_of_lc hfU
  have hU_int : Integrable U P := integrable_of_map_eq_withDensity hU hfU.measurable hfU.nonneg
    hPU measurable_id (hU1_int.congr (ae_of_all _ fun _ ↦ mul_comm _ _))
  have hPW := hUV.map_add_eq_withDensity_pdfConv hU.aemeasurable hV.aemeasurable hfU hfV hPU hPV
  have hg_int : Integrable (fun ω ↦ condMeanConvPDF fU fV (W ω)) P :=
    integrable_of_map_eq_withDensity hW hlc.measurable hlc.nonneg hPW hgm_cont.measurable (by
      simp_rw [condMeanConvPDF_apply, pdfConv_apply, mul_div_cancel₀ _ (hpos_w _),
        condMeanConvPDF_num_eq_conv_mul_id]
      exact (integrable_conv_sub_prod hfV.measurable (measurable_id.mul hfU.measurable)
        hfV.integrable hU1_int).integral_prod_left)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hU_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    (hgm_cont.measurable.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hLHS : ∫ ω in W ⁻¹' B, condMeanConvPDF fU fV (W ω) ∂P =
      ∫ w in B, ∫ v, (w - v) * fU (w - v) * fV v := by
    rw [← setIntegral_map hB hgm_cont.measurable.aestronglyMeasurable hW.aemeasurable, hPW,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hlc.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
        (condMeanConvPDF fU fV) hB]
    exact setIntegral_congr_fun hB fun w _ ↦ by
      simp only [ENNReal.toReal_ofReal (hlc.nonneg w), smul_eq_mul, condMeanConvPDF_apply]
      exact mul_div_cancel₀ _ (hpos_w w)
  have hRHS : ∫ ω in W ⁻¹' B, U ω ∂P = ∫ w in B, ∫ v, (w - v) * fU (w - v) * fV v := by
    let χ : ℝ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hχ : Measurable χ := measurable_const.indicator hB
    have hχ_bd (t) : |χ t| ≤ 1 := by by_cases ht : t ∈ B <;> simp [χ, ht]
    have hproj : Measurable fun p : ℝ × ℝ ↦ χ (p.1 + p.2) * p.1 :=
      (hχ.comp (measurable_fst.add measurable_snd)).mul measurable_fst
    rw [← integral_indicator (hW hB), show (fun ω ↦ (W ⁻¹' B).indicator U ω) = fun ω ↦
        χ (U ω + V ω) * U ω from funext fun ω ↦ by by_cases hω : W ω ∈ B <;> simp [W, χ, hω],
      ← integral_map (hU.aemeasurable.prodMk hV.aemeasurable) hproj.aestronglyMeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV, hPU, hPV]
    have hF_int : Integrable (fun p : ℝ × ℝ ↦ χ (p.1 + p.2) * (p.1 * fU p.1 * fV p.2))
        (volume.prod volume) := (hU1_int.mul_prod hfV.integrable).bdd_mul
      (hχ.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hχ_bd _))
    have hdens_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (fU p.1 * fV p.2) :=
      ((hfU.measurable.comp measurable_fst).mul
        (hfV.measurable.comp measurable_snd)).ennreal_ofReal
    rw [(prod_withDensity hfU.measurable.ennreal_ofReal hfV.measurable.ennreal_ofReal).trans
        (withDensity_congr_ae (ae_of_all _ fun p ↦ (ENNReal.ofReal_mul (hfU.nonneg p.1)).symm)),
      integral_withDensity_eq_integral_toReal_smul₀ hdens_meas.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (fU p.1 * fV p.2)).toReal • (χ (p.1 + p.2) * p.1)) =
        fun p : ℝ × ℝ ↦ χ (p.1 + p.2) * (p.1 * fU p.1 * fV p.2) from funext fun p ↦ by rw
          [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (hfU.nonneg _) (hfV.nonneg _))]; ring,
      integral_prod_symm _ hF_int]
    simp_rw [show ∀ v : ℝ, (∫ u, χ (u + v) * (u * fU u * fV v)) =
        ∫ w, χ w * ((w - v) * fU (w - v) * fV v) from fun v ↦ by
      simpa only [add_sub_cancel_right, mul_assoc, mul_left_comm, mul_comm] using
        integral_add_right_eq_self (fun w ↦ χ w * ((w - v) * fU (w - v) * fV v)) v]
    have hG_int : Integrable (Function.uncurry fun w v : ℝ ↦ χ w * ((w - v) * fU (w - v) * fV v))
        (volume.prod volume) := (integrable_conv_sub_prod (measurable_id.mul hfU.measurable)
      hfV.measurable hU1_int hfV.integrable).bdd_mul (hχ.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hχ_bd _))
    rw [← integral_integral_swap hG_int, ← integral_indicator hB]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by by_cases hw : w ∈ B <;> simp [χ, hw])
  exact hLHS.trans hRHS.symm

end ProbabilityTheory
