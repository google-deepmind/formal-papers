module

public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Power-Type $f_\alpha$-Divergences and Rényi–Hellinger Bridges

This module develops power-type $f_\alpha$-divergences $D_{f_\alpha}(\mu \Vert \nu)$ for order
$\alpha > 0$ on general measurable spaces, establishes convexity of the generator $f_\alpha$ on
$(0, \infty)$, and proves exact algebraic bridges to `InformationTheory.klDiv`,
`InformationTheory.hellingerIntegral`, and `InformationTheory.renyiDiv`, together with the
finite-alphabet summation formula for $\alpha > 1$.

## Main declarations

* `PaperLib.InformationTheory.fAlphaGen`, `PaperLib.InformationTheory.fAlphaGen_def`,
  `PaperLib.InformationTheory.fAlphaGen_one`, `PaperLib.InformationTheory.convexOn_fAlphaGen`:
  power generator $f_\alpha(x)$ ($1 - x^\alpha$ for $\alpha < 1$, $x \log x$ for $\alpha = 1$,
  $x^\alpha - 1$ for $\alpha > 1$), normalization at $1$, and convexity on $(0, \infty)$ for
  $\alpha > 0$.
* `PaperLib.InformationTheory.fAlphaDiv`, `PaperLib.InformationTheory.fAlphaDiv_def`,
  `PaperLib.InformationTheory.fAlphaDiv_self`,
  `PaperLib.InformationTheory.fAlphaDiv_one_eq_klDiv`,
  `PaperLib.InformationTheory.fAlphaDiv_add_one_eq_hellingerIntegral`,
  `PaperLib.InformationTheory.fAlphaDiv_eq_hellingerIntegral_sub_one`,
  `PaperLib.InformationTheory.fAlphaDiv_fintype_of_one_lt_of_ac`,
  `PaperLib.InformationTheory.fAlphaDiv_fintype_of_one_lt`,
  `PaperLib.InformationTheory.renyiDiv_ofReal_eq_of_one_lt`,
  `PaperLib.InformationTheory.fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one`,
  `PaperLib.InformationTheory.renyiDiv_ofReal_eq_of_lt_one`,
  `PaperLib.InformationTheory.fAlphaDiv_eq_exp_sub_one_of_one_lt`: $f_\alpha$-divergence,
  finite-alphabet summation formula, and exact bridges to `klDiv`, `hellingerIntegral`, and
  `renyiDiv`.

## References

* Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund, *Bounds on the privacy
  amplification of arbitrary channels via the contraction of $f_α$-divergence*, arXiv:2501.11473
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### $f_\alpha$ generator, divergence, and Rényi bridges -/

section FAlphaDivergence

/-- Power-type $f$-divergence generator $f_\alpha(x)$: equal to $1 - x^\alpha$ for $\alpha < 1$,
$x \log x$ for $\alpha = 1$, and $x^\alpha - 1$ for $\alpha > 1$. -/
noncomputable def fAlphaGen (α x : ℝ) : ℝ :=
  if α < 1 then 1 - x ^ α else if α = 1 then x * Real.log x else x ^ α - 1

/-- Definitional unfolding of `fAlphaGen`. -/
theorem fAlphaGen_def (α x : ℝ) :
    fAlphaGen α x =
      if α < 1 then 1 - x ^ α else if α = 1 then x * Real.log x else x ^ α - 1 := by
  rfl

private lemma fAlphaGen_one_uncond (α : ℝ) : fAlphaGen α 1 = 0 := by
  rw [fAlphaGen_def]
  split_ifs <;> simp

/-- Normalization of `fAlphaGen` at `1`: for `0 < α`, `fAlphaGen α 1 = 0`. -/
@[simp, grind =]
theorem fAlphaGen_one {α : ℝ} (_hα : 0 < α) : fAlphaGen α 1 = 0 :=
  fAlphaGen_one_uncond α

private lemma fAlphaGen_eq_of_lt_one {α : ℝ} (hα : α < 1) :
    fAlphaGen α = fun x : ℝ ↦ 1 - x ^ α := by
  ext x
  rw [fAlphaGen_def, ite_eq_left hα]

private lemma fAlphaGen_eq_of_one :
    fAlphaGen 1 = fun x : ℝ ↦ x * Real.log x := by
  ext x
  rw [fAlphaGen_def, ite_eq_right (lt_irrefl (1 : ℝ)), ite_eq_left rfl]

private lemma fAlphaGen_eq_of_one_lt {α : ℝ} (hα : 1 < α) :
    fAlphaGen α = fun x : ℝ ↦ x ^ α - 1 := by
  ext x
  rw [fAlphaGen_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_right hα.ne']

/-- **Convexity of `fAlphaGen`**: for `0 < α`, `fAlphaGen α` is convex on `(0, ∞)`. -/
theorem convexOn_fAlphaGen {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fAlphaGen α) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [fAlphaGen_eq_of_lt_one hlt]
    have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ α) :=
      (strictConcaveOn_rpow hα hlt).concaveOn.subset (Set.Ioi_subset_Ici le_rfl)
        (convex_Ioi (0 : ℝ))
    refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have h := hconc.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h ⊢
    linarith
  · rw [fAlphaGen_eq_of_one]
    exact convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  · rw [fAlphaGen_eq_of_one_lt hgt]
    have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ α) :=
      (convexOn_rpow hgt.le).subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
    refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have h := hcvx.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h ⊢
    linarith

variable {X : Type*} [MeasurableSpace X]

/-- Power-type $f_\alpha$-divergence `D_{f_\alpha}(μ ‖ ν)` defined as `fDiv (fAlphaGen α) μ ν`. -/
noncomputable def fAlphaDiv (α : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  fDiv (fAlphaGen α) μ ν

/-- Definitional unfolding of `fAlphaDiv`. -/
theorem fAlphaDiv_def (α : ℝ) (μ ν : Measure X) :
    fAlphaDiv α μ ν = fDiv (fAlphaGen α) μ ν := by
  rfl

/-- **Self-divergence vanishing**: for any `σ`-finite measure `μ` and real order `α`,
`fAlphaDiv α μ μ = 0`. -/
@[simp, grind =]
theorem fAlphaDiv_self (α : ℝ) (μ : Measure X) [SigmaFinite μ] :
    fAlphaDiv α μ μ = 0 :=
  fDiv_self (fAlphaGen_one_uncond α) μ

/-- **Kullback–Leibler specialization at `α = 1`**: for probability measures `μ` and `ν`,
`fAlphaDiv 1 μ ν = klDiv μ ν`. -/
theorem fAlphaDiv_one_eq_klDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fAlphaDiv 1 μ ν = klDiv μ ν := by
  rw [fAlphaDiv_def, fAlphaGen_eq_of_one, fDiv_mul_log]

private lemma pmf_ac_iff_forall_eq_zero {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P Q : PMF Y) :
    P.toMeasure ≪ Q.toMeasure ↔ ∀ y : Y, Q y = 0 → P y = 0 := by
  have : Fintype Y := Fintype.ofFinite Y
  refine ⟨fun h y hy ↦ ?_, fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_⟩
  · have hQs : Q.toMeasure {y} = 0 := by
      rw [PMF.toMeasure_apply_singleton Q y (measurableSet_singleton y), hy]
    have hPs := h hQs
    rwa [PMF.toMeasure_apply_singleton P y (measurableSet_singleton y)] at hPs
  · rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [PMF.toMeasure_apply_singleton P y (measurableSet_singleton y)]
    refine h y ?_
    rw [← PMF.toMeasure_apply_singleton Q y (measurableSet_singleton y)]
    exact measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hQs

private lemma subgrad_rpow_sub_one {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    α * (t - 1) ≤ t ^ α - 1 := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u ^ α - 1) := by
    rw [← fAlphaGen_eq_of_one_lt hα]
    exact convexOn_fAlphaGen (zero_lt_one.trans hα)
  have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ α - 1) 1 :=
    (Real.differentiableAt_rpow_const_of_ne (p := α) one_ne_zero).sub_const 1
  have hderiv : deriv (fun u : ℝ ↦ u ^ α - 1) 1 = α := by
    rw [deriv_sub_const, Real.deriv_rpow_const]
    simp
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hcvx.slope_le_deriv ht h1 hlt hdiff
    rw [slope_def_field, hderiv] at hsl
    simp only [Real.one_rpow, sub_self, zero_sub] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hsl := hcvx.deriv_le_slope h1 ht hgt hdiff
    rw [slope_def_field, hderiv] at hsl
    simp only [Real.one_rpow, sub_self, sub_zero] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul

private lemma subgrad_one_sub_rpow {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    (-α) * (t - 1) ≤ 1 - t ^ α := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ 1 - u ^ α) := by
    rw [← fAlphaGen_eq_of_lt_one hα₁]
    exact convexOn_fAlphaGen hα₀
  have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ 1 - u ^ α) 1 :=
    (Real.differentiableAt_rpow_const_of_ne (p := α) one_ne_zero).const_sub 1
  have hderiv : deriv (fun u : ℝ ↦ 1 - u ^ α) 1 = -α := by
    simp
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hcvx.slope_le_deriv ht h1 hlt hdiff
    rw [slope_def_field, hderiv] at hsl
    simp only [Real.one_rpow, sub_self, zero_sub] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hsl := hcvx.deriv_le_slope h1 ht hgt hdiff
    rw [slope_def_field, hderiv] at hsl
    simp only [Real.one_rpow, sub_self, sub_zero] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul

private lemma fDivShifted_fAlphaGen_of_one_lt {α : ℝ} (hα : 1 < α) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted (fAlphaGen α) α t = ENNReal.ofReal (t ^ α - α * t + (α - 1)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [fAlphaGen_eq_of_one_lt hα]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [fDivShifted_of_nonpos _ α le_rfl]
    simp only [Real.zero_rpow hα₀.ne', mul_zero, sub_zero, zero_add]
    apply le_antisymm
    · refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_
      have hs0 : 0 < (s : ℝ) := s.property.1
      have hs1 : (s : ℝ) < 1 := s.property.2
      have hrpow : (s : ℝ) ^ α ≤ (s : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le hα.le
      have hmul : (s : ℝ) ≤ α * (s : ℝ) := le_mul_of_one_le_left hs0.le hα.le
      linarith
    · have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ α - 1 - α * (s - 1)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (0 ^ α - 1 - α * (0 - 1)))) := by
        have hcont : ContinuousAt (fun s : ℝ ↦ s ^ α - 1 - α * (s - 1)) 0 :=
          ((continuousAt_id.rpow_const (Or.inr hα₀.le)).sub continuousAt_const).sub
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      rw [Real.zero_rpow hα₀.ne'] at htend
      have hsim : (0 : ℝ) - 1 - α * (0 - 1) = α - 1 := by ring
      rw [hsim] at htend
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal (u.val ^ α - 1 - α * (u.val - 1))) ⟨s, hs⟩
  · rw [fDivShifted_of_pos _ α ht_pos]
    congr 1
    ring

private lemma fDivShifted_fAlphaGen_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted (fAlphaGen α) (-α) t = ENNReal.ofReal (1 - α + α * t - t ^ α) := by
  rw [fAlphaGen_eq_of_lt_one hα₁]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [fDivShifted_of_nonpos _ (-α) le_rfl]
    simp only [Real.zero_rpow hα₀.ne', mul_zero, add_zero, sub_zero]
    apply le_antisymm
    · refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_
      have hs0 : 0 < (s : ℝ) := s.property.1
      have hs1 : (s : ℝ) < 1 := s.property.2
      have hrpow : (s : ℝ) ≤ (s : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le hα₁.le
      have hmul : α * (s : ℝ) ≤ (s : ℝ) := mul_le_of_le_one_left hs0.le hα₁.le
      linarith
    · have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s ^ α - (-α) * (s - 1)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 - 0 ^ α - (-α) * (0 - 1)))) := by
        have hcont : ContinuousAt (fun s : ℝ ↦ 1 - s ^ α - (-α) * (s - 1)) 0 :=
          (continuousAt_const.sub (continuousAt_id.rpow_const (Or.inr hα₀.le))).sub
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      rw [Real.zero_rpow hα₀.ne'] at htend
      have hsim : (1 : ℝ) - 0 - (-α) * (0 - 1) = 1 - α := by ring
      rw [hsim] at htend
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal (1 - u.val ^ α - (-α) * (u.val - 1))) ⟨s, hs⟩
  · rw [fDivShifted_of_pos _ (-α) ht_pos]
    congr 1
    ring

/-- **Rényi–Hellinger bridge (`1 < α`)**: for probability measures `μ` and `ν` and `1 < α`,
`fAlphaDiv α μ ν + 1 = hellingerIntegral α μ ν`. -/
theorem fAlphaDiv_add_one_eq_hellingerIntegral {α : ℝ} (hα : 1 < α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fAlphaDiv α μ ν + 1 = hellingerIntegral α μ ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  by_cases hμν : μ ≪ ν; swap
  · rw [fAlphaDiv_def, fDiv_of_not_ac _ hμν, top_add,
      hellingerIntegral_of_one_lt_of_not_ac hα hμν]
  have hcvx := convexOn_fAlphaGen hα₀
  have hf1 := fAlphaGen_one hα₀
  have ha : ∀ t > 0, α * (t - 1) ≤ fAlphaGen α t := fun t ht ↦ by
    rw [fAlphaGen_eq_of_one_lt hα]
    exact subgrad_rpow_sub_one hα ht
  set r : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_meas : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hr_int : ∫⁻ x, ENNReal.ofReal (α * r x) ∂ν = ENNReal.ofReal α := by
    have hae : (fun x ↦ ENNReal.ofReal (α * r x)) =ᵐ[ν]
        fun x ↦ ENNReal.ofReal α * μ.rnDeriv ν x := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx
      rw [ENNReal.ofReal_mul hα₀.le, ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (μ.measurable_rnDeriv ν),
      Measure.lintegral_rnDeriv hμν, measure_univ, mul_one]
  have h1_int : (1 : ℝ≥0∞) = ∫⁻ _ : X, (1 : ℝ≥0∞) ∂ν := by
    rw [lintegral_const, measure_univ, mul_one]
  have hpt_lhs : ∀ x : X,
      fDivShifted (fAlphaGen α) α (r x) + 1 + ENNReal.ofReal (α * r x) =
        ENNReal.ofReal (r x ^ α + α) := fun x ↦ by
    have hnn_sub : 0 ≤ r x ^ α - α * r x + (α - 1) := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) with hx0 | hx_pos
      · simp [r, ← hx0, Real.zero_rpow hα₀.ne']
        linarith
      · have hsub := subgrad_rpow_sub_one hα hx_pos
        linarith
    have hnn_mul : 0 ≤ α * r x := mul_nonneg hα₀.le ENNReal.toReal_nonneg
    rw [fDivShifted_fAlphaGen_of_one_lt hα ENNReal.toReal_nonneg, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add hnn_sub zero_le_one,
      ← ENNReal.ofReal_add (add_nonneg hnn_sub zero_le_one) hnn_mul]
    congr 1
    ring
  have hlhs : fAlphaDiv α μ ν + 1 + ENNReal.ofReal α =
      ∫⁻ x, ENNReal.ofReal (r x ^ α + α) ∂ν := by
    rw [fAlphaDiv_def, fDiv_eq_lintegral_of_subgrad hcvx hf1 ha hμν]
    conv_lhs => rw [h1_int, ← hr_int]
    have hm1 : Measurable (fun x ↦ fDivShifted (fAlphaGen α) α (r x)) :=
      (measurable_fDivShifted hcvx α).comp hr_meas
    have hm2 : Measurable (fun x ↦ fDivShifted (fAlphaGen α) α (r x) + (1 : ℝ≥0∞)) :=
      hm1.add_const 1
    rw [← lintegral_add_left hm1 (fun _ ↦ (1 : ℝ≥0∞)), ← lintegral_add_left hm2 _]
    exact lintegral_congr hpt_lhs
  have hrhs : hellingerIntegral α μ ν + ENNReal.ofReal α =
      ∫⁻ x, ENNReal.ofReal (r x ^ α + α) ∂ν := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hμν]
    have hae : (fun x ↦ μ.rnDeriv ν x ^ α) =ᵐ[ν] fun x ↦ ENNReal.ofReal (r x ^ α) := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le, ENNReal.ofReal_toReal hx]
    have hα_int : ENNReal.ofReal α = ∫⁻ _ : X, ENNReal.ofReal α ∂ν := by
      rw [lintegral_const, measure_univ, mul_one]
    have hm_pow : Measurable (fun x ↦ ENNReal.ofReal (r x ^ α)) :=
      ENNReal.measurable_ofReal.comp (hr_meas.pow_const α)
    rw [lintegral_congr_ae hae]
    conv_lhs => rw [hα_int]
    rw [← lintegral_add_left hm_pow _]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg α) hα₀.le]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hlhs.trans hrhs.symm)

/-- **Hellinger difference formula (`1 < α`)**: for probability measures `μ` and `ν` and `1 < α`,
`fAlphaDiv α μ ν = hellingerIntegral α μ ν - 1`. -/
theorem fAlphaDiv_eq_hellingerIntegral_sub_one {α : ℝ} (hα : 1 < α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fAlphaDiv α μ ν = hellingerIntegral α μ ν - 1 :=
  ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top (fAlphaDiv_add_one_eq_hellingerIntegral hα μ ν)

/-- **Finite-alphabet formula (`1 < α`, absolutely continuous case)**: for `P, Q : PMF X` with
`∀ x, Q x = 0 → P x = 0` and `1 < α`,
`fAlphaDiv α P.toMeasure Q.toMeasure` equals
`ENNReal.ofReal (∑ x ∈ univ.filter (0 < Q x), Q x * ((P x / Q x) ^ α - 1))`. -/
theorem fAlphaDiv_fintype_of_one_lt_of_ac [Fintype X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    fAlphaDiv α P.toMeasure Q.toMeasure =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
        (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hPQ_ac : P.toMeasure ≪ Q.toMeasure := (pmf_ac_iff_forall_eq_zero P Q).2 hPQ
  have hcvx := convexOn_fAlphaGen hα₀
  have hf1 := fAlphaGen_one hα₀
  have ha : ∀ t > 0, α * (t - 1) ≤ fAlphaGen α t := fun t ht ↦ by
    rw [fAlphaGen_eq_of_one_lt hα]
    exact subgrad_rpow_sub_one hα ht
  rw [fAlphaDiv_def, fDiv_eq_lintegral_of_subgrad hcvx hf1 ha hPQ_ac, lintegral_fintype]
  set S : Finset X := Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ (0 : ℝ) < (Q x).toReal)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
      fDivShifted (fAlphaGen α) α ((P.toMeasure.rnDeriv Q.toMeasure x).toReal) *
        Q.toMeasure {x} = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hQx0 : Q x = 0 :=
      ((ENNReal.toReal_eq_zero_iff (Q x)).mp
        (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) ENNReal.toReal_nonneg)).resolve_right
        (Q.apply_ne_top x)
    rw [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x), hQx0, mul_zero]
  rw [hzero, add_zero]
  have hterm : ∀ x ∈ S,
      fDivShifted (fAlphaGen α) α ((P.toMeasure.rnDeriv Q.toMeasure x).toReal) *
        Q.toMeasure {x} =
        ENNReal.ofReal ((Q x).toReal *
          (((P x).toReal / (Q x).toReal) ^ α - α * ((P x).toReal / (Q x).toReal) + (α - 1))) := by
    intro x hx
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    have hQx_ne : Q.toMeasure {x} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
      exact fun h ↦ by simp [h] at hQx
    have hrn : (P.toMeasure.rnDeriv Q.toMeasure x).toReal = (P x).toReal / (Q x).toReal := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hQx_ne (measure_ne_top Q.toMeasure {x}),
        ENNReal.toReal_div, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    rw [hrn, fDivShifted_fAlphaGen_of_one_lt hα (by positivity),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x),
      ← ENNReal.ofReal_toReal (Q.apply_ne_top x), mul_comm,
      ← ENNReal.ofReal_mul hQx.le, ENNReal.toReal_ofReal hQx.le]
  rw [Finset.sum_congr rfl hterm]
  have hnn : ∀ x ∈ S, 0 ≤ (Q x).toReal *
      (((P x).toReal / (Q x).toReal) ^ α - α * ((P x).toReal / (Q x).toReal) + (α - 1)) := by
    intro x hx
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    refine mul_nonneg hQx.le ?_
    rcases eq_or_lt_of_le (div_nonneg ENNReal.toReal_nonneg hQx.le) with hr0 | hr_pos
    · rw [← hr0, Real.zero_rpow hα₀.ne']
      linarith
    · have hsub := subgrad_rpow_sub_one hα hr_pos
      linarith
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hcancel : ∑ x ∈ S, (Q x).toReal * ((P x).toReal / (Q x).toReal - 1) = 0 := by
    have hpt : ∀ x ∈ S, (Q x).toReal * ((P x).toReal / (Q x).toReal - 1) =
        (P x).toReal - (Q x).toReal := fun x hx ↦ by
      have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
      field_simp [hQx.ne']
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : X ↦ (0 : ℝ) < (Q x).toReal) (fun x : X ↦ (P x).toReal - (Q x).toReal)
    have hz : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
        ((P x).toReal - (Q x).toReal) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hQx0 : Q x = 0 :=
        ((ENNReal.toReal_eq_zero_iff (Q x)).mp
          (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2)
            ENNReal.toReal_nonneg)).resolve_right (Q.apply_ne_top x)
      simp [hQx0, hPQ x hQx0]
    have huniv : ∑ x : X, ((P x).toReal - (Q x).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one, sub_self]
    rw [Finset.sum_congr rfl hpt]
    change ∑ x ∈ S, ((P x).toReal - (Q x).toReal) = 0
    linarith
  have hdecomp : ∀ x ∈ S, (Q x).toReal *
      (((P x).toReal / (Q x).toReal) ^ α - α * ((P x).toReal / (Q x).toReal) + (α - 1)) =
      (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1) -
        α * ((Q x).toReal * ((P x).toReal / (Q x).toReal - 1)) := fun x _ ↦ by
    ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcancel, mul_zero,
    sub_zero]

/-- **Finite-alphabet formula (`1 < α`)**: on a finite measurable space with measurable singletons,
`fAlphaDiv α P.toMeasure Q.toMeasure` equals
`ENNReal.ofReal (∑ x ∈ univ.filter (0 < Q x), Q x * ((P x / Q x) ^ α - 1))` when
`∀ x, Q x = 0 → P x = 0`, and `⊤` otherwise. -/
theorem fAlphaDiv_fintype_of_one_lt [Fintype X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) (P Q : PMF X) :
    fAlphaDiv α P.toMeasure Q.toMeasure =
      @ite ℝ≥0∞ (∀ x : X, Q x = 0 → P x = 0) (Classical.propDecidable _)
        (ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
          (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1)))
        ⊤ := by
  by_cases hPQ : ∀ x : X, Q x = 0 → P x = 0
  · rw [ite_eq_left hPQ, fAlphaDiv_fintype_of_one_lt_of_ac hα P Q hPQ]
  · rw [ite_eq_right hPQ, fAlphaDiv_def,
      fDiv_of_not_ac _ (mt (pmf_ac_iff_forall_eq_zero P Q).1 hPQ)]

/-- **Rényi divergence bridge (`1 < α`)**: for probability measures `μ` and `ν` with
`fAlphaDiv α μ ν ≠ ⊤`, `renyiDiv (ENNReal.ofReal α) μ ν` equals
`ENNReal.ofReal ((α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1))`. -/
theorem renyiDiv_ofReal_eq_of_one_lt {α : ℝ} (hα : 1 < α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : fAlphaDiv α μ ν ≠ ⊤) :
    renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hH_eq : hellingerIntegral α μ ν = fAlphaDiv α μ ν + 1 :=
    (fAlphaDiv_add_one_eq_hellingerIntegral hα μ ν).symm
  have hH_top : hellingerIntegral α μ ν ≠ ⊤ := by
    rw [hH_eq]
    exact ENNReal.add_ne_top.2 ⟨hfin, ENNReal.one_ne_top⟩
  have hH_ne0 : hellingerIntegral α μ ν ≠ 0 :=
    (zero_lt_one.trans_le (one_le_hellingerIntegral (μ := μ) (ν := ν) hα)).ne'
  rw [renyiDiv_ofReal hα₀ hα.ne', ENNReal.log_pos_real hH_ne0 hH_top, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, hH_eq, ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **Subcritical Hellinger sum identity (`0 < α < 1`)**: for probability measures `μ ≪ ν` and
`0 < α < 1`, `fAlphaDiv α μ ν + hellingerIntegral α μ ν = 1`. -/
theorem fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fAlphaDiv α μ ν + hellingerIntegral α μ ν = 1 := by
  have hcvx := convexOn_fAlphaGen hα₀
  have hf1 := fAlphaGen_one hα₀
  have ha : ∀ t > 0, (-α) * (t - 1) ≤ fAlphaGen α t := fun t ht ↦ by
    rw [fAlphaGen_eq_of_lt_one hα₁]
    exact subgrad_one_sub_rpow hα₀ hα₁ ht
  set r : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_meas : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hr_int : ∫⁻ x, ENNReal.ofReal (α * r x) ∂ν = ENNReal.ofReal α := by
    have hae : (fun x ↦ ENNReal.ofReal (α * r x)) =ᵐ[ν]
        fun x ↦ ENNReal.ofReal α * μ.rnDeriv ν x := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx
      rw [ENNReal.ofReal_mul hα₀.le, ENNReal.ofReal_toReal hx]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (μ.measurable_rnDeriv ν),
      Measure.lintegral_rnDeriv hμν, measure_univ, mul_one]
  have hae_pow : (fun x ↦ μ.rnDeriv ν x ^ α) =ᵐ[ν] fun x ↦ ENNReal.ofReal (r x ^ α) := by
    filter_upwards [μ.rnDeriv_ne_top ν] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le, ENNReal.ofReal_toReal hx]
  have hpt_lhs : ∀ x : X,
      fDivShifted (fAlphaGen α) (-α) (r x) + ENNReal.ofReal (r x ^ α) =
        ENNReal.ofReal (1 - α + α * r x) := fun x ↦ by
    have hnn_sub : 0 ≤ 1 - α + α * r x - r x ^ α := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) with hx0 | hx_pos
      · simp [r, ← hx0, Real.zero_rpow hα₀.ne']
        linarith
      · have hsub := subgrad_one_sub_rpow hα₀ hα₁ hx_pos
        linarith
    have hnn_pow : 0 ≤ r x ^ α := Real.rpow_nonneg ENNReal.toReal_nonneg α
    rw [fDivShifted_fAlphaGen_of_lt_one hα₀ hα₁ ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add hnn_sub hnn_pow]
    congr 1
    ring
  have hlhs : fAlphaDiv α μ ν + hellingerIntegral α μ ν =
      ∫⁻ x, ENNReal.ofReal (1 - α + α * r x) ∂ν := by
    rw [fAlphaDiv_def, fDiv_eq_lintegral_of_subgrad hcvx hf1 ha hμν,
      hellingerIntegral_of_pos_of_le_one hα₀ hα₁.le μ ν, lintegral_congr_ae hae_pow]
    have hm1 : Measurable (fun x ↦ fDivShifted (fAlphaGen α) (-α) (r x)) :=
      (measurable_fDivShifted hcvx (-α)).comp hr_meas
    rw [← lintegral_add_left hm1 _]
    exact lintegral_congr hpt_lhs
  have hrhs : (1 : ℝ≥0∞) = ∫⁻ x, ENNReal.ofReal (1 - α + α * r x) ∂ν := by
    have h1_eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - α) + ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα₁.le) hα₀.le, sub_add_cancel, ENNReal.ofReal_one]
    have h1α_int : ENNReal.ofReal (1 - α) = ∫⁻ _ : X, ENNReal.ofReal (1 - α) ∂ν := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [h1_eq, h1α_int, ← hr_int, ← lintegral_add_left measurable_const _]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα₁.le) (mul_nonneg hα₀.le ENNReal.toReal_nonneg)]
  exact hlhs.trans hrhs.symm

/-- **Rényi divergence bridge (`0 < α < 1`)**: for probability measures `μ ≪ ν` and `0 < α < 1`,
`renyiDiv (ENNReal.ofReal α) μ ν` equals
`ENNReal.ofReal ((α - 1)⁻¹ * Real.log (1 - (fAlphaDiv α μ ν).toReal))`. -/
theorem renyiDiv_ofReal_eq_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (1 - (fAlphaDiv α μ ν).toReal)) := by
  have hsum := fAlphaDiv_add_hellingerIntegral_eq_one_of_lt_one hα₀ hα₁ μ ν hμν
  have hf_le : fAlphaDiv α μ ν ≤ 1 := hsum ▸ le_self_add
  have hf_top : fAlphaDiv α μ ν ≠ ⊤ := (hf_le.trans_lt ENNReal.one_lt_top).ne
  have hH_le : hellingerIntegral α μ ν ≤ 1 := hsum ▸ le_add_self
  have hH_top : hellingerIntegral α μ ν ≠ ⊤ := (hH_le.trans_lt ENNReal.one_lt_top).ne
  have hH_ne0 : hellingerIntegral α μ ν ≠ 0 := by
    intro h0
    obtain ⟨S, _, hμS, hνSc⟩ := (hellingerIntegral_eq_zero_iff hα₀.le hα₁.le).1 h0
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (union_compl_self S ▸ measure_union_null hμS (hμν hνSc)))
  have hH_real : (hellingerIntegral α μ ν).toReal = 1 - (fAlphaDiv α μ ν).toReal := by
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hf_top hH_top, ENNReal.toReal_one] at htr
    linarith
  rw [renyiDiv_ofReal hα₀ hα₁.ne, ENNReal.log_pos_real hH_ne0 hH_top, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, hH_real]

/-- **Exponential Rényi representation (`1 < α`)**: for probability measures `μ` and `ν` with
`renyiDiv (ENNReal.ofReal α) μ ν ≠ ⊤` and `1 < α`,
`(fAlphaDiv α μ ν).toReal = Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) μ ν).toReal) - 1`. -/
theorem fAlphaDiv_eq_exp_sub_one_of_one_lt {α : ℝ} (hα : 1 < α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : renyiDiv (ENNReal.ofReal α) μ ν ≠ ⊤) :
    (fAlphaDiv α μ ν).toReal =
      Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) μ ν).toReal) - 1 := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα₀.le, ← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, EReal.exp_coe] at hexp
  have hH_top : hellingerIntegral α μ ν ≠ ⊤ := by
    rw [← hexp]
    exact ENNReal.ofReal_ne_top
  have hsum := fAlphaDiv_add_one_eq_hellingerIntegral hα μ ν
  have hf_top : fAlphaDiv α μ ν ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum
    exact hH_top hsum.symm
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hf_top ENNReal.one_ne_top, ENNReal.toReal_one, ← hexp,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
  linarith

end FAlphaDivergence

end PaperLib.InformationTheory
