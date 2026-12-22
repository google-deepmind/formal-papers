module

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Tail Asymptotics for Products and Sums of Pareto Distributions

Exact survival formulas and asymptotic tail equivalences at infinity for products and sums of
independent Pareto random variables `ProbabilityTheory.paretoMeasure t α`.

## Main results

- `ProbabilityTheory.paretoMeasure_real_Ioi`: exact upper tail
  `(paretoMeasure t α).real (Set.Ioi x) = (t / x) ^ α` for `0 < t ≤ x` and `0 < α`.
- `ProbabilityTheory.pareto_mul_real_Ioi`: exact closed-form product survival function
  `(paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 * p.2} =
    x ^ (-α) + α * x ^ (-α) * Real.log x` for `0 < α` and `1 ≤ x`.
- `ProbabilityTheory.pareto_mul_tail_isEquivalent`: logarithmic tail inflation for the product of
  two independent `paretoMeasure 1 α` variables,
  `ℙ(X₁ X₂ > x) ~ α x ^ (-α) log x` as `x → ∞`.
- `ProbabilityTheory.pareto_add_tail_isEquivalent`: subexponential tail equivalence for the sum of
  two independent `paretoMeasure 1 α` variables,
  `ℙ(X₁ + X₂ > x) ~ 2 x ^ (-α)` as `x → ∞`.
- `ProbabilityTheory.pareto_add_mul_tail_isEquivalent`: tail equivalence for `(X₁ + X₂) X₃` where
  `X₁, X₂, X₃` are independent `paretoMeasure 1 α` variables,
  `ℙ((X₁ + X₂) X₃ > x) ~ 2 α x ^ (-α) log x` as `x → ∞`.

## References

* Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Margherita Lalli, *Inhomogeneous random
  graphs with infinite-mean fitness variables*, arXiv:2212.08462 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Real Set Filter Asymptotics

namespace ProbabilityTheory

section Survival

/-- For `0 < t ≤ x` and `0 < α`, the upper tail probability `(paretoMeasure t α).real (Ioi x)`
equals `(t / x) ^ α`. -/
theorem paretoMeasure_real_Ioi {t α x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : t ≤ x) :
    (paretoMeasure t α).real (Ioi x) = (t / x) ^ α := by
  have : IsProbabilityMeasure (paretoMeasure t α) := isProbabilityMeasure_paretoMeasure ht hα
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq ht hα x, ite_eq_right (not_lt.mpr hx)]
  ring

private lemma paretoMeasure_real_Ioi_of_lt {t α x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : x < t) :
    (paretoMeasure t α).real (Ioi x) = 1 := by
  have : IsProbabilityMeasure (paretoMeasure t α) := isProbabilityMeasure_paretoMeasure ht hα
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq ht hα x, ite_eq_left hx, sub_zero]

end Survival

section Helpers

private lemma measureReal_prod_apply_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ y, μ.real ((fun x ↦ (x, y)) ⁻¹' s) ∂ν := by
  rw [measureReal_def, Measure.prod_apply_symm hs]
  have hmeas : Measurable fun y ↦ μ.real ((fun x ↦ (x, y)) ⁻¹' s) :=
    (measurable_measure_prodMk_right hs).ennreal_toReal
  have hnonneg : 0 ≤ᵐ[ν] fun y ↦ μ.real ((fun x ↦ (x, y)) ⁻¹' s) :=
    ae_of_all _ fun _ ↦ measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

private lemma measureReal_prod_prod (μ : Measure ℝ) (ν : Measure ℝ) [SFinite ν] (s t : Set ℝ) :
    (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma measurableSet_mul_gt (x : ℝ) : MeasurableSet {p : ℝ × ℝ | x < p.1 * p.2} :=
  (isOpen_lt continuous_const (continuous_fst.mul continuous_snd)).measurableSet

private lemma measurableSet_add_mul_gt (x : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × ℝ | x < (p.1.1 + p.1.2) * p.2} :=
  (isOpen_lt continuous_const
    (((continuous_fst.comp continuous_fst).add
      (continuous_snd.comp continuous_fst)).mul continuous_snd)).measurableSet

private lemma paretoMeasure_one_real_Ici_one {α : ℝ} (hα : 0 < α) :
    (paretoMeasure 1 α).real (Ici 1) = 1 := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hcompl : (paretoMeasure 1 α) (Ici (1 : ℝ))ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  have h := probReal_compl_eq_one_sub (μ := paretoMeasure 1 α) (s := Ici (1 : ℝ)) measurableSet_Ici
  rw [measureReal_def, hcompl, ENNReal.toReal_zero] at h
  linarith

private lemma integral_paretoPDFReal_mul_eq_Ioi {α : ℝ} (f : ℝ → ℝ) :
    ∫ w, paretoPDFReal 1 α w * f w = ∫ w in Ioi 1, α * w ^ (-(α + 1)) * f w := by
  have hcompl : ∀ w ∈ (Ici (1 : ℝ))ᶜ, paretoPDFReal 1 α w * f w = 0 := by
    intro w hw
    rw [mem_compl_iff, mem_Ici, not_le] at hw
    simp [paretoPDFReal, not_le.mpr hw]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [mem_Ioi] at hw
  simp [paretoPDFReal, hw.le]

private lemma integrableOn_Ioi1_pareto_mul {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ w, 0 ≤ f w) (hf_le : ∀ w, f w ≤ 1) :
    IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * f w) (Ioi 1) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h_one : Integrable (fun w ↦ paretoPDFReal 1 α w * (1 : ℝ)) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_paretoMeasure_iff zero_le_one hα.le).mp
        (integrable_const (1 : ℝ))
  have h_all : Integrable (fun w ↦ paretoPDFReal 1 α w * f w) := by
    refine h_one.mono' ((measurable_paretoPDFReal 1 α).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (mul_nonneg (paretoPDFReal_nonneg zero_le_one hα.le w) (hf_nonneg w))]
    exact mul_le_mul_of_nonneg_left (hf_le w) (paretoPDFReal_nonneg zero_le_one hα.le w)
  refine h_all.integrableOn.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hw
  simp [paretoPDFReal, hw.le]

private lemma integral_Ioi_pareto_tail {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ w in Ioi c, α * w ^ (-(α + 1)) = c ^ (-α) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc]
  have h1 : -(α + 1) + 1 = -α := by ring
  rw [h1]
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hα_ne]

private lemma integral_Ioc_pareto_mul_rpow {α x c : ℝ} (hx0 : 0 < x) (hc : 1 ≤ c) :
    ∫ w in Ioc 1 c, α * w ^ (-(α + 1)) * (x / w) ^ (-α) = α * x ^ (-α) * Real.log c := by
  have hcongr : EqOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * (x / w) ^ (-α))
      (fun w : ℝ ↦ (α * x ^ (-α)) * w⁻¹) (Ioc 1 c) := by
    intro w hw
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    dsimp only
    rw [div_rpow hx0.le hw0.le, div_eq_mul_inv, ← rpow_neg hw0.le, neg_neg]
    have hexp : -(α + 1) + α = -1 := by ring
    have h1 : w ^ (-(α + 1)) * w ^ α = w⁻¹ := by rw [← rpow_add hw0, hexp, rpow_neg_one]
    calc α * w ^ (-(α + 1)) * (x ^ (-α) * w ^ α)
        = (α * x ^ (-α)) * (w ^ (-(α + 1)) * w ^ α) := by ring
      _ = (α * x ^ (-α)) * w⁻¹ := by rw [h1]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hc),
    div_one]

private lemma tendsto_log_div_self {M : ℝ} (hM : 0 < M) :
    Tendsto (fun x : ℝ ↦ Real.log (x / M) / Real.log x) atTop (𝓝 1) := by
  have heq : ∀ᶠ x : ℝ in atTop,
      Real.log (x / M) / Real.log x = 1 - Real.log M * (Real.log x)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.log_div hx0.ne' hM.ne']
    field_simp [hlogx]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h0 : Tendsto (fun x : ℝ ↦ Real.log M * (Real.log x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log M)
  simpa using tendsto_const_nhds.sub h0

end Helpers

section ProductTail

/-- For `0 < α` and `1 ≤ x`, the survival function of the product of two independent
`paretoMeasure 1 α` random variables has the exact closed form
`x ^ (-α) + α * x ^ (-α) * Real.log x`. -/
theorem pareto_mul_real_Ioi {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 * p.2} =
      x ^ (-α) + α * x ^ (-α) * Real.log x := by
  set μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [measureReal_prod_apply_symm μ μ (measurableSet_mul_gt x)]
  have hpre : ∀ w : ℝ, (fun y ↦ (y, w)) ⁻¹' {p : ℝ × ℝ | x < p.1 * p.2} = {y : ℝ | x < y * w} :=
    fun _ ↦ rfl
  simp_rw [hpre]
  rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le]
  simp only [smul_eq_mul]
  have hmeas_tail : Measurable fun w : ℝ ↦ μ.real {y : ℝ | x < y * w} := by
    change Measurable fun w : ℝ ↦ μ.real ((fun y ↦ (y, w)) ⁻¹' {p : ℝ × ℝ | x < p.1 * p.2})
    exact (measurable_measure_prodMk_right (measurableSet_mul_gt x)).ennreal_toReal
  have hint_Ioi1 := integrableOn_Ioi1_pareto_mul hα (fun w ↦ μ.real {y : ℝ | x < y * w})
    hmeas_tail (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  rw [integral_paretoPDFReal_mul_eq_Ioi, ← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union (Ioc_disjoint_Ioi_same (a := 1) (b := x)) measurableSet_Ioi
      (hint_Ioi1.mono_set fun _ hw ↦ hw.1) (hint_Ioi1.mono_set (Ioi_subset_Ioi hx))]
  have h_left : ∫ w in Ioc 1 x, α * w ^ (-(α + 1)) * μ.real {y : ℝ | x < y * w} =
      α * x ^ (-α) * Real.log x := by
    have hcongr : EqOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * μ.real {y : ℝ | x < y * w})
        (fun w : ℝ ↦ α * w ^ (-(α + 1)) * (x / w) ^ (-α)) (Ioc 1 x) := by
      intro w hw
      have hw0 : 0 < w := zero_lt_one.trans hw.1
      have hset : {y : ℝ | x < y * w} = Ioi (x / w) := by
        ext y; simp only [mem_ofPred_eq, mem_Ioi, div_lt_iff₀ hw0]
      dsimp only
      rw [hset, paretoMeasure_real_Ioi zero_lt_one hα ((one_le_div hw0).mpr hw.2), one_div,
        inv_rpow (div_nonneg hx0.le hw0.le), ← rpow_neg (div_nonneg hx0.le hw0.le)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_Ioc_pareto_mul_rpow hx0 hx]
  have h_right : ∫ w in Ioi x, α * w ^ (-(α + 1)) * μ.real {y : ℝ | x < y * w} = x ^ (-α) := by
    have hcongr : EqOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * μ.real {y : ℝ | x < y * w})
        (fun w : ℝ ↦ α * w ^ (-(α + 1))) (Ioi x) := by
      intro w hw
      rw [mem_Ioi] at hw
      have hw0 : 0 < w := hx0.trans hw
      have hset : {y : ℝ | x < y * w} = Ioi (x / w) := by
        ext y; simp only [mem_ofPred_eq, mem_Ioi, div_lt_iff₀ hw0]
      dsimp only
      rw [hset, paretoMeasure_real_Ioi_of_lt zero_lt_one hα ((div_lt_one hw0).mpr hw), mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_pareto_tail hα hx0]
  rw [h_left, h_right, add_comm]

/-- The upper tail of the product of two independent `paretoMeasure 1 α` random variables is
asymptotically equivalent to `α * x ^ (-α) * Real.log x` as `x → ∞` (Jessen & Mikosch 2006). -/
theorem pareto_mul_tail_isEquivalent {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦
      (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 * p.2}) ~[atTop]
      (fun x : ℝ ↦ α * x ^ (-α) * Real.log x) := by
  have hcongr : (fun x : ℝ ↦
      (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 * p.2}) =ᶠ[atTop]
      (fun x : ℝ ↦ x ^ (-α) + α * x ^ (-α) * Real.log x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact pareto_mul_real_Ioi hα hx
  refine IsEquivalent.congr_left ?_ hcongr.symm
  rw [isEquivalent_iff_tendsto_one]
  · have hratio : (fun x : ℝ ↦
        (x ^ (-α) + α * x ^ (-α) * Real.log x) / (α * x ^ (-α) * Real.log x)) =ᶠ[atTop]
        (fun x : ℝ ↦ (α * Real.log x)⁻¹ + 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      have hpow : x ^ (-α) ≠ 0 := (rpow_pos_of_pos hx0 (-α)).ne'
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp [hα_ne, hpow, hlog]
    refine Tendsto.congr' (EventuallyEq.symm hratio) ?_
    have hlim : Tendsto (fun x : ℝ ↦ (α * Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hα Real.tendsto_log_atTop)
    simpa using hlim.add_const (1 : ℝ)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    exact mul_ne_zero (mul_ne_zero hα.ne' (rpow_pos_of_pos hx0 (-α)).ne') (Real.log_pos hx).ne'

end ProductTail

section SumTail

private lemma pareto_add_real_Ioi_ge {α x : ℝ} (hα : 0 < α) (hx : 2 < x) :
    2 * (x - 1) ^ (-α) - (x - 1) ^ (-α) * (x - 1) ^ (-α) ≤
      (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 + p.2} := by
  set μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hx1 : 1 ≤ x - 1 := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  set A : Set (ℝ × ℝ) := Ioi (x - 1) ×ˢ Ici 1
  set B : Set (ℝ × ℝ) := Ici 1 ×ˢ Ioi (x - 1)
  have hsub : A ∪ B ⊆ {p : ℝ × ℝ | x < p.1 + p.2} := by
    rintro p (hp | hp)
    · simp only [A, mem_prod, mem_Ioi, mem_Ici] at hp; simp only [mem_ofPred_eq]; linarith
    · simp only [B, mem_prod, mem_Ici, mem_Ioi] at hp; simp only [mem_ofPred_eq]; linarith
  have htail : μ.real (Ioi (x - 1)) = (x - 1) ^ (-α) := by
    rw [paretoMeasure_real_Ioi zero_lt_one hα hx1, one_div, inv_rpow hx1_pos.le,
      ← rpow_neg hx1_pos.le]
  have hμA : (μ.prod μ).real A = (x - 1) ^ (-α) := by
    rw [measureReal_prod_prod, htail, paretoMeasure_one_real_Ici_one hα, mul_one]
  have hμB : (μ.prod μ).real B = (x - 1) ^ (-α) := by
    rw [measureReal_prod_prod, paretoMeasure_one_real_Ici_one hα, htail, one_mul]
  have hAB_eq : A ∩ B = Ioi (x - 1) ×ˢ Ioi (x - 1) := by
    ext p; simp only [A, B, mem_inter_iff, mem_prod, mem_Ioi, mem_Ici]
    exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hx1.trans h2.le⟩, ⟨hx1.trans h1.le, h2⟩⟩⟩
  have hμAB : (μ.prod μ).real (A ∩ B) = (x - 1) ^ (-α) * (x - 1) ^ (-α) := by
    rw [hAB_eq, measureReal_prod_prod, htail]
  have hunion : (μ.prod μ).real (A ∪ B) =
      2 * (x - 1) ^ (-α) - (x - 1) ^ (-α) * (x - 1) ^ (-α) := by
    have h := measureReal_union_add_inter (μ := μ.prod μ) (s := A) (t := B)
      (measurableSet_Ici.prod measurableSet_Ioi)
    linarith
  rw [← hunion]
  exact measureReal_mono hsub

private lemma pareto_add_real_Ioi_le {α δ x : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hx : 1 / δ < x) :
    (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 + p.2} ≤
      2 * ((1 - δ) * x) ^ (-α) + (δ * x) ^ (-α) * (δ * x) ^ (-α) := by
  set μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hx0 : 0 < x := (one_div_pos.mpr hδ0).trans hx
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hδx_ge : 1 ≤ δ * x := by
    have h1 : 1 = δ * (1 / δ) := by field_simp [hδ0.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_left hx.le hδ0.le
  have h1δx_ge : 1 ≤ (1 - δ) * x :=
    hδx_ge.trans (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
  have hδx_pos : 0 < δ * x := zero_lt_one.trans_le hδx_ge
  have h1δx_pos : 0 < (1 - δ) * x := zero_lt_one.trans_le h1δx_ge
  set E₁ : Set (ℝ × ℝ) := Ioi ((1 - δ) * x) ×ˢ univ
  set E₂ : Set (ℝ × ℝ) := univ ×ˢ Ioi ((1 - δ) * x)
  set E₃ : Set (ℝ × ℝ) := Ioi (δ * x) ×ˢ Ioi (δ * x)
  have hsub : {p : ℝ × ℝ | x < p.1 + p.2} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    intro p hp; simp only [mem_ofPred_eq] at hp; by_contra hnot
    simp only [E₁, E₂, E₃, mem_union, mem_prod, mem_Ioi, mem_univ, and_true, true_and,
      not_or, not_lt, not_and_or] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3 | h3⟩ <;> linarith
  have htail1 : μ.real (Ioi ((1 - δ) * x)) = ((1 - δ) * x) ^ (-α) := by
    rw [paretoMeasure_real_Ioi zero_lt_one hα h1δx_ge, one_div, inv_rpow h1δx_pos.le,
      ← rpow_neg h1δx_pos.le]
  have htail2 : μ.real (Ioi (δ * x)) = (δ * x) ^ (-α) := by
    rw [paretoMeasure_real_Ioi zero_lt_one hα hδx_ge, one_div, inv_rpow hδx_pos.le,
      ← rpow_neg hδx_pos.le]
  calc (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2}
      ≤ (μ.prod μ).real ((E₁ ∪ E₂) ∪ E₃) := measureReal_mono hsub
    _ ≤ (μ.prod μ).real (E₁ ∪ E₂) + (μ.prod μ).real E₃ := measureReal_union_le _ _
    _ ≤ ((μ.prod μ).real E₁ + (μ.prod μ).real E₂) + (μ.prod μ).real E₃ := by
        gcongr; exact measureReal_union_le E₁ E₂
    _ = 2 * ((1 - δ) * x) ^ (-α) + (δ * x) ^ (-α) * (δ * x) ^ (-α) := by
        simp only [E₁, E₂, E₃, measureReal_prod_prod, htail1, htail2, probReal_univ, mul_one,
          one_mul]; ring

/-- Subexponentiality of Pareto sums: the upper tail of the sum of two independent
`paretoMeasure 1 α` random variables is asymptotically equivalent to `2 * x ^ (-α)` as `x → ∞`. -/
theorem pareto_add_tail_isEquivalent {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦
      (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x < p.1 + p.2}) ~[atTop]
      (fun x : ℝ ↦ 2 * x ^ (-α)) := by
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero two_ne_zero (rpow_pos_of_pos hx (-α)).ne'
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hsub1 : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 (1 : ℝ)) := by
      have heq : ∀ᶠ x : ℝ in atTop, (x - 1) / x = 1 - x⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hrpow1 : Tendsto (fun x : ℝ ↦ ((x - 1) / x) ^ (-α)) atTop (𝓝 1) := by
      have h1 : (1 : ℝ) ^ (-α) = 1 := one_rpow (-α)
      conv_rhs => rw [← h1]
      exact (continuousAt_rpow_const 1 (-α) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))).tendsto.comp hsub1
    have hrem : Tendsto (fun x : ℝ ↦ (x - 1) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    have hlow_lim : Tendsto
        (fun x : ℝ ↦ ((x - 1) / x) ^ (-α) * (1 - (1 / 2) * (x - 1) ^ (-α))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ ↦ 1 - (1 / 2) * (x - 1) ^ (-α)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hrem.const_mul (1 / 2 : ℝ))
      simpa using hrpow1.mul h2
    filter_upwards [hlow_lim.eventually (lt_mem_nhds ha),
      eventually_gt_atTop (2 : ℝ)] with x hlim hx
    have hx0 : 0 < x := by linarith
    have hx1_pos : 0 < x - 1 := by linarith
    have hge := pareto_add_real_Ioi_ge hα hx
    have hden : 0 < 2 * x ^ (-α) := mul_pos two_pos (rpow_pos_of_pos hx0 (-α))
    have hsplit : (2 * (x - 1) ^ (-α) - (x - 1) ^ (-α) * (x - 1) ^ (-α)) / (2 * x ^ (-α)) =
        ((x - 1) / x) ^ (-α) * (1 - (1 / 2) * (x - 1) ^ (-α)) := by
      rw [div_rpow hx1_pos.le hx0.le, rpow_neg hx0.le, rpow_neg hx1_pos.le]
      have h1 : (x - 1) ^ α ≠ 0 := (rpow_pos_of_pos hx1_pos α).ne'
      have h2 : x ^ α ≠ 0 := (rpow_pos_of_pos hx0 α).ne'
      field_simp [h1, h2]
    calc a < ((x - 1) / x) ^ (-α) * (1 - (1 / 2) * (x - 1) ^ (-α)) := hlim
      _ = (2 * (x - 1) ^ (-α) - (x - 1) ^ (-α) * (x - 1) ^ (-α)) / (2 * x ^ (-α)) := hsplit.symm
      _ ≤ (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real
            {p : ℝ × ℝ | x < p.1 + p.2} / (2 * x ^ (-α)) :=
          div_le_div_of_nonneg_right hge hden.le
  · have hcont : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (-α)) 0 :=
      (continuousAt_rpow_const (1 - (0 : ℝ)) (-α) (Or.inl (by norm_num))).comp
        (continuous_const.sub continuous_id).continuousAt
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (b - 1) (sub_pos.mpr hb)
    set δ := min (r / 2) (1 / 4 : ℝ)
    have hδ0 : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_lt : (1 - δ) ^ (-α) < b := by
      have hdist : dist δ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have h := hr hdist
      rw [sub_zero, one_rpow, Real.dist_eq, abs_lt] at h
      linarith [h.2]
    set ε' := b - (1 - δ) ^ (-α)
    have hε' : 0 < ε' := sub_pos.mpr hδ_lt
    have hrem : Tendsto (fun x : ℝ ↦ (1 / 2) * δ ^ (-2 * α) * x ^ (-α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul ((1 / 2) * δ ^ (-2 * α))
    filter_upwards [hrem.eventually (gt_mem_nhds hε'), eventually_gt_atTop (1 / δ)] with x hx_rem hx
    have hx0 : 0 < x := (one_div_pos.mpr hδ0).trans hx
    have hle := pareto_add_real_Ioi_le hα hδ0 hδ1 hx
    have hden : 0 < 2 * x ^ (-α) := mul_pos two_pos (rpow_pos_of_pos hx0 (-α))
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hsplit : (2 * ((1 - δ) * x) ^ (-α) + (δ * x) ^ (-α) * (δ * x) ^ (-α)) / (2 * x ^ (-α)) =
        (1 - δ) ^ (-α) + (1 / 2) * δ ^ (-2 * α) * x ^ (-α) := by
      rw [mul_rpow h1δ_pos.le hx0.le, mul_rpow hδ0.le hx0.le]
      have hpow_x : x ^ (-α) ≠ 0 := (rpow_pos_of_pos hx0 (-α)).ne'
      have hpow_δ : (δ ^ (-α)) ^ 2 = δ ^ (-2 * α) := by
        rw [← rpow_mul_natCast hδ0.le]; congr 1; ring
      calc (2 * ((1 - δ) ^ (-α) * x ^ (-α)) + (δ ^ (-α) * x ^ (-α)) * (δ ^ (-α) * x ^ (-α))) /
              (2 * x ^ (-α))
          = (1 - δ) ^ (-α) + (1 / 2) * (δ ^ (-α)) ^ 2 * x ^ (-α) := by field_simp [hpow_x]
        _ = (1 - δ) ^ (-α) + (1 / 2) * δ ^ (-2 * α) * x ^ (-α) := by rw [hpow_δ]
    calc (paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).real
          {p : ℝ × ℝ | x < p.1 + p.2} / (2 * x ^ (-α))
        ≤ (2 * ((1 - δ) * x) ^ (-α) + (δ * x) ^ (-α) * (δ * x) ^ (-α)) / (2 * x ^ (-α)) :=
          div_le_div_of_nonneg_right hle hden.le
      _ = (1 - δ) ^ (-α) + (1 / 2) * δ ^ (-2 * α) * x ^ (-α) := hsplit
      _ < (1 - δ) ^ (-α) + ε' := by linarith
      _ = b := by simp [ε']

end SumTail

section SumProductTail

private lemma integrableOn_Ioc_pareto_mul_rpow {α c x M : ℝ} (hx0 : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ c * (α * w ^ (-(α + 1)) * (x / w) ^ (-α))) (Ioc 1 (x / M)) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  refine continuousOn_const.mul ((continuousOn_const.mul
    (continuousOn_id.rpow_const fun w hw ↦ Or.inl ?_)).mul
    ((continuousOn_const.div continuousOn_id fun w hw ↦ ?_).rpow_const fun w hw ↦ Or.inl ?_))
  · rw [mem_Icc] at hw; exact (by linarith [hw.1] : (0 : ℝ) < w).ne'
  · rw [mem_Icc] at hw; exact (by linarith [hw.1] : (0 : ℝ) < w).ne'
  · rw [mem_Icc] at hw; exact (div_pos hx0 (by linarith [hw.1] : (0 : ℝ) < w)).ne'

private lemma le_div_of_le_div {x w M : ℝ} (hw0 : 0 < w) (hM_pos : 0 < M) (hw : w ≤ x / M) :
    M ≤ x / w := by
  rw [le_div_iff₀ hw0]
  calc M * w ≤ M * (x / M) := mul_le_mul_of_nonneg_left hw hM_pos.le
    _ = x := mul_div_cancel₀ _ hM_pos.ne'

/-- The upper tail of `(X₁ + X₂) * X₃`, where `X₁, X₂, X₃` are independent `paretoMeasure 1 α`
random variables (`0 < α`), is asymptotically equivalent to `2 * α * x ^ (-α) * Real.log x` as
`x → ∞`. -/
theorem pareto_add_mul_tail_isEquivalent {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦
      ((paretoMeasure 1 α |>.prod (paretoMeasure 1 α)).prod (paretoMeasure 1 α)).real
        {p : (ℝ × ℝ) × ℝ | x < (p.1.1 + p.1.2) * p.2}) ~[atTop]
      (fun x : ℝ ↦ 2 * α * x ^ (-α) * Real.log x) := by
  set μ := paretoMeasure 1 α
  set ν := μ.prod μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure μ μ
  let g : ℝ → ℝ := fun y ↦ ν.real {q : ℝ × ℝ | y < q.1 + q.2}
  have hg_meas : Measurable g := by
    have hopen : IsOpen {p : (ℝ × ℝ) × ℝ | p.2 < p.1.1 + p.1.2} :=
      isOpen_lt continuous_snd
        ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))
    exact (measurable_measure_prodMk_right hopen.measurableSet).ennreal_toReal
  have hg_asymp : Tendsto (fun y : ℝ ↦ g y / (2 * y ^ (-α))) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact mul_ne_zero two_ne_zero (rpow_pos_of_pos hy (-α)).ne')).mp
      (pareto_add_tail_isEquivalent hα)
  have hdecomp : ∀ {x M : ℝ}, 0 < M → M < x →
      IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * g (x / w)) (Ioi 1) ∧
        (ν.prod μ).real {p : (ℝ × ℝ) × ℝ | x < (p.1.1 + p.1.2) * p.2} =
          (∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w)) +
            ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w) := by
    intro x M hM_pos hxM
    have hxM_gt1 : 1 < x / M := (one_lt_div hM_pos).mpr hxM
    have hint_Ioi1 := integrableOn_Ioi1_pareto_mul hα (fun w ↦ g (x / w))
      (hg_meas.comp (measurable_const.div measurable_id)) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    refine ⟨hint_Ioi1, ?_⟩
    rw [measureReal_prod_apply_symm ν μ (measurableSet_add_mul_gt x)]
    have hpre : ∀ w : ℝ, (fun q : ℝ × ℝ ↦ (q, w)) ⁻¹'
        {p : (ℝ × ℝ) × ℝ | x < (p.1.1 + p.1.2) * p.2} = {q : ℝ × ℝ | x < (q.1 + q.2) * w} :=
      fun _ ↦ rfl
    simp_rw [hpre]
    rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le]
    simp only [smul_eq_mul]
    rw [integral_paretoPDFReal_mul_eq_Ioi]
    have hcongr : EqOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * ν.real {q : ℝ × ℝ | x < (q.1 + q.2) * w})
        (fun w : ℝ ↦ α * w ^ (-(α + 1)) * g (x / w)) (Ioi 1) := by
      intro w hw
      rw [mem_Ioi] at hw
      have hw0 : 0 < w := zero_lt_one.trans hw
      have hset : {q : ℝ × ℝ | x < (q.1 + q.2) * w} = {q : ℝ × ℝ | x / w < q.1 + q.2} := by
        ext q; simp only [mem_ofPred_eq, div_lt_iff₀ hw0]
      dsimp only; simp only [g, hset]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← Ioc_union_Ioi_eq_Ioi hxM_gt1.le,
      setIntegral_union (Ioc_disjoint_Ioi_same (a := 1) (b := x / M)) measurableSet_Ioi
        (hint_Ioi1.mono_set fun _ hw ↦ hw.1) (hint_Ioi1.mono_set (Ioi_subset_Ioi hxM_gt1.le))]
  have hsimp_log : ∀ {x M c : ℝ}, 0 < x → 1 < x →
      (2 * c * α * x ^ (-α) * Real.log (x / M)) / (2 * α * x ^ (-α) * Real.log x) =
        c * (Real.log (x / M) / Real.log x) := by
    intro x M c hx0 hx1
    have hα_ne : α ≠ 0 := hα.ne'
    have hxpow_ne : x ^ (-α) ≠ 0 := (rpow_pos_of_pos hx0 (-α)).ne'
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    field_simp [hα_ne, hxpow_ne, hlog_ne]
  have h_ioc_bound : ∀ {x M c : ℝ}, 0 < M → M < x →
      IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * g (x / w)) (Ioc 1 (x / M)) →
      (∀ y : ℝ, M ≤ y → c * y ^ (-α) ≤ g y) →
      c * α * x ^ (-α) * Real.log (x / M) ≤
        ∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w) := by
    intro x M c hM_pos hxM hint_ioc hg_bound
    have hx0 : 0 < x := hM_pos.trans hxM
    have hxM_gt1 : 1 < x / M := (one_lt_div hM_pos).mpr hxM
    have h_eval : ∫ w in Ioc 1 (x / M), c * (α * w ^ (-(α + 1)) * (x / w) ^ (-α)) =
        c * α * x ^ (-α) * Real.log (x / M) := by
      rw [integral_const_mul, integral_Ioc_pareto_mul_rpow hx0 hxM_gt1.le]; ring
    rw [← h_eval]
    refine setIntegral_mono_on (integrableOn_Ioc_pareto_mul_rpow hx0) hint_ioc
      measurableSet_Ioc fun w hw ↦ ?_
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    have hxw_ge : M ≤ x / w := le_div_of_le_div hw0 hM_pos hw.2
    calc c * (α * w ^ (-(α + 1)) * (x / w) ^ (-α))
        = α * w ^ (-(α + 1)) * (c * (x / w) ^ (-α)) := by ring
      _ ≤ α * w ^ (-(α + 1)) * g (x / w) :=
          mul_le_mul_of_nonneg_left (hg_bound (x / w) hxw_ge)
            (mul_nonneg hα.le (rpow_nonneg hw0.le _))
  have h_ioc_bound_up : ∀ {x M c : ℝ}, 0 < M → M < x →
      IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1)) * g (x / w)) (Ioc 1 (x / M)) →
      (∀ y : ℝ, M ≤ y → g y ≤ c * y ^ (-α)) →
      ∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w) ≤
        c * α * x ^ (-α) * Real.log (x / M) := by
    intro x M c hM_pos hxM hint_ioc hg_bound
    have hx0 : 0 < x := hM_pos.trans hxM
    have hxM_gt1 : 1 < x / M := (one_lt_div hM_pos).mpr hxM
    have h_eval : ∫ w in Ioc 1 (x / M), c * (α * w ^ (-(α + 1)) * (x / w) ^ (-α)) =
        c * α * x ^ (-α) * Real.log (x / M) := by
      rw [integral_const_mul, integral_Ioc_pareto_mul_rpow hx0 hxM_gt1.le]; ring
    rw [← h_eval]
    refine setIntegral_mono_on hint_ioc (integrableOn_Ioc_pareto_mul_rpow hx0)
      measurableSet_Ioc fun w hw ↦ ?_
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    have hxw_ge : M ≤ x / w := le_div_of_le_div hw0 hM_pos hw.2
    calc α * w ^ (-(α + 1)) * g (x / w)
        ≤ α * w ^ (-(α + 1)) * (c * (x / w) ^ (-α)) :=
            mul_le_mul_of_nonneg_left (hg_bound (x / w) hxw_ge)
              (mul_nonneg hα.le (rpow_nonneg hw0.le _))
      _ = c * (α * w ^ (-(α + 1)) * (x / w) ^ (-α)) := by ring
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne')
      (rpow_pos_of_pos hx0 (-α)).ne') (Real.log_pos hx).ne'
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set ε := min ((1 - a) / 2) (1 / 2 : ℝ)
    have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr ha)) (by norm_num)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hg_asymp.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
    set M := max M₀ 2
    have hM_pos : 0 < M := by positivity
    have hlog_ratio : Tendsto (fun x : ℝ ↦ (1 - ε) * (Real.log (x / M) / Real.log x))
        atTop (𝓝 (1 - ε)) := by
      simpa using (tendsto_log_div_self hM_pos).const_mul (1 - ε)
    have ha_lt : a < 1 - ε := by have h1 : ε ≤ (1 - a) / 2 := min_le_left _ _; linarith
    filter_upwards [hlog_ratio.eventually (lt_mem_nhds ha_lt),
      eventually_gt_atTop M] with x hx_lim hxM
    have hx0 : 0 < x := hM_pos.trans hxM
    have hx1 : 1 < x := by have : (2 : ℝ) ≤ M := le_max_right _ _; linarith
    have hxM_gt1 : 1 < x / M := (one_lt_div hM_pos).mpr hxM
    obtain ⟨hint_Ioi1, hrepr⟩ := hdecomp hM_pos hxM
    simp only [Pi.div_apply, hrepr]
    have h_tail_nonneg : 0 ≤ ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w) :=
      setIntegral_nonneg measurableSet_Ioi fun w hw ↦
        mul_nonneg (mul_nonneg hα.le (rpow_nonneg (zero_lt_one.trans (hxM_gt1.trans hw)).le _))
          measureReal_nonneg
    have h_low_piece : 2 * (1 - ε) * α * x ^ (-α) * Real.log (x / M) ≤
        ∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w) := by
      refine h_ioc_bound hM_pos hxM (hint_Ioi1.mono_set fun _ hw ↦ hw.1) fun y hy ↦ ?_
      have hy_pos : 0 < y := hM_pos.trans_le hy
      have h1 := (lt_div_iff₀ (mul_pos two_pos (rpow_pos_of_pos hy_pos (-α)))).mp
        (hM₀ y ((le_max_left M₀ 2).trans hy))
      linarith
    have hden_x : 0 < 2 * α * x ^ (-α) * Real.log x :=
      mul_pos (mul_pos (mul_pos two_pos hα) (rpow_pos_of_pos hx0 (-α))) (Real.log_pos hx1)
    calc a < (1 - ε) * (Real.log (x / M) / Real.log x) := hx_lim
      _ = (2 * (1 - ε) * α * x ^ (-α) * Real.log (x / M)) /
            (2 * α * x ^ (-α) * Real.log x) := (hsimp_log hx0 hx1).symm
      _ ≤ (∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w)) /
            (2 * α * x ^ (-α) * Real.log x) :=
          div_le_div_of_nonneg_right h_low_piece hden_x.le
      _ ≤ ((∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w)) +
            ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w)) /
            (2 * α * x ^ (-α) * Real.log x) :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right h_tail_nonneg) hden_x.le
  · set ε := min ((b - 1) / 2) (1 : ℝ)
    have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hb)) zero_lt_one
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hg_asymp.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε)))
    set M := max M₀ 2
    have hM_pos : 0 < M := by positivity
    have hup_lim : Tendsto (fun x : ℝ ↦
        (1 + ε) * (Real.log (x / M) / Real.log x) + M ^ α / (2 * α * Real.log x))
        atTop (𝓝 (1 + ε)) := by
      have hlim1 : Tendsto (fun x : ℝ ↦ (1 + ε) * (Real.log (x / M) / Real.log x))
          atTop (𝓝 (1 + ε)) := by
        simpa using (tendsto_log_div_self hM_pos).const_mul (1 + ε)
      have hlim2 : Tendsto (fun x : ℝ ↦ M ^ α / (2 * α * Real.log x)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ (M ^ α / (2 * α)) * (Real.log x)⁻¹) atTop (𝓝 0) := by
          simpa using
            (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (M ^ α / (2 * α))
        refine h0.congr fun x ↦ ?_; ring
      simpa using hlim1.add hlim2
    have hb_gt : 1 + ε < b := by have h1 : ε ≤ (b - 1) / 2 := min_le_left _ _; linarith
    filter_upwards [hup_lim.eventually (gt_mem_nhds hb_gt),
      eventually_gt_atTop M] with x hx_lim hxM
    have hx0 : 0 < x := hM_pos.trans hxM
    have hx1 : 1 < x := by have : (2 : ℝ) ≤ M := le_max_right _ _; linarith
    have hxM_gt1 : 1 < x / M := (one_lt_div hM_pos).mpr hxM
    obtain ⟨hint_Ioi1, hrepr⟩ := hdecomp hM_pos hxM
    simp only [Pi.div_apply, hrepr]
    have h_up_piece : ∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w) ≤
        2 * (1 + ε) * α * x ^ (-α) * Real.log (x / M) := by
      refine h_ioc_bound_up hM_pos hxM (hint_Ioi1.mono_set fun _ hw ↦ hw.1) fun y hy ↦ ?_
      have hy_pos : 0 < y := hM_pos.trans_le hy
      have h1 := (div_lt_iff₀ (mul_pos two_pos (rpow_pos_of_pos hy_pos (-α)))).mp
        (hM₀ y ((le_max_left M₀ 2).trans hy))
      linarith
    have h_tail_piece : ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w) ≤ M ^ α * x ^ (-α) := by
      have hxM_pos : 0 < x / M := zero_lt_one.trans hxM_gt1
      have h_int_dom : IntegrableOn (fun w : ℝ ↦ α * w ^ (-(α + 1))) (Ioi (x / M)) := by
        simpa using (integrableOn_Ioi1_pareto_mul hα (fun _ ↦ (1 : ℝ)) measurable_const
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)).mono_set (Ioi_subset_Ioi hxM_gt1.le)
      calc ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w)
          ≤ ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) := by
            refine setIntegral_mono_on (hint_Ioi1.mono_set (Ioi_subset_Ioi hxM_gt1.le))
              h_int_dom measurableSet_Ioi fun w hw ↦ ?_
            have hw0 : 0 < w := hxM_pos.trans hw
            simpa using mul_le_mul_of_nonneg_left
              ((measureReal_mono (subset_univ _) (μ := ν)).trans_eq probReal_univ)
              (mul_nonneg hα.le (rpow_nonneg hw0.le _))
        _ = (x / M) ^ (-α) := integral_Ioi_pareto_tail hα hxM_pos
        _ = M ^ α * x ^ (-α) := by
            rw [div_rpow hx0.le hM_pos.le, rpow_neg hM_pos.le, div_inv_eq_mul, mul_comm]
    have hden_x : 0 < 2 * α * x ^ (-α) * Real.log x :=
      mul_pos (mul_pos (mul_pos two_pos hα) (rpow_pos_of_pos hx0 (-α))) (Real.log_pos hx1)
    have hadd_div : (2 * (1 + ε) * α * x ^ (-α) * Real.log (x / M) + M ^ α * x ^ (-α)) /
        (2 * α * x ^ (-α) * Real.log x) =
        (1 + ε) * (Real.log (x / M) / Real.log x) + M ^ α / (2 * α * Real.log x) := by
      rw [add_div, hsimp_log hx0 hx1]
      congr 1
      have hα_ne : α ≠ 0 := hα.ne'
      have hxpow_ne : x ^ (-α) ≠ 0 := (rpow_pos_of_pos hx0 (-α)).ne'
      have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      field_simp [hα_ne, hxpow_ne, hlog_ne]
    calc ((∫ w in Ioc 1 (x / M), α * w ^ (-(α + 1)) * g (x / w)) +
            ∫ w in Ioi (x / M), α * w ^ (-(α + 1)) * g (x / w)) /
            (2 * α * x ^ (-α) * Real.log x)
        ≤ (2 * (1 + ε) * α * x ^ (-α) * Real.log (x / M) + M ^ α * x ^ (-α)) /
            (2 * α * x ^ (-α) * Real.log x) :=
          div_le_div_of_nonneg_right (add_le_add h_up_piece h_tail_piece) hden_x.le
      _ = (1 + ε) * (Real.log (x / M) / Real.log x) + M ^ α / (2 * α * Real.log x) := hadd_div
      _ < b := hx_lim

end SumProductTail

end ProbabilityTheory
