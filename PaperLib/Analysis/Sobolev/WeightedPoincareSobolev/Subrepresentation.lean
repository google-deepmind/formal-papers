module

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Sobolev Subrepresentation on Bounded Convex Domains and Lorentz Layer-Cake Identity

This module establishes:

1. **Sobolev subrepresentation on bounded convex domains and open cubes**:
   Extending `TauCeti.enorm_sub_setAverage_le_of_convex` via local test-function approximation and
   convex exhaustion to every `u : TauCeti.W1p mu Omega p` (`1 ≤ p < ∞`), and specializing to the
   scale-invariant cube subrepresentation
   `TauCeti.W1p.ae_enorm_sub_setAverage_le_rieszPotential_openCube`.
2. **Layer-cake identity for Lorentz functionals**:
   `MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt` expressing `eLorentzNorm f q p μ ^ p`
   as a radial layer-cake integral of distribution-function powers `μ {y | t < ‖f y‖ₑ} ^ (p / q)`.

## Main declarations

* `TauCeti.W1p.ae_enorm_sub_setAverage_le_rieszPotential_of_convex`,
  `TauCeti.W1p.ae_enorm_sub_setAverage_le_rieszPotential_openCube`.
* `MeasureTheory.eLorentzNorm_rpow_eq_lintegral_meas_lt`.

## References

* Sylvester Eriksson-Bique, Khanh Nguyen, Pekka Koskela, *On Limits at Infinity of Weighted
  Sobolev Functions*, arXiv:2201.10876 (2022) (source licensed under CC BY 4.0).
-/

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace TauCeti

/-! ### Sobolev Subrepresentation on Bounded Convex Domains and Open Cubes -/

section Subrepresentation

private lemma tendsto_lintegral_enorm_sub {E G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup G] {μ : Measure E} {V : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hVpow_top : (μ.restrict V univ) ^ (1 - 1 / p.toReal) ≠ ∞)
    {f : ℕ → Lp G p (μ.restrict V)} {g : Lp G p (μ.restrict V)}
    {h : ℕ → E → G} {h₀ : E → G} (hf : Tendsto f atTop (𝓝 g))
    (hh : ∀ k, f k =ᵐ[μ.restrict V] h k) (hh₀ : g =ᵐ[μ.restrict V] h₀) :
    Tendsto (fun k ↦ ∫⁻ x in V, ‖h k x - h₀ x‖ₑ ∂μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k ↦ eLpNorm (f k - g) p (μ.restrict V)) atTop (𝓝 0) := by
    simpa only [← Lp.eNorm_def, ← ofReal_norm, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hVpow_top))
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hle1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict V)
    (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable (f k - g))
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ENNReal.toReal_one, div_one]
    at hle1
  refine (lintegral_congr_ae ?_).trans_le hle1
  filter_upwards [Lp.coeFn_sub (f k) g, hh k, hh₀] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma ae_enorm_sub_setAverage_le_of_isCompact_closure {Omega V : Opens E} {S' : Set E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E))
    (hVconv : Convex ℝ (V : Set E)) (hVcompact : IsCompact (closure (V : Set E)))
    (hVclosure : closure (V : Set E) ⊆ (Omega : Set E)) (hSV : S' ⊆ (V : Set E))
    (hS'0 : mu S' ≠ 0) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict (V : Set E),
      ‖W1p.value u x - ⨍ y in S', W1p.value u y ∂mu‖ₑ ≤
        ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S' *
          rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have havg : ⨍ y in S', W1p.value u y ∂mu = W1p.value u (0 : E) := by
      rw [show (W1p.value u : E → ℝ) = fun _ ↦ W1p.value u 0 from
        funext fun y ↦ by rw [Subsingleton.elim y 0]]
      exact setAverage_const hS'0 ((measure_mono
        (hSV.trans (subset_closure.trans hVclosure))).trans_lt hb.measure_lt_top).ne _
    filter_upwards with x
    rw [Subsingleton.elim x 0, havg, sub_self, eNorm_zero]; exact zero_le
  have hVsub : (V : Set E) ⊆ (Omega : Set E) := subset_closure.trans hVclosure
  have hVle : V ≤ Omega := SetLike.coe_subset_coe.1 hVsub
  have hVfin : IsFiniteMeasure (mu.restrict (V : Set E)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt ((measure_mono subset_closure).trans_lt
      hVcompact.measure_lt_top)⟩
  have hVb : Bornology.IsBounded (V : Set E) := hb.subset hVsub
  obtain ⟨a, ha_mem, ha_tend⟩ := mem_closure_iff_seq_limit.1
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ (U := V) hp hVcompact hVclosure u)
  choose phi hphi using ha_mem
  set v : W1p mu V p := W1p.restrictL hVle u
  have hv_val : W1p.value v =ᵐ[mu.restrict (V : Set E)] W1p.value u := W1p.value_restrictL_ae hVle u
  have hv_grad : W1p.gradient v =ᵐ[mu.restrict (V : Set E)] W1p.gradient u :=
    W1p.gradient_restrictL_ae hVle u
  have hrm : mu.restrict (V : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono hVsub le_rfl
  have hval_k : ∀ k, W1p.value (a k) =ᵐ[mu.restrict (V : Set E)] fun x ↦ (phi k : E → ℝ) x :=
    fun k ↦ by
      rw [← hphi k]; refine (W1p.value_restrictL_ae hVle _).trans ?_
      rw [W1p.value_ofTestFunctionₗ]
      exact (testFunctionLp_apply_ae (mu := mu) p (phi k)).filter_mono (ae_mono hrm)
  have hgrad_k : ∀ k, W1p.gradient (a k) =ᵐ[mu.restrict (V : Set E)]
      fun x ↦ ∇ (phi k : E → ℝ) x := fun k ↦ by
    rw [← hphi k]; refine (W1p.gradient_restrictL_ae hVle _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact (gradientTestFunctionLp_apply_ae (mu := mu) p (phi k)).filter_mono (ae_mono hrm)
  have htend_val_Lp : Tendsto (fun k ↦ W1p.value (a k)) atTop (𝓝 (W1p.value v)) :=
    ((W1p.value (mu := mu) (Omega := V) (p := p)).continuous.tendsto v).comp ha_tend
  have htend_grad_Lp : Tendsto (fun k ↦ W1p.gradient (a k)) atTop (𝓝 (W1p.gradient v)) :=
    ((W1p.gradient (mu := mu) (Omega := V) (p := p)).continuous.tendsto v).comp ha_tend
  have htend_avg : Tendsto (fun k ↦ ⨍ y in S', W1p.value (a k) y ∂mu) atTop
      (𝓝 (⨍ y in S', W1p.value u y ∂mu)) := by
    have havg_u : ⨍ y in S', W1p.value v y ∂mu = ⨍ y in S', W1p.value u y ∂mu :=
      average_congr (hv_val.filter_mono (ae_mono (Measure.restrict_mono hSV le_rfl)))
    simpa only [Function.comp_def, havg_u] using
      ((W1p.continuous_setAverage_value hSV).tendsto v).comp ha_tend
  have hVmeas_top : mu (V : Set E) ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hVcompact.measure_lt_top).ne
  have hVpow_top : (mu.restrict (V : Set E) univ) ^ (1 - 1 / p.toReal) ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀
      (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)) ENNReal.toReal_nonneg)) hVmeas_top
  have htend_val_1 : Tendsto (fun k ↦ ∫⁻ x in (V : Set E),
      ‖(phi k : E → ℝ) x - W1p.value u x‖ₑ ∂mu) atTop (𝓝 0) :=
    tendsto_lintegral_enorm_sub hVpow_top htend_val_Lp hval_k hv_val
  have hval_meas : ∀ k, AEMeasurable (fun x ↦ ‖(phi k : E → ℝ) x - W1p.value u x‖ₑ)
      (mu.restrict (V : Set E)) := fun k ↦
    (((phi k).contDiff.continuous.aestronglyMeasurable :
      AEStronglyMeasurable _ (mu.restrict (V : Set E))).sub
      ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure hrm)).eNorm
  obtain ⟨ns, hns, hval_ae⟩ :=
    exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral hval_meas htend_val_1
  let n : ℕ := finrank ℝ E
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast finrank_pos
  have htend_grad_1 : Tendsto (fun j ↦ ∫⁻ y in (V : Set E),
      ‖∇ (phi (ns j) : E → ℝ) y - W1p.gradient u y‖ₑ ∂mu) atTop (𝓝 0) :=
    tendsto_lintegral_enorm_sub hVpow_top (htend_grad_Lp.comp hns.tendsto_atTop)
      (fun j ↦ hgrad_k (ns j)) hv_grad
  let errF : ℕ → E → ℝ≥0∞ := fun j y ↦
    (V : Set E).indicator (fun y ↦ ‖∇ (phi (ns j) : E → ℝ) y - W1p.gradient u y‖ₑ) y
  have herrF_meas : ∀ j, AEMeasurable (fun y ↦ ‖errF j y‖ₑ) mu := fun j ↦ by
    have h1 : AEMeasurable (fun y ↦ ‖∇ (phi (ns j) : E → ℝ) y - W1p.gradient u y‖ₑ)
        (mu.restrict (V : Set E)) :=
      (((ContDiff.continuous_gradient (phi (ns j)).contDiff (by simp)).aestronglyMeasurable :
        AEStronglyMeasurable _ (mu.restrict (V : Set E))).sub
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hrm)).eNorm
    simpa only [eNorm_eq_self] using (aemeasurable_indicator_iff V.isOpen.measurableSet).2 h1
  let errPot : ℕ → E → ℝ≥0∞ := fun j x ↦ rieszPotential mu 1 (errF j) x
  have herrPot_meas : ∀ j, AEMeasurable (errPot j) (mu.restrict (V : Set E)) := fun j ↦
    (aemeasurable_rieszPotential (herrF_meas j)).mono_measure Measure.restrict_le_self
  have hpot_L1 : Tendsto (fun j ↦ ∫⁻ x in (V : Set E), errPot j x ∂mu) atTop (𝓝 0) := by
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (((1 : ℝ) / ((n : ℝ)⁻¹)) *
      mu.real (ball (0 : E) 1) ^ (1 - (n : ℝ)⁻¹)) * mu (V : Set E) ^ (n : ℝ)⁻¹
    have hC₁_top : C₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVmeas_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const htend_grad_1 (Or.inr hC₁_top))
      (fun _ ↦ zero_le) fun j ↦ ?_
    have hpot := eLpNorm_setLIntegral_enorm_sub_rpow_mul_le (μ := mu) (p := 1) (q := 1)
      (κ := (n : ℝ)⁻¹) (δ := 0) le_rfl le_rfl (by norm_num) (by positivity)
      (inv_le_one_of_one_le₀ hn1) V.isOpen.measurableSet
      ((aemeasurable_indicator_iff V.isOpen.measurableSet).1 (herrF_meas j))
    have hexp : (n : ℝ) * ((n : ℝ)⁻¹ - 1) = 1 - (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have heq_pot : ∀ x, errPot j x = ∫⁻ y in (V : Set E),
        ‖x - y‖ₑ ^ ((n : ℝ) * ((n : ℝ)⁻¹ - 1)) *
          ‖∇ (phi (ns j) : E → ℝ) y - W1p.gradient u y‖ₑ ∂mu := fun x ↦ by
      dsimp only [errPot, errF]
      rw [rieszPotential_def, ← lintegral_indicator V.isOpen.measurableSet]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ (V : Set E)
      · simp only [hy, indicator_of_mem, eNorm_eq_self, hexp, n]
      · simp only [hy, not_false_eq_true, indicator_of_notMem, eNorm_zero, mul_zero]
    simp_rw [heq_pot]
    have hL1 : AEStronglyMeasurable (fun x ↦ ∫⁻ y in (V : Set E),
        ‖x - y‖ₑ ^ ((n : ℝ) * ((n : ℝ)⁻¹ - 1)) *
          ‖∇ (phi (ns j) : E → ℝ) y - W1p.gradient u y‖ₑ ∂mu) (mu.restrict (V : Set E)) :=
      by simpa only [← heq_pot] using (herrPot_meas j).aestronglyMeasurable
    rw [ENNReal.coe_one, eLpNorm_one_eq_lintegral_eNorm hL1,
      eLpNorm_one_eq_lintegral_eNorm ((aemeasurable_indicator_iff V.isOpen.measurableSet).1
        (herrF_meas j)).aestronglyMeasurable] at hpot
    simp only [eNorm_eq_self, sub_zero, Real.rpow_one] at hpot
    rw [mul_comm C₁] at hpot; exact hpot
  obtain ⟨ms, hms, herrPot_ae⟩ :=
    exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral herrPot_meas hpot_L1
  have hphi_avg : ∀ k, ⨍ y in S', W1p.value (a k) y ∂mu = ⨍ y in S', (phi k : E → ℝ) y ∂mu :=
    fun k ↦ average_congr ((hval_k k).filter_mono (ae_mono (Measure.restrict_mono hSV le_rfl)))
  have hgrad_meas : AEMeasurable (fun y ↦ ‖(V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ) y‖ₑ)
      mu := by
    simpa only [eNorm_eq_self] using (aemeasurable_indicator_iff V.isOpen.measurableSet).2
      ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hrm).eNorm
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet, hval_ae, herrPot_ae] with x hxV hvx hpx
  have hstep : ∀ j, ‖(phi (ns (ms j)) : E → ℝ) x - ⨍ y in S', W1p.value (a (ns (ms j))) y ∂mu‖ₑ ≤
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S' *
        (rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x +
          errPot (ms j) x) := fun j ↦ by
    let k := ns (ms j)
    have hc1 := enorm_sub_setAverage_le_of_convex (μ := mu) V.isOpen hVconv hVb
      ((phi k).contDiff.of_le (by simp)).contDiffOn hxV hSV hS'0
    rw [← hphi_avg k] at hc1
    have hpot_k : ∫⁻ y in (V : Set E), ‖fderiv ℝ (phi k : E → ℝ) y‖ₑ *
          ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂mu ≤
        rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x +
          errPot (ms j) x := by
      have h_eq : ∫⁻ y in (V : Set E), ‖fderiv ℝ (phi k : E → ℝ) y‖ₑ *
            ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂mu =
          rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖∇ (phi k : E → ℝ) y‖ₑ)) x := by
        rw [rieszPotential_def, ← lintegral_indicator V.isOpen.measurableSet]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ (V : Set E)
        · simp only [← ofReal_norm, norm_gradient_eq_norm_fderiv, hy, indicator_of_mem,
            eNorm_eq_self, mul_comm]
        · simp [hy]
      rw [h_eq]
      have htri : ∀ y, (V : Set E).indicator (fun y ↦ ‖∇ (phi k : E → ℝ) y‖ₑ) y ≤
          (V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ) y + errF (ms j) y := fun y ↦ by
        by_cases hy : y ∈ (V : Set E)
        · simp only [indicator_of_mem hy, errF]
          calc ‖∇ (phi k : E → ℝ) y‖ₑ
              = ‖W1p.gradient u y + (∇ (phi k : E → ℝ) y - W1p.gradient u y)‖ₑ := by
                congr 1; abel
            _ ≤ ‖W1p.gradient u y‖ₑ + ‖∇ (phi k : E → ℝ) y - W1p.gradient u y‖ₑ :=
                eNorm_add_le _ _
        · simp [errF, hy]
      calc rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖∇ (phi k : E → ℝ) y‖ₑ)) x
          ≤ rieszPotential mu 1 (fun y ↦
              (V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ) y + errF (ms j) y) x := by
            rw [rieszPotential_def, rieszPotential_def]; refine lintegral_mono fun y ↦ ?_
            gcongr; simp only [eNorm_eq_self]; exact htri y
        _ ≤ _ := by
            dsimp only [errPot]
            simpa only [rieszPotential_def, eNorm_eq_self, Pi.add_apply] using
              rieszPotential_add_le (μ := mu) (α := 1)
                (f := (V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) (g := errF (ms j))
                hgrad_meas x
    have hdiam : diam (V : Set E) ^ finrank ℝ E / finrank ℝ E ≤
        diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E := by
      gcongr; exact Metric.diam_mono hVsub hb
    exact hc1.trans (mul_le_mul' (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hdiam) _)
      hpot_k)
  have htend_lhs : Tendsto (fun j ↦ ‖(phi (ns (ms j)) : E → ℝ) x -
      ⨍ y in S', W1p.value (a (ns (ms j))) y ∂mu‖ₑ) atTop
      (𝓝 ‖W1p.value u x - ⨍ y in S', W1p.value u y ∂mu‖ₑ) := by
    have hvx' : Tendsto (fun j ↦ (phi (ns (ms j)) : E → ℝ) x) atTop (𝓝 (W1p.value u x)) := by
      have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hvx.comp hms.tendsto_atTop)
      exact tendsto_iff_norm_sub_tendsto_zero.2 <| by
        simpa only [Function.comp_def, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
          ENNReal.toReal_zero] using ht
    have havg' := htend_avg.comp (hns.comp hms).tendsto_atTop
    simpa only [← ofReal_norm, Function.comp_def] using ENNReal.tendsto_ofReal
      (hvx'.sub havg').norm
  have htend_rhs : Tendsto (fun j ↦
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S' *
        (rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x +
          errPot (ms j) x)) atTop
      (𝓝 (ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S' *
        rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x)) := by
    have hadd := (tendsto_const_nhds (x :=
      rieszPotential mu 1 ((V : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x)).add hpx
    rw [add_zero] at hadd
    exact ENNReal.Tendsto.const_mul hadd (Or.inr (ENNReal.div_ne_top ENNReal.ofReal_ne_top hS'0))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hstep)

/-- **Sobolev subrepresentation on bounded convex domains.** For `1 ≤ p < ∞`, bounded convex open
`Ω`, null-measurable `S ⊆ Ω` with `mu S ≠ 0`, and `u ∈ W^{1,p}(Ω, μ)`,
`‖W1p.value u x - ⨍ y in S, W1p.value u y‖ₑ ≤ (diam Ω ^ n / n) / μ(S) * I₁(Ω.indicator ‖∇u‖ₑ)(x)`
almost everywhere on `Ω`. -/
public theorem W1p.ae_enorm_sub_setAverage_le_rieszPotential_of_convex {Omega : Opens E}
    {S : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (hSm : NullMeasurableSet S mu)
    (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ ≤
        ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S *
          rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have havg : ⨍ y in S, W1p.value u y ∂mu = W1p.value u (0 : E) := by
      rw [show (W1p.value u : E → ℝ) = fun _ ↦ W1p.value u 0 from
        funext fun y ↦ by rw [Subsingleton.elim y 0]]
      exact setAverage_const hS0 ((measure_mono hS).trans_lt hb.measure_lt_top).ne _
    filter_upwards with x
    rw [Subsingleton.elim x 0, havg, sub_self, eNorm_zero]; exact zero_le
  obtain ⟨V, hVmono, hVopen, hVconv, hVcompact, -, hVclosure, hVunion⟩ :=
    exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq Omega.isOpen hconv
  have hOfin : mu (Omega : Set E) ≠ ∞ := hb.measure_lt_top.ne
  have hSfin : mu S ≠ ∞ := ne_top_of_le_ne_top hOfin (measure_mono hS)
  have hSRpos : 0 < mu.real S := ENNReal.toReal_pos hS0 hSfin
  have hSV : S ⊆ ⋃ m, V m := hVunion ▸ hS
  have hmeasR : Tendsto (fun m ↦ mu.real (S ∩ V m)) atTop (𝓝 (mu.real S)) :=
    tendsto_measureReal_inter_of_monotone hVmono hSV hSfin
  have hint : IntegrableOn (W1p.value u) S mu := by
    have : IsFiniteMeasure (mu.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
    exact ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hS le_rfl)).integrable
      Fact.out
  have ha : Tendsto (fun m ↦ ⨍ y in S ∩ V m, W1p.value u y ∂mu) atTop
      (𝓝 (⨍ y in S, W1p.value u y ∂mu)) :=
    tendsto_setAverage_inter_of_monotone hVmono hSV
      (fun m ↦ hSm.inter (hVopen m).measurableSet.nullMeasurableSet) hSfin hint
  have hmeas_enn : Tendsto (fun m ↦ mu (S ∩ V m)) atTop (𝓝 (mu S)) := by
    have h1 := ENNReal.tendsto_ofReal hmeasR
    rw [ofReal_measureReal hSfin] at h1
    exact h1.congr' (Eventually.of_forall fun m ↦
      ofReal_measureReal (ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)))
  have hdiam_pos : 0 < diam (Omega : Set E) := by
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hS0
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ (hS hx₀)
    obtain ⟨y, hy⟩ := exists_ne x₀
    have hyx0 : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    let z : E := x₀ + (ε / (2 * ‖y - x₀‖)) • (y - x₀)
    have hzB : z ∈ ball x₀ ε := by
      simp only [z, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / (2 * ‖y - x₀‖))]
      rw [show ε / (2 * ‖y - x₀‖) * ‖y - x₀‖ = ε / 2 by field_simp [hyx0.ne']]
      linarith
    have hdist_xz : dist x₀ z = ε / 2 := by
      simp only [z, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / (2 * ‖y - x₀‖))]
      field_simp [hyx0.ne']
    exact (by linarith : 0 < ε / 2).trans_le
      (hdist_xz.symm.trans_le (Metric.dist_le_diam_of_mem hb (hS hx₀) (hB hzB)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmeasR.eventually (lt_mem_nhds hSRpos))
  have hpiece : ∀ m ≥ N, ∀ᵐ x ∂mu.restrict (V m),
      ‖W1p.value u x - ⨍ y in S ∩ V m, W1p.value u y ∂mu‖ₑ ≤
        ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu (S ∩ V m) *
          rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x := by
    intro m hm
    have hm0 : mu (S ∩ V m) ≠ 0 := fun h0 ↦ by
      have := hN m hm; rw [measureReal_def, h0] at this; simp at this
    refine (ae_enorm_sub_setAverage_le_of_isCompact_closure (V := ⟨V m, hVopen m⟩) hp hb
      (hVconv m) (hVcompact m) (hVclosure m) inter_subset_right hm0 u).mono fun x hx ↦ ?_
    refine hx.trans (mul_le_mul_right ?_ _)
    rw [rieszPotential_def, rieszPotential_def]
    refine lintegral_mono fun y ↦ ?_; gcongr; simp only [eNorm_eq_self]
    exact indicator_le_indicator_of_subset (subset_closure.trans (hVclosure m)) (fun _ ↦ zero_le) y
  have hV_union_N : (Omega : Set E) = ⋃ m : ℕ, V (m + N) := by
    rw [← hVunion]; exact le_antisymm
      (iUnion_subset fun k ↦ subset_iUnion_of_subset k (hVmono (Nat.le_add_right k N)))
      (iUnion_subset fun m ↦ subset_iUnion _ (m + N))
  have hae_all : ∀ᵐ x ∂mu.restrict (Omega : Set E), ∀ m : ℕ, x ∈ V (m + N) →
      ‖W1p.value u x - ⨍ y in S ∩ V (m + N), W1p.value u y ∂mu‖ₑ ≤
        ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu (S ∩ V (m + N)) *
          rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x := by
    rw [ae_all_iff]; intro m
    have hres := hpiece (m + N) (Nat.le_add_left N m)
    rw [ae_restrict_iff' (hVopen (m + N)).measurableSet] at hres
    exact ae_restrict_of_ae hres
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hae_all] with x hxO hxall
  rcases eq_or_ne (rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x)
      ∞ with hpot | hpot
  · have hpos : ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 (div_pos (pow_pos hdiam_pos _)
        (Nat.cast_pos.2 finrank_pos))).ne', hSfin⟩
    rw [hpot, ENNReal.mul_top hpos]; exact le_top
  rw [hV_union_N, mem_iUnion] at hxO; obtain ⟨m₀, hm₀⟩ := hxO
  have hev : ∀ᶠ m in atTop,
      ‖W1p.value u x - ⨍ y in S ∩ V m, W1p.value u y ∂mu‖ₑ ≤
        ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu (S ∩ V m) *
          rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x :=
    eventually_atTop.2 ⟨m₀ + N, fun m hm ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + N := ⟨m - N, by omega⟩
      exact hxall k (hVmono (by omega) hm₀)⟩
  have hlhs : Tendsto (fun m ↦ ‖W1p.value u x - ⨍ y in S ∩ V m, W1p.value u y ∂mu‖ₑ) atTop
      (𝓝 ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ) := by
    simpa only [← ofReal_norm] using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub ha).norm
  have hrhs : Tendsto (fun m ↦
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu (S ∩ V m) *
        rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x) atTop
      (𝓝 (ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S *
        rieszPotential mu 1 ((Omega : Set E).indicator (fun y ↦ ‖W1p.gradient u y‖ₑ)) x)) :=
    ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_div hmeas_enn (Or.inl hSfin))
      (Or.inr hpot)
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- **Scale-invariant Sobolev subrepresentation on open cubes.** -/
public theorem W1p.ae_enorm_sub_setAverage_le_rieszPotential_openCube {n : ℕ}
    (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p volume (openCube c R) p) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (openCube c R : Set _),
      ‖W1p.value u x - ⨍ y in (openCube c R : Set _), W1p.value u y ∂volume‖ₑ ≤
        ENNReal.ofReal ((Real.sqrt n) ^ n / n) *
          rieszPotential volume 1
            ((openCube c R : Set (EuclideanSpace ℝ (Fin n))).indicator
              (fun y ↦ ‖W1p.gradient u y‖ₑ)) x := by
  let Q := openCube c R
  have hQ0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≠ 0 := by
    dsimp only [Q]; rw [volume_openCube c hR]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hsub := W1p.ae_enorm_sub_setAverage_le_rieszPotential_of_convex hp (convex_openCube c R)
    (isBounded_openCube c R) Q.isOpen.measurableSet.nullMeasurableSet Subset.rfl hQ0 u
  have hconst : ENNReal.ofReal (diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^
        finrank ℝ (EuclideanSpace ℝ (Fin n)) / finrank ℝ (EuclideanSpace ℝ (Fin n))) /
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (Q : Set _) ≤
      ENNReal.ofReal ((Real.sqrt n) ^ n / n) := by
    rw [finrank_euclideanSpace_fin, volume_openCube c hR,
      ← ENNReal.ofReal_div_of_pos (by positivity : 0 < (2 * R) ^ n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc diam (Q : Set (EuclideanSpace ℝ (Fin n))) ^ n / n / (2 * R) ^ n
        ≤ (2 * Real.sqrt n * R) ^ n / n / (2 * R) ^ n := by gcongr; exact diam_openCube_le c hR.le
      _ = (Real.sqrt n) ^ n / n := by
          rw [show 2 * Real.sqrt n * R = Real.sqrt n * (2 * R) by ring, mul_pow]
          have h2R0 : (2 * R) ^ n ≠ 0 := pow_ne_zero n (by positivity)
          field_simp [h2R0]
  exact hsub.mono fun x hx ↦ hx.trans (mul_le_mul_left hconst _)

end Subrepresentation

end TauCeti

namespace MeasureTheory

/-! ### Layer-Cake Identity for Lorentz Functionals -/

section LorentzLayerCake

/-- **Layer-cake identity for Lorentz functionals** (`0 < q, p < ∞`). -/
public theorem eLorentzNorm_rpow_eq_lintegral_meas_lt {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) (μ : Measure α) :
    eLorentzNorm f (ENNReal.ofReal q) (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1)) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (p / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  let R : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  have hRm : Measurable R := μ.measurable_decreasingRearrangement _
  rw [eLorentzNorm_eq_lintegral_rpow f hq0 hp0 ENNReal.ofReal_ne_top μ]
  simp_rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le,
    inv_eq_one_div]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hcongr1 : ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ (1 / q) * R s) ^ p *
        (1 / ENNReal.ofReal s) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (p / q - 1)) * R s ^ p :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [one_div (ENNReal.ofReal s), ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs, mul_right_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_neg_one,
        ← Real.rpow_add hs, one_div_mul_eq_div, sub_eq_add_neg]
  have hRp : ∀ s, R s ^ p = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < R s}.indicator (fun t ↦ ENNReal.ofReal (t ^ (p - 1))) t := by
    intro s
    have hI := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := p - 1) (by linarith) one_pos (R s)
    simp only [one_mul, sub_add_cancel, Real.one_rpow, one_div] at hI
    rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one,
      one_mul]
  let G : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (s ^ (p / q - 1)) *
      ({t : ℝ | ENNReal.ofReal t < R s}.indicator (fun t ↦ ENNReal.ofReal (t ^ (p - 1))) t)
  have hGm : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal z.2 < R z.1} :=
      measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_snd)
        (hRm.comp measurable_fst)
    have h1 : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.1 ^ (p / q - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)
    have h2 : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 ^ (p - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)
    have hfun : Function.uncurry G = fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.1 ^ (p / q - 1)) *
        (if ENNReal.ofReal z.2 < R z.1 then ENNReal.ofReal (z.2 ^ (p - 1)) else 0) := by
      ext ⟨s, t⟩; simp [G, indicator_apply]
    rw [hfun]; exact h1.mul (Measurable.ite hset h2 measurable_const)
  rw [hcongr1]
  calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (p / q - 1)) * R s ^ p
      = ENNReal.ofReal p * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G s t ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [hRp s, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), G s t ∂volume ∂volume := by
        congr 1; exact lintegral_lintegral_swap hGm.aemeasurable
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) *
          (ENNReal.ofReal (q / p) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (p / q)) := by
        congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hswap : ∫⁻ s in Ioi (0 : ℝ), G s t ∂volume = ENNReal.ofReal (t ^ (p - 1)) *
            ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal (1 * s) <
              μ {y | ENNReal.ofReal t < ‖f y‖ₑ}}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (p / q - 1))) s := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          dsimp only [G]
          have hiff : ENNReal.ofReal t < R s ↔ ENNReal.ofReal s <
              μ {y | ENNReal.ofReal t < ‖f y‖ₑ} := μ.lt_decreasingRearrangement_iff
          by_cases hlt : ENNReal.ofReal t < R s
          · simp [hlt, hiff.1 hlt, mul_comm]
          · have hnot : ¬ ENNReal.ofReal s < μ {y | ENNReal.ofReal t < ‖f y‖ₑ} :=
              fun h ↦ hlt (hiff.2 h)
            simp [hlt, hnot]
        rw [hswap, TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := p / q - 1)
          (by have := div_pos hp hq; linarith) one_pos _]
        simp only [sub_add_cancel, Real.one_rpow, one_div_div]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p * (ENNReal.ofReal (t ^ (p - 1)) *
                (ENNReal.ofReal (q / p) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (p / q)))
            = ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal p * ENNReal.ofReal (q / p)) *
                (ENNReal.ofReal (t ^ (p - 1)) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (p / q)) :=
              lintegral_congr fun t ↦ by ring
          _ = (ENNReal.ofReal p * ENNReal.ofReal (q / p)) * ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (p - 1)) * μ {y | ENNReal.ofReal t < ‖f y‖ₑ} ^ (p / q) :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                ENNReal.ofReal_ne_top)
          _ = _ := by rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

end LorentzLayerCake

end MeasureTheory
