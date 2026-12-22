module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Defs

import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Moments.SubGaussian

/-!
# Expected Privacy Loss, Single-Step MGF Bounds, and Pure Mixture Decomposition

This module establishes the single-step analytic foundations for approximate differential privacy
and adaptive advanced composition on arbitrary countably generated measurable spaces:

1. **Symmetric KL and expected privacy loss bound**: for pure $(\varepsilon, 0)$-indistinguishable
   probability measures $P, Q$,
   $$\int \ln \frac{dP}{dQ} \, dP + \int \ln \frac{dQ}{dP} \, dQ
     \le \varepsilon (e^\varepsilon - 1),$$
   yielding $\mathrm{KL}(P \Vert Q) \le \varepsilon (e^\varepsilon - 1)$.
2. **Single-step MGF and tail criteria**: sub-Gaussian moment-generating function bounds for the
   single-step log-likelihood ratio via `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, and the
   two-sided log-likelihood ratio tail-probability criterion for $(\varepsilon, \delta)$-approximate
   indistinguishability.
3. **Approximate-to-pure mixture decomposition**: representation of any
   $(\varepsilon_0, \delta_0)$-indistinguishable pair of probability measures or Markov kernels as
   a $(1 - \delta_0, \delta_0)$-convex mixture with an $(\varepsilon_0, 0)$-indistinguishable core.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.integral_llr_add_symm_le`,
  `InformationTheory.IsApproxIndistinguishable.integral_llr_le_mul_exp_sub_one`,
  `InformationTheory.IsApproxIndistinguishable.toReal_klDiv_le_mul_exp_sub_one`,
  `InformationTheory.IsApproxIndistinguishable.klDiv_le_ofReal_mul_exp_sub_one`:
  expected privacy loss and Kullback--Leibler divergence bounds under pure indistinguishability.
- `InformationTheory.IsApproxIndistinguishable.integral_exp_mul_llr_le`,
  `InformationTheory.isApproxIndistinguishable_of_ae_llr_tail`:
  single-step exponential MGF bound and tail-probability criterion for approximate
  indistinguishability.
- `InformationTheory.approxIndistinguishable_pure_decomposition`,
  `InformationTheory.kernel_approxIndistinguishable_pure_decomposition`:
  measure and kernel approximate-to-pure mixture decompositions.

## References

* Rustem Islamov, Samuel Horvath, Aurelien Lucchi, Peter Richtarik, Eduard Gorbunov, *Double
  Momentum and Error Feedback for Clipping with Fast Rates and Differential Privacy*,
  arXiv:2502.11682 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Symmetric Kullback--Leibler and expected privacy loss bound -/

section ExpectedPrivacyLoss

private lemma sub_one_mul_log_le_of_mem_Icc {ε x : ℝ} (hε : 0 ≤ ε)
    (hx : x ∈ Set.Icc (Real.exp (-ε)) (Real.exp ε)) :
    (x - 1) * Real.log x ≤ ε * (Real.exp ε - 1) := by
  rcases hx with ⟨hlow, hhigh⟩
  have hx_pos : 0 < x := (Real.exp_pos (-ε)).trans_le hlow
  have hexp_sub_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rcases le_total 1 x with hx1 | hx1
  · have h2 : x - 1 ≤ Real.exp ε - 1 := sub_le_sub_right hhigh 1
    have h3 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h4 : Real.log x ≤ ε := (Real.log_le_log hx_pos hhigh).trans_eq (Real.log_exp ε)
    calc
      (x - 1) * Real.log x ≤ (Real.exp ε - 1) * ε := mul_le_mul h2 h4 h3 hexp_sub_nn
      _ = ε * (Real.exp ε - 1) := mul_comm _ _
  · have hneg : (x - 1) * Real.log x = (1 - x) * (-Real.log x) := by ring
    rw [hneg]
    have h1 : 1 - x ≤ 1 - Real.exp (-ε) := sub_le_sub_left hlow 1
    have h1' : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
      have hid : 1 - Real.exp (-ε) = Real.exp (-ε) * (Real.exp ε - 1) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hid]
      exact mul_le_of_le_one_left hexp_sub_nn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
    have h2 : 1 - x ≤ Real.exp ε - 1 := h1.trans h1'
    have h3 : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx1)
    have h4 : -Real.log x ≤ ε := by
      have hlog : -ε ≤ Real.log x :=
        (Real.log_exp (-ε)).symm.trans_le (Real.log_le_log (Real.exp_pos (-ε)) hlow)
      linarith
    calc
      (1 - x) * (-Real.log x) ≤ (Real.exp ε - 1) * ε := mul_le_mul h2 h4 h3 hexp_sub_nn
      _ = ε * (Real.exp ε - 1) := mul_comm _ _

/-- Expected symmetric privacy loss bound: if probability measures $P$ and $Q$ are
$(\varepsilon, 0)$-indistinguishable, then
$\int \ln \frac{dP}{dQ} \, dP + \int \ln \frac{dQ}{dP} \, dQ \le \varepsilon (e^\varepsilon - 1)$.
-/
theorem IsApproxIndistinguishable.integral_llr_add_symm_le {Θ : Type*} [MeasurableSpace Θ]
    {ε : ℝ} {P Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable ε 0 P Q) :
    ∫ y, llr P Q y ∂P + ∫ y, llr Q P y ∂Q ≤ ε * (Real.exp ε - 1) := by
  have hPQ : P ≪ Q := h.absolutelyContinuous
  have hQP : Q ≪ P := h.symm.absolutelyContinuous
  have hε : 0 ≤ ε := h.nonneg_of_zero
  have hintP : Integrable (fun y ↦ (P.rnDeriv Q y).toReal * llr P Q y) Q :=
    (integrable_toReal_rnDeriv_mul_iff hPQ).mpr h.integrable_llr
  have hintQ : Integrable (llr P Q) Q := by
    refine (integrable_const ε).mono' (measurable_llr P Q).aestronglyMeasurable ?_
    filter_upwards [hQP.ae_le h.ae_abs_llr_le] with y hy
    simpa [Real.norm_eq_abs] using hy
  have hP_eq : ∫ y, llr P Q y ∂P = ∫ y, (P.rnDeriv Q y).toReal * llr P Q y ∂Q :=
    (integral_toReal_rnDeriv_mul hPQ).symm
  have hQ_eq : ∫ y, llr Q P y ∂Q = -∫ y, llr P Q y ∂Q := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [neg_llr hQP] with y hy
    have h0 : -llr Q P y = llr P Q y := by simpa using hy
    linarith
  have hsum : ∫ y, llr P Q y ∂P + ∫ y, llr Q P y ∂Q =
      ∫ y, ((P.rnDeriv Q y).toReal - 1) * llr P Q y ∂Q := by
    rw [hP_eq, hQ_eq, ← sub_eq_add_neg, ← integral_sub hintP hintQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    ring
  have hint_sub : Integrable (fun y ↦ ((P.rnDeriv Q y).toReal - 1) * llr P Q y) Q :=
    (hintP.sub hintQ).congr
      (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  rw [hsum]
  calc
    ∫ y, ((P.rnDeriv Q y).toReal - 1) * llr P Q y ∂Q
        ≤ ∫ _ : Θ, ε * (Real.exp ε - 1) ∂Q := by
          refine integral_mono_ae hint_sub (integrable_const _) ?_
          filter_upwards [hQP.ae_le h.ae_toReal_rnDeriv_mem_Icc] with y hy
          simpa [llr_def] using sub_one_mul_log_le_of_mem_Icc hε hy
    _ = ε * (Real.exp ε - 1) := by simp

/-- Expected privacy loss bound: if probability measures $P$ and $Q$ are
$(\varepsilon, 0)$-indistinguishable, then
$\int \ln \frac{dP}{dQ} \, dP \le \varepsilon (e^\varepsilon - 1)$. -/
theorem IsApproxIndistinguishable.integral_llr_le_mul_exp_sub_one {Θ : Type*}
    [MeasurableSpace Θ] {ε : ℝ} {P Q : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable ε 0 P Q) :
    ∫ y, llr P Q y ∂P ≤ ε * (Real.exp ε - 1) := by
  linarith [h.integral_llr_add_symm_le, h.symm.integral_llr_nonneg]

/-- Real Kullback--Leibler divergence bound under $(\varepsilon, 0)$-indistinguishability:
$(\mathrm{KL}(P \Vert Q)).\mathrm{toReal} \le \varepsilon (e^\varepsilon - 1)$. -/
theorem IsApproxIndistinguishable.toReal_klDiv_le_mul_exp_sub_one {Θ : Type*}
    [MeasurableSpace Θ] {ε : ℝ} {P Q : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable ε 0 P Q) :
    (klDiv P Q).toReal ≤ ε * (Real.exp ε - 1) := by
  rw [toReal_klDiv_of_measure_eq h.absolutelyContinuous (by simp)]
  exact h.integral_llr_le_mul_exp_sub_one

/-- Extended Kullback--Leibler divergence bound under $(\varepsilon, 0)$-indistinguishability:
$\mathrm{KL}(P \Vert Q) \le \mathrm{ofReal}(\varepsilon (e^\varepsilon - 1))$. -/
theorem IsApproxIndistinguishable.klDiv_le_ofReal_mul_exp_sub_one {Θ : Type*}
    [MeasurableSpace Θ] {ε : ℝ} {P Q : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable ε 0 P Q) :
    klDiv P Q ≤ ENNReal.ofReal (ε * (Real.exp ε - 1)) := by
  rw [klDiv_of_ac_of_integrable h.absolutelyContinuous h.integrable_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal h.integral_llr_le_mul_exp_sub_one

end ExpectedPrivacyLoss

/-! ### Single-step MGF and tail criteria -/

section SingleStepMGFAndTail

/-- Single-step exponential moment-generating function bound for the log-likelihood ratio of two
$(\varepsilon_0, 0)$-indistinguishable probability measures. -/
theorem IsApproxIndistinguishable.integral_exp_mul_llr_le {Θ : Type*} [MeasurableSpace Θ]
    {ε₀ lam : ℝ} {P Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable ε₀ 0 P Q) (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (lam * llr P Q x) ∂P ≤
      Real.exp (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2) := by
  have hε₀ : 0 ≤ ε₀ := h.nonneg_of_zero
  set m : ℝ := ∫ x, llr P Q x ∂P
  have hIcc : ∀ᵐ x ∂P, llr P Q x ∈ Set.Icc (-ε₀) ε₀ := by
    filter_upwards [h.ae_abs_llr_le] with x hx
    exact abs_le.mp hx
  have hSubG : HasSubgaussianMGF (fun x ↦ llr P Q x - m) ((‖ε₀ - (-ε₀)‖₊ / 2) ^ 2) P :=
    hasSubgaussianMGF_of_mem_Icc (measurable_llr P Q).aemeasurable hIcc
  have hnn : (((‖ε₀ - (-ε₀)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ε₀ ^ 2 := by
    have h2 : ε₀ - (-ε₀) = 2 * ε₀ := by ring
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, h2,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hε₀)]
    ring
  have hmgf : ∫ x, Real.exp (lam * (llr P Q x - m)) ∂P ≤
      Real.exp (ε₀ ^ 2 * lam ^ 2 / 2) := by
    have h1 := hSubG.mgf_le lam
    simp only [mgf, hnn] at h1
    exact h1
  have hm_le : m ≤ ε₀ * (Real.exp ε₀ - 1) := h.integral_llr_le_mul_exp_sub_one
  have hexp_eq : (fun x ↦ Real.exp (lam * llr P Q x)) =
      fun x ↦ Real.exp (lam * m) * Real.exp (lam * (llr P Q x - m)) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_eq, integral_const_mul]
  calc
    Real.exp (lam * m) * ∫ x, Real.exp (lam * (llr P Q x - m)) ∂P
        ≤ Real.exp (lam * (ε₀ * (Real.exp ε₀ - 1))) * Real.exp (ε₀ ^ 2 * lam ^ 2 / 2) := by
          refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hlam))
            hmgf (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (lam * ε₀ * (Real.exp ε₀ - 1) + ε₀ ^ 2 * lam ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- Tail-probability criterion for approximate indistinguishability: if mutually absolutely
continuous probability measures $P$ and $Q$ satisfy
$P\{\ln(dP/dQ) > \varepsilon\} \le \delta$ and $Q\{\ln(dQ/dP) > \varepsilon\} \le \delta$,
then $P \approx_{\varepsilon, \delta} Q$. -/
theorem isApproxIndistinguishable_of_ae_llr_tail {Θ : Type*} [MeasurableSpace Θ] {ε δ : ℝ}
    {P Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hP : P.real {x | ε < llr P Q x} ≤ δ)
    (hQ : Q.real {x | ε < llr Q P x} ≤ δ) :
    IsApproxIndistinguishable ε δ P Q := by
  have hside : ∀ {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ ≪ ν → μ.real {x | ε < llr μ ν x} ≤ δ →
      ∀ E : Set Θ, MeasurableSet E → μ.real E ≤ Real.exp ε * ν.real E + δ := by
    intro μ ν _ _ hμν hμ E hE
    let B : Set Θ := {x | ε < llr μ ν x}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_llr μ ν)
    have hsplit : μ.real E = μ.real (E ∩ B) + μ.real (E \ B) := by
      rw [← measureReal_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
        (hE.diff hB), Set.inter_union_sdiff]
    have hEB : μ.real (E ∩ B) ≤ δ := (measureReal_mono Set.inter_subset_right).trans hμ
    have hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := by
      simpa using (integrable_toReal_rnDeriv_mul_iff hμν (f := fun _ ↦ (1 : ℝ))).mpr
        (integrable_const 1)
    have hEdiff : μ.real (E \ B) ≤ Real.exp ε * ν.real E := by
      have hset : μ.real (E \ B) = ∫ x in E \ B, (μ.rnDeriv ν x).toReal ∂ν := by
        have h1 := setIntegral_toReal_rnDeriv_mul hμν (f := fun _ ↦ (1 : ℝ)) (hE.diff hB)
        simpa [measureReal_def] using h1.symm
      rw [hset]
      have hmono :
          ∫ x in E \ B, (μ.rnDeriv ν x).toReal ∂ν ≤ ∫ _ in E \ B, Real.exp ε ∂ν := by
        refine setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
          (hE.diff hB) fun x hx ↦ ?_
        have hle : llr μ ν x ≤ ε := not_lt.mp hx.2
        by_cases hpos : 0 < (μ.rnDeriv ν x).toReal
        · exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hle)
        · have hzero : (μ.rnDeriv ν x).toReal = 0 :=
            le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
          rw [hzero]
          exact (Real.exp_pos ε).le
      have hconst : ∫ _ in E \ B, Real.exp ε ∂ν = Real.exp ε * ν.real (E \ B) := by
        simp [smul_eq_mul, mul_comm]
      calc
        ∫ x in E \ B, (μ.rnDeriv ν x).toReal ∂ν ≤ Real.exp ε * ν.real (E \ B) :=
          hmono.trans_eq hconst
        _ ≤ Real.exp ε * ν.real E :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset) (Real.exp_pos ε).le
    rw [hsplit]
    linarith
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨hside hPQ hP E hE, hside hQP hQ E hE⟩

end SingleStepMGFAndTail

/-! ### Approximate-to-pure mixture decomposition for kernels and measures -/

section PureDecomposition

private lemma measureReal_withDensity_toNNReal {α Θ : Type*} [MeasurableSpace α]
    [MeasurableSpace Θ] (μ : Kernel α Θ) [IsFiniteKernel μ] {f : α → Θ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a x, 0 ≤ f a x)
    (hf_int : ∀ a, Integrable (f a) (μ a)) (a : α) {E : Set Θ} (hE : MeasurableSet E) :
    (Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) a).real E =
      ∫ x in E, f a x ∂(μ a) := by
  have h_dens_m :
      Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) :=
    hf_meas.real_toNNReal.coe_nnreal_ennreal
  have hof : ENNReal.ofReal (∫ x in E, f a x ∂(μ a)) =
      Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) a E := by
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int a).integrableOn
      (Filter.Eventually.of_forall (hf_nn a)), Kernel.withDensity_apply' μ h_dens_m]
    refine setLIntegral_congr_fun hE fun x _ ↦ (ENNReal.ofNNReal_toNNReal (f a x)).symm
  rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ ↦ hf_nn a x)]

private lemma kernel_withDensity_of_unit_integral {α Θ : Type*} [MeasurableSpace α]
    [MeasurableSpace Θ] (μ : Kernel α Θ) [IsFiniteKernel μ] {f : α → Θ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ a x, 0 ≤ f a x) (hf_int : ∀ a, ∫ x, f a x ∂(μ a) = 1) :
    IsMarkovKernel (Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞))) := by
  have h_dens_m :
      Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) :=
    hf_meas.real_toNNReal.coe_nnreal_ennreal
  refine ⟨fun a ↦ ⟨?_⟩⟩
  rw [Kernel.withDensity_apply' μ h_dens_m, setLIntegral_univ]
  have hf_int_a : Integrable (f a) (μ a) := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hf_int a] at h0
    exact one_ne_zero h0
  have hof : ∫⁻ x, (Real.toNNReal (f a x) : ℝ≥0∞) ∂(μ a) =
      ENNReal.ofReal (∫ x, f a x ∂(μ a)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int_a (Filter.Eventually.of_forall (hf_nn a))]
    exact lintegral_congr fun x ↦ ENNReal.ofNNReal_toNNReal (f a x)
  rw [hof, hf_int a, ENNReal.ofReal_one]

private lemma kernel_rnDeriv_real_pair {α Θ : Type*} [MeasurableSpace α] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated α Θ]
    (κ η : Kernel α Θ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∃ p q : α → Θ → ℝ,
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry q) ∧
      (∀ a x, 0 ≤ p a x ∧ p a x ≤ 1) ∧ (∀ a x, 0 ≤ q a x ∧ q a x ≤ 1) ∧
      (∀ a, Integrable (p a) ((κ + η) a)) ∧ (∀ a, Integrable (q a) ((κ + η) a)) ∧
      Kernel.withDensity (κ + η) (fun a x ↦ (Real.toNNReal (p a x) : ℝ≥0∞)) = κ ∧
      Kernel.withDensity (κ + η) (fun a x ↦ (Real.toNNReal (q a x) : ℝ≥0∞)) = η ∧
      (∀ a {E : Set Θ}, MeasurableSet E →
        (κ a).real E = ∫ x in E, p a x ∂((κ + η) a)) ∧
      (∀ a {E : Set Θ}, MeasurableSet E →
        (η a).real E = ∫ x in E, q a x ∂((κ + η) a)) := by
  let μ : Kernel α Θ := κ + η
  have hp_le : κ ≤ μ := le_add_of_nonneg_right bot_le
  let p : α → Θ → ℝ := fun a x ↦ min 1 (Kernel.rnDerivAux κ μ a x)
  let q : α → Θ → ℝ := fun a x ↦ 1 - p a x
  have hp_meas : Measurable (Function.uncurry p) :=
    measurable_const.min (Kernel.measurable_rnDerivAux κ μ)
  have hq_meas : Measurable (Function.uncurry q) := measurable_const.sub hp_meas
  have hp_nn : ∀ a x, 0 ≤ p a x := fun a x ↦
    le_min zero_le_one (Kernel.rnDerivAux_nonneg hp_le)
  have hp_le1 : ∀ a x, p a x ≤ 1 := fun a x ↦ min_le_left _ _
  have hq_nn : ∀ a x, 0 ≤ q a x := fun a x ↦ sub_nonneg.mpr (hp_le1 a x)
  have hq_le1 : ∀ a x, q a x ≤ 1 := fun a x ↦ sub_le_self 1 (hp_nn a x)
  have hp_ae : ∀ a, p a =ᵐ[μ a] Kernel.rnDerivAux κ μ a := fun a ↦ by
    filter_upwards [Kernel.rnDerivAux_le_one hp_le] with x hx
    exact min_eq_right hx
  have hp_dens_m :
      Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (p a x) : ℝ≥0∞)) :=
    hp_meas.real_toNNReal.coe_nnreal_ennreal
  have hq_dens_m :
      Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (q a x) : ℝ≥0∞)) :=
    hq_meas.real_toNNReal.coe_nnreal_ennreal
  have hκ_wd : Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (p a x) : ℝ≥0∞)) = κ := by
    have hrn_m : Measurable (Function.uncurry fun a x ↦
        (Real.toNNReal (Kernel.rnDerivAux κ μ a x) : ℝ≥0∞)) :=
      (Kernel.measurable_rnDerivAux κ μ).real_toNNReal.coe_nnreal_ennreal
    calc
      Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (p a x) : ℝ≥0∞))
          = Kernel.withDensity μ
              (fun a x ↦ (Real.toNNReal (Kernel.rnDerivAux κ μ a x) : ℝ≥0∞)) := by
            refine Kernel.withDensity_congr_ae μ hp_dens_m hrn_m fun a ↦ ?_
            filter_upwards [hp_ae a] with x hx
            simp [hx]
      _ = κ := Kernel.withDensity_rnDerivAux κ η
  have hη_wd : Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (q a x) : ℝ≥0∞)) = η := by
    have hrn_m : Measurable (Function.uncurry fun a x ↦
        (Real.toNNReal (1 - Kernel.rnDerivAux κ μ a x) : ℝ≥0∞)) :=
      (measurable_const.sub (Kernel.measurable_rnDerivAux κ μ)).real_toNNReal.coe_nnreal_ennreal
    calc
      Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (q a x) : ℝ≥0∞))
          = Kernel.withDensity μ
              (fun a x ↦ (Real.toNNReal (1 - Kernel.rnDerivAux κ μ a x) : ℝ≥0∞)) := by
            refine Kernel.withDensity_congr_ae μ hq_dens_m hrn_m fun a ↦ ?_
            filter_upwards [hp_ae a] with x hx
            simp [q, hx]
      _ = η := Kernel.withDensity_one_sub_rnDerivAux κ η
  have hp_int : ∀ a, Integrable (p a) (μ a) := fun a ↦
    (integrable_const (1 : ℝ)).mono'
      (hp_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hp_nn a x)]
        exact hp_le1 a x)
  have hq_int : ∀ a, Integrable (q a) (μ a) := fun a ↦
    (integrable_const (1 : ℝ)).mono'
      (hq_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hq_nn a x)]
        exact hq_le1 a x)
  refine ⟨p, q, hp_meas, hq_meas, fun a x ↦ ⟨hp_nn a x, hp_le1 a x⟩,
    fun a x ↦ ⟨hq_nn a x, hq_le1 a x⟩, hp_int, hq_int, hκ_wd, hη_wd, ?_, ?_⟩
  · intro a E hE
    conv_lhs => rw [← hκ_wd]
    dsimp only [μ]
    exact measureReal_withDensity_toNNReal (κ + η) hp_meas hp_nn hp_int a hE
  · intro a E hE
    conv_lhs => rw [← hη_wd]
    dsimp only [μ]
    exact measureReal_withDensity_toNNReal (κ + η) hq_meas hq_nn hq_int a hE

private lemma kernel_clipped_mass_lower_bound {Θ : Type*} [MeasurableSpace Θ]
    {ε₀ δ₀ : ℝ} {P Q μ : Measure Θ} [IsProbabilityMeasure P]
    {p q : Θ → ℝ} (hp_m : Measurable p) (hq_m : Measurable q)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_real : ∀ {E : Set Θ}, MeasurableSet E → P.real E = ∫ x in E, p x ∂μ)
    (hq_real : ∀ {E : Set Θ}, MeasurableSet E → Q.real E = ∫ x in E, q x ∂μ)
    (hInd : IsApproxIndistinguishable ε₀ δ₀ P Q) :
    1 - δ₀ ≤ ∫ x, min (p x) (Real.exp ε₀ * q x) ∂μ := by
  let p₀ : Θ → ℝ := fun x ↦ min (p x) (Real.exp ε₀ * q x)
  have hp₀_int : Integrable p₀ μ := by
    have h1 : ∀ x, ‖p₀ x‖ ≤ ‖p x‖ + ‖Real.exp ε₀ * q x‖ := fun x ↦ by
      dsimp only [p₀]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      refine ⟨le_min ?_ ?_, ?_⟩
      · linarith [neg_abs_le (p x), abs_nonneg (Real.exp ε₀ * q x)]
      · linarith [neg_abs_le (Real.exp ε₀ * q x), abs_nonneg (p x)]
      · exact (min_le_left _ _).trans
          ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have hp₀_m : Measurable p₀ := hp_m.min (measurable_const.mul hq_m)
    exact ((hp_int.norm).add (hq_int.const_mul (Real.exp ε₀)).norm).mono'
      hp₀_m.aestronglyMeasurable (Filter.Eventually.of_forall h1)
  let S : Set Θ := {x | Real.exp ε₀ * q x < p x}
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.mul hq_m) hp_m
  have hdiff : ∫ x, (p x - p₀ x) ∂μ = ∫ x in S, (p x - Real.exp ε₀ * q x) ∂μ := by
    have h_eq : (fun x ↦ p x - p₀ x) = S.indicator (fun x ↦ p x - Real.exp ε₀ * q x) := by
      ext x
      by_cases hx : x ∈ S
      · have hx' : Real.exp ε₀ * q x < p x := hx
        simp [S, hx, p₀, min_eq_right hx'.le]
      · have hx' : p x ≤ Real.exp ε₀ * q x := not_lt.mp hx
        simp [S, hx, p₀, min_eq_left hx']
    rw [h_eq, integral_indicator hS]
  have hP1 : ∫ x, p x ∂μ = 1 := by
    simpa [setIntegral_univ] using (hp_real MeasurableSet.univ).symm.trans probReal_univ
  have h1 : 1 - ∫ x, p₀ x ∂μ = P.real S - Real.exp ε₀ * Q.real S := by
    calc
      1 - ∫ x, p₀ x ∂μ = ∫ x, (p x - p₀ x) ∂μ := by rw [← hP1, integral_sub hp_int hp₀_int]
      _ = ∫ x in S, (p x - Real.exp ε₀ * q x) ∂μ := hdiff
      _ = (∫ x in S, p x ∂μ) - Real.exp ε₀ * (∫ x in S, q x ∂μ) := by
          rw [integral_sub hp_int.integrableOn
            (hq_int.const_mul (Real.exp ε₀)).integrableOn, integral_const_mul]
      _ = P.real S - Real.exp ε₀ * Q.real S := by rw [← hp_real hS, ← hq_real hS]
  have hInd_S := (hInd.approxIndistinguishableReal hS).1
  linarith

private lemma convex_ratio_preserve {e t u v : ℝ} (he : 1 ≤ e)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v)
    (huv : u ≤ e * v) (hvu : v ≤ e * u) :
    (1 - t) * u + t * min u v ≤ e * v ∧ v ≤ e * ((1 - t) * u + t * min u v) := by
  have he_pos : 0 < e := lt_of_lt_of_le zero_lt_one he
  have h1 : (1 - t) * u + t * min u v ≤ e * v := by
    calc
      (1 - t) * u + t * min u v ≤ (1 - t) * (e * v) + t * v :=
        add_le_add (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (min_le_right u v) ht0)
      _ ≤ (1 - t) * (e * v) + t * (e * v) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv0 he) ht0)
      _ = e * v := by ring
  have h2 : v ≤ e * ((1 - t) * u + t * min u v) := by
    rcases le_total u v with huv' | hvu'
    · have hmin : min u v = u := min_eq_left huv'
      have hu' : (1 - t) * u + t * min u v = u := by rw [hmin]; ring
      rwa [hu']
    · have hmin : min u v = v := min_eq_right hvu'
      have hv_le : v ≤ (1 - t) * u + t * min u v := by
        rw [hmin]
        calc
          v = (1 - t) * v + t * v := by ring
          _ ≤ (1 - t) * u + t * v :=
            add_le_add (mul_le_mul_of_nonneg_left hvu' (sub_nonneg.mpr ht1)) le_rfl
      exact (le_mul_of_one_le_left hv0 he).trans (mul_le_mul_of_nonneg_left hv_le he_pos.le)
  exact ⟨h1, h2⟩

private lemma kernel_withDensity_linear_combo {α Θ : Type*}
    [MeasurableSpace α] [MeasurableSpace Θ]
    (μ : Kernel α Θ) [IsSFiniteKernel μ] {f f₁ f₂ : α → Θ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf_m : Measurable (Function.uncurry f))
    (hf₁_m : Measurable (Function.uncurry f₁))
    (hf₂_m : Measurable (Function.uncurry f₂))
    (hf₁_nn : ∀ a x, 0 ≤ f₁ a x) (hf₂_nn : ∀ a x, 0 ≤ f₂ a x)
    (heq : ∀ a x, f a x = c₁ * f₁ a x + c₂ * f₂ a x) (a : α) :
    Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) a =
      ENNReal.ofReal c₁ •
          Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f₁ a x) : ℝ≥0∞)) a +
        ENNReal.ofReal c₂ •
          Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f₂ a x) : ℝ≥0∞)) a := by
  have hm : Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) :=
    hf_m.real_toNNReal.coe_nnreal_ennreal
  have hm₁ : Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f₁ a x) : ℝ≥0∞)) :=
    hf₁_m.real_toNNReal.coe_nnreal_ennreal
  have hm₂ : Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f₂ a x) : ℝ≥0∞)) :=
    hf₂_m.real_toNNReal.coe_nnreal_ennreal
  have hm₁_a : Measurable fun x ↦ (Real.toNNReal (f₁ a x) : ℝ≥0∞) :=
    (hf₁_m.comp measurable_prodMk_left).real_toNNReal.coe_nnreal_ennreal
  have hm₂_a : Measurable fun x ↦ (Real.toNNReal (f₂ a x) : ℝ≥0∞) :=
    (hf₂_m.comp measurable_prodMk_left).real_toNNReal.coe_nnreal_ennreal
  ext s hs
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [Kernel.withDensity_apply' μ hm a s, Kernel.withDensity_apply' μ hm₁ a s,
    Kernel.withDensity_apply' μ hm₂ a s, ← lintegral_const_mul _ hm₁_a,
    ← lintegral_const_mul _ hm₂_a, ← lintegral_add_left (hm₁_a.const_mul _)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp only [ENNReal.ofNNReal_toNNReal]
  rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
    ← ENNReal.ofReal_add (mul_nonneg hc₁ (hf₁_nn a x)) (mul_nonneg hc₂ (hf₂_nn a x)), heq a x]

private lemma kernel_withDensity_decomp_core {α Θ : Type*}
    [MeasurableSpace α] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated α Θ]
    {ε₀ δ₀ : ℝ} (κ η : Kernel α Θ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1)
    (hInd : ∀ a, IsApproxIndistinguishable ε₀ δ₀ (κ a) (η a)) :
    ∃ κ' η' κ_rem η_rem : Kernel α Θ,
      IsMarkovKernel κ' ∧ IsMarkovKernel η' ∧
      IsMarkovKernel κ_rem ∧ IsMarkovKernel η_rem ∧
      (∀ a, IsApproxIndistinguishable ε₀ 0 (κ' a) (η' a)) ∧
      (∀ a, κ a = ENNReal.ofReal (1 - δ₀) • κ' a + ENNReal.ofReal δ₀ • κ_rem a) ∧
      (∀ a, η a = ENNReal.ofReal (1 - δ₀) • η' a + ENNReal.ofReal δ₀ • η_rem a) := by
  by_cases hδ1 : δ₀ = 1
  · subst hδ1
    refine ⟨κ, κ, κ, η, inferInstance, inferInstance, inferInstance, inferInstance,
      fun a ↦ isApproxIndistinguishable_refl (κ a) hε₀ le_rfl,
      fun a ↦ by simp, fun a ↦ by simp⟩
  have h1m_pos : 0 < 1 - δ₀ := sub_pos.mpr (lt_of_le_of_ne hδ₁ hδ1)
  let μ : Kernel α Θ := κ + η
  obtain ⟨p, q, hp_m, hq_m, hp_b, hq_b, hp_int, hq_int, hκ_wd, hη_wd, hp_real, hq_real⟩ :=
    kernel_rnDeriv_real_pair κ η
  let e : ℝ := Real.exp ε₀
  have he_ge : 1 ≤ e := Real.one_le_exp hε₀
  have he_pos : 0 < e := Real.exp_pos ε₀
  let p₀ : α → Θ → ℝ := fun a x ↦ min (p a x) (e * q a x)
  let q₀ : α → Θ → ℝ := fun a x ↦ min (q a x) (e * p a x)
  let c : α → Θ → ℝ := fun a x ↦ min (p₀ a x) (q₀ a x)
  have hp₀_m : Measurable (Function.uncurry p₀) := hp_m.min (measurable_const.mul hq_m)
  have hq₀_m : Measurable (Function.uncurry q₀) := hq_m.min (measurable_const.mul hp_m)
  have hc_m : Measurable (Function.uncurry c) := hp₀_m.min hq₀_m
  have hp₀_nn : ∀ a x, 0 ≤ p₀ a x := fun a x ↦
    le_min (hp_b a x).1 (mul_nonneg he_pos.le (hq_b a x).1)
  have hq₀_nn : ∀ a x, 0 ≤ q₀ a x := fun a x ↦
    le_min (hq_b a x).1 (mul_nonneg he_pos.le (hp_b a x).1)
  have hc_nn : ∀ a x, 0 ≤ c a x := fun a x ↦ le_min (hp₀_nn a x) (hq₀_nn a x)
  have hp₀_eq₀ : ∀ a x, p₀ a x ≤ e * q₀ a x := fun a x ↦ by
    rw [show e * q₀ a x = min (e * q a x) (e * (e * p a x)) by
      rw [mul_min_of_nonneg _ _ he_pos.le]]
    refine le_min (min_le_right _ _) ?_
    have h1 : 1 ≤ e * e := by nlinarith
    exact (min_le_left _ _).trans (by nlinarith [(hp_b a x).1])
  have hq₀_ep₀ : ∀ a x, q₀ a x ≤ e * p₀ a x := fun a x ↦ by
    rw [show e * p₀ a x = min (e * p a x) (e * (e * q a x)) by
      rw [mul_min_of_nonneg _ _ he_pos.le]]
    refine le_min (min_le_right _ _) ?_
    have h1 : 1 ≤ e * e := by nlinarith
    exact (min_le_left _ _).trans (by nlinarith [(hq_b a x).1])
  have hint_fn : ∀ (a : α) {g : α → Θ → ℝ}, Measurable (Function.uncurry g) →
      (∀ x, 0 ≤ g a x) → (∀ x, g a x ≤ 1) → Integrable (g a) (μ a) := fun a g hgm hgnn hg1 ↦
    (integrable_const (1 : ℝ)).mono' (hgm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hgnn x)]; exact hg1 x)
  have hp₀_int : ∀ a, Integrable (p₀ a) (μ a) := fun a ↦
    hint_fn a hp₀_m (hp₀_nn a) fun x ↦ (min_le_left _ _).trans (hp_b a x).2
  have hq₀_int : ∀ a, Integrable (q₀ a) (μ a) := fun a ↦
    hint_fn a hq₀_m (hq₀_nn a) fun x ↦ (min_le_left _ _).trans (hq_b a x).2
  have hc_int : ∀ a, Integrable (c a) (μ a) := fun a ↦
    hint_fn a hc_m (hc_nn a) fun x ↦ (min_le_left _ _).trans ((min_le_left _ _).trans (hp_b a x).2)
  let Ip : α → ℝ := fun a ↦ ∫ x, p₀ a x ∂(μ a)
  let Iq : α → ℝ := fun a ↦ ∫ x, q₀ a x ∂(μ a)
  let Ic : α → ℝ := fun a ↦ ∫ x, c a x ∂(μ a)
  have hIp_m : Measurable Ip :=
    hp₀_m.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hIq_m : Measurable Iq :=
    hq₀_m.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hIc_m : Measurable Ic :=
    hc_m.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hIp_lb : ∀ a, 1 - δ₀ ≤ Ip a := fun a ↦
    kernel_clipped_mass_lower_bound (hp_m.comp measurable_prodMk_left)
      (hq_m.comp measurable_prodMk_left) (hp_int a) (hq_int a)
      (hp_real a) (hq_real a) (hInd a)
  have hIq_lb : ∀ a, 1 - δ₀ ≤ Iq a := fun a ↦
    kernel_clipped_mass_lower_bound (hq_m.comp measurable_prodMk_left)
      (hp_m.comp measurable_prodMk_left) (hq_int a) (hp_int a)
      (hq_real a) (hp_real a) (hInd a).symm
  have hIp_1 : ∀ a, Ip a ≤ 1 := fun a ↦
    (integral_mono (hp₀_int a) (hp_int a) fun _ ↦ min_le_left _ _).trans_eq
      (by
        dsimp only [μ]
        simpa [setIntegral_univ] using (hp_real a MeasurableSet.univ).symm.trans probReal_univ)
  have hIc_Ip : ∀ a, Ic a ≤ Ip a := fun a ↦
    integral_mono (hc_int a) (hp₀_int a) fun _ ↦ min_le_left _ _
  have hIc_Iq : ∀ a, Ic a ≤ Iq a := fun a ↦
    integral_mono (hc_int a) (hq₀_int a) fun _ ↦ min_le_right _ _
  let m : α → ℝ := fun a ↦ min (Ip a) (Iq a)
  have hm_m : Measurable m := hIp_m.min hIq_m
  have hm_pos : ∀ a, 1 - δ₀ ≤ m a := fun a ↦ le_min (hIp_lb a) (hIq_lb a)
  have hm_gt : ∀ a, 0 < m a := fun a ↦ lt_of_lt_of_le h1m_pos (hm_pos a)
  have hIc_m_le : ∀ a, Ic a ≤ m a := fun a ↦ le_min (hIc_Ip a) (hIc_Iq a)
  let tp : α → ℝ := fun a ↦ if Ip a ≤ Ic a then 0 else (Ip a - m a) / (Ip a - Ic a)
  let tq : α → ℝ := fun a ↦ if Iq a ≤ Ic a then 0 else (Iq a - m a) / (Iq a - Ic a)
  have htp_m : Measurable tp := Measurable.ite (measurableSet_le hIp_m hIc_m)
    measurable_const ((hIp_m.sub hm_m).div (hIp_m.sub hIc_m))
  have htq_m : Measurable tq := Measurable.ite (measurableSet_le hIq_m hIc_m)
    measurable_const ((hIq_m.sub hm_m).div (hIq_m.sub hIc_m))
  have htp_Icc : ∀ a, tp a ∈ Set.Icc 0 1 := fun a ↦ by
    dsimp only [tp]
    split_ifs with hle
    · exact ⟨le_rfl, zero_le_one⟩
    · have hden : 0 < Ip a - Ic a := sub_pos.mpr (lt_of_not_ge hle)
      exact ⟨div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hden.le,
        (div_le_one hden).mpr (sub_le_sub_left (hIc_m_le a) _)⟩
  have htq_Icc : ∀ a, tq a ∈ Set.Icc 0 1 := fun a ↦ by
    dsimp only [tq]
    split_ifs with hle
    · exact ⟨le_rfl, zero_le_one⟩
    · have hden : 0 < Iq a - Ic a := sub_pos.mpr (lt_of_not_ge hle)
      exact ⟨div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hden.le,
        (div_le_one hden).mpr (sub_le_sub_left (hIc_m_le a) _)⟩
  let p₁ : α → Θ → ℝ := fun a x ↦ (1 - tp a) * p₀ a x + tp a * c a x
  let q₁ : α → Θ → ℝ := fun a x ↦ (1 - tq a) * q₀ a x + tq a * c a x
  have hp₁_m : Measurable (Function.uncurry p₁) :=
    ((measurable_const.sub (htp_m.comp measurable_fst)).mul hp₀_m).add
      ((htp_m.comp measurable_fst).mul hc_m)
  have hq₁_m : Measurable (Function.uncurry q₁) :=
    ((measurable_const.sub (htq_m.comp measurable_fst)).mul hq₀_m).add
      ((htq_m.comp measurable_fst).mul hc_m)
  have hp₁_b : ∀ a x, 0 ≤ p₁ a x ∧ p₁ a x ≤ p₀ a x := fun a x ↦ by
    obtain ⟨ht0, ht1⟩ := htp_Icc a
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp₀_nn a x))
      (mul_nonneg ht0 (hc_nn a x)), ?_⟩
    calc
      p₁ a x ≤ (1 - tp a) * p₀ a x + tp a * p₀ a x :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) ht0)
      _ = p₀ a x := by ring
  have hq₁_b : ∀ a x, 0 ≤ q₁ a x ∧ q₁ a x ≤ q₀ a x := fun a x ↦ by
    obtain ⟨ht0, ht1⟩ := htq_Icc a
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hq₀_nn a x))
      (mul_nonneg ht0 (hc_nn a x)), ?_⟩
    calc
      q₁ a x ≤ (1 - tq a) * q₀ a x + tq a * q₀ a x :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
      _ = q₀ a x := by ring
  have hp₁_int_eq : ∀ a, ∫ x, p₁ a x ∂(μ a) = m a := fun a ↦ by
    rw [integral_add ((hp₀_int a).const_mul _) ((hc_int a).const_mul _),
      integral_const_mul, integral_const_mul]
    change (1 - tp a) * Ip a + tp a * Ic a = m a
    dsimp only [tp]
    split_ifs with hle
    · have hEq : Ip a = Ic a := le_antisymm hle (hIc_Ip a)
      have hmEq : m a = Ip a := le_antisymm (min_le_left _ _) (le_min le_rfl (hEq ▸ hIc_Iq a))
      linarith
    · have hden : Ip a - Ic a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_not_ge hle))
      field_simp [hden]
      ring
  have hq₁_int_eq : ∀ a, ∫ x, q₁ a x ∂(μ a) = m a := fun a ↦ by
    rw [integral_add ((hq₀_int a).const_mul _) ((hc_int a).const_mul _),
      integral_const_mul, integral_const_mul]
    change (1 - tq a) * Iq a + tq a * Ic a = m a
    dsimp only [tq]
    split_ifs with hle
    · have hEq : Iq a = Ic a := le_antisymm hle (hIc_Iq a)
      have hmEq : m a = Iq a := le_antisymm (min_le_right _ _) (le_min (hEq ▸ hIc_Ip a) le_rfl)
      linarith
    · have hden : Iq a - Ic a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_not_ge hle))
      field_simp [hden]
      ring
  have hpq₁_ratio : ∀ a x, p₁ a x ≤ e * q₁ a x ∧ q₁ a x ≤ e * p₁ a x := fun a x ↦ by
    rcases le_total (Ip a) (Iq a) with hle | hge
    · have hm_eq : m a = Ip a := min_eq_left hle
      have htp0 : tp a = 0 := by dsimp only [tp]; split_ifs <;> simp [hm_eq]
      have hp1_eq : p₁ a x = p₀ a x := by dsimp only [p₁]; rw [htp0]; ring
      have hq1_eq : q₁ a x = (1 - tq a) * q₀ a x + tq a * min (q₀ a x) (p₀ a x) := by
        dsimp only [q₁, c]; rw [min_comm (p₀ a x) (q₀ a x)]
      rw [hp1_eq, hq1_eq]
      obtain ⟨ht0, ht1⟩ := htq_Icc a
      exact (convex_ratio_preserve he_ge ht0 ht1 (hp₀_nn a x)
        (hq₀_ep₀ a x) (hp₀_eq₀ a x)).symm
    · have hm_eq : m a = Iq a := min_eq_right hge
      have htq0 : tq a = 0 := by dsimp only [tq]; split_ifs <;> simp [hm_eq]
      have hq1_eq : q₁ a x = q₀ a x := by dsimp only [q₁]; rw [htq0]; ring
      rw [hq1_eq]
      obtain ⟨ht0, ht1⟩ := htp_Icc a
      exact convex_ratio_preserve he_ge ht0 ht1 (hq₀_nn a x)
        (hp₀_eq₀ a x) (hq₀_ep₀ a x)
  let p' : α → Θ → ℝ := fun a x ↦ p₁ a x / m a
  let q' : α → Θ → ℝ := fun a x ↦ q₁ a x / m a
  have hp'_m : Measurable (Function.uncurry p') := hp₁_m.div (hm_m.comp measurable_fst)
  have hq'_m : Measurable (Function.uncurry q') := hq₁_m.div (hm_m.comp measurable_fst)
  have hp'_nn : ∀ a x, 0 ≤ p' a x := fun a x ↦ div_nonneg (hp₁_b a x).1 (hm_gt a).le
  have hq'_nn : ∀ a x, 0 ≤ q' a x := fun a x ↦ div_nonneg (hq₁_b a x).1 (hm_gt a).le
  have hp'_i : ∀ a, Integrable (p' a) (μ a) := fun a ↦ by
    simpa [p', div_eq_mul_inv] using
      ((hp₀_int a).const_mul _ |>.add ((hc_int a).const_mul _)).mul_const (m a)⁻¹
  have hq'_i : ∀ a, Integrable (q' a) (μ a) := fun a ↦ by
    simpa [q', div_eq_mul_inv] using
      ((hq₀_int a).const_mul _ |>.add ((hc_int a).const_mul _)).mul_const (m a)⁻¹
  have hp'_int : ∀ a, ∫ x, p' a x ∂(μ a) = 1 := fun a ↦ by
    simp only [p', div_eq_mul_inv, integral_mul_const, hp₁_int_eq a]
    exact mul_inv_cancel₀ (hm_gt a).ne'
  have hq'_int : ∀ a, ∫ x, q' a x ∂(μ a) = 1 := fun a ↦ by
    simp only [q', div_eq_mul_inv, integral_mul_const, hq₁_int_eq a]
    exact mul_inv_cancel₀ (hm_gt a).ne'
  let κ' : Kernel α Θ := Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (p' a x) : ℝ≥0∞))
  let η' : Kernel α Θ := Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (q' a x) : ℝ≥0∞))
  have hκ'_mk : IsMarkovKernel κ' := kernel_withDensity_of_unit_integral μ hp'_m hp'_nn hp'_int
  have hη'_mk : IsMarkovKernel η' := kernel_withDensity_of_unit_integral μ hq'_m hq'_nn hq'_int
  have hκ'η'_ind : ∀ a, IsApproxIndistinguishable ε₀ 0 (κ' a) (η' a) := fun a ↦ by
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [approxIndistinguishableReal_iff, add_zero, add_zero,
      measureReal_withDensity_toNNReal μ hp'_m hp'_nn hp'_i a hE,
      measureReal_withDensity_toNNReal μ hq'_m hq'_nn hq'_i a hE]
    refine ⟨?_, ?_⟩
    · calc
        ∫ x in E, p' a x ∂(μ a) ≤ ∫ x in E, e * q' a x ∂(μ a) := by
          refine setIntegral_mono_on (hp'_i a).integrableOn
            ((hq'_i a).const_mul e).integrableOn hE
            fun x _ ↦ (div_le_div_of_nonneg_right (hpq₁_ratio a x).1 (hm_gt a).le).trans_eq
              (mul_div_assoc _ _ _)
        _ = e * ∫ x in E, q' a x ∂(μ a) := integral_const_mul _ _
    · calc
        ∫ x in E, q' a x ∂(μ a) ≤ ∫ x in E, e * p' a x ∂(μ a) := by
          refine setIntegral_mono_on (hq'_i a).integrableOn
            ((hp'_i a).const_mul e).integrableOn hE
            fun x _ ↦ (div_le_div_of_nonneg_right (hpq₁_ratio a x).2 (hm_gt a).le).trans_eq
              (mul_div_assoc _ _ _)
        _ = e * ∫ x in E, p' a x ∂(μ a) := integral_const_mul _ _
  have h1m_p' : ∀ a x, (1 - δ₀) * p' a x ≤ p a x := fun a x ↦ by
    calc
      (1 - δ₀) * p' a x = ((1 - δ₀) / m a) * p₁ a x := by dsimp only [p']; ring
      _ ≤ 1 * p₁ a x :=
        mul_le_mul_of_nonneg_right ((div_le_one (hm_gt a)).mpr (hm_pos a)) (hp₁_b a x).1
      _ ≤ p a x := by rw [one_mul]; exact (hp₁_b a x).2.trans (min_le_left _ _)
  have h1m_q' : ∀ a x, (1 - δ₀) * q' a x ≤ q a x := fun a x ↦ by
    calc
      (1 - δ₀) * q' a x = ((1 - δ₀) / m a) * q₁ a x := by dsimp only [q']; ring
      _ ≤ 1 * q₁ a x :=
        mul_le_mul_of_nonneg_right ((div_le_one (hm_gt a)).mpr (hm_pos a)) (hq₁_b a x).1
      _ ≤ q a x := by rw [one_mul]; exact (hq₁_b a x).2.trans (min_le_left _ _)
  by_cases hδ0 : δ₀ = 0
  · subst hδ0
    have h_wd_eq : ∀ (f f' : α → Θ → ℝ),
        Measurable (Function.uncurry f) → Measurable (Function.uncurry f') →
        (∀ a, Integrable (f a) (μ a)) → (∀ a, Integrable (f' a) (μ a)) →
        (∀ a x, f' a x ≤ f a x) →
        (∀ a, ∫ x, f a x ∂(μ a) = 1) → (∀ a, ∫ x, f' a x ∂(μ a) = 1) →
        ∀ a, Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) a =
          Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (f' a x) : ℝ≥0∞)) a := by
      intro f f' hfm hf'm hfi hf'i hle hf1 hf'1 a
      have hint0 : ∫ x, (f a x - f' a x) ∂(μ a) = 0 := by
        rw [integral_sub (hfi a) (hf'i a), hf1 a, hf'1 a, sub_self]
      have hae : f a =ᵐ[μ a] f' a := by
        have hsub : (fun x ↦ f a x - f' a x) =ᵐ[μ a] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hle a x))
            ((hfi a).sub (hf'i a))).mp hint0
        filter_upwards [hsub] with x hx
        exact sub_eq_zero.mp hx
      have hm : Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f a x) : ℝ≥0∞)) :=
        hfm.real_toNNReal.coe_nnreal_ennreal
      have hm' : Measurable (Function.uncurry fun a x ↦ (Real.toNNReal (f' a x) : ℝ≥0∞)) :=
        hf'm.real_toNNReal.coe_nnreal_ennreal
      ext s hs
      rw [Kernel.withDensity_apply' μ hm a s, Kernel.withDensity_apply' μ hm' a s]
      refine setLIntegral_congr_fun_ae hs ?_
      filter_upwards [hae] with x hx _
      simp [hx]
    have hp1 : ∀ a, ∫ x, p a x ∂(μ a) = 1 := fun a ↦ by
      dsimp only [μ]
      simpa [setIntegral_univ] using (hp_real a MeasurableSet.univ).symm.trans probReal_univ
    have hq1 : ∀ a, ∫ x, q a x ∂(μ a) = 1 := fun a ↦ by
      dsimp only [μ]
      simpa [setIntegral_univ] using (hq_real a MeasurableSet.univ).symm.trans probReal_univ
    refine ⟨κ', η', κ, η, hκ'_mk, hη'_mk, inferInstance, inferInstance, hκ'η'_ind, ?_, ?_⟩
    · intro a
      simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
      rw [← hκ_wd]
      exact h_wd_eq p p' hp_m hp'_m hp_int hp'_i
        (fun a x ↦ by simpa using h1m_p' a x) hp1 hp'_int a
    · intro a
      simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
      rw [← hη_wd]
      exact h_wd_eq q q' hq_m hq'_m hq_int hq'_i
        (fun a x ↦ by simpa using h1m_q' a x) hq1 hq'_int a
  have hδ_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀ (Ne.symm hδ0)
  let p_rem : α → Θ → ℝ := fun a x ↦ (p a x - (1 - δ₀) * p' a x) / δ₀
  let q_rem : α → Θ → ℝ := fun a x ↦ (q a x - (1 - δ₀) * q' a x) / δ₀
  have hp_rem_m : Measurable (Function.uncurry p_rem) :=
    (hp_m.sub (measurable_const.mul hp'_m)).div measurable_const
  have hq_rem_m : Measurable (Function.uncurry q_rem) :=
    (hq_m.sub (measurable_const.mul hq'_m)).div measurable_const
  have hp_rem_nn : ∀ a x, 0 ≤ p_rem a x := fun a x ↦
    div_nonneg (sub_nonneg.mpr (h1m_p' a x)) hδ_pos.le
  have hq_rem_nn : ∀ a x, 0 ≤ q_rem a x := fun a x ↦
    div_nonneg (sub_nonneg.mpr (h1m_q' a x)) hδ_pos.le
  have hp_rem_int : ∀ a, ∫ x, p_rem a x ∂(μ a) = 1 := fun a ↦ by
    simp only [p_rem, div_eq_mul_inv, integral_mul_const]
    rw [integral_sub (hp_int a) ((hp'_i a).const_mul (1 - δ₀)), integral_const_mul, hp'_int a]
    have hP1 : ∫ x, p a x ∂(μ a) = 1 := by
      dsimp only [μ]
      simpa [setIntegral_univ] using (hp_real a MeasurableSet.univ).symm.trans probReal_univ
    rw [hP1]
    field_simp [hδ_pos.ne']
    ring
  have hq_rem_int : ∀ a, ∫ x, q_rem a x ∂(μ a) = 1 := fun a ↦ by
    simp only [q_rem, div_eq_mul_inv, integral_mul_const]
    rw [integral_sub (hq_int a) ((hq'_i a).const_mul (1 - δ₀)), integral_const_mul, hq'_int a]
    have hQ1 : ∫ x, q a x ∂(μ a) = 1 := by
      dsimp only [μ]
      simpa [setIntegral_univ] using (hq_real a MeasurableSet.univ).symm.trans probReal_univ
    rw [hQ1]
    field_simp [hδ_pos.ne']
    ring
  let κ_rem : Kernel α Θ := Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (p_rem a x) : ℝ≥0∞))
  let η_rem : Kernel α Θ := Kernel.withDensity μ (fun a x ↦ (Real.toNNReal (q_rem a x) : ℝ≥0∞))
  refine ⟨κ', η', κ_rem, η_rem, hκ'_mk, hη'_mk,
    kernel_withDensity_of_unit_integral μ hp_rem_m hp_rem_nn hp_rem_int,
    kernel_withDensity_of_unit_integral μ hq_rem_m hq_rem_nn hq_rem_int, hκ'η'_ind, ?_, ?_⟩
  · intro a
    rw [← hκ_wd]
    exact kernel_withDensity_linear_combo μ h1m_pos.le hδ_pos.le hp_m hp'_m hp_rem_m hp'_nn
      hp_rem_nn (fun a x ↦ by dsimp only [p_rem]; field_simp [hδ_pos.ne']; ring) a
  · intro a
    rw [← hη_wd]
    exact kernel_withDensity_linear_combo μ h1m_pos.le hδ_pos.le hq_m hq'_m hq_rem_m hq'_nn
      hq_rem_nn (fun a x ↦ by dsimp only [q_rem]; field_simp [hδ_pos.ne']; ring) a

/-- Measure-level approximate-to-pure mixture decomposition: any two
$(\varepsilon_0, \delta_0)$-indistinguishable probability measures $P, Q$ decompose as
$P = (1 - \delta_0) P' + \delta_0 P_{\mathrm{rem}}$ and
$Q = (1 - \delta_0) Q' + \delta_0 Q_{\mathrm{rem}}$ with
$P' \approx_{\varepsilon_0, 0} Q'$. -/
lemma approxIndistinguishable_pure_decomposition {Θ : Type*} [MeasurableSpace Θ]
    {ε₀ δ₀ : ℝ} {P Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1)
    (hPQ : IsApproxIndistinguishable ε₀ δ₀ P Q) :
    ∃ P' Q' P_rem Q_rem : Measure Θ,
      IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      IsProbabilityMeasure P_rem ∧ IsProbabilityMeasure Q_rem ∧
      IsApproxIndistinguishable ε₀ 0 P' Q' ∧
      P = ENNReal.ofReal (1 - δ₀) • P' + ENNReal.ofReal δ₀ • P_rem ∧
      Q = ENNReal.ofReal (1 - δ₀) • Q' + ENNReal.ofReal δ₀ • Q_rem := by
  obtain ⟨κ', η', κ_rem, η_rem, h1, h2, h3, h4, hInd', hK, hH⟩ :=
    kernel_withDensity_decomp_core (Kernel.const Unit P) (Kernel.const Unit Q)
      hε₀ hδ₀ hδ₁ (fun _ ↦ hPQ)
  exact ⟨κ' (), η' (), κ_rem (), η_rem (),
    h1.isProbabilityMeasure _, h2.isProbabilityMeasure _,
    h3.isProbabilityMeasure _, h4.isProbabilityMeasure _,
    hInd' (), hK (), hH ()⟩

/-- Kernel-level approximate-to-pure mixture decomposition: on a countably generated measurable
space $\Theta$, any pair of $(\varepsilon_0, \delta_0)$-indistinguishable Markov kernels
$\kappa, \eta$ decomposes into Markov kernels $\kappa', \eta', \kappa_{\mathrm{rem}},
\eta_{\mathrm{rem}}$ satisfying $\kappa'(a) \approx_{\varepsilon_0, 0} \eta'(a)$ and
$\kappa(a) = (1 - \delta_0) \kappa'(a) + \delta_0 \kappa_{\mathrm{rem}}(a)$,
$\eta(a) = (1 - \delta_0) \eta'(a) + \delta_0 \eta_{\mathrm{rem}}(a)$. -/
lemma kernel_approxIndistinguishable_pure_decomposition {α Θ : Type*}
    [MeasurableSpace α] [MeasurableSpace Θ] [MeasurableSpace.CountablyGenerated Θ]
    {ε₀ δ₀ : ℝ} (κ η : Kernel α Θ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1)
    (hInd : ∀ a, IsApproxIndistinguishable ε₀ δ₀ (κ a) (η a)) :
    ∃ κ' η' κ_rem η_rem : Kernel α Θ,
      IsMarkovKernel κ' ∧ IsMarkovKernel η' ∧
      IsMarkovKernel κ_rem ∧ IsMarkovKernel η_rem ∧
      (∀ a, IsApproxIndistinguishable ε₀ 0 (κ' a) (η' a)) ∧
      (∀ a, κ a = ENNReal.ofReal (1 - δ₀) • κ' a + ENNReal.ofReal δ₀ • κ_rem a) ∧
      (∀ a, η a = ENNReal.ofReal (1 - δ₀) • η' a + ENNReal.ofReal δ₀ • η_rem a) :=
  kernel_withDensity_decomp_core κ η hε₀ hδ₀ hδ₁ hInd

end PureDecomposition

end InformationTheory
