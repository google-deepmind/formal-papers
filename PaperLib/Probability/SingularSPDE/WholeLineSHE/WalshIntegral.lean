module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Whole-Line Space-Time White Noise and Walsh Stochastic Integral Operator

Existence, uniqueness, canonical construction in arbitrary universe `Type u`, and core $L^2$
hilbertian properties of the whole-line adapted Walsh stochastic integral
`ProbabilityTheory.IsLineWalshIntegralFor`.

## Main declarations

* `indep_comap_of_indepFun_indicator`, `indepFun_of_indepFun_indicator`: σ-algebra independence from
  indicator-function independence.
* `IsLineSpaceTimeWhiteNoise.integral_mul_past_mul_future`: unified past-future orthogonality and
  covariance identity for causal white noise.
* `exists_isLineWalshIntegralFor_of_causal`: construction of the adapted Walsh integral operator
  from any causal space-time white noise via `LinearMap.extendOfIsometry`.
* `exists_isLineWalshIntegralFor`: canonical probability space in `Type u` carrying a causal
  space-time white noise and its Walsh integral operator.
* `IsLineWalshIntegralFor.toLpIsometry`, `IsLineWalshIntegralFor.inner_eq`,
  `IsLineWalshIntegralFor.ae_eq_of_same_whiteNoise`, `IsLineWalshIntegralFor.integral_comp_comm`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section IndependenceAndMemLpHelpers

variable {Ω : Type*}

/-- Indicator independence against every $A \in m$ implies σ-algebra independence
$\sigma(X) \perp m$. -/
theorem indep_comap_of_indepFun_indicator {mΩ m : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    {X : Ω → ℝ}
    (h : ∀ A, MeasurableSet[m] A → IndepFun X (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    Indep (MeasurableSpace.comap X inferInstance) m μ := by
  rw [Indep_iff]
  rintro t₁ t₂ ⟨S, hS, rfl⟩ ht₂
  have hind : (t₂.indicator fun _ ↦ (1 : ℝ)) ⁻¹' {(1 : ℝ)} = t₂ := by
    ext om; by_cases hom : om ∈ t₂ <;> simp [hom]
  simpa only [hind] using
    (h t₂ ht₂).measure_inter_preimage_eq_mul S {1} hS (measurableSet_singleton 1)

/-- Indicator independence against every $A \in m$ implies `IndepFun X Y μ` for any
$m$-measurable $Y$. -/
theorem indepFun_of_indepFun_indicator {mΩ m : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    {X Y : Ω → ℝ} (hY : Measurable[m] Y)
    (h : ∀ A, MeasurableSet[m] A → IndepFun X (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    IndepFun X Y μ :=
  indep_of_indep_of_le_right (indep_comap_of_indepFun_indicator h) hY.comap_le

/-- Product of two $L^2$ functions on σ-finite spaces lies in $L^2$ of the product measure. -/
theorem memLp_two_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × β ↦ f p.1 * g p.2) (μ.prod ν) :=
    (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun p : α × β ↦ (f p.1 * g p.2) ^ 2) = fun p ↦ f p.1 ^ 2 * g p.2 ^ 2 := by
    ext p; ring
  rw [hsq]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

/-- Space-time rectangle $\mathbf{1}_{(a, b]}(s) \varphi(y)$ lies in $L^2$ of
`posHalfLineSpaceTimeMeasure`. -/
theorem memLp_two_rect_spaceTime {a b : ℝ} {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (fun z : ℝ × ℝ ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) 2
      posHalfLineSpaceTimeMeasure := by
  have hfin : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Ioc a b) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) ?_)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr hfin)
  have hmul := memLp_two_prod_mul hind hφ
  rw [← posHalfLineSpaceTimeMeasure_def] at hmul
  refine hmul.ae_eq (.of_forall fun z ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b
  · have hmem : z.1 ∈ Ioc a b := hz
    simp [hmem, hz]
  · have hmem : z.1 ∉ Ioc a b := hz
    simp [hmem, hz]

/-- Predictable rectangle $\mathbf{1}_{(a, b]}(s) \varphi(y) Y(\omega)$ lies in $L^2$ of
`posHalfLineSpaceTimeMeasure.prod μ`. -/
theorem memLp_two_rect_prod [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℝ} {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {Y : Ω → ℝ} (hY : MemLp Y ⊤ μ) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hY2 : MemLp Y 2 μ := hY.mono_exponent le_top
  have hmul := memLp_two_prod_mul (memLp_two_rect_spaceTime (a := a) (b := b) hφ) hY2
  refine hmul.ae_eq (.of_forall fun p ↦ ?_)
  by_cases hz : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [hz]

/-- Square of the $L^2$-norm of an `Lp ℝ 2 ν` element equals the integral of its square. -/
theorem lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℝ 2 ν) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

end IndependenceAndMemLpHelpers

section WhiteNoiseLemmas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}

/-- Almost-sure subtraction linearity of space-time white noise. -/
theorem IsLineSpaceTimeWhiteNoise.map_sub (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure) :
    W (ψ₁ - ψ₂) =ᵐ[μ] W ψ₁ - W ψ₂ := by
  have hneg : W (-ψ₂) =ᵐ[μ] -W ψ₂ := by
    have hsm := hW.map_smul (-1 : ℝ) ψ₂ h₂
    filter_upwards [hsm] with om hom
    simpa [neg_one_smul] using hom
  have hadd := hW.map_add ψ₁ (-ψ₂) h₁ h₂.neg
  filter_upwards [hadd, hneg] with om h1 h2
  have hsub : ψ₁ - ψ₂ = ψ₁ + -ψ₂ := sub_eq_add_neg ψ₁ ψ₂
  rw [hsub]
  simpa [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, h2] using h1

/-- Almost-everywhere equal $L^2$ kernels produce almost-surely equal white noise variables. -/
theorem IsLineSpaceTimeWhiteNoise.ae_eq_of_ae_eq (hW : IsLineSpaceTimeWhiteNoise μ W)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure)
    (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (heq : ψ₁ =ᵐ[posHalfLineSpaceTimeMeasure] ψ₂) : W ψ₁ =ᵐ[μ] W ψ₂ := by
  have hsub := hW.map_sub h₁ h₂
  have hsq_zero : ∫ om, (W ψ₁ om - W ψ₂ om) ^ 2 ∂μ = 0 := by
    have hc := hW.integral_mul_eq (ψ₁ - ψ₂) (ψ₁ - ψ₂) (h₁.sub h₂) (h₁.sub h₂)
    have hl : ∫ om, (W ψ₁ om - W ψ₂ om) ^ 2 ∂μ = ∫ om, W (ψ₁ - ψ₂) om * W (ψ₁ - ψ₂) om ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub] with om hom
      rw [hom, sq]; rfl
    rw [hl, hc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [heq] with z hz
    simp [Pi.sub_apply, hz]
  have hint : Integrable (fun om ↦ (W ψ₁ om - W ψ₂ om) ^ 2) μ :=
    ((hW.memLp_two ψ₁).sub (hW.memLp_two ψ₂)).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hsq_zero
  filter_upwards [hae] with om hom
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

/-- Product of a bounded $\mathcal{F}_t$-measurable random variable with a future white noise
variable has zero expectation. -/
theorem IsLineSpaceTimeWhiteNoise.integral_mul_future_eq_zero
    (hW : IsLineSpaceTimeWhiteNoise μ W) {ℱ : Filtration ℝ mΩ} {t : ℝ}
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hind : ∀ A, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYinf : MemLp Y ⊤ μ) :
    ∫ om, Y om * W ψ om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hXY : IndepFun Y (W ψ) μ := (indepFun_of_indepFun_indicator hYm hind).symm
  rw [hXY.integral_fun_mul_eq_mul_integral hYinf.aestronglyMeasurable
    (hW.memLp_two ψ).aestronglyMeasurable, hW.integral_eq_zero ψ hψ, mul_zero]

/-- Polarization covariance identity for a bounded $\mathcal{F}_t$-measurable weight multiplied by
two future white noise variables supported on $\{s > t\}$. -/
theorem IsLineSpaceTimeWhiteNoise.integral_mul_future_mul_future
    (hW : IsLineSpaceTimeWhiteNoise μ W) {ℱ : Filtration ℝ mΩ} {t : ℝ}
    (hind : ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      ∀ A, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure) (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hs₁ : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ₁ z = 0) (hs₂ : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ₂ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYinf : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hsq_ind : ∀ {f : ℝ × ℝ → ℝ}, MemLp f 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → f z = 0) →
      ∫ om, Y om * (W f om) ^ 2 ∂μ =
        (∫ om, Y om ∂μ) * ∫ z, f z * f z ∂posHalfLineSpaceTimeMeasure := by
    intro f hf hsf
    have hYf : IndepFun Y (fun om ↦ (W f om) ^ 2) μ := by
      have h1 : IndepFun (W f) Y μ := indepFun_of_indepFun_indicator hYm (hind f hf hsf)
      exact (h1.comp (continuous_pow 2).measurable measurable_id).symm
    rw [hYf.integral_fun_mul_eq_mul_integral hYinf.aestronglyMeasurable
      ((hW.memLp_two f).integrable_sq.aestronglyMeasurable)]
    congr 1
    simpa [sq] using hW.integral_mul_eq f f hf hf
  have hplus_supp : ∀ z : ℝ × ℝ, z.1 ≤ t → (ψ₁ + ψ₂) z = 0 := fun z hz ↦ by
    simp [Pi.add_apply, hs₁ z hz, hs₂ z hz]
  have hminus_supp : ∀ z : ℝ × ℝ, z.1 ≤ t → (ψ₁ - ψ₂) z = 0 := fun z hz ↦ by
    simp [Pi.sub_apply, hs₁ z hz, hs₂ z hz]
  have hp := hsq_ind (h₁.add h₂) hplus_supp
  have hm := hsq_ind (h₁.sub h₂) hminus_supp
  have hint_p : Integrable (fun om ↦ Y om * (W (ψ₁ + ψ₂) om) ^ 2) μ :=
    ((hYinf.mul (hW.memLp_two (ψ₁ + ψ₂)) : MemLp _ 2 μ).integrable_mul
      (hW.memLp_two (ψ₁ + ψ₂))).congr
      (.of_forall fun om ↦ by simp only [Pi.mul_apply]; ring)
  have hint_m : Integrable (fun om ↦ Y om * (W (ψ₁ - ψ₂) om) ^ 2) μ :=
    ((hYinf.mul (hW.memLp_two (ψ₁ - ψ₂)) : MemLp _ 2 μ).integrable_mul
      (hW.memLp_two (ψ₁ - ψ₂))).congr
      (.of_forall fun om ↦ by simp only [Pi.mul_apply]; ring)
  have hpol_om : (fun om ↦ 4 * (Y om * (W ψ₁ om * W ψ₂ om))) =ᵐ[μ]
      fun om ↦ Y om * (W (ψ₁ + ψ₂) om) ^ 2 - Y om * (W (ψ₁ - ψ₂) om) ^ 2 := by
    filter_upwards [hW.map_add ψ₁ ψ₂ h₁ h₂, hW.map_sub h₁ h₂] with om ha hs
    have h1 : W (ψ₁ + ψ₂) om = W ψ₁ om + W ψ₂ om := ha
    have h2 : W (ψ₁ - ψ₂) om = W ψ₁ om - W ψ₂ om := hs
    rw [h1, h2]; ring
  have hpol_z : ∫ z, (ψ₁ + ψ₂) z * (ψ₁ + ψ₂) z ∂posHalfLineSpaceTimeMeasure -
      ∫ z, (ψ₁ - ψ₂) z * (ψ₁ - ψ₂) z ∂posHalfLineSpaceTimeMeasure =
      4 * ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure := by
    have hp_int : Integrable (fun z ↦ (ψ₁ + ψ₂) z * (ψ₁ + ψ₂) z) posHalfLineSpaceTimeMeasure :=
      (h₁.add h₂).integrable_mul (h₁.add h₂)
    have hm_int : Integrable (fun z ↦ (ψ₁ - ψ₂) z * (ψ₁ - ψ₂) z) posHalfLineSpaceTimeMeasure :=
      (h₁.sub h₂).integrable_mul (h₁.sub h₂)
    rw [← integral_sub hp_int hm_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h4 : 4 * ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      4 * ((∫ om, Y om ∂μ) * ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure) := by
    rw [← integral_const_mul, integral_congr_ae hpol_om, integral_sub hint_p hint_m, hp, hm,
      ← mul_sub, hpol_z]
    ring
  linarith

/-- Unified causal past-future white noise covariance identity: for ANY $\psi_1 \in L^2$, any
future $\psi_2 \in L^2$ vanishing on $\{s \le t\}$, and any bounded $\mathcal{F}_t$-measurable $Y$,
$\mathbb{E}[Y W(\psi_1) W(\psi_2)] = \mathbb{E}[Y] \int \psi_1 \psi_2$. -/
theorem IsLineSpaceTimeWhiteNoise.integral_mul_past_mul_future
    (hW : IsLineSpaceTimeWhiteNoise μ W) {ℱ : Filtration ℝ mΩ} {t : ℝ} (ht : 0 ≤ t)
    (hcausal : ∀ (s : ℝ), 0 ≤ s → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, s < z.1 → ψ z = 0) → ∃ Z : Ω → ℝ, Measurable[ℱ s] Z ∧ W ψ =ᵐ[μ] Z)
    (hind : ∀ (s : ℝ), 0 ≤ s → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ s → ψ z = 0) →
      ∀ A, MeasurableSet[ℱ s] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure) (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hs₂ : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ₂ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYinf : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let A_past : Set (ℝ × ℝ) := {z | z.1 ≤ t}
  let A_fut : Set (ℝ × ℝ) := {z | t < z.1}
  have hAp_m : MeasurableSet A_past := measurableSet_le measurable_fst measurable_const
  have hAf_m : MeasurableSet A_fut := measurableSet_lt measurable_const measurable_fst
  let ψ_p : ℝ × ℝ → ℝ := A_past.indicator ψ₁
  let ψ_f : ℝ × ℝ → ℝ := A_fut.indicator ψ₁
  have hψp_lp : MemLp ψ_p 2 posHalfLineSpaceTimeMeasure := h₁.indicator hAp_m.nullMeasurableSet
  have hψf_lp : MemLp ψ_f 2 posHalfLineSpaceTimeMeasure := h₁.indicator hAf_m.nullMeasurableSet
  have hsplit : ψ₁ = ψ_p + ψ_f := by
    ext z; simp only [Pi.add_apply, ψ_p, ψ_f]
    by_cases hz : z.1 ≤ t
    · have h1 : z ∈ A_past := hz
      have h2 : z ∉ A_fut := not_lt.mpr hz
      simp [h1, h2]
    · have h1 : z ∉ A_past := hz
      have h2 : z ∈ A_fut := not_le.mp hz
      simp [h1, h2]
  have hWsplit : W ψ₁ =ᵐ[μ] W ψ_p + W ψ_f := by
    rw [hsplit]; exact hW.map_add ψ_p ψ_f hψp_lp hψf_lp
  -- Past term has zero expectation
  obtain ⟨Z, hZm, hZeq⟩ := hcausal t ht ψ_p hψp_lp fun z hz ↦
    indicator_of_notMem (not_le.mpr hz) _
  have hZ_lp : MemLp Z 2 μ := (hW.memLp_two ψ_p).ae_eq hZeq
  have hYZ_lp : MemLp (fun om ↦ Y om * Z om) 2 μ := hYinf.mul hZ_lp
  have hpast_zero : ∫ om, Y om * (W ψ_p om * W ψ₂ om) ∂μ = 0 := by
    have hcongr : (fun om ↦ Y om * (W ψ_p om * W ψ₂ om)) =ᵐ[μ]
        fun om ↦ (Y om * Z om) * W ψ₂ om := by
      filter_upwards [hZeq] with om hom; rw [hom]; ring
    rw [integral_congr_ae hcongr]
    have hYZ_ind : IndepFun (fun om ↦ Y om * Z om) (W ψ₂) μ :=
      (indepFun_of_indepFun_indicator (hYm.mul hZm) (hind t ht ψ₂ h₂ hs₂)).symm
    rw [hYZ_ind.integral_fun_mul_eq_mul_integral hYZ_lp.aestronglyMeasurable
      (hW.memLp_two ψ₂).aestronglyMeasurable, hW.integral_eq_zero ψ₂ h₂, mul_zero]
  -- Future term gives the inner product
  have hfut : ∫ om, Y om * (W ψ_f om * W ψ₂ om) ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, ψ_f z * ψ₂ z ∂posHalfLineSpaceTimeMeasure :=
    hW.integral_mul_future_mul_future (hind t ht) hψf_lp h₂
      (fun z hz ↦ indicator_of_notMem (not_lt.mpr hz) _) hs₂ hYm hYinf
  have hint_p : Integrable (fun om ↦ Y om * (W ψ_p om * W ψ₂ om)) μ :=
    ((hYinf.mul (hW.memLp_two ψ_p) : MemLp _ 2 μ).integrable_mul (hW.memLp_two ψ₂)).congr
      (.of_forall fun om ↦ by simp only [Pi.mul_apply]; ring)
  have hint_f : Integrable (fun om ↦ Y om * (W ψ_f om * W ψ₂ om)) μ :=
    ((hYinf.mul (hW.memLp_two ψ_f) : MemLp _ 2 μ).integrable_mul (hW.memLp_two ψ₂)).congr
      (.of_forall fun om ↦ by simp only [Pi.mul_apply]; ring)
  have hlhs : ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      ∫ om, Y om * (W ψ_p om * W ψ₂ om) ∂μ + ∫ om, Y om * (W ψ_f om * W ψ₂ om) ∂μ := by
    rw [← integral_add hint_p hint_f]
    refine integral_congr_ae ?_
    filter_upwards [hWsplit] with om hom
    have h1 : W ψ₁ om = W ψ_p om + W ψ_f om := hom
    rw [h1]; ring
  rw [hlhs, hpast_zero, zero_add, hfut]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z.1 ≤ t
  · simp [hs₂ z hz]
  · have hmem : z ∈ A_fut := not_le.mp hz
    simp [ψ_f, hmem]

end WhiteNoiseLemmas

section WalshExistence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Indexing type for generators of `lineWalshPredictableSubspace μ ℱ T`. -/
private inductive WalshGen (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
  | det (ψ : ℝ × ℝ → ℝ) (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0)
  | rect (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
      (φ : ℝ → ℝ) (hφ : MemLp φ 2 (volume : Measure ℝ))
      (Y : Ω → ℝ) (hYm : Measurable[ℱ a] Y) (hYinf : MemLp Y ⊤ μ)

/-- Underlying space-time-omega function of a generator. -/
private noncomputable def WalshGen.fn {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} :
    WalshGen μ ℱ T → (ℝ × ℝ) × Ω → ℝ
  | .det ψ _ _ => fun p ↦ ψ p.1
  | .rect a b _ _ _ φ _ Y _ _ => fun p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0

private lemma WalshGen.memLp {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (g : WalshGen μ ℱ T) :
    MemLp g.fn 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  cases g with
  | det ψ hψ _ => exact hψ.comp_fst μ
  | rect a b _ _ _ φ hφ Y _ hYinf => exact memLp_two_rect_prod hφ hYinf

private noncomputable def WalshGen.toSub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (g : WalshGen μ ℱ T) :
    lineWalshPredictableSubspace μ ℱ T :=
  ⟨g.memLp.toLp g.fn, by
    rw [lineWalshPredictableSubspace_def]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    cases g with
    | det ψ hψ hsupp => exact Or.inl ⟨ψ, hψ, hψ.comp_fst μ, hsupp, rfl⟩
    | rect a b ha hab hbT φ hφ Y hYm hYinf =>
      exact Or.inr ⟨a, b, φ, Y, memLp_two_rect_prod hφ hYinf, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩⟩

private noncomputable def WalshGen.valFn {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : WalshGen μ ℱ T → Ω → ℝ
  | .det ψ _ _ => W ψ
  | .rect a b _ _ _ φ _ Y _ _ =>
      fun om ↦ Y om * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) om

private lemma WalshGen.valMemLp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) (g : WalshGen μ ℱ T) :
    MemLp (g.valFn W) 2 μ := by
  cases g with
  | det ψ _ _ => exact hW.memLp_two ψ
  | rect a b _ _ _ φ _ Y _ hYinf => exact hYinf.mul (hW.memLp_two _)

private noncomputable def WalshGen.toLpVal {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) (g : WalshGen μ ℱ T) :
    Lp ℝ 2 μ :=
  (g.valMemLp hW).toLp (g.valFn W)

/-- **Existence of the adapted Walsh integral operator** from any causal space-time white noise. -/
theorem exists_isLineWalshIntegralFor_of_causal
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    ∃ J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ, IsLineWalshIntegralFor μ ℱ T W J := by
  classical
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  -- Step 1: Inner-product preservation on all generator pairs
  have hgen_inner : ∀ g₁ g₂ : WalshGen μ ℱ T,
      inner ℝ (g₁.toLpVal hW) (g₂.toLpVal hW) =
        inner ℝ (g₁.toSub : Lp ℝ 2 (ν.prod μ)) (g₂.toSub : Lp ℝ 2 (ν.prod μ)) := by
    have haux_rect : ∀ (g₁ g₂ : WalshGen μ ℱ T),
        ∫ om, g₁.valFn W om * g₂.valFn W om ∂μ = ∫ p, g₁.fn p * g₂.fn p ∂(ν.prod μ) := by
      intro g₁ g₂
      -- Helper for Fubini of (ψ₁ z * Y₁ om) * (ψ₂ z * Y₂ om)
      have hfub : ∀ (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (Y₁ Y₂ : Ω → ℝ),
          (∫ om, Y₁ om * Y₂ om ∂μ) * (∫ z, ψ₁ z * ψ₂ z ∂ν) =
            ∫ p : (ℝ × ℝ) × Ω, (ψ₁ p.1 * Y₁ p.2) * (ψ₂ p.1 * Y₂ p.2) ∂(ν.prod μ) := by
        intro ψ₁ ψ₂ Y₁ Y₂
        have heq : (fun p : (ℝ × ℝ) × Ω ↦ (ψ₁ p.1 * Y₁ p.2) * (ψ₂ p.1 * Y₂ p.2)) =
            fun p ↦ (ψ₁ p.1 * ψ₂ p.1) * (Y₁ p.2 * Y₂ p.2) := by ext p; ring
        rw [heq, integral_prod_mul (f := fun z ↦ ψ₁ z * ψ₂ z) (g := fun om ↦ Y₁ om * Y₂ om),
          mul_comm]
      cases g₁ with
      | det ψ₁ hψ₁ _ =>
        cases g₂ with
        | det ψ₂ hψ₂ _ =>
          have hcov := hW.integral_mul_eq ψ₁ ψ₂ hψ₁ hψ₂
          have h1 := hfub ψ₁ ψ₂ (fun _ ↦ 1) (fun _ ↦ 1)
          simp only [one_mul, mul_one, integral_const, probReal_univ, one_smul] at h1
          exact hcov.trans h1
        | rect a₂ b₂ ha₂ _ _ φ₂ hφ₂ Y₂ hYm₂ hYinf₂ =>
          let ψ₂ : ℝ × ℝ → ℝ := fun z ↦ if a₂ < z.1 ∧ z.1 ≤ b₂ then φ₂ z.2 else 0
          have hψ₂ : MemLp ψ₂ 2 ν := memLp_two_rect_spaceTime hφ₂
          have hs₂ : ∀ z : ℝ × ℝ, z.1 ≤ a₂ → ψ₂ z = 0 := fun z hz ↦ by
            simp [ψ₂, not_lt.mpr hz]
          have hpm := hW.integral_mul_past_mul_future ha₂ hcausal hind hψ₁ hψ₂ hs₂ hYm₂ hYinf₂
          have hl : (fun om ↦ W ψ₁ om * (Y₂ om * W ψ₂ om)) =
              fun om ↦ Y₂ om * (W ψ₁ om * W ψ₂ om) := by ext om; ring
          have h1 := hfub ψ₁ ψ₂ (fun _ ↦ 1) Y₂
          simp only [one_mul, mul_one] at h1
          dsimp only [WalshGen.valFn, WalshGen.fn]
          rw [hl, hpm, h1]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          by_cases hp : a₂ < p.1.1 ∧ p.1.1 ≤ b₂ <;> simp [ψ₂, hp]
      | rect a₁ b₁ ha₁ _ _ φ₁ hφ₁ Y₁ hYm₁ hYinf₁ =>
        cases g₂ with
        | det ψ₂ hψ₂ _ =>
          let ψ₁ : ℝ × ℝ → ℝ := fun z ↦ if a₁ < z.1 ∧ z.1 ≤ b₁ then φ₁ z.2 else 0
          have hψ₁ : MemLp ψ₁ 2 ν := memLp_two_rect_spaceTime hφ₁
          have hs₁ : ∀ z : ℝ × ℝ, z.1 ≤ a₁ → ψ₁ z = 0 := fun z hz ↦ by
            simp [ψ₁, not_lt.mpr hz]
          have hpm := hW.integral_mul_past_mul_future ha₁ hcausal hind hψ₂ hψ₁ hs₁ hYm₁ hYinf₁
          have hl : (fun om ↦ Y₁ om * W ψ₁ om * W ψ₂ om) =
              fun om ↦ Y₁ om * (W ψ₂ om * W ψ₁ om) := by ext om; ring
          have h1 := hfub ψ₂ ψ₁ (fun _ ↦ 1) Y₁
          simp only [one_mul, mul_one] at h1
          dsimp only [WalshGen.valFn, WalshGen.fn]
          rw [hl, hpm, h1]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          by_cases hp : a₁ < p.1.1 ∧ p.1.1 ≤ b₁ <;> simp [ψ₁, hp]; ring
        | rect a₂ b₂ ha₂ _ _ φ₂ hφ₂ Y₂ hYm₂ hYinf₂ =>
          let ψ₁ : ℝ × ℝ → ℝ := fun z ↦ if a₁ < z.1 ∧ z.1 ≤ b₁ then φ₁ z.2 else 0
          let ψ₂ : ℝ × ℝ → ℝ := fun z ↦ if a₂ < z.1 ∧ z.1 ≤ b₂ then φ₂ z.2 else 0
          have hψ₁ : MemLp ψ₁ 2 ν := memLp_two_rect_spaceTime hφ₁
          have hψ₂ : MemLp ψ₂ 2 ν := memLp_two_rect_spaceTime hφ₂
          have hs₁ : ∀ z : ℝ × ℝ, z.1 ≤ a₁ → ψ₁ z = 0 := fun z hz ↦ by
            simp [ψ₁, not_lt.mpr hz]
          have hs₂ : ∀ z : ℝ × ℝ, z.1 ≤ a₂ → ψ₂ z = 0 := fun z hz ↦ by
            simp [ψ₂, not_lt.mpr hz]
          have hY12_inf : MemLp (fun om ↦ Y₁ om * Y₂ om) ⊤ μ := hYinf₁.mul hYinf₂
          have hprod_eq : (∫ om, Y₁ om * Y₂ om ∂μ) * (∫ z, ψ₁ z * ψ₂ z ∂ν) =
              ∫ p : (ℝ × ℝ) × Ω,
                (if a₁ < p.1.1 ∧ p.1.1 ≤ b₁ then φ₁ p.1.2 * Y₁ p.2 else 0) *
                (if a₂ < p.1.1 ∧ p.1.1 ≤ b₂ then φ₂ p.1.2 * Y₂ p.2 else 0) ∂(ν.prod μ) := by
            rw [hfub ψ₁ ψ₂ Y₁ Y₂]
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            by_cases h1 : a₁ < p.1.1 ∧ p.1.1 ≤ b₁ <;>
              by_cases h2 : a₂ < p.1.1 ∧ p.1.1 ≤ b₂ <;> simp [ψ₁, ψ₂, h1, h2]
          dsimp only [WalshGen.valFn, WalshGen.fn]
          rcases le_total a₁ a₂ with hle | hle
          · have hY12_m : Measurable[ℱ a₂] (fun om ↦ Y₁ om * Y₂ om) :=
              (hYm₁.mono (ℱ.mono hle) le_rfl).mul hYm₂
            have hpm := hW.integral_mul_past_mul_future ha₂ hcausal hind hψ₁ hψ₂ hs₂ hY12_m hY12_inf
            have hl : (fun om ↦ (Y₁ om * W ψ₁ om) * (Y₂ om * W ψ₂ om)) =
                fun om ↦ (Y₁ om * Y₂ om) * (W ψ₁ om * W ψ₂ om) := by ext om; ring
            rw [hl, hpm, hprod_eq]
          · have hY12_m : Measurable[ℱ a₁] (fun om ↦ Y₁ om * Y₂ om) :=
              hYm₁.mul (hYm₂.mono (ℱ.mono hle) le_rfl)
            have hpm := hW.integral_mul_past_mul_future ha₁ hcausal hind hψ₂ hψ₁ hs₁ hY12_m hY12_inf
            have hl : (fun om ↦ (Y₁ om * W ψ₁ om) * (Y₂ om * W ψ₂ om)) =
                fun om ↦ (Y₁ om * Y₂ om) * (W ψ₂ om * W ψ₁ om) := by ext om; ring
            have hcomm : ∫ z, ψ₂ z * ψ₁ z ∂ν = ∫ z, ψ₁ z * ψ₂ z ∂ν :=
              integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
            rw [hl, hpm, hcomm, hprod_eq]
    intro g₁ g₂
    rw [L2.inner_def, L2.inner_def]
    have hl : ∫ om, inner ℝ (g₁.toLpVal hW om) (g₂.toLpVal hW om) ∂μ =
        ∫ om, g₁.valFn W om * g₂.valFn W om ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(g₁.valMemLp hW).coeFn_toLp, (g₂.valMemLp hW).coeFn_toLp] with om h1 h2
      change inner ℝ (((g₁.valMemLp hW).toLp (g₁.valFn W)) om)
        (((g₂.valMemLp hW).toLp (g₂.valFn W)) om) = g₁.valFn W om * g₂.valFn W om
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
        RCLike.re_to_real, mul_comm]
    have hr : ∫ p, inner ℝ ((g₁.toSub : Lp ℝ 2 (ν.prod μ)) p)
        ((g₂.toSub : Lp ℝ 2 (ν.prod μ)) p) ∂(ν.prod μ) =
        ∫ p, g₁.fn p * g₂.fn p ∂(ν.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [g₁.memLp.coeFn_toLp, g₂.memLp.coeFn_toLp] with p h1 h2
      change inner ℝ ((g₁.memLp.toLp g₁.fn) p) ((g₂.memLp.toLp g₂.fn) p) = g₁.fn p * g₂.fn p
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
        RCLike.re_to_real, mul_comm]
    rw [hl, hr]
    exact haux_rect g₁ g₂
  -- Step 2: Extend linearly on Finsupp and by isometry to lineWalshPredictableSubspace
  let e : (WalshGen μ ℱ T →₀ ℝ) →ₗ[ℝ] P := Finsupp.linearCombination ℝ WalshGen.toSub
  let f : (WalshGen μ ℱ T →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    Finsupp.linearCombination ℝ (WalshGen.toLpVal hW)
  have h_norm : ∀ c : WalshGen μ ℱ T →₀ ℝ, ‖f c‖ = ‖e c‖ := fun c ↦ by
    have hsq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show ‖e c‖ = ‖(e c : Lp ℝ 2 (ν.prod μ))‖ from rfl,
        ← real_inner_self_eq_norm_sq]
      have hf_eq : f c = ∑ g ∈ c.support, c g • g.toLpVal hW := by
        simp [f, Finsupp.linearCombination_apply, Finsupp.sum]
      have he_eq : (e c : Lp ℝ 2 (ν.prod μ)) =
          ∑ g ∈ c.support, c g • (g.toSub : Lp ℝ 2 (ν.prod μ)) := by
        simp [e, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hf_eq, he_eq, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hgen_inner g₁ g₂]
    nlinarith [norm_nonneg (f c), norm_nonneg (e c)]
  have h_dense : DenseRange e := by
    rw [Metric.denseRange_iff]
    intro x r hr
    have hx_cl : (x : Lp ℝ 2 (ν.prod μ)) ∈ closure (Submodule.span ℝ
        {u : Lp ℝ 2 (ν.prod μ) |
          (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
            (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
          ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
            0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
              MemLp Y ⊤ μ ∧ u = h_lp.toLp _} : Set (Lp ℝ 2 (ν.prod μ))) := by
      have hx : (x : Lp ℝ 2 (ν.prod μ)) ∈ lineWalshPredictableSubspace μ ℱ T := x.property
      rw [lineWalshPredictableSubspace_def] at hx
      exact hx
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl r hr
    have hsub_range : Submodule.span ℝ {u : Lp ℝ 2 (ν.prod μ) |
          (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
            (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
          ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
            0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
              MemLp Y ⊤ μ ∧ u = h_lp.toLp _} ≤
        LinearMap.range (Finsupp.linearCombination ℝ
          (fun g : WalshGen μ ℱ T ↦ (g.toSub : Lp ℝ 2 (ν.prod μ)))) := by
      rw [Finsupp.range_linearCombination]
      refine Submodule.span_mono ?_
      rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
      · exact ⟨WalshGen.det ψ hψ hsupp, by
          refine Lp.ext ?_
          filter_upwards [(WalshGen.det ψ hψ hsupp).memLp.coeFn_toLp, h_lp.coeFn_toLp] with p h1 h2
          exact h1.trans h2.symm⟩
      · exact ⟨WalshGen.rect a b ha hab hbT φ hφ Y hYm hYinf, by
          refine Lp.ext ?_
          filter_upwards [(WalshGen.rect a b ha hab hbT φ hφ Y hYm hYinf).memLp.coeFn_toLp,
            h_lp.coeFn_toLp] with p h1 h2
          exact h1.trans h2.symm⟩
    obtain ⟨c, hc⟩ := hsub_range hy_span
    refine ⟨c, ?_⟩
    have hec : (e c : Lp ℝ 2 (ν.prod μ)) = y := by
      rw [← hc]
      simp [e, Finsupp.linearCombination_apply, Finsupp.sum]
    change dist (x : Lp ℝ 2 (ν.prod μ)) (e c : Lp ℝ 2 (ν.prod μ)) < r
    rw [hec]
    exact hy_dist
  let L : P →ₗᵢ[ℝ] Lp ℝ 2 μ := f.extendOfIsometry h_dense h_norm
  have hL_gen : ∀ g : WalshGen μ ℱ T, L g.toSub = g.toLpVal hW := fun g ↦ by
    have h1 := LinearMap.extendOfIsometry_eq f h_dense h_norm (Finsupp.single g (1 : ℝ))
    simpa [e, f] using h1
  -- Step 3: Zero expectation on all of P by continuity and density
  have hL_mean : ∀ u : P, ∫ om, (L u) om ∂μ = 0 := by
    have hcont : Continuous (fun u : P ↦ ∫ om, (L u) om ∂μ) := by
      have h1 : Continuous
          (fun v : Lp ℝ 2 μ ↦ inner ℝ ((memLp_const (1 : ℝ)).toLp fun _ ↦ (1 : ℝ)) v) :=
        continuous_const.inner continuous_id
      refine (h1.comp L.continuous).congr fun u ↦ ?_
      dsimp only [Function.comp_apply]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with om h1
      rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
        mul_one]
    have hclosed : IsClosed {u : P | ∫ om, (L u) om ∂μ = 0} :=
      isClosed_eq hcont continuous_const
    have hgen_zero : ∀ g : WalshGen μ ℱ T, ∫ om, (L g.toSub) om ∂μ = 0 := fun g ↦ by
      rw [hL_gen g]
      dsimp only [WalshGen.toLpVal]
      rw [integral_congr_ae (g.valMemLp hW).coeFn_toLp]
      cases g with
      | det ψ hψ _ => exact hW.integral_eq_zero ψ hψ
      | rect a b ha _ _ φ hφ Y hYm hYinf =>
        let ψ : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0
        exact hW.integral_mul_future_eq_zero (memLp_two_rect_spaceTime hφ)
          (hind a ha ψ (memLp_two_rect_spaceTime hφ) fun z hz ↦ by simp [ψ, not_lt.mpr hz])
          hYm hYinf
    have hrange_zero : ∀ c : WalshGen μ ℱ T →₀ ℝ, ∫ om, (L (e c)) om ∂μ = 0 := fun c ↦ by
      have hLc : L (e c) = ∑ g ∈ c.support, c g • L g.toSub := by
        have h1 : e c = ∑ g ∈ c.support, c g • g.toSub := by
          simp [e, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [h1, map_sum]; refine Finset.sum_congr rfl fun g _ ↦ map_smul L (c g) g.toSub
      rw [hLc]
      have hae : (∑ g ∈ c.support, c g • L g.toSub : Lp ℝ 2 μ) =ᵐ[μ]
          fun om ↦ ∑ g ∈ c.support, c g * (L g.toSub) om := by
        induction c.support using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with om hom
          simp
        | insert g s hg ih =>
          rw [Finset.sum_insert hg]
          filter_upwards [Lp.coeFn_add (c g • L g.toSub) (∑ x ∈ s, c x • L x.toSub),
            Lp.coeFn_smul (c g) (L g.toSub), ih] with om h1 h2 h3
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert hg]
      rw [integral_congr_ae hae, integral_finsetSum _ fun g _ ↦
        ((Lp.memLp (L g.toSub)).integrable one_le_two).const_mul (c g)]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [integral_const_mul, hgen_zero g, mul_zero]
    intro u
    exact h_dense.induction_on u hclosed hrange_zero
  -- Step 4: Define J and verify all IsLineWalshIntegralFor axioms
  let J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ := fun H ↦
    if h : IsLinePredictableWalshIntegrand μ ℱ T H then
      (L ⟨h.choose.toLp (Function.uncurry H), h.choose_spec⟩ : Ω → ℝ)
    else 0
  have hJ_eq : ∀ {H : ℝ × ℝ → Ω → ℝ}
      (hH : MemLp (Function.uncurry H) 2 (ν.prod μ))
      (hmem : hH.toLp (Function.uncurry H) ∈ P),
      J H =ᵐ[μ] (L ⟨hH.toLp (Function.uncurry H), hmem⟩ : Ω → ℝ) := by
    intro H hH hmem
    have hpred : IsLinePredictableWalshIntegrand μ ℱ T H := ⟨hH, hmem⟩
    have hsub_eq : (⟨hpred.choose.toLp (Function.uncurry H), hpred.choose_spec⟩ : P) =
        ⟨hH.toLp (Function.uncurry H), hmem⟩ := by
      apply Subtype.ext; refine Lp.ext ?_
      filter_upwards [hpred.choose.coeFn_toLp, hH.coeFn_toLp] with p h1 h2
      exact h1.trans h2.symm
    dsimp only [J]
    rw [dite_eq_left hpred, hsub_eq]
  refine ⟨J, ⟨hW, hcausal, hind, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- det_eq
    intro ψ hψ hsupp
    let g := WalshGen.det (ℱ := ℱ) (μ := μ) ψ hψ hsupp
    refine (hJ_eq (H := fun z _ ↦ ψ z) g.memLp g.toSub.property).trans ?_
    change (L g.toSub : Ω → ℝ) =ᵐ[μ] W ψ
    rw [hL_gen g]
    exact (g.valMemLp hW).coeFn_toLp
  · -- rect_eq
    intro a b ha hab hbT φ hφ Y hYm hYinf
    let g := WalshGen.rect (ℱ := ℱ) (μ := μ) (T := T) a b ha hab hbT φ hφ Y hYm hYinf
    refine (hJ_eq (H := fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0)
      g.memLp g.toSub.property).trans ?_
    change (L g.toSub : Ω → ℝ) =ᵐ[μ] _
    rw [hL_gen g]
    exact (g.valMemLp hW).coeFn_toLp
  · -- map_add
    intro H₁ H₂ ⟨h₁, hm₁⟩ ⟨h₂, hm₂⟩
    have hadd_fn : Function.uncurry (H₁ + H₂) = Function.uncurry H₁ + Function.uncurry H₂ := by
      ext ⟨z, om⟩; rfl
    have h₁₂ : MemLp (Function.uncurry (H₁ + H₂)) 2 (ν.prod μ) := by
      rw [hadd_fn]; exact h₁.add h₂
    have hto : h₁₂.toLp (Function.uncurry (H₁ + H₂)) =
        h₁.toLp (Function.uncurry H₁) + h₂.toLp (Function.uncurry H₂) := by
      refine Lp.ext ?_
      filter_upwards [h₁₂.coeFn_toLp, Lp.coeFn_add (h₁.toLp _) (h₂.toLp _),
        h₁.coeFn_toLp, h₂.coeFn_toLp] with p h0 ha h1' h2'
      rw [h0, ha, Pi.add_apply, h1', h2', hadd_fn]; rfl
    have hm₁₂ : h₁₂.toLp (Function.uncurry (H₁ + H₂)) ∈ P := by
      rw [hto]; exact P.add_mem hm₁ hm₂
    have hsub : (⟨h₁₂.toLp (Function.uncurry (H₁ + H₂)), hm₁₂⟩ : P) =
        ⟨h₁.toLp (Function.uncurry H₁), hm₁⟩ + ⟨h₂.toLp (Function.uncurry H₂), hm₂⟩ :=
      Subtype.ext hto
    filter_upwards [hJ_eq h₁₂ hm₁₂, hJ_eq h₁ hm₁, hJ_eq h₂ hm₂,
      Lp.coeFn_add (L ⟨h₁.toLp _, hm₁⟩) (L ⟨h₂.toLp _, hm₂⟩)] with om h0 h1' h2' ha
    rw [h0, hsub, map_add]
    simpa [Pi.add_apply, h1', h2'] using ha
  · -- map_smul
    intro c H ⟨hH, hmH⟩
    have hsm_fn : Function.uncurry (c • H) = c • Function.uncurry H := by
      ext ⟨z, om⟩; rfl
    have hcH : MemLp (Function.uncurry (c • H)) 2 (ν.prod μ) := by
      rw [hsm_fn]; exact hH.const_smul c
    have hto : hcH.toLp (Function.uncurry (c • H)) = c • hH.toLp (Function.uncurry H) := by
      refine Lp.ext ?_
      filter_upwards [hcH.coeFn_toLp, Lp.coeFn_smul c (hH.toLp _), hH.coeFn_toLp] with p h0 hs h1'
      rw [h0, hs, Pi.smul_apply, h1', hsm_fn]; rfl
    have hmcH : hcH.toLp (Function.uncurry (c • H)) ∈ P := by
      rw [hto]; exact P.smul_mem c hmH
    have hsub : (⟨hcH.toLp (Function.uncurry (c • H)), hmcH⟩ : P) =
        c • ⟨hH.toLp (Function.uncurry H), hmH⟩ := Subtype.ext hto
    filter_upwards [hJ_eq hcH hmcH, hJ_eq hH hmH,
      Lp.coeFn_smul c (L ⟨hH.toLp _, hmH⟩)] with om h0 h1' hs
    rw [h0, hsub, map_smul]
    simpa [Pi.smul_apply, h1'] using hs
  · -- isometry
    intro H ⟨hH, hmH⟩
    have hJe := hJ_eq hH hmH
    let u : P := ⟨hH.toLp (Function.uncurry H), hmH⟩
    refine ⟨(Lp.memLp (L u)).ae_eq hJe.symm, ?_, ?_⟩
    · rw [integral_congr_ae hJe]; exact hL_mean u
    · have hsq_eq : ∫ om, (J H om) ^ 2 ∂μ = ∫ om, ((L u) om) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hJe] with om hom
        rw [hom]
      rw [hsq_eq, ← lp_norm_sq_eq_integral_sq (L u), L.norm_map u]
      change ‖(u : Lp ℝ 2 (ν.prod μ))‖ ^ 2 = _
      rw [lp_norm_sq_eq_integral_sq (u : Lp ℝ 2 (ν.prod μ))]
      refine integral_congr_ae ?_
      filter_upwards [hH.coeFn_toLp] with p hp
      rw [hp]; rfl

/-- **Canonical probability space in universe `Type u`** carrying a causal whole-line space-time
white noise $W$ and its adapted Walsh stochastic integral operator $J$ on
$(0, T] \times \mathbb{R}$. -/
theorem exists_isLineWalshIntegralFor.{u} (T : ℝ) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
      IsLineWalshIntegralFor μ ℱ T W J := by
  classical
  let ν : Measure (ℝ × ℝ) := posHalfLineSpaceTimeMeasure
  let H := Lp ℝ 2 ν
  let UH : Type u := ULift.{u} H
  let K : UH → UH → ℝ := fun u v ↦ inner ℝ u.down v.down
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (fun u : UH ↦ u.down)
  let Ω : Type u := UH → ℝ
  let μ : Measure Ω := gaussianProcessLaw (0 : UH → ℝ) K hK
  let toL2 : (ℝ × ℝ → ℝ) → UH := fun φ ↦
    ULift.up (if h : MemLp φ 2 ν then h.toLp φ else 0)
  let W : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ om ↦ om (toL2 φ)
  have hgp_eval : IsGaussianProcess (fun (u : UH) (om : Ω) ↦ om u) μ :=
    isGaussianProcess_eval_gaussianProcessLaw (0 : UH → ℝ) K hK
  have hgp : IsGaussianProcess W μ := hgp_eval.comp_right toL2
  have hmean : ∀ u : UH, ∫ om, om u ∂μ = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ u : UH, MemLp (fun om : Ω ↦ om u) 2 μ := fun u ↦
    (hgp_eval.hasGaussianLaw_eval u).memLp_two
  have hcov_eval : ∀ u v : UH, cov[fun om : Ω ↦ om u, fun om : Ω ↦ om v; μ] = K u v :=
    covariance_eval_gaussianProcessLaw 0 K hK
  have hmul : ∀ u v : UH, ∫ om, om u * om v ∂μ = inner ℝ u.down v.down := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, hcov_eval u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hi : ∀ a b : UH, Integrable (fun om : Ω ↦ om a * om b) μ := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → UH),
      ∫ om, (∑ i : Fin n, c i * om (u i)) ^ 2 ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i).down (u j).down := fun c u ↦ by
    have hexp : ∀ om : Ω, (∑ i, c i * om (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (om (u i) * om (u j)) := fun om ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
  have hzero_sq : ∀ {f : Ω → ℝ}, MemLp f 2 μ → (∫ om, f om ^ 2 ∂μ = 0) → f =ᵐ[μ] 0 :=
    fun hf h0 ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
      filter_upwards [hae] with om hom; exact sq_eq_zero_iff.mp hom
  have htoL2 : ∀ {φ} (h : MemLp φ 2 ν), (toL2 φ).down = h.toLp φ :=
    fun h ↦ by simp only [toL2, h, ↓reduceDIte]
  have hW : IsLineSpaceTimeWhiteNoise μ W := by
    refine ⟨hgp, ?_, ?_, ?_, fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
    · have h0 : (toL2 0).down = 0 := by
        rw [htoL2 MemLp.zero]
        exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
      exact hzero_sq (hlp _) (by simp [W, h0, sq, hmul])
    · intro φ₁ φ₂ h₁ h₂
      have hadd : (toL2 (φ₁ + φ₂)).down = (toL2 φ₁).down + (toL2 φ₂).down := by
        rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]; exact MemLp.toLp_add h₁ h₂
      have hzero := hzero_sq ((hlp (toL2 (φ₁ + φ₂))).sub ((hlp (toL2 φ₁)).add (hlp (toL2 φ₂))))
        (by
          let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
          let p : Fin 3 → UH := fun i ↦
            if i = 0 then toL2 (φ₁ + φ₂) else if i = 1 then toL2 φ₁ else toL2 φ₂
          have hfn : (fun om : Ω ↦ (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2) =
              fun om ↦ (∑ i : Fin 3, c i * om (p i)) ^ 2 := funext fun om ↦ by
            simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
          change ∫ om, (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2 ∂μ = 0
          rw [hfn, hsum_sq c p]
          simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false, hadd,
            inner_add_left, inner_add_right, real_inner_comm (toL2 φ₂).down (toL2 φ₁).down]
          ring)
      filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
    · intro c φ hφ
      have hsm : (toL2 (c • φ)).down = c • (toL2 φ).down := by
        rw [htoL2 (hφ.const_smul c), htoL2 hφ]; exact MemLp.toLp_const_smul c hφ
      have hzero := hzero_sq ((hlp (toL2 (c • φ))).sub ((hlp (toL2 φ)).const_mul c)) (by
        let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
        let p : Fin 2 → UH := fun i ↦ if i = 0 then toL2 (c • φ) else toL2 φ
        have hfn : (fun om : Ω ↦ (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2) =
            fun om ↦ (∑ i : Fin 2, a i * om (p i)) ^ 2 := funext fun om ↦ by
          simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
        change ∫ om, (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2 ∂μ = 0
        rw [hfn, hsum_sq a p]
        simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false, hsm,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring)
      filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
    · rw [show (fun om ↦ W φ₁ om * W φ₂ om) = fun om ↦ om (toL2 φ₁) * om (toL2 φ₂) from rfl,
        hmul, htoL2 h₁, htoL2 h₂, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂
      simp [hz₁, hz₂, mul_comm]
  -- Define canonical causal filtration ℱ t = ⨆ u ∈ pastH t, comap (eval u)
  let pastH : ℝ → Set UH := fun t ↦ {u : UH | ∀ᵐ z ∂ν, t < z.1 → u.down z = 0}
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ ⨆ u ∈ pastH t, MeasurableSpace.comap (fun om : Ω ↦ om u) inferInstance
      mono' := fun s t hst ↦ iSup₂_mono' fun u hu ↦ by
        refine ⟨u, ?_, le_rfl⟩
        have hu' : ∀ᵐ z ∂ν, s < z.1 → u.down z = 0 := hu
        filter_upwards [hu'] with z hz hlt
        exact hz (hst.trans_lt hlt)
      le' := fun t ↦ iSup₂_le fun u _ ↦ (measurable_pi_apply u).comap_le }
  have hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 ν →
      (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y := by
    intro t _ ψ hψ hsupp
    refine ⟨W ψ, ?_, Filter.EventuallyEq.rfl⟩
    have hmem : toL2 ψ ∈ pastH t := by
      change ∀ᵐ z ∂ν, t < z.1 → (toL2 ψ).down z = 0
      rw [htoL2 hψ]
      filter_upwards [hψ.coeFn_toLp] with z hz hlt
      rw [hz, hsupp z hlt]
    exact Measurable.mono (comap_measurable (fun om : Ω ↦ om (toL2 ψ)))
      (le_iSup₂ (f := fun (u : UH) (_ : u ∈ pastH t) ↦
        MeasurableSpace.comap (fun om : Ω ↦ om u) inferInstance) (toL2 ψ) hmem) le_rfl
  have hind : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 ν →
      (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ := by
    intro t _ ψ hψ hsupp
    let u₀ : UH := toL2 ψ
    have horth : ∀ v ∈ pastH t, K u₀ v = 0 := fun v hv ↦ by
      change inner ℝ u₀.down v.down = 0
      rw [htoL2 hψ, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hψ.coeFn_toLp, hv] with z hz hvz
      by_cases hle : z.1 ≤ t
      · simp [hz, hsupp z hle]
      · simp [hvz (not_le.mp hle)]
    -- Independence against every finite subcollection S : Finset (pastH t)
    let mFin : Finset (pastH t) → MeasurableSpace Ω := fun S ↦
      ⨆ v ∈ S, MeasurableSpace.comap (fun om : Ω ↦ om v.val) inferInstance
    have hInd_fin : ∀ S : Finset (pastH t),
        Indep (MeasurableSpace.comap (W ψ) inferInstance) (mFin S) μ := fun S ↦ by
      let I : Finset UH := insert u₀ (S.image Subtype.val)
      have hI : HasGaussianLaw (fun om : Ω ↦ I.restrict om) μ := hgp_eval.hasGaussianLaw I
      let Llin : (I → ℝ) →ₗ[ℝ] (Unit → ℝ) × (S → ℝ) :=
        { toFun := fun x ↦
            (fun _ ↦ x ⟨u₀, Finset.mem_insert_self _ _⟩,
             fun v ↦ x ⟨v.val.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ v.property)⟩)
          map_add' := fun x y ↦ by ext <;> rfl
          map_smul' := fun c x ↦ by ext <;> rfl }
      let Lc : (I → ℝ) →L[ℝ] (Unit → ℝ) × (S → ℝ) := Llin.toContinuousLinearMap
      have hG : HasGaussianLaw (fun om : Ω ↦ (fun _ : Unit ↦ om u₀, fun v : S ↦ om v.val.val)) μ :=
        hI.map_of_measurable Lc Lc.continuous.measurable
      have hIndFun : IndepFun (fun om : Ω ↦ fun _ : Unit ↦ om u₀)
          (fun om : Ω ↦ fun v : S ↦ om v.val.val) μ :=
        HasGaussianLaw.indepFun_of_covariance_eval hG fun _ v ↦ by
          rw [hcov_eval u₀ v.val.val]; exact horth v.val.val v.val.property
      have h1 : IndepFun (W ψ) (fun om : Ω ↦ fun v : S ↦ om v.val.val) μ :=
        hIndFun.comp (measurable_pi_apply ()) measurable_id
      refine indep_of_indep_of_le_right h1 ?_
      refine iSup₂_le fun v hv ↦ ?_
      have hproj : (fun om : Ω ↦ om v.val) = (fun f : S → ℝ ↦ f ⟨v, hv⟩) ∘
          (fun om : Ω ↦ fun w : S ↦ om w.val.val) := rfl
      rw [hproj, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨v, hv⟩ : S)).comap_le
    -- Lift to the supremum ℱ t via indep_iSup_of_directed_le
    have hℱ_eq : ℱ t = ⨆ S : Finset (pastH t), mFin S := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun v hv ↦ ?_
        refine le_iSup_of_le ({⟨v, hv⟩} : Finset (pastH t)) ?_
        exact le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ ({⟨v, hv⟩} : Finset (pastH t))) ↦
          MeasurableSpace.comap (fun om : Ω ↦ om w.val) inferInstance) ⟨v, hv⟩
          (Finset.mem_singleton_self _)
      · refine iSup_le fun S ↦ iSup₂_le fun v _ ↦ ?_
        exact le_iSup₂ (f := fun (u : UH) (_ : u ∈ pastH t) ↦
          MeasurableSpace.comap (fun om : Ω ↦ om u) inferInstance) v.val v.property
    have hdir : Directed (· ≤ ·) mFin := fun S₁ S₂ ↦
      ⟨S₁ ∪ S₂,
        iSup₂_le fun v hv ↦ le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ S₁ ∪ S₂) ↦
          MeasurableSpace.comap (fun om : Ω ↦ om w.val) inferInstance) v
          (Finset.mem_union_left S₂ hv),
        iSup₂_le fun v hv ↦ le_iSup₂ (f := fun (w : pastH t) (_ : w ∈ S₁ ∪ S₂) ↦
          MeasurableSpace.comap (fun om : Ω ↦ om w.val) inferInstance) v
          (Finset.mem_union_right S₁ hv)⟩
    have hInd_full : Indep (MeasurableSpace.comap (W ψ) inferInstance) (ℱ t) μ := by
      rw [hℱ_eq]
      exact (indep_iSup_of_directed_le (fun S ↦ (hInd_fin S).symm)
        (fun S ↦ iSup₂_le fun v _ ↦ (measurable_pi_apply v.val).comap_le)
        (measurable_pi_apply u₀).comap_le hdir).symm
    intro A hA
    exact indep_of_indep_of_le_right hInd_full (measurable_const.indicator hA).comap_le
  obtain ⟨J, hJ⟩ := exists_isLineWalshIntegralFor_of_causal (T := T) hW hcausal hind
  exact ⟨Ω, inferInstance, μ, inferInstance, ℱ, W, J, hJ⟩

end WalshExistence

section WalshOperatorProperties

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}

/-- The predictable Walsh subspace `lineWalshPredictableSubspace μ ℱ T` is closed in $L^2$. -/
theorem isClosed_lineWalshPredictableSubspace (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    IsClosed (lineWalshPredictableSubspace μ ℱ T :
      Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))) := by
  rw [lineWalshPredictableSubspace_def]
  exact isClosed_closure

/-- Completeness of `lineWalshPredictableSubspace μ ℱ T` as a closed subspace of $L^2$. -/
instance completeSpace_lineWalshPredictableSubspace (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) :=
  (isClosed_lineWalshPredictableSubspace μ ℱ T).isComplete.completeSpace_coe

/-- Subtraction linearity of any adapted Walsh integral operator. -/
theorem IsLineWalshIntegralFor.map_sub (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    J (H₁ - H₂) =ᵐ[μ] J H₁ - J H₂ := by
  have hneg_pred : IsLinePredictableWalshIntegrand μ ℱ T (-H₂) := by
    rcases h₂ with ⟨h₂_lp, h₂_mem⟩
    have hneg_fn : Function.uncurry (-H₂) = -Function.uncurry H₂ := by ext ⟨z, om⟩; rfl
    have hneg_lp : MemLp (Function.uncurry (-H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [hneg_fn]; exact h₂_lp.neg
    refine ⟨hneg_lp, ?_⟩
    have hto : hneg_lp.toLp (Function.uncurry (-H₂)) = -h₂_lp.toLp (Function.uncurry H₂) := by
      refine Lp.ext ?_
      filter_upwards [hneg_lp.coeFn_toLp, Lp.coeFn_neg (h₂_lp.toLp _), h₂_lp.coeFn_toLp]
        with p h0 hn h2'
      rw [h0, hn, Pi.neg_apply, h2', hneg_fn]; rfl
    rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).neg_mem h₂_mem
  have hneg : J (-H₂) =ᵐ[μ] -J H₂ := by
    have hsm := hJ.map_smul (-1 : ℝ) H₂ h₂
    filter_upwards [hsm] with om hom
    simpa [neg_one_smul] using hom
  have hadd := hJ.map_add H₁ (-H₂) h₁ hneg_pred
  filter_upwards [hadd, hneg] with om ha hn
  have hsub : H₁ - H₂ = H₁ + -H₂ := sub_eq_add_neg H₁ H₂
  rw [hsub]
  simpa [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, hn] using ha

/-- Predictable integrands that agree a.e. under `posHalfLineSpaceTimeMeasure.prod μ` have
almost-surely equal Walsh integrals. -/
theorem IsLineWalshIntegralFor.ae_eq_of_ae_eq (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂)
    (heq : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H₂) :
    J H₁ =ᵐ[μ] J H₂ := by
  have hsub_pred : IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
    rcases h₁ with ⟨h₁_lp, h₁_mem⟩
    rcases h₂ with ⟨h₂_lp, h₂_mem⟩
    have hfn : Function.uncurry (H₁ - H₂) = Function.uncurry H₁ - Function.uncurry H₂ := by
      ext ⟨z, om⟩; rfl
    have hsub_lp : MemLp (Function.uncurry (H₁ - H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [hfn]; exact h₁_lp.sub h₂_lp
    refine ⟨hsub_lp, ?_⟩
    have hto : hsub_lp.toLp (Function.uncurry (H₁ - H₂)) =
        h₁_lp.toLp (Function.uncurry H₁) - h₂_lp.toLp (Function.uncurry H₂) := by
      refine Lp.ext ?_
      filter_upwards [hsub_lp.coeFn_toLp, Lp.coeFn_sub (h₁_lp.toLp _) (h₂_lp.toLp _),
        h₁_lp.coeFn_toLp, h₂_lp.coeFn_toLp] with p h0 hs h1' h2'
      rw [h0, hs, Pi.sub_apply, h1', h2', hfn]; rfl
    rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).sub_mem h₁_mem h₂_mem
  have hisom := hJ.isometry (H₁ - H₂) hsub_pred
  have hzero_rhs : ∫ p, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [heq] with p hp
    have h1 : H₁ p.1 p.2 = H₂ p.1 p.2 := hp
    simp [Pi.sub_apply, h1]
  have hzero_lhs : ∫ om, (J H₁ om - J H₂ om) ^ 2 ∂μ = 0 := by
    have hsub := hJ.map_sub h₁ h₂
    have hcongr : ∫ om, (J H₁ om - J H₂ om) ^ 2 ∂μ = ∫ om, (J (H₁ - H₂) om) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub] with om hom
      have h1 : J (H₁ - H₂) om = J H₁ om - J H₂ om := hom
      rw [h1]
    rw [hcongr, hisom.2.2, hzero_rhs]
  have hint : Integrable (fun om ↦ (J H₁ om - J H₂ om) ^ 2) μ :=
    ((hJ.isometry H₁ h₁).1.sub (hJ.isometry H₂ h₂).1).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero_lhs
  filter_upwards [hae] with om hom
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

/-- Polarization of the Itô–Walsh isometry: $\mathbb{E}[J(H_1) J(H_2)] = \int H_1 H_2$. -/
theorem IsLineWalshIntegralFor.inner_eq (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (h₁ : IsLinePredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsLinePredictableWalshIntegrand μ ℱ T H₂) :
    ∫ om, J H₁ om * J H₂ om ∂μ =
      ∫ p, H₁ p.1 p.2 * H₂ p.1 p.2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
  have hadd_pred : IsLinePredictableWalshIntegrand μ ℱ T (H₁ + H₂) := by
    rcases h₁ with ⟨h₁_lp, h₁_mem⟩
    rcases h₂ with ⟨h₂_lp, h₂_mem⟩
    have hfn : Function.uncurry (H₁ + H₂) = Function.uncurry H₁ + Function.uncurry H₂ := by
      ext ⟨z, om⟩; rfl
    have hadd_lp : MemLp (Function.uncurry (H₁ + H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [hfn]; exact h₁_lp.add h₂_lp
    refine ⟨hadd_lp, ?_⟩
    have hto : hadd_lp.toLp (Function.uncurry (H₁ + H₂)) =
        h₁_lp.toLp (Function.uncurry H₁) + h₂_lp.toLp (Function.uncurry H₂) := by
      refine Lp.ext ?_
      filter_upwards [hadd_lp.coeFn_toLp, Lp.coeFn_add (h₁_lp.toLp _) (h₂_lp.toLp _),
        h₁_lp.coeFn_toLp, h₂_lp.coeFn_toLp] with p h0 ha h1' h2'
      rw [h0, ha, Pi.add_apply, h1', h2', hfn]; rfl
    rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).add_mem h₁_mem h₂_mem
  have hsub_pred : IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
    rcases h₁ with ⟨h₁_lp, h₁_mem⟩
    rcases h₂ with ⟨h₂_lp, h₂_mem⟩
    have hfn : Function.uncurry (H₁ - H₂) = Function.uncurry H₁ - Function.uncurry H₂ := by
      ext ⟨z, om⟩; rfl
    have hsub_lp : MemLp (Function.uncurry (H₁ - H₂)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [hfn]; exact h₁_lp.sub h₂_lp
    refine ⟨hsub_lp, ?_⟩
    have hto : hsub_lp.toLp (Function.uncurry (H₁ - H₂)) =
        h₁_lp.toLp (Function.uncurry H₁) - h₂_lp.toLp (Function.uncurry H₂) := by
      refine Lp.ext ?_
      filter_upwards [hsub_lp.coeFn_toLp, Lp.coeFn_sub (h₁_lp.toLp _) (h₂_lp.toLp _),
        h₁_lp.coeFn_toLp, h₂_lp.coeFn_toLp] with p h0 hs h1' h2'
      rw [h0, hs, Pi.sub_apply, h1', h2', hfn]; rfl
    rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).sub_mem h₁_mem h₂_mem
  have hi_add := (hJ.isometry (H₁ + H₂) hadd_pred).2.2
  have hi_sub := (hJ.isometry (H₁ - H₂) hsub_pred).2.2
  have hl : ∫ om, (J (H₁ + H₂) om) ^ 2 ∂μ - ∫ om, (J (H₁ - H₂) om) ^ 2 ∂μ =
      4 * ∫ om, J H₁ om * J H₂ om ∂μ := by
    rw [← integral_sub (hJ.isometry _ hadd_pred).1.integrable_sq
      (hJ.isometry _ hsub_pred).1.integrable_sq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hJ.map_add H₁ H₂ h₁ h₂, hJ.map_sub h₁ h₂] with om ha hs
    have h1 : J (H₁ + H₂) om = J H₁ om + J H₂ om := ha
    have h2 : J (H₁ - H₂) om = J H₁ om - J H₂ om := hs
    rw [h1, h2]; ring
  have hr : ∫ p, ((H₁ + H₂) p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) -
      ∫ p, ((H₁ - H₂) p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      4 * ∫ p, H₁ p.1 p.2 * H₂ p.1 p.2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    have h_add_sq : Integrable (fun p : (ℝ × ℝ) × Ω ↦ ((H₁ + H₂) p.1 p.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μ) := hadd_pred.choose.integrable_sq
    have h_sub_sq : Integrable (fun p : (ℝ × ℝ) × Ω ↦ ((H₁ - H₂) p.1 p.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μ) := hsub_pred.choose.integrable_sq
    rw [← integral_sub h_add_sq h_sub_sq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  linarith

/-- Currying a representative of an element of `lineWalshPredictableSubspace` yields a predictable
Walsh integrand. -/
lemma isLinePredictableWalshIntegrand_curry_coe
    (u : lineWalshPredictableSubspace μ ℱ T) :
    IsLinePredictableWalshIntegrand μ ℱ T (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) := by
  refine ⟨Lp.memLp u.val, ?_⟩
  change (Lp.memLp u.val).toLp (u.val : (ℝ × ℝ) × Ω → ℝ) ∈ lineWalshPredictableSubspace μ ℱ T
  rw [Lp.toLp_coeFn u.val (Lp.memLp u.val)]
  exact u.property

/-- Linear isometry $L_J : \mathcal{P}_T \to_{\mathrm{li}} L^2(\mu)$ induced by any adapted
Walsh integral operator $J$. -/
noncomputable def IsLineWalshIntegralFor.toLpIsometry (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    lineWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  { toFun := fun u ↦ (hJ.isometry _ (isLinePredictableWalshIntegrand_curry_coe u)).1.toLp
      (J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)))
    map_add' := fun u v ↦ by
      let ν := posHalfLineSpaceTimeMeasure
      let hpred := fun w : lineWalshPredictableSubspace μ ℱ T ↦
        isLinePredictableWalshIntegrand_curry_coe w
      refine Lp.ext ?_
      have hsum_ae : Function.uncurry (Function.curry ((u + v).val : (ℝ × ℝ) × Ω → ℝ)) =ᵐ[ν.prod μ]
          Function.uncurry (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ) +
            Function.curry (v.val : (ℝ × ℝ) × Ω → ℝ)) := by
        filter_upwards [Lp.coeFn_add u.val v.val] with p hp; exact hp
      have hadd_pred : IsLinePredictableWalshIntegrand μ ℱ T
          (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ) + Function.curry (v.val : (ℝ × ℝ) × Ω →
              ℝ)) := by
        refine ⟨(Lp.memLp u.val).add (Lp.memLp v.val), ?_⟩
        have hto : ((Lp.memLp u.val).add (Lp.memLp v.val)).toLp
            (Function.uncurry (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ) +
              Function.curry (v.val : (ℝ × ℝ) × Ω → ℝ))) = u.val + v.val := by
          refine Lp.ext ?_
          filter_upwards [((Lp.memLp u.val).add (Lp.memLp v.val)).coeFn_toLp,
            Lp.coeFn_add u.val v.val] with p h1 h2
          exact h1.trans h2.symm
        rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).add_mem u.property v.property
      filter_upwards [(hJ.isometry _ (hpred (u + v))).1.coeFn_toLp,
        Lp.coeFn_add ((hJ.isometry _ (hpred u)).1.toLp _) ((hJ.isometry _ (hpred v)).1.toLp _),
        (hJ.isometry _ (hpred u)).1.coeFn_toLp, (hJ.isometry _ (hpred v)).1.coeFn_toLp,
        hJ.ae_eq_of_ae_eq (hpred (u + v)) hadd_pred hsum_ae,
        hJ.map_add _ _ (hpred u) (hpred v)] with om h0 ha hu hv heq hma
      rw [h0, ha, Pi.add_apply, hu, hv, heq]
      exact hma
    map_smul' := fun c u ↦ by
      let ν := posHalfLineSpaceTimeMeasure
      let hpred := fun w : lineWalshPredictableSubspace μ ℱ T ↦
        isLinePredictableWalshIntegrand_curry_coe w
      refine Lp.ext ?_
      have hsm_ae : Function.uncurry (Function.curry ((c • u).val : (ℝ × ℝ) × Ω → ℝ)) =ᵐ[ν.prod μ]
          Function.uncurry (c • Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) := by
        filter_upwards [Lp.coeFn_smul c u.val] with p hp; exact hp
      have hsm_pred : IsLinePredictableWalshIntegrand μ ℱ T
          (c • Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) := by
        refine ⟨(Lp.memLp u.val).const_smul c, ?_⟩
        have hto : ((Lp.memLp u.val).const_smul c).toLp
            (Function.uncurry (c • Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ))) = c • u.val := by
          refine Lp.ext ?_
          filter_upwards [((Lp.memLp u.val).const_smul c).coeFn_toLp,
            Lp.coeFn_smul c u.val] with p h1 h2
          exact h1.trans h2.symm
        rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).smul_mem c u.property
      filter_upwards [(hJ.isometry _ (hpred (c • u))).1.coeFn_toLp,
        Lp.coeFn_smul c ((hJ.isometry _ (hpred u)).1.toLp _),
        (hJ.isometry _ (hpred u)).1.coeFn_toLp,
        hJ.ae_eq_of_ae_eq (hpred (c • u)) hsm_pred hsm_ae,
        hJ.map_smul c _ (hpred u)] with om h0 hs hu heq hms
      simp only [RingHom.id_apply]
      rw [h0, hs, Pi.smul_apply, hu, heq]
      exact hms
    norm_map' := fun u ↦ by
      let hpred := fun w : lineWalshPredictableSubspace μ ℱ T ↦
        isLinePredictableWalshIntegrand_curry_coe w
      have hsq : ‖(hJ.isometry _ (hpred u)).1.toLp
          (J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)))‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq]
        have h1 : ∫ om, (((hJ.isometry _ (hpred u)).1.toLp _) om) ^ 2 ∂μ =
            ∫ om, (J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) om) ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(hJ.isometry _ (hpred u)).1.coeFn_toLp] with om hom
          rw [hom]
        rw [h1, (hJ.isometry _ (hpred u)).2.2]
        exact (lp_norm_sq_eq_integral_sq u.val).symm
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg ((hJ.isometry _ (hpred u)).1.toLp _), norm_nonneg u] }

/-- `toLpIsometry` recovers $J(H)$ a.e. for every predictable integrand $H$. -/
theorem IsLineWalshIntegralFor.toLpIsometry_coeFn_ae (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ}
    (hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hm : hH.toLp (Function.uncurry H) ∈ lineWalshPredictableSubspace μ ℱ T) :
    (hJ.toLpIsometry ⟨hH.toLp (Function.uncurry H), hm⟩ : Ω → ℝ) =ᵐ[μ] J H := by
  let u : lineWalshPredictableSubspace μ ℱ T := ⟨hH.toLp (Function.uncurry H), hm⟩
  have hpred_u := isLinePredictableWalshIntegrand_curry_coe u
  have h1 : (hJ.toLpIsometry u : Ω → ℝ) =ᵐ[μ] J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) :=
    (hJ.isometry _ hpred_u).1.coeFn_toLp
  have h2 : J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) =ᵐ[μ] J H :=
    hJ.ae_eq_of_ae_eq hpred_u ⟨hH, hm⟩ hH.coeFn_toLp
  exact h1.trans h2

/-- Every element of `toLpIsometry` has zero expectation. -/
@[simp] theorem IsLineWalshIntegralFor.integral_toLpIsometry
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (u : lineWalshPredictableSubspace μ ℱ T) :
    ∫ om, (hJ.toLpIsometry u) om ∂μ = 0 := by
  have hpred_u := isLinePredictableWalshIntegrand_curry_coe u
  have h1 : (hJ.toLpIsometry u : Ω → ℝ) =ᵐ[μ] J (Function.curry (u.val : (ℝ × ℝ) × Ω → ℝ)) :=
    (hJ.isometry _ hpred_u).1.coeFn_toLp
  rw [integral_congr_ae h1]
  exact (hJ.isometry _ hpred_u).2.1

/-- The induced `toLpIsometry` is uniquely determined by the driving white noise $W$. -/
theorem IsLineWalshIntegralFor.toLpIsometry_eq_of_same_whiteNoise
    {J₁ J₂ : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ₁ : IsLineWalshIntegralFor μ ℱ T W J₁) (hJ₂ : IsLineWalshIntegralFor μ ℱ T W J₂) :
    hJ₁.toLpIsometry = hJ₂.toLpIsometry := by
  ext1 u
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  let S : Set (Lp ℝ 2 (ν.prod μ)) :=
    {v | (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ v = h_lp.toLp _) ∨
      ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
        0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
          MemLp Y ⊤ μ ∧ v = h_lp.toLp _}
  -- Closed submodule of P on which hJ₁.toLpIsometry and hJ₂.toLpIsometry agree
  let K : Submodule ℝ P := LinearMap.eqLocus hJ₁.toLpIsometry.toLinearMap
    hJ₂.toLpIsometry.toLinearMap
  have hK_closed : IsClosed (K : Set P) :=
    isClosed_eq hJ₁.toLpIsometry.continuous hJ₂.toLpIsometry.continuous
  have hS_sub : ∀ v ∈ S, ∃ hv : v ∈ P, (⟨v, hv⟩ : P) ∈ K := by
    rintro v (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
    · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) ∈ P := by
        dsimp only [P]
        rw [lineWalshPredictableSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))
      refine ⟨hv, ?_⟩
      change hJ₁.toLpIsometry ⟨h_lp.toLp _, hv⟩ = hJ₂.toLpIsometry ⟨h_lp.toLp _, hv⟩
      refine Lp.ext ?_
      exact (hJ₁.toLpIsometry_coeFn_ae (H := fun z _ ↦ ψ z) h_lp hv).trans
        ((hJ₁.det_eq ψ hψ hsupp).trans
          ((hJ₂.det_eq ψ hψ hsupp).symm.trans
            (hJ₂.toLpIsometry_coeFn_ae (H := fun z _ ↦ ψ z) h_lp hv).symm))
    · have hv : h_lp.toLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) ∈ P := by
        dsimp only [P]
        rw [lineWalshPredictableSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inr ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩))
      refine ⟨hv, ?_⟩
      change hJ₁.toLpIsometry ⟨h_lp.toLp _, hv⟩ = hJ₂.toLpIsometry ⟨h_lp.toLp _, hv⟩
      refine Lp.ext ?_
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0
      exact (hJ₁.toLpIsometry_coeFn_ae (H := H) h_lp hv).trans
        ((hJ₁.rect_eq a b ha hab hbT φ hφ Y hYm hYinf).trans
          ((hJ₂.rect_eq a b ha hab hbT φ hφ Y hYm hYinf).symm.trans
            (hJ₂.toLpIsometry_coeFn_ae (H := H) h_lp hv).symm))
  -- Lift to span(S) inside P, then closure
  have hspan_sub : ∀ v ∈ Submodule.span ℝ S, ∃ hv : v ∈ P, (⟨v, hv⟩ : P) ∈ K := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hS_sub x hx
    | zero => exact ⟨P.zero_mem, K.zero_mem⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨hx, hKx⟩; rcases ihy with ⟨hy, hKy⟩
      exact ⟨P.add_mem hx hy, K.add_mem hKx hKy⟩
    | smul c x _ ihx =>
      rcases ihx with ⟨hx, hKx⟩
      exact ⟨P.smul_mem c hx, K.smul_mem c hKx⟩
  have hu_cl : (u : Lp ℝ 2 (ν.prod μ)) ∈
      closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := by
    have hmem : ∀ v : Lp ℝ 2 (ν.prod μ), v ∈ lineWalshPredictableSubspace μ ℱ T →
        v ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ν.prod μ))) := fun v hv ↦ by
      rw [lineWalshPredictableSubspace_def] at hv
      exact hv
    exact hmem u.val u.property
  have hu_K : u ∈ K := by
    change u ∈ (K : Set P)
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
    obtain ⟨hvP, hvK⟩ := hspan_sub v hv_span
    exact ⟨⟨v, hvP⟩, hvK, hv_dist⟩
  exact hu_K

/-- Two adapted Walsh integral operators driven by the same white noise agree a.e. on every
predictable integrand. -/
theorem IsLineWalshIntegralFor.ae_eq_of_same_whiteNoise
    {J₁ J₂ : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ₁ : IsLineWalshIntegralFor μ ℱ T W J₁) (hJ₂ : IsLineWalshIntegralFor μ ℱ T W J₂)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    J₁ H =ᵐ[μ] J₂ H := by
  rcases hH with ⟨hH_lp, hH_mem⟩
  have h1 := hJ₁.toLpIsometry_coeFn_ae hH_lp hH_mem
  have h2 := hJ₂.toLpIsometry_coeFn_ae hH_lp hH_mem
  rw [hJ₁.toLpIsometry_eq_of_same_whiteNoise hJ₂] at h1
  exact h1.symm.trans h2

/-- **Abstract Stochastic Fubini** for `IsLineWalshIntegralFor.toLpIsometry`: Bochner integration
over any parameter space commutes with the Walsh integral isometry. -/
theorem IsLineWalshIntegralFor.integral_comp_comm {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (φ : α → lineWalshPredictableSubspace μ ℱ T) :
    ∫ a, hJ.toLpIsometry (φ a) ∂ρ = hJ.toLpIsometry (∫ a, φ a ∂ρ) :=
  hJ.toLpIsometry.integral_comp_comm φ

end WalshOperatorProperties

end ProbabilityTheory
