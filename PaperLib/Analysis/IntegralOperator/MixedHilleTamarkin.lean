module

public import PaperLib.Analysis.IntegralOperator.RegularKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Off-Diagonal Mixed-Norm Hille–Tamarkin Integral Operators and Power Kernels

Theory of off-diagonal $(p_1, q_1, p_2)$ Hille–Tamarkin integral kernels and operators mapping
$L^{p_1}(\nu; \mathbb{K})$ into $L^{p_2}(\mu; \mathbb{K})$ for Hölder conjugate exponents
$1 < p_1, q_1 < \infty$ ($1 / p_1 + 1 / q_1 = 1$) and arbitrary target exponent
$1 \le p_2 < \infty$ (including the contracting regime $p_2 < p_1$), together with one-dimensional
Japanese-bracket and shifted power-decay integral identities on $(\mathbb{R}, \mathrm{volume})$,
mixed-norm boundedness and everywhere fiberwise integrability for polynomially weighted power
kernels, and concrete positive and critical-exponent sharpness witnesses on
$L^4(\mathbb{R}) \to L^2(\mathbb{R})$.

## Main declarations

- `IsMixedHilleTamarkinKernel`, `isMixedHilleTamarkinKernel_iff`,
  `IsMixedHilleTamarkinKernel.holderConjugate`, `IsMixedHilleTamarkinKernel.one_le_target`,
  `IsMixedHilleTamarkinKernel.aestronglyMeasurable`, `IsMixedHilleTamarkinKernel.lintegral_lt_top`,
  `IsMixedHilleTamarkinKernel.fact_one_le_ofReal_source`,
  `IsMixedHilleTamarkinKernel.fact_one_le_ofReal_target`, `isMixedHilleTamarkinKernel_self_iff`,
  `isMixedHilleTamarkinKernel_of_integrable_rpow`, `lintegral_mixedHilleTamarkin_le_of_ae_norm_le`,
  `rpow_lintegral_mixedHilleTamarkin_le_of_ae_norm_le`, `IsMixedHilleTamarkinKernel.mono`.
- `IsMixedHilleTamarkinKernel.congr_ae`, `IsMixedHilleTamarkinKernel.zero`,
  `IsMixedHilleTamarkinKernel.neg`, `IsMixedHilleTamarkinKernel.smul`,
  `IsMixedHilleTamarkinKernel.add`, `IsMixedHilleTamarkinKernel.sub`,
  `IsMixedHilleTamarkinKernel.sum`, `rpow_lintegral_mixedHilleTamarkin_mul_eq`,
  `toReal_rpow_lintegral_mixedHilleTamarkin_mul_eq`, `isMixedHilleTamarkinKernel_mul`.
- `eLpNorm_lintegral_mul_le_mixedHilleTamarkin`, `ae_integrable_mixedHilleTamarkin_mul`,
  `eLpNorm_integral_mul_le_mixedHilleTamarkin`, `memLp_integral_mul_mixedHilleTamarkin`,
  `mixedHilleTamarkinCLM`, `coeFn_mixedHilleTamarkinCLM`, `mixedHilleTamarkinCLM_eq_iff`,
  `norm_mixedHilleTamarkinCLM_le`, `mixedHilleTamarkinCLM_congr_ae`, `mixedHilleTamarkinCLM_zero`,
  `mixedHilleTamarkinCLM_neg`, `mixedHilleTamarkinCLM_smul`, `mixedHilleTamarkinCLM_add`,
  `mixedHilleTamarkinCLM_sub`, `mixedHilleTamarkinCLM_sum`, `norm_mixedHilleTamarkinCLM_sub_le`,
  `mixedHilleTamarkinCLM_mul_apply`, `mixedHilleTamarkinCLM_self_eq_hilleTamarkinCLM`.
- `integrable_one_add_abs_rpow_iff`, `integral_one_add_abs_rpow`,
  `integrable_one_add_abs_add_abs_rpow_iff`, `integral_one_add_abs_add_abs_rpow`,
  `isMixedHilleTamarkinKernel_weighted_power_of_bound`,
  `isMixedHilleTamarkinKernel_mul_weighted_power_of_bound`, `integrable_power_kernel_mul_of_le`.
- `isMixedHilleTamarkinKernel_one_add_abs_add_abs_rpow_iff`,
  `isMixedHilleTamarkinKernel_inv_sq_four_two`, `memLp_four_inv_sqrt_one_add_abs`,
  `not_memLp_two_inv_sqrt_one_add_abs`, `mixedHilleTamarkinCLM_inv_sq_four_two_apply_ne_zero`,
  `mixedHilleTamarkinCLM_inv_sq_four_two_ne_zero`, `memLp_row_critical_four_two`,
  `not_isMixedHilleTamarkinKernel_critical_four_two`,
  `not_memLp_two_integral_critical_mul_indicator`.

## References

* Victor Polunin, Vladimir Vasilyev, Nelly Erygina, *Mapping properties of certain integral
  operators*, arXiv:2305.08214 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private shared helpers -/

section PrivateHelpers

private theorem ae_aemeasurable_left_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) : ∀ᵐ x ∂μ, AEMeasurable (f x) ν :=
  (Measure.ae_ae_of_ae_prod hf.ae_eq_mk).mono fun _ hx ↦
    (hf.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx.mono fun _ ↦ Eq.symm)

private theorem rpow_add_le_two_rpow_mul {a b : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ≥0∞) ^ r * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ r
      ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow h1 hr
    _ = (2 : ℝ≥0∞) ^ r * (max a b) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr
    _ ≤ (2 : ℝ≥0∞) ^ r * (a ^ r + b ^ r) := by
        gcongr
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; exact le_add_self
        · rw [max_eq_left hab]; exact le_self_add

private theorem holderConjugate_ennreal_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (by have := hpq.pos; positivity) (by have := hpq.symm.pos; positivity),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

end PrivateHelpers

/-! ### Section 1: Off-diagonal Hille–Tamarkin kernels, domination, and algebraic closure -/

section MixedKernel

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- A kernel `K : α → β → E` is an **off-diagonal `(p₁, q₁, p₂)` Hille–Tamarkin kernel** with
respect to `(μ, ν)` if `1 < p₁, q₁ < ∞` are Hölder conjugate exponents, `1 ≤ p₂ < ∞`, `uncurry K`
is `(μ.prod ν)`-almost everywhere strongly measurable, and the mixed norm functional
`∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ` is finite. -/
def IsMixedHilleTamarkinKernel [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β)
    (p₁ q₁ p₂ : ℝ) (K : α → β → E) : Prop :=
  p₁.HolderConjugate q₁ ∧ 1 ≤ p₂ ∧ AEStronglyMeasurable (uncurry K) (μ.prod ν) ∧
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ < ∞

/-- Definitional unfolding of `IsMixedHilleTamarkinKernel`. -/
theorem isMixedHilleTamarkinKernel_iff [NormedAddCommGroup E] {p₁ q₁ p₂ : ℝ} {K : α → β → E} :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K ↔
      p₁.HolderConjugate q₁ ∧ 1 ≤ p₂ ∧ AEStronglyMeasurable (uncurry K) (μ.prod ν) ∧
        ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ < ∞ := Iff.rfl

section ProjectionsAndDomination

variable [NormedAddCommGroup E] {p₁ q₁ p₂ : ℝ} {K : α → β → E}

/-- Projection extracting `p₁.HolderConjugate q₁`. -/
theorem IsMixedHilleTamarkinKernel.holderConjugate
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) : p₁.HolderConjugate q₁ := hK.1

/-- Projection extracting `1 ≤ p₂`. -/
theorem IsMixedHilleTamarkinKernel.one_le_target
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) : 1 ≤ p₂ := hK.2.1

/-- Projection extracting `(μ.prod ν)`-almost everywhere strong measurability. -/
theorem IsMixedHilleTamarkinKernel.aestronglyMeasurable
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    AEStronglyMeasurable (uncurry K) (μ.prod ν) := hK.2.2.1

/-- Projection extracting finiteness of the mixed-norm double integral. -/
theorem IsMixedHilleTamarkinKernel.lintegral_lt_top
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ < ∞ := hK.2.2.2

/-- Source exponent `p₁` of a mixed Hille–Tamarkin kernel satisfies `1 ≤ ENNReal.ofReal p₁`. -/
theorem IsMixedHilleTamarkinKernel.fact_one_le_ofReal_source
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) : Fact (1 ≤ ENNReal.ofReal p₁) :=
  ⟨by simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.1 hK.holderConjugate).1.le⟩

/-- Target exponent `p₂` of a mixed Hille–Tamarkin kernel satisfies `1 ≤ ENNReal.ofReal p₂`. -/
theorem IsMixedHilleTamarkinKernel.fact_one_le_ofReal_target
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) : Fact (1 ≤ ENNReal.ofReal p₂) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK.one_le_target⟩

/-- At `p₂ = p₁ = p`, `IsMixedHilleTamarkinKernel` coincides with the diagonal
`IsHilleTamarkinKernel`. -/
@[simp]
theorem isMixedHilleTamarkinKernel_self_iff {p q : ℝ} {K : α → β → E} :
    IsMixedHilleTamarkinKernel μ ν p q p K ↔ IsHilleTamarkinKernel μ ν p q K := by
  rw [isMixedHilleTamarkinKernel_iff, isHilleTamarkinKernel_iff]
  exact ⟨fun ⟨hpq, _, hm, hlt⟩ ↦ ⟨hpq, hm, hlt⟩,
    fun ⟨hpq, hm, hlt⟩ ↦ ⟨hpq, (Real.holderConjugate_iff.1 hpq).1.le, hm, hlt⟩⟩

/-- Real-valued Bochner integrability criterion for `IsMixedHilleTamarkinKernel`. -/
theorem isMixedHilleTamarkinKernel_of_integrable_rpow (hpq : p₁.HolderConjugate q₁)
    (hp₂ : 1 ≤ p₂) (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y ↦ ‖K x y‖ ^ q₁) ν)
    (houter : Integrable (fun x ↦ (∫ y, ‖K x y‖ ^ q₁ ∂ν) ^ (p₂ / q₁)) μ) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K := by
  have hp₂0 : 0 ≤ p₂ := zero_le_one.trans hp₂
  have hq₁0 : 0 ≤ q₁ := hpq.symm.pos.le
  refine ⟨hpq, hp₂, hK, ?_⟩
  have hcongr : (fun x ↦ (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal ((∫ y, ‖K x y‖ ^ q₁ ∂ν) ^ (p₂ / q₁)) :=
    hrow.mono fun x hx ↦ by
      dsimp only
      rw [show ∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν = ENNReal.ofReal (∫ y, ‖K x y‖ ^ q₁ ∂ν) by
          rw [ofReal_integral_eq_lintegral_ofReal hx
            (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          exact lintegral_congr fun _ ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₁0],
        ← ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (div_nonneg hp₂0 hq₁0)]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal houter
    (.of_forall fun _ ↦ Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  exact ENNReal.ofReal_lt_top

/-- Mixed-norm `lintegral` monotonicity under `(μ.prod ν)`-almost everywhere norm domination. -/
theorem lintegral_mixedHilleTamarkin_le_of_ae_norm_le [NormedAddCommGroup F] [SFinite ν]
    (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂) {G : α → β → F}
    (hle : ∀ᵐ z ∂μ.prod ν, ‖K z.1 z.2‖ ≤ ‖G z.1 z.2‖) :
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ ≤
      ∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ := by
  refine lintegral_mono_ae ((Measure.ae_ae_of_ae_prod hle).mono fun x hx ↦ ?_)
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hx.mono fun y hy ↦ ?_)) (div_nonneg hp₂ hq₁)
  refine ENNReal.rpow_le_rpow ?_ hq₁
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hy

/-- Mixed `L^{p₂}(μ; L^{q₁}(ν))` norm monotonicity under `(μ.prod ν)`-a.e. norm domination. -/
theorem rpow_lintegral_mixedHilleTamarkin_le_of_ae_norm_le [NormedAddCommGroup F] [SFinite ν]
    (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂) {G : α → β → F}
    (hle : ∀ᵐ z ∂μ.prod ν, ‖K z.1 z.2‖ ≤ ‖G z.1 z.2‖) :
    (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) ≤
      (∫⁻ x, (∫⁻ y, ‖G x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) :=
  ENNReal.rpow_le_rpow (lintegral_mixedHilleTamarkin_le_of_ae_norm_le hq₁ hp₂ hle)
    (one_div_nonneg.2 hp₂)

/-- Domination monotonicity: if `G` is an off-diagonal `(p₁, q₁, p₂)` Hille–Tamarkin kernel and
`K` is `(μ.prod ν)`-a.e. strongly measurable with `‖K z.1 z.2‖ ≤ ‖G z.1 z.2‖` a.e., then `K` is
also `(p₁, q₁, p₂)` Hille–Tamarkin. -/
theorem IsMixedHilleTamarkinKernel.mono [NormedAddCommGroup F] [SFinite ν] {G : α → β → F}
    (hG : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ G)
    (hK_meas : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (hle : ∀ᵐ z ∂μ.prod ν, ‖K z.1 z.2‖ ≤ ‖G z.1 z.2‖) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K :=
  ⟨hG.holderConjugate, hG.one_le_target, hK_meas,
    (lintegral_mixedHilleTamarkin_le_of_ae_norm_le hG.holderConjugate.symm.pos.le
      (zero_le_one.trans hG.one_le_target) hle).trans_lt hG.lintegral_lt_top⟩

end ProjectionsAndDomination

section KernelAlgebra

variable [NormedAddCommGroup E] {p₁ q₁ p₂ : ℝ}

/-- Invariance of `IsMixedHilleTamarkinKernel` under `(μ.prod ν)`-almost everywhere equality. -/
theorem IsMixedHilleTamarkinKernel.congr_ae [SFinite ν] {K K' : α → β → E}
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) (hEq : uncurry K =ᵐ[μ.prod ν] uncurry K') :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K' :=
  hK.mono (hK.aestronglyMeasurable.congr hEq)
    (hEq.mono fun z hz ↦ by dsimp only [uncurry] at hz; rw [hz])

/-- The zero kernel is `(p₁, q₁, p₂)` Hille–Tamarkin for all valid exponents. -/
theorem IsMixedHilleTamarkinKernel.zero (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun _ _ ↦ (0 : E)) := by
  refine ⟨hpq, hp₂, aestronglyMeasurable_zero, ?_⟩
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hp₂
  simp [hpq.symm.pos, div_pos hp₂0 hpq.symm.pos]

/-- Negation preserves `IsMixedHilleTamarkinKernel`. -/
theorem IsMixedHilleTamarkinKernel.neg {K : α → β → E}
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ -K x y) := by
  refine ⟨hK.holderConjugate, hK.one_le_target, hK.aestronglyMeasurable.neg, ?_⟩
  simpa only [eNorm_neg] using hK.lintegral_lt_top

/-- Scalar multiplication preserves `IsMixedHilleTamarkinKernel`. -/
theorem IsMixedHilleTamarkinKernel.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {K : α → β → E} (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ c • K x y) := by
  have hpq := hK.holderConjugate
  have hq₁0 : 0 ≤ q₁ := hpq.symm.pos.le
  have hp₂0 : 0 ≤ p₂ := zero_le_one.trans hK.one_le_target
  have hr0 : 0 ≤ p₂ / q₁ := div_nonneg hp₂0 hq₁0
  refine ⟨hpq, hK.one_le_target, hK.aestronglyMeasurable.const_smul c, ?_⟩
  have hc_q : ‖c‖ₑ ^ q₁ ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq₁0 eNorm_lt_top.ne).ne
  have hc_p : ‖c‖ₑ ^ p₂ ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hp₂0 eNorm_lt_top.ne).ne
  have hbound : ∫⁻ x, (∫⁻ y, ‖c • K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ =
      ‖c‖ₑ ^ p₂ * ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ := by
    calc ∫⁻ x, (∫⁻ y, ‖c • K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ
        = ∫⁻ x, ‖c‖ₑ ^ p₂ * (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [show (fun y ↦ ‖c • K x y‖ₑ ^ q₁) = fun y ↦ ‖c‖ₑ ^ q₁ * ‖K x y‖ₑ ^ q₁ from
              funext fun y ↦ by rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq₁0],
            lintegral_const_mul' _ _ hc_q, ENNReal.mul_rpow_of_nonneg _ _ hr0,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hpq.symm.pos.ne']
      _ = ‖c‖ₑ ^ p₂ * ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ :=
          lintegral_const_mul' _ _ hc_p
  rw [hbound]
  exact ENNReal.mul_lt_top hc_p.lt_top hK.lintegral_lt_top

/-- Binary addition preserves `IsMixedHilleTamarkinKernel`. -/
theorem IsMixedHilleTamarkinKernel.add [SFinite ν] {K₁ K₂ : α → β → E}
    (hK₁ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₁)
    (hK₂ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₂) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ K₁ x y + K₂ x y) := by
  have hpq := hK₁.holderConjugate
  have hq₁0 : 0 ≤ q₁ := hpq.symm.pos.le
  have hp₂0 : 0 ≤ p₂ := zero_le_one.trans hK₁.one_le_target
  have hr0 : 0 ≤ p₂ / q₁ := div_nonneg hp₂0 hq₁0
  refine ⟨hpq, hK₁.one_le_target, hK₁.aestronglyMeasurable.add hK₂.aestronglyMeasurable, ?_⟩
  have hm₁ : AEMeasurable (uncurry fun x y ↦ ‖K₁ x y‖ₑ ^ q₁) (μ.prod ν) :=
    hK₁.aestronglyMeasurable.eNorm.pow_const q₁
  have hC : (2 : ℝ≥0∞) ^ (p₂ / q₁) * ((2 : ℝ≥0∞) ^ q₁) ^ (p₂ / q₁) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hr0 (by norm_num)).ne
      (ENNReal.rpow_lt_top_of_nonneg hr0 (ENNReal.rpow_lt_top_of_nonneg hq₁0 (by norm_num)).ne).ne
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ≤
      (2 : ℝ≥0∞) ^ (p₂ / q₁) * ((2 : ℝ≥0∞) ^ q₁) ^ (p₂ / q₁) *
        ((∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) := by
    filter_upwards [ae_aemeasurable_left_prod hm₁] with x hx₁
    have hinner : ∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q₁ ∂ν ≤
        (2 : ℝ≥0∞) ^ q₁ * (∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) := by
      calc ∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q₁ ∂ν
          ≤ ∫⁻ y, (2 : ℝ≥0∞) ^ q₁ * (‖K₁ x y‖ₑ ^ q₁ + ‖K₂ x y‖ₑ ^ q₁) ∂ν :=
            lintegral_mono fun y ↦ (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hq₁0).trans
              (rpow_add_le_two_rpow_mul hq₁0)
        _ = (2 : ℝ≥0∞) ^ q₁ * (∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq₁0 (by norm_num)).ne,
              lintegral_add_left' hx₁]
    calc (∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)
        ≤ ((2 : ℝ≥0∞) ^ q₁ * (∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν)) ^ (p₂ / q₁) :=
          ENNReal.rpow_le_rpow hinner hr0
      _ = ((2 : ℝ≥0∞) ^ q₁) ^ (p₂ / q₁) *
            (∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0
      _ ≤ ((2 : ℝ≥0∞) ^ q₁) ^ (p₂ / q₁) * ((2 : ℝ≥0∞) ^ (p₂ / q₁) *
            ((∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁))) := by
          gcongr; exact rpow_add_le_two_rpow_mul hr0
      _ = (2 : ℝ≥0∞) ^ (p₂ / q₁) * ((2 : ℝ≥0∞) ^ q₁) ^ (p₂ / q₁) *
            ((∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) := by
          ring
  have hou₁ : AEMeasurable (fun x ↦ (∫⁻ y, ‖K₁ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) μ :=
    (hm₁.lintegral_prod_right').pow_const (p₂ / q₁)
  refine ((lintegral_mono_ae hrow).trans_eq ?_).trans_lt
    (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨hK₁.lintegral_lt_top,
      hK₂.lintegral_lt_top⟩))
  rw [lintegral_const_mul' _ _ hC, lintegral_add_left' hou₁]

/-- Subtraction preserves `IsMixedHilleTamarkinKernel`. -/
theorem IsMixedHilleTamarkinKernel.sub [SFinite ν] {K₁ K₂ : α → β → E}
    (hK₁ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₁)
    (hK₂ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₂) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ K₁ x y - K₂ x y) := by
  simpa only [sub_eq_add_neg] using hK₁.add hK₂.neg

/-- Finite sums preserve `IsMixedHilleTamarkinKernel`. -/
theorem IsMixedHilleTamarkinKernel.sum [SFinite ν] {ι : Type*} (s : Finset ι)
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) {K : ι → α → β → E}
    (hK : ∀ i ∈ s, IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (K i)) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsMixedHilleTamarkinKernel.zero hpq hp₂
  | @insert a s ha ih =>
    have hsum : (fun x y ↦ ∑ i ∈ insert a s, K i x y) = fun x y ↦ K a x y + ∑ i ∈ s, K i x y :=
      funext fun x ↦ funext fun y ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Exact mixed `L^{p₂}(μ; L^{q₁}(ν))` extended-norm identity for a separable product kernel
`(x, y) ↦ a x * b y` with `a ∈ L^{p₂}(μ)` and `b ∈ L^{q₁}(ν)`. -/
theorem rpow_lintegral_mixedHilleTamarkin_mul_eq {𝕜 : Type*} [RCLike 𝕜]
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) {a : α → 𝕜} {b : β → 𝕜}
    (ha : MemLp a (ENNReal.ofReal p₂) μ) (hb : MemLp b (ENNReal.ofReal q₁) ν) :
    (∫⁻ x, (∫⁻ y, ‖a x * b y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) =
      eLpNorm a (ENNReal.ofReal p₂) μ * eLpNorm b (ENNReal.ofReal q₁) ν := by
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hp₂
  have hq₁0 : 0 < q₁ := hpq.symm.pos
  have hp₂e0 : ENNReal.ofReal p₂ ≠ 0 := (ENNReal.ofReal_pos.2 hp₂0).ne'
  have hq₁e0 : ENNReal.ofReal q₁ ≠ 0 := (ENNReal.ofReal_pos.2 hq₁0).ne'
  have hb_lt : ∫⁻ y, ‖b y‖ₑ ^ q₁ ∂ν < ∞ := by
    have h := hb.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁e0 ENNReal.ofReal_ne_top
      hb.aestronglyMeasurable, ENNReal.toReal_ofReal hq₁0.le] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq₁0)).1 h
  have hC : (∫⁻ y, ‖b y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hp₂0.le hq₁0.le) hb_lt.ne).ne
  have heq : (fun x ↦ (∫⁻ y, ‖a x * b y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) =
      fun x ↦ ‖a x‖ₑ ^ p₂ * (∫⁻ y, ‖b y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) := funext fun x ↦ by
    have hax : ‖a x‖ₑ ^ q₁ ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq₁0.le eNorm_lt_top.ne).ne
    rw [show (fun y ↦ ‖a x * b y‖ₑ ^ q₁) = fun y ↦ ‖a x‖ₑ ^ q₁ * ‖b y‖ₑ ^ q₁ from
        funext fun y ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq₁0.le],
      lintegral_const_mul' _ _ hax, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp₂0.le hq₁0.le),
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq₁0.ne']
  rw [heq, lintegral_mul_const' _ _ hC,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp₂0.le),
    ← ENNReal.rpow_mul, show p₂ / q₁ * (1 / p₂) = 1 / q₁ by field_simp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂e0 ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁e0 ENNReal.ofReal_ne_top hb.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp₂0.le, ENNReal.toReal_ofReal hq₁0.le]

/-- Real-valued mixed `L^{p₂}(μ; L^{q₁}(ν))` norm identity `‖a ⊗ b‖ = ‖a‖_{L^{p₂}} * ‖b‖_{L^{q₁}}`
for a separable product kernel `(x, y) ↦ a x * b y`. -/
theorem toReal_rpow_lintegral_mixedHilleTamarkin_mul_eq {𝕜 : Type*} [RCLike 𝕜]
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) {a : α → 𝕜} {b : β → 𝕜}
    (ha : MemLp a (ENNReal.ofReal p₂) μ) (hb : MemLp b (ENNReal.ofReal q₁) ν) :
    ((∫⁻ x, (∫⁻ y, ‖a x * b y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂)).toReal =
      ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  rw [rpow_lintegral_mixedHilleTamarkin_mul_eq hpq hp₂ ha hb, ENNReal.toReal_mul,
    Lp.norm_toLp a ha, Lp.norm_toLp b hb]

/-- Any separable rank-one product `(x, y) ↦ a x * b y` with `a ∈ L^{p₂}(μ)` and `b ∈ L^{q₁}(ν)`
is an off-diagonal `(p₁, q₁, p₂)` Hille–Tamarkin kernel. -/
theorem isMixedHilleTamarkinKernel_mul {𝕜 : Type*} [RCLike 𝕜]
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) {a : α → 𝕜} {b : β → 𝕜}
    (ha : MemLp a (ENNReal.ofReal p₂) μ) (hb : MemLp b (ENNReal.ofReal q₁) ν) :
    IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (fun x y ↦ a x * b y) := by
  refine ⟨hpq, hp₂, ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd, ?_⟩
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hp₂
  rw [← ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp₂0),
    rpow_lintegral_mixedHilleTamarkin_mul_eq hpq hp₂ ha hb]
  exact ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top

end KernelAlgebra

end MixedKernel

/-! ### Section 2: Off-diagonal bounded linear operators (`mixedHilleTamarkinCLM`) -/

section MixedOperator

variable {α β E 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Modulus `L^{p₁}(ν) → L^{p₂}(μ)` seminorm estimate for an off-diagonal `(p₁, q₁, p₂)`
Hille–Tamarkin kernel, valid across both `p₂ ≥ p₁` and `1 ≤ p₂ < p₁`. -/
theorem eLpNorm_lintegral_mul_le_mixedHilleTamarkin [NormedAddCommGroup E] [SFinite ν]
    {p₁ q₁ p₂ : ℝ} {K : α → β → E} (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    eLpNorm (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) (ENNReal.ofReal p₂) μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) *
        eLpNorm g (ENNReal.ofReal p₁) ν := by
  have hpq := hK.holderConjugate
  have hp₁0 : 0 < p₁ := hpq.pos
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hK.one_le_target
  have hp₁e0 : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.2 hp₁0).ne'
  have hp₂e0 : ENNReal.ofReal p₂ ≠ 0 := (ENNReal.ofReal_pos.2 hp₂0).ne'
  have hk : AEMeasurable (uncurry fun x y ↦ ‖K x y‖ₑ) (μ.prod ν) := hK.aestronglyMeasurable.eNorm
  have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * g y ∂ν) μ :=
    (hk.mul hg.comp_snd).lintegral_prod_right'
  have hkpow : AEMeasurable (fun x ↦ (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁)) μ :=
    ((hk.pow_const q₁).lintegral_prod_right').pow_const (p₂ / q₁)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂e0 ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁e0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp₂0.le, ENNReal.toReal_ofReal hp₁0.le]
  simp only [eNorm_eq_self]
  have hinner : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * g y ∂ν) ^ p₂ ∂μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) *
        ((∫⁻ y, g y ^ p₁ ∂ν) ^ (1 / p₁)) ^ p₂ := by
    refine (lintegral_mono_ae ?_).trans_eq (lintegral_mul_const'' _ hkpow)
    filter_upwards [ae_aemeasurable_left_prod hk] with x hkx
    calc (∫⁻ y, ‖K x y‖ₑ * g y ∂ν) ^ p₂
        ≤ ((∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (1 / q₁) * (∫⁻ y, g y ^ p₁ ∂ν) ^ (1 / p₁)) ^ p₂ :=
          ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm hkx hg) hp₂0.le
      _ = (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) *
            ((∫⁻ y, g y ^ p₁ ∂ν) ^ (1 / p₁)) ^ p₂ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₂0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  calc (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * g y ∂ν) ^ p₂ ∂μ) ^ (1 / p₂)
      ≤ ((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) *
          ((∫⁻ y, g y ^ p₁ ∂ν) ^ (1 / p₁)) ^ p₂) ^ (1 / p₂) :=
        ENNReal.rpow_le_rpow hinner (by positivity)
    _ = (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) *
          (∫⁻ y, g y ^ p₁ ∂ν) ^ (1 / p₁) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp₂0.ne', ENNReal.rpow_one]

private theorem mixedHilleTamarkin_const_lt_top [NormedAddCommGroup E] {p₁ q₁ p₂ : ℝ}
    {K : α → β → E} (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) < ∞ :=
  ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (zero_le_one.trans hK.one_le_target))
    hK.lintegral_lt_top.ne

section ScalarCLM

variable [RCLike 𝕜] [SFinite ν] {p₁ q₁ p₂ : ℝ} {K : α → β → 𝕜}

/-- Fiberwise `μ`-a.e. Bochner integrability of `y ↦ K x y * u y` for an off-diagonal
`(p₁, q₁, p₂)` Hille–Tamarkin kernel and `u ∈ L^{p₁}(ν)`. -/
theorem ae_integrable_mixedHilleTamarkin_mul
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) {u : β → 𝕜}
    (hu : MemLp u (ENNReal.ofReal p₁) ν) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * u y) ν := by
  have hp₂0 : ENNReal.ofReal p₂ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hK.one_le_target)).ne'
  have hmem : MemLp (fun x ↦ ∫⁻ y, ‖K x y‖ₑ * ‖u y‖ₑ ∂ν) (ENNReal.ofReal p₂) μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp₂0).2 <|
      (eLpNorm_lintegral_mul_le_mixedHilleTamarkin hK
        hu.aestronglyMeasurable.eNorm).trans_lt <| by
          rw [eLpNorm_eNorm _ hu.aestronglyMeasurable]
          exact ENNReal.mul_lt_top (mixedHilleTamarkin_const_lt_top hK) hu.eLpNorm_lt_top
  filter_upwards [MemLp.ae_enorm_lt_top hmem hp₂0,
    (hK.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd).prodMk_left] with x hfin hmeas
  exact ⟨hmeas, by simpa only [hasFiniteIntegral_iff_eNorm, eNorm_mul, eNorm_eq_self] using hfin⟩

/-- Function-level Bochner `L^{p₁}(ν) → L^{p₂}(μ)` seminorm bound for a mixed Hille–Tamarkin
kernel. -/
theorem eLpNorm_integral_mul_le_mixedHilleTamarkin
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) {u : β → 𝕜}
    (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun x ↦ ∫ y, K x y * u y ∂ν) (ENNReal.ofReal p₂) μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂) *
        eLpNorm u (ENNReal.ofReal p₁) ν :=
  (eLpNorm_mono_eNorm (hK.aestronglyMeasurable.mul hu.comp_snd).integral_prod_right' fun _ ↦ by
    rw [eNorm_eq_self]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun _ ↦ eNorm_mul _ _)).trans <|
    (eLpNorm_lintegral_mul_le_mixedHilleTamarkin hK hu.eNorm).trans_eq
      (by rw [eLpNorm_eNorm _ hu])

/-- Function-level `MemLp` conclusion: for `u ∈ L^{p₁}(ν)`, the Bochner integral function
`x ↦ ∫ y, K x y * u y ∂ν` belongs to `L^{p₂}(μ)`. -/
theorem memLp_integral_mul_mixedHilleTamarkin
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) {u : β → 𝕜}
    (hu : MemLp u (ENNReal.ofReal p₁) ν) :
    MemLp (fun x ↦ ∫ y, K x y * u y ∂ν) (ENNReal.ofReal p₂) μ :=
  (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hK.one_le_target))).2 <|
    (eLpNorm_integral_mul_le_mixedHilleTamarkin hK hu.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (mixedHilleTamarkin_const_lt_top hK) hu.eLpNorm_lt_top)

/-- Off-diagonal continuous linear integral operator
`Lp 𝕜 (ENNReal.ofReal p₁) ν →L[𝕜] Lp 𝕜 (ENNReal.ofReal p₂) μ` induced by an off-diagonal
`(p₁, q₁, p₂)` Hille–Tamarkin kernel `K`. -/
def mixedHilleTamarkinCLM (K : α → β → 𝕜) {p₁ q₁ p₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    Lp 𝕜 (ENNReal.ofReal p₁) ν →L[𝕜] Lp 𝕜 (ENNReal.ofReal p₂) μ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_integral_mul_mixedHilleTamarkin hK (Lp.memLp u)).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_mixedHilleTamarkin_mul hK (Lp.memLp u),
          ae_integrable_mixedHilleTamarkin_mul hK (Lp.memLp v)] with _ hu hv
        rw [Pi.add_apply, ← integral_add hu hv]
        exact integral_congr_ae ((Lp.coeFn_add u v).mono fun _ hy ↦ by
          dsimp only; rw [hy, Pi.add_apply, mul_add])
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun _ ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c u).mono fun _ hy ↦ by
          dsimp only; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    ((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂)).toReal fun u ↦ by
      refine (Lp.norm_toLp _ (memLp_integral_mul_mixedHilleTamarkin hK (Lp.memLp u))).trans_le
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (mixedHilleTamarkin_const_lt_top hK).ne, ofReal_norm, Lp.eNorm_def]
      exact eLpNorm_integral_mul_le_mixedHilleTamarkin hK (Lp.memLp u).aestronglyMeasurable

/-- `mixedHilleTamarkinCLM` acts `μ`-almost everywhere by `x ↦ ∫ y, K x y * u y ∂ν`. -/
theorem coeFn_mixedHilleTamarkinCLM
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) (u : Lp 𝕜 (ENNReal.ofReal p₁) ν) :
    mixedHilleTamarkinCLM K hK u =ᵐ[μ] fun x ↦ ∫ y, K x y * u y ∂ν :=
  MemLp.coeFn_toLp (memLp_integral_mul_mixedHilleTamarkin hK (Lp.memLp u))

/-- Equality characterization for `mixedHilleTamarkinCLM`. -/
theorem mixedHilleTamarkinCLM_eq_iff
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K)
    {u : Lp 𝕜 (ENNReal.ofReal p₁) ν} {v : Lp 𝕜 (ENNReal.ofReal p₂) μ} :
    mixedHilleTamarkinCLM K hK u = v ↔ (fun x ↦ ∫ y, K x y * u y ∂ν) =ᵐ[μ] v :=
  ⟨fun h ↦ h ▸ (coeFn_mixedHilleTamarkinCLM hK u).symm,
    fun h ↦ Lp.ext ((coeFn_mixedHilleTamarkinCLM hK u).trans h)⟩

/-- Operator-norm bound `‖mixedHilleTamarkinCLM K hK‖ ≤ ‖K‖_{L^{p₂}(μ; L^{q₁}(ν))}`. -/
theorem norm_mixedHilleTamarkinCLM_le
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    ‖mixedHilleTamarkinCLM K hK‖ ≤
      ((∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end ScalarCLM

section OperatorAlgebra

variable [RCLike 𝕜] [SFinite ν] {p₁ q₁ p₂ : ℝ}
  [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]

/-- `mixedHilleTamarkinCLM` depends only on the `(μ.prod ν)`-a.e. equivalence class of `K`. -/
theorem mixedHilleTamarkinCLM_congr_ae {K K' : α → β → 𝕜}
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K)
    (hK' : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K')
    (hEq : uncurry K =ᵐ[μ.prod ν] uncurry K') :
    mixedHilleTamarkinCLM K hK = mixedHilleTamarkinCLM K' hK' := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff hK).2 ?_
  filter_upwards [coeFn_mixedHilleTamarkinCLM hK' u, Measure.ae_ae_of_ae_prod hEq] with x hx hxy
  rw [hx]
  exact integral_congr_ae (hxy.mono fun _ hy ↦ by dsimp only [uncurry] at hy ⊢; rw [hy])

/-- The zero kernel induces the zero off-diagonal Hille–Tamarkin operator. -/
theorem mixedHilleTamarkinCLM_zero (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) :
    mixedHilleTamarkinCLM (μ := μ) (ν := ν) (fun _ _ ↦ (0 : 𝕜))
      (IsMixedHilleTamarkinKernel.zero hpq hp₂) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff _).2 ?_
  filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p₂) μ] with x hx
  simp only [zero_apply, hx, Pi.zero_apply, zero_mul, integral_zero]

/-- Linearity of `mixedHilleTamarkinCLM` in the kernel: negation. -/
theorem mixedHilleTamarkinCLM_neg {K : α → β → 𝕜}
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    mixedHilleTamarkinCLM (fun x y ↦ -K x y) hK.neg = -mixedHilleTamarkinCLM K hK := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff hK.neg).2 ?_
  filter_upwards [coeFn_mixedHilleTamarkinCLM hK u,
    Lp.coeFn_neg (mixedHilleTamarkinCLM K hK u)] with x hx hneg
  simp only [neg_apply, hneg, Pi.neg_apply, hx, neg_mul, integral_neg]

/-- Linearity of `mixedHilleTamarkinCLM` in the kernel: scalar multiplication. -/
theorem mixedHilleTamarkinCLM_smul (c : 𝕜) {K : α → β → 𝕜}
    (hK : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K) :
    mixedHilleTamarkinCLM (fun x y ↦ c • K x y) (hK.smul c) = c • mixedHilleTamarkinCLM K hK := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff (hK.smul c)).2 ?_
  filter_upwards [coeFn_mixedHilleTamarkinCLM hK u,
    Lp.coeFn_smul c (mixedHilleTamarkinCLM K hK u)] with x hx hsmul
  simp only [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx, mul_assoc, integral_const_mul]

/-- Linearity of `mixedHilleTamarkinCLM` in the kernel: binary addition. -/
theorem mixedHilleTamarkinCLM_add {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₁)
    (hK₂ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₂) :
    mixedHilleTamarkinCLM (fun x y ↦ K₁ x y + K₂ x y) (hK₁.add hK₂) =
      mixedHilleTamarkinCLM K₁ hK₁ + mixedHilleTamarkinCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff (hK₁.add hK₂)).2 ?_
  filter_upwards [ae_integrable_mixedHilleTamarkin_mul hK₁ (Lp.memLp u),
    ae_integrable_mixedHilleTamarkin_mul hK₂ (Lp.memLp u),
    coeFn_mixedHilleTamarkinCLM hK₁ u, coeFn_mixedHilleTamarkinCLM hK₂ u,
    Lp.coeFn_add (mixedHilleTamarkinCLM K₁ hK₁ u) (mixedHilleTamarkinCLM K₂ hK₂ u)] with
    x hi₁ hi₂ hx₁ hx₂ hadd
  simp only [add_apply, hadd, Pi.add_apply, hx₁, hx₂, add_mul]
  exact integral_add hi₁ hi₂

/-- Linearity of `mixedHilleTamarkinCLM` in the kernel: subtraction. -/
theorem mixedHilleTamarkinCLM_sub {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₁)
    (hK₂ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₂) :
    mixedHilleTamarkinCLM (fun x y ↦ K₁ x y - K₂ x y) (hK₁.sub hK₂) =
      mixedHilleTamarkinCLM K₁ hK₁ - mixedHilleTamarkinCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff (hK₁.sub hK₂)).2 ?_
  filter_upwards [ae_integrable_mixedHilleTamarkin_mul hK₁ (Lp.memLp u),
    ae_integrable_mixedHilleTamarkin_mul hK₂ (Lp.memLp u),
    coeFn_mixedHilleTamarkinCLM hK₁ u, coeFn_mixedHilleTamarkinCLM hK₂ u,
    Lp.coeFn_sub (mixedHilleTamarkinCLM K₁ hK₁ u) (mixedHilleTamarkinCLM K₂ hK₂ u)] with
    x hi₁ hi₂ hx₁ hx₂ hsub
  simp only [sub_apply, hsub, Pi.sub_apply, hx₁, hx₂, sub_mul]
  exact integral_sub hi₁ hi₂

/-- Linearity of `mixedHilleTamarkinCLM` in the kernel: finite sums. -/
theorem mixedHilleTamarkinCLM_sum {ι : Type*} (s : Finset ι)
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) {K : ι → α → β → 𝕜}
    (hK : ∀ i ∈ s, IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ (K i)) :
    mixedHilleTamarkinCLM (fun x y ↦ ∑ i ∈ s, K i x y)
        (IsMixedHilleTamarkinKernel.sum s hpq hp₂ hK) =
      ∑ i ∈ s.attach, mixedHilleTamarkinCLM (K i.val) (hK i.val i.property) := by
  refine ContinuousLinearMap.ext fun u ↦
    (mixedHilleTamarkinCLM_eq_iff (IsMixedHilleTamarkinKernel.sum s hpq hp₂ hK)).2 ?_
  have hint : ∀ᵐ x ∂μ, ∀ i ∈ s, Integrable (fun y ↦ K i x y * u y) ν :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦
      ae_integrable_mixedHilleTamarkin_mul (hK i hi) (Lp.memLp u)
  have hcoe : ∀ᵐ x ∂μ, ∀ i : s, (mixedHilleTamarkinCLM (K i.val) (hK i.val i.property) u) x =
      ∫ y, K i.val x y * u y ∂ν :=
    ae_all_iff.2 fun i ↦ coeFn_mixedHilleTamarkinCLM (hK i.val i.property) u
  filter_upwards [hint, hcoe,
    Lp.coeFn_finsetSum (μ := μ) (p := ENNReal.ofReal p₂) s.attach
      (fun i ↦ mixedHilleTamarkinCLM (K i.val) (hK i.val i.property) u)] with x hxint hxcoe hsum
  rw [sum_apply, hsum, Finset.sum_apply]
  simp_rw [Finset.sum_mul, integral_finsetSum s (fun i hi ↦ hxint i hi), ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ ↦ (hxcoe i).symm

/-- Operator-norm bound for the difference of two off-diagonal Hille–Tamarkin operators. -/
theorem norm_mixedHilleTamarkinCLM_sub_le {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₁)
    (hK₂ : IsMixedHilleTamarkinKernel μ ν p₁ q₁ p₂ K₂) :
    ‖mixedHilleTamarkinCLM K₁ hK₁ - mixedHilleTamarkinCLM K₂ hK₂‖ ≤
      ((∫⁻ x, (∫⁻ y, ‖K₁ x y - K₂ x y‖ₑ ^ q₁ ∂ν) ^ (p₂ / q₁) ∂μ) ^ (1 / p₂)).toReal := by
  rw [← mixedHilleTamarkinCLM_sub hK₁ hK₂]
  exact norm_mixedHilleTamarkinCLM_le (hK₁.sub hK₂)

/-- Explicit rank-one action of `mixedHilleTamarkinCLM` on a separable product `(x, y) ↦ a x * b y`
with `a ∈ L^{p₂}(μ)` and `b ∈ L^{q₁}(ν)`. -/
theorem mixedHilleTamarkinCLM_mul_apply (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂)
    {a : α → 𝕜} {b : β → 𝕜}
    (ha : MemLp a (ENNReal.ofReal p₂) μ) (hb : MemLp b (ENNReal.ofReal q₁) ν)
    (u : Lp 𝕜 (ENNReal.ofReal p₁) ν) :
    mixedHilleTamarkinCLM (fun x y ↦ a x * b y)
        (isMixedHilleTamarkinKernel_mul hpq hp₂ ha hb) u =
      (∫ y, b y * u y ∂ν) • ha.toLp a := by
  refine (mixedHilleTamarkinCLM_eq_iff _).2 ?_
  filter_upwards [Lp.coeFn_smul (∫ y, b y * u y ∂ν) (ha.toLp a), ha.coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_assoc _ _ _)

end OperatorAlgebra

section DiagonalRecovery

variable [RCLike 𝕜] [SFinite ν]

/-- At `p₂ = p₁ = p`, `mixedHilleTamarkinCLM` recovers the diagonal `hilleTamarkinCLM`. -/
theorem mixedHilleTamarkinCLM_self_eq_hilleTamarkinCLM {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K : α → β → 𝕜}
    (hK : IsMixedHilleTamarkinKernel μ ν p q p K) :
    mixedHilleTamarkinCLM K hK =
      hilleTamarkinCLM K (isMixedHilleTamarkinKernel_self_iff.1 hK) :=
  ContinuousLinearMap.ext fun u ↦ (mixedHilleTamarkinCLM_eq_iff hK).2
    (coeFn_hilleTamarkinCLM (isMixedHilleTamarkinKernel_self_iff.1 hK) u).symm

end DiagonalRecovery

end MixedOperator

/-! ### Section 3: 1D Japanese-bracket calculus and weighted power kernels on `(ℝ, volume)` -/

section PowerCalculus

private theorem continuous_one_add_abs_rpow (s : ℝ) :
    Continuous (fun x : ℝ ↦ (1 + |x|) ^ s) :=
  (continuous_const.add continuous_abs).rpow continuous_const
    fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |x|).ne'

private theorem continuous_one_add_abs_add_abs_rpow (s : ℝ) :
    Continuous (uncurry fun x y : ℝ ↦ (1 + |x| + |y|) ^ s) :=
  (((continuous_const.add (continuous_abs.comp continuous_fst)).add
    (continuous_abs.comp continuous_snd)).rpow continuous_const
    fun z ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |z.1| + |z.2|).ne')

private theorem continuous_shifted_abs_rpow (x s : ℝ) :
    Continuous (fun y : ℝ ↦ (1 + |x| + |y|) ^ s) :=
  (continuous_const.add continuous_abs).rpow continuous_const
    fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |x| + |y|).ne'

private theorem integrableOn_Ioi_add_rpow_iff {c s : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ (c + y) ^ s) (Set.Ioi 0) volume ↔ s < -1 := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft c
  have he : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  have hpre : e ⁻¹' Set.Ioi c = Set.Ioi 0 := by
    ext y; simp [e]
  have hmap_eq : Measure.map e (volume : Measure ℝ) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self c
  have hiff : IntegrableOn (fun t : ℝ ↦ t ^ s) (Set.Ioi c) (Measure.map e volume) ↔
      IntegrableOn (fun y : ℝ ↦ (c + y) ^ s) (Set.Ioi 0) volume := by
    rw [he.integrableOn_map_iff, hpre]
    rfl
  rw [hmap_eq] at hiff
  exact hiff.symm.trans (integrableOn_Ioi_rpow_iff hc)

private theorem integral_Ioi_add_rpow {c s : ℝ} (hc : 0 < c) (hs : s < -1) :
    ∫ y : ℝ in Set.Ioi 0, (c + y) ^ s = c ^ (s + 1) / (-s - 1) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft c
  have he : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  have hpre : e ⁻¹' Set.Ioi c = Set.Ioi 0 := by
    ext y; simp [e]
  have hmap_eq : Measure.map e (volume : Measure ℝ) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self c
  have hmap := he.setIntegral_map (μ := volume) (fun t : ℝ ↦ t ^ s) (Set.Ioi c)
  rw [hmap_eq, hpre] at hmap
  calc ∫ y : ℝ in Set.Ioi 0, (c + y) ^ s
      = ∫ t : ℝ in Set.Ioi c, t ^ s := hmap.symm
    _ = -c ^ (s + 1) / (s + 1) := integral_Ioi_rpow_of_lt hs hc
    _ = c ^ (s + 1) / (-s - 1) := by
        rw [show -s - 1 = -(s + 1) by ring, div_neg, neg_div]

private theorem integrable_add_abs_rpow_iff {c s : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (c + |y|) ^ s) volume ↔ s < -1 := by
  have hcongr : IntegrableOn (fun y : ℝ ↦ (c + |y|) ^ s) (Set.Ioi 0) volume ↔
      IntegrableOn (fun y : ℝ ↦ (c + y) ^ s) (Set.Ioi 0) volume :=
    integrableOn_congr_fun (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  refine ⟨fun h ↦ (integrableOn_Ioi_add_rpow_iff hc).1 (hcongr.1 h.integrableOn), fun hs ↦ ?_⟩
  have hpos : IntegrableOn (fun y : ℝ ↦ (c + |y|) ^ s) (Set.Ioi 0) volume :=
    hcongr.2 ((integrableOn_Ioi_add_rpow_iff hc).2 hs)
  have hneg : IntegrableOn (fun y : ℝ ↦ (c + |y|) ^ s) (Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun y : ℝ ↦ -y := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi eNorm_lt_top.ne).2 hpos
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private theorem integral_add_abs_rpow {c s : ℝ} (hc : 0 < c) (hs : s < -1) :
    ∫ y : ℝ, (c + |y|) ^ s = (2 / (-s - 1)) * c ^ (s + 1) := by
  rw [integral_comp_abs (f := fun y : ℝ ↦ (c + y) ^ s), integral_Ioi_add_rpow hc hs]
  ring

/-- The one-dimensional Japanese-bracket power `x ↦ (1 + |x|) ^ s` is Lebesgue integrable on `ℝ`
if and only if `s < -1`. -/
theorem integrable_one_add_abs_rpow_iff {s : ℝ} :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ s) volume ↔ s < -1 :=
  integrable_add_abs_rpow_iff zero_lt_one

/-- Exact closed-form integral `∫ x : ℝ, (1 + |x|) ^ s = 2 / (-s - 1)` for `s < -1`. -/
theorem integral_one_add_abs_rpow {s : ℝ} (hs : s < -1) :
    ∫ x : ℝ, (1 + |x|) ^ s = 2 / (-s - 1) := by
  simpa only [Real.one_rpow, mul_one] using integral_add_abs_rpow zero_lt_one hs

/-- For every `x : ℝ`, the shifted absolute-sum power `y ↦ (1 + |x| + |y|) ^ (-r)` is Lebesgue
integrable on `ℝ` if and only if `1 < r`. -/
theorem integrable_one_add_abs_add_abs_rpow_iff {r : ℝ} (x : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-r)) volume ↔ 1 < r := by
  have hx : 0 < 1 + |x| := by positivity
  exact (integrable_add_abs_rpow_iff hx).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact closed-form integral
`∫ y : ℝ, (1 + |x| + |y|) ^ (-r) = (2 / (r - 1)) * (1 + |x|) ^ (1 - r)` for `1 < r` and `x : ℝ`. -/
theorem integral_one_add_abs_add_abs_rpow {r : ℝ} (hr : 1 < r) (x : ℝ) :
    ∫ y : ℝ, (1 + |x| + |y|) ^ (-r) = (2 / (r - 1)) * (1 + |x|) ^ (1 - r) := by
  have hx : 0 < 1 + |x| := by positivity
  have h := integral_add_abs_rpow hx (show -r < -1 by linarith)
  simpa only [show - -r - 1 = r - 1 by ring, show -r + 1 = 1 - r by ring] using h

/-- **Weighted power-kernel mixed Hille–Tamarkin criterion**: if `1 < p₁, q₁ < ∞` are Hölder
conjugate, `1 ≤ p₂ < ∞`, `β ≤ 0`, `1 / q₁ - β < κ`, `1 / p₂ + 1 / q₁ + α - β < κ`, `C ≥ 0`, and
`‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` `(volume.prod volume)`-a.e., then the weighted kernel
`(x, y) ↦ ((1 + |x|) ^ α * (1 + |y|) ^ (-β)) • K x y` is an off-diagonal `(p₁, q₁, p₂)`
Hille–Tamarkin kernel on `(ℝ, volume)`. -/
theorem isMixedHilleTamarkinKernel_weighted_power_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₁ q₁ p₂ α β κ C : ℝ} {K : ℝ → ℝ → E}
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) (hβ : β ≤ 0)
    (hinner : 1 / q₁ - β < κ) (houter : 1 / p₂ + 1 / q₁ + α - β < κ)
    (hK_meas : AEStronglyMeasurable (uncurry K) (volume.prod volume))
    (hC : 0 ≤ C)
    (hK_bound : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      ‖K z.1 z.2‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ)) :
    IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂
      (fun x y : ℝ ↦ ((1 + |x|) ^ α * (1 + |y|) ^ (-β)) • K x y) := by
  have hq₁0 : 0 < q₁ := hpq.symm.pos
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hp₂
  let G : ℝ → ℝ → ℝ := fun x y ↦ C * (1 + |x|) ^ α * (1 + |x| + |y|) ^ (-(κ + β))
  have hG_cont : Continuous (uncurry G) :=
    (continuous_const.mul ((continuous_one_add_abs_rpow α).comp continuous_fst)).mul
      (continuous_one_add_abs_add_abs_rpow (-(κ + β)))
  have hG_nn : ∀ x y : ℝ, 0 ≤ G x y := fun x y ↦ by
    dsimp only [G]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)
  let r : ℝ := (κ + β) * q₁
  have hr : 1 < r := by
    dsimp only [r]
    have hκβ : 1 / q₁ < κ + β := by linarith
    exact (div_lt_iff₀ hq₁0).1 hκβ
  have hrow_eq : ∀ x y : ℝ, ‖G x y‖ ^ q₁ =
      (C ^ q₁ * (1 + |x|) ^ (α * q₁)) * (1 + |x| + |y|) ^ (-r) := fun x y ↦ by
    rw [Real.norm_of_nonneg (hG_nn x y)]
    dsimp only [G, r]
    rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), neg_mul]
  have hG_row : ∀ᵐ x : ℝ ∂volume, Integrable (fun y : ℝ ↦ ‖G x y‖ ^ q₁) volume :=
    .of_forall fun x ↦ by
      simp_rw [hrow_eq x]
      exact ((integrable_one_add_abs_add_abs_rpow_iff x).2 hr).const_mul _
  let s : ℝ := p₂ * (α + 1 / q₁ - κ - β)
  have hs : s < -1 := by
    dsimp only [s]
    have hlt : α + 1 / q₁ - κ - β < -(1 / p₂) := by linarith
    calc p₂ * (α + 1 / q₁ - κ - β)
        < p₂ * -(1 / p₂) := mul_lt_mul_of_pos_left hlt hp₂0
      _ = -1 := by field_simp
  have houter_eq : ∀ x : ℝ, (∫ y : ℝ, ‖G x y‖ ^ q₁) ^ (p₂ / q₁) =
      (C ^ q₁ * (2 / (r - 1))) ^ (p₂ / q₁) * (1 + |x|) ^ s := fun x ↦ by
    have hx0 : 0 < 1 + |x| := by positivity
    have hint_eq : ∫ y : ℝ, ‖G x y‖ ^ q₁ =
        (C ^ q₁ * (2 / (r - 1))) * (1 + |x|) ^ (α * q₁ + (1 - r)) := by
      simp_rw [hrow_eq x]
      rw [integral_const_mul, integral_one_add_abs_add_abs_rpow hr x,
        Real.rpow_add hx0]
      ring
    have hr_div_nn : 0 ≤ 2 / (r - 1) := (div_pos zero_lt_two (sub_pos.2 hr)).le
    rw [hint_eq, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _) hr_div_nn)
        (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
    congr 2
    dsimp only [r, s]
    field_simp
    ring
  have hG_outer : Integrable (fun x : ℝ ↦ (∫ y : ℝ, ‖G x y‖ ^ q₁) ^ (p₂ / q₁)) volume := by
    simp_rw [houter_eq]
    exact (integrable_one_add_abs_rpow_iff.2 hs).const_mul _
  have hG_mht : IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂ G :=
    isMixedHilleTamarkinKernel_of_integrable_rpow hpq hp₂ hG_cont.aestronglyMeasurable
      hG_row hG_outer
  have hw_cont : Continuous (fun z : ℝ × ℝ ↦ (1 + |z.1|) ^ α * (1 + |z.2|) ^ (-β)) :=
    ((continuous_one_add_abs_rpow α).comp continuous_fst).mul
      ((continuous_one_add_abs_rpow (-β)).comp continuous_snd)
  refine hG_mht.mono (hw_cont.aestronglyMeasurable.smul hK_meas) (hK_bound.mono fun z hz ↦ ?_)
  have hx0 : 0 < 1 + |z.1| := by positivity
  have hy0 : 0 < 1 + |z.2| := by positivity
  have hxy0 : 0 < 1 + |z.1| + |z.2| := by positivity
  have hy_le : (1 + |z.2|) ^ (-β) ≤ (1 + |z.1| + |z.2|) ^ (-β) :=
    Real.rpow_le_rpow hy0.le (by linarith [abs_nonneg z.1]) (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hy0.le _)), Real.norm_of_nonneg (hG_nn z.1 z.2)]
  calc (1 + |z.1|) ^ α * (1 + |z.2|) ^ (-β) * ‖K z.1 z.2‖
      ≤ (1 + |z.1|) ^ α * (1 + |z.1| + |z.2|) ^ (-β) *
          (C * (1 + |z.1| + |z.2|) ^ (-κ)) := by
        gcongr
    _ = C * (1 + |z.1|) ^ α * ((1 + |z.1| + |z.2|) ^ (-β) * (1 + |z.1| + |z.2|) ^ (-κ)) := by
        ring
    _ = G z.1 z.2 := by
        dsimp only [G]
        rw [← Real.rpow_add hxy0, show -β + -κ = -(κ + β) by ring]

/-- Scalar-algebra formulation of `isMixedHilleTamarkinKernel_weighted_power_of_bound` for
`(x, y) ↦ ((1 + |x|) ^ α : ℝ) • K x y * (((1 + |y|) ^ (-β) : ℝ) : 𝕜)` over `[RCLike 𝕜]`. -/
theorem isMixedHilleTamarkinKernel_mul_weighted_power_of_bound
    {𝕜 : Type*} [RCLike 𝕜] {p₁ q₁ p₂ α β κ C : ℝ} {K : ℝ → ℝ → 𝕜}
    (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) (hβ : β ≤ 0)
    (hinner : 1 / q₁ - β < κ) (houter : 1 / p₂ + 1 / q₁ + α - β < κ)
    (hK_meas : AEStronglyMeasurable (uncurry K) (volume.prod volume))
    (hC : 0 ≤ C)
    (hK_bound : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      ‖K z.1 z.2‖ ≤ C * (1 + |z.1| + |z.2|) ^ (-κ)) :
    IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂
      (fun x y : ℝ ↦ ((1 + |x|) ^ α : ℝ) • K x y * (((1 + |y|) ^ (-β) : ℝ) : 𝕜)) := by
  have h := isMixedHilleTamarkinKernel_weighted_power_of_bound hpq hp₂ hβ hinner houter
    hK_meas hC hK_bound
  refine h.congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only [uncurry]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  ring

/-- **Everywhere fiberwise integrability for power-bounded kernels**: for any `x : ℝ` (not merely
almost every `x`), if `1 < p₁, q₁ < ∞` are Hölder conjugate, `1 / q₁ - β < κ`, `K x` is Borel
measurable with `‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ)` for all `y : ℝ`, and
`y ↦ ((1 + |y|) ^ β : ℝ) • f y` belongs to `L^{p₁}(ℝ, volume)`, then `y ↦ K x y * f y` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_power_kernel_mul_of_le {𝕜 : Type*} [RCLike 𝕜]
    {p₁ q₁ β κ C : ℝ} (hpq : p₁.HolderConjugate q₁) (hinner : 1 / q₁ - β < κ)
    {K : ℝ → ℝ → 𝕜} {f : ℝ → 𝕜} (x : ℝ)
    (hKx : Measurable (K x))
    (hKx_bound : ∀ y : ℝ, ‖K x y‖ ≤ C * (1 + |x| + |y|) ^ (-κ))
    (hg : MemLp (fun y : ℝ ↦ ((1 + |y|) ^ β : ℝ) • f y) (ENNReal.ofReal p₁) volume) :
    Integrable (fun y : ℝ ↦ K x y * f y) volume := by
  have hq₁0 : 0 < q₁ := hpq.symm.pos
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ C * (1 + |x| + |0|) ^ (-κ) := (norm_nonneg (K x 0)).trans (hKx_bound 0)
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos (by positivity) _)
  let Mx : ℝ := max 1 ((1 + |x|) ^ β)
  have hMx_pos : 0 < Mx := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hy_weight : ∀ y : ℝ, (1 + |y|) ^ (-β) ≤ Mx * (1 + |x| + |y|) ^ (-β) := fun y ↦ by
    have hx0 : 0 < 1 + |x| := by positivity
    have hy0 : 0 < 1 + |y| := by positivity
    have hxy0 : 0 < 1 + |x| + |y| := by positivity
    rcases le_or_gt β 0 with hβ | hβ
    · calc (1 + |y|) ^ (-β)
          ≤ (1 + |x| + |y|) ^ (-β) :=
            Real.rpow_le_rpow hy0.le (by linarith [abs_nonneg x]) (by linarith)
        _ = 1 * (1 + |x| + |y|) ^ (-β) := (one_mul _).symm
        _ ≤ Mx * (1 + |x| + |y|) ^ (-β) := by
            gcongr; exact le_max_left _ _
    · have hprod : 1 + |x| + |y| ≤ (1 + |x|) * (1 + |y|) := by
        nlinarith [abs_nonneg x, abs_nonneg y]
      have hpow : (1 + |x| + |y|) ^ β ≤ (1 + |x|) ^ β * (1 + |y|) ^ β :=
        (Real.rpow_le_rpow hxy0.le hprod hβ.le).trans_eq (Real.mul_rpow hx0.le hy0.le)
      have hinv : (1 + |y|) ^ (-β) ≤ (1 + |x|) ^ β * (1 + |x| + |y|) ^ (-β) := by
        rw [Real.rpow_neg hy0.le, Real.rpow_neg hxy0.le, ← div_eq_mul_inv,
          inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hy0 _), div_mul_eq_mul_div,
          one_le_div (Real.rpow_pos_of_pos hxy0 _)]
        exact hpow
      exact hinv.trans (by gcongr; exact le_max_right _ _)
  let K_w : ℝ → 𝕜 := fun y ↦ ((1 + |y|) ^ (-β) : ℝ) • K x y
  have hKw_meas : AEStronglyMeasurable K_w volume :=
    (continuous_one_add_abs_rpow (-β)).aestronglyMeasurable.smul hKx.aestronglyMeasurable
  have hr : 1 < (κ + β) * q₁ := (div_lt_iff₀ hq₁0).1 (by linarith)
  have hdom_int : Integrable (fun y : ℝ ↦
      (C * Mx) ^ q₁ * (1 + |x| + |y|) ^ (-((κ + β) * q₁))) volume :=
    ((integrable_one_add_abs_add_abs_rpow_iff x).2 hr).const_mul _
  have hKw_mem : MemLp K_w (ENNReal.ofReal q₁) volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hq₁0).ne',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq₁0).ne'
        ENNReal.ofReal_ne_top hKw_meas, ENNReal.toReal_ofReal hq₁0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hle : ∀ y : ℝ, ‖K_w y‖ₑ ^ q₁ ≤
        ENNReal.ofReal ((C * Mx) ^ q₁ * (1 + |x| + |y|) ^ (-((κ + β) * q₁))) := fun y ↦ by
      have hy0 : 0 < 1 + |y| := by positivity
      have hxy0 : 0 < 1 + |x| + |y| := by positivity
      have hnorm : ‖K_w y‖ ≤ (C * Mx) * (1 + |x| + |y|) ^ (-(κ + β)) := by
        dsimp only [K_w]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
        calc (1 + |y|) ^ (-β) * ‖K x y‖
            ≤ (Mx * (1 + |x| + |y|) ^ (-β)) * (C * (1 + |x| + |y|) ^ (-κ)) :=
              mul_le_mul (hy_weight y) (hKx_bound y) (norm_nonneg _)
                (mul_nonneg hMx_pos.le (Real.rpow_nonneg hxy0.le _))
          _ = (C * Mx) * ((1 + |x| + |y|) ^ (-β) * (1 + |x| + |y|) ^ (-κ)) := by ring
          _ = (C * Mx) * (1 + |x| + |y|) ^ (-(κ + β)) := by
              rw [← Real.rpow_add hxy0, show -β + -κ = -(κ + β) by ring]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₁0.le]
      refine ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow (norm_nonneg _) hnorm hq₁0.le).trans_eq ?_)
      rw [Real.mul_rpow (mul_nonneg hC hMx_pos.le) (Real.rpow_nonneg hxy0.le _),
        ← Real.rpow_mul hxy0.le, neg_mul]
    refine ((lintegral_mono hle).trans_lt ?_).ne
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (.of_forall fun y ↦
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hC hMx_pos.le) _)
        (Real.rpow_nonneg (by positivity) _))]
    exact ENNReal.ofReal_lt_top
  have : ENNReal.HolderConjugate (ENNReal.ofReal q₁) (ENNReal.ofReal p₁) :=
    holderConjugate_ennreal_ofReal hpq.symm
  have hint := memLp_one_iff_integrable.1 (hKw_mem.fun_mul hg)
  refine hint.congr (.of_forall fun y ↦ ?_)
  dsimp only [K_w]
  have hy0 : 0 < 1 + |y| := by positivity
  rw [smul_mul_smul_comm, ← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, one_smul]

end PowerCalculus

/-! ### Section 4: Concrete off-diagonal witnesses and critical-exponent sharpness on `ℝ` -/

section Witnesses

private theorem memLp_one_add_abs_rpow_iff {p s : ℝ} (hp : 0 < p) :
    MemLp (fun y : ℝ ↦ (1 + |y|) ^ s) (ENNReal.ofReal p) volume ↔ s * p < -1 := by
  have hcont := continuous_one_add_abs_rpow s
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hpe0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp)]
  have heq : (fun y : ℝ ↦ ‖(1 + |y|) ^ s‖ₑ ^ p) =
      fun y : ℝ ↦ ‖(1 + |y|) ^ (s * p)‖ₑ := funext fun y ↦ by
    have hy0 : 0 < 1 + |y| := by positivity
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy0.le _) hp.le,
      ← Real.rpow_mul hy0.le]
  rw [heq, ← integrable_one_add_abs_rpow_iff, Integrable,
    and_iff_right (continuous_one_add_abs_rpow (s * p)).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm]

/-- **Exact exponent characterization for shifted power kernels**: for Hölder conjugate exponents
`1 < p₁, q₁ < ∞` and target exponent `1 ≤ p₂ < ∞`, `(x, y) ↦ (1 + |x| + |y|) ^ (-κ)` is an
off-diagonal `(p₁, q₁, p₂)` Hille–Tamarkin kernel on `(ℝ, volume)` if and only if
`1 / p₂ + 1 / q₁ < κ`. -/
theorem isMixedHilleTamarkinKernel_one_add_abs_add_abs_rpow_iff
    {p₁ q₁ p₂ κ : ℝ} (hpq : p₁.HolderConjugate q₁) (hp₂ : 1 ≤ p₂) :
    IsMixedHilleTamarkinKernel volume volume p₁ q₁ p₂
      (fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-κ)) ↔ 1 / p₂ + 1 / q₁ < κ := by
  have hq₁0 : 0 < q₁ := hpq.symm.pos
  have hp₂0 : 0 < p₂ := zero_lt_one.trans_le hp₂
  have hcont := continuous_one_add_abs_add_abs_rpow (-κ)
  refine ⟨fun hK ↦ ?_, fun hκ ↦ ?_⟩
  · by_contra! hle
    have hlt := hK.lintegral_lt_top
    have hrow_eq : ∀ x y : ℝ, ‖(1 + |x| + |y|) ^ (-κ)‖ₑ ^ q₁ =
        ENNReal.ofReal ((1 + |x| + |y|) ^ (-(κ * q₁))) := fun x y ↦ by
      have hxy0 : 0 < 1 + |x| + |y| := by positivity
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hxy0.le _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hxy0.le _) hq₁0.le,
        ← Real.rpow_mul hxy0.le, neg_mul]
    rcases le_or_gt κ (1 / q₁) with hκ_in | hκ_in
    · have hr_le : κ * q₁ ≤ 1 := (le_div_iff₀ hq₁0).1 hκ_in
      have hrow_top : ∀ x : ℝ, (∫⁻ y : ℝ, ‖(1 + |x| + |y|) ^ (-κ)‖ₑ ^ q₁ ∂volume) ^ (p₂ / q₁) =
          ∞ := fun x ↦ by
        have hnot : ¬ Integrable (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-(κ * q₁))) volume := by
          rw [integrable_one_add_abs_add_abs_rpow_iff]; linarith
        have hinf : ∫⁻ y : ℝ, ‖(1 + |x| + |y|) ^ (-κ)‖ₑ ^ q₁ ∂volume = ∞ := by
          by_contra hne
          refine hnot ⟨(continuous_shifted_abs_rpow x (-(κ * q₁))).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ y : ℝ, ‖(1 + |x| + |y|) ^ (-(κ * q₁))‖ₑ) =
            ∫⁻ y : ℝ, ‖(1 + |x| + |y|) ^ (-κ)‖ₑ ^ q₁ from lintegral_congr fun y ↦ by
              rw [hrow_eq x y, ← ofReal_norm,
                Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]]
          exact lt_top_iff_ne_top.2 hne
        rw [hinf, ENNReal.top_rpow_of_pos (div_pos hp₂0 hq₁0)]
      simp_rw [hrow_top] at hlt
      rw [lintegral_const, Real.volume_univ, ENNReal.top_mul_top] at hlt
      exact lt_irrefl ∞ hlt
    · have hr_gt : 1 < κ * q₁ := (div_lt_iff₀ hq₁0).1 hκ_in
      let c₀ : ℝ := (2 / (κ * q₁ - 1)) ^ (p₂ / q₁)
      have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos zero_lt_two (by linarith)) _
      let s : ℝ := (1 / q₁ - κ) * p₂
      have hs_ge : -1 ≤ s := by
        dsimp only [s]
        have h1 : -(1 / p₂) ≤ 1 / q₁ - κ :=
          neg_le_sub_iff_le_add'.2 hle
        calc -1 = -(1 / p₂) * p₂ := by field_simp
          _ ≤ (1 / q₁ - κ) * p₂ := mul_le_mul_of_nonneg_right h1 hp₂0.le
      have houter_eq : ∀ x : ℝ,
          (∫⁻ y : ℝ, ‖(1 + |x| + |y|) ^ (-κ)‖ₑ ^ q₁ ∂volume) ^ (p₂ / q₁) =
            ENNReal.ofReal c₀ * ENNReal.ofReal ((1 + |x|) ^ s) := fun x ↦ by
        have hx0 : 0 < 1 + |x| := by positivity
        have hr_div_nn : 0 ≤ 2 / (κ * q₁ - 1) := (div_pos zero_lt_two (sub_pos.2 hr_gt)).le
        have hint := (integrable_one_add_abs_add_abs_rpow_iff x).2 hr_gt
        simp_rw [hrow_eq x]
        rw [← ofReal_integral_eq_lintegral_ofReal hint
            (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _),
          integral_one_add_abs_add_abs_rpow hr_gt x,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr_div_nn (Real.rpow_nonneg hx0.le _))
            (div_nonneg hp₂0.le hq₁0.le),
          Real.mul_rpow hr_div_nn (Real.rpow_nonneg hx0.le _),
          ← Real.rpow_mul hx0.le, ENNReal.ofReal_mul hc₀_pos.le]
        congr 2
        dsimp only [s]
        field_simp
      simp_rw [houter_eq] at hlt
      have hs_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 + |x|) ^ s)) :=
        ENNReal.continuous_ofReal.measurable.comp (continuous_one_add_abs_rpow s).measurable
      rw [lintegral_const_mul _ hs_meas] at hlt
      have hs_not : ¬ Integrable (fun x : ℝ ↦ (1 + |x|) ^ s) volume := by
        rw [integrable_one_add_abs_rpow_iff]; linarith
      have hs_top : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ s) ∂volume = ∞ := by
        by_contra hne
        refine hs_not ⟨(continuous_one_add_abs_rpow s).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, show (∫⁻ x : ℝ, ‖(1 + |x|) ^ s‖ₑ) =
          ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ s) from lintegral_congr fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]]
        exact lt_top_iff_ne_top.2 hne
      rw [hs_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₀_pos).ne'] at hlt
      exact lt_irrefl ∞ hlt
  · have hinner_κ : 1 / q₁ - 0 < κ := by
      rw [sub_zero]
      exact (lt_add_of_pos_left (1 / q₁) (one_div_pos.2 hp₂0)).trans hκ
    have houter_κ : 1 / p₂ + 1 / q₁ + 0 - 0 < κ := by simpa only [add_zero, sub_zero] using hκ
    have h := isMixedHilleTamarkinKernel_weighted_power_of_bound (α := 0) (β := 0) (C := 1)
      (K := fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-κ)) hpq hp₂ le_rfl
      hinner_κ houter_κ hcont.aestronglyMeasurable zero_le_one
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul])
    simpa only [Real.rpow_zero, neg_zero, mul_one, one_smul] using h

/-- **Positive off-diagonal witness (`p₁ = 4, q₁ = 4 / 3, p₂ = 2 < p₁`)**: the non-separable
power kernel `(x, y) ↦ (1 + |x| + |y|) ^ (-2)` is a `(4, 4 / 3, 2)` Hille–Tamarkin kernel on
`(ℝ, volume)`. -/
theorem isMixedHilleTamarkinKernel_inv_sq_four_two :
    IsMixedHilleTamarkinKernel volume volume 4 (4 / 3) 2
      (fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ)) :=
  (isMixedHilleTamarkinKernel_one_add_abs_add_abs_rpow_iff
    (Real.holderConjugate_iff.2 (by norm_num)) (by norm_num)).2 (by norm_num)

/-- The slow-decay function `y ↦ (1 + |y|) ^ (-1 / 2)` belongs to `L⁴(ℝ, volume)`. -/
theorem memLp_four_inv_sqrt_one_add_abs :
    MemLp (fun y : ℝ ↦ (1 + |y|) ^ (-(1 / 2 : ℝ))) (ENNReal.ofReal 4) volume :=
  (memLp_one_add_abs_rpow_iff (by norm_num)).2 (by norm_num)

/-- The slow-decay function `y ↦ (1 + |y|) ^ (-1 / 2)` does **not** belong to `L²(ℝ, volume)`. -/
theorem not_memLp_two_inv_sqrt_one_add_abs :
    ¬ MemLp (fun y : ℝ ↦ (1 + |y|) ^ (-(1 / 2 : ℝ))) (ENNReal.ofReal 2) volume := by
  rw [memLp_one_add_abs_rpow_iff (by norm_num)]
  norm_num

/-- **Nonzero off-diagonal action (`L⁴(ℝ) → L²(ℝ)`)**: the `(4, 4 / 3, 2)` Hille–Tamarkin
operator with kernel `(1 + |x| + |y|) ^ (-2)` maps `(1 + |y|) ^ (-1 / 2) ∈ L⁴(ℝ) \ L²(ℝ)` to a
nonzero element of `L²(ℝ)`. -/
theorem mixedHilleTamarkinCLM_inv_sq_four_two_apply_ne_zero :
    let hK := isMixedHilleTamarkinKernel_inv_sq_four_two
    have : Fact (1 ≤ ENNReal.ofReal 4) := hK.fact_one_le_ofReal_source
    have : Fact (1 ≤ ENNReal.ofReal 2) := hK.fact_one_le_ofReal_target
    mixedHilleTamarkinCLM (fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ)) hK
      (memLp_four_inv_sqrt_one_add_abs.toLp _) ≠ 0 := by
  intro hK _ _ hzero
  have hcoe := coeFn_mixedHilleTamarkinCLM hK (memLp_four_inv_sqrt_one_add_abs.toLp _)
  have hae_zero : (fun x : ℝ ↦ ∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) *
      (1 + |y|) ^ (-(1 / 2 : ℝ))) =ᵐ[volume] (0 : ℝ → ℝ) := by
    have hu := memLp_four_inv_sqrt_one_add_abs.coeFn_toLp
    filter_upwards [hcoe, Lp.coeFn_zero ℝ (ENNReal.ofReal 2) (volume : Measure ℝ)] with x hx hx0
    have hint_eq : (∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) *
        (memLp_four_inv_sqrt_one_add_abs.toLp _) y) =
        ∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
      integral_congr_ae (hu.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [← hint_eq, ← hx, hzero, hx0]
  have hpos_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (1 / 18 : ℝ) ≤ ∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hint : Integrable (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ) *
        (1 + |y|) ^ (-(1 / 2 : ℝ))) volume := by
      have hK_meas : Measurable (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ)) :=
        (continuous_shifted_abs_rpow x (-2)).measurable
      exact integrable_power_kernel_mul_of_le (p₁ := 4) (q₁ := 4 / 3) (β := 0) (κ := 2) (C := 1)
        (K := fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ))
        (f := fun y : ℝ ↦ (1 + |y|) ^ (-(1 / 2 : ℝ)))
        (Real.holderConjugate_iff.2 (by norm_num)) (by norm_num) x hK_meas
        (fun y ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul])
        (by simpa only [Real.rpow_zero, one_smul] using memLp_four_inv_sqrt_one_add_abs)
    have hlow : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (1 / 18 : ℝ) ≤ (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) := by
      intro y hy
      have hx_abs : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
      have hy_abs : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      have h1 : (1 / 9 : ℝ) ≤ (1 + |x| + |y|) ^ (-2 : ℝ) := by
        have h9 : (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℝ) := by norm_num
        rw [h9]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have h2 : (1 / 2 : ℝ) ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by
        have h4 : (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        calc (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := h4
          _ ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (x := 1 + |y|) (y := 4) (z := -(1 / 2))
              (by positivity) (by linarith) (by norm_num)
      calc (1 / 18 : ℝ) = (1 / 9) * (1 / 2) := by norm_num
        _ ≤ (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul h1 h2 (by norm_num) (Real.rpow_nonneg (by positivity) _)
    have hIcc_fin : volume (Set.Icc (0 : ℝ) 1) < ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hset_le : ∫ y in Set.Icc (0 : ℝ) 1, (1 / 18 : ℝ) ≤
        ∫ y in Set.Icc (0 : ℝ) 1, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
      setIntegral_mono_on (integrableOn_const hIcc_fin.ne) hint.integrableOn measurableSet_Icc hlow
    have hconst : ∫ _y in Set.Icc (0 : ℝ) 1, (1 / 18 : ℝ) = 1 / 18 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, one_smul]
    calc (1 / 18 : ℝ) = ∫ _y in Set.Icc (0 : ℝ) 1, (1 / 18 : ℝ) := hconst.symm
      _ ≤ ∫ y in Set.Icc (0 : ℝ) 1, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
        hset_le
      _ ≤ ∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ)) :=
        setIntegral_le_integral hint (.of_forall fun _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  have hIcc_pos : (0 : ℝ≥0∞) < volume (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact zero_lt_one
  have hae_Icc : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      (∫ y : ℝ, (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (-(1 / 2 : ℝ))) = 0 ∧
        x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_of_ae hae_zero).and (ae_restrict_mem measurableSet_Icc)
  have : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hIcc_pos.ne'⟩
  obtain ⟨x, hx0, hx_mem⟩ := hae_Icc.exists
  linarith [hpos_on_Icc x hx_mem]

/-- The `(4, 4 / 3, 2)` Hille–Tamarkin operator with kernel `(1 + |x| + |y|) ^ (-2)` on
`L⁴(ℝ) → L²(ℝ)` is nonzero. -/
theorem mixedHilleTamarkinCLM_inv_sq_four_two_ne_zero :
    let hK := isMixedHilleTamarkinKernel_inv_sq_four_two
    have : Fact (1 ≤ ENNReal.ofReal 4) := hK.fact_one_le_ofReal_source
    have : Fact (1 ≤ ENNReal.ofReal 2) := hK.fact_one_le_ofReal_target
    mixedHilleTamarkinCLM (fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-2 : ℝ)) hK ≠ 0 := by
  intro hK _ _ h0
  exact mixedHilleTamarkinCLM_inv_sq_four_two_apply_ne_zero (by rw [h0]; rfl)

/-- At the critical exponent `κ = 5 / 4 = 1 / 2 + 3 / 4` for `(p₁, q₁, p₂) = (4, 4 / 3, 2)`,
every row `y ↦ (1 + |x| + |y|) ^ (-5 / 4)` still belongs to `L^{4/3}(ℝ, volume)`. -/
theorem memLp_row_critical_four_two (x : ℝ) :
    MemLp (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-(5 / 4 : ℝ))) (ENNReal.ofReal (4 / 3)) volume := by
  have hcont := continuous_shifted_abs_rpow x (-(5 / 4 : ℝ))
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hcont.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hint : Integrable (fun y : ℝ ↦ (1 + |x| + |y|) ^ (-(5 / 3 : ℝ))) volume :=
    (integrable_one_add_abs_add_abs_rpow_iff x).2 (by norm_num)
  have heq : (fun y : ℝ ↦ ‖(1 + |x| + |y|) ^ (-(5 / 4 : ℝ))‖ₑ ^ (4 / 3 : ℝ)) =
      fun y : ℝ ↦ ENNReal.ofReal ((1 + |x| + |y|) ^ (-(5 / 3 : ℝ))) := funext fun y ↦ by
    have hxy0 : 0 < 1 + |x| + |y| := by positivity
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hxy0.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hxy0.le _) (by norm_num),
      ← Real.rpow_mul hxy0.le]
    norm_num
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_ne_top

/-- **Critical-exponent negative witness**: at `κ = 5 / 4 = 1 / 2 + 3 / 4`, the kernel
`(x, y) ↦ (1 + |x| + |y|) ^ (-5 / 4)` fails `IsMixedHilleTamarkinKernel volume volume 4 (4 / 3) 2`
despite every fiber belonging to `L^{4/3}(ℝ)`. -/
theorem not_isMixedHilleTamarkinKernel_critical_four_two :
    ¬ IsMixedHilleTamarkinKernel volume volume 4 (4 / 3) 2
      (fun x y : ℝ ↦ (1 + |x| + |y|) ^ (-(5 / 4 : ℝ))) := by
  rw [isMixedHilleTamarkinKernel_one_add_abs_add_abs_rpow_iff
    (Real.holderConjugate_iff.2 (by norm_num)) (by norm_num)]
  norm_num

/-- **Critical-decay operator failure**: for the critical separable power kernel
`K(x, y) = (1 + |x|) ^ (-1 / 2) * (1 + |y|) ^ (-1)` and `u = 1_{[0, 1]} ∈ L⁴(ℝ, volume)`, every
row lies in `L^{4/3}(ℝ)` and `y ↦ K(x, y) * u(y)` is integrable at every `x : ℝ`, yet
`x ↦ ∫ y, K(x, y) * u(y)` does not belong to `L²(ℝ, volume)`. -/
theorem not_memLp_two_integral_critical_mul_indicator :
    let K : ℝ → ℝ → ℝ := fun x y ↦ (1 + |x|) ^ (-(1 / 2 : ℝ)) * (1 + |y|) ^ (-1 : ℝ)
    let u : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)
    (∀ x : ℝ, MemLp (K x) (ENNReal.ofReal (4 / 3)) volume) ∧
      MemLp u (ENNReal.ofReal 4) volume ∧
      (∀ x : ℝ, Integrable (fun y : ℝ ↦ K x y * u y) volume) ∧
      ¬ MemLp (fun x : ℝ ↦ ∫ y : ℝ, K x y * u y) (ENNReal.ofReal 2) volume := by
  intro K u
  have hb : MemLp (fun y : ℝ ↦ (1 + |y|) ^ (-1 : ℝ)) (ENNReal.ofReal (4 / 3)) volume :=
    (memLp_one_add_abs_rpow_iff (by norm_num)).2 (by norm_num)
  have hu : MemLp u (ENNReal.ofReal 4) volume :=
    memLp_indicator_const (ENNReal.ofReal 4) measurableSet_Icc.nullMeasurableSet 1
      (.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hrow : ∀ x : ℝ, MemLp (K x) (ENNReal.ofReal (4 / 3)) volume := fun x ↦
    hb.const_mul ((1 + |x|) ^ (-(1 / 2 : ℝ)))
  have : ENNReal.HolderConjugate (ENNReal.ofReal (4 / 3)) (ENNReal.ofReal 4) :=
    holderConjugate_ennreal_ofReal (Real.holderConjugate_iff.2 (by norm_num))
  have hint : ∀ x : ℝ, Integrable (fun y : ℝ ↦ K x y * u y) volume := fun x ↦
    memLp_one_iff_integrable.1 ((hrow x).fun_mul hu)
  refine ⟨hrow, hu, hint, fun hmem ↦ ?_⟩
  let c₀ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-1 : ℝ) * u y
  have hc₀_pos : 0 < c₀ := by
    have hbu_int : Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-1 : ℝ) * u y) volume :=
      memLp_one_iff_integrable.1 (hb.fun_mul hu)
    have hlow : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + |y|) ^ (-1 : ℝ) * u y := by
      intro y hy
      dsimp only [u]
      rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one, abs_of_nonneg hy.1,
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (x := 1 + y) (y := 2) (z := -1)
        (by linarith [hy.1]) (by linarith [hy.2]) (by norm_num)
    have hIcc_fin : volume (Set.Icc (0 : ℝ) 1) < ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hset : (1 / 2 : ℝ) ≤ ∫ y in Set.Icc (0 : ℝ) 1, (1 + |y|) ^ (-1 : ℝ) * u y := by
      calc (1 / 2 : ℝ)
          = ∫ _y in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
              ENNReal.toReal_one, one_smul]
        _ ≤ ∫ y in Set.Icc (0 : ℝ) 1, (1 + |y|) ^ (-1 : ℝ) * u y :=
            setIntegral_mono_on (integrableOn_const hIcc_fin.ne)
              hbu_int.integrableOn measurableSet_Icc hlow
    have hnn : ∀ y : ℝ, 0 ≤ (1 + |y|) ^ (-1 : ℝ) * u y := fun y ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (hset.trans (setIntegral_le_integral hbu_int (.of_forall hnn)))
  have hout_eq : (fun x : ℝ ↦ ∫ y : ℝ, K x y * u y) =
      fun x : ℝ ↦ c₀ * (1 + |x|) ^ (-(1 / 2 : ℝ)) := funext fun x ↦ by
    dsimp only [K, c₀]
    simp_rw [mul_assoc]
    exact (integral_const_mul _ _).trans (mul_comm _ _)
  rw [hout_eq] at hmem
  have hmem_inv := hmem.const_mul c₀⁻¹
  have hcancel : (fun x : ℝ ↦ c₀⁻¹ * (c₀ * (1 + |x|) ^ (-(1 / 2 : ℝ)))) =
      fun x : ℝ ↦ (1 + |x|) ^ (-(1 / 2 : ℝ)) := funext fun x ↦ inv_mul_cancel_left₀ hc₀_pos.ne' _
  rw [hcancel] at hmem_inv
  exact not_memLp_two_inv_sqrt_one_add_abs hmem_inv

end Witnesses

end MeasureTheory
