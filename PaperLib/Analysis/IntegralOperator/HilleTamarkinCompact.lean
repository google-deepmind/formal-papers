module

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.MeasurableSpace.Prod

/-!
# Compactness of Hille–Tamarkin Integral Operators

Establishes norm-density of finite linear combinations of separable rectangle-indicator kernels and
compactness of Hille–Tamarkin integral operators `MeasureTheory.hilleTamarkinCLM` (and
`MeasureTheory.regularKernelCLM`) on `Lᵖ` (`1 < p < ∞`) over `σ`-finite measure spaces, together
with the `L²` Hilbert–Schmidt equivalence, Hermitian self-adjointness, and nontrivial positive and
negative witnesses on `(ℝ, volume)`.

## Main declarations

- `IsHilleTamarkinKernel.congr_ae`, `IsHilleTamarkinKernel.zero`, `IsHilleTamarkinKernel.neg`,
  `IsHilleTamarkinKernel.smul`, `IsHilleTamarkinKernel.add`, `IsHilleTamarkinKernel.sub`,
  `IsHilleTamarkinKernel.sum`, `isHilleTamarkinKernel_mul`, `isHilleTamarkinKernel_indicator_prod`.
- `hilleTamarkinCLM_congr_ae`, `hilleTamarkinCLM_zero`, `hilleTamarkinCLM_neg`,
  `hilleTamarkinCLM_smul`, `hilleTamarkinCLM_add`, `hilleTamarkinCLM_sub`,
  `hilleTamarkinCLM_sum`, `norm_hilleTamarkinCLM_sub_le`, `hilleTamarkinCLM_mul`.
- `isCompactOperator_rankOneKernelCLM`, `exists_sum_rect_hilleTamarkin_lt`,
  `isCompactOperator_hilleTamarkinCLM`, `regularKernelCLM_eq_hilleTamarkinCLM`,
  `isCompactOperator_regularKernelCLM_of_isHilleTamarkinKernel`,
  `isCompactOperator_regularKernelCLM_of_toReal`.
- `isHilleTamarkinKernel_two_iff_memLp`, `isRegularKernelLp_two_of_memLp`,
  `isCompactOperator_regularKernelCLM_two`, `isSelfAdjoint_regularKernelCLM_two_ae`,
  `isSelfAdjoint_regularKernelCLM_two`.
- `isCompactOperator_hilleTamarkinCLM_indicator_unitIcc`,
  `isCompactOperator_regularKernelCLM_indicator_unitIcc`,
  `isSelfAdjoint_regularKernelCLM_indicator_unitIcc`,
  `regularKernelCLM_indicator_unitIcc_ne_zero`, `not_isCompactOperator_id_lp_two_volume`,
  `not_exists_hilleTamarkinKernel_eq_id_volume`.

## References

* Jean-François Delmas, Dylan Dronnier, Pierre-André Zitt, *The effective reproduction number:
  convexity, concavity and invariance*, arXiv:2211.11862 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal NNReal InnerProductSpace symmDiff ComplexConjugate

namespace MeasureTheory

/-! ### Section 1: Hille–Tamarkin kernel closure, linearity, and norm differences -/

section Helpers

private theorem holderConjugate_ennreal_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (by have := hpq.pos; positivity) (by have := hpq.symm.pos; positivity),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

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

private theorem ae_aemeasurable_left_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) : ∀ᵐ x ∂μ, AEMeasurable (f x) ν :=
  (Measure.ae_ae_of_ae_prod hf.ae_eq_mk).mono fun _ hx ↦
    (hf.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (hx.mono fun _ ↦ Eq.symm)

private theorem lintegral_mixed_add_le {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] [NormedAddCommGroup E] {p q : ℝ}
    (hpq : p.HolderConjugate q) {K₁ K₂ : α → β → E}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) :
    ∫⁻ x, (∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ ≤
      (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) *
        (∫⁻ x, (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ +
          ∫⁻ x, (∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) := by
  have hq0 : 0 ≤ q := hpq.symm.pos.le
  have hpq0 : 0 ≤ p / q := div_nonneg hpq.pos.le hq0
  have hm₁ : AEMeasurable (uncurry fun x y ↦ ‖K₁ x y‖ₑ ^ q) (μ.prod ν) :=
    hK₁.aestronglyMeasurable.eNorm.pow_const q
  have hC₁ : (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hpq0 (by norm_num)).ne ?_
    exact (ENNReal.rpow_lt_top_of_nonneg hpq0
      (ENNReal.rpow_lt_top_of_nonneg hq0 (by norm_num)).ne).ne
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q ∂ν) ^ (p / q) ≤
      (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) *
        ((∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν) ^ (p / q) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) ^ (p / q)) := by
    filter_upwards [ae_aemeasurable_left_prod hm₁] with x hx₁
    have hinner : ∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q ∂ν ≤
        (2 : ℝ≥0∞) ^ q * (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) := by
      calc ∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q ∂ν
          ≤ ∫⁻ y, (2 : ℝ≥0∞) ^ q * (‖K₁ x y‖ₑ ^ q + ‖K₂ x y‖ₑ ^ q) ∂ν :=
            lintegral_mono fun y ↦ (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hq0).trans
              (rpow_add_le_two_rpow_mul hq0)
        _ = (2 : ℝ≥0∞) ^ q * (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0 (by norm_num)).ne,
              lintegral_add_left' hx₁]
    calc (∫⁻ y, ‖K₁ x y + K₂ x y‖ₑ ^ q ∂ν) ^ (p / q)
        ≤ ((2 : ℝ≥0∞) ^ q * (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν)) ^ (p / q) :=
          ENNReal.rpow_le_rpow hinner hpq0
      _ = ((2 : ℝ≥0∞) ^ q) ^ (p / q) *
            (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν + ∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) ^ (p / q) :=
          ENNReal.mul_rpow_of_nonneg _ _ hpq0
      _ ≤ ((2 : ℝ≥0∞) ^ q) ^ (p / q) * ((2 : ℝ≥0∞) ^ (p / q) *
            ((∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν) ^ (p / q) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) ^ (p / q))) := by
          gcongr; exact rpow_add_le_two_rpow_mul hpq0
      _ = (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) *
            ((∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν) ^ (p / q) + (∫⁻ y, ‖K₂ x y‖ₑ ^ q ∂ν) ^ (p / q)) := by
          ring
  have hou₁ : AEMeasurable (fun x ↦ (∫⁻ y, ‖K₁ x y‖ₑ ^ q ∂ν) ^ (p / q)) μ :=
    (hm₁.lintegral_prod_right').pow_const (p / q)
  refine (lintegral_mono_ae hrow).trans_eq ?_
  rw [lintegral_const_mul' _ _ hC₁, lintegral_add_left' hou₁]

end Helpers

section KernelAlgebra

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]

/-- Invariance of `IsHilleTamarkinKernel` under `(μ.prod ν)`-a.e. equality. -/
theorem IsHilleTamarkinKernel.congr_ae [SFinite ν] {p q : ℝ} {K K' : α → β → E}
    (hK : IsHilleTamarkinKernel μ ν p q K) (hEq : uncurry K =ᵐ[μ.prod ν] uncurry K') :
    IsHilleTamarkinKernel μ ν p q K' := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hK.holderConjugate, hK.aestronglyMeasurable.congr hEq, ?_⟩
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K' x y‖ₑ ^ q ∂ν) ^ (p / q) =
      (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) :=
    (Measure.ae_ae_of_ae_prod hEq).mono fun _ hx ↦ by
      congr 1
      exact lintegral_congr_ae (hx.mono fun _ hy ↦ by dsimp only [uncurry] at hy ⊢; rw [hy])
  rw [lintegral_congr_ae hrow]
  exact hK.lintegral_lt_top

/-- The zero kernel is Hille–Tamarkin for every pair of Hölder conjugate exponents. -/
theorem IsHilleTamarkinKernel.zero {p q : ℝ} (hpq : p.HolderConjugate q) :
    IsHilleTamarkinKernel μ ν p q (fun _ _ ↦ (0 : E)) := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hpq, aestronglyMeasurable_zero, ?_⟩
  simp [hpq.symm.pos, div_pos hpq.pos hpq.symm.pos]

/-- Negation preserves `IsHilleTamarkinKernel`. -/
theorem IsHilleTamarkinKernel.neg {p q : ℝ} {K : α → β → E}
    (hK : IsHilleTamarkinKernel μ ν p q K) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ -K x y) := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hK.holderConjugate, hK.aestronglyMeasurable.neg, ?_⟩
  simpa only [eNorm_neg] using hK.lintegral_lt_top

/-- Scalar multiplication preserves `IsHilleTamarkinKernel`. -/
theorem IsHilleTamarkinKernel.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p q : ℝ} {K : α → β → E} (c : 𝕜) (hK : IsHilleTamarkinKernel μ ν p q K) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ c • K x y) := by
  have hpq := hK.holderConjugate
  have hq0 : 0 ≤ q := hpq.symm.pos.le
  have hpq0 : 0 ≤ p / q := div_nonneg hpq.pos.le hq0
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hpq, hK.aestronglyMeasurable.const_smul c, ?_⟩
  have hc_top : ‖c‖ₑ ^ q ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq0 eNorm_lt_top.ne).ne
  have hcp_top : ‖c‖ₑ ^ p ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hpq.pos.le eNorm_lt_top.ne).ne
  have hbound : ∫⁻ x, (∫⁻ y, ‖c • K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ =
      ‖c‖ₑ ^ p * ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ := by
    calc ∫⁻ x, (∫⁻ y, ‖c • K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ
        = ∫⁻ x, ‖c‖ₑ ^ p * (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [show (fun y ↦ ‖c • K x y‖ₑ ^ q) = fun y ↦ ‖c‖ₑ ^ q * ‖K x y‖ₑ ^ q from
              funext fun y ↦ by rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq0],
            lintegral_const_mul' _ _ hc_top, ENNReal.mul_rpow_of_nonneg _ _ hpq0,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hpq.symm.pos.ne']
      _ = ‖c‖ₑ ^ p * ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ :=
          lintegral_const_mul' _ _ hcp_top
  rw [hbound]
  exact ENNReal.mul_lt_top hcp_top.lt_top hK.lintegral_lt_top

/-- Addition preserves `IsHilleTamarkinKernel`. -/
theorem IsHilleTamarkinKernel.add [SFinite ν] {p q : ℝ} {K₁ K₂ : α → β → E}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) (hK₂ : IsHilleTamarkinKernel μ ν p q K₂) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ K₁ x y + K₂ x y) := by
  have hpq := hK₁.holderConjugate
  have hq0 : 0 ≤ q := hpq.symm.pos.le
  have hpq0 : 0 ≤ p / q := div_nonneg hpq.pos.le hq0
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hpq, hK₁.aestronglyMeasurable.add hK₂.aestronglyMeasurable, ?_⟩
  have hC₁ : (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hpq0 (by norm_num)).ne ?_
    exact (ENNReal.rpow_lt_top_of_nonneg hpq0
      (ENNReal.rpow_lt_top_of_nonneg hq0 (by norm_num)).ne).ne
  exact (lintegral_mixed_add_le hpq hK₁).trans_lt
    (ENNReal.mul_lt_top hC₁.lt_top (ENNReal.add_lt_top.2 ⟨hK₁.lintegral_lt_top,
      hK₂.lintegral_lt_top⟩))

/-- Subtraction preserves `IsHilleTamarkinKernel`. -/
theorem IsHilleTamarkinKernel.sub [SFinite ν] {p q : ℝ} {K₁ K₂ : α → β → E}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) (hK₂ : IsHilleTamarkinKernel μ ν p q K₂) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ K₁ x y - K₂ x y) := by
  simpa only [sub_eq_add_neg] using hK₁.add hK₂.neg

/-- Finite sums preserve `IsHilleTamarkinKernel`. -/
theorem IsHilleTamarkinKernel.sum [SFinite ν] {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) {K : ι → α → β → E}
    (hK : ∀ i ∈ s, IsHilleTamarkinKernel μ ν p q (K i)) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsHilleTamarkinKernel.zero hpq
  | @insert a s ha ih =>
    have hsum : (fun x y ↦ ∑ i ∈ insert a s, K i x y) = fun x y ↦ K a x y + ∑ i ∈ s, K i x y :=
      funext fun x ↦ funext fun y ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Any separable product kernel `(x, y) ↦ a x * b y` with `a ∈ Lᵖ(μ)` and `b ∈ L^q(ν)` is
Hille–Tamarkin. -/
theorem isHilleTamarkinKernel_mul {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    {a : α → 𝕜} {b : β → 𝕜} (ha : MemLp a (ENNReal.ofReal p) μ)
    (hb : MemLp b (ENNReal.ofReal q) ν) :
    IsHilleTamarkinKernel μ ν p q (fun x y ↦ a x * b y) := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨hpq, ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd, ?_⟩
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqe0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have ha_lt : ∫⁻ x, ‖a x‖ₑ ^ p ∂μ < ∞ := by
    have h := ha.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top
      ha.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp0)).1 h
  have hb_lt : ∫⁻ y, ‖b y‖ₑ ^ q ∂ν < ∞ := by
    have h := hb.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe0 ENNReal.ofReal_ne_top
      hb.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).1 h
  have hC : (∫⁻ y, ‖b y‖ₑ ^ q ∂ν) ^ (p / q) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hp0.le hq0.le) hb_lt.ne).ne
  have heq : (fun x ↦ (∫⁻ y, ‖a x * b y‖ₑ ^ q ∂ν) ^ (p / q)) =
      fun x ↦ ‖a x‖ₑ ^ p * (∫⁻ y, ‖b y‖ₑ ^ q ∂ν) ^ (p / q) := funext fun x ↦ by
    have hax : ‖a x‖ₑ ^ q ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq0.le eNorm_lt_top.ne).ne
    rw [show (fun y ↦ ‖a x * b y‖ₑ ^ q) = fun y ↦ ‖a x‖ₑ ^ q * ‖b y‖ₑ ^ q from
        funext fun y ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le],
      lintegral_const_mul' _ _ hax, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp0.le hq0.le),
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
  rw [heq, lintegral_mul_const' _ _ hC]
  exact ENNReal.mul_lt_top ha_lt hC.lt_top

/-- Any scalar multiple of a finite-measure rectangle indicator `1_A(x) * 1_B(y)` is a
Hille–Tamarkin kernel. -/
theorem isHilleTamarkinKernel_indicator_prod {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (c : 𝕜) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : μ A ≠ ∞) (hνB : ν B ≠ ∞) :
    IsHilleTamarkinKernel μ ν p q
      (fun x y ↦ c * (A.indicator (1 : α → 𝕜) x * B.indicator (1 : β → 𝕜) y)) := by
  have ha : MemLp (fun x ↦ c * A.indicator (1 : α → 𝕜) x) (ENNReal.ofReal p) μ :=
    (memLp_indicator_const (ENNReal.ofReal p) hA.nullMeasurableSet c (.inr hμA)).ae_eq
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
  have hb : MemLp (B.indicator (1 : β → 𝕜)) (ENNReal.ofReal q) ν :=
    memLp_indicator_const (ENNReal.ofReal q) hB.nullMeasurableSet 1 (.inr hνB)
  simpa only [mul_assoc] using isHilleTamarkinKernel_mul hpq ha hb

end KernelAlgebra

section OperatorAlgebra

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν] [RCLike 𝕜]

/-- `hilleTamarkinCLM` depends only on the `(μ.prod ν)`-a.e. equivalence class of the kernel. -/
theorem hilleTamarkinCLM_congr_ae {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K K' : α → β → 𝕜}
    (hK : IsHilleTamarkinKernel μ ν p q K) (hK' : IsHilleTamarkinKernel μ ν p q K')
    (hEq : uncurry K =ᵐ[μ.prod ν] uncurry K') :
    hilleTamarkinCLM K hK = hilleTamarkinCLM K' hK' := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff hK).2 ?_
  filter_upwards [coeFn_hilleTamarkinCLM hK' u, Measure.ae_ae_of_ae_prod hEq] with x hx hxy
  rw [hx]
  exact integral_congr_ae (hxy.mono fun _ hy ↦ by dsimp only [uncurry] at hy ⊢; rw [hy])

/-- The zero kernel induces the zero Hille–Tamarkin operator. -/
theorem hilleTamarkinCLM_zero {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    hilleTamarkinCLM (μ := μ) (ν := ν) (fun _ _ ↦ (0 : 𝕜)) (IsHilleTamarkinKernel.zero hpq) =
      0 := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff _).2 ?_
  filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μ] with x hx
  simp only [zero_apply, hx, Pi.zero_apply, zero_mul, integral_zero]

/-- Linearity of `hilleTamarkinCLM` in the kernel: negation. -/
theorem hilleTamarkinCLM_neg {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K : α → β → 𝕜}
    (hK : IsHilleTamarkinKernel μ ν p q K) :
    hilleTamarkinCLM (fun x y ↦ -K x y) hK.neg = -hilleTamarkinCLM K hK := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff hK.neg).2 ?_
  filter_upwards [coeFn_hilleTamarkinCLM hK u, Lp.coeFn_neg (hilleTamarkinCLM K hK u)] with
    x hx hneg
  simp only [neg_apply, hneg, Pi.neg_apply, hx, neg_mul, integral_neg]

/-- Linearity of `hilleTamarkinCLM` in the kernel: scalar multiplication. -/
theorem hilleTamarkinCLM_smul {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K : α → β → 𝕜} (c : 𝕜)
    (hK : IsHilleTamarkinKernel μ ν p q K) :
    hilleTamarkinCLM (fun x y ↦ c * K x y) (hK.smul c) = c • hilleTamarkinCLM K hK := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff (hK.smul c)).2 ?_
  filter_upwards [coeFn_hilleTamarkinCLM hK u,
    Lp.coeFn_smul c (hilleTamarkinCLM K hK u)] with x hx hsmul
  simp only [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx, mul_assoc, integral_const_mul]

/-- Linearity of `hilleTamarkinCLM` in the kernel: addition. -/
theorem hilleTamarkinCLM_add {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) (hK₂ : IsHilleTamarkinKernel μ ν p q K₂) :
    hilleTamarkinCLM (fun x y ↦ K₁ x y + K₂ x y) (hK₁.add hK₂) =
      hilleTamarkinCLM K₁ hK₁ + hilleTamarkinCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff (hK₁.add hK₂)).2 ?_
  filter_upwards [ae_integrable_hilleTamarkin_mul hK₁ u,
    ae_integrable_hilleTamarkin_mul hK₂ u, coeFn_hilleTamarkinCLM hK₁ u,
    coeFn_hilleTamarkinCLM hK₂ u,
    Lp.coeFn_add (hilleTamarkinCLM K₁ hK₁ u) (hilleTamarkinCLM K₂ hK₂ u)] with
    x hi₁ hi₂ hx₁ hx₂ hadd
  simp only [add_apply, hadd, Pi.add_apply, hx₁, hx₂, add_mul]
  exact integral_add hi₁ hi₂

/-- Linearity of `hilleTamarkinCLM` in the kernel: subtraction. -/
theorem hilleTamarkinCLM_sub {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) (hK₂ : IsHilleTamarkinKernel μ ν p q K₂) :
    hilleTamarkinCLM (fun x y ↦ K₁ x y - K₂ x y) (hK₁.sub hK₂) =
      hilleTamarkinCLM K₁ hK₁ - hilleTamarkinCLM K₂ hK₂ := by
  refine ContinuousLinearMap.ext fun u ↦ (hilleTamarkinCLM_eq_iff (hK₁.sub hK₂)).2 ?_
  filter_upwards [ae_integrable_hilleTamarkin_mul hK₁ u,
    ae_integrable_hilleTamarkin_mul hK₂ u, coeFn_hilleTamarkinCLM hK₁ u,
    coeFn_hilleTamarkinCLM hK₂ u,
    Lp.coeFn_sub (hilleTamarkinCLM K₁ hK₁ u) (hilleTamarkinCLM K₂ hK₂ u)] with
    x hi₁ hi₂ hx₁ hx₂ hsub
  simp only [sub_apply, hsub, Pi.sub_apply, hx₁, hx₂, sub_mul]
  exact integral_sub hi₁ hi₂

/-- Linearity of `hilleTamarkinCLM` in the kernel: finite sums. -/
theorem hilleTamarkinCLM_sum {ι : Type*} (s : Finset ι) {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] {K : ι → α → β → 𝕜}
    (hK : ∀ i ∈ s, IsHilleTamarkinKernel μ ν p q (K i)) :
    hilleTamarkinCLM (fun x y ↦ ∑ i ∈ s, K i x y) (IsHilleTamarkinKernel.sum s hpq hK) =
      ∑ i ∈ s.attach, hilleTamarkinCLM (K i.val) (hK i.val i.property) := by
  refine ContinuousLinearMap.ext fun u ↦
    (hilleTamarkinCLM_eq_iff (IsHilleTamarkinKernel.sum s hpq hK)).2 ?_
  have hint : ∀ᵐ x ∂μ, ∀ i ∈ s, Integrable (fun y ↦ K i x y * u y) ν :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦ ae_integrable_hilleTamarkin_mul (hK i hi) u
  have hcoe : ∀ᵐ x ∂μ, ∀ i : s, (hilleTamarkinCLM (K i.val) (hK i.val i.property) u) x =
      ∫ y, K i.val x y * u y ∂ν :=
    ae_all_iff.2 fun i ↦ coeFn_hilleTamarkinCLM (hK i.val i.property) u
  filter_upwards [hint, hcoe,
    Lp.coeFn_finsetSum (μ := μ) (p := ENNReal.ofReal p) s.attach
      (fun i ↦ hilleTamarkinCLM (K i.val) (hK i.val i.property) u)] with x hxint hxcoe hsum
  rw [sum_apply, hsum, Finset.sum_apply]
  simp_rw [Finset.sum_mul, integral_finsetSum s (fun i hi ↦ hxint i hi), ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ ↦ (hxcoe i).symm

/-- Operator-norm bound for the difference of two Hille–Tamarkin integral operators. -/
theorem norm_hilleTamarkinCLM_sub_le {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {K₁ K₂ : α → β → 𝕜}
    (hK₁ : IsHilleTamarkinKernel μ ν p q K₁) (hK₂ : IsHilleTamarkinKernel μ ν p q K₂) :
    ‖hilleTamarkinCLM K₁ hK₁ - hilleTamarkinCLM K₂ hK₂‖ ≤
      ((∫⁻ x, (∫⁻ y, ‖K₁ x y - K₂ x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p)).toReal := by
  rw [← hilleTamarkinCLM_sub hK₁ hK₂]
  exact norm_hilleTamarkinCLM_le (hK₁.sub hK₂)

/-- A separable kernel `(x, y) ↦ a x * b y` induces `rankOneKernelCLM ha hb`. -/
theorem hilleTamarkinCLM_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q)]
    {a : α → 𝕜} {b : β → 𝕜}
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal q) ν) :
    hilleTamarkinCLM (fun x y ↦ a x * b y) (isHilleTamarkinKernel_mul hpq ha hb) =
      rankOneKernelCLM ha hb :=
  ContinuousLinearMap.ext fun u ↦
    (hilleTamarkinCLM_eq_iff _).2 (coeFn_rankOneKernelCLM ha hb u).symm

end OperatorAlgebra

/-! ### Section 2: Compactness of rank-one operators and density of rectangle kernels -/

section RankOneCompact

/-- Every rank-one separable kernel operator `rankOneKernelCLM ha hb` has range of dimension at
most `1`, hence is a compact operator for all Hölder conjugate exponents `1 ≤ p, q ≤ ∞`. -/
theorem isCompactOperator_rankOneKernelCLM {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    [Fact (1 ≤ p)] {a : α → 𝕜} {b : β → 𝕜} (ha : MemLp a p μ) (hb : MemLp b q ν) :
    IsCompactOperator (rankOneKernelCLM ha hb) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  have hrange : LinearMap.range (rankOneKernelCLM ha hb : Lp 𝕜 p ν →ₗ[𝕜] Lp 𝕜 p μ) ≤
      Submodule.span 𝕜 {ha.toLp a} := by
    rintro _ ⟨u, rfl⟩
    change (rankOneKernelCLM ha hb u) ∈ Submodule.span 𝕜 {ha.toLp a}
    rw [rankOneKernelCLM_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hfg : (Submodule.span 𝕜 {ha.toLp a}).FG := ⟨{ha.toLp a}, by simp⟩
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {ha.toLp a}) :=
    (Submodule.fg_iff_finiteDimensional _).1 hfg
  have hfin : FiniteDimensional 𝕜
      (LinearMap.range (rankOneKernelCLM ha hb : Lp 𝕜 p ν →ₗ[𝕜] Lp 𝕜 p μ)) :=
    Submodule.finiteDimensional_of_le hrange
  exact LinearMap.HasFiniteRange.isCompactOperator ((Submodule.fg_iff_finiteDimensional _).2 hfin)

end RankOneCompact

section RectDensity

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [RCLike 𝕜]

private theorem tendsto_truncation_hilleTamarkin [SigmaFinite μ] [SigmaFinite ν]
    {p q : ℝ} {K : α → β → 𝕜} (hK : IsHilleTamarkinKernel μ ν p q K) :
    let K₀ : α → β → 𝕜 := curry (hK.aestronglyMeasurable.mk (uncurry K))
    let Sₙ : ℕ → Set (α × β) := fun n ↦
      {z | z.1 ∈ spanningSets μ n ∧ z.2 ∈ spanningSets ν n ∧ ‖K₀ z.1 z.2‖ ≤ n}
    let Kₙ : ℕ → α → β → 𝕜 := fun n x y ↦ (Sₙ n).indicator (uncurry K₀) (x, y)
    Tendsto (fun n ↦ ∫⁻ x, (∫⁻ y, ‖K₀ x y - Kₙ n x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ)
      atTop (𝓝 0) := by
  classical
  intro K₀ Sₙ Kₙ
  have hpq := hK.holderConjugate
  have hq0 : 0 < q := hpq.symm.pos
  have hpq0 : 0 < p / q := div_pos hpq.pos hq0
  have hK₀_eq : uncurry K =ᵐ[μ.prod ν] uncurry K₀ := hK.aestronglyMeasurable.ae_eq_mk
  have hK₀_meas : Measurable (uncurry K₀) :=
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hK₀_ht : ∫⁻ x, (∫⁻ y, ‖K₀ x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ∞ :=
    (hK.congr_ae hK₀_eq).lintegral_lt_top
  have hSₙ_meas : ∀ n, MeasurableSet (Sₙ n) := fun n ↦
    (measurable_fst (measurableSet_spanningSets μ n)).inter
      ((measurable_snd (measurableSet_spanningSets ν n)).inter
        (measurableSet_le hK₀_meas.norm measurable_const))
  have hKₙ_meas : ∀ n, Measurable (uncurry (Kₙ n)) := fun n ↦
    hK₀_meas.indicator (hSₙ_meas n)
  have h_diff_le : ∀ n x y, ‖K₀ x y - Kₙ n x y‖ₑ ≤ ‖K₀ x y‖ₑ := fun n x y ↦ by
    dsimp only [Kₙ]
    by_cases h : (x, y) ∈ Sₙ n <;> simp [h]
  have h_ptwise : ∀ x y, Tendsto (fun n ↦ ‖K₀ x y - Kₙ n x y‖ₑ ^ q) atTop (𝓝 0) := by
    intro x y
    obtain ⟨n₁, hx⟩ := Set.mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial :
      x ∈ ⋃ n, spanningSets μ n)
    obtain ⟨n₂, hy⟩ := Set.mem_iUnion.1 (by rw [iUnion_spanningSets]; trivial :
      y ∈ ⋃ n, spanningSets ν n)
    obtain ⟨n₃, hn₃⟩ := exists_nat_ge ‖K₀ x y‖
    refine tendsto_const_nhds.congr'
      (Filter.eventually_atTop.2 ⟨max n₁ (max n₂ n₃), fun n hn ↦ ?_⟩)
    have hxn : x ∈ spanningSets μ n := monotone_spanningSets μ (le_trans (le_max_left _ _) hn) hx
    have hyn : y ∈ spanningSets ν n :=
      monotone_spanningSets ν (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) hy
    have hnn : ‖K₀ x y‖ ≤ n :=
      hn₃.trans (Nat.cast_le.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    have hmem : (x, y) ∈ Sₙ n := ⟨hxn, hyn, hnn⟩
    simp [Kₙ, hmem, hq0]
  have h_inner_fin : ∀ᵐ x ∂μ, ∫⁻ y, ‖K₀ x y‖ₑ ^ q ∂ν ≠ ∞ := by
    filter_upwards [ae_lt_top ((hK₀_meas.eNorm.pow_const q).lintegral_prod_right'.pow_const
      (p / q)) hK₀_ht.ne] with x hx
    intro htop
    dsimp only [uncurry] at hx
    rw [htop, ENNReal.top_rpow_of_pos hpq0] at hx
    exact lt_irrefl ∞ hx
  have h_inner_tendsto : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ∫⁻ y, ‖K₀ x y - Kₙ n x y‖ₑ ^ q ∂ν) atTop (𝓝 0) := by
    filter_upwards [h_inner_fin] with x hx
    have h0 : ∫⁻ _ : β, (0 : ℝ≥0∞) ∂ν = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun y ↦ ‖K₀ x y‖ₑ ^ q)
      (fun n ↦ ((hK₀_meas.sub (hKₙ_meas n)).comp measurable_prodMk_left).eNorm.pow_const q)
      (fun n ↦ .of_forall fun y ↦ ENNReal.rpow_le_rpow (h_diff_le n x y) hq0.le)
      hx (.of_forall fun y ↦ h_ptwise x y)
  have h0 : ∫⁻ _ : α, (0 : ℝ≥0∞) ∂μ = 0 := by simp
  rw [← h0]
  refine tendsto_lintegral_of_dominated_convergence
    (fun x ↦ (∫⁻ y, ‖K₀ x y‖ₑ ^ q ∂ν) ^ (p / q))
    (fun n ↦ ((hK₀_meas.sub (hKₙ_meas n)).eNorm.pow_const q).lintegral_prod_right'.pow_const
      (p / q))
    (fun n ↦ .of_forall fun x ↦ ENNReal.rpow_le_rpow
      (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (h_diff_le n x y) hq0.le) hpq0.le)
    hK₀_ht.ne ?_
  filter_upwards [h_inner_tendsto] with x hx
  have hcont : Continuous fun t : ℝ≥0∞ ↦ t ^ (p / q) := ENNReal.continuous_rpow_const
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpq0] using (hcont.tendsto 0).comp hx

private theorem mixed_norm_le_prod_rpow [SFinite ν] {p q : ℝ} (hpq : p.HolderConjugate q)
    {E : Set α} {F : Set β} (hEm : MeasurableSet E) (hFm : MeasurableSet F)
    {D : α → β → ℝ≥0∞} (hD : Measurable (uncurry D))
    (hsupp : ∀ x y, (x ∉ E ∨ y ∉ F) → D x y = 0) :
    let r : ℝ := max p q + 1
    let a₁ : ℝ := r / q
    let b₁ : ℝ := a₁.conjExponent
    let a₂ : ℝ := r / p
    let b₂ : ℝ := a₂.conjExponent
    ∫⁻ x, (∫⁻ y, D x y ^ q ∂ν) ^ (p / q) ∂μ ≤
      (ν F) ^ (p / (q * b₁)) * (μ E) ^ (1 / b₂) *
        (∫⁻ z, D z.1 z.2 ^ r ∂(μ.prod ν)) ^ (p / r) := by
  intro r a₁ b₁ a₂ b₂
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpr : p < r := lt_add_of_le_of_pos (le_max_left p q) zero_lt_one
  have hqr : q < r := lt_add_of_le_of_pos (le_max_right p q) zero_lt_one
  have ha₁_gt : 1 < a₁ := (one_lt_div hq0).2 hqr
  have ha₂_gt : 1 < a₂ := (one_lt_div hp0).2 hpr
  have ha₁b₁ : a₁.HolderConjugate b₁ := .conjExponent ha₁_gt
  have ha₂b₂ : a₂.HolderConjugate b₂ := .conjExponent ha₂_gt
  have hb₁0 : 0 < b₁ := ha₁b₁.symm.pos
  have hb₂0 : 0 < b₂ := ha₂b₂.symm.pos
  have hq_div_r : 1 / a₁ = q / r := by simp [a₁]
  have hp_div_r : 1 / a₂ = p / r := by simp [a₂]
  have hF_meas : Measurable (F.indicator fun _ : β ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hFm
  have hE_meas : Measurable (E.indicator fun _ : α ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hEm
  have hF_pow : ∫⁻ y, (F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ b₁ ∂ν = ν F := by
    have heq : (fun y ↦ (F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ b₁) =
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun y ↦ by
      by_cases hy : y ∈ F <;> simp [hy, hb₁0]
    rw [heq, lintegral_indicator_const hFm, one_mul]
  have hE_pow : ∫⁻ x, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ b₂ ∂μ = μ E := by
    have heq : (fun x ↦ (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ b₂) =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun x ↦ by
      by_cases hx : x ∈ E <;> simp [hx, hb₂0]
    rw [heq, lintegral_indicator_const hEm, one_mul]
  have hrow : ∀ x, (∫⁻ y, D x y ^ q ∂ν) ^ (p / q) ≤
      (ν F) ^ (p / (q * b₁)) *
        ((∫⁻ y, D x y ^ r ∂ν) ^ (p / r) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, mul_one]
      have hDx : Measurable (fun y ↦ D x y ^ q) :=
        (hD.comp measurable_prodMk_left).pow_const q
      have heq : (fun y ↦ D x y ^ q) =
          fun y ↦ D x y ^ q * F.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := funext fun y ↦ by
        by_cases hy : y ∈ F
        · simp [hy]
        · simp [hy, hsupp x y (.inr hy), hq0]
      have hinner : ∫⁻ y, D x y ^ q ∂ν ≤
          (∫⁻ y, D x y ^ r ∂ν) ^ (q / r) * (ν F) ^ (1 / b₁) := by
        rw [heq]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν ha₁b₁ hDx.aemeasurable
          hF_meas.aemeasurable).trans_eq ?_
        rw [hF_pow, hq_div_r]
        congr 1
        congr 1
        exact lintegral_congr fun y ↦ by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
      calc (∫⁻ y, D x y ^ q ∂ν) ^ (p / q)
          ≤ ((∫⁻ y, D x y ^ r ∂ν) ^ (q / r) * (ν F) ^ (1 / b₁)) ^ (p / q) :=
            ENNReal.rpow_le_rpow hinner (div_nonneg hp0.le hq0.le)
        _ = (ν F) ^ (p / (q * b₁)) * (∫⁻ y, D x y ^ r ∂ν) ^ (p / r) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp0.le hq0.le), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, show (q / r) * (p / q) = p / r by field_simp,
              show (1 / b₁) * (p / q) = p / (q * b₁) by ring, mul_comm]
    · have h0 : ∀ y, D x y ^ q = 0 := fun y ↦ by simp [hsupp x y (.inl hx), hq0]
      simp [h0, div_pos hp0 hq0]
  have houter_meas : Measurable (fun x ↦ (∫⁻ y, D x y ^ r ∂ν) ^ (p / r)) :=
    ((hD.pow_const r).lintegral_prod_right').pow_const (p / r)
  calc ∫⁻ x, (∫⁻ y, D x y ^ q ∂ν) ^ (p / q) ∂μ
      ≤ ∫⁻ x, (ν F) ^ (p / (q * b₁)) *
          ((∫⁻ y, D x y ^ r ∂ν) ^ (p / r) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂μ :=
        lintegral_mono hrow
    _ = (ν F) ^ (p / (q * b₁)) *
          ∫⁻ x, (∫⁻ y, D x y ^ r ∂ν) ^ (p / r) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ :=
        lintegral_const_mul _ (houter_meas.mul hE_meas)
    _ ≤ (ν F) ^ (p / (q * b₁)) *
          ((∫⁻ x, ((∫⁻ y, D x y ^ r ∂ν) ^ (p / r)) ^ a₂ ∂μ) ^ (1 / a₂) *
            (∫⁻ x, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ b₂ ∂μ) ^ (1 / b₂)) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ ha₂b₂ houter_meas.aemeasurable
          hE_meas.aemeasurable
    _ = (ν F) ^ (p / (q * b₁)) * (μ E) ^ (1 / b₂) *
          (∫⁻ z, D z.1 z.2 ^ r ∂(μ.prod ν)) ^ (p / r) := by
        rw [hE_pow, hp_div_r]
        have heq : (fun x ↦ ((∫⁻ y, D x y ^ r ∂ν) ^ (p / r)) ^ a₂) =
            fun x ↦ ∫⁻ y, D x y ^ r ∂ν := funext fun x ↦ by
          have hr0 : 0 < r := hq0.trans hqr
          rw [← ENNReal.rpow_mul, show (p / r) * a₂ = 1 by
            dsimp only [a₂]; rw [div_mul_div_cancel₀ hr0.ne', div_self hp0.ne'],
            ENNReal.rpow_one]
        rw [heq, show (∫⁻ x, ∫⁻ y, D x y ^ r ∂ν ∂μ) = ∫⁻ z, D z.1 z.2 ^ r ∂(μ.prod ν) from
          (lintegral_prod (fun z ↦ D z.1 z.2 ^ r) (hD.pow_const r).aemeasurable).symm]
        ring

private theorem exists_rect_approx_of_bounded_support [SFinite μ] [SFinite ν]
    {p q : ℝ} (hpq : p.HolderConjugate q) {E : Set α} {F : Set β}
    (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hμE : μ E < ∞) (hνF : ν F < ∞)
    {K₀ : α → β → 𝕜} (hK₀ : Measurable (uncurry K₀)) (M : ℝ) (hM : ∀ x y, ‖K₀ x y‖ ≤ M)
    (hsupp : ∀ x y, (x ∉ E ∨ y ∉ F) → K₀ x y = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → 𝕜) (A : Fin n → Set α) (B : Fin n → Set β),
      (∀ i, MeasurableSet (A i) ∧ μ (A i) < ∞) ∧
      (∀ i, MeasurableSet (B i) ∧ ν (B i) < ∞) ∧
      ∫⁻ x, (∫⁻ y, ‖K₀ x y - ∑ i, c i *
        ((A i).indicator (1 : α → 𝕜) x * (B i).indicator (1 : β → 𝕜) y)‖ₑ ^ q ∂ν) ^ (p / q) ∂μ <
        δ := by
  classical
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 1 < p := (inv_lt_one_iff₀.1
    (by linarith [hpq.inv_add_inv_eq_one, inv_pos.2 hq0])).resolve_left (not_le_of_gt hp0)
  let r : ℝ := max p q + 1
  have hpr : p < r := lt_add_of_le_of_pos (le_max_left p q) zero_lt_one
  have hqr : q < r := lt_add_of_le_of_pos (le_max_right p q) zero_lt_one
  have hr0 : 0 < r := hq0.trans hqr
  have hr1 : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_trans hp1.le hpr.le)
  have hre0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  let a₁ : ℝ := r / q
  let b₁ : ℝ := a₁.conjExponent
  let a₂ : ℝ := r / p
  let b₂ : ℝ := a₂.conjExponent
  let C : ℝ≥0∞ := (ν F) ^ (p / (q * b₁)) * (μ E) ^ (1 / b₂)
  have ha₁b₁ : a₁.HolderConjugate b₁ := .conjExponent ((one_lt_div hq0).2 hqr)
  have ha₂b₂ : a₂.HolderConjugate b₂ := .conjExponent ((one_lt_div hp0).2 hpr)
  have hC_lt : C < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by have := ha₁b₁.symm.pos; positivity) hνF.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by have := ha₂b₂.symm.pos; positivity) hμE.ne)
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_lt : δ' < ∞ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top
  let M_C : ℝ≥0∞ := C + 1
  have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one le_add_self
  have hMC_lt : M_C < ∞ := ENNReal.add_lt_top.2 ⟨hC_lt, ENNReal.one_lt_top⟩
  let η : ℝ≥0∞ := (δ' / M_C) ^ (1 / p) / 4
  have hη_pos : 0 < η := by
    refine ENNReal.div_pos (ENNReal.rpow_pos ?_ ?_).ne' (by norm_num)
    · exact ENNReal.div_pos hδ'_pos.ne' hMC_lt.ne
    · exact (ENNReal.div_lt_top hδ'_lt.ne hMC_pos.ne').ne
  have hη_ne_top : η ≠ ∞ := by
    refine ENNReal.div_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_).ne (by norm_num)
    exact (ENNReal.div_lt_top hδ'_lt.ne hMC_pos.ne').ne
  have hK₀_mem : MemLp (uncurry K₀) (ENNReal.ofReal r) (μ.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero hre0,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hre0 ENNReal.ofReal_ne_top hK₀.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hEF : (μ.prod ν) (E ×ˢ F) < ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hμE hνF
    have hbound : ∀ z : α × β, ‖uncurry K₀ z‖ₑ ^ r ≤
        (E ×ˢ F).indicator (fun _ ↦ ENNReal.ofReal (max M 0) ^ r) z := fun z ↦ by
      by_cases hz : z ∈ E ×ˢ F
      · rw [Set.indicator_of_mem hz]
        refine ENNReal.rpow_le_rpow ?_ hr0.le
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hM z.1 z.2).trans (le_max_left M 0))
      · rw [Set.indicator_of_notMem hz]
        have h0 : K₀ z.1 z.2 = 0 := hsupp z.1 z.2 (by rw [Set.mem_prod] at hz; tauto)
        simp [uncurry, h0, hr0]
    exact (calc ∫⁻ z, ‖uncurry K₀ z‖ₑ ^ r ∂(μ.prod ν)
        ≤ ∫⁻ z, (E ×ˢ F).indicator (fun _ ↦ ENNReal.ofReal (max M 0) ^ r) z ∂(μ.prod ν) :=
          lintegral_mono hbound
      _ = ENNReal.ofReal (max M 0) ^ r * (μ.prod ν) (E ×ˢ F) :=
          lintegral_indicator_const (hEm.prod hFm) _
      _ < ∞ :=
          ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr0.le ENNReal.ofReal_ne_top) hEF).ne
  obtain ⟨g, hg_dist, _⟩ :=
    hK₀_mem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top hη_pos.ne'
  let s₀ : Finset 𝕜 := g.range.erase 0
  let g' : α × β → 𝕜 := fun z ↦ ∑ c ∈ s₀, ((g ⁻¹' {c}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z
  have hg'_meas : Measurable g' := Finset.measurable_sum _ fun c _ ↦
    measurable_const.indicator ((g.measurableSet_preimage {c}).inter (hEm.prod hFm))
  have hg'_dist : eLpNorm (uncurry K₀ - g') (ENNReal.ofReal r) (μ.prod ν) < η := by
    refine (eLpNorm_mono_eNorm (hK₀.aestronglyMeasurable.sub hg'_meas.aestronglyMeasurable)
      fun z ↦ ?_).trans_lt hg_dist
    by_cases hz : z ∈ E ×ˢ F
    · have hgz : g' z = g z := by
        dsimp only [g']
        by_cases h0 : g z = 0
        · rw [h0, Finset.sum_eq_zero]
          intro c hc
          rw [Set.indicator_of_notMem]
          rintro ⟨h1, _⟩
          exact (Finset.mem_erase.1 hc).1 (by simpa [h0] using h1.symm)
        · have hmem : g z ∈ s₀ := Finset.mem_erase.2 ⟨h0, g.mem_range.2 ⟨z, rfl⟩⟩
          rw [Finset.sum_eq_single_of_mem (g z) hmem]
          · simp [hz]
          · intro c _ hne
            rw [Set.indicator_of_notMem]
            rintro ⟨h1, _⟩
            exact hne (by simpa using h1.symm)
      simp [Pi.sub_apply, hgz]
    · have h0 : uncurry K₀ z = 0 := hsupp z.1 z.2 (by rw [Set.mem_prod] at hz; tauto)
      have h0' : g' z = 0 := Finset.sum_eq_zero fun c _ ↦
        Set.indicator_of_notMem (fun (h : z ∈ (g ⁻¹' {c}) ∩ (E ×ˢ F)) ↦ hz h.2) _
      simp [Pi.sub_apply, h0, h0']
  let ρ : Measure (α × β) := (μ.restrict E).prod (ν.restrict F)
  have hμE_fin : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.2 hμE.ne
  have hνF_fin : IsFiniteMeasure (ν.restrict F) := isFiniteMeasure_restrict.2 hνF.ne
  have hρ_fin : IsFiniteMeasure ρ := inferInstance
  let Rect : Set (Set (α × β)) :=
    Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
  have hRect : IsSetSemiring Rect := TauCeti.MeasureTheory.isSetSemiring_measurable_prod
  have hcov : ∃ D : Set (Set (α × β)), D.Countable ∧ D ⊆ Rect ∧ ρ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ ×ˢ Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨Set.univ, .univ, Set.univ, .univ, rfl⟩,
      by simp⟩
  have hgen : (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom Rect :=
    generateFrom_prod.symm
  have happrox : ∀ c : 𝕜, c ∈ s₀ →
      ∃ (m : ℕ) (A : Fin m → Set α) (B : Fin m → Set β),
        (∀ j, MeasurableSet (A j) ∧ A j ⊆ E ∧ μ (A j) < ∞) ∧
        (∀ j, MeasurableSet (B j) ∧ B j ⊆ F ∧ ν (B j) < ∞) ∧
        eLpNorm (fun z : α × β ↦
          ((g ⁻¹' {c}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z -
            ∑ j : Fin m, c * ((A j).indicator 1 z.1 * (B j).indicator 1 z.2))
          (ENNReal.ofReal r) (μ.prod ν) < η / (s₀.card + 1) := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.1 hc).1
    have hSc : MeasurableSet ((g ⁻¹' {c}) ∩ (E ×ˢ F)) :=
      (g.measurableSet_preimage {c}).inter (hEm.prod hFm)
    let εc : ℝ≥0∞ := ((η / (s₀.card + 1)) / (‖c‖ₑ + 1)) ^ r
    have hεc_pos : 0 < εc := ENNReal.rpow_pos
      (ENNReal.div_pos (ENNReal.div_pos hη_pos.ne' (by simp)).ne'
        (ENNReal.add_ne_top.2 ⟨eNorm_lt_top.ne, ENNReal.one_ne_top⟩))
      (ENNReal.div_lt_top (ENNReal.div_lt_top hη_ne_top (by simp)).ne (by simp)).ne
    obtain ⟨T, hT, hρT⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring hRect hcov hgen hSc hεc_pos
    obtain ⟨P, hP⟩ := hRect.mem_supClosure_iff.1 hT
    have hAB : ∀ R ∈ P.parts, ∃ A : Set α, ∃ B : Set β,
        MeasurableSet A ∧ MeasurableSet B ∧ A ×ˢ B = R := fun R hR ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := hP hR
      exact ⟨A, B, hA, hB, hAB⟩
    choose A B hAm hBm hAB_eq using hAB
    let e := P.parts.equivFin
    refine ⟨P.parts.card, fun j ↦ A (e.symm j).val (e.symm j).property ∩ E,
      fun j ↦ B (e.symm j).val (e.symm j).property ∩ F, ?_, ?_, ?_⟩
    · intro j
      exact ⟨(hAm _ _).inter hEm, Set.inter_subset_right,
        (measure_mono Set.inter_subset_right).trans_lt hμE⟩
    · intro j
      exact ⟨(hBm _ _).inter hFm, Set.inter_subset_right,
        (measure_mono Set.inter_subset_right).trans_lt hνF⟩
    · have hsum_eq : ∀ z : α × β,
          (∑ j : Fin P.parts.card, c *
            ((A (e.symm j).val (e.symm j).property ∩ E).indicator 1 z.1 *
             (B (e.symm j).val (e.symm j).property ∩ F).indicator 1 z.2)) =
            (T ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z := fun z ↦ by
        rw [Equiv.sum_comp e.symm (fun p : {R // R ∈ P.parts} ↦
          c * ((A p.val p.property ∩ E).indicator 1 z.1 *
              (B p.val p.property ∩ F).indicator 1 z.2))]
        have hstep : (∑ x : {R // R ∈ P.parts}, c *
              ((A x.val x.property ∩ E).indicator 1 z.1 *
                  (B x.val x.property ∩ F).indicator 1 z.2)) =
            ∑ R ∈ P.parts.attach, if z ∈ R.val ∩ (E ×ˢ F) then c else 0 := by
          rw [← Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          have hR_eq : (A R.val R.property ∩ E) ×ˢ (B R.val R.property ∩ F) = R.val ∩ (E ×ˢ F) := by
            rw [← Set.prod_inter_prod, hAB_eq R.val R.property]
          by_cases hz : z ∈ (A R.val R.property ∩ E) ×ˢ (B R.val R.property ∩ F)
          · have hz' : z ∈ R.val ∩ (E ×ˢ F) := hR_eq ▸ hz
            rw [Set.mem_prod] at hz
            simp [hz.1, hz.2, hz']
          · have hz' : z ∉ R.val ∩ (E ×ˢ F) := by rwa [← hR_eq]
            rw [Set.mem_prod, not_and_or] at hz
            rcases hz with h1 | h2
            · simp [h1, hz']
            · simp [h2, hz']
        rw [hstep, Finset.sum_attach P.parts (fun R ↦ if z ∈ R ∩ (E ×ˢ F) then c else 0)]
        by_cases hz : z ∈ T ∩ (E ×ˢ F)
        · rw [Set.indicator_of_mem hz]
          have hzT : z ∈ T := hz.1
          rw [← P.sup_parts, Finset.sup_set_eq_biUnion] at hzT
          obtain ⟨R₀, hR₀, hzR₀⟩ := by simpa using hzT
          rw [Finset.sum_eq_single_of_mem R₀ hR₀]
          · simp [hzR₀, hz.2]
          · intro R hR hne
            have hdisj := P.disjoint hR hR₀ hne
            have hzR : z ∉ R := fun h ↦ Set.disjoint_left.1 hdisj h hzR₀
            simp [hzR]
        · rw [Set.indicator_of_notMem hz, Finset.sum_eq_zero]
          intro R hR
          have hnot : z ∉ R ∩ (E ×ˢ F) := fun h ↦ hz ⟨P.le hR h.1, h.2⟩
          simp [hnot]
      simp_rw [hsum_eq]
      have hTm : MeasurableSet (T ∩ (E ×ˢ F)) := by
        have hT' : MeasurableSet T := by
          rw [← P.sup_parts, Finset.sup_set_eq_biUnion]
          exact Finset.measurableSet_biUnion _ fun R hR ↦ by
            rw [← hAB_eq R hR]; exact (hAm R hR).prod (hBm R hR)
        exact hT'.inter (hEm.prod hFm)
      have hdiff_meas : Measurable (fun z : α × β ↦
          ((g ⁻¹' {c}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z -
            (T ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z) :=
        (measurable_const.indicator hSc).sub (measurable_const.indicator hTm)
      have h_symm_eq : (μ.prod ν) (((g ⁻¹' {c}) ∩ (E ×ˢ F)) ∆ (T ∩ (E ×ˢ F))) =
          ρ (T ∆ ((g ⁻¹' {c}) ∩ (E ×ˢ F))) := by
        rw [symmDiff_comm]
        have hρ_eq : ρ = (μ.prod ν).restrict (E ×ˢ F) := by
          simp only [ρ, Measure.prod_restrict]
        rw [hρ_eq, Measure.restrict_apply' (hEm.prod hFm)]
        congr 1
        ext z
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_prod]
        tauto
      have hbound : eLpNorm (fun z : α × β ↦
          ((g ⁻¹' {c}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z -
            (T ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z) (ENNReal.ofReal r) (μ.prod ν) ≤
          ‖c‖ₑ * εc ^ (1 / r) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hre0 ENNReal.ofReal_ne_top
          hdiff_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
        have heq_fn : (fun z ↦ ‖((g ⁻¹' {c}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z -
              (T ∩ (E ×ˢ F)).indicator (fun _ ↦ c) z‖ₑ ^ r) =
            (((g ⁻¹' {c}) ∩ (E ×ˢ F)) ∆ (T ∩ (E ×ˢ F))).indicator
              (fun _ ↦ ‖c‖ₑ ^ r) := funext fun z ↦ by
          by_cases h1 : z ∈ (g ⁻¹' {c}) ∩ (E ×ˢ F) <;>
            by_cases h2 : z ∈ T ∩ (E ×ˢ F) <;>
            simp [Set.mem_symmDiff, h1, h2, hr0]
        rw [heq_fn, lintegral_indicator_const (hSc.symmDiff hTm),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one, h_symm_eq]
        gcongr
      refine hbound.trans_lt ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      have hc_lt : ‖c‖ₑ < ‖c‖ₑ + 1 := ENNReal.lt_add_right eNorm_lt_top.ne one_ne_zero
      have hη_sub_pos : 0 < η / (s₀.card + 1) :=
        ENNReal.div_pos hη_pos.ne' (by simp)
      have hη_sub_lt : η / (s₀.card + 1) < ∞ :=
        ENNReal.div_lt_top hη_ne_top (by simp)
      calc ‖c‖ₑ * ((η / (s₀.card + 1)) / (‖c‖ₑ + 1))
          < (‖c‖ₑ + 1) * ((η / (s₀.card + 1)) / (‖c‖ₑ + 1)) :=
            ENNReal.mul_lt_mul_left
              (ENNReal.div_pos hη_sub_pos.ne'
                (ENNReal.add_ne_top.2 ⟨eNorm_lt_top.ne, ENNReal.one_ne_top⟩)).ne'
              (ENNReal.div_lt_top hη_sub_lt.ne (by simp)).ne hc_lt
        _ = η / (s₀.card + 1) :=
            ENNReal.mul_div_cancel (by simp)
              (ENNReal.add_ne_top.2 ⟨eNorm_lt_top.ne, ENNReal.one_ne_top⟩)
  choose m A B hA_prop hB_prop h_approx using fun c : s₀ ↦ happrox c.val c.property
  let ι := Σ c : s₀, Fin (m c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i ↦ (eqv.symm i).1.val,
    fun i ↦ A (eqv.symm i).1 (eqv.symm i).2,
    fun i ↦ B (eqv.symm i).1 (eqv.symm i).2, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hA_prop (eqv.symm i).1 (eqv.symm i).2).1,
      (hA_prop (eqv.symm i).1 (eqv.symm i).2).2.2⟩
  · intro i
    exact ⟨(hB_prop (eqv.symm i).1 (eqv.symm i).2).1,
      (hB_prop (eqv.symm i).1 (eqv.symm i).2).2.2⟩
  · let S : α → β → 𝕜 := fun x y ↦ ∑ i : Fin (Fintype.card ι),
      (eqv.symm i).1.val * ((A (eqv.symm i).1 (eqv.symm i).2).indicator 1 x *
        (B (eqv.symm i).1 (eqv.symm i).2).indicator 1 y)
    have hS_eq : ∀ x y, S x y = ∑ c : s₀, ∑ j : Fin (m c),
        c.val * ((A c j).indicator 1 x * (B c j).indicator 1 y) := fun x y ↦ by
      dsimp only [S]
      rw [Equiv.sum_comp eqv.symm (fun p : ι ↦
        p.1.val * ((A p.1 p.2).indicator 1 x * (B p.1 p.2).indicator 1 y)), Fintype.sum_sigma]
    have hS_meas : Measurable (uncurry S) := Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (((measurable_const.indicator
        (hA_prop (eqv.symm i).1 (eqv.symm i).2).1).comp measurable_fst).mul
        ((measurable_const.indicator
          (hB_prop (eqv.symm i).1 (eqv.symm i).2).1).comp measurable_snd))
    have hS_supp : ∀ x y, (x ∉ E ∨ y ∉ F) → K₀ x y - S x y = 0 := fun x y hxy ↦ by
      rw [hsupp x y hxy, zero_sub, neg_eq_zero]
      dsimp only [S]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hxy with hx | hy
      · have : x ∉ A (eqv.symm i).1 (eqv.symm i).2 :=
          fun h ↦ hx ((hA_prop _ _).2.1 h)
        simp [this]
      · have : y ∉ B (eqv.symm i).1 (eqv.symm i).2 :=
          fun h ↦ hy ((hB_prop _ _).2.1 h)
        simp [this]
    have hg'_eq : g' = fun z ↦ ∑ c : s₀,
        ((g ⁻¹' {c.val}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c.val) z := by
      ext z
      exact (Finset.sum_coe_sort s₀ _).symm
    have h_g'_S : eLpNorm (g' - uncurry S) (ENNReal.ofReal r) (μ.prod ν) < η := by
      let D_c : s₀ → α × β → 𝕜 := fun c z ↦
        ((g ⁻¹' {c.val}) ∩ (E ×ˢ F)).indicator (fun _ ↦ c.val) z -
          ∑ j : Fin (m c), c.val * ((A c j).indicator 1 z.1 * (B c j).indicator 1 z.2)
      have hdiff_eq : (g' - uncurry S) = ∑ c : s₀, D_c c := by
        ext z
        rw [Pi.sub_apply, Finset.sum_apply]
        change g' z - S z.1 z.2 = ∑ c : s₀, D_c c z
        rw [hg'_eq, hS_eq, ← Finset.sum_sub_distrib]
      rw [hdiff_eq]
      have hden_ne_top : (s₀.card : ℝ≥0∞) + 1 ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
      have hden_ne_zero : (s₀.card : ℝ≥0∞) + 1 ≠ 0 := by positivity
      have hq_pos : 0 < η / ((s₀.card : ℝ≥0∞) + 1) :=
        ENNReal.div_pos hη_pos.ne' hden_ne_top
      have hq_lt : η / ((s₀.card : ℝ≥0∞) + 1) < ∞ :=
        ENNReal.div_lt_top hη_ne_top hden_ne_zero
      calc eLpNorm (∑ c : s₀, D_c c) (ENNReal.ofReal r) (μ.prod ν)
          ≤ ∑ c : s₀, eLpNorm (D_c c) (ENNReal.ofReal r) (μ.prod ν) := eLpNorm_sum_le hr1
        _ ≤ ∑ _c : s₀, (η / (s₀.card + 1)) := Finset.sum_le_sum fun c _ ↦ (h_approx c).le
        _ = (s₀.card : ℝ≥0∞) * (η / (s₀.card + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ < ((s₀.card : ℝ≥0∞) + 1) * (η / (s₀.card + 1)) :=
            ENNReal.mul_lt_mul_left hq_pos.ne' hq_lt.ne
              (ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero)
        _ = η := ENNReal.mul_div_cancel hden_ne_zero hden_ne_top
    have hK₀_S : eLpNorm (uncurry K₀ - uncurry S) (ENNReal.ofReal r) (μ.prod ν) < 2 * η := by
      let f₁ := uncurry K₀ - g'
      let f₂ := g' - uncurry S
      have hsplit : uncurry K₀ - uncurry S = f₁ + f₂ := by ext z; simp [f₁, f₂]
      rw [hsplit]
      calc eLpNorm (f₁ + f₂) (ENNReal.ofReal r) (μ.prod ν)
          ≤ eLpNorm f₁ (ENNReal.ofReal r) (μ.prod ν) +
              eLpNorm f₂ (ENNReal.ofReal r) (μ.prod ν) := eLpNorm_add_le hr1
        _ < η + η := ENNReal.add_lt_add hg'_dist h_g'_S
        _ = 2 * η := (two_mul η).symm
    have hD_meas : Measurable (uncurry fun x y ↦ ‖K₀ x y - S x y‖ₑ) :=
      (hK₀.sub hS_meas).eNorm
    have h_mixed := mixed_norm_le_prod_rpow (μ := μ) (ν := ν) hpq hEm hFm hD_meas
      (fun x y h ↦ by simp [hS_supp x y h])
    dsimp only at h_mixed
    have hr_eq : (∫⁻ z, ‖K₀ z.1 z.2 - S z.1 z.2‖ₑ ^ r ∂(μ.prod ν)) ^ (p / r) =
        eLpNorm (uncurry K₀ - uncurry S) (ENNReal.ofReal r) (μ.prod ν) ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hre0 ENNReal.ofReal_ne_top
        (hK₀.sub hS_meas).aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul,
        one_div_mul_eq_div]
      rfl
    have h2η : (2 * η) ^ p < δ' / M_C := by
      have h2η_eq : 2 * η = (δ' / M_C) ^ (1 / p) / 2 := by
        dsimp only [η]
        have h24 : (2 : ℝ≥0∞) * (2 * 2)⁻¹ = 2⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        rw [div_eq_mul_inv, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
        calc 2 * ((δ' / M_C) ^ (1 / p) * (2 * 2)⁻¹)
            = (δ' / M_C) ^ (1 / p) * (2 * (2 * 2)⁻¹) := by ring
          _ = (δ' / M_C) ^ (1 / p) * 2⁻¹ := by rw [h24]
          _ = (δ' / M_C) ^ (1 / p) / 2 := (div_eq_mul_inv _ _).symm
      rw [h2η_eq, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      have hhalf_lt : (2⁻¹ : ℝ≥0∞) ^ p < 1 := by
        rw [← ENNReal.one_rpow p]
        exact ENNReal.rpow_lt_rpow (by norm_num) hp0
      conv_rhs => rw [← mul_one (δ' / M_C)]
      exact ENNReal.mul_lt_mul_right (ENNReal.div_pos hδ'_pos.ne' hMC_lt.ne).ne'
        (ENNReal.div_lt_top hδ'_lt.ne hMC_pos.ne').ne hhalf_lt
    calc ∫⁻ x, (∫⁻ y, ‖K₀ x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ
        ≤ C * (∫⁻ z, ‖K₀ z.1 z.2 - S z.1 z.2‖ₑ ^ r ∂(μ.prod ν)) ^ (p / r) := h_mixed
      _ = C * eLpNorm (uncurry K₀ - uncurry S) (ENNReal.ofReal r) (μ.prod ν) ^ p := by
          rw [hr_eq]
      _ ≤ M_C * (2 * η) ^ p := mul_le_mul' le_self_add (ENNReal.rpow_le_rpow hK₀_S.le hp0.le)
      _ < M_C * (δ' / M_C) := ENNReal.mul_lt_mul_right hMC_pos.ne' hMC_lt.ne h2η
      _ = δ' := ENNReal.mul_div_cancel hMC_pos.ne' hMC_lt.ne
      _ ≤ δ := min_le_left δ 1

/-- **Norm-density of separable rectangle-indicator kernels**: every Hille–Tamarkin kernel `K` on
`(μ, ν)` (`[SigmaFinite μ] [SigmaFinite ν]`, `1 < p < ∞`) can be approximated arbitrarily closely
in the mixed `(p, q)` Hille–Tamarkin norm by a finite linear combination of rectangle indicators
`c_i * 1_{A_i}(x) * 1_{B_i}(y)` with `μ (A_i) < ∞` and `ν (B_i) < ∞`. -/
theorem exists_sum_rect_hilleTamarkin_lt [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ}
    {K : α → β → 𝕜} (hK : IsHilleTamarkinKernel μ ν p q K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → 𝕜) (A : Fin n → Set α) (B : Fin n → Set β),
      (∀ i, MeasurableSet (A i) ∧ μ (A i) < ∞) ∧
      (∀ i, MeasurableSet (B i) ∧ ν (B i) < ∞) ∧
      ((∫⁻ x, (∫⁻ y, ‖K x y - ∑ i, c i *
        ((A i).indicator (1 : α → 𝕜) x * (B i).indicator (1 : β → 𝕜) y)‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^
        (1 / p)).toReal < ε := by
  classical
  have hpq := hK.holderConjugate
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpq0 : 0 < p / q := div_pos hp0 hq0
  let M : ℝ≥0∞ := 3 * ((2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1)
  have hM_pos : 0 < M := by positivity
  have hM_lt : M < ∞ := by
    refine ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ?_ ?_,
      ENNReal.one_lt_top⟩)
    · exact ENNReal.rpow_lt_top_of_nonneg hpq0.le (by norm_num)
    · exact ENNReal.rpow_lt_top_of_nonneg hpq0.le
        (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num)).ne
  let δ : ℝ≥0∞ := ENNReal.ofReal ε ^ p / M
  have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε)
    ENNReal.ofReal_ne_top).ne' hM_lt.ne
  let K₀ : α → β → 𝕜 := curry (hK.aestronglyMeasurable.mk (uncurry K))
  have hK₀_eq : uncurry K =ᵐ[μ.prod ν] uncurry K₀ := hK.aestronglyMeasurable.ae_eq_mk
  let Sₙ : ℕ → Set (α × β) := fun n ↦
    {z | z.1 ∈ spanningSets μ n ∧ z.2 ∈ spanningSets ν n ∧ ‖K₀ z.1 z.2‖ ≤ n}
  let Kₙ : ℕ → α → β → 𝕜 := fun n x y ↦ (Sₙ n).indicator (uncurry K₀) (x, y)
  have h_trunc := tendsto_truncation_hilleTamarkin hK
  obtain ⟨m, hm⟩ := ((tendsto_order.1 h_trunc).2 δ hδ_pos).exists
  have hSₘ_meas : MeasurableSet (Sₙ m) :=
    (measurable_fst (measurableSet_spanningSets μ m)).inter
      ((measurable_snd (measurableSet_spanningSets ν m)).inter
        (measurableSet_le hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm
          measurable_const))
  have hKₘ_meas : Measurable (uncurry (Kₙ m)) :=
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hSₘ_meas
  obtain ⟨n, c, A, B, hA, hB, hn⟩ := exists_rect_approx_of_bounded_support hpq
    (measurableSet_spanningSets μ m) (measurableSet_spanningSets ν m)
    (measure_spanningSets_lt_top μ m) (measure_spanningSets_lt_top ν m)
    hKₘ_meas (m : ℝ)
    (fun x y ↦ by
      dsimp only [Kₙ]
      by_cases h : (x, y) ∈ Sₙ m
      · simpa [h] using h.2.2
      · simp [h])
    (fun x y hxy ↦ by
      dsimp only [Kₙ]
      have hnot : (x, y) ∉ Sₙ m := fun h ↦ by
        rcases hxy with hx | hy <;> [exact hx h.1; exact hy h.2.1]
      simp [hnot])
    hδ_pos
  refine ⟨n, c, A, B, hA, hB, ?_⟩
  let S : α → β → 𝕜 := fun x y ↦ ∑ i, c i * ((A i).indicator 1 x * (B i).indicator 1 y)
  have hS_ht : IsHilleTamarkinKernel μ ν p q S :=
    IsHilleTamarkinKernel.sum Finset.univ hpq fun i _ ↦
      isHilleTamarkinKernel_indicator_prod hpq (c i) (hA i).1 (hB i).1 (hA i).2.ne (hB i).2.ne
  have hKₙ_ht : IsHilleTamarkinKernel μ ν p q (Kₙ m) := by
    refine isHilleTamarkinKernel_iff.2 ⟨hpq, hKₘ_meas.aestronglyMeasurable, ?_⟩
    exact (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (lintegral_mono fun y ↦
      ENNReal.rpow_le_rpow (by
        dsimp only [Kₙ]
        by_cases h : (x, y) ∈ Sₙ m <;> simp [h]) hq0.le) hpq0.le).trans_lt
      (hK.congr_ae hK₀_eq).lintegral_lt_top
  have hK₀_Kₙ_ht : IsHilleTamarkinKernel μ ν p q (fun x y ↦ K₀ x y - Kₙ m x y) :=
    (hK.congr_ae hK₀_eq).sub hKₙ_ht
  have h_sum_lt : ∫⁻ x, (∫⁻ y, ‖K x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ < ENNReal.ofReal ε ^ p := by
    have h_eq : ∫⁻ x, (∫⁻ y, ‖K x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ =
        ∫⁻ x, (∫⁻ y, ‖(K₀ x y - Kₙ m x y) + (Kₙ m x y - S x y)‖ₑ ^ q ∂ν) ^ (p / q) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hK₀_eq] with x hx
      congr 1
      refine lintegral_congr_ae (hx.mono fun y hy ↦ ?_)
      dsimp only [uncurry] at hy ⊢
      rw [hy, sub_add_sub_cancel]
    rw [h_eq]
    calc ∫⁻ x, (∫⁻ y, ‖(K₀ x y - Kₙ m x y) + (Kₙ m x y - S x y)‖ₑ ^ q ∂ν) ^ (p / q) ∂μ
        ≤ (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) *
            (∫⁻ x, (∫⁻ y, ‖K₀ x y - Kₙ m x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ +
              ∫⁻ x, (∫⁻ y, ‖Kₙ m x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) :=
          lintegral_mixed_add_le hpq hK₀_Kₙ_ht
      _ ≤ ((2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1) * (δ + δ) :=
          mul_le_mul' le_self_add (add_le_add hm.le hn.le)
      _ = (2 : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1) * δ) := by
          rw [← two_mul]; ring
      _ < 3 * (((2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1) * δ) := by
          have hA_pos : 0 < (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1 :=
            lt_of_lt_of_le zero_lt_one le_add_self
          have hA_lt : (2 : ℝ≥0∞) ^ (p / q) * ((2 : ℝ≥0∞) ^ q) ^ (p / q) + 1 < ∞ := by
            refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ?_ ?_, ENNReal.one_lt_top⟩
            · exact ENNReal.rpow_lt_top_of_nonneg hpq0.le (by norm_num)
            · exact ENNReal.rpow_lt_top_of_nonneg hpq0.le
                (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num)).ne
          refine ENNReal.mul_lt_mul_left (ENNReal.mul_pos hA_pos.ne' hδ_pos.ne').ne' ?_
            (by norm_num)
          exact (ENNReal.mul_lt_top hA_lt
            (ENNReal.div_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le
              ENNReal.ofReal_ne_top).ne hM_pos.ne')).ne
      _ = M * δ := by dsimp only [M]; ring
      _ = ENNReal.ofReal ε ^ p := ENNReal.mul_div_cancel hM_pos.ne' hM_lt.ne
  have hpow :
      (∫⁻ x, (∫⁻ y, ‖K x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p) < ENNReal.ofReal ε := by
    calc (∫⁻ x, (∫⁻ y, ‖K x y - S x y‖ₑ ^ q ∂ν) ^ (p / q) ∂μ) ^ (1 / p)
        < (ENNReal.ofReal ε ^ p) ^ (1 / p) :=
          ENNReal.rpow_lt_rpow h_sum_lt (one_div_pos.2 hp0)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hpow).trans_eq
    (ENNReal.toReal_ofReal hε.le)

end RectDensity

/-! ### Section 3: Compactness of Hille–Tamarkin and regular integral operators -/

section MainCompact

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [RCLike 𝕜]

/-- **Main compactness theorem (Hille–Tamarkin)**: for `𝕜 ∈ {ℝ, ℂ}`, `σ`-finite measure spaces
`(α, μ)` and `(β, ν)`, and conjugate exponents `1 < p, q < ∞`, every Hille–Tamarkin integral
operator `hilleTamarkinCLM K hK : Lp 𝕜 (ENNReal.ofReal p) ν →L[𝕜] Lp 𝕜 (ENNReal.ofReal p) μ`
is a compact operator. -/
theorem isCompactOperator_hilleTamarkinCLM [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K : α → β → 𝕜} (hK : IsHilleTamarkinKernel μ ν p q K) :
    IsCompactOperator (hilleTamarkinCLM K hK) := by
  have hpq := hK.holderConjugate
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    holderConjugate_ennreal_ofReal hpq
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨n, c, A, B, hA, hB, hlt⟩ := exists_sum_rect_hilleTamarkin_lt hK hε
  let K_rect : Fin n → α → β → 𝕜 := fun i x y ↦
    c i * ((A i).indicator (1 : α → 𝕜) x * (B i).indicator (1 : β → 𝕜) y)
  have hK_rect : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IsHilleTamarkinKernel μ ν p q (K_rect i) := fun i _ ↦
    isHilleTamarkinKernel_indicator_prod hpq (c i) (hA i).1 (hB i).1 (hA i).2.ne (hB i).2.ne
  let S : α → β → 𝕜 := fun x y ↦ ∑ i : Fin n, K_rect i x y
  have hS : IsHilleTamarkinKernel μ ν p q S :=
    IsHilleTamarkinKernel.sum Finset.univ hpq hK_rect
  have hS_comp : IsCompactOperator (hilleTamarkinCLM S hS) := by
    rw [show hilleTamarkinCLM S hS =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).attach,
          hilleTamarkinCLM (K_rect i.val) (hK_rect i.val i.property) from
      hilleTamarkinCLM_sum Finset.univ hpq hK_rect]
    change (∑ i ∈ (Finset.univ : Finset (Fin n)).attach,
        hilleTamarkinCLM (K_rect i.val) (hK_rect i.val i.property)) ∈
      compactOperator (RingHom.id 𝕜) (Lp 𝕜 (ENNReal.ofReal p) ν) (Lp 𝕜 (ENNReal.ofReal p) μ)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have ha : MemLp (fun x ↦ c i.val * (A i.val).indicator (1 : α → 𝕜) x) (ENNReal.ofReal p) μ :=
      (memLp_indicator_const (ENNReal.ofReal p) (hA i.val).1.nullMeasurableSet (c i.val)
        (.inr (hA i.val).2.ne)).ae_eq
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A i.val <;> simp [hx])
    have hb : MemLp ((B i.val).indicator (1 : β → 𝕜)) (ENNReal.ofReal q) ν :=
      memLp_indicator_const (ENNReal.ofReal q) (hB i.val).1.nullMeasurableSet 1
        (.inr (hB i.val).2.ne)
    have heq : hilleTamarkinCLM (K_rect i.val) (hK_rect i.val i.property) =
        rankOneKernelCLM ha hb := by
      refine (hilleTamarkinCLM_congr_ae _ (isHilleTamarkinKernel_mul hpq ha hb)
        (.of_forall fun z ↦ by simp [K_rect, uncurry, mul_assoc])).trans ?_
      exact hilleTamarkinCLM_mul hpq ha hb
    change IsCompactOperator (hilleTamarkinCLM (K_rect i.val) (hK_rect i.val i.property))
    rw [heq]
    exact isCompactOperator_rankOneKernelCLM ha hb
  refine ⟨hilleTamarkinCLM S hS, hS_comp, ?_⟩
  rw [dist_eq_norm]
  exact (norm_hilleTamarkinCLM_sub_le hK hS).trans_lt hlt

end MainCompact

section RegularBridge

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]

/-- On `Lp 𝕜 (ENNReal.ofReal p) μ`, `regularKernelCLM` and `hilleTamarkinCLM` coincide for any
kernel satisfying both `IsHilleTamarkinKernel` and `IsRegularKernelLp`. -/
theorem regularKernelCLM_eq_hilleTamarkinCLM [SFinite μ] {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {K : Ω → Ω → 𝕜} (hK : IsHilleTamarkinKernel μ μ p q K)
    (hreg : IsRegularKernelLp μ (ENNReal.ofReal p) K) :
    regularKernelCLM K (ENNReal.ofReal p) hreg = hilleTamarkinCLM K hK :=
  ContinuousLinearMap.ext fun u ↦
    (regularKernelCLM_eq_iff hreg).2 (coeFn_hilleTamarkinCLM hK u).symm

/-- Any Krasnosel'skii regular integral operator `regularKernelCLM K (ENNReal.ofReal p) hreg`
whose kernel is Hille–Tamarkin (`1 < p < ∞`) on a `σ`-finite measure space is compact. -/
theorem isCompactOperator_regularKernelCLM_of_isHilleTamarkinKernel [SigmaFinite μ] {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {K : Ω → Ω → 𝕜} (hK : IsHilleTamarkinKernel μ μ p q K)
    (hreg : IsRegularKernelLp μ (ENNReal.ofReal p) K) :
    IsCompactOperator (regularKernelCLM K (ENNReal.ofReal p) hreg) := by
  rw [regularKernelCLM_eq_hilleTamarkinCLM hK hreg]
  exact isCompactOperator_hilleTamarkinCLM hK

/-- `ℝ≥0∞`-exponent version of `isCompactOperator_regularKernelCLM_of_isHilleTamarkinKernel`:
if `p ≠ ∞` and `K` is Hille–Tamarkin with exponents `(p.toReal, q)`, then
`regularKernelCLM K p hreg` is compact on `Lp 𝕜 p μ`. -/
theorem isCompactOperator_regularKernelCLM_of_toReal [SigmaFinite μ] {p : ℝ≥0∞} {q : ℝ}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) {K : Ω → Ω → 𝕜} (hK : IsHilleTamarkinKernel μ μ p.toReal q K)
    (hreg : IsRegularKernelLp μ p K) :
    IsCompactOperator (regularKernelCLM K p hreg) := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ p = ENNReal.ofReal r :=
    ⟨p.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hptop).symm⟩
  rw [ENNReal.toReal_ofReal hr0] at hK
  exact isCompactOperator_regularKernelCLM_of_isHilleTamarkinKernel hK hreg

end RegularBridge

/-! ### Section 4: `L²` Hilbert–Schmidt specialization and Hermitian self-adjointness -/

section HilbertSchmidt

variable {α β Ω E 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
  {μ : Measure α} {ν : Measure β}

/-- **Hilbert–Schmidt equivalence (`p = q = 2`)**: by Tonelli's theorem, a kernel
`K : α → β → E` satisfies `MemLp (Function.uncurry K) 2 (μ.prod ν)` if and only if
`IsHilleTamarkinKernel μ ν 2 2 K`. -/
theorem isHilleTamarkinKernel_two_iff_memLp [NormedAddCommGroup E] [SFinite ν]
    {K : α → β → E} :
    MemLp (uncurry K) 2 (μ.prod ν) ↔ IsHilleTamarkinKernel μ ν 2 2 K := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [isHilleTamarkinKernel_iff, memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine ⟨fun hlt ↦ ?_, fun ⟨_, hm, hlt⟩ ↦ ?_⟩
  · have hm : AEStronglyMeasurable (uncurry K) (μ.prod ν) :=
      aestronglyMeasurable_of_eLpNorm_ne_top hlt.ne
    refine ⟨hpq, hm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm, h2_eq] at hlt
    have hlt' := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt
    rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℝ))] at hlt'
    simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hlt'
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm, h2_eq]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℝ))]
    simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hlt.ne

/-- Every `L²(μ.prod μ)` Hilbert–Schmidt kernel is Krasnosel'skii regular on `L²(μ)`. -/
theorem isRegularKernelLp_two_of_memLp [NormedAddCommGroup E] {μ : Measure Ω} [SFinite μ]
    {K : Ω → Ω → E} (hK : MemLp (uncurry K) 2 (μ.prod μ)) :
    IsRegularKernelLp μ 2 K := by
  simpa only [ENNReal.ofReal_ofNat] using
    isRegularKernelLp_of_hilleTamarkin (isHilleTamarkinKernel_two_iff_memLp.1 hK)

/-- Every `L²(μ.prod μ)` Hilbert–Schmidt kernel on a `σ`-finite space induces a compact
operator `regularKernelCLM K 2 hreg : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ`. -/
theorem isCompactOperator_regularKernelCLM_two [RCLike 𝕜] {μ : Measure Ω} [SigmaFinite μ]
    {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hreg : IsRegularKernelLp μ 2 K) :
    IsCompactOperator (regularKernelCLM K 2 hreg) :=
  isCompactOperator_regularKernelCLM_of_toReal (p := 2) ENNReal.ofNat_ne_top
    (by simpa only [ENNReal.toReal_ofNat] using isHilleTamarkinKernel_two_iff_memLp.1 hK) hreg

/-- **Self-adjointness of Hermitian `L²` kernel operators (a.e. form)**: if `K ∈ L²(μ.prod μ)`
satisfies `star (K y x) = K x y` `(μ.prod μ)`-a.e., then `regularKernelCLM K 2 hreg` is
self-adjoint on the Hilbert space `Lp 𝕜 2 μ`. -/
theorem isSelfAdjoint_regularKernelCLM_two_ae [RCLike 𝕜] {μ : Measure Ω} [SFinite μ]
    {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hreg : IsRegularKernelLp μ 2 K)
    (hSymm : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), star (K z.2 z.1) = K z.1 z.2) :
    IsSelfAdjoint (regularKernelCLM K 2 hreg) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let T := regularKernelCLM K 2 hreg
  change ⟪T u, v⟫_𝕜 = ⟪u, T v⟫_𝕜
  have hLHS : ⟪T u, v⟫_𝕜 = ∫ x, (∫ y, conj (K x y) * conj (u y) ∂μ) * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_regularKernelCLM hreg u] with x hx
    rw [RCLike.inner_apply', hx, ← integral_conj]
    simp_rw [map_mul]
  have hRHS : ⟪u, T v⟫_𝕜 = ∫ y, conj (u y) * ∫ x, K y x * v x ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_regularKernelCLM hreg v] with y hy
    rw [RCLike.inner_apply', hy]
  have hF_meas : AEStronglyMeasurable
      (uncurry fun x y ↦ (conj (K x y) * conj (u y)) * v x) (μ.prod μ) :=
    ((RCLike.conjCLE.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable).mul
      (AEStronglyMeasurable.comp_snd
        (RCLike.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)))).mul
      (AEStronglyMeasurable.comp_fst (Lp.aestronglyMeasurable v))
  have hF_int : Integrable (uncurry fun x y ↦ (conj (K x y) * conj (u y)) * v x) (μ.prod μ) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hK_lt : ∫⁻ z, ‖uncurry K z‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) < ∞ := by
      have h := hK.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hK.aestronglyMeasurable, h2_eq] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
    have hv_lt : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
      have h := (Lp.memLp v).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable v), h2_eq] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
    have hu_lt : ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
      have h := (Lp.memLp u).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u), h2_eq] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
    have h_enorm : (fun z : Ω × Ω ↦ ‖uncurry (fun x y ↦ (conj (K x y) * conj (u y)) * v x) z‖ₑ) =
        fun z ↦ ‖uncurry K z‖ₑ * (‖v z.1‖ₑ * ‖u z.2‖ₑ) := funext fun z ↦ by
      simp only [eNorm_mul, RCLike.eNorm_conj, uncurry]
      ring
    rw [h_enorm]
    have hvu_meas : AEMeasurable (fun z : Ω × Ω ↦ ‖v z.1‖ₑ * ‖u z.2‖ₑ) (μ.prod μ) :=
      (Lp.aestronglyMeasurable v).eNorm.comp_fst.mul (Lp.aestronglyMeasurable u).eNorm.comp_snd
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) hpq
      hK.aestronglyMeasurable.eNorm hvu_meas).trans_lt ?_
    have hvu_lt : ∫⁻ z : Ω × Ω, (‖v z.1‖ₑ * ‖u z.2‖ₑ) ^ (2 : ℝ) ∂(μ.prod μ) < ∞ := by
      have heq : (fun z : Ω × Ω ↦ (‖v z.1‖ₑ * ‖u z.2‖ₑ) ^ (2 : ℝ)) =
          fun z ↦ ‖v z.1‖ₑ ^ (2 : ℝ) * ‖u z.2‖ₑ ^ (2 : ℝ) := funext fun z ↦
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      rw [heq, lintegral_prod_mul ((Lp.aestronglyMeasurable v).eNorm.pow_const _)
        ((Lp.aestronglyMeasurable u).eNorm.pow_const _)]
      exact ENNReal.mul_lt_top hv_lt hu_lt
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvu_lt.ne)
  have hSymm_swap : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), conj (K z.1 z.2) = K z.2 z.1 := by
    have hsw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hSymm
    exact hsw.mono fun z hz ↦ by simpa [RCLike.star_def] using hz
  rw [hLHS, hRHS]
  calc ∫ x, (∫ y, conj (K x y) * conj (u y) ∂μ) * v x ∂μ
      = ∫ x, ∫ y, (conj (K x y) * conj (u y)) * v x ∂μ ∂μ := by
        simp_rw [integral_mul_const]
    _ = ∫ y, ∫ x, (conj (K x y) * conj (u y)) * v x ∂μ ∂μ := integral_integral_swap hF_int
    _ = ∫ y, conj (u y) * ∫ x, K y x * v x ∂μ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hSymm_swap)] with y hy
        rw [← integral_const_mul]
        refine integral_congr_ae (hy.mono fun x hx ↦ ?_)
        simp only [Prod.fst_swap, Prod.snd_swap] at hx
        dsimp only
        rw [hx]
        ring

/-- **Self-adjointness of Hermitian `L²` kernel operators (pointwise form)**: if `K ∈ L²(μ.prod μ)`
satisfies `star (K y x) = K x y` everywhere (in particular `K y x = K x y` for real kernels), then
`regularKernelCLM K 2 hreg` is self-adjoint on `Lp 𝕜 2 μ`. -/
theorem isSelfAdjoint_regularKernelCLM_two [RCLike 𝕜] {μ : Measure Ω} [SFinite μ]
    {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hreg : IsRegularKernelLp μ 2 K) (hSymm : ∀ x y, star (K y x) = K x y) :
    IsSelfAdjoint (regularKernelCLM K 2 hreg) :=
  isSelfAdjoint_regularKernelCLM_two_ae hK hreg (.of_forall fun z ↦ hSymm z.1 z.2)

end HilbertSchmidt

/-! ### Section 5: Nontrivial positive and negative witnesses on `(ℝ, volume)` -/

section Witnesses

private def unitIccKernel (t s : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t * (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s

private theorem unitIccKernel_memLp :
    MemLp (uncurry unitIccKernel) 2 ((volume : Measure ℝ).prod volume) :=
  isHilleTamarkinKernel_two_iff_memLp.2 isHilleTamarkinKernel_indicator_unitIcc

/-- Positive `[Nontrivial]` witness: the integral operator with kernel `1_{[0, 1] × [0, 1]}` is
compact on `L²(ℝ, volume)`. -/
theorem isCompactOperator_hilleTamarkinCLM_indicator_unitIcc :
    have : Fact (1 ≤ ENNReal.ofReal 2) := isHilleTamarkinKernel_indicator_unitIcc.fact_one_le_ofReal
    IsCompactOperator (hilleTamarkinCLM (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      isHilleTamarkinKernel_indicator_unitIcc) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := isHilleTamarkinKernel_indicator_unitIcc.fact_one_le_ofReal
  exact isCompactOperator_hilleTamarkinCLM isHilleTamarkinKernel_indicator_unitIcc

/-- Positive `[Nontrivial]` witness: `regularKernelCLM` for `1_{[0, 1] × [0, 1]}` is compact on
`Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem isCompactOperator_regularKernelCLM_indicator_unitIcc :
    IsCompactOperator (regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two)) :=
  isCompactOperator_regularKernelCLM_two unitIccKernel_memLp
    (isRegularKernelLp_indicator_unitIcc one_le_two)

/-- Positive `[Nontrivial]` witness: `regularKernelCLM` for `1_{[0, 1] × [0, 1]}` is self-adjoint
on `Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_regularKernelCLM_indicator_unitIcc :
    IsSelfAdjoint (regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two)) :=
  isSelfAdjoint_regularKernelCLM_two unitIccKernel_memLp
    (isRegularKernelLp_indicator_unitIcc one_le_two)
    (fun _ _ ↦ by simp [unitIccKernel, mul_comm])

/-- Positive `[Nontrivial]` witness: `regularKernelCLM` for `1_{[0, 1] × [0, 1]}` is nonzero on
`Lp ℝ 2 (volume : Measure ℝ)` (it fixes `1_{[0, 1]}`). -/
theorem regularKernelCLM_indicator_unitIcc_ne_zero :
    regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two) ≠ 0 := by
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (by simp) (1 : ℝ)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := by
      simp [u, norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hfix : regularKernelCLM (μ := (volume : Measure ℝ))
      (fun t s ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t *
        (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s)
      2 (isRegularKernelLp_indicator_unitIcc one_le_two) u = u := by
    rw [regularKernelCLM_eq_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))) (hμs := by simp)
      (c := (1 : ℝ))] with t ht
    rw [ht]
    by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hint : (fun s : ℝ ↦
          ((1 : ℝ) * (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) * u s) =ᵐ[volume]
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
          (hs := (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))) (hμs := by simp)
          (c := (1 : ℝ))] with s hs
        rw [hs]
        by_cases hs' : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs']
      rw [integral_congr_ae hint, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one, Real.volume_real_Icc]
      simp [hmem]
    · simp [hmem]
  intro h0
  apply hu_ne
  rw [← hfix, h0, zero_apply]

/-- Negative `[Nontrivial]` witness: the identity operator on `Lp ℝ 2 (volume : Measure ℝ)` is not
compact (infinite-dimensionality witnessed by `{1_{[n, n + 1)} : n ∈ ℕ}`). -/
theorem not_isCompactOperator_id_lp_two_volume :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) := by
  intro hid
  have hfd : FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
    isCompactOperator_id_iff_finiteDimensional.1 hid
  let f : ℕ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun n ↦ indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (Set.Ico (n : ℝ) (n + 1)))
      (by simp [Real.volume_Ico]) (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s g hsum k hk
    have hinner : ⟪f k, ∑ i ∈ s, g i • f i⟫_ℝ = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum] at hinner
    have hdiag : ∀ i ∈ s, ⟪f k, g i • f i⟫_ℝ = if i = k then g k else 0 := fun i _ ↦ by
      rw [inner_smul_right, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (measurableSet_Ico : MeasurableSet (Set.Ico (k : ℝ) (k + 1)))
        (measurableSet_Ico : MeasurableSet (Set.Ico (i : ℝ) (i + 1)))
        (hμs := by simp) (hμt := by simp)]
      by_cases hik : i = k
      · subst hik
        simp
      · have hdisj : Set.Ico (k : ℝ) (k + 1) ∩ Set.Ico (i : ℝ) (i + 1) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and,
            not_lt]
          intro hk1 hk2
          rcases Nat.lt_or_gt_of_ne hik with h | h
          · have : (i + 1 : ℝ) ≤ k := by exact_mod_cast h
            linarith
          · have : (k + 1 : ℝ) ≤ i := by exact_mod_cast h
            linarith
        simp [hdisj, hik]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq'] at hinner
    simpa [hk] using hinner
  let N := Module.finrank ℝ (Lp ℝ 2 (volume : Measure ℝ)) + 1
  have hcard := (hli.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Negative `[Nontrivial]` witness: no Hille–Tamarkin kernel on `(ℝ, volume)` for `p = q = 2`
induces the identity operator on `L²(ℝ, volume)`. -/
theorem not_exists_hilleTamarkinKernel_eq_id_volume :
    ¬ ∃ (K : ℝ → ℝ → ℝ)
      (hK : IsHilleTamarkinKernel (volume : Measure ℝ) (volume : Measure ℝ) 2 2 K),
      have : Fact (1 ≤ ENNReal.ofReal 2) := hK.fact_one_le_ofReal
      hilleTamarkinCLM K hK =
        ContinuousLinearMap.id ℝ (Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ)) := by
  rintro ⟨K, hK, hEq⟩
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := hK.fact_one_le_ofReal
  have hcomp := isCompactOperator_hilleTamarkinCLM hK
  rw [hEq] at hcomp
  have hfd : FiniteDimensional ℝ (Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ)) :=
    isCompactOperator_id_iff_finiteDimensional.1 hcomp
  have heq2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfd2 : FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by rwa [← heq2]
  exact not_isCompactOperator_id_lp_two_volume
    (isCompactOperator_id_iff_finiteDimensional.2 hfd2)

end Witnesses

end MeasureTheory
