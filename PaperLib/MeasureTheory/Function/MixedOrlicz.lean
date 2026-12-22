module

public import PaperLib.MeasureTheory.Function.MixedLp
public import PaperLib.MeasureTheory.Function.OrliczMinkowski

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Mixed-Norm Orlicz Spaces and Product-versus-Iterated Luxemburg Inequalities

Given measure spaces `(α, μ)` and `(β, ν)`, profiles `Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞`, and `F : α × β → E`
into a seminormed additive group, `MeasureTheory.eMixedOrliczNorm Φ₁ Φ₂ F μ ν` applies
`eLuxemburgNorm Φ₁ · μ` in the first variable and `eLuxemburgNormENN Φ₂ · ν` in the second
variable. Its swapped-order counterpart `MeasureTheory.eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν` takes the
`Φ₂`-Luxemburg seminorm in the second variable first and the `Φ₁`-Luxemburg seminorm in the first
variable second, matching the spaces `L^{\widehat{\Phi_1, \Phi_2}}` from product-space Poincaré
inequalities.

For submultiplicative Young functions `Φ`, the isotropic Luxemburg seminorm on `μ.prod ν` is
bounded above by both iterated mixed Orlicz norms, yielding sharp two-sided bounds for functions of
a single variable via `youngInvENN Φ`.

## Main declarations

* `MeasureTheory.eMixedOrliczNorm`, `MeasureTheory.mixedOrliczNorm`,
  `MeasureTheory.MemMixedOrlicz`, `MeasureTheory.eMixedOrliczNormSwap`,
  `MeasureTheory.mixedOrliczNormSwap`, `MeasureTheory.MemMixedOrliczSwap`.
* `MeasureTheory.eMixedOrliczNorm_zero`, `MeasureTheory.mixedOrliczNorm_zero`,
  `MeasureTheory.eMixedOrliczNorm_neg`, `MeasureTheory.eMixedOrliczNorm_measure_zero_left`,
  `MeasureTheory.eMixedOrliczNorm_measure_zero_right`, `MeasureTheory.eMixedOrliczNorm_congr_ae`,
  `MeasureTheory.eMixedOrliczNorm_mono_ae`, `MeasureTheory.eMixedOrliczNorm_const_smul`,
  `MeasureTheory.eMixedOrliczNorm_add_le`, `MeasureTheory.mixedOrliczNorm_add_le`,
  `MeasureTheory.mixedOrliczSubmodule`, `MeasureTheory.mixedOrliczSwapSubmodule`.
* `MeasureTheory.eMixedOrliczNorm_powerYoung_left`,
  `MeasureTheory.eMixedOrliczNorm_powerYoung_right`,
  `MeasureTheory.eMixedOrliczNorm_powerYoung_both`,
  `MeasureTheory.eMixedOrliczNormSwap_powerYoung_both`,
  `MeasureTheory.eMixedOrliczNorm_prod_smul`.
* `MeasureTheory.eLuxemburgNorm_prod_le_eMixedOrliczNorm`,
  `MeasureTheory.eLuxemburgNorm_prod_le_eMixedOrliczNormSwap`,
  `MeasureTheory.luxemburgNorm_prod_le_mixedOrliczNorm`.
* `MeasureTheory.youngInvENN_mul_eLuxemburgNorm_le_prod_snd`,
  `MeasureTheory.eLuxemburgNorm_prod_snd_le_inv_youngInvENN_mul`,
  `MeasureTheory.youngInvENN_mul_eLuxemburgNorm_le_prod_fst`,
  `MeasureTheory.eLuxemburgNorm_prod_fst_le_inv_youngInvENN_mul`,
  `MeasureTheory.eLuxemburgNorm_prod_snd_powerYoung`,
  `MeasureTheory.eLuxemburgNorm_prod_fst_powerYoung`.
* `MeasureTheory.quadPlusLinearYoung`,
  `MeasureTheory.eMixedOrliczNorm_powerYoung_two_Icc_two_one`,
  `MeasureTheory.eLuxemburgNorm_prod_snd_Icc_two_one`,
  `MeasureTheory.eLuxemburgNorm_quadPlusLinearYoung_prod_lt_eMixedOrliczNorm`,
  `MeasureTheory.eMixedOrliczNorm_lt_swap_indicator_Icc`.

## References

* Lucas Yong, *Weighted Orlicz-Poincaré inequalities in product spaces*, arXiv:2409.19102 (2025)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Defs

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [SeminormedAddCommGroup E]

/-- The **mixed Orlicz extended seminorm** `‖F‖_{Φ₁, Φ₂; μ × ν} : ℝ≥0∞` of `F : α × β → E`,
taking the `Φ₁`-Luxemburg seminorm in `μ` first and the extended `Φ₂`-Luxemburg seminorm in `ν`
second. -/
def eMixedOrliczNorm (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : ℝ≥0∞ :=
  eLuxemburgNormENN Φ₂ (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ) ν

/-- Definitional unfolding of `MeasureTheory.eMixedOrliczNorm`. -/
theorem eMixedOrliczNorm_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : eMixedOrliczNorm Φ₁ Φ₂ F μ ν =
      eLuxemburgNormENN Φ₂ (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ) ν := (rfl)

/-- The **real-valued mixed Orlicz seminorm** `(eMixedOrliczNorm Φ₁ Φ₂ F μ ν).toReal`. -/
def mixedOrliczNorm (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : ℝ :=
  (eMixedOrliczNorm Φ₁ Φ₂ F μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.mixedOrliczNorm`. -/
theorem mixedOrliczNorm_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    mixedOrliczNorm Φ₁ Φ₂ F μ ν = (eMixedOrliczNorm Φ₁ Φ₂ F μ ν).toReal := (rfl)

/-- Nonnegativity of `MeasureTheory.mixedOrliczNorm`. -/
@[simp] theorem mixedOrliczNorm_nonneg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : 0 ≤ mixedOrliczNorm Φ₁ Φ₂ F μ ν :=
  ENNReal.toReal_nonneg

/-- Membership in the **mixed Orlicz space** `L^{Φ₁, Φ₂}(μ × ν)`. -/
def MemMixedOrlicz (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : Prop :=
  AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNorm Φ₁ Φ₂ F μ ν < ∞

/-- Definitional unfolding of `MeasureTheory.MemMixedOrlicz`. -/
theorem memMixedOrlicz_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : MemMixedOrlicz Φ₁ Φ₂ F μ ν ↔
      AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNorm Φ₁ Φ₂ F μ ν < ∞ := Iff.rfl

/-- Simp/grind characterization of `MeasureTheory.MemMixedOrlicz`. -/
@[simp, grind =] theorem memMixedOrlicz_iff {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} : MemMixedOrlicz Φ₁ Φ₂ F μ ν ↔
      AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNorm Φ₁ Φ₂ F μ ν < ∞ := Iff.rfl

theorem MemMixedOrlicz.aestronglyMeasurable {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) :
    AEStronglyMeasurable F (μ.prod ν) := hF.1

theorem MemMixedOrlicz.eMixedOrliczNorm_lt_top {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) :
    eMixedOrliczNorm Φ₁ Φ₂ F μ ν < ∞ := hF.2

theorem MemMixedOrlicz.eMixedOrliczNorm_ne_top {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) :
    eMixedOrliczNorm Φ₁ Φ₂ F μ ν ≠ ∞ := hF.2.ne

/-- Conversion from `mixedOrliczNorm` back to `eMixedOrliczNorm` for `MemMixedOrlicz`. -/
theorem ofReal_mixedOrliczNorm {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) :
    ENNReal.ofReal (mixedOrliczNorm Φ₁ Φ₂ F μ ν) = eMixedOrliczNorm Φ₁ Φ₂ F μ ν :=
  ENNReal.ofReal_toReal hF.eMixedOrliczNorm_ne_top

/-- The **swapped-order mixed Orlicz extended seminorm** `‖F‖_{\widehat{Φ₁, Φ₂}; μ × ν} : ℝ≥0∞`,
taking the `Φ₂`-Luxemburg seminorm in `ν` first and `Φ₁` in `μ` second. -/
def eMixedOrliczNormSwap (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : ℝ≥0∞ :=
  eMixedOrliczNorm Φ₂ Φ₁ (F ∘ Prod.swap) ν μ

/-- Definitional unfolding of `MeasureTheory.eMixedOrliczNormSwap`. -/
theorem eMixedOrliczNormSwap_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν = eMixedOrliczNorm Φ₂ Φ₁ (F ∘ Prod.swap) ν μ := (rfl)

/-- Iterated section representation of `MeasureTheory.eMixedOrliczNormSwap`. -/
theorem eMixedOrliczNormSwap_eq (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν =
      eLuxemburgNormENN Φ₁ (fun x ↦ eLuxemburgNorm Φ₂ (fun y ↦ F (x, y)) ν) μ := (rfl)

/-- The **real-valued swapped-order mixed Orlicz seminorm**. -/
def mixedOrliczNormSwap (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : ℝ :=
  (eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.mixedOrliczNormSwap`. -/
theorem mixedOrliczNormSwap_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    mixedOrliczNormSwap Φ₁ Φ₂ F μ ν = (eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν).toReal := (rfl)

/-- Identification of `mixedOrliczNormSwap` with `mixedOrliczNorm` on `F ∘ Prod.swap`. -/
theorem mixedOrliczNormSwap_eq (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    mixedOrliczNormSwap Φ₁ Φ₂ F μ ν = mixedOrliczNorm Φ₂ Φ₁ (F ∘ Prod.swap) ν μ := (rfl)

/-- Nonnegativity of `MeasureTheory.mixedOrliczNormSwap`. -/
@[simp] theorem mixedOrliczNormSwap_nonneg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : 0 ≤ mixedOrliczNormSwap Φ₁ Φ₂ F μ ν :=
  ENNReal.toReal_nonneg

/-- Membership in the **swapped-order mixed Orlicz space** `L^{\widehat{Φ₁, Φ₂}}(μ × ν)`. -/
def MemMixedOrliczSwap (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : Prop :=
  AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν < ∞

/-- Definitional unfolding of `MeasureTheory.MemMixedOrliczSwap`. -/
theorem memMixedOrliczSwap_def (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν ↔
      AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν < ∞ := Iff.rfl

/-- Simp/grind characterization of `MeasureTheory.MemMixedOrliczSwap`. -/
@[simp, grind =] theorem memMixedOrliczSwap_iff {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν ↔
      AEStronglyMeasurable F (μ.prod ν) ∧ eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν < ∞ := Iff.rfl

theorem MemMixedOrliczSwap.aestronglyMeasurable {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) :
    AEStronglyMeasurable F (μ.prod ν) := hF.1

theorem MemMixedOrliczSwap.eMixedOrliczNormSwap_lt_top {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν < ∞ := hF.2

theorem MemMixedOrliczSwap.eMixedOrliczNormSwap_ne_top {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν ≠ ∞ := hF.2.ne

/-- Conversion from `mixedOrliczNormSwap` back to `eMixedOrliczNormSwap` for
`MemMixedOrliczSwap`. -/
theorem ofReal_mixedOrliczNormSwap {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    {μ : Measure α} {ν : Measure β} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) :
    ENNReal.ofReal (mixedOrliczNormSwap Φ₁ Φ₂ F μ ν) = eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν :=
  ENNReal.ofReal_toReal hF.eMixedOrliczNormSwap_ne_top

/-- Equivalence between `MemMixedOrliczSwap` and `MemMixedOrlicz` on `F ∘ Prod.swap`. -/
theorem memMixedOrliczSwap_iff_memMixedOrlicz {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E} :
    MemMixedOrliczSwap Φ₁ Φ₂ F μ ν ↔ MemMixedOrlicz Φ₂ Φ₁ (F ∘ Prod.swap) ν μ := by
  refine ⟨fun ⟨hF, hlt⟩ ↦ ⟨hF.prod_swap, hlt⟩, fun ⟨hF, hlt⟩ ↦ ⟨?_, hlt⟩⟩
  simpa [Function.comp_def] using hF.prod_swap

end Defs

section BasicProps

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [SeminormedAddCommGroup E]
  {μ : Measure α} {ν : Measure β}

/-- The mixed Orlicz extended seminorm of `0` vanishes when `Φ₁ 0 = 0` and `Φ₂ 0 = 0`. -/
@[simp, grind =] theorem eMixedOrliczNorm_zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Φ₁ 0 = 0)
    (hΦ₂ : Φ₂ 0 = 0) (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNorm Φ₁ Φ₂ (0 : α × β → E) μ ν = 0 := by
  rw [eMixedOrliczNorm_def]
  have h0 : (fun y : β ↦ eLuxemburgNorm Φ₁ (fun x : α ↦ (0 : α × β → E) (x, y)) μ) = 0 := by
    ext y; exact eLuxemburgNorm_zero_of_map_zero hΦ₁ μ
  rw [h0, eLuxemburgNormENN_zero hΦ₂ ν]

/-- The real-valued mixed Orlicz seminorm of `0` vanishes when `Φ₁ 0 = 0` and `Φ₂ 0 = 0`. -/
@[simp, grind =] theorem mixedOrliczNorm_zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Φ₁ 0 = 0)
    (hΦ₂ : Φ₂ 0 = 0) (μ : Measure α) (ν : Measure β) :
    mixedOrliczNorm Φ₁ Φ₂ (0 : α × β → E) μ ν = 0 := by
  simp [mixedOrliczNorm_def, eMixedOrliczNorm_zero hΦ₁ hΦ₂]

/-- The swapped-order mixed Orlicz extended seminorm of `0` vanishes when `Φ₁ 0 = 0`, `Φ₂ 0 = 0`.
-/
@[simp, grind =] theorem eMixedOrliczNormSwap_zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Φ₁ 0 = 0)
    (hΦ₂ : Φ₂ 0 = 0) (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNormSwap Φ₁ Φ₂ (0 : α × β → E) μ ν = 0 := by
  simpa [eMixedOrliczNormSwap_def] using eMixedOrliczNorm_zero hΦ₂ hΦ₁ ν μ

/-- The real-valued swapped-order mixed Orlicz seminorm of `0` vanishes when `Φ₁ 0 = 0`,
`Φ₂ 0 = 0`. -/
@[simp, grind =] theorem mixedOrliczNormSwap_zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Φ₁ 0 = 0)
    (hΦ₂ : Φ₂ 0 = 0) (μ : Measure α) (ν : Measure β) :
    mixedOrliczNormSwap Φ₁ Φ₂ (0 : α × β → E) μ ν = 0 := by
  simp [mixedOrliczNormSwap_def, eMixedOrliczNormSwap_zero hΦ₁ hΦ₂]

/-- When `μ = 0`, `eMixedOrliczNorm` vanishes provided `Φ₂ 0 = 0`. -/
@[simp] theorem eMixedOrliczNorm_measure_zero_left {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₂ : Φ₂ 0 = 0)
    (F : α × β → E) (ν : Measure β) : eMixedOrliczNorm Φ₁ Φ₂ F 0 ν = 0 := by
  rw [eMixedOrliczNorm_def]
  have h0 : (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) (0 : Measure α)) = 0 := by
    ext y; exact eLuxemburgNorm_zero_measure Φ₁ _
  rw [h0, eLuxemburgNormENN_zero hΦ₂ ν]

/-- When `ν = 0`, `eMixedOrliczNorm` vanishes unconditionally. -/
@[simp] theorem eMixedOrliczNorm_measure_zero_right (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    (F : α × β → E) (μ : Measure α) : eMixedOrliczNorm Φ₁ Φ₂ F μ 0 = 0 := by
  rw [eMixedOrliczNorm_def, eLuxemburgNormENN_zero_measure]

/-- When `μ = 0`, `eMixedOrliczNormSwap` vanishes unconditionally. -/
@[simp] theorem eMixedOrliczNormSwap_measure_zero_left (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    (F : α × β → E) (ν : Measure β) : eMixedOrliczNormSwap Φ₁ Φ₂ F 0 ν = 0 :=
  eMixedOrliczNorm_measure_zero_right Φ₂ Φ₁ (F ∘ Prod.swap) ν

/-- When `ν = 0`, `eMixedOrliczNormSwap` vanishes provided `Φ₁ 0 = 0`. -/
@[simp] theorem eMixedOrliczNormSwap_measure_zero_right {Φ₁ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Φ₁ 0 = 0)
    (Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E) (μ : Measure α) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ 0 = 0 :=
  eMixedOrliczNorm_measure_zero_left hΦ₁ (F ∘ Prod.swap) μ

/-- Negation invariance of `MeasureTheory.eMixedOrliczNorm`. -/
@[simp, grind =] theorem eMixedOrliczNorm_neg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNorm Φ₁ Φ₂ (-F) μ ν = eMixedOrliczNorm Φ₁ Φ₂ F μ ν := by
  rw [eMixedOrliczNorm_def, eMixedOrliczNorm_def]; congr 1; ext y
  exact eLuxemburgNorm_neg Φ₁ (fun x ↦ F (x, y)) μ

/-- Negation invariance of `MeasureTheory.mixedOrliczNorm`. -/
@[simp] theorem mixedOrliczNorm_neg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    mixedOrliczNorm Φ₁ Φ₂ (-F) μ ν = mixedOrliczNorm Φ₁ Φ₂ F μ ν := by
  simp [mixedOrliczNorm_def]

/-- Negation invariance of `MeasureTheory.eMixedOrliczNormSwap`. -/
@[simp, grind =] theorem eMixedOrliczNormSwap_neg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNormSwap Φ₁ Φ₂ (-F) μ ν = eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν :=
  eMixedOrliczNorm_neg Φ₂ Φ₁ (F ∘ Prod.swap) ν μ

/-- Negation invariance of `MeasureTheory.mixedOrliczNormSwap`. -/
@[simp] theorem mixedOrliczNormSwap_neg (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞) (F : α × β → E)
    (μ : Measure α) (ν : Measure β) :
    mixedOrliczNormSwap Φ₁ Φ₂ (-F) μ ν = mixedOrliczNormSwap Φ₁ Φ₂ F μ ν := by
  simp [mixedOrliczNormSwap_def]

/-- Almost-everywhere congruence invariance of `eMixedOrliczNorm` on s-finite products. -/
theorem eMixedOrliczNorm_congr_ae [SFinite μ] [SFinite ν] (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    {F G : α × β → E} (hFG : F =ᵐ[μ.prod ν] G) :
    eMixedOrliczNorm Φ₁ Φ₂ F μ ν = eMixedOrliczNorm Φ₁ Φ₂ G μ ν := by
  have hswap : (fun q : β × α ↦ F q.swap) =ᵐ[ν.prod μ] fun q : β × α ↦ G q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG
  rw [eMixedOrliczNorm_def, eMixedOrliczNorm_def]
  refine eLuxemburgNormENN_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  exact eLuxemburgNorm_congr_ae hy

/-- Almost-everywhere congruence invariance of `MeasureTheory.mixedOrliczNorm`. -/
theorem mixedOrliczNorm_congr_ae [SFinite μ] [SFinite ν] (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    {F G : α × β → E} (hFG : F =ᵐ[μ.prod ν] G) :
    mixedOrliczNorm Φ₁ Φ₂ F μ ν = mixedOrliczNorm Φ₁ Φ₂ G μ ν := by
  simp only [mixedOrliczNorm_def, eMixedOrliczNorm_congr_ae Φ₁ Φ₂ hFG]

/-- Almost-everywhere congruence invariance of `MeasureTheory.MemMixedOrlicz`. -/
theorem memMixedOrlicz_congr_ae [SFinite μ] [SFinite ν] (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    {F G : α × β → E} (hFG : F =ᵐ[μ.prod ν] G) :
    MemMixedOrlicz Φ₁ Φ₂ F μ ν ↔ MemMixedOrlicz Φ₁ Φ₂ G μ ν := by
  simp only [memMixedOrlicz_iff, aestronglyMeasurable_congr hFG,
    eMixedOrliczNorm_congr_ae Φ₁ Φ₂ hFG]

/-- Closure of `MemMixedOrlicz` under almost-everywhere equality. -/
theorem MemMixedOrlicz.congr_ae [SFinite μ] [SFinite ν] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞}
    {F G : α × β → E} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) (hFG : F =ᵐ[μ.prod ν] G) :
    MemMixedOrlicz Φ₁ Φ₂ G μ ν :=
  (memMixedOrlicz_congr_ae Φ₁ Φ₂ hFG).1 hF

/-- Almost-everywhere congruence invariance of `eMixedOrliczNormSwap` on s-finite products. -/
theorem eMixedOrliczNormSwap_congr_ae [SFinite μ] [SFinite ν] (Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞)
    {F G : α × β → E} (hFG : F =ᵐ[μ.prod ν] G) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν = eMixedOrliczNormSwap Φ₁ Φ₂ G μ ν :=
  eMixedOrliczNorm_congr_ae Φ₂ Φ₁ (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG)

/-- Closure of `MemMixedOrliczSwap` under almost-everywhere equality. -/
theorem MemMixedOrliczSwap.congr_ae [SFinite μ] [SFinite ν] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞}
    {F G : α × β → E} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) (hFG : F =ᵐ[μ.prod ν] G) :
    MemMixedOrliczSwap Φ₁ Φ₂ G μ ν :=
  ⟨hF.1.congr hFG, (eMixedOrliczNormSwap_congr_ae Φ₁ Φ₂ hFG.symm).trans_lt hF.2⟩

/-- Almost-everywhere monotonicity of `eMixedOrliczNorm` on s-finite products for monotone `Φ₁`
and a Young function `Φ₂`. -/
theorem eMixedOrliczNorm_mono_ae [SFinite μ] [SFinite ν] {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : Monotone Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F : α × β → E₁} {G : α × β → E₂} (hFG : ∀ᵐ p ∂μ.prod ν, ‖F p‖ ≤ ‖G p‖) :
    eMixedOrliczNorm Φ₁ Φ₂ F μ ν ≤ eMixedOrliczNorm Φ₁ Φ₂ G μ ν := by
  have hswap : ∀ᵐ q ∂ν.prod μ, ‖F q.swap‖ ≤ ‖G q.swap‖ :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG
  rw [eMixedOrliczNorm_def, eMixedOrliczNorm_def]
  refine eLuxemburgNormENN_mono_ae hΦ₂ ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  exact eLuxemburgNorm_mono_ae hΦ₁ (hy.mono fun _ hx ↦ hx)

/-- Almost-everywhere monotonicity of `eMixedOrliczNormSwap` on s-finite products. -/
theorem eMixedOrliczNormSwap_mono_ae [SFinite μ] [SFinite ν] {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : Monotone Φ₂)
    {F : α × β → E₁} {G : α × β → E₂} (hFG : ∀ᵐ p ∂μ.prod ν, ‖F p‖ ≤ ‖G p‖) :
    eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν ≤ eMixedOrliczNormSwap Φ₁ Φ₂ G μ ν :=
  eMixedOrliczNorm_mono_ae hΦ₂ hΦ₁ (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG)

/-- Domination implies membership in `MemMixedOrlicz`. -/
theorem MemMixedOrlicz.of_le [SFinite μ] [SFinite ν] {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F : α × β → E₁} {G : α × β → E₂} (hG : MemMixedOrlicz Φ₁ Φ₂ G μ ν)
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hFG : ∀ᵐ p ∂μ.prod ν, ‖F p‖ ≤ ‖G p‖) :
    MemMixedOrlicz Φ₁ Φ₂ F μ ν :=
  ⟨hF, (eMixedOrliczNorm_mono_ae hΦ₁.monotone hΦ₂ hFG).trans_lt hG.2⟩

private lemma eLuxemburgNormENN_coe_mul_left {γ : Type*} [MeasurableSpace γ]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0) (r : ℝ≥0) (u : γ → ℝ≥0∞) (ρ : Measure γ) :
    eLuxemburgNormENN Φ (fun y ↦ (r : ℝ≥0∞) * u y) ρ =
      (r : ℝ≥0∞) * eLuxemburgNormENN Φ u ρ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa [Pi.zero_def] using eLuxemburgNormENN_zero hΦ0 ρ
  · have hr : 0 < r := pos_iff_ne_zero.2 hr0
    have hscale : ∀ (s : ℝ≥0) (hs : 0 < s) (v : γ → ℝ≥0∞),
        eLuxemburgNormENN Φ (fun y ↦ (s : ℝ≥0∞) * v y) ρ ≤
          (s : ℝ≥0∞) * eLuxemburgNormENN Φ v ρ := fun s hs v ↦ by
      rw [← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hs.ne') ENNReal.coe_ne_top,
        eLuxemburgNormENN_def, eLuxemburgNormENN_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      have hfn : ∀ y, (s : ℝ≥0∞) * v y / ((s * c : ℝ≥0) : ℝ≥0∞) = v y / (c : ℝ≥0∞) := fun y ↦ by
        rw [ENNReal.coe_mul, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 hs.ne')) (Or.inl ENNReal.coe_ne_top),
          div_eq_mul_inv]
        calc (s : ℝ≥0∞) * v y * ((s : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹)
            = ((s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹) * (v y * (c : ℝ≥0∞)⁻¹) := by ring
          _ = v y * (c : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hs.ne') ENNReal.coe_ne_top, one_mul]
      have hint' : ∫⁻ y, extendYoung Φ ((s : ℝ≥0∞) * v y / ((s * c : ℝ≥0) : ℝ≥0∞)) ∂ρ ≤ 1 := by
        simpa only [hfn] using hint
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (s * c) (mul_pos hs hc) (iInf_le _ hint')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hs.ne') ENNReal.coe_ne_top, one_mul])
    refine le_antisymm (hscale r hr u) ?_
    have hback : (fun y ↦ (r⁻¹ : ℝ≥0) * ((r : ℝ≥0∞) * u y)) = u := by
      ext y; rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hr.ne', ENNReal.coe_one, one_mul]
    have hle := mul_le_mul_of_nonneg_left
      (hscale r⁻¹ (inv_pos.2 hr) (fun y ↦ (r : ℝ≥0∞) * u y)) (zero_le (a := (r : ℝ≥0∞)))
    rw [hback, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hr.ne', ENNReal.coe_one, one_mul]
      at hle
    exact hle

/-- **Scalar homogeneity of `eMixedOrliczNorm`** for profiles `Φ₁, Φ₂` vanishing at `0`. -/
theorem eMixedOrliczNorm_const_smul_of_map_zero {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁0 : Φ₁ 0 = 0) (hΦ₂0 : Φ₂ 0 = 0)
    (k : 𝕜) (F : α × β → E) (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNorm Φ₁ Φ₂ (k • F) μ ν = ‖k‖ₑ * eMixedOrliczNorm Φ₁ Φ₂ F μ ν := by
  rw [eMixedOrliczNorm_def, eMixedOrliczNorm_def]
  have hsec : (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ (k • F) (x, y)) μ) =
      fun y ↦ ((‖k‖₊ : ℝ≥0) : ℝ≥0∞) * eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ := by
    ext y
    rw [show (fun x ↦ (k • F) (x, y)) = k • fun x ↦ F (x, y) from rfl,
      eLuxemburgNorm_const_smul_of_map_zero hΦ₁0 k (fun x ↦ F (x, y)) μ, eNorm_eq_nnNorm]
  rw [hsec, eNorm_eq_nnNorm]
  exact eLuxemburgNormENN_coe_mul_left hΦ₂0 ‖k‖₊ _ ν

/-- **Scalar homogeneity of `eMixedOrliczNorm`** for Young functions `Φ₁, Φ₂`. -/
theorem eMixedOrliczNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (k : 𝕜) (F : α × β → E) (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNorm Φ₁ Φ₂ (k • F) μ ν = ‖k‖ₑ * eMixedOrliczNorm Φ₁ Φ₂ F μ ν :=
  eMixedOrliczNorm_const_smul_of_map_zero hΦ₁.map_zero hΦ₂.map_zero k F μ ν

/-- **Scalar homogeneity of `mixedOrliczNorm`** for Young functions `Φ₁, Φ₂`. -/
theorem mixedOrliczNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (k : 𝕜) (F : α × β → E) (μ : Measure α) (ν : Measure β) :
    mixedOrliczNorm Φ₁ Φ₂ (k • F) μ ν = ‖k‖ * mixedOrliczNorm Φ₁ Φ₂ F μ ν := by
  simp only [mixedOrliczNorm_def, eMixedOrliczNorm_const_smul hΦ₁ hΦ₂,
    ENNReal.toReal_mul, toReal_eNorm]

/-- **Scalar homogeneity of `eMixedOrliczNormSwap`** for Young functions `Φ₁, Φ₂`. -/
theorem eMixedOrliczNormSwap_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (k : 𝕜) (F : α × β → E) (μ : Measure α) (ν : Measure β) :
    eMixedOrliczNormSwap Φ₁ Φ₂ (k • F) μ ν = ‖k‖ₑ * eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν :=
  eMixedOrliczNorm_const_smul hΦ₂ hΦ₁ k (F ∘ Prod.swap) ν μ

/-- **Triangle inequality for `eMixedOrliczNorm`** on s-finite product spaces. -/
theorem eMixedOrliczNorm_add_le [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν))
    (hG : AEStronglyMeasurable G (μ.prod ν)) : eMixedOrliczNorm Φ₁ Φ₂ (F + G) μ ν ≤
      eMixedOrliczNorm Φ₁ Φ₂ F μ ν + eMixedOrliczNorm Φ₁ Φ₂ G μ ν := by
  rw [eMixedOrliczNorm_def, eMixedOrliczNorm_def, eMixedOrliczNorm_def]
  have hsec_le : (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ (F + G) (x, y)) μ) ≤ᵐ[ν]
      (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ) +
        (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ G (x, y)) μ) := by
    filter_upwards [hF.prodMk_right, hG.prodMk_right] with y hFy hGy
    exact eLuxemburgNorm_add_le hΦ₁ hFy hGy
  exact (eLuxemburgNormENN_mono_ae hΦ₂ hsec_le).trans <| eLuxemburgNormENN_add_le hΦ₂
    (aemeasurable_eLuxemburgNorm_prod_left hΦ₁ hF) (aemeasurable_eLuxemburgNorm_prod_left hΦ₁ hG)

/-- **Triangle inequality for `eMixedOrliczNormSwap`** on s-finite product spaces. -/
theorem eMixedOrliczNormSwap_add_le [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν))
    (hG : AEStronglyMeasurable G (μ.prod ν)) : eMixedOrliczNormSwap Φ₁ Φ₂ (F + G) μ ν ≤
      eMixedOrliczNormSwap Φ₁ Φ₂ F μ ν + eMixedOrliczNormSwap Φ₁ Φ₂ G μ ν :=
  eMixedOrliczNorm_add_le hΦ₂ hΦ₁ hF.prod_swap hG.prod_swap

/-- The zero function belongs to `MemMixedOrlicz Φ₁ Φ₂ · μ ν` for Young functions `Φ₁, Φ₂`. -/
theorem MemMixedOrlicz.zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁)
    (hΦ₂ : IsYoungFunction Φ₂) (μ : Measure α) (ν : Measure β) :
    MemMixedOrlicz Φ₁ Φ₂ (0 : α × β → E) μ ν :=
  ⟨aestronglyMeasurable_zero, by simp [eMixedOrliczNorm_zero hΦ₁.map_zero hΦ₂.map_zero]⟩

/-- Closure of `MemMixedOrlicz` under negation. -/
theorem MemMixedOrlicz.neg {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) : MemMixedOrlicz Φ₁ Φ₂ (-F) μ ν :=
  ⟨hF.1.neg, by simpa using hF.2⟩

/-- Closure of `MemMixedOrlicz` under scalar multiplication. -/
theorem MemMixedOrlicz.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (k : 𝕜) {F : α × β → E} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) :
    MemMixedOrlicz Φ₁ Φ₂ (k • F) μ ν :=
  ⟨hF.1.const_smul k,
    (eMixedOrliczNorm_const_smul hΦ₁ hΦ₂ k F μ ν).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hF.2)⟩

/-- Closure of `MemMixedOrlicz` under addition on s-finite product spaces. -/
theorem MemMixedOrlicz.add [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) (hG : MemMixedOrlicz Φ₁ Φ₂ G μ ν) :
    MemMixedOrlicz Φ₁ Φ₂ (F + G) μ ν :=
  ⟨hF.1.add hG.1,
    (eMixedOrliczNorm_add_le hΦ₁ hΦ₂ hF.1 hG.1).trans_lt (ENNReal.add_lt_top.2 ⟨hF.2, hG.2⟩)⟩

/-- Closure of `MemMixedOrlicz` under subtraction on s-finite product spaces. -/
theorem MemMixedOrlicz.sub [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) (hG : MemMixedOrlicz Φ₁ Φ₂ G μ ν) :
    MemMixedOrlicz Φ₁ Φ₂ (F - G) μ ν := by
  simpa [sub_eq_add_neg] using hF.add hΦ₁ hΦ₂ hG.neg

/-- Real-valued triangle inequality for `mixedOrliczNorm`. -/
theorem mixedOrliczNorm_add_le [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrlicz Φ₁ Φ₂ F μ ν) (hG : MemMixedOrlicz Φ₁ Φ₂ G μ ν) :
    mixedOrliczNorm Φ₁ Φ₂ (F + G) μ ν ≤
      mixedOrliczNorm Φ₁ Φ₂ F μ ν + mixedOrliczNorm Φ₁ Φ₂ G μ ν := by
  rw [mixedOrliczNorm_def, mixedOrliczNorm_def, mixedOrliczNorm_def,
    ← ENNReal.toReal_add hF.eMixedOrliczNorm_ne_top hG.eMixedOrliczNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF.eMixedOrliczNorm_ne_top,
    hG.eMixedOrliczNorm_ne_top⟩) (eMixedOrliczNorm_add_le hΦ₁ hΦ₂ hF.1 hG.1)

/-- The zero function belongs to `MemMixedOrliczSwap Φ₁ Φ₂ · μ ν` for Young functions `Φ₁, Φ₂`.
-/
theorem MemMixedOrliczSwap.zero {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁)
    (hΦ₂ : IsYoungFunction Φ₂) (μ : Measure α) (ν : Measure β) :
    MemMixedOrliczSwap Φ₁ Φ₂ (0 : α × β → E) μ ν :=
  ⟨aestronglyMeasurable_zero, by simp [eMixedOrliczNormSwap_zero hΦ₁.map_zero hΦ₂.map_zero]⟩

/-- Closure of `MemMixedOrliczSwap` under negation. -/
theorem MemMixedOrliczSwap.neg {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} {F : α × β → E}
    (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) : MemMixedOrliczSwap Φ₁ Φ₂ (-F) μ ν :=
  ⟨hF.1.neg, by simpa using hF.2⟩

/-- Closure of `MemMixedOrliczSwap` under scalar multiplication. -/
theorem MemMixedOrliczSwap.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (k : 𝕜) {F : α × β → E} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν) :
    MemMixedOrliczSwap Φ₁ Φ₂ (k • F) μ ν :=
  ⟨hF.1.const_smul k, (eMixedOrliczNormSwap_const_smul hΦ₁ hΦ₂ k F μ ν).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hF.2)⟩

/-- Closure of `MemMixedOrliczSwap` under addition on s-finite product spaces. -/
theorem MemMixedOrliczSwap.add [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν)
    (hG : MemMixedOrliczSwap Φ₁ Φ₂ G μ ν) : MemMixedOrliczSwap Φ₁ Φ₂ (F + G) μ ν :=
  ⟨hF.1.add hG.1, (eMixedOrliczNormSwap_add_le hΦ₁ hΦ₂ hF.1 hG.1).trans_lt
    (ENNReal.add_lt_top.2 ⟨hF.2, hG.2⟩)⟩

/-- Closure of `MemMixedOrliczSwap` under subtraction on s-finite product spaces. -/
theorem MemMixedOrliczSwap.sub [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν)
    (hG : MemMixedOrliczSwap Φ₁ Φ₂ G μ ν) : MemMixedOrliczSwap Φ₁ Φ₂ (F - G) μ ν := by
  simpa [sub_eq_add_neg] using hF.add hΦ₁ hΦ₂ hG.neg

/-- Real-valued triangle inequality for `mixedOrliczNormSwap`. -/
theorem mixedOrliczNormSwap_add_le [SFinite μ] [SFinite ν]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    {F G : α × β → E} (hF : MemMixedOrliczSwap Φ₁ Φ₂ F μ ν)
    (hG : MemMixedOrliczSwap Φ₁ Φ₂ G μ ν) : mixedOrliczNormSwap Φ₁ Φ₂ (F + G) μ ν ≤
      mixedOrliczNormSwap Φ₁ Φ₂ F μ ν + mixedOrliczNormSwap Φ₁ Φ₂ G μ ν := by
  rw [mixedOrliczNormSwap_def, mixedOrliczNormSwap_def, mixedOrliczNormSwap_def,
    ← ENNReal.toReal_add hF.eMixedOrliczNormSwap_ne_top hG.eMixedOrliczNormSwap_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF.eMixedOrliczNormSwap_ne_top,
    hG.eMixedOrliczNormSwap_ne_top⟩) (eMixedOrliczNormSwap_add_le hΦ₁ hΦ₂ hF.1 hG.1)

variable (𝕜 E) in
/-- **The mixed Orlicz space as a `𝕜`-linear subspace of `α × β → E`.** -/
def mixedOrliczSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] : Submodule 𝕜 (α × β → E) where
  carrier := {F | MemMixedOrlicz Φ₁ Φ₂ F μ ν}
  zero_mem' := MemMixedOrlicz.zero hΦ₁ hΦ₂ μ ν
  add_mem' hF hG := hF.add hΦ₁ hΦ₂ hG
  smul_mem' k _ hF := hF.const_smul hΦ₁ hΦ₂ k

variable (𝕜 E) in
/-- **The swapped-order mixed Orlicz space as a `𝕜`-linear subspace of `α × β → E`.** -/
def mixedOrliczSwapSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) (hΦ₂ : IsYoungFunction Φ₂)
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] : Submodule 𝕜 (α × β → E) where
  carrier := {F | MemMixedOrliczSwap Φ₁ Φ₂ F μ ν}
  zero_mem' := MemMixedOrliczSwap.zero hΦ₁ hΦ₂ μ ν
  add_mem' hF hG := hF.add hΦ₁ hΦ₂ hG
  smul_mem' k _ hF := hF.const_smul hΦ₁ hΦ₂ k

end BasicProps

section PowerRecoveryAndTensor

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [SeminormedAddCommGroup E]
  {μ : Measure α} {ν : Measure β}

private lemma eLpNorm_ennreal_eq_lintegral_rpow {p : ℝ} (hp : 0 < p)
    {g : β → ℝ≥0∞} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g (ENNReal.ofReal p) ν = (∫⁻ y, g y ^ p ∂ν) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]

/-- Replacing the inner Young function by `powerYoung p₁` (`1 ≤ p₁`) recovers the section
`L^{p₁}(μ)` seminorm inside the outer extended Luxemburg seminorm. -/
theorem eMixedOrliczNorm_powerYoung_left [SFinite μ] [SFinite ν]
    {p₁ : ℝ} (hp₁ : 1 ≤ p₁) (Φ₂ : ℝ≥0 → ℝ≥0∞) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) : eMixedOrliczNorm (powerYoung p₁) Φ₂ F μ ν =
      eLuxemburgNormENN Φ₂ (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p₁) μ) ν := by
  rw [eMixedOrliczNorm_def]
  refine eLuxemburgNormENN_congr_ae ?_
  filter_upwards [hF.prodMk_right] with y hy
  exact eLuxemburgNorm_powerYoung hp₁ hy

/-- Replacing the outer Young function by `powerYoung p₂` (`1 ≤ p₂`) recovers the outer
`L^{p₂}(ν)` seminorm of the inner Luxemburg section seminorms. -/
theorem eMixedOrliczNorm_powerYoung_right [SFinite μ] [SFinite ν]
    {Φ₁ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁) {p₂ : ℝ} (hp₂ : 1 ≤ p₂)
    {F : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eMixedOrliczNorm Φ₁ (powerYoung p₂) F μ ν =
      eLpNorm (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ) (ENNReal.ofReal p₂) ν := by
  have hg : AEMeasurable (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ F (x, y)) μ) ν :=
    aemeasurable_eLuxemburgNorm_prod_left hΦ₁ hF
  rw [eMixedOrliczNorm_def, eLuxemburgNormENN_powerYoung hp₂ hg,
    eLpNorm_ennreal_eq_lintegral_rpow (zero_lt_one.trans_le hp₂) hg.aestronglyMeasurable]

/-- **Full mixed `L^{p₁, p₂}` recovery** for `p₁ ≥ 1`, `p₂ ≥ 1`, and `AEStronglyMeasurable` `F`. -/
theorem eMixedOrliczNorm_powerYoung_both [SFinite μ] [SFinite ν]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eMixedOrliczNorm (powerYoung p₁) (powerYoung p₂) F μ ν =
      eMixedLpNorm F (ENNReal.ofReal p₁) (ENNReal.ofReal p₂) μ ν := by
  rw [eMixedOrliczNorm_powerYoung_left hp₁ (powerYoung p₂) hF, eMixedLpNorm_def]
  have hg : AEStronglyMeasurable (fun y ↦ eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p₁) μ) ν :=
    hF.eLpNorm_prod_left
  rw [eLuxemburgNormENN_powerYoung hp₂ hg.aemeasurable,
    eLpNorm_ennreal_eq_lintegral_rpow (zero_lt_one.trans_le hp₂) hg]

/-- **Full swapped mixed `L^{p₂, p₁}` recovery** for `p₁ ≥ 1`, `p₂ ≥ 1`. -/
theorem eMixedOrliczNormSwap_powerYoung_both [SFinite μ] [SFinite ν]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eMixedOrliczNormSwap (powerYoung p₁) (powerYoung p₂) F μ ν =
      eMixedLpNorm (F ∘ Prod.swap) (ENNReal.ofReal p₂) (ENNReal.ofReal p₁) ν μ :=
  eMixedOrliczNorm_powerYoung_both hp₂ hp₁ hF.prod_swap

/-- Membership equivalence between `MemMixedOrlicz (powerYoung p₁) (powerYoung p₂)` and
`MemMixedLp · (ENNReal.ofReal p₁) (ENNReal.ofReal p₂)`. -/
theorem memMixedOrlicz_powerYoung_both_iff [SFinite μ] [SFinite ν]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {F : α × β → E} :
    MemMixedOrlicz (powerYoung p₁) (powerYoung p₂) F μ ν ↔
      MemMixedLp F (ENNReal.ofReal p₁) (ENNReal.ofReal p₂) μ ν :=
  ⟨fun ⟨hF, hlt⟩ ↦ ⟨hF, by rwa [← eMixedOrliczNorm_powerYoung_both hp₁ hp₂ hF]⟩,
    fun ⟨hF, hlt⟩ ↦ ⟨hF, by rwa [eMixedOrliczNorm_powerYoung_both hp₁ hp₂ hF]⟩⟩

/-- Membership equivalence between `MemMixedOrliczSwap (powerYoung p₁) (powerYoung p₂)` and
`MemMixedLp (F ∘ Prod.swap) (ENNReal.ofReal p₂) (ENNReal.ofReal p₁) ν μ`. -/
theorem memMixedOrliczSwap_powerYoung_both_iff [SFinite μ] [SFinite ν]
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) {F : α × β → E} :
    MemMixedOrliczSwap (powerYoung p₁) (powerYoung p₂) F μ ν ↔
      MemMixedLp (F ∘ Prod.swap) (ENNReal.ofReal p₂) (ENNReal.ofReal p₁) ν μ := by
  rw [memMixedOrliczSwap_iff_memMixedOrlicz, memMixedOrlicz_powerYoung_both_iff hp₂ hp₁]

/-- Mixed Orlicz seminorm of a tensor product `(x, y) ↦ g y • h x`. -/
theorem eMixedOrliczNorm_prod_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁0 : Φ₁ 0 = 0)
    (hΦ₂ : IsYoungFunction Φ₂) {h : α → E} {g : β → 𝕜} (hg : AEStronglyMeasurable g ν) :
    eMixedOrliczNorm Φ₁ Φ₂ (fun p : α × β ↦ g p.2 • h p.1) μ ν =
      eLuxemburgNorm Φ₁ h μ * eLuxemburgNorm Φ₂ g ν := by
  rw [eMixedOrliczNorm_def]
  have hsec : (fun y ↦ eLuxemburgNorm Φ₁ (fun x ↦ g y • h x) μ) =
      fun y ↦ eLuxemburgNorm Φ₁ h μ * ‖g y‖ₑ := by
    ext y
    have hu : (fun x ↦ ‖g y • h x‖ₑ) = fun x ↦ (‖g y‖₊ : ℝ≥0∞) * ‖h x‖ₑ := by
      ext x; rw [eNorm_smul, eNorm_eq_nnNorm (g y)]
    rw [← eLuxemburgNormENN_enorm_eq, hu, eLuxemburgNormENN_coe_mul_left hΦ₁0 ‖g y‖₊ _ μ,
      eLuxemburgNormENN_enorm_eq, ← eNorm_eq_nnNorm (g y), mul_comm]
  rw [hsec, eLuxemburgNormENN_const_mul hΦ₂ _ hg.eNorm, eLuxemburgNormENN_enorm_eq]

/-- Mixed Orlicz seminorm of a scalar tensor product `p ↦ h p.1 * g p.2`. -/
theorem eMixedOrliczNorm_prod_mul {𝕜 : Type*} [NormedField 𝕜] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞}
    (hΦ₁0 : Φ₁ 0 = 0) (hΦ₂ : IsYoungFunction Φ₂) {h : α → 𝕜} {g : β → 𝕜}
    (hg : AEStronglyMeasurable g ν) : eMixedOrliczNorm Φ₁ Φ₂ (fun p : α × β ↦ h p.1 * g p.2) μ ν =
      eLuxemburgNorm Φ₁ h μ * eLuxemburgNorm Φ₂ g ν := by
  simpa only [smul_eq_mul, mul_comm (g _)] using
    eMixedOrliczNorm_prod_smul (𝕜 := 𝕜) (E := 𝕜) (h := h) (g := g) hΦ₁0 hΦ₂ hg

/-- Swapped-order mixed Orlicz seminorm of a tensor product `(x, y) ↦ g y • h x`. -/
theorem eMixedOrliczNormSwap_prod_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] {Φ₁ Φ₂ : ℝ≥0 → ℝ≥0∞} (hΦ₁ : IsYoungFunction Φ₁)
    (hΦ₂0 : Φ₂ 0 = 0) {h : α → E} {g : β → 𝕜} (hh : AEStronglyMeasurable h μ) :
    eMixedOrliczNormSwap Φ₁ Φ₂ (fun p : α × β ↦ g p.2 • h p.1) μ ν =
      eLuxemburgNorm Φ₁ h μ * eLuxemburgNorm Φ₂ g ν := by
  rw [eMixedOrliczNormSwap_eq]
  have hsec : (fun x ↦ eLuxemburgNorm Φ₂ (fun y ↦ g y • h x) ν) =
      fun x ↦ ‖h x‖ₑ * eLuxemburgNorm Φ₂ g ν := by
    ext x
    have hu : (fun y ↦ ‖g y • h x‖ₑ) = fun y ↦ (‖h x‖₊ : ℝ≥0∞) * ‖g y‖ₑ := by
      ext y; rw [eNorm_smul, mul_comm, eNorm_eq_nnNorm (h x)]
    rw [← eLuxemburgNormENN_enorm_eq, hu, eLuxemburgNormENN_coe_mul_left hΦ₂0 ‖h x‖₊ _ ν,
      eLuxemburgNormENN_enorm_eq, ← eNorm_eq_nnNorm (h x)]
  rw [hsec]
  simp_rw [mul_comm _ (eLuxemburgNorm Φ₂ g ν)]
  rw [eLuxemburgNormENN_const_mul hΦ₁ _ hh.eNorm, eLuxemburgNormENN_enorm_eq, mul_comm]

end PowerRecoveryAndTensor

section ProductComparisons

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [SeminormedAddCommGroup E]
  {μ : Measure α} {ν : Measure β}

/-- Measure-preserving pullbacks preserve the Luxemburg seminorm. -/
theorem eLuxemburgNorm_comp_measurePreserving {γ : Type*} [MeasurableSpace γ]
    {ρ₁ : Measure α} {ρ₂ : Measure γ} {e : α → γ} (he : MeasurePreserving e ρ₁ ρ₂)
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : γ → E} (hf : AEStronglyMeasurable f ρ₂) :
    eLuxemburgNorm Φ (f ∘ e) ρ₁ = eLuxemburgNorm Φ f ρ₂ := by
  have hint : ∀ c : ℝ≥0,
      ∫⁻ x, Φ (‖(f ∘ e) x‖₊ / c) ∂ρ₁ = ∫⁻ y, Φ (‖f y‖₊ / c) ∂ρ₂ := fun c ↦ by
    have hm : AEMeasurable (fun y ↦ Φ (‖f y‖₊ / c)) (Measure.map e ρ₁) := by
      rw [he.map_eq]; exact hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const c)
    calc ∫⁻ x, Φ (‖f (e x)‖₊ / c) ∂ρ₁
        = ∫⁻ y, Φ (‖f y‖₊ / c) ∂(Measure.map e ρ₁) :=
          (lintegral_map' hm he.measurable.aemeasurable).symm
      _ = ∫⁻ y, Φ (‖f y‖₊ / c) ∂ρ₂ := by rw [he.map_eq]
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]; congr 1; ext c; congr 1; ext hc; rw [hint c]

/-- **Product Luxemburg seminorm bounded by mixed Orlicz seminorm**: for a submultiplicative
Young function `Φ`, s-finite measures `μ, ν`, and `AEStronglyMeasurable` `F : α × β → E`,
`eLuxemburgNorm Φ F (μ.prod ν) ≤ eMixedOrliczNorm Φ Φ F μ ν`. -/
theorem eLuxemburgNorm_prod_le_eMixedOrliczNorm [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {F : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ F (μ.prod ν) ≤ eMixedOrliczNorm Φ Φ F μ ν := by
  set k : β → ℝ≥0∞ := fun y ↦ eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ
  set R : ℝ≥0∞ := eLuxemburgNormENN Φ k ν
  change eLuxemburgNorm Φ F (μ.prod ν) ≤ R
  have hk_meas : AEMeasurable k ν := aemeasurable_eLuxemburgNorm_prod_left hΦ hF
  rcases eq_or_ne R ∞ with hRtop | hRfin
  · rw [hRtop]; exact le_top
  rcases eq_or_ne R 0 with hR0 | hR0
  · have hk0 : k =ᵐ[ν] 0 := (eLuxemburgNormENN_eq_zero_iff hΦ hk_meas).1 hR0
    set G : α × β → E := hF.mk F
    have hFG : F =ᵐ[μ.prod ν] G := hF.ae_eq_mk
    have hFG_y : ∀ᵐ y ∂ν, (fun x ↦ F (x, y)) =ᵐ[μ] fun x ↦ G (x, y) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG)
    have hG_zero_y : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, ‖G (x, y)‖ = 0 := by
      filter_upwards [hk0, hF.prodMk_right, hFG_y] with y hy0 hFy hFGy
      exact ((eLuxemburgNorm_eq_zero_iff hΦ hFy).1 hy0).mp
        (hFGy.mono fun x hxe hx0 ↦ by dsimp only at hxe; rwa [← hxe])
    have hG_meas_set : MeasurableSet {q : β × α | ‖G q.swap‖ = 0} :=
      (hF.stronglyMeasurable_mk.norm.measurable.comp measurable_swap) (measurableSet_singleton 0)
    have hG_swap0 : ∀ᵐ q ∂ν.prod μ, ‖G q.swap‖ = 0 :=
      (Measure.ae_prod_iff_ae_ae hG_meas_set).2 hG_zero_y
    have hG_prod0 : ∀ᵐ p ∂μ.prod ν, ‖G p‖ = 0 := by
      simpa using Measure.measurePreserving_swap.quasiMeasurePreserving.ae hG_swap0
    have hF_prod0 : ∀ᵐ p ∂μ.prod ν, ‖F p‖ = 0 :=
      hFG.mp (hG_prod0.mono fun _ hG0 hFGp ↦ by rwa [hFGp])
    rw [(eLuxemburgNorm_eq_zero_iff hΦ hF).2 hF_prod0]; exact zero_le
  lift R to ℝ≥0 using hRfin with c hc
  have hc0 : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hR0)
  rw [eLuxemburgNorm_le_coe_iff hΦ hF hc0]
  have hint_outer : ∫⁻ y, extendYoung Φ (k y / (c : ℝ≥0∞)) ∂ν ≤ 1 :=
    (eLuxemburgNormENN_le_coe_iff hΦ hk_meas hc0).1 hc.symm.le
  have hk_lt_top : ∀ᵐ y ∂ν, k y < ∞ := by
    have hfin := ae_lt_top' (hΦ.measurable_extendYoung.comp_aemeasurable (hk_meas.div_const _))
      (hint_outer.trans_lt ENNReal.one_lt_top).ne
    refine hfin.mono fun y hy ↦ ?_
    by_contra htop; rw [not_lt, top_le_iff] at htop; dsimp only [Function.comp_def] at hy
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, extendYoung_top] at hy
    exact (lt_self_iff_false ∞).1 hy
  have hprod_meas : AEMeasurable (fun p : α × β ↦ Φ (‖F p‖₊ / c)) (μ.prod ν) :=
    hΦ.measurable.comp_aemeasurable (hF.nnNorm.aemeasurable.div_const c)
  rw [lintegral_prod_symm _ hprod_meas]
  have hsec_le : ∀ᵐ y ∂ν,
      ∫⁻ x, Φ (‖F (x, y)‖₊ / c) ∂μ ≤ extendYoung Φ (k y / (c : ℝ≥0∞)) := by
    filter_upwards [hF.prodMk_right, hk_lt_top] with y hFy hky_top
    rcases eq_or_ne (k y) 0 with hky0 | hky0
    · have hae0 : ∀ᵐ x ∂μ, Φ (‖F (x, y)‖₊ / c) = 0 := by
        filter_upwards [(eLuxemburgNorm_eq_zero_iff hΦ hFy).1 hky0] with x hx
        rw [show ‖F (x, y)‖₊ = 0 from NNReal.eq (by simpa using hx), zero_div, hΦ.map_zero]
      rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le
    · lift k y to ℝ≥0 using hky_top.ne with a ha
      have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hky0)
      have hint_a : ∫⁻ x, Φ (‖F (x, y)‖₊ / a) ∂μ ≤ 1 :=
        (eLuxemburgNorm_le_coe_iff hΦ hFy ha0).1 ha.symm.le
      have hpt : ∀ x, Φ (‖F (x, y)‖₊ / c) ≤ Φ (‖F (x, y)‖₊ / a) * Φ (a / c) := fun x ↦ by
        rw [show ‖F (x, y)‖₊ / c = (‖F (x, y)‖₊ / a) * (a / c) by
          rw [div_mul_div_cancel₀ ha0.ne']]
        exact (isSubmultiplicativeYoung_iff.1 hsub) _ _
      have ha_meas : AEMeasurable (fun x ↦ Φ (‖F (x, y)‖₊ / a)) μ :=
        hΦ.measurable.comp_aemeasurable (hFy.nnNorm.aemeasurable.div_const a)
      calc ∫⁻ x, Φ (‖F (x, y)‖₊ / c) ∂μ
          ≤ ∫⁻ x, Φ (‖F (x, y)‖₊ / a) * Φ (a / c) ∂μ := lintegral_mono hpt
        _ = (∫⁻ x, Φ (‖F (x, y)‖₊ / a) ∂μ) * Φ (a / c) := lintegral_mul_const'' _ ha_meas
        _ ≤ 1 * Φ (a / c) := mul_le_mul_of_nonneg_right hint_a zero_le
        _ = extendYoung Φ ((a : ℝ≥0∞) / (c : ℝ≥0∞)) := by
            rw [one_mul, ← ENNReal.coe_div hc0.ne', extendYoung_coe]
  exact (lintegral_mono_ae hsec_le).trans hint_outer

/-- **Product Luxemburg seminorm bounded by swapped mixed Orlicz seminorm** for a
submultiplicative Young function `Φ`. -/
theorem eLuxemburgNorm_prod_le_eMixedOrliczNormSwap [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {F : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ F (μ.prod ν) ≤ eMixedOrliczNormSwap Φ Φ F μ ν := by
  rw [← eLuxemburgNorm_comp_measurePreserving Measure.measurePreserving_swap hΦ hF]
  exact eLuxemburgNorm_prod_le_eMixedOrliczNorm hΦ hsub hF.prod_swap

/-- Real-valued comparison between the product Luxemburg norm and mixed Orlicz norm for
`MemMixedOrlicz Φ Φ F μ ν` when `Φ` is submultiplicative. -/
theorem luxemburgNorm_prod_le_mixedOrliczNorm [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {F : α × β → E} (hF : MemMixedOrlicz Φ Φ F μ ν) :
    (eLuxemburgNorm Φ F (μ.prod ν)).toReal ≤ mixedOrliczNorm Φ Φ F μ ν :=
  ENNReal.toReal_mono hF.eMixedOrliczNorm_ne_top
    (eLuxemburgNorm_prod_le_eMixedOrliczNorm hΦ hsub hF.1)

private lemma eLuxemburgNorm_const_eq_enorm_mul_const_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0)
    (v : E) (μ : Measure α) :
    eLuxemburgNorm Φ (fun _ : α ↦ v) μ = ‖v‖ₑ * eLuxemburgNorm Φ (fun _ : α ↦ (1 : ℝ)) μ := by
  rw [← eLuxemburgNormENN_enorm_eq, ← eLuxemburgNormENN_enorm_eq Φ (fun _ : α ↦ (1 : ℝ)) μ]
  have hfn : (fun _ : α ↦ ‖v‖ₑ) = fun _ : α ↦ (‖v‖₊ : ℝ≥0∞) * ‖(1 : ℝ)‖ₑ := by
    ext _; simp [eNorm_eq_nnNorm]
  rw [hfn, eLuxemburgNormENN_coe_mul_left hΦ0 ‖v‖₊ _ μ, ← eNorm_eq_nnNorm v]

private lemma lintegral_prod_snd_eq [SFinite μ] [SFinite ν] {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {g : β → E} (hg : AEStronglyMeasurable g ν) (c : ℝ≥0) :
    ∫⁻ p : α × β, Φ (‖g p.2‖₊ / c) ∂(μ.prod ν) = (∫⁻ y, Φ (‖g y‖₊ / c) ∂ν) * μ univ := by
  have hprod_meas : AEMeasurable (fun p : α × β ↦ Φ (‖g p.2‖₊ / c)) (μ.prod ν) :=
    hΦ.measurable.comp_aemeasurable (hg.comp_snd.nnNorm.aemeasurable.div_const c)
  have hm : AEMeasurable (fun y ↦ Φ (‖g y‖₊ / c)) ν :=
    hΦ.measurable.comp_aemeasurable (hg.nnNorm.aemeasurable.div_const c)
  rw [lintegral_prod_symm _ hprod_meas]
  have hinner : (fun y ↦ ∫⁻ _ : α, Φ (‖g y‖₊ / c) ∂μ) = fun y ↦ Φ (‖g y‖₊ / c) * μ univ := by
    ext y; rw [lintegral_const]
  rw [hinner, lintegral_mul_const'' (μ univ) hm]

/-- **Lower bound for functions of the second variable**: for an invertible submultiplicative
Young function `Φ`, s-finite measures `μ, ν`, and `AEStronglyMeasurable g ν`,
`youngInvENN Φ (μ univ) * eLuxemburgNorm Φ g ν ≤ eLuxemburgNorm Φ (fun p ↦ g p.2) (μ.prod ν)`. -/
theorem youngInvENN_mul_eLuxemburgNorm_le_prod_snd [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    youngInvENN Φ (μ univ) * eLuxemburgNorm Φ g ν ≤
      eLuxemburgNorm Φ (fun p : α × β ↦ g p.2) (μ.prod ν) := by
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμ0
  · simp [hμ0, hΦ.youngInvENN_zero]
  rcases eq_or_ne (μ univ) ∞ with hμtop | hμfin
  · rcases eq_or_ne (eLuxemburgNorm Φ g ν) 0 with hg0 | hg0
    · simp [hg0]
    · have htop_rhs : eLuxemburgNorm Φ (fun p : α × β ↦ g p.2) (μ.prod ν) = ∞ := by
        by_contra hlt
        lift eLuxemburgNorm Φ (fun p : α × β ↦ g p.2) (μ.prod ν) to ℝ≥0 using hlt with c hc
        have hc0 : 0 < c := by
          by_contra! hc_le
          rw [le_antisymm hc_le zero_le, ENNReal.coe_zero] at hc
          have hae0 := (eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hg.comp_snd).1 hc.symm
          have hswap0 : ∀ᵐ q ∂ν.prod μ, ‖g q.1‖ = 0 := by
            simpa using Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae0
          have hg_ae0 : ∀ᵐ y ∂ν, ‖g y‖ = 0 :=
            (Measure.ae_ae_of_ae_prod hswap0).mono fun y hy ↦ by
              by_contra hne; exact hμ0 (by simpa [hne] using ae_iff.1 hy)
          exact hg0 ((eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hg).2 hg_ae0)
        have hint := (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hg.comp_snd hc0).1 hc.symm.le
        have hpos_int : 0 < ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν := by
          rw [pos_iff_ne_zero]; intro hzero
          have hm : AEMeasurable (fun y ↦ Φ (‖g y‖₊ / c)) ν :=
            hΦ.isYoungFunction.measurable.comp_aemeasurable (hg.nnNorm.aemeasurable.div_const c)
          have hae_g0 : ∀ᵐ y ∂ν, ‖g y‖ = 0 :=
            ((lintegral_eq_zero_iff' hm).1 hzero).mono fun y hy ↦ by
            have hdiv0 : ‖g y‖₊ / c = 0 := by
              by_contra hne; exact (hΦ.pos_of_pos (pos_iff_ne_zero.2 hne)).ne' hy
            rcases div_eq_zero_iff.1 hdiv0 with hnn | hc_zero
            · simpa [← coe_nnNorm] using hnn
            · exact (hc0.ne' hc_zero).elim
          exact hg0 ((eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hg).2 hae_g0)
        rw [lintegral_prod_snd_eq hΦ.isYoungFunction hg c, hμtop,
          ENNReal.mul_top hpos_int.ne'] at hint
        exact ENNReal.one_lt_top.not_ge hint
      rw [htop_rhs]; exact le_top
  nth_rw 2 [eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
  rw [lintegral_prod_snd_eq hΦ.isYoungFunction hg c] at hint
  have hint_div : ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν ≤ (μ univ)⁻¹ := by
    rwa [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hμ0) (Or.inl hμfin)]
  have hr_pos : 0 < youngInvENN Φ (μ univ) := hΦ.youngInvENN_pos (pos_iff_ne_zero.2 hμ0)
  have hr_lt : youngInvENN Φ (μ univ) < ∞ := hΦ.youngInvENN_lt_top (lt_top_iff_ne_top.2 hμfin)
  lift youngInvENN Φ (μ univ) to ℝ≥0 using hr_lt.ne with r hr
  have hr0 : 0 < r := ENNReal.coe_pos.1 (hr ▸ hr_pos)
  have hΦr : Φ r = μ univ := by
    have h := hΦ.extendYoung_youngInvENN (μ univ); rwa [← hr, extendYoung_coe] at h
  have hle_div : eLuxemburgNorm Φ g ν ≤ ((c / r : ℝ≥0) : ℝ≥0∞) := by
    rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hg (div_pos hc hr0)]
    have hpt : ∀ y, Φ (‖g y‖₊ / (c / r)) ≤ μ univ * Φ (‖g y‖₊ / c) := fun y ↦ by
      rw [show ‖g y‖₊ / (c / r) = r * (‖g y‖₊ / c) by
        rw [div_div_eq_mul_div, mul_comm _ r, mul_div_assoc], ← hΦr]
      exact (isSubmultiplicativeYoung_iff.1 hsub) r (‖g y‖₊ / c)
    calc ∫⁻ y, Φ (‖g y‖₊ / (c / r)) ∂ν
        ≤ ∫⁻ y, μ univ * Φ (‖g y‖₊ / c) ∂ν := lintegral_mono hpt
      _ = μ univ * ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν := lintegral_const_mul' _ _ hμfin
      _ ≤ μ univ * (μ univ)⁻¹ := mul_le_mul_of_nonneg_left hint_div zero_le
      _ = 1 := ENNReal.mul_inv_cancel hμ0 hμfin
  calc (r : ℝ≥0∞) * eLuxemburgNorm Φ g ν
      ≤ (r : ℝ≥0∞) * ((c / r : ℝ≥0) : ℝ≥0∞) := mul_le_mul_of_nonneg_left hle_div zero_le
    _ = (c : ℝ≥0∞) := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hr0.ne']

/-- **Upper bound for functions of the second variable**: for an invertible submultiplicative
Young function `Φ`, s-finite measures `μ, ν`, and `AEStronglyMeasurable g ν`,
`eLuxemburgNorm Φ (fun p ↦ g p.2) (μ.prod ν) ≤ (youngInvENN Φ (μ univ)⁻¹)⁻¹ * eLuxemburgNorm Φ g ν`.
-/
theorem eLuxemburgNorm_prod_snd_le_inv_youngInvENN_mul [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    eLuxemburgNorm Φ (fun p : α × β ↦ g p.2) (μ.prod ν) ≤
      (youngInvENN Φ (μ univ)⁻¹)⁻¹ * eLuxemburgNorm Φ g ν := by
  refine (eLuxemburgNorm_prod_le_eMixedOrliczNorm hΦ.isYoungFunction hsub hg.comp_snd).trans ?_
  rw [eMixedOrliczNorm_def]
  have hsec : (fun y ↦ eLuxemburgNorm Φ (fun _ : α ↦ g y) μ) =
      fun y ↦ (youngInvENN Φ (μ univ)⁻¹)⁻¹ * ‖g y‖ₑ := by
    ext y
    rw [eLuxemburgNorm_const_eq_enorm_mul_const_one hΦ.isYoungFunction.map_zero (g y) μ,
      eLuxemburgNorm_const_one hΦ μ, mul_comm]
  rw [hsec, eLuxemburgNormENN_const_mul hΦ.isYoungFunction _ hg.eNorm, eLuxemburgNormENN_enorm_eq]

/-- **Lower bound for functions of the first variable**: for an invertible submultiplicative
Young function `Φ`, s-finite measures `μ, ν`, and `AEStronglyMeasurable g μ`,
`youngInvENN Φ (ν univ) * eLuxemburgNorm Φ g μ ≤ eLuxemburgNorm Φ (fun p ↦ g p.1) (μ.prod ν)`. -/
theorem youngInvENN_mul_eLuxemburgNorm_le_prod_fst [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {g : α → E} (hg : AEStronglyMeasurable g μ) :
    youngInvENN Φ (ν univ) * eLuxemburgNorm Φ g μ ≤
      eLuxemburgNorm Φ (fun p : α × β ↦ g p.1) (μ.prod ν) := by
  rw [← eLuxemburgNorm_comp_measurePreserving Measure.measurePreserving_swap hΦ.isYoungFunction
    hg.comp_fst]
  exact youngInvENN_mul_eLuxemburgNorm_le_prod_snd hΦ hsub hg

/-- **Upper bound for functions of the first variable**: for an invertible submultiplicative
Young function `Φ`, s-finite measures `μ, ν`, and `AEStronglyMeasurable g μ`,
`eLuxemburgNorm Φ (fun p ↦ g p.1) (μ.prod ν) ≤ (youngInvENN Φ (ν univ)⁻¹)⁻¹ * eLuxemburgNorm Φ g μ`.
-/
theorem eLuxemburgNorm_prod_fst_le_inv_youngInvENN_mul [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    {g : α → E} (hg : AEStronglyMeasurable g μ) :
    eLuxemburgNorm Φ (fun p : α × β ↦ g p.1) (μ.prod ν) ≤
      (youngInvENN Φ (ν univ)⁻¹)⁻¹ * eLuxemburgNorm Φ g μ := by
  rw [← eLuxemburgNorm_comp_measurePreserving Measure.measurePreserving_swap hΦ.isYoungFunction
    hg.comp_fst]
  exact eLuxemburgNorm_prod_snd_le_inv_youngInvENN_mul hΦ hsub hg

private lemma inv_youngInvENN_inv_powerYoung {q : ℝ} (hq : 1 ≤ q) (m : ℝ≥0∞) :
    (youngInvENN (powerYoung q) m⁻¹)⁻¹ = m ^ (1 / q) := by
  rw [youngInvENN_powerYoung hq, ENNReal.inv_rpow, inv_inv]

/-- **Power-law collapse for functions of the second variable**: when `Φ = powerYoung q` (`1 ≤ q`),
both bounds collapse to `(μ univ) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) ν`. -/
theorem eLuxemburgNorm_prod_snd_powerYoung [SFinite μ] [SFinite ν]
    {q : ℝ} (hq : 1 ≤ q) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    eLuxemburgNorm (powerYoung q) (fun p : α × β ↦ g p.2) (μ.prod ν) =
      (μ univ) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) ν := by
  have hinv := isInvertibleYoung_powerYoung hq
  have hsub := isSubmultiplicativeYoung_powerYoung (zero_le_one.trans hq)
  have hlo := youngInvENN_mul_eLuxemburgNorm_le_prod_snd (μ := μ) hinv hsub hg
  have hhi := eLuxemburgNorm_prod_snd_le_inv_youngInvENN_mul (μ := μ) hinv hsub hg
  rw [youngInvENN_powerYoung hq, eLuxemburgNorm_powerYoung hq hg] at hlo
  rw [inv_youngInvENN_inv_powerYoung hq (μ univ), eLuxemburgNorm_powerYoung hq hg] at hhi
  exact le_antisymm hhi hlo

/-- **Power-law collapse for functions of the first variable**: when `Φ = powerYoung q` (`1 ≤ q`),
both bounds collapse to `(ν univ) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) μ`. -/
theorem eLuxemburgNorm_prod_fst_powerYoung [SFinite μ] [SFinite ν]
    {q : ℝ} (hq : 1 ≤ q) {g : α → E} (hg : AEStronglyMeasurable g μ) :
    eLuxemburgNorm (powerYoung q) (fun p : α × β ↦ g p.1) (μ.prod ν) =
      (ν univ) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) μ := by
  rw [← eLuxemburgNorm_comp_measurePreserving Measure.measurePreserving_swap
    (isYoungFunction_powerYoung hq) hg.comp_fst]
  exact eLuxemburgNorm_prod_snd_powerYoung hq hg

end ProductComparisons

section Witnesses

/-- The quadratic-plus-linear Young function `t ↦ t ^ 2 + t`, which is invertible and
submultiplicative with `Φ 1 = 2 > 1`. -/
def quadPlusLinearYoung (t : ℝ≥0) : ℝ≥0∞ := powerYoung 2 t + powerYoung 1 t

/-- Definitional unfolding of `MeasureTheory.quadPlusLinearYoung`. -/
theorem quadPlusLinearYoung_def (t : ℝ≥0) :
    quadPlusLinearYoung t = powerYoung 2 t + powerYoung 1 t := (rfl)

private lemma quadPlusLinearYoung_coe_val (r : ℝ≥0) :
    quadPlusLinearYoung r = ((r ^ 2 + r : ℝ≥0) : ℝ≥0∞) := by
  rw [quadPlusLinearYoung_def, powerYoung_apply, powerYoung_apply, ENNReal.rpow_one,
    show (r : ℝ≥0∞) ^ (2 : ℝ) = ((r ^ 2 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_add]

/-- `quadPlusLinearYoung` is an invertible Young function. -/
theorem isInvertibleYoung_quadPlusLinearYoung : IsInvertibleYoung quadPlusLinearYoung := by
  have h1 := isInvertibleYoung_powerYoung (p := 1) le_rfl
  have h2 := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  refine isInvertibleYoung_iff.2 ⟨isYoungFunction_iff.2 ⟨by simp [quadPlusLinearYoung_def], ?_, ?_,
      ⟨⟨1, zero_lt_one, by simp [quadPlusLinearYoung_def]⟩,
        ⟨1, by simp [quadPlusLinearYoung_def]⟩⟩⟩, ?_, ?_⟩
  · intro a b t₁ t₂ ht
    have c1 := h1.isYoungFunction.convex_le (a := a) (b := b) ht
    have c2 := h2.isYoungFunction.convex_le (a := a) (b := b) ht
    simp only [quadPlusLinearYoung_def]
    calc powerYoung 2 (t₁ * a + t₂ * b) + powerYoung 1 (t₁ * a + t₂ * b)
        ≤ ((t₁ : ℝ≥0∞) * powerYoung 2 a + (t₂ : ℝ≥0∞) * powerYoung 2 b) +
            ((t₁ : ℝ≥0∞) * powerYoung 1 a + (t₂ : ℝ≥0∞) * powerYoung 1 b) := add_le_add c2 c1
      _ = (t₁ : ℝ≥0∞) * (powerYoung 2 a + powerYoung 1 a) +
            (t₂ : ℝ≥0∞) * (powerYoung 2 b + powerYoung 1 b) := by ring
  · intro x; exact (h2.isYoungFunction.continuousWithinAt_Iic x).add
      (h1.isYoungFunction.continuousWithinAt_Iic x)
  · intro t; exact ENNReal.add_lt_top.2 ⟨h2.lt_top t, h1.lt_top t⟩
  · intro t ht; exact lt_of_lt_of_le (h2.pos_of_pos ht) le_self_add

/-- `quadPlusLinearYoung` is submultiplicative on `ℝ≥0`. -/
theorem isSubmultiplicativeYoung_quadPlusLinearYoung :
    IsSubmultiplicativeYoung quadPlusLinearYoung := isSubmultiplicativeYoung_iff.2 fun s t ↦ by
  simp only [quadPlusLinearYoung_def, powerYoung_apply, ENNReal.coe_mul, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  calc (s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞) ^ (2 : ℝ) + (s : ℝ≥0∞) * (t : ℝ≥0∞)
      ≤ ((s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞) ^ (2 : ℝ) + (s : ℝ≥0∞) ^ (2 : ℝ) * (t : ℝ≥0∞)) +
          ((s : ℝ≥0∞) * (t : ℝ≥0∞) ^ (2 : ℝ) + (s : ℝ≥0∞) * (t : ℝ≥0∞)) :=
        add_le_add le_self_add le_add_self
    _ = ((s : ℝ≥0∞) ^ (2 : ℝ) + (s : ℝ≥0∞)) * ((t : ℝ≥0∞) ^ (2 : ℝ) + (t : ℝ≥0∞)) := by ring

private lemma eLpNorm_id_restrict_Icc_two {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (fun x : ℝ ↦ x) 2 (volume.restrict (Icc 0 a)) =
      ENNReal.ofReal (a ^ (3 : ℝ) / 3) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x) (volume.restrict (Icc 0 a)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ x).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc.symm : Icc 0 a =ᵐ[volume] Ioo 0 a)]
  have hcongr : ∫⁻ x in Ioo 0 a, ‖x‖ₑ ^ (2 : ℝ) = ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ (2 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hx.1, ENNReal.ofReal_rpow_of_nonneg hx.1.le
        (by norm_num)]
  rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) ha]; norm_num

/-- **Non-unit mixed Orlicz norm evaluation**: on `(Icc 0 2, volume) × (Icc 0 1, volume)`,
the mixed `L^{2, 2}` Orlicz norm of `(x, y) ↦ x * y` equals `(8 / 3) ^ (1 / 2) * (1 / 3) ^ (1 / 2)`.
-/
theorem eMixedOrliczNorm_powerYoung_two_Icc_two_one :
    eMixedOrliczNorm (powerYoung 2) (powerYoung 2) (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (volume.restrict (Icc 0 2)) (volume.restrict (Icc 0 1)) =
      ENNReal.ofReal (8 / 3) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / 3) ^ (1 / 2 : ℝ) := by
  set μ : Measure ℝ := volume.restrict (Icc 0 2)
  set ν : Measure ℝ := volume.restrict (Icc 0 1)
  have h2 := isYoungFunction_powerYoung (p := 2) (by norm_num)
  have hid_ν : AEStronglyMeasurable (fun y : ℝ ↦ y) ν :=
    (by fun_prop : Measurable fun y : ℝ ↦ y).aestronglyMeasurable
  have hid_μ : AEStronglyMeasurable (fun x : ℝ ↦ x) μ :=
    (by fun_prop : Measurable fun x : ℝ ↦ x).aestronglyMeasurable
  rw [eMixedOrliczNorm_prod_mul (𝕜 := ℝ) (h := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
      h2.map_zero h2 hid_ν,
    eLuxemburgNorm_powerYoung (by norm_num) hid_μ,
    eLuxemburgNorm_powerYoung (by norm_num) hid_ν, ENNReal.ofReal_ofNat,
    eLpNorm_id_restrict_Icc_two (a := 2) (by norm_num),
    eLpNorm_id_restrict_Icc_two (a := 1) (by norm_num)]
  norm_num

/-- **Non-unit one-variable witness**: on `(Icc 0 2, volume) × (Icc 0 1, volume)` (`μ univ = 2`),
the `powerYoung 2` product norm of `(x, y) ↦ y` equals the sharp prefactor bound and evaluates to
`(2 : ℝ≥0∞) ^ (1 / 2) * (1 / 3 : ℝ≥0∞) ^ (1 / 2)`. -/
theorem eLuxemburgNorm_prod_snd_Icc_two_one :
    let μ : Measure ℝ := volume.restrict (Icc 0 2)
    let ν : Measure ℝ := volume.restrict (Icc 0 1)
    μ univ = 2 ∧
      eLuxemburgNorm (powerYoung 2) (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) =
        (youngInvENN (powerYoung 2) (μ univ)⁻¹)⁻¹ *
          eLuxemburgNorm (powerYoung 2) (fun y : ℝ ↦ y) ν ∧
      eLuxemburgNorm (powerYoung 2) (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) =
        (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / 3) ^ (1 / 2 : ℝ) := by
  intro μ ν
  have hμ : μ univ = 2 := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_ofNat]
  have hid : AEStronglyMeasurable (fun y : ℝ ↦ y) ν :=
    (by fun_prop : Measurable fun y : ℝ ↦ y).aestronglyMeasurable
  have hprod : eLuxemburgNorm (powerYoung 2) (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) =
      (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / 3) ^ (1 / 2 : ℝ) := by
    rw [eLuxemburgNorm_prod_snd_powerYoung (q := 2) (by norm_num) hid, hμ, ENNReal.ofReal_ofNat,
      eLpNorm_id_restrict_Icc_two (a := 1) (by norm_num)]
    norm_num
  have hpre : (youngInvENN (powerYoung 2) (μ univ)⁻¹)⁻¹ *
      eLuxemburgNorm (powerYoung 2) (fun y : ℝ ↦ y) ν =
      eLuxemburgNorm (powerYoung 2) (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := by
    rw [inv_youngInvENN_inv_powerYoung (by norm_num),
      eLuxemburgNorm_powerYoung (p := 2) (by norm_num) hid,
      eLuxemburgNorm_prod_snd_powerYoung (q := 2) (by norm_num) hid]
  exact ⟨hμ, hpre.symm, hprod⟩

/-- **Strict separation of product and iterated Luxemburg norms**: for `Φ = quadPlusLinearYoung`
on `(Icc 0 1, volume) × (Icc 0 1, volume)` and `F ≡ 1`,
`eLuxemburgNorm Φ F (μ.prod ν) < eMixedOrliczNorm Φ Φ F μ ν`. -/
theorem eLuxemburgNorm_quadPlusLinearYoung_prod_lt_eMixedOrliczNorm :
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    let ν : Measure ℝ := volume.restrict (Icc 0 1)
    eLuxemburgNorm quadPlusLinearYoung (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (μ.prod ν) <
      eMixedOrliczNorm quadPlusLinearYoung quadPlusLinearYoung
        (fun _ : ℝ × ℝ ↦ (1 : ℝ)) μ ν := by
  intro μ ν
  have hinv := isInvertibleYoung_quadPlusLinearYoung
  have hΦ := hinv.isYoungFunction
  have hμ : μ univ = 1 := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hν : ν univ = 1 := hμ
  have hprod_le : eLuxemburgNorm quadPlusLinearYoung (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (μ.prod ν) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
      eLuxemburgNorm_le_coe_iff hΦ aestronglyMeasurable_const (by positivity)]
    have hval : quadPlusLinearYoung (‖(1 : ℝ)‖₊ / 2) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [nnNorm_one, show (1 : ℝ≥0) / 2 = (1 / 2 : ℝ≥0) by norm_num, quadPlusLinearYoung_coe_val]
      norm_cast; norm_num
    rw [lintegral_const, hval, ← Set.univ_prod_univ, Measure.prod_prod, hμ, mul_one, mul_one]
    exact ENNReal.coe_le_one_iff.2 (by exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hinner_gt : (3 / 2 : ℝ≥0∞) < eLuxemburgNorm quadPlusLinearYoung (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    by_contra! hle
    rw [show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num,
      eLuxemburgNorm_le_coe_iff hΦ aestronglyMeasurable_const (by positivity)] at hle
    have hval : quadPlusLinearYoung (‖(1 : ℝ)‖₊ / (3 / 2 : ℝ≥0)) = ((10 / 9 : ℝ≥0) : ℝ≥0∞) := by
      rw [nnNorm_one, show (1 : ℝ≥0) / (3 / 2 : ℝ≥0) = (2 / 3 : ℝ≥0) by norm_num,
        quadPlusLinearYoung_coe_val]
      norm_cast; norm_num
    rw [lintegral_const, hval, hμ, mul_one] at hle
    exact (ENNReal.one_lt_coe_iff.2 (by norm_num : (1 : ℝ≥0) < 10 / 9)).not_ge hle
  have houter_gt : (2 : ℝ≥0∞) <
      eMixedOrliczNorm quadPlusLinearYoung quadPlusLinearYoung (fun _ : ℝ × ℝ ↦ (1 : ℝ)) μ ν := by
    by_contra! hle
    rw [eMixedOrliczNorm_def, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
      eLuxemburgNormENN_le_coe_iff hΦ aemeasurable_const (by positivity)] at hle
    rw [lintegral_const, hν, mul_one] at hle
    have h34 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) * 2 = 3 / 2 := by
      rw [← ENNReal.coe_ofNat (n := 2), ← ENNReal.coe_mul]; norm_cast; norm_num
    have harg : ((3 / 4 : ℝ≥0) : ℝ≥0∞) <
        eLuxemburgNorm quadPlusLinearYoung (fun _ : ℝ ↦ (1 : ℝ)) μ / 2 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), h34]
      exact hinner_gt
    have hval : extendYoung quadPlusLinearYoung ((3 / 4 : ℝ≥0) : ℝ≥0∞) =
        ((21 / 16 : ℝ≥0) : ℝ≥0∞) := by
      rw [extendYoung_coe, quadPlusLinearYoung_coe_val]; norm_cast; norm_num
    have hge_phi : ((21 / 16 : ℝ≥0) : ℝ≥0∞) ≤
        extendYoung quadPlusLinearYoung
          (eLuxemburgNorm quadPlusLinearYoung (fun _ : ℝ ↦ (1 : ℝ)) μ / 2) := by
      rw [← hval]; exact hΦ.monotone_extendYoung harg.le
    exact (ENNReal.one_lt_coe_iff.2 (by norm_num : (1 : ℝ≥0) < 21 / 16)).not_ge (hge_phi.trans hle)
  exact hprod_le.trans_lt houter_gt

private lemma restrict_Icc_Iio_one {b : ℝ} (hb : 1 ≤ b) :
    (volume.restrict (Icc 0 b)) (Iio 1) = 1 := by
  have hinter : Iio (1 : ℝ) ∩ Icc 0 b = Ico 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.le.trans hb⟩⟩
  rw [Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico]; norm_num

private lemma restrict_Icc_compl_Iio_one {b : ℝ} :
    (volume.restrict (Icc 0 b)) (Iio 1)ᶜ = ENNReal.ofReal (b - 1) := by
  have hinter : (Iio (1 : ℝ))ᶜ ∩ Icc 0 b = Icc 1 b := by
    ext x; simp only [mem_compl_iff, mem_Iio, not_lt, mem_inter_iff, mem_Icc]
    exact ⟨fun ⟨h1, _, hxb⟩ ↦ ⟨h1, hxb⟩, fun ⟨h1, hxb⟩ ↦ ⟨h1, zero_le_one.trans h1, hxb⟩⟩
  rw [Measure.restrict_apply measurableSet_Iio.compl, hinter, Real.volume_Icc]

private lemma lintegral_Icc_split_one {b : ℝ} (hb : 1 ≤ b) {f : ℝ → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
    (h₁ : ∀ t ∈ Iio (1 : ℝ), f t = c₁) (h₂ : ∀ t ∈ (Iio (1 : ℝ))ᶜ, f t = c₂) :
    ∫⁻ t in Icc 0 b, f t = c₁ + ENNReal.ofReal (b - 1) * c₂ := by
  rw [← lintegral_add_compl (s := Iio (1 : ℝ)) _ measurableSet_Iio,
    setLIntegral_congr_fun measurableSet_Iio h₁,
    setLIntegral_congr_fun measurableSet_Iio.compl h₂, setLIntegral_const, setLIntegral_const,
    restrict_Icc_Iio_one hb, restrict_Icc_compl_Iio_one, mul_one, mul_comm]

/-- **Asymmetry under order swap**: on `(Icc 0 3, volume) × (Icc 0 4, volume)`, the indicator of
`D = {p | p.1 < 1 ∨ p.2 < 1}` has strictly smaller `(powerYoung 1, powerYoung 2)` mixed Orlicz
norm (`√12`) than swapped-order norm (`4`). -/
theorem eMixedOrliczNorm_lt_swap_indicator_Icc :
    let μ : Measure ℝ := volume.restrict (Icc 0 3)
    let ν : Measure ℝ := volume.restrict (Icc 0 4)
    let D : Set (ℝ × ℝ) := {p | p.1 < 1 ∨ p.2 < 1}
    eMixedOrliczNorm (powerYoung 1) (powerYoung 2) (D.indicator fun _ ↦ (1 : ℝ)) μ ν <
      eMixedOrliczNormSwap (powerYoung 1) (powerYoung 2) (D.indicator fun _ ↦ (1 : ℝ)) μ ν := by
  intro μ ν D
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_fst measurable_const).union
      (measurableSet_lt measurable_snd measurable_const)
  have hF : AEStronglyMeasurable (D.indicator fun _ ↦ (1 : ℝ)) (μ.prod ν) :=
    aestronglyMeasurable_const.indicator hD
  have hlhs : eMixedOrliczNorm (powerYoung 1) (powerYoung 2) (D.indicator fun _ ↦ (1 : ℝ)) μ ν =
      (12 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [eMixedOrliczNorm_powerYoung_both (by norm_num) (by norm_num) hF,
      eMixedLpNorm_indicator_set hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), div_one]
    rw [lintegral_Icc_split_one (b := 4) (by norm_num) (c₁ := 9) (c₂ := 1)
      (fun y hy ↦ by
        have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' D = univ := by ext x; simp [D, show y < 1 from hy]
        rw [hpre, show μ univ = 3 by simp [μ, Real.volume_Icc]]; norm_num)
      (fun y hy ↦ by
        have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' D = Iio 1 := by
          ext x; simp [D, show ¬ y < 1 from hy]
        rw [hpre, show μ (Iio 1) = 1 from restrict_Icc_Iio_one (by norm_num), ENNReal.one_rpow])]
    norm_num
  have hrhs :
      eMixedOrliczNormSwap (powerYoung 1) (powerYoung 2) (D.indicator fun _ ↦ (1 : ℝ)) μ ν = 4 := by
    rw [eMixedOrliczNormSwap_powerYoung_both (by norm_num) (by norm_num) hF]
    have hcomp : (D.indicator fun _ ↦ (1 : ℝ)) ∘ Prod.swap =
        (Prod.swap ⁻¹' D).indicator fun _ ↦ (1 : ℝ) := by ext q; rfl
    have hD' : MeasurableSet (Prod.swap ⁻¹' D) := measurable_swap hD
    rw [hcomp,
      eMixedLpNorm_indicator_set hD' (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), div_one]
    rw [lintegral_Icc_split_one (b := 3) (by norm_num) (c₁ := 2) (c₂ := 1)
      (fun x hx ↦ by
        have hpre : (fun y : ℝ ↦ (y, x)) ⁻¹' (Prod.swap ⁻¹' D) = univ := by
          ext y; simp [D, show x < 1 from hx]
        rw [hpre, show ν univ = 4 by simp [ν, Real.volume_Icc],
          show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num)
      (fun x hx ↦ by
        have hpre : (fun y : ℝ ↦ (y, x)) ⁻¹' (Prod.swap ⁻¹' D) = Iio 1 := by
          ext y; simp [D, show ¬ x < 1 from hx]
        rw [hpre, show ν (Iio 1) = 1 from restrict_Icc_Iio_one (by norm_num), ENNReal.one_rpow])]
    norm_num
  rw [hlhs, hrhs, show (4 : ℝ≥0∞) = (16 : ℝ≥0∞) ^ (1 / 2 : ℝ) by
    rw [show (16 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num]
  exact ENNReal.rpow_lt_rpow (by norm_num) (by norm_num)

end Witnesses

end MeasureTheory
