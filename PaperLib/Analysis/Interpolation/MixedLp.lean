/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.ProdApproximation

/-!
# Mixed-Norm `L^q(ν₁; L^r(ν₂))` Spaces, Hölder Inequality, and Product-Simple Duality

This module develops the extended mixed-norm `L^q(ν₁; L^r(ν₂))` seminorm
`MeasureTheory.eProdLpNorm` on a product of measure spaces `(β₁, ν₁)` and `(β₂, ν₂)`, together
with its basic calculus, mixed-norm Hölder inequalities, and mixed-norm duality against
finite-measure product-simple functions (`MeasureTheory.IsProductSimpleFunc`).

## Main declarations

- `MeasureTheory.eProdLpNorm`, `MeasureTheory.eProdLpNorm_def`,
  `MeasureTheory.eProdLpNorm_diag`, `MeasureTheory.eProdLpNorm_zero`,
  `MeasureTheory.eProdLpNorm_congr_ae`, `MeasureTheory.eProdLpNorm_eq_zero_iff`,
  `MeasureTheory.eProdLpNorm_enorm`, `MeasureTheory.eProdLpNorm_smul`,
  `MeasureTheory.eProdLpNorm_const_smul_ennreal`, `MeasureTheory.eProdLpNorm_mono_enorm_ae`,
  `MeasureTheory.eProdLpNorm_mono_enorm`, `MeasureTheory.eProdLpNorm_mono_fst_of_le`,
  `MeasureTheory.eProdLpNorm_mono_fst_of_pos`, `MeasureTheory.eProdLpNorm_iSup_eq`,
  `MeasureTheory.eProdLpNorm_iSup_le`, `MeasureTheory.eProdLpNorm_le_liminf_of_ae_tendsto`,
  `MeasureTheory.eProdLpNorm_le_eProdLpNorm_rpow_mul_eProdLpNorm_rpow`.
- `MeasureTheory.lintegral_enorm_mul_le_eProdLpNorm`,
  `MeasureTheory.enorm_integral_mul_le_eProdLpNorm`: mixed-norm Hölder inequalities.
- `MeasureTheory.IsProductSimpleFunc`, `MeasureTheory.isProductSimpleFunc_def`,
  `MeasureTheory.isProductSimpleFunc_iff_sum_mul_indicator`,
  `MeasureTheory.integrableOn_prod_of_eProdLpNorm_ne_top`,
  `MeasureTheory.eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le`,
  `MeasureTheory.eProdLpNorm_eq_iSup_enorm_integral_mul_of_integrableOn_prod`,
  `MeasureTheory.eProdLpNorm_eq_iSup_enorm_integral_mul`,
  `MeasureTheory.eProdLpNorm_eq_iSup_lintegral_enorm_mul`,
  `MeasureTheory.eProdLpNorm_eq_iSup_lintegral_mul`: mixed-norm duality against
  finite-measure product-simple functions.
- `MeasureTheory.exists_isProductSimpleFunc_ne_zero`,
  `MeasureTheory.not_isProductSimpleFunc_const_one_nat`: non-vacuity and separation witnesses.

## References

* Jean-Marcel Tanoh Dje, Felix Ofori, Benoit F. Sehba, *Boundedness of the Bergman projection on
  some weighted mixed norm Lebesgue spaces of the upper-half space*, arXiv:2401.02507 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Complex Set Function
open scoped ENNReal NNReal Topology ComplexConjugate symmDiff

namespace MeasureTheory

/-! ### 1. Mixed-Norm `L^q(ν₁; L^r(ν₂))` Seminorm and Basic Calculus -/

section Basic

variable {β₁ β₂ ε ε' : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- The mixed `L^q(ν₁; L^r(ν₂))` extended seminorm of `f : β₁ × β₂ → ε`, defined as the outer
`L^q(ν₁)` seminorm of the section `L^r(ν₂)` seminorms `x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂`. -/
noncomputable def eProdLpNorm [TopologicalSpace ε] [ENorm ε] (f : β₁ × β₂ → ε) (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁

/-- Definitional unfolding of `eProdLpNorm` as an iterated `eLpNorm`. -/
theorem eProdLpNorm_def [TopologicalSpace ε] [ENorm ε] (f : β₁ × β₂ → ε) (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) :
    eProdLpNorm f q r ν₁ ν₂ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂) q ν₁ := rfl

@[simp, grind =]
theorem eProdLpNorm_zero [TopologicalSpace ε] [ESeminormedAddMonoid ε] (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) : eProdLpNorm (0 : β₁ × β₂ → ε) q r ν₁ ν₂ = 0 := by
  simp [eProdLpNorm_def]

@[simp, grind =]
theorem eProdLpNorm_fun_zero [TopologicalSpace ε] [ESeminormedAddMonoid ε] (q r : ℝ≥0∞)
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) :
    eProdLpNorm (fun _ : β₁ × β₂ ↦ (0 : ε)) q r ν₁ ν₂ = 0 := eProdLpNorm_zero q r ν₁ ν₂

@[simp, grind =]
theorem eProdLpNorm_measure_zero_left [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (f : β₁ × β₂ → ε) (q r : ℝ≥0∞) (ν₂ : Measure β₂) : eProdLpNorm f q r 0 ν₂ = 0 := by
  simp [eProdLpNorm_def]

@[simp, grind =]
theorem eProdLpNorm_measure_zero_right [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (f : β₁ × β₂ → ε) (q r : ℝ≥0∞) (ν₁ : Measure β₁) : eProdLpNorm f q r ν₁ 0 = 0 := by
  simp [eProdLpNorm_def]

/-- On the diagonal `q = r = p`, `eProdLpNorm f p p ν₁ ν₂` agrees with `eLpNorm f p (ν₁.prod ν₂)`
for jointly a.e.-strongly measurable functions. -/
theorem eProdLpNorm_diag [TopologicalSpace ε] [ContinuousENorm ε] {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SFinite ν₂] {f : β₁ × β₂ → ε} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f p p ν₁ ν₂ = eLpNorm f p (ν₁.prod ν₂) :=
  (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf).symm

/-- Functions agreeing `(ν₁.prod ν₂)`-a.e. have equal mixed seminorms when `ν₂` is s-finite. -/
theorem eProdLpNorm_congr_ae [TopologicalSpace ε] [ENorm ε] {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SFinite ν₂] {f g : β₁ × β₂ → ε} {q r : ℝ≥0∞}
    (hfg : f =ᵐ[ν₁.prod ν₂] g) : eProdLpNorm f q r ν₁ ν₂ = eProdLpNorm g q r ν₁ ν₂ :=
  eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod hfg).mono fun _ hx ↦ eLpNorm_congr_ae hx)

/-- For nonzero exponents `q, r`, a jointly a.e.-strongly measurable function has vanishing mixed
seminorm if and only if it vanishes a.e. for `ν₁.prod ν₂`. -/
theorem eProdLpNorm_eq_zero_iff [TopologicalSpace ε] [ENormedAddMonoid ε] {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SFinite ν₂] {f : β₁ × β₂ → ε} {q r : ℝ≥0∞}
    (hq : q ≠ 0) (hr : r ≠ 0) (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f q r ν₁ ν₂ = 0 ↔ f =ᵐ[ν₁.prod ν₂] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [eProdLpNorm_congr_ae h, eProdLpNorm_zero]⟩
  obtain ⟨g, hgm, hfg⟩ := hf
  have h1 : (fun x ↦ eLpNorm (fun y ↦ g (x, y)) r ν₂) =ᵐ[ν₁] 0 :=
    (eLpNorm_eq_zero_iff hq).1 (by rw [← eProdLpNorm_def, ← eProdLpNorm_congr_ae hfg]; exact h)
  have h2 : ∀ᵐ x ∂ν₁, ∀ᵐ y ∂ν₂, ‖g (x, y)‖ₑ = 0 :=
    h1.mono fun x hx ↦ ((eLpNorm_eq_zero_iff hr).1 hx).mono fun y hy ↦ by simp [hy]
  have h3 : ∀ᵐ z ∂(ν₁.prod ν₂), ‖g z‖ₑ = 0 :=
    (Measure.ae_prod_iff_ae_ae (hgm.eNorm (measurableSet_singleton 0))).2 h2
  exact hfg.trans (h3.mono fun z hz ↦ eNorm_eq_zero.1 hz)

/-- Passing to the pointwise extended norm preserves `eProdLpNorm` for jointly a.e.-strongly
measurable functions when `ν₂` is s-finite. -/
theorem eProdLpNorm_enorm [TopologicalSpace ε] [ContinuousENorm ε] {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SFinite ν₂] {f : β₁ × β₂ → ε} {q r : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm (fun z ↦ ‖f z‖ₑ) q r ν₁ ν₂ = eProdLpNorm f q r ν₁ ν₂ :=
  eLpNorm_congr_ae (hf.prodMk_left.mono fun _ hx ↦ eLpNorm_eNorm _ hx)

/-- Scalar homogeneity of `eProdLpNorm` over a normed field. -/
theorem eProdLpNorm_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : β₁ × β₂ → E) (q r : ℝ≥0∞) (ν₁ : Measure β₁) (ν₂ : Measure β₂) :
    eProdLpNorm (c • f) q r ν₁ ν₂ = ‖c‖ₑ * eProdLpNorm f q r ν₁ ν₂ := by
  have hsec : (fun x ↦ eLpNorm (fun y ↦ (c • f) (x, y)) r ν₂) =
      ‖c‖₊ • fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂ := by
    ext x
    change eLpNorm (c • fun y ↦ f (x, y)) r ν₂ = (‖c‖₊ : ℝ≥0∞) * eLpNorm (fun y ↦ f (x, y)) r ν₂
    rw [eLpNorm_const_smul, eNorm_eq_nnNorm]
  rw [eProdLpNorm_def, eProdLpNorm_def, hsec, eLpNorm_const_smul_nnreal, NNReal.eNorm_eq_coe,
    eNorm_eq_nnNorm]

/-- `ℝ≥0∞`-homogeneity of `eProdLpNorm` for jointly a.e.-measurable nonnegative functions. -/
theorem eProdLpNorm_const_smul_ennreal {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    (c : ℝ≥0∞) {f : β₁ × β₂ → ℝ≥0∞} {q r : ℝ≥0∞} (hf : AEMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm (c • f) q r ν₁ ν₂ = c * eProdLpNorm f q r ν₁ ν₂ := by
  have hfm := hf.aestronglyMeasurable
  have hsec : (fun x ↦ eLpNorm (fun y ↦ (c • f) (x, y)) r ν₂) =ᵐ[ν₁]
      fun x ↦ c * eLpNorm (fun y ↦ f (x, y)) r ν₂ :=
    hfm.prodMk_left.mono fun _ hx ↦ eLpNorm_const_mul_ennreal hx
  rw [eProdLpNorm_def, eProdLpNorm_def, eLpNorm_congr_ae hsec,
    eLpNorm_const_mul_ennreal hfm.eLpNorm_prod_right]

/-- Almost-everywhere monotonicity of `eProdLpNorm` in the extended norm. -/
theorem eProdLpNorm_mono_enorm_ae [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ENorm ε'] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : β₁ × β₂ → ε} {g : β₁ × β₂ → ε'} {q r : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (h : ∀ᵐ z ∂(ν₁.prod ν₂), ‖f z‖ₑ ≤ ‖g z‖ₑ) :
    eProdLpNorm f q r ν₁ ν₂ ≤ eProdLpNorm g q r ν₁ ν₂ := by
  refine eLpNorm_mono_eNorm_ae hf.eLpNorm_prod_right ?_
  filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod h] with x hfx hx
  simpa only [eNorm_eq_self] using eLpNorm_mono_eNorm_ae hfx hx

/-- Pointwise monotonicity of `eProdLpNorm` in the extended norm. -/
theorem eProdLpNorm_mono_enorm [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ENorm ε'] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : β₁ × β₂ → ε} {g : β₁ × β₂ → ε'} {q r : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) (h : ∀ z, ‖f z‖ₑ ≤ ‖g z‖ₑ) :
    eProdLpNorm f q r ν₁ ν₂ ≤ eProdLpNorm g q r ν₁ ν₂ :=
  eProdLpNorm_mono_enorm_ae hf (Eventually.of_forall h)

/-- Hölder monotonicity of `eProdLpNorm` in the outer exponent `q₁ ≤ q₂`. -/
theorem eProdLpNorm_mono_fst_of_le [TopologicalSpace ε] [ContinuousENorm ε]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {f : β₁ × β₂ → ε} {q₁ q₂ r : ℝ≥0∞}
    (hq : q₁ ≤ q₂) (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f q₁ r ν₁ ν₂ ≤
      ν₁ Set.univ ^ (1 / q₁.toReal - 1 / q₂.toReal) * eProdLpNorm f q₂ r ν₁ ν₂ :=
  (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.eLpNorm_prod_right).trans_eq (mul_comm _ _)

/-- Unconditional Hölder monotonicity of `eProdLpNorm` in the outer exponent for `0 < q₁ ≤ q₂`. -/
theorem eProdLpNorm_mono_fst_of_pos [TopologicalSpace ε] [ENorm ε]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} (f : β₁ × β₂ → ε) {q₁ q₂ r : ℝ≥0∞}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    eProdLpNorm f q₁ r ν₁ ν₂ ≤
      ν₁ Set.univ ^ (1 / q₁.toReal - 1 / q₂.toReal) * eProdLpNorm f q₂ r ν₁ ν₂ :=
  (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq hq₁).trans_eq (mul_comm _ _)

/-- Monotone convergence for `eProdLpNorm`: for a `(ν₁.prod ν₂)`-a.e. monotone sequence of jointly
a.e.-measurable functions `f : ℕ → β₁ × β₂ → ℝ≥0∞`, `eProdLpNorm (⨆ n, f n)` equals
`⨆ n, eProdLpNorm (f n)`. -/
theorem eProdLpNorm_iSup_eq {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : ℕ → β₁ × β₂ → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) (ν₁.prod ν₂))
    (hmono : ∀ᵐ z ∂(ν₁.prod ν₂), Monotone fun n ↦ f n z) (q r : ℝ≥0∞) :
    eProdLpNorm (fun z ↦ ⨆ n, f n z) q r ν₁ ν₂ = ⨆ n, eProdLpNorm (f n) q r ν₁ ν₂ := by
  have hsec_m : ∀ᵐ x ∂ν₁, ∀ n, AEMeasurable (fun y ↦ f n (x, y)) ν₂ :=
    ae_all_iff.2 fun n ↦ (hf n).aestronglyMeasurable.prodMk_left.mono fun _ h ↦ h.aemeasurable
  have hsec_mono := Measure.ae_ae_of_ae_prod hmono
  have hsec_eq : (fun x ↦ eLpNorm (fun y ↦ ⨆ n, f n (x, y)) r ν₂) =ᵐ[ν₁]
      fun x ↦ ⨆ n, eLpNorm (fun y ↦ f n (x, y)) r ν₂ := by
    filter_upwards [hsec_m, hsec_mono] with x hxm hxmono
    exact eLpNorm_iSup_eq_iSup_eLpNorm hxm hxmono
  have hout_mono : ∀ᵐ x ∂ν₁, Monotone fun n ↦ eLpNorm (fun y ↦ f n (x, y)) r ν₂ := by
    filter_upwards [hsec_m, hsec_mono] with x hxm hxmono m n hmn
    exact eLpNorm_mono_eNorm_ae (hxm m).aestronglyMeasurable <|
      hxmono.mono fun y hy ↦ by simpa only [eNorm_eq_self] using hy hmn
  rw [eProdLpNorm_def, eLpNorm_congr_ae hsec_eq, eLpNorm_iSup_eq_iSup_eLpNorm
    (fun n ↦ (hf n).aestronglyMeasurable.eLpNorm_prod_right.aemeasurable) hout_mono]; rfl

/-- Monotone convergence upper bound for `eProdLpNorm` on monotone measurable sequences. -/
theorem eProdLpNorm_iSup_le {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : ℕ → β₁ × β₂ → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) (q r : ℝ≥0∞) :
    eProdLpNorm (fun z ↦ ⨆ n, f n z) q r ν₁ ν₂ ≤ ⨆ n, eProdLpNorm (f n) q r ν₁ ν₂ :=
  (eProdLpNorm_iSup_eq (fun n ↦ (hf n).aemeasurable)
    (Eventually.of_forall fun z _ _ hmn ↦ hmono hmn z) q r).le

private theorem eLpNorm_liminf_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ≥0∞} (hu : ∀ k, AEMeasurable (u k) μ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ atTop.liminf fun k ↦ u k x) p μ ≤ atTop.liminf fun k ↦ eLpNorm (u k) p μ := by
  have hlm : AEMeasurable (fun x ↦ atTop.liminf fun k ↦ u k x) μ := by
    simp_rw [liminf_eq_iSup_iInf_of_nat']
    exact AEMeasurable.iSup fun N ↦ AEMeasurable.iInf fun k ↦ hu (k + N)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hlm.aestronglyMeasurable]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNorm_exponent_top hlm.aestronglyMeasurable,
      eLpNorm_exponent_top (hu _).aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm,
      eNorm_eq_self]
    exact ENNReal.essSup_liminf_le u
  · have ha : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hrp : ∀ v : ℕ → ℝ≥0∞, (atTop.liminf v) ^ p.toReal = atTop.liminf fun k ↦ v k ^ p.toReal :=
      fun v ↦ by
        simp_rw [liminf_eq_iSup_iInf_of_nat', ENNReal.iSup_rpow_of_pos ha]
        congr 1 with N; exact ENNReal.iInf_rpow_of_pos ha _
    rw [← ENNReal.rpow_le_rpow_iff ha, TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hlm, hrp]
    simp_rw [hrp, TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp (hu _)]
    exact lintegral_liminf_le' fun k ↦ (hu k).pow_const _

/-- Fatou's lemma for `eProdLpNorm`. -/
theorem eProdLpNorm_le_liminf_of_ae_tendsto [TopologicalSpace ε] [ContinuousENorm ε]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {φ : ℕ → β₁ × β₂ → ε} {ψ : β₁ × β₂ → ε}
    (hφ : ∀ k, AEStronglyMeasurable (φ k) (ν₁.prod ν₂))
    (hψ : AEStronglyMeasurable ψ (ν₁.prod ν₂))
    (htend : ∀ᵐ z ∂(ν₁.prod ν₂), Tendsto (fun k ↦ φ k z) atTop (𝓝 (ψ z))) (q r : ℝ≥0∞) :
    eProdLpNorm ψ q r ν₁ ν₂ ≤ atTop.liminf fun k ↦ eProdLpNorm (φ k) q r ν₁ ν₂ := by
  have hsec_le : ∀ᵐ x ∂ν₁, eLpNorm (fun y ↦ ψ (x, y)) r ν₂ ≤
      atTop.liminf fun k ↦ eLpNorm (fun y ↦ φ k (x, y)) r ν₂ := by
    filter_upwards [hψ.prodMk_left, ae_all_iff.2 fun k ↦ (hφ k).prodMk_left,
      Measure.ae_ae_of_ae_prod htend] with x hψx hφx htx
    rw [← eLpNorm_eNorm _ hψx,
      eLpNorm_congr_ae (htx.mono fun y hy ↦ hy.eNorm.liminf_eq.symm)]
    refine (eLpNorm_liminf_le (fun k ↦ (hφx k).eNorm) r).trans_eq ?_
    congr 1 with k; exact eLpNorm_eNorm _ (hφx k)
  exact (eLpNorm_mono_eNorm_ae hψ.eLpNorm_prod_right
    (hsec_le.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)).trans
    (eLpNorm_liminf_le (fun k ↦ (hφ k).eLpNorm_prod_right.aemeasurable) q)

/-- Logarithmic convexity of `eProdLpNorm` for `θ ∈ [0, 1]` and interpolated exponents `(q, r)`. -/
theorem eProdLpNorm_le_eProdLpNorm_rpow_mul_eProdLpNorm_rpow
    [TopologicalSpace ε] [ContinuousENorm ε] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {f : β₁ × β₂ → ε} {q₀ q₁ q r₀ r₁ r : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f q r ν₁ ν₂ ≤
      eProdLpNorm f q₀ r₀ ν₁ ν₂ ^ (1 - θ) * eProdLpNorm f q₁ r₁ ν₁ ν₂ ^ θ := by
  set A₀ : β₁ → ℝ≥0∞ := fun x ↦ eLpNorm (fun y ↦ f (x, y)) r₀ ν₂
  set A₁ : β₁ → ℝ≥0∞ := fun x ↦ eLpNorm (fun y ↦ f (x, y)) r₁ ν₂
  have hA₀ : AEStronglyMeasurable A₀ ν₁ := hf.eLpNorm_prod_right
  have hA₁ : AEStronglyMeasurable A₁ ν₁ := hf.eLpNorm_prod_right
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · rw [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hq hr; simp [hq, hr]
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · rw [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul,
      inv_inj] at hq hr; simp [hq, hr]
  have ha : 0 < 1 - θ := sub_pos.2 hθ₁
  have hq₀_div : q₀ / ENNReal.ofReal (1 - θ) * ENNReal.ofReal (1 - θ) = q₀ :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
  have hq₁_div : q₁ / ENNReal.ofReal θ * ENNReal.ofReal θ = q₁ :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hθ₀).ne' ENNReal.ofReal_ne_top
  have : ENNReal.HolderTriple (q₀ / ENNReal.ofReal (1 - θ)) (q₁ / ENNReal.ofReal θ) q := ⟨by
    rw [hq, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 ha).ne'),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 hθ₀).ne'),
      div_eq_mul_inv, div_eq_mul_inv]⟩
  calc eProdLpNorm f q r ν₁ ν₂
      ≤ eLpNorm ((fun x ↦ A₀ x ^ (1 - θ)) * fun x ↦ A₁ x ^ θ) q ν₁ :=
        eLpNorm_mono_eNorm hf.eLpNorm_prod_right fun x ↦ by
          simpa only [eNorm_eq_self, Pi.mul_apply] using
            eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hr
    _ ≤ eLpNorm (fun x ↦ A₀ x ^ (1 - θ)) (q₀ / ENNReal.ofReal (1 - θ)) ν₁ *
          eLpNorm (fun x ↦ A₁ x ^ θ) (q₁ / ENNReal.ofReal θ) ν₁ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (hA₀.eNorm.pow_const _).aestronglyMeasurable
          (hA₁.eNorm.pow_const _).aestronglyMeasurable
    _ = eProdLpNorm f q₀ r₀ ν₁ ν₂ ^ (1 - θ) * eProdLpNorm f q₁ r₁ ν₁ ν₂ ^ θ := by
        have h₀_eq := eLpNorm_eNorm_rpow A₀ hA₀ ha (p := q₀ / ENNReal.ofReal (1 - θ))
        have h₁_eq := eLpNorm_eNorm_rpow A₁ hA₁ hθ₀ (p := q₁ / ENNReal.ofReal θ)
        simp only [eNorm_eq_self, hq₀_div, hq₁_div] at h₀_eq h₁_eq
        rw [h₀_eq, h₁_eq, eProdLpNorm_def, eProdLpNorm_def]

private theorem eLpNorm_enorm_le {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] (w : α → ε) (s : ℝ≥0∞) :
    eLpNorm (fun x ↦ ‖w x‖ₑ) s μ ≤ eLpNorm w s μ := by
  by_cases h : AEStronglyMeasurable w μ
  · exact (eLpNorm_eNorm w h).le
  · simp [eLpNorm_of_not_aestronglyMeasurable h]

private theorem lintegral_enorm_mul_le_eLpNorm_mul {α ε₁ ε₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace ε₁] [ContinuousENorm ε₁]
    [TopologicalSpace ε₂] [ContinuousENorm ε₂] {p p' : ℝ≥0∞} [p.HolderConjugate p']
    (u : α → ε₁) (v : α → ε₂) :
    ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂μ ≤ eLpNorm u p μ * eLpNorm v p' μ :=
  calc ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂μ
      ≤ eLpNorm ((fun x ↦ ‖u x‖ₑ) * fun x ↦ ‖v x‖ₑ) 1 μ := by
        simpa only [Pi.mul_apply, eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := (fun x ↦ ‖u x‖ₑ) * fun x ↦ ‖v x‖ₑ) (μ := μ)
    _ ≤ eLpNorm (fun x ↦ ‖u x‖ₑ) p μ * eLpNorm (fun x ↦ ‖v x‖ₑ) p' μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ ≤ eLpNorm u p μ * eLpNorm v p' μ :=
        mul_le_mul' (eLpNorm_enorm_le u p) (eLpNorm_enorm_le v p')

/-- **Mixed-norm Hölder inequality (`lintegral` form).** -/
theorem lintegral_enorm_mul_le_eProdLpNorm [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ContinuousENorm ε'] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    (f : β₁ × β₂ → ε) (g : β₁ × β₂ → ε') :
    ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂(ν₁.prod ν₂) ≤
      eProdLpNorm f q r ν₁ ν₂ * eProdLpNorm g q' r' ν₁ ν₂ := by
  obtain ⟨m, hmm, hmu, hm_eq⟩ :=
    exists_measurable_le_lintegral_eq (ν₁.prod ν₂) fun z ↦ ‖f z‖ₑ * ‖g z‖ₑ
  calc ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂(ν₁.prod ν₂)
      = ∫⁻ x, ∫⁻ y, m (x, y) ∂ν₂ ∂ν₁ := hm_eq.trans (lintegral_prod m hmm.aemeasurable)
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ * ‖g (x, y)‖ₑ ∂ν₂ ∂ν₁ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hmu (x, y)
    _ ≤ ∫⁻ x, eLpNorm (fun y ↦ f (x, y)) r ν₂ * eLpNorm (fun y ↦ g (x, y)) r' ν₂ ∂ν₁ :=
        lintegral_mono fun x ↦ lintegral_enorm_mul_le_eLpNorm_mul _ _
    _ ≤ eProdLpNorm f q r ν₁ ν₂ * eProdLpNorm g q' r' ν₁ ν₂ := by
        simpa only [eNorm_eq_self, eProdLpNorm_def] using
          lintegral_enorm_mul_le_eLpNorm_mul
            (fun x ↦ eLpNorm (fun y ↦ f (x, y)) r ν₂)
            (fun x ↦ eLpNorm (fun y ↦ g (x, y)) r' ν₂)

/-- **Mixed-norm Hölder inequality (Bochner integral form).** -/
theorem enorm_integral_mul_le_eProdLpNorm {𝕜 : Type*} [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {q q' r r' : ℝ≥0∞}
    [q.HolderConjugate q'] [r.HolderConjugate r'] (f g : β₁ × β₂ → 𝕜) :
    ‖∫ z, f z * g z ∂(ν₁.prod ν₂)‖ₑ ≤
      eProdLpNorm f q r ν₁ ν₂ * eProdLpNorm g q' r' ν₁ ν₂ :=
  (eNorm_integral_le_lintegral_eNorm _).trans <|
    (lintegral_mono fun z ↦ by
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)] using
        ENNReal.ofReal_le_ofReal (norm_mul_le (f z) (g z))).trans
    (lintegral_enorm_mul_le_eProdLpNorm f g)

end Basic

/-! ### 2. Finite-Measure Product-Simple Functions and Mixed-Norm Duality -/

section ProductSimpleDuality

variable {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]

private noncomputable def partFunc {γ α : Type*} [AddCommMonoid α] {K : ℕ} (P : Fin K → Set γ)
    (v : Fin K → α) (x : γ) : α :=
  ∑ k, (P k).indicator (fun _ ↦ v k) x

private theorem partFunc_apply_of_mem {γ α : Type*} [AddCommMonoid α] {K : ℕ}
    {P : Fin K → Set γ} (hdisj : Pairwise (Disjoint on P)) (v : Fin K → α) {k : Fin K} {x : γ}
    (hx : x ∈ P k) : partFunc P v x = v k := by
  rw [partFunc, Finset.sum_eq_single k (fun j _ hjk ↦
    Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (hdisj hjk.symm) hx) _) (by simp)]
  simp [hx]

private theorem partFunc_apply_of_notMem {γ α : Type*} [AddCommMonoid α] {K : ℕ}
    {P : Fin K → Set γ} (v : Fin K → α) {x : γ} (hx : ∀ k, x ∉ P k) : partFunc P v x = 0 := by
  simp [partFunc, hx]

private theorem comp_partFunc {γ α δ : Type*} [AddCommMonoid α] [AddCommMonoid δ] {K : ℕ}
    {P : Fin K → Set γ} (hdisj : Pairwise (Disjoint on P)) (v : Fin K → α) {ψ : α → δ}
    (hψ : ψ 0 = 0) (x : γ) : ψ (partFunc P v x) = partFunc P (fun k ↦ ψ (v k)) x := by
  by_cases hx : ∃ k, x ∈ P k
  · obtain ⟨k, hxk⟩ := hx
    rw [partFunc_apply_of_mem hdisj v hxk, partFunc_apply_of_mem hdisj _ hxk]
  · push Not at hx; rw [partFunc_apply_of_notMem v hx, partFunc_apply_of_notMem _ hx, hψ]

private theorem partFunc_mul {γ R : Type*} [NonAssocSemiring R] {K : ℕ}
    {P : Fin K → Set γ} (hdisj : Pairwise (Disjoint on P)) (v w : Fin K → R) (x : γ) :
    partFunc P v x * partFunc P w x = partFunc P (fun k ↦ v k * w k) x := by
  by_cases hx : ∃ k, x ∈ P k
  · obtain ⟨k, hxk⟩ := hx
    rw [partFunc_apply_of_mem hdisj v hxk, partFunc_apply_of_mem hdisj w hxk,
      partFunc_apply_of_mem hdisj _ hxk]
  · push Not at hx
    rw [partFunc_apply_of_notMem v hx, partFunc_apply_of_notMem (fun k ↦ v k * w k) hx, zero_mul]

private theorem aestronglyMeasurable_partFunc {γ E : Type*} [MeasurableSpace γ] {μ : Measure γ}
    [NormedAddCommGroup E] {K : ℕ} {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k))
    (v : Fin K → E) : AEStronglyMeasurable (partFunc P v) μ := by
  rw [show partFunc P v = ∑ k : Fin K, (P k).indicator (fun _ ↦ v k) by ext x; simp [partFunc]]
  exact (Finset.stronglyMeasurable_sum _ fun k _ ↦
    stronglyMeasurable_const.indicator (hPm k)).aestronglyMeasurable

private theorem lintegral_partFunc {γ : Type*} [MeasurableSpace γ] {μ : Measure γ} {K : ℕ}
    {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k)) (u : Fin K → ℝ≥0∞) :
    ∫⁻ x, partFunc P u x ∂μ = ∑ k, u k * μ (P k) := by
  unfold partFunc
  rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hPm k)]
  exact Finset.sum_congr rfl fun k _ ↦ lintegral_indicator_const (hPm k) (u k)

private theorem memLp_partFunc {γ E : Type*} [MeasurableSpace γ] {μ : Measure γ}
    [NormedAddCommGroup E] {K : ℕ} {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k))
    (hPfin : ∀ k, μ (P k) < ∞) (v : Fin K → E) (s : ℝ≥0∞) : MemLp (partFunc P v) s μ := by
  unfold partFunc
  exact memLp_finsetSum _ fun k _ ↦
    memLp_indicator_const s (hPm k).nullMeasurableSet (v k) (Or.inr (hPfin k).ne)

private theorem mul_conj_div_norm (z : ℂ) : z * (conj z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← mul_div_assoc, show z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      simpa [sq] using Complex.mul_conj' z, ofReal_pow, sq,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

private theorem eLpNorm_partFunc_rpow_eq_sum {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {K : ℕ} {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k)) (hPfin : ∀ k, μ (P k) < ∞)
    (hdisj : Pairwise (Disjoint on P)) (v : Fin K → ℂ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ∞) :
    (eLpNorm (partFunc P v) s μ).toReal ^ s.toReal = ∑ k, ‖v k‖ ^ s.toReal * μ.real (P k) := by
  have hp : 0 < s.toReal := ENNReal.toReal_pos hs0 hs
  have heq : (eLpNorm (partFunc P v) s μ) ^ s.toReal = ∑ k, ‖v k‖ₑ ^ s.toReal * μ (P k) := by
    rw [← eLpNorm_eNorm _ (aestronglyMeasurable_partFunc hPm v),
      TauCeti.eLpNorm_rpow_eq_lintegral hs0 hs (aestronglyMeasurable_partFunc hPm v).eNorm,
      show (fun x ↦ ‖partFunc P v x‖ₑ ^ s.toReal) = partFunc P (fun k ↦ ‖v k‖ₑ ^ s.toReal) by
        ext x; exact comp_partFunc hdisj v (ψ := fun z : ℂ ↦ ‖z‖ₑ ^ s.toReal)
          (by rw [eNorm_zero, ENNReal.zero_rpow_of_pos hp]) x,
      lintegral_partFunc hPm]
  rw [ENNReal.toReal_rpow, heq, ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) (hPfin k).ne]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Measure.real]

private theorem eLpNorm_partFunc_top_le_iff {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {K : ℕ} {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k))
    (hdisj : Pairwise (Disjoint on P)) (v : Fin K → ℂ) (C : ℝ≥0∞) :
    eLpNorm (partFunc P v) ∞ μ ≤ C ↔ ∀ k, μ (P k) ≠ 0 → ‖v k‖ₑ ≤ C := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_partFunc hPm v)]
  refine ⟨fun hC k hk ↦ by_contra fun hlt ↦ ?_, fun hC ↦ ?_⟩
  · push Not at hlt
    have hae : ∀ᵐ x ∂μ, ‖partFunc P v x‖ₑ ≤ C :=
      (ae_le_eLpNormEssSup (f := partFunc P v) (μ := μ)).mono fun _ hx ↦ hx.trans hC
    have hsub : P k ⊆ {x | ¬ ‖partFunc P v x‖ₑ ≤ C} := fun x hx hle ↦
      hlt.not_ge (by simpa [partFunc_apply_of_mem hdisj v hx] using hle)
    exact hk (measure_mono_null hsub (ae_iff.1 hae))
  · let Z : Set γ := ⋃ k ∈ ({k : Fin K | μ (P k) = 0} : Set (Fin K)), P k
    have hZ : μ Z = 0 := (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun _ hk ↦ hk
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [compl_mem_ae_iff.2 hZ] with x hx
    by_cases hmem : ∃ k, x ∈ P k
    · obtain ⟨k, hxk⟩ := hmem
      rw [partFunc_apply_of_mem hdisj v hxk]
      exact hC k fun hk0 ↦ hx (Set.mem_biUnion hk0 hxk)
    · push Not at hmem; simp [partFunc_apply_of_notMem v hmem]

private theorem exists_partFunc_dual_le_one {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {K : ℕ} {P : Fin K → Set γ} (hPm : ∀ k, MeasurableSet (P k))
    (hPfin : ∀ k, μ (P k) < ∞) (hdisj : Pairwise (Disjoint on P))
    {s s' : ℝ≥0∞} [hss' : s.HolderConjugate s'] (v : Fin K → ℂ) :
    ∃ w : Fin K → ℂ, (∀ k, μ (P k) = 0 → w k = 0) ∧ eLpNorm (partFunc P w) s' μ ≤ 1 ∧
      ∑ k, v k * w k * (μ.real (P k) : ℂ) = ((eLpNorm (partFunc P v) s μ).toReal : ℂ) := by
  have hfin : eLpNorm (partFunc P v) s μ < ∞ := (memLp_partFunc hPm hPfin v s).eLpNorm_lt_top
  set N : ℝ := (eLpNorm (partFunc P v) s μ).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ N).eq_or_lt with hN0 | hN_pos
  · refine ⟨0, fun _ _ ↦ rfl, ?_, by simp [show N = 0 from hN0.symm]⟩
    rw [show partFunc P (0 : Fin K → ℂ) = 0 by ext x; simp [partFunc]]; simp
  rcases eq_or_ne s ∞ with rfl | hs_top
  · obtain rfl : s' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ s').1 rfl
    let S_pos : Finset (Fin K) := Finset.univ.filter fun k ↦ μ (P k) ≠ 0
    have hS_ne : S_pos.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : eLpNorm (partFunc P v) ∞ μ ≤ 0 := (eLpNorm_partFunc_top_le_iff hPm hdisj v 0).2
        fun k hk ↦ by
          have : k ∈ S_pos := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
          simp [h] at this
      exact hN_pos.ne' (by simp [nonpos_iff_eq_zero.1 h0])
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S_pos.exists_max_image (fun k ↦ ‖v k‖ₑ) hS_ne
    have hk₀_nz : μ (P k₀) ≠ 0 := (Finset.mem_filter.1 hk₀_mem).2
    have hnorm_eq : eLpNorm (partFunc P v) ∞ μ = ‖v k₀‖ₑ := le_antisymm
      ((eLpNorm_partFunc_top_le_iff hPm hdisj v _).2 fun k hk ↦
        hk₀_max k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))
      ((eLpNorm_partFunc_top_le_iff hPm hdisj v _).1 le_rfl k₀ hk₀_nz)
    have hvk₀_norm : ‖v k₀‖ = N := by simp only [N, hnorm_eq, toReal_eNorm]
    have hvk₀_nz : v k₀ ≠ 0 := norm_ne_zero_iff.1 (hvk₀_norm ▸ hN_pos.ne')
    have hμk₀_pos : 0 < μ.real (P k₀) := ENNReal.toReal_pos hk₀_nz (hPfin k₀).ne
    let w : Fin K → ℂ := fun k ↦
      if k = k₀ then (conj (v k₀) / (‖v k₀‖ : ℂ)) * (((μ.real (P k₀))⁻¹ : ℝ) : ℂ) else 0
    refine ⟨w, fun k hk0 ↦ by
        simp only [w]; split_ifs with h; exacts [absurd (h ▸ hk0) hk₀_nz, rfl], ?_, ?_⟩
    · rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_partFunc hPm w),
        show (fun x ↦ ‖partFunc P w x‖ₑ) = partFunc P (fun k ↦ ‖w k‖ₑ) by
          ext x; exact comp_partFunc hdisj w eNorm_zero x,
        lintegral_partFunc hPm, Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [w, hk]) (by simp)]
      have hwn : ‖w k₀‖ = (μ.real (P k₀))⁻¹ := by
        simp [w, div_self (norm_ne_zero_iff.2 hvk₀_nz), abs_of_pos hμk₀_pos]
      rw [← ofReal_norm, hwn, ENNReal.ofReal_inv_of_pos hμk₀_pos, Measure.real,
        ENNReal.ofReal_toReal (hPfin k₀).ne, ENNReal.inv_mul_cancel hk₀_nz (hPfin k₀).ne]
    · rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [w, hk]) (by simp)]
      simp only [w, ↓reduceIte]
      rw [← mul_assoc, mul_conj_div_norm, mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hμk₀_pos.ne',
        ofReal_one, mul_one, hvk₀_norm]
  · have hs0 : s ≠ 0 := hss'.ne_zero
    have hs1 : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono hs_top hss'.one_le
    have hpow_pos : 0 < N ^ (s.toReal - 1) := Real.rpow_pos_of_pos hN_pos _
    let w : Fin K → ℂ := fun k ↦ if μ (P k) = 0 then 0 else
      (conj (v k) / (‖v k‖ : ℂ)) * ((((‖v k‖ / N) ^ (s.toReal - 1)) : ℝ) : ℂ)
    refine ⟨w, fun k hk0 ↦ by simp [w, hk0], ?_, ?_⟩
    · have hscaled : eLpNorm ((N⁻¹ : ℝ) • partFunc P v) s μ ≤ 1 := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
          ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_toReal hfin.ne,
          ENNReal.inv_mul_cancel (fun h0 ↦ hN_pos.ne' (by simp [h0])) hfin.ne]
      refine (TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hs_top
        (aestronglyMeasurable_partFunc hPm w) (Eventually.of_forall fun x ↦ ?_)).trans
        (ENNReal.rpow_le_one hscaled (sub_nonneg.2 hs1))
      by_cases hx : ∃ k, x ∈ P k
      · obtain ⟨k, hxk⟩ := hx
        rw [partFunc_apply_of_mem hdisj w hxk, Pi.smul_apply, partFunc_apply_of_mem hdisj v hxk]
        simp only [w]
        split_ifs with hk0
        · rw [norm_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
        · rcases eq_or_ne (v k) 0 with hvk0 | hvk0
          · simp [hvk0, Real.rpow_nonneg]
          · have hv_pos : 0 < ‖v k‖ := norm_pos_iff.2 hvk0
            rw [norm_mul, norm_div, RCLike.norm_conj, norm_real,
              Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne', one_mul, norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hv_pos.le hN_pos.le) _),
              norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le), div_eq_inv_mul]
      · push Not at hx; rw [partFunc_apply_of_notMem w hx, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
    · have hterm : ∀ k, v k * w k * (μ.real (P k) : ℂ) =
          (((‖v k‖ ^ s.toReal * μ.real (P k)) / N ^ (s.toReal - 1) : ℝ) : ℂ) := fun k ↦ by
        simp only [w]
        split_ifs with hk0
        · simp [Measure.real, hk0]
        · rw [← mul_assoc, mul_conj_div_norm, ← ofReal_mul, ← ofReal_mul]
          congr 1
          rcases eq_or_ne (v k) 0 with hvk0 | hvk0
          · simp [hvk0, Real.zero_rpow (zero_lt_one.trans_le hs1).ne']
          · rw [Real.div_rpow (norm_nonneg _) hN_pos.le]
            have hrp : ‖v k‖ * ‖v k‖ ^ (s.toReal - 1) = ‖v k‖ ^ s.toReal := by
              rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith), add_sub_cancel]
            calc ‖v k‖ * (‖v k‖ ^ (s.toReal - 1) / N ^ (s.toReal - 1)) * μ.real (P k)
                = (‖v k‖ * ‖v k‖ ^ (s.toReal - 1)) * μ.real (P k) / N ^ (s.toReal - 1) := by ring
              _ = ‖v k‖ ^ s.toReal * μ.real (P k) / N ^ (s.toReal - 1) := by rw [hrp]
      simp_rw [hterm, ← ofReal_sum, ← Finset.sum_div,
        ← eLpNorm_partFunc_rpow_eq_sum hPm hPfin hdisj v hs0 hs_top]
      congr 1
      rw [div_eq_iff hpow_pos.ne', mul_comm N, ← Real.rpow_add_one hN_pos.ne', sub_add_cancel]

/-- A function `g : β₁ × β₂ → α` is a finite-measure product-simple function for `(ν₁, ν₂)` if it
can be written as a finite sum `∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j)` over pairwise
disjoint measurable families `A : Fin m → Set β₁` and `B : Fin n → Set β₂` of finite measure. -/
def IsProductSimpleFunc {α : Type*} [AddCommMonoid α] (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    (g : β₁ × β₂ → α) : Prop :=
  ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (c : Fin m → Fin n → α),
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, ν₁ (A i) < ∞) ∧ Pairwise (Disjoint on A) ∧
    (∀ j, MeasurableSet (B j)) ∧ (∀ j, ν₂ (B j) < ∞) ∧ Pairwise (Disjoint on B) ∧
    ∀ z, g z = ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) z

/-- Definitional unfolding of `IsProductSimpleFunc`. -/
theorem isProductSimpleFunc_def {α : Type*} [AddCommMonoid α] (ν₁ : Measure β₁)
    (ν₂ : Measure β₂) (g : β₁ × β₂ → α) :
    IsProductSimpleFunc ν₁ ν₂ g ↔
      ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (c : Fin m → Fin n → α),
        (∀ i, MeasurableSet (A i)) ∧ (∀ i, ν₁ (A i) < ∞) ∧ Pairwise (Disjoint on A) ∧
        (∀ j, MeasurableSet (B j)) ∧ (∀ j, ν₂ (B j) < ∞) ∧ Pairwise (Disjoint on B) ∧
        ∀ z, g z = ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) z := Iff.rfl

/-- Over a semiring, `IsProductSimpleFunc` is equivalent to the factored expansion
`g (x, y) = ∑ i, ∑ j, c i j * (A i).indicator 1 x * (B j).indicator 1 y`. -/
theorem isProductSimpleFunc_iff_sum_mul_indicator {R : Type*} [NonAssocSemiring R]
    (ν₁ : Measure β₁) (ν₂ : Measure β₂) (g : β₁ × β₂ → R) :
    IsProductSimpleFunc ν₁ ν₂ g ↔
      ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (c : Fin m → Fin n → R),
        (∀ i, MeasurableSet (A i)) ∧ (∀ i, ν₁ (A i) < ∞) ∧ Pairwise (Disjoint on A) ∧
        (∀ j, MeasurableSet (B j)) ∧ (∀ j, ν₂ (B j) < ∞) ∧ Pairwise (Disjoint on B) ∧
        ∀ x y, g (x, y) = ∑ i, ∑ j, c i j * (A i).indicator 1 x * (B j).indicator 1 y := by
  refine exists_congr fun m ↦ exists_congr fun n ↦ exists_congr fun A ↦ exists_congr fun B ↦
    exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have ht : ∀ i j x y, (A i ×ˢ B j).indicator (fun _ ↦ c i j) (x, y) =
      c i j * (A i).indicator 1 x * (B j).indicator 1 y := fun i j x y ↦ by
    by_cases hx : x ∈ A i <;> by_cases hy : y ∈ B j <;> simp [hx, hy]
  exact ⟨fun hg x y ↦ by simpa only [ht] using hg (x, y),
    fun hg ⟨x, y⟩ ↦ by simpa only [ht] using hg x y⟩

@[simp, grind .]
theorem isProductSimpleFunc_zero {α : Type*} [AddCommMonoid α] (ν₁ : Measure β₁)
    (ν₂ : Measure β₂) : IsProductSimpleFunc ν₁ ν₂ (0 : β₁ × β₂ → α) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
    fun _ ↦ by simp⟩

/-- A single finite-measure measurable rectangle indicator is a product-simple function. -/
theorem isProductSimpleFunc_indicator_prod {α : Type*} [AddCommMonoid α]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {A : Set β₁} {B : Set β₂} (hAm : MeasurableSet A)
    (hAfin : ν₁ A < ∞) (hBm : MeasurableSet B) (hBfin : ν₂ B < ∞) (c : α) :
    IsProductSimpleFunc ν₁ ν₂ ((A ×ˢ B).indicator fun _ ↦ c) :=
  ⟨1, 1, fun _ ↦ A, fun _ ↦ B, fun _ _ ↦ c, fun _ ↦ hAm, fun _ ↦ hAfin,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ hBm, fun _ ↦ hBfin,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ by simp⟩

private noncomputable def prodPartFunc {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (A : Fin m → Set β₁) (B : Fin n → Set β₂) (c : Fin m → Fin n → α) (z : β₁ × β₂) : α :=
  ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) z

omit [MeasurableSpace β₁] [MeasurableSpace β₂] in
private theorem prodPartFunc_eq_partFunc {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (A : Fin m → Set β₁) (B : Fin n → Set β₂) (c : Fin m → Fin n → α) (x : β₁) (y : β₂) :
    prodPartFunc A B c (x, y) = partFunc A (fun i ↦ partFunc B (c i) y) x := by
  unfold prodPartFunc partFunc
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ A i
  · rw [Set.indicator_of_mem hx]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hy : y ∈ B j <;> simp [hx, hy]
  · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]; intro j _; simp [hx]

/-- Post-composing a product-simple function with any map `ψ` satisfying `ψ 0 = 0` preserves
`IsProductSimpleFunc`. -/
theorem IsProductSimpleFunc.comp_of_map_zero {α δ : Type*} [AddCommMonoid α] [AddCommMonoid δ]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {g : β₁ × β₂ → α} (hg : IsProductSimpleFunc ν₁ ν₂ g)
    {ψ : α → δ} (hψ : ψ 0 = 0) : IsProductSimpleFunc ν₁ ν₂ (fun z ↦ ψ (g z)) := by
  obtain ⟨m, n, A, B, c, hAm, hAfin, hAdisj, hBm, hBfin, hBdisj, hg_eq⟩ := hg
  refine ⟨m, n, A, B, fun i j ↦ ψ (c i j), hAm, hAfin, hAdisj, hBm, hBfin, hBdisj, fun ⟨x, y⟩ ↦ ?_⟩
  change ψ (g (x, y)) = prodPartFunc A B (fun i j ↦ ψ (c i j)) (x, y)
  rw [hg_eq, show (∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) (x, y)) =
      prodPartFunc A B c (x, y) from rfl, prodPartFunc_eq_partFunc, prodPartFunc_eq_partFunc,
    comp_partFunc hAdisj _ hψ]
  congr 1 with i; exact comp_partFunc hBdisj (c i) hψ y

/-- Scalar multiples of product-simple functions are product-simple. -/
theorem IsProductSimpleFunc.const_smul {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {ν₁ : Measure β₁} {ν₂ : Measure β₂} {g : β₁ × β₂ → M}
    (hg : IsProductSimpleFunc ν₁ ν₂ g) (c : R) : IsProductSimpleFunc ν₁ ν₂ (c • g) :=
  hg.comp_of_map_zero (smul_zero c)

/-- Pointwise extended norms of product-simple functions are product-simple. -/
theorem IsProductSimpleFunc.eNorm {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {g : β₁ × β₂ → E} (hg : IsProductSimpleFunc ν₁ ν₂ g) :
    IsProductSimpleFunc ν₁ ν₂ (fun z ↦ ‖g z‖ₑ) :=
  hg.comp_of_map_zero eNorm_zero

/-- Every product-simple function into a measurable additive monoid is jointly measurable. -/
theorem IsProductSimpleFunc.measurable {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] {ν₁ : Measure β₁} {ν₂ : Measure β₂} {g : β₁ × β₂ → α}
    (hg : IsProductSimpleFunc ν₁ ν₂ g) : Measurable g := by
  obtain ⟨m, n, A, B, c, hAm, _, _, hBm, _, _, hg_eq⟩ := hg
  rw [funext hg_eq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator ((hAm i).prod (hBm j))

/-- Every product-simple function into a normed group is jointly a.e.-strongly measurable. -/
theorem IsProductSimpleFunc.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {g : β₁ × β₂ → E} (hg : IsProductSimpleFunc ν₁ ν₂ g)
    (μ : Measure (β₁ × β₂)) : AEStronglyMeasurable g μ := by
  obtain ⟨m, n, A, B, c, hAm, _, _, hBm, _, _, hg_eq⟩ := hg
  rw [show g = ∑ i : Fin m, ∑ j : Fin n, (A i ×ˢ B j).indicator (fun _ ↦ c i j) by
    ext z; simp [hg_eq z]]
  exact (Finset.stronglyMeasurable_sum _ fun i _ ↦ Finset.stronglyMeasurable_sum _ fun j _ ↦
    stronglyMeasurable_const.indicator ((hAm i).prod (hBm j))).aestronglyMeasurable

/-- Positive witness: `IsProductSimpleFunc` admits nonzero witnesses on `Fin 2 × Fin 2`. -/
theorem exists_isProductSimpleFunc_ne_zero :
    ∃ g : Fin 2 × Fin 2 → ℂ, IsProductSimpleFunc Measure.count Measure.count g ∧ g ≠ 0 := by
  refine ⟨(({0} : Set (Fin 2)) ×ˢ ({0} : Set (Fin 2))).indicator fun _ ↦ (1 : ℂ),
    isProductSimpleFunc_indicator_prod (.singleton 0) (by simp) (.singleton 0) (by simp) 1,
    fun h0 ↦ by simpa using congr_fun h0 (0, 0)⟩

/-- Negative witness: constant `1` on `ℕ × ℕ` with counting measure is not product-simple. -/
theorem not_isProductSimpleFunc_const_one_nat :
    ¬ IsProductSimpleFunc (Measure.count : Measure ℕ) Measure.count (fun _ : ℕ × ℕ ↦ (1 : ℂ)) := by
  rintro ⟨m, n, A, B, c, _, hAfin, _, _, _, _, hg_eq⟩
  have hU : (⋃ i, A i).Finite := Set.finite_iUnion fun i ↦ Measure.count_apply_lt_top.1 (hAfin i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset hU.toFinset
  have hxA : ∀ i, x ∉ A i := fun i hxi ↦ hx (hU.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, hxi⟩))
  have hval := hg_eq (x, 0); simp [hxA] at hval

omit [MeasurableSpace β₁] in
private theorem eLpNorm_prodPartFunc_snd {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddCommMonoid ε] {m n : ℕ} {A : Fin m → Set β₁} (hAdisj : Pairwise (Disjoint on A))
    (B : Fin n → Set β₂) (c : Fin m → Fin n → ε) (r : ℝ≥0∞) (ν₂ : Measure β₂) :
    (fun x ↦ eLpNorm (fun y ↦ prodPartFunc A B c (x, y)) r ν₂) =
      partFunc A (fun i ↦ eLpNorm (partFunc B (c i)) r ν₂) := by
  ext x
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hxi⟩ := hx
    rw [show (fun y ↦ prodPartFunc A B c (x, y)) = partFunc B (c i) by
      ext y; rw [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxi],
      partFunc_apply_of_mem hAdisj _ hxi]
  · push Not at hx
    rw [show (fun y ↦ prodPartFunc A B c (x, y)) = 0 by
      ext y; rw [prodPartFunc_eq_partFunc, partFunc_apply_of_notMem _ hx]; rfl,
      eLpNorm_zero, partFunc_apply_of_notMem _ hx]

private theorem eProdLpNorm_prodPartFunc {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddCommMonoid ε] {m n : ℕ} {A : Fin m → Set β₁} (hAdisj : Pairwise (Disjoint on A))
    (B : Fin n → Set β₂) (c : Fin m → Fin n → ε) (q r : ℝ≥0∞) (ν₁ : Measure β₁)
    (ν₂ : Measure β₂) :
    eProdLpNorm (prodPartFunc A B c) q r ν₁ ν₂ =
      eLpNorm (partFunc A (fun i ↦ eLpNorm (partFunc B (c i)) r ν₂)) q ν₁ := by
  rw [eProdLpNorm_def, eLpNorm_prodPartFunc_snd hAdisj]

private theorem eProdLpNorm_prodPartFunc_eq_real {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞) (c : Fin m → Fin n → E)
    (q r : ℝ≥0∞) :
    eProdLpNorm (prodPartFunc A B c) q r ν₁ ν₂ =
      eLpNorm (partFunc A (fun i ↦ (eLpNorm (partFunc B (c i)) r ν₂).toReal)) q ν₁ := by
  let v : Fin m → ℝ := fun i ↦ (eLpNorm (partFunc B (c i)) r ν₂).toReal
  rw [eProdLpNorm_prodPartFunc hAdisj, ← eLpNorm_eNorm _ (aestronglyMeasurable_partFunc hAm v)]
  congr 1; ext x; rw [comp_partFunc hAdisj v eNorm_zero]; congr 1 with i
  have hlt := (memLp_partFunc hBm hBfin (c i) r).eLpNorm_lt_top
  simp [v, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]

private theorem eProdLpNorm_prodPartFunc_lt_top {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hAfin : ∀ i, ν₁ (A i) < ∞)
    (hAdisj : Pairwise (Disjoint on A)) (hBm : ∀ j, MeasurableSet (B j))
    (hBfin : ∀ j, ν₂ (B j) < ∞) (c : Fin m → Fin n → E) (q r : ℝ≥0∞) :
    eProdLpNorm (prodPartFunc A B c) q r ν₁ ν₂ < ∞ := by
  rw [eProdLpNorm_prodPartFunc_eq_real hAm hAdisj hBm hBfin]
  exact (memLp_partFunc hAm hAfin _ q).eLpNorm_lt_top

private theorem lintegral_prodPartFunc {ν₁ : Measure β₁} {ν₂ : Measure β₂} {m n : ℕ}
    {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hBm : ∀ j, MeasurableSet (B j)) (u : Fin m → Fin n → ℝ≥0∞) :
    ∫⁻ z, prodPartFunc A B u z ∂(ν₁.prod ν₂) = ∑ i, ∑ j, u i j * (ν₁.prod ν₂) (A i ×ˢ B j) := by
  unfold prodPartFunc
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator ((hAm i).prod (hBm j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator ((hAm i).prod (hBm j))]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_indicator_const ((hAm i).prod (hBm j)) _

private theorem integrable_prodPartFunc {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {m n : ℕ}
    {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hAfin : ∀ i, ν₁ (A i) < ∞) (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (c : Fin m → Fin n → E) : Integrable (prodPartFunc A B c) (ν₁.prod ν₂) := by
  unfold prodPartFunc
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (hAfin i)
      (hBfin j)).ne)).integrable_indicator ((hAm i).prod (hBm j))

private theorem integral_prodPartFunc_mul {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hAfin : ∀ i, ν₁ (A i) < ∞) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (hBdisj : Pairwise (Disjoint on B)) (c d : Fin m → Fin n → ℂ) :
    ∫ z, prodPartFunc A B c z * prodPartFunc A B d z ∂(ν₁.prod ν₂) =
      ∑ i, ∑ j, c i j * d i j * ((ν₁.real (A i) * ν₂.real (B j) : ℝ) : ℂ) := by
  have hmul : ∀ z, prodPartFunc A B c z * prodPartFunc A B d z =
      ∑ i : Fin m, ∑ j : Fin n, (A i ×ˢ B j).indicator (fun _ ↦ c i j * d i j) z := fun ⟨x, y⟩ ↦ by
    change prodPartFunc A B c (x, y) * prodPartFunc A B d (x, y) =
      prodPartFunc A B (fun i j ↦ c i j * d i j) (x, y)
    rw [prodPartFunc_eq_partFunc, prodPartFunc_eq_partFunc, prodPartFunc_eq_partFunc,
      partFunc_mul hAdisj]
    congr 1 with i; exact partFunc_mul hBdisj (c i) (d i) y
  have hint : ∀ i j, Integrable ((A i ×ˢ B j).indicator fun _ ↦ c i j * d i j) (ν₁.prod ν₂) :=
    fun i j ↦ (integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (hAfin i)
      (hBfin j)).ne)).integrable_indicator ((hAm i).prod (hBm j))
  simp_rw [hmul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ ((hAm i).prod (hBm j)), Measure.real, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real, real_smul, mul_comm]

private theorem exists_prodPartFunc_dual_le_one {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hAfin : ∀ i, ν₁ (A i) < ∞) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (hBdisj : Pairwise (Disjoint on B)) {q q' r r' : ℝ≥0∞} [q.HolderConjugate q']
    [r.HolderConjugate r'] (c : Fin m → Fin n → ℂ) :
    ∃ d : Fin m → Fin n → ℂ, (∀ i j, ν₁ (A i) = 0 ∨ ν₂ (B j) = 0 → d i j = 0) ∧
      eProdLpNorm (prodPartFunc A B d) q' r' ν₁ ν₂ ≤ 1 ∧
      ∫ z, prodPartFunc A B c z * prodPartFunc A B d z ∂(ν₁.prod ν₂) =
        ((eProdLpNorm (prodPartFunc A B c) q r ν₁ ν₂).toReal : ℂ) := by
  choose u hu_zero hu_norm hu_sum using fun i ↦
    exists_partFunc_dual_le_one (s := r) (s' := r') hBm hBfin hBdisj (c i)
  let v : Fin m → ℝ := fun i ↦ (eLpNorm (partFunc B (c i)) r ν₂).toReal
  let h : Fin m → ℂ := fun i ↦ (v i : ℂ)
  obtain ⟨a, ha_zero, ha_norm, ha_sum⟩ :=
    exists_partFunc_dual_le_one (s := q) (s' := q') hAm hAfin hAdisj h
  have h_eq : eLpNorm (partFunc A h) q ν₁ = eProdLpNorm (prodPartFunc A B c) q r ν₁ ν₂ := by
    rw [eProdLpNorm_prodPartFunc_eq_real hAm hAdisj hBm hBfin,
      ← eLpNorm_eNorm _ (aestronglyMeasurable_partFunc hAm h),
      ← eLpNorm_eNorm _ (aestronglyMeasurable_partFunc hAm v)]
    congr 1; ext x
    rw [comp_partFunc hAdisj h eNorm_zero, comp_partFunc hAdisj v eNorm_zero]
    congr 1 with i; simp [h, ← ofReal_norm]
  refine ⟨fun i j ↦ a i * u i j, fun i j h0 ↦ h0.elim (fun h1 ↦ by simp [ha_zero i h1])
    (fun h2 ↦ by simp [hu_zero i j h2]), ?_, ?_⟩
  · rw [eProdLpNorm_prodPartFunc hAdisj]
    have h_meas : AEStronglyMeasurable
        (partFunc A fun i ↦ eLpNorm (partFunc B fun j ↦ a i * u i j) r' ν₂) ν₁ :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm i)).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm h_meas fun x ↦ ?_).trans ha_norm
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hxi⟩ := hx
      rw [partFunc_apply_of_mem hAdisj _ hxi, partFunc_apply_of_mem hAdisj _ hxi, eNorm_eq_self,
        show partFunc B (fun j ↦ a i * u i j) = a i • partFunc B (u i) by
          ext y; simp only [partFunc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hy : y ∈ B j <;> simp [hy],
        eLpNorm_const_smul]
      exact mul_le_of_le_one_right' (hu_norm i)
    · push Not at hx; simp [partFunc_apply_of_notMem _ hx]
  · rw [integral_prodPartFunc_mul hAm hAfin hAdisj hBm hBfin hBdisj, ← h_eq, ← ha_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [h, v]; rw [← hu_sum i, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

private def refineList {γ : Type*} (S : Set γ) : List (Set γ) → List (Set γ)
  | [] => [S]
  | X :: Xs => (refineList S Xs).map (· ∩ X) ++ (refineList S Xs).map (· \ X)

private theorem refineList_spec {γ : Type*} [MeasurableSpace γ] {S : Set γ} (hS : MeasurableSet S) :
    ∀ {L : List (Set γ)}, (∀ X ∈ L, MeasurableSet X) →
      (∀ p ∈ refineList S L, MeasurableSet p ∧ p ⊆ S) ∧
      List.Pairwise Disjoint (refineList S L) ∧
      (∀ x ∈ S, ∃ p ∈ refineList S L, x ∈ p) ∧
      (∀ Y ∈ L, ∀ p ∈ refineList S L, p ⊆ Y ∨ Disjoint p Y)
  | [], _ => ⟨fun p hp ↦ by
      simp only [refineList, List.mem_singleton] at hp; exact ⟨hp ▸ hS, hp.le⟩,
      by simp [refineList], fun x hx ↦ ⟨S, by simp [refineList], hx⟩, fun _ hY ↦ by simp at hY⟩
  | X :: Xs, hL => by
    have hX := hL X List.mem_cons_self
    obtain ⟨hsub, hdisj, hcov, hdich⟩ :=
      refineList_spec hS fun Y hY ↦ hL Y (List.mem_cons_of_mem _ hY)
    refine ⟨fun p hp ↦ ?_, ?_, fun x hx ↦ ?_, fun Y hY p hp ↦ ?_⟩
    · simp only [refineList, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨(hsub q hq).1.inter hX, Set.inter_subset_left.trans (hsub q hq).2⟩
      · exact ⟨(hsub q hq).1.diff hX, Set.sdiff_subset.trans (hsub q hq).2⟩
    · rw [refineList, List.pairwise_append]
      refine ⟨hdisj.map _ (fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left),
        hdisj.map _ (fun _ _ h ↦ h.mono Set.sdiff_subset Set.sdiff_subset), fun a ha b hb ↦ ?_⟩
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb
      exact disjoint_iff_inf_le.2 fun _ hy ↦ hy.2.2 hy.1.2
    · obtain ⟨q, hq, hxq⟩ := hcov x hx
      by_cases hxX : x ∈ X
      · exact ⟨q ∩ X, List.mem_append_left _ (List.mem_map_of_mem hq), hxq, hxX⟩
      · exact ⟨q \ X, List.mem_append_right _ (List.mem_map_of_mem hq), hxq, hxX⟩
    · simp only [refineList, List.mem_append, List.mem_map] at hp
      rcases List.mem_cons.1 hY with rfl | hYXs
      · rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        exacts [Or.inl Set.inter_subset_right, Or.inr disjoint_sdiff_self_left]
      · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact (hdich Y hYXs q hq).imp (Set.inter_subset_left.trans ·)
            (·.mono_left Set.inter_subset_left)
        · exact (hdich Y hYXs q hq).imp (Set.sdiff_subset.trans ·) (·.mono_left Set.sdiff_subset)

private theorem pairwise_get_of_listPairwise {γ : Type*} {L : List (Set γ)}
    (h : List.Pairwise Disjoint L) : Pairwise (Disjoint on L.get) := fun i j hij ↦ by
  have hp := List.pairwise_iff_get.1 h
  rcases lt_or_gt_of_ne hij with hlt | hgt; exacts [hp i j hlt, (hp j i hgt).symm]

private theorem exists_partition_prodPartFunc_l1_sub_lt {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {S₁ : Set β₁} {S₂ : Set β₂} (hS₁m : MeasurableSet S₁) (hS₁fin : ν₁ S₁ < ∞)
    (hS₂m : MeasurableSet S₂) (hS₂fin : ν₂ S₂ < ∞) {h : β₁ × β₂ → ℂ}
    (hh : Integrable h (ν₁.prod ν₂)) (hh_supp : ∀ z ∉ S₁ ×ˢ S₂, h z = 0) {ε : ℝ≥0∞}
    (hε0 : ε ≠ 0) (hε_top : ε ≠ ∞) :
    ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (b : Fin m → Fin n → ℂ),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S₁) ∧ Pairwise (Disjoint on A) ∧
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ S₂) ∧ Pairwise (Disjoint on B) ∧
      eLpNorm (fun z ↦ h z - prodPartFunc A B b z) 1 (ν₁.prod ν₂) < ε := by
  classical
  let R : Set (β₁ × β₂) := S₁ ×ˢ S₂
  have hRm : MeasurableSet R := hS₁m.prod hS₂m
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε0).ne'
  obtain ⟨s₀, hs₀_lt, _⟩ :=
    (memLp_one_iff_integrable.2 hh).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε2
  let s : SimpleFunc (β₁ × β₂) ℂ := s₀.restrict R
  have hs_lt : eLpNorm (fun z ↦ h z - s z) 1 (ν₁.prod ν₂) < ε / 2 := by
    refine (eLpNorm_mono_eNorm (hh.aestronglyMeasurable.sub s.aestronglyMeasurable)
      fun z ↦ ?_).trans_lt hs₀_lt
    by_cases hz : z ∈ R
    · simp [s, SimpleFunc.restrict_apply _ hRm, hz]
    · simp [s, SimpleFunc.restrict_apply _ hRm, hz, hh_supp z hz]
  let ρ : Measure (β₁ × β₂) := (ν₁.prod ν₂).restrict R
  have : IsFiniteMeasure ρ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.prod_prod]; exact ENNReal.mul_lt_top hS₁fin hS₂fin⟩
  let M : ℝ≥0∞ := (∑ v ∈ s.range, ‖v‖ₑ) + 1
  have hM0 : M ≠ 0 := by simp [M]
  have hMtop : M ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top, ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := (ε / 2) / M
  have hex_rect : ∀ v : ℂ, ∃ I : Finset (Set (β₁ × β₂)),
      (∀ r : Set (β₁ × β₂), ∃ a : Set β₁, MeasurableSet a ∧
        ∃ b : Set β₂, MeasurableSet b ∧ (r ∈ I → r = a ×ˢ b)) ∧
      (I : Set (Set (β₁ × β₂))).PairwiseDisjoint id ∧
      ρ (⋃₀ (I : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) < δ := fun v ↦ by
    obtain ⟨I, hIr, hId, _, hIlt⟩ := TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ
      (s.measurableSet_fiber v) (ENNReal.div_pos hε2 hMtop)
    refine ⟨I, fun r ↦ ?_, hId, hIlt⟩
    by_cases hr : r ∈ I
    · obtain ⟨a, ha, b, hb, hr_eq⟩ := hIr r hr; exact ⟨a, ha, b, hb, fun _ ↦ hr_eq⟩
    · exact ⟨∅, .empty, ∅, .empty, fun h ↦ absurd h hr⟩
  choose I hI_sides hI_disj hI_lt using hex_rect
  choose side₁ hside₁m side₂ hside₂m hside_eq using hI_sides
  let U : ℂ → Set (β₁ × β₂) → Set β₁ := fun v r ↦ side₁ v r ∩ S₁
  let V : ℂ → Set (β₁ × β₂) → Set β₂ := fun v r ↦ side₂ v r ∩ S₂
  let L₁ : List (Set β₁) := s.range.toList.flatMap fun v ↦ (I v).toList.map (U v)
  let L₂ : List (Set β₂) := s.range.toList.flatMap fun v ↦ (I v).toList.map (V v)
  let P₁ := refineList S₁ L₁; let P₂ := refineList S₂ L₂
  have hL₁m : ∀ X ∈ L₁, MeasurableSet X := by
    intro X hX; simp only [L₁, List.mem_flatMap, List.mem_map] at hX
    obtain ⟨v, _, r, _, rfl⟩ := hX; exact (hside₁m v r).inter hS₁m
  have hL₂m : ∀ Y ∈ L₂, MeasurableSet Y := by
    intro Y hY; simp only [L₂, List.mem_flatMap, List.mem_map] at hY
    obtain ⟨v, _, r, _, rfl⟩ := hY; exact (hside₂m v r).inter hS₂m
  obtain ⟨hP₁sub, hP₁disj, hP₁cov, hP₁dich⟩ := refineList_spec hS₁m hL₁m
  obtain ⟨hP₂sub, hP₂disj, hP₂cov, hP₂dich⟩ := refineList_spec hS₂m hL₂m
  let A : Fin P₁.length → Set β₁ := P₁.get; let B : Fin P₂.length → Set β₂ := P₂.get
  have hAm := fun i ↦ (hP₁sub _ (List.get_mem P₁ i)).1
  have hAsub := fun i ↦ (hP₁sub _ (List.get_mem P₁ i)).2
  have hAdisj := pairwise_get_of_listPairwise hP₁disj
  have hBm := fun j ↦ (hP₂sub _ (List.get_mem P₂ j)).1
  have hBsub := fun j ↦ (hP₂sub _ (List.get_mem P₂ j)).2
  have hBdisj := pairwise_get_of_listPairwise hP₂disj
  let b : Fin P₁.length → Fin P₂.length → ℂ := fun i j ↦
    ∑ v ∈ s.range, ∑ r ∈ I v, if A i ⊆ U v r ∧ B j ⊆ V v r then v else 0
  have hψ_eq : ∀ z, prodPartFunc A B b z =
      ∑ v ∈ s.range, (⋃₀ (I v : Set (Set (β₁ × β₂))) ∩ R).indicator (fun _ ↦ v) z := fun ⟨x, y⟩ ↦ by
    have hru : ∀ v ∈ s.range, (⋃₀ (I v : Set (Set (β₁ × β₂))) ∩ R).indicator (fun _ ↦ v) (x, y) =
        ∑ r ∈ I v, (U v r ×ˢ V v r).indicator (fun _ ↦ v) (x, y) := fun v _ ↦ by
      have hp : ∀ r ∈ I v, U v r ×ˢ V v r = r ∩ R := fun r hr ↦ by
        rw [show U v r = side₁ v r ∩ S₁ from rfl, show V v r = side₂ v r ∩ S₂ from rfl,
          ← Set.prod_inter_prod, ← hside_eq v r hr]
      by_cases hzR : (x, y) ∈ R
      · by_cases hmem : ∃ r ∈ I v, (x, y) ∈ r
        · obtain ⟨r₀, hr₀, hzr₀⟩ := hmem
          have hmemU : (x, y) ∈ ⋃₀ (I v : Set (Set (β₁ × β₂))) ∩ R :=
            ⟨Set.mem_sUnion.2 ⟨r₀, hr₀, hzr₀⟩, hzR⟩
          rw [Set.indicator_of_mem hmemU, Finset.sum_eq_single r₀ (fun r hr hne ↦ by
              have hnot : (x, y) ∉ r :=
                Disjoint.notMem_of_mem_left (hI_disj v hr₀ hr hne.symm) hzr₀
              simp [hp r hr, hnot])
            (fun h ↦ absurd hr₀ h)]
          simp [hp r₀ hr₀, hzr₀, hzR]
        · push Not at hmem
          rw [Set.indicator_of_notMem (by rintro ⟨⟨r, hr, hzr⟩, _⟩; exact hmem r hr hzr),
            Finset.sum_eq_zero fun r hr ↦ by simp [hp r hr, hmem r hr]]
      · rw [Set.indicator_of_notMem (by simp [hzR]),
          Finset.sum_eq_zero fun r hr ↦ by simp [hp r hr, hzR]]
    rw [Finset.sum_congr rfl hru]
    by_cases hzR : (x, y) ∈ R
    · obtain ⟨p₁, hp₁, hxp₁⟩ := hP₁cov x hzR.1; obtain ⟨p₂, hp₂, hyp₂⟩ := hP₂cov y hzR.2
      obtain ⟨i₀, rfl⟩ := List.mem_iff_get.1 hp₁; obtain ⟨j₀, rfl⟩ := List.mem_iff_get.1 hp₂
      rw [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxp₁,
        partFunc_apply_of_mem hBdisj _ hyp₂]
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hx_iff : A i₀ ⊆ U v r ↔ x ∈ U v r :=
        (hP₁dich _ (List.mem_flatMap.2 ⟨v, Finset.mem_toList.2 hv,
          List.mem_map_of_mem (Finset.mem_toList.2 hr)⟩) _ (List.get_mem P₁ i₀)).elim
          (fun hs ↦ ⟨fun _ ↦ hs hxp₁, fun _ ↦ hs⟩)
          (fun hd ↦ ⟨fun hs ↦ hs hxp₁, fun hxU ↦ absurd hxU (Disjoint.notMem_of_mem_left hd hxp₁)⟩)
      have hy_iff : B j₀ ⊆ V v r ↔ y ∈ V v r :=
        (hP₂dich _ (List.mem_flatMap.2 ⟨v, Finset.mem_toList.2 hv,
          List.mem_map_of_mem (Finset.mem_toList.2 hr)⟩) _ (List.get_mem P₂ j₀)).elim
          (fun hs ↦ ⟨fun _ ↦ hs hyp₂, fun _ ↦ hs⟩)
          (fun hd ↦ ⟨fun hs ↦ hs hyp₂, fun hyV ↦ absurd hyV (Disjoint.notMem_of_mem_left hd hyp₂)⟩)
      rw [hx_iff, hy_iff]; by_cases hxU : x ∈ U v r <;> by_cases hyV : y ∈ V v r <;> simp [hxU, hyV]
    · have h1 : ∀ i j, (x, y) ∉ A i ×ˢ B j := fun i j h ↦ hzR ⟨hAsub i h.1, hBsub j h.2⟩
      have h2 : ∀ v r, (x, y) ∉ U v r ×ˢ V v r := fun v r h ↦ hzR ⟨h.1.2, h.2.2⟩
      simp [prodPartFunc, h1, h2]
  have hs_sum : ∀ z, s z = ∑ v ∈ s.range, (s ⁻¹' {v} ∩ R).indicator (fun _ ↦ v) z := fun z ↦ by
    by_cases hzR : z ∈ R
    · rw [Finset.sum_eq_single (s z) (fun v _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (s.mem_range_self z) h)]; simp [hzR]
    · simp [s, SimpleFunc.restrict_apply _ hRm, hzR]
  have hdiff_lt : eLpNorm (fun z ↦ s z - prodPartFunc A B b z) 1 (ν₁.prod ν₂) ≤ ε / 2 := by
    have hbm := (integrable_prodPartFunc hAm (fun i ↦ (measure_mono (hAsub i)).trans_lt hS₁fin)
      hBm (fun j ↦ (measure_mono (hBsub j)).trans_lt hS₂fin) b).aestronglyMeasurable
    change eLpNorm (⇑s - prodPartFunc A B b) 1 (ν₁.prod ν₂) ≤ ε / 2
    rw [eLpNorm_one_eq_lintegral_eNorm (s.aestronglyMeasurable.sub hbm)]
    have hm : ∀ v, MeasurableSet ((⋃₀ (I v : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) ∩ R) := fun v ↦
      ((Set.Finite.measurableSet_sUnion (I v).finite_toSet fun r hr ↦ by
        rw [hside_eq v r hr]; exact (hside₁m v r).prod (hside₂m v r)).symmDiff
        (s.measurableSet_fiber v)).inter hRm
    calc ∫⁻ z, ‖(⇑s - prodPartFunc A B b) z‖ₑ ∂(ν₁.prod ν₂)
        ≤ ∫⁻ z, ∑ v ∈ s.range, ((⋃₀ (I v : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) ∩ R).indicator
            (fun _ ↦ ‖v‖ₑ) z ∂(ν₁.prod ν₂) := lintegral_mono fun z ↦ by
          change ‖s z - prodPartFunc A B b z‖ₑ ≤ _
          rw [hs_sum z, hψ_eq z, ← Finset.sum_sub_distrib]
          refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
          by_cases hzR : z ∈ R
          · by_cases hzI : z ∈ ⋃₀ (I v : Set (Set (β₁ × β₂))) <;> by_cases hzs : s z = v <;>
              simp [hzR, hzI, hzs, Set.mem_symmDiff]
          · simp [hzR]
      _ = ∑ v ∈ s.range, ‖v‖ₑ * ρ (⋃₀ (I v : Set (Set (β₁ × β₂))) ∆ (s ⁻¹' {v})) := by
          rw [lintegral_finsetSum _ fun v _ ↦ measurable_const.indicator (hm v)]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [lintegral_indicator_const (hm v), Measure.restrict_apply' hRm]
      _ ≤ (∑ v ∈ s.range, ‖v‖ₑ) * δ := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun v _ ↦ by gcongr; exact (hI_lt v).le
      _ ≤ M * δ := by gcongr; exact le_self_add
      _ = ε / 2 := ENNReal.mul_div_cancel hM0 hMtop
  refine ⟨P₁.length, P₂.length, A, B, b, hAm, hAsub, hAdisj, hBm, hBsub, hBdisj, ?_⟩
  have hdiff_top : eLpNorm (fun z ↦ s z - prodPartFunc A B b z) 1 (ν₁.prod ν₂) ≠ ∞ :=
    (hdiff_lt.trans_lt (ENNReal.div_lt_top hε_top (by norm_num : (2 : ℝ≥0∞) ≠ 0))).ne
  calc eLpNorm (fun z ↦ h z - prodPartFunc A B b z) 1 (ν₁.prod ν₂)
      ≤ eLpNorm (fun z ↦ h z - s z) 1 (ν₁.prod ν₂) +
          eLpNorm (fun z ↦ s z - prodPartFunc A B b z) 1 (ν₁.prod ν₂) := by
        rw [show (fun z ↦ h z - prodPartFunc A B b z) =
          (fun z ↦ h z - s z) + fun z ↦ s z - prodPartFunc A B b z by
            ext z; simp [sub_add_sub_cancel]]
        exact eLpNorm_add_le le_rfl
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_lt_of_le hdiff_top hs_lt hdiff_lt
    _ = ε := ENNReal.add_halves ε

private noncomputable def cellAvgCoeff (ν₁ : Measure β₁) (ν₂ : Measure β₂) {m n : ℕ}
    (A : Fin m → Set β₁) (B : Fin n → Set β₂) (u : β₁ × β₂ → ℂ) (i : Fin m) (j : Fin n) : ℂ :=
  if (ν₁.prod ν₂).real (A i ×ˢ B j) = 0 then 0
  else (((ν₁.prod ν₂).real (A i ×ˢ B j))⁻¹ : ℝ) • ∫ z in A i ×ˢ B j, u z ∂(ν₁.prod ν₂)

private theorem eLpNorm_one_cellAvg_le {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {m n : ℕ}
    {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hAfin : ∀ i, ν₁ (A i) < ∞) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (hBdisj : Pairwise (Disjoint on B)) {u : β₁ × β₂ → ℂ} (hu : Integrable u (ν₁.prod ν₂)) :
    eLpNorm (prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B u)) 1 (ν₁.prod ν₂) ≤
      eLpNorm u 1 (ν₁.prod ν₂) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_prodPartFunc hAm hAfin hBm hBfin
      _).aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
  have hrect : Pairwise (Disjoint on fun p : Fin m × Fin n ↦ A p.1 ×ˢ B p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    rcases ne_or_eq i₁ i₂ with hi | rfl
    · exact Disjoint.set_prod_left (hAdisj hi) _ _
    · exact Disjoint.set_prod_right (hBdisj fun hj ↦ hne (Prod.ext rfl hj)) _ _
  have hnf : (fun z ↦ ‖prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B u) z‖ₑ) =
      prodPartFunc A B (fun i j ↦ ‖cellAvgCoeff ν₁ ν₂ A B u i j‖ₑ) := by
    ext ⟨x, y⟩
    rw [prodPartFunc_eq_partFunc, prodPartFunc_eq_partFunc,
      comp_partFunc hAdisj _ (ψ := fun z : ℂ ↦ ‖z‖ₑ) eNorm_zero]
    congr 1 with i; exact comp_partFunc hBdisj _ (ψ := fun z : ℂ ↦ ‖z‖ₑ) eNorm_zero y
  calc ∫⁻ z, ‖prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B u) z‖ₑ ∂(ν₁.prod ν₂)
      = ∑ i, ∑ j, ‖cellAvgCoeff ν₁ ν₂ A B u i j‖ₑ * (ν₁.prod ν₂) (A i ×ˢ B j) := by
        rw [hnf, lintegral_prodPartFunc hAm hBm]
    _ ≤ ∑ i, ∑ j, ∫⁻ z in A i ×ˢ B j, ‖u z‖ₑ ∂(ν₁.prod ν₂) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hf : (ν₁.prod ν₂) (A i ×ˢ B j) < ∞ := by
            rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (hAfin i) (hBfin j)
          simp only [cellAvgCoeff]; split_ifs with h0
          · simp
          · have hpos : 0 < (ν₁.prod ν₂).real (A i ×ˢ B j) :=
              lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
            have hnz : (ν₁.prod ν₂) (A i ×ˢ B j) ≠ 0 := fun hz ↦ h0 (by simp [Measure.real, hz])
            rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
              ENNReal.ofReal_inv_of_pos hpos, Measure.real, ENNReal.ofReal_toReal hf.ne,
              mul_right_comm, ENNReal.inv_mul_cancel hnz hf.ne, one_mul]
            exact eNorm_integral_le_lintegral_eNorm _
    _ = ∑' p : Fin m × Fin n, ∫⁻ z in A p.1 ×ˢ B p.2, ‖u z‖ₑ ∂(ν₁.prod ν₂) := by
        rw [tsum_fintype, Fintype.sum_prod_type]
    _ = ∫⁻ z in ⋃ p : Fin m × Fin n, A p.1 ×ˢ B p.2, ‖u z‖ₑ ∂(ν₁.prod ν₂) :=
        (lintegral_iUnion (fun p : Fin m × Fin n ↦ (hAm p.1).prod (hBm p.2)) hrect _).symm
    _ ≤ ∫⁻ z, ‖u z‖ₑ ∂(ν₁.prod ν₂) := setLIntegral_le_lintegral _ _

private theorem cellAvg_prodPartFunc_ae_eq {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂]
    {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hAfin : ∀ i, ν₁ (A i) < ∞) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (hBdisj : Pairwise (Disjoint on B)) (b : Fin m → Fin n → ℂ) :
    prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B (prodPartFunc A B b)) =ᵐ[ν₁.prod ν₂]
      prodPartFunc A B b := by
  let Z : Set (β₁ × β₂) :=
    ⋃ p ∈ ({p : Fin m × Fin n | (ν₁.prod ν₂) (A p.1 ×ˢ B p.2) = 0} : Set (Fin m × Fin n)),
      A p.1 ×ˢ B p.2
  have hZ : (ν₁.prod ν₂) Z = 0 :=
    (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun _ hp ↦ hp
  filter_upwards [compl_mem_ae_iff.2 hZ] with ⟨x, y⟩ hxy
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hxi⟩ := hx
    by_cases hy : ∃ j, y ∈ B j
    · obtain ⟨j, hyj⟩ := hy
      have hf : (ν₁.prod ν₂) (A i ×ˢ B j) < ∞ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (hAfin i) (hBfin j)
      have hcell_nz : (ν₁.prod ν₂) (A i ×ˢ B j) ≠ 0 :=
        fun h0 ↦ hxy (Set.mem_biUnion (x := (i, j)) h0 ⟨hxi, hyj⟩)
      have hnz : (ν₁.prod ν₂).real (A i ×ˢ B j) ≠ 0 := (ENNReal.toReal_pos hcell_nz hf.ne).ne'
      have hfg : EqOn (prodPartFunc A B b) (fun _ ↦ b i j) (A i ×ˢ B j) := by
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        rw [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hx',
          partFunc_apply_of_mem hBdisj _ hy']
      have hint : ∫ z in A i ×ˢ B j, prodPartFunc A B b z ∂(ν₁.prod ν₂) =
          (ν₁.prod ν₂).real (A i ×ˢ B j) • b i j := by
        rw [setIntegral_congr_fun ((hAm i).prod (hBm j)) hfg, setIntegral_const]
      rw [prodPartFunc_eq_partFunc, prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxi,
        partFunc_apply_of_mem hAdisj _ hxi, partFunc_apply_of_mem hBdisj _ hyj,
        partFunc_apply_of_mem hBdisj _ hyj, cellAvgCoeff, ite_eq_right hnz, hint,
        inv_smul_smul₀ hnz]
    · push Not at hy
      simp [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxi,
        partFunc_apply_of_notMem _ hy]
  · push Not at hx; simp [prodPartFunc_eq_partFunc, partFunc_apply_of_notMem _ hx]

private theorem integral_mul_prodPartFunc_eq_cellAvg {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {m n : ℕ} {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hAfin : ∀ i, ν₁ (A i) < ∞) (hAdisj : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞) (hBdisj : Pairwise (Disjoint on B))
    {h : β₁ × β₂ → ℂ} (hh : Integrable h (ν₁.prod ν₂))
    {d : Fin m → Fin n → ℂ} (hd_zero : ∀ i j, ν₁ (A i) = 0 ∨ ν₂ (B j) = 0 → d i j = 0) :
    ∫ z, h z * prodPartFunc A B d z ∂(ν₁.prod ν₂) =
      ∫ z, prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B h) z * prodPartFunc A B d z ∂(ν₁.prod ν₂) := by
  rw [integral_prodPartFunc_mul hAm hAfin hAdisj hBm hBfin hBdisj]
  have hexp : ∀ z, h z * prodPartFunc A B d z =
      ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun z ↦ h z * d i j) z := fun z ↦ by
    simp only [prodPartFunc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hz : z ∈ A i ×ˢ B j <;> simp [hz]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hh.mul_const (d i j)).integrableOn.integrable_indicator ((hAm i).prod (hBm j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    (hh.mul_const (d i j)).integrableOn.integrable_indicator ((hAm i).prod (hBm j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator ((hAm i).prod (hBm j)), integral_mul_const]
  simp only [cellAvgCoeff]; split_ifs with h0
  · have hmz : ν₁.real (A i) * ν₂.real (B j) = 0 := by
      simpa only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul] using h0
    have hd0 : d i j = 0 := (mul_eq_zero.1 hmz).elim
      (fun h1 ↦ hd_zero i j (Or.inl (by_contra fun hnz ↦
        (ENNReal.toReal_pos hnz (hAfin i).ne).ne' h1)))
      (fun h2 ↦ hd_zero i j (Or.inr (by_contra fun hnz ↦
        (ENNReal.toReal_pos hnz (hBfin j).ne).ne' h2)))
    simp [hd0]
  · have hr : (ν₁.prod ν₂).real (A i ×ˢ B j) = ν₁.real (A i) * ν₂.real (B j) := by
      simp [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rw [real_smul, ← hr]
    have h0c : ((ν₁.prod ν₂).real (A i ×ˢ B j) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    push_cast; field_simp [h0c]

private theorem eProdLpNorm_le_of_integrable_supported_prod {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {S₁ : Set β₁} {S₂ : Set β₂} (hS₁m : MeasurableSet S₁) (hS₁fin : ν₁ S₁ < ∞)
    (hS₂m : MeasurableSet S₂) (hS₂fin : ν₂ S₂ < ∞) {q q' r r' : ℝ≥0∞}
    [q.HolderConjugate q'] [r.HolderConjugate r'] {h : β₁ × β₂ → ℂ}
    (hh : Integrable h (ν₁.prod ν₂)) (hh_supp : ∀ z ∉ S₁ ×ˢ S₂, h z = 0) {C : ℝ≥0∞}
    (hC : ∀ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂) (d : Fin m → Fin n → ℂ),
      (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ S₁) → Pairwise (Disjoint on A) →
      (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ S₂) → Pairwise (Disjoint on B) →
      eProdLpNorm (prodPartFunc A B d) q' r' ν₁ ν₂ ≤ 1 →
      ‖∫ z, h z * prodPartFunc A B d z ∂(ν₁.prod ν₂)‖ₑ ≤ C) :
    eProdLpNorm h q r ν₁ ν₂ ≤ C := by
  have hex : ∀ k : ℕ, ∃ (m n : ℕ) (A : Fin m → Set β₁) (B : Fin n → Set β₂),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S₁) ∧ Pairwise (Disjoint on A) ∧
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ S₂) ∧ Pairwise (Disjoint on B) ∧
      eLpNorm (fun z ↦ prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B h) z - h z) 1 (ν₁.prod ν₂) ≤
        2 * ((1 / 2 : ℝ≥0∞) ^ k) := fun k ↦ by
    have hk0 : ((1 / 2 : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero k (by simp)
    have hkt : ((1 / 2 : ℝ≥0∞) ^ k) ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    obtain ⟨m, n, A, B, b, hAm, hAsub, hAdisj, hBm, hBsub, hBdisj, hlt⟩ :=
      exists_partition_prodPartFunc_l1_sub_lt hS₁m hS₁fin hS₂m hS₂fin hh hh_supp hk0 hkt
    have hAfin := fun i ↦ (measure_mono (hAsub i)).trans_lt hS₁fin
    have hBfin := fun j ↦ (measure_mono (hBsub j)).trans_lt hS₂fin
    have hlin : ∀ z, prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B h) z -
        prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B (prodPartFunc A B b)) z =
          prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B (fun w ↦ h w - prodPartFunc A B b w)) z := by
      rintro ⟨x, y⟩
      by_cases hx : ∃ i, x ∈ A i
      · obtain ⟨i, hxi⟩ := hx
        by_cases hy : ∃ j, y ∈ B j
        · obtain ⟨j, hyj⟩ := hy
          simp only [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxi,
            partFunc_apply_of_mem hBdisj _ hyj, cellAvgCoeff]
          split_ifs with h0
          · simp
          · rw [integral_sub hh.integrableOn
              (integrable_prodPartFunc hAm hAfin hBm hBfin b).integrableOn, smul_sub]
        · push Not at hy; simp [prodPartFunc_eq_partFunc, partFunc_apply_of_mem hAdisj _ hxi,
            partFunc_apply_of_notMem _ hy]
      · push Not at hx; simp [prodPartFunc_eq_partFunc, partFunc_apply_of_notMem _ hx]
    have hae : (fun z ↦ prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B h) z - h z) =ᵐ[ν₁.prod ν₂]
        (fun z ↦ prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B (fun w ↦ h w - prodPartFunc A B b w)) z) +
          fun z ↦ prodPartFunc A B b z - h z :=
      (cellAvg_prodPartFunc_ae_eq hAm hAfin hAdisj hBm hBfin hBdisj b).mono fun z hz ↦ by
        simp only [Pi.add_apply, ← hlin z, hz]; ring
    refine ⟨m, n, A, B, hAm, hAsub, hAdisj, hBm, hBsub, hBdisj, ?_⟩
    calc eLpNorm (fun z ↦ prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B h) z - h z) 1 (ν₁.prod ν₂)
        = eLpNorm _ 1 (ν₁.prod ν₂) := eLpNorm_congr_ae hae
      _ ≤ eLpNorm (prodPartFunc A B (cellAvgCoeff ν₁ ν₂ A B (fun w ↦ h w - prodPartFunc A B b w)))
            1 (ν₁.prod ν₂) + eLpNorm (fun z ↦ prodPartFunc A B b z - h z) 1 (ν₁.prod ν₂) :=
          eLpNorm_add_le le_rfl
      _ ≤ eLpNorm (fun w ↦ h w - prodPartFunc A B b w) 1 (ν₁.prod ν₂) +
            eLpNorm (fun z ↦ h z - prodPartFunc A B b z) 1 (ν₁.prod ν₂) := by
          gcongr
          · exact eLpNorm_one_cellAvg_le hAm hAfin hAdisj hBm hBfin hBdisj
              (hh.sub (integrable_prodPartFunc hAm hAfin hBm hBfin b))
          · exact (eLpNorm_sub_comm (f := prodPartFunc A B b) (g := h) 1 (ν₁.prod ν₂)).le
      _ ≤ 2 * ((1 / 2 : ℝ≥0∞) ^ k) := (add_le_add hlt.le hlt.le).trans_eq (two_mul _).symm
  choose m n A B hAm hAsub hAdisj hBm hBsub hBdisj hl1 using hex
  let φ : ℕ → β₁ × β₂ → ℂ := fun k ↦ prodPartFunc (A k) (B k) (cellAvgCoeff ν₁ ν₂ (A k) (B k) h)
  have hAfin := fun k i ↦ (measure_mono (hAsub k i)).trans_lt hS₁fin
  have hBfin := fun k j ↦ (measure_mono (hBsub k j)).trans_lt hS₂fin
  have ht1 : Tendsto (fun k ↦ eLpNorm (φ k - h) 1 (ν₁.prod ν₂)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hl1
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht1).exists_seq_tendsto_ae
  refine (eProdLpNorm_le_liminf_of_ae_tendsto (fun k ↦ (integrable_prodPartFunc (hAm (ns k))
    (hAfin (ns k)) (hBm (ns k)) (hBfin (ns k)) _).aestronglyMeasurable) hh.aestronglyMeasurable
    hns q r).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_))
  obtain ⟨d, hdz, hdn, hdi⟩ := exists_prodPartFunc_dual_le_one (hAm (ns k)) (hAfin (ns k))
    (hAdisj (ns k)) (hBm (ns k)) (hBfin (ns k)) (hBdisj (ns k)) (q := q) (q' := q') (r := r)
    (r' := r') (cellAvgCoeff ν₁ ν₂ (A (ns k)) (B (ns k)) h)
  have hfin : eProdLpNorm (φ (ns k)) q r ν₁ ν₂ < ∞ :=
    eProdLpNorm_prodPartFunc_lt_top (hAm (ns k)) (hAfin (ns k)) (hAdisj (ns k))
      (hBm (ns k)) (hBfin (ns k)) (cellAvgCoeff ν₁ ν₂ (A (ns k)) (B (ns k)) h) q r
  calc eProdLpNorm (φ (ns k)) q r ν₁ ν₂
      = ‖((eProdLpNorm (φ (ns k)) q r ν₁ ν₂).toReal : ℂ)‖ₑ := by
        simp [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfin.ne]
    _ = ‖∫ z, h z * prodPartFunc (A (ns k)) (B (ns k)) d z ∂(ν₁.prod ν₂)‖ₑ := by
        rw [integral_mul_prodPartFunc_eq_cellAvg (hAm (ns k)) (hAfin (ns k)) (hAdisj (ns k))
          (hBm (ns k)) (hBfin (ns k)) (hBdisj (ns k)) hh hdz, hdi]
    _ ≤ C := hC _ _ _ _ d (hAm (ns k)) (hAsub (ns k)) (hAdisj (ns k))
        (hBm (ns k)) (hBsub (ns k)) (hBdisj (ns k)) hdn

/-- Any jointly a.e.-strongly measurable function with finite `eProdLpNorm f q r ν₁ ν₂` for
`1 ≤ q, r ≤ ∞` is integrable on every finite-measure measurable rectangle `A ×ˢ B`. -/
theorem integrableOn_prod_of_eProdLpNorm_ne_top {E : Type*} [NormedAddCommGroup E]
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SFinite ν₂] {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    {f : β₁ × β₂ → E} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hfin : eProdLpNorm f q r ν₁ ν₂ ≠ ∞) {A : Set β₁} {B : Set β₂} (hAm : MeasurableSet A)
    (hAfin : ν₁ A < ∞) (hBm : MeasurableSet B) (hBfin : ν₂ B < ∞) :
    IntegrableOn f (A ×ˢ B) (ν₁.prod ν₂) := by
  have := ENNReal.HolderConjugate.conjExponent hq
  have := ENNReal.HolderConjugate.conjExponent hr
  refine ⟨hf.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator (hAm.prod hBm)]
  let g : β₁ × β₂ → ℝ := (A ×ˢ B).indicator fun _ ↦ (1 : ℝ)
  have hpt : ∀ z, (A ×ˢ B).indicator (fun z ↦ ‖f z‖ₑ) z = ‖f z‖ₑ * ‖g z‖ₑ := fun z ↦ by
    by_cases hz : z ∈ A ×ˢ B <;> simp [g, hz]
  simp_rw [hpt]
  have hg_lt : eProdLpNorm g q.conjExponent r.conjExponent ν₁ ν₂ < ∞ := by
    rw [show g = prodPartFunc (m := 1) (n := 1) (fun _ ↦ A) (fun _ ↦ B) (fun _ _ ↦ (1 : ℝ)) by
      ext z; simp [g, prodPartFunc]]
    exact eProdLpNorm_prodPartFunc_lt_top (fun _ ↦ hAm) (fun _ ↦ hAfin)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hBm) (fun _ ↦ hBfin) _ _ _
  exact (lintegral_enorm_mul_le_eProdLpNorm (q := q) (q' := q.conjExponent)
    (r := r) (r' := r.conjExponent) f g).trans_lt (ENNReal.mul_lt_top hfin.lt_top hg_lt)

/-- **Mixed-norm norming bound by product-simple functions.** -/
theorem eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    {f : β₁ × β₂ → ℂ} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hf_loc : ∀ A B, MeasurableSet A → ν₁ A < ∞ → MeasurableSet B → ν₂ B < ∞ →
      IntegrableOn f (A ×ˢ B) (ν₁.prod ν₂)) {C : ℝ≥0∞}
    (hC : ∀ g : β₁ × β₂ → ℂ, IsProductSimpleFunc ν₁ ν₂ g →
      eProdLpNorm g q' r' ν₁ ν₂ ≤ 1 → ‖∫ z, f z * g z ∂(ν₁.prod ν₂)‖ₑ ≤ C) :
    eProdLpNorm f q r ν₁ ν₂ ≤ C := by
  let S₁ := spanningSets ν₁; let S₂ := spanningSets ν₂
  let h : ℕ → β₁ × β₂ → ℂ := fun N ↦ (S₁ N ×ˢ S₂ N).indicator f
  have hpt : (fun z ↦ ‖f z‖ₑ) = fun z ↦ ⨆ N, ‖h N z‖ₑ := by
    ext ⟨x, y⟩
    obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₁ ▸ Set.mem_univ x)
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₂ ▸ Set.mem_univ y)
    refine le_antisymm (le_iSup_of_le (max N₁ N₂) (by
      have hm : (x, y) ∈ S₁ (max N₁ N₂) ×ˢ S₂ (max N₁ N₂) :=
        ⟨monotone_spanningSets ν₁ (le_max_left _ _) hN₁,
          monotone_spanningSets ν₂ (le_max_right _ _) hN₂⟩
      simp [h, hm])) (iSup_le fun N ↦ by by_cases hz : (x, y) ∈ S₁ N ×ˢ S₂ N <;> simp [h, hz])
  rw [← eProdLpNorm_enorm hf, hpt, eProdLpNorm_iSup_eq
    (fun N ↦ (hf.indicator ((measurableSet_spanningSets ν₁ N).prod
      (measurableSet_spanningSets ν₂ N))).eNorm)
    (Eventually.of_forall fun z M N hMN ↦ by
      have hsub := Set.prod_mono (monotone_spanningSets ν₁ hMN) (monotone_spanningSets ν₂ hMN)
      dsimp only [h]; by_cases hzM : z ∈ S₁ M ×ˢ S₂ M
      · rw [Set.indicator_of_mem hzM, Set.indicator_of_mem (hsub hzM)]
      · rw [Set.indicator_of_notMem hzM, eNorm_zero]; exact zero_le)]
  refine iSup_le fun N ↦ ?_
  rw [eProdLpNorm_enorm (hf.indicator ((measurableSet_spanningSets ν₁ N).prod
    (measurableSet_spanningSets ν₂ N)))]
  refine eProdLpNorm_le_of_integrable_supported_prod (q' := q') (r' := r')
    (measurableSet_spanningSets ν₁ N) (measure_spanningSets_lt_top ν₁ N)
    (measurableSet_spanningSets ν₂ N) (measure_spanningSets_lt_top ν₂ N)
    ((hf_loc _ _ (measurableSet_spanningSets ν₁ N) (measure_spanningSets_lt_top ν₁ N)
      (measurableSet_spanningSets ν₂ N) (measure_spanningSets_lt_top ν₂ N)).integrable_indicator
      ((measurableSet_spanningSets ν₁ N).prod (measurableSet_spanningSets ν₂ N)))
    (fun z hz ↦ Set.indicator_of_notMem hz _) ?_
  intro m n A B d hAm hAsub hAdisj hBm hBsub hBdisj hdn
  have hmul : (fun z ↦ h N z * prodPartFunc A B d z) = fun z ↦ f z * prodPartFunc A B d z := by
    ext ⟨x, y⟩; by_cases hz : (x, y) ∈ S₁ N ×ˢ S₂ N
    · simp [h, hz]
    · have hnot : ∀ i j, (x, y) ∉ A i ×ˢ B j := fun i j hab ↦ hz ⟨hAsub i hab.1, hBsub j hab.2⟩
      simp [h, hz, prodPartFunc, hnot]
  rw [hmul]
  exact hC _ ⟨m, n, A, B, d, hAm, fun i ↦ (measure_mono (hAsub i)).trans_lt
    (measure_spanningSets_lt_top ν₁ N), hAdisj, hBm, fun j ↦ (measure_mono (hBsub j)).trans_lt
    (measure_spanningSets_lt_top ν₂ N), hBdisj, fun _ ↦ rfl⟩ hdn

/-- **Mixed-norm Bochner integral duality (rectangle-locally-integrable form).** -/
theorem eProdLpNorm_eq_iSup_enorm_integral_mul_of_integrableOn_prod
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    {f : β₁ × β₂ → ℂ} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hf_loc : ∀ A B, MeasurableSet A → ν₁ A < ∞ → MeasurableSet B → ν₂ B < ∞ →
      IntegrableOn f (A ×ˢ B) (ν₁.prod ν₂)) :
    eProdLpNorm f q r ν₁ ν₂ = ⨆ (g : β₁ × β₂ → ℂ) (_ : IsProductSimpleFunc ν₁ ν₂ g)
        (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ‖∫ z, f z * g z ∂(ν₁.prod ν₂)‖ₑ :=
  le_antisymm (eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le hf hf_loc
      fun g hgps hgn ↦ le_iSup_of_le g (le_iSup_of_le hgps (le_iSup_of_le hgn le_rfl)))
    (iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun hgn ↦
      (enorm_integral_mul_le_eProdLpNorm f g).trans (mul_le_of_le_one_right' hgn))

/-- **Mixed-norm Bochner integral duality.** -/
theorem eProdLpNorm_eq_iSup_enorm_integral_mul
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [hq : q.HolderConjugate q'] [hr : r.HolderConjugate r']
    {f : β₁ × β₂ → ℂ} (hf : AEStronglyMeasurable f (ν₁.prod ν₂))
    (hfin : eProdLpNorm f q r ν₁ ν₂ ≠ ∞) :
    eProdLpNorm f q r ν₁ ν₂ = ⨆ (g : β₁ × β₂ → ℂ) (_ : IsProductSimpleFunc ν₁ ν₂ g)
        (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ‖∫ z, f z * g z ∂(ν₁.prod ν₂)‖ₑ :=
  eProdLpNorm_eq_iSup_enorm_integral_mul_of_integrableOn_prod hf fun _ _ hAm hAfin hBm hBfin ↦
    integrableOn_prod_of_eProdLpNorm_ne_top hq.one_le hr.one_le hf hfin hAm hAfin hBm hBfin

private theorem iSup_min_natCast (a : ℝ≥0∞) : (⨆ K : ℕ, min a (K : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) (le_of_forall_lt fun b hb ↦ ?_)
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hb.ne_top
  exact lt_of_lt_of_le (lt_min hb hK) (le_iSup (fun K : ℕ ↦ min a (K : ℝ≥0∞)) K)

/-- **Mixed-norm `lintegral` duality against complex product-simple functions.** -/
theorem eProdLpNorm_eq_iSup_lintegral_enorm_mul {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    {f : β₁ × β₂ → ε} (hf : AEStronglyMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f q r ν₁ ν₂ = ⨆ (g : β₁ × β₂ → ℂ) (_ : IsProductSimpleFunc ν₁ ν₂ g)
        (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂(ν₁.prod ν₂) := by
  refine le_antisymm ?_ (iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun hgn ↦
    (lintegral_enorm_mul_le_eProdLpNorm f g).trans (mul_le_of_le_one_right' hgn))
  set S := ⨆ (g : β₁ × β₂ → ℂ) (_ : IsProductSimpleFunc ν₁ ν₂ g)
    (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂(ν₁.prod ν₂)
  let S₁ := spanningSets ν₁; let S₂ := spanningSets ν₂
  let u : ℕ → β₁ × β₂ → ℝ≥0∞ := fun N ↦ (S₁ N ×ˢ S₂ N).indicator fun z ↦ min ‖f z‖ₑ (N : ℝ≥0∞)
  have hum : ∀ N, AEMeasurable (u N) (ν₁.prod ν₂) := fun N ↦
    (hf.eNorm.min aemeasurable_const).indicator
      ((measurableSet_spanningSets ν₁ N).prod (measurableSet_spanningSets ν₂ N))
  have hmono : Monotone u := fun M N hMN z ↦ by
    have hs := Set.prod_mono (monotone_spanningSets ν₁ hMN) (monotone_spanningSets ν₂ hMN)
    dsimp only [u]
    by_cases hzM : z ∈ S₁ M ×ˢ S₂ M
    · rw [Set.indicator_of_mem hzM, Set.indicator_of_mem (hs hzM)]
      exact min_le_min_left _ (Nat.cast_le (α := ℝ≥0∞).2 hMN)
    · rw [Set.indicator_of_notMem hzM]; exact zero_le
  have hui : (fun z ↦ ⨆ N, u N z) = fun z ↦ ‖f z‖ₑ := by
    ext ⟨x, y⟩
    refine le_antisymm (iSup_le fun N ↦ by by_cases hz : (x, y) ∈ S₁ N ×ˢ S₂ N <;> simp [u, hz]) ?_
    obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₁ ▸ Set.mem_univ x)
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.1 (iUnion_spanningSets ν₂ ▸ Set.mem_univ y)
    rw [← iSup_min_natCast ‖f (x, y)‖ₑ]
    refine iSup_le fun K ↦ le_iSup_of_le (max (max N₁ N₂) K) ?_
    have hm : (x, y) ∈ S₁ (max (max N₁ N₂) K) ×ˢ S₂ (max (max N₁ N₂) K) :=
      ⟨monotone_spanningSets ν₁ ((le_max_left _ _).trans (le_max_left _ _)) hN₁,
        monotone_spanningSets ν₂ ((le_max_right _ _).trans (le_max_left _ _)) hN₂⟩
    simp only [u, Set.indicator_of_mem hm]
    exact min_le_min_left _ (Nat.cast_le (α := ℝ≥0∞).2 (le_max_right _ _))
  rw [← eProdLpNorm_enorm hf, ← hui,
    eProdLpNorm_iSup_eq hum (Eventually.of_forall fun z _ _ h ↦ hmono h z)]
  refine iSup_le fun N ↦ ?_
  let hN : β₁ × β₂ → ℂ := fun z ↦ ((u N z).toReal : ℂ)
  have hlt : ∀ z, u N z < ∞ := fun z ↦ by
    by_cases hz : z ∈ S₁ N ×ˢ S₂ N
    · simp only [u, Set.indicator_of_mem hz]
      exact (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)
    · simp [u, hz]
  have heq : u N = fun z ↦ ‖hN z‖ₑ := by
    ext z; simp [hN, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hlt z).ne]
  have hint : Integrable hN (ν₁.prod ν₂) := by
    refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hum N).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← heq]
    refine (lintegral_mono fun z ↦ Set.indicator_mono (fun _ ↦ min_le_right _ _) z).trans_lt ?_
    rw [lintegral_indicator_const ((measurableSet_spanningSets ν₁ N).prod
      (measurableSet_spanningSets ν₂ N)), Measure.prod_prod]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N)
      (ENNReal.mul_lt_top (measure_spanningSets_lt_top ν₁ N) (measure_spanningSets_lt_top ν₂ N))
  rw [heq, eProdLpNorm_enorm hint.aestronglyMeasurable]
  refine eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le (q' := q') (r' := r')
    hint.aestronglyMeasurable (fun _ _ _ _ _ _ ↦ hint.integrableOn) fun g hgps hgn ↦ ?_
  calc ‖∫ z, hN z * g z ∂(ν₁.prod ν₂)‖ₑ
      ≤ ∫⁻ z, u N z * ‖g z‖ₑ ∂(ν₁.prod ν₂) := (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (by congr 1 with z; rw [eNorm_mul, ← congr_fun heq z])
    _ ≤ ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ ∂(ν₁.prod ν₂) := lintegral_mono fun z ↦ by
        gcongr; by_cases hz : z ∈ S₁ N ×ˢ S₂ N <;> simp [u, hz]
    _ ≤ S := le_iSup_of_le g (le_iSup_of_le hgps (le_iSup_of_le hgn le_rfl))

/-- **Mixed-norm nonnegative `lintegral` duality.** -/
theorem eProdLpNorm_eq_iSup_lintegral_mul
    {ν₁ : Measure β₁} {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {q q' r r' : ℝ≥0∞} [q.HolderConjugate q'] [r.HolderConjugate r']
    {f : β₁ × β₂ → ℝ≥0∞} (hf : AEMeasurable f (ν₁.prod ν₂)) :
    eProdLpNorm f q r ν₁ ν₂ = ⨆ (g : β₁ × β₂ → ℝ≥0∞) (_ : IsProductSimpleFunc ν₁ ν₂ g)
        (_ : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1), ∫⁻ z, f z * g z ∂(ν₁.prod ν₂) := by
  refine le_antisymm ?_ (iSup_le fun g ↦ iSup_le fun _ ↦ iSup_le fun hgn ↦ by
    simpa only [eNorm_eq_self] using
      (lintegral_enorm_mul_le_eProdLpNorm f g).trans (mul_le_of_le_one_right' hgn))
  rw [eProdLpNorm_eq_iSup_lintegral_enorm_mul (q' := q') (r' := r') hf.aestronglyMeasurable]
  refine iSup_le fun g ↦ iSup_le fun hgps ↦ iSup_le fun hgn ↦ ?_
  have hgn' : eProdLpNorm (fun z ↦ ‖g z‖ₑ) q' r' ν₁ ν₂ ≤ 1 := by
    rwa [eProdLpNorm_enorm (hgps.aestronglyMeasurable _)]
  refine le_trans ?_ (le_iSup_of_le (fun z ↦ ‖g z‖ₑ) (le_iSup_of_le hgps.eNorm
    (le_iSup_of_le hgn' le_rfl)))
  simp

end ProductSimpleDuality

end MeasureTheory
