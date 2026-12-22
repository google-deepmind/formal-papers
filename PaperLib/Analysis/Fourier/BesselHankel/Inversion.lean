/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Pointwise 1D Hankel Inversion and the Abel–Cosine Projection-Slice Formula

Establishes pointwise inversion for the one-dimensional unitary Hankel integral transform
`hankelIntegral1D` (`0 ≤ α`) and the classical scale-`2` `Real.besselJ` Hankel transform
`besselHankelTransform2` (`-1 / 2 ≤ ν`), together with the Sonine–Poisson–Abel fractional cosine
integral and projection-slice recovery formula (`-1 / 2 < ν`), positive Gaussian witnesses, and
critical-endpoint sharpness at `ν = -1 / 2`:

* **Open-positivity upgrade and continuity**: combining `isOpenPosMeasure_besselMeasure1DSub`
  (from `PaperLib.Analysis.Fourier.BesselHankel.Measure`) with continuity upgrades
  `besselMeasure1DSub α`-a.e. equality on `PosHalfLine` to pointwise equality on `Set.Ioi 0`
  (`eqOn_Ioi_of_ae_eq_besselMeasure1DSub`) and `Set.Ici 0`
  (`eqOn_Ici_of_ae_eq_besselMeasure1DSub`). For `0 ≤ α` and `f ∈ L¹(besselMeasure1D α)`,
  `continuousOn_hankelIntegral1D` proves continuity of `hankelIntegral1D α f` on `Set.Ici 0` via
  `continuousOn_hankelKernel1D`, `abs_hankelKernel1D_le_const`, and dominated convergence.
* **Pointwise 1D unitary Hankel inversion (`0 ≤ α`)**: `hankelIntegral1D_hankelIntegral1D_eq` (and
  its `[0, ∞)` boundary extension, bounded-`L¹` corollaries, and real-valued specializations)
  proves `hankelIntegral1D α (hankelIntegral1D α f) x = f x` for every `x > 0`.
* **Scale-`2` `Real.besselJ` Hankel transform and inversion**: defines `besselHankelTransform2`,
  relates it to `hankelIntegral1D (2 * ν + 1)` (`besselHankelTransform2_eq_hankelIntegral1D`), and
  proves `four_mul_integral_besselHankelTransform2` for `-1 / 2 ≤ ν`.
* **Sonine–Poisson–Abel cosine integral and projection-slice recovery**: proves
  `integrableOn_abelCosineKernel`, `integral_abelCosineKernel_mul_cos`, and Fubini recovery
  `abel_recovery_of_even_cosine_hankel` for `-1 / 2 < ν`.
* **Positive and negative witnesses**: closed-form Gaussian witness
  `besselHankelTransform2_exp_neg_mul_sq` instantiating both
  `four_mul_integral_besselHankelTransform2` and `abel_recovery_of_even_cosine_hankel`, and
  endpoint non-integrability `not_integrableOn_abelCosineKernel_neg_half` at `ν = -1 / 2`.

## Main declarations

* `MeasureTheory.eqOn_Ioi_of_ae_eq_besselMeasure1DSub`,
  `MeasureTheory.eqOn_Ici_of_ae_eq_besselMeasure1DSub`,
  `MeasureTheory.integrable_besselMeasure1DSub_iff_integrableOn`,
  `MeasureTheory.memLp_two_besselMeasure1DSub_of_integrableOn_of_bound`.
* `MeasureTheory.norm_hankelIntegral1D_le`, `MeasureTheory.continuousOn_hankelIntegral1D`.
* `MeasureTheory.hankelIntegral1D_hankelIntegral1D_eq`,
  `MeasureTheory.hankelIntegral1D_hankelIntegral1D_eq_of_continuousOn_Ici`,
  `MeasureTheory.hankelIntegral1D_hankelIntegral1D_eq_of_bound`,
  `MeasureTheory.hankelIntegral1D_hankelIntegral1D_real_eq`.
* `MeasureTheory.besselHankelTransform2`, `MeasureTheory.besselHankelTransform2_def`,
  `MeasureTheory.besselHankelTransform2_eq_hankelIntegral1D`,
  `MeasureTheory.continuousOn_besselHankelTransform2`,
  `MeasureTheory.four_mul_integral_besselHankelTransform2`,
  `MeasureTheory.four_mul_integral_besselHankelTransform2_of_bound`.
* `MeasureTheory.integrableOn_abelCosineKernel`, `MeasureTheory.integral_abelCosineKernel_mul_cos`,
  `MeasureTheory.abel_recovery_of_even_cosine_hankel`,
  `MeasureTheory.abel_recovery_of_even_cosine_hankel_of_bound`.
* `MeasureTheory.besselHankelTransform2_exp_neg_mul_sq`,
  `MeasureTheory.four_mul_integral_besselHankelTransform2_exp_neg_mul_sq`,
  `MeasureTheory.abel_recovery_exp_neg_mul_sq`,
  `MeasureTheory.not_integrableOn_abelCosineKernel_neg_half`.

## References

* Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, Efim Pelinovsky,
  *Separation of the initial conditions in the inverse problem for 1D non-linear tsunami wave
  run-up theory*, arXiv:2502.07793 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Open-Positivity Upgrade, `L¹`–`L²` Bridges, and Continuity of `hankelIntegral1D` -/

/-- Two continuous functions on `(0, ∞)` that agree `besselMeasure1DSub α`-almost everywhere
(`-1 < α`) coincide at every `x > 0`. -/
theorem eqOn_Ioi_of_ae_eq_besselMeasure1DSub {E : Type*} [TopologicalSpace E] [T2Space E]
    {α : ℝ} (hα : -1 < α) {f₁ f₂ : ℝ → E}
    (hf₁ : ContinuousOn f₁ (Set.Ioi 0)) (hf₂ : ContinuousOn f₂ (Set.Ioi 0))
    (hae : (fun x : PosHalfLine ↦ f₁ x.val) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ f₂ x.val) :
    Set.EqOn f₁ f₂ (Set.Ioi 0) := by
  have := isOpenPosMeasure_besselMeasure1DSub hα
  have hc₁ : Continuous fun x : PosHalfLine ↦ f₁ x.val :=
    hf₁.comp_continuous continuous_subtypeVal fun x ↦ x.prop
  have hc₂ : Continuous fun x : PosHalfLine ↦ f₂ x.val :=
    hf₂.comp_continuous continuous_subtypeVal fun x ↦ x.prop
  have hfun : (fun x : PosHalfLine ↦ f₁ x.val) = fun x : PosHalfLine ↦ f₂ x.val :=
    (hc₁.ae_eq_iff_eq (besselMeasure1DSub α) hc₂).mp hae
  intro x hx
  exact congrFun hfun ⟨x, hx⟩

/-- Two continuous functions on `[0, ∞)` that agree `besselMeasure1DSub α`-almost everywhere on
`PosHalfLine` (`-1 < α`) coincide at every `x ≥ 0`. -/
theorem eqOn_Ici_of_ae_eq_besselMeasure1DSub {E : Type*} [TopologicalSpace E] [T2Space E]
    {α : ℝ} (hα : -1 < α) {f₁ f₂ : ℝ → E}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hae : (fun x : PosHalfLine ↦ f₁ x.val) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ f₂ x.val) :
    Set.EqOn f₁ f₂ (Set.Ici 0) := by
  have hIoi : Set.EqOn f₁ f₂ (Set.Ioi 0) :=
    eqOn_Ioi_of_ae_eq_besselMeasure1DSub hα (hf₁.mono Ioi_subset_Ici_self)
      (hf₂.mono Ioi_subset_Ici_self) hae
  exact hIoi.of_subset_closure hf₁ hf₂ Ioi_subset_Ici_self (by rw [closure_Ioi])

private lemma measurable_besselDensity1D' (α : ℝ) :
    Measurable fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0 :=
  Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)) measurable_const

private lemma volume_restrict_Ioi_absolutelyContinuous_besselMeasure1D (α : ℝ) :
    volume.restrict (Set.Ioi (0 : ℝ)) ≪ besselMeasure1D α := by
  intro s hs
  let u : Set ℝ := toMeasurable (besselMeasure1D α) s
  have hu_meas : MeasurableSet u := measurableSet_toMeasurable (besselMeasure1D α) s
  have hu_zero : besselMeasure1D α u = 0 := by rw [measure_toMeasurable, hs]
  let v : Set ℝ := u ∩ Set.Ioi (0 : ℝ)
  have hv_meas : MeasurableSet v := hu_meas.inter measurableSet_Ioi
  have hv_zero : besselMeasure1D α v = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans hu_zero.le)
  rw [besselMeasure1D_def, withDensity_apply _ hv_meas,
    setLIntegral_eq_zero_iff hv_meas (measurable_besselDensity1D' α)] at hv_zero
  have hv_vol : volume v = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∉ v := by
      filter_upwards [hv_zero] with x h0 hxv
      have hx0 : 0 < x := hxv.2
      have h0' := h0 hxv
      simp only [ite_eq_left hx0] at h0'
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx0 α)).ne' h0'
    simpa [not_not] using ae_iff.mp hae
  rw [Measure.restrict_apply' measurableSet_Ioi]
  exact nonpos_iff_eq_zero.mp ((measure_mono (Set.inter_subset_inter_left _
    (subset_toMeasurable (besselMeasure1D α) s))).trans hv_vol.le)

private lemma ae_restrict_Ioi_of_ae_eq_besselMeasure1DSub {α : ℝ}
    {f₁ : PosHalfLine → ℂ} {f₂ : ℝ → ℂ}
    (hae : f₁ =ᵐ[besselMeasure1DSub α] fun x : PosHalfLine ↦ f₂ x.val) :
    (fun x : ℝ ↦ if hx : 0 < x then f₁ ⟨x, hx⟩ else 0) =ᵐ[volume.restrict (Set.Ioi 0)] f₂ := by
  let bad : Set PosHalfLine := {x : PosHalfLine | f₁ x ≠ f₂ x.val}
  have hbad0 : besselMeasure1DSub α bad = 0 := hae
  let U : Set PosHalfLine := toMeasurable (besselMeasure1DSub α) bad
  have hU_meas : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU0 : besselMeasure1DSub α U = 0 := by rw [measure_toMeasurable, hbad0]
  have him0 : besselMeasure1D α (Subtype.val '' U) = 0 := by
    rwa [← besselMeasure1DSub_apply α hU_meas]
  have hvol0 : volume.restrict (Set.Ioi 0) (Subtype.val '' U) = 0 :=
    volume_restrict_Ioi_absolutelyContinuous_besselMeasure1D α him0
  filter_upwards [ae_restrict_mem measurableSet_Ioi, compl_mem_ae_iff.mpr hvol0] with x hx hxU
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [dite_eq_left hx0]
  by_contra hne
  exact hxU ⟨⟨x, hx⟩, subset_toMeasurable _ bad hne, rfl⟩

private lemma hankelIntegral1D_congr_ae_besselMeasure1DSub {α : ℝ}
    {f₁ : PosHalfLine → ℂ} {f₂ : ℝ → ℂ}
    (hae : f₁ =ᵐ[besselMeasure1DSub α] fun x : PosHalfLine ↦ f₂ x.val) (ξ : ℝ) :
    hankelIntegral1D α (fun x ↦ if hx : 0 < x then f₁ ⟨x, hx⟩ else 0) ξ =
      hankelIntegral1D α f₂ ξ := by
  rw [hankelIntegral1D_def, hankelIntegral1D_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_Ioi_of_ae_eq_besselMeasure1DSub hae] with x hx
  rw [hx]

/-- Exact equivalence between `L¹(besselMeasure1DSub α)` and power-weighted `IntegrableOn` on
`(0, ∞)`. -/
theorem integrable_besselMeasure1DSub_iff_integrableOn {α : ℝ} {f : ℝ → ℂ} :
    Integrable (fun x : PosHalfLine ↦ f x.val) (besselMeasure1DSub α) ↔
      IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume := by
  change Integrable (f ∘ Subtype.val) (besselMeasure1DSub α) ↔ _
  rw [← (MeasurableEmbedding.subtypeVal measurableSet_Ioi).integrable_map_iff,
    map_coe_besselMeasure1DSub α, besselMeasure1D_def,
    integrable_withDensity_iff_integrable_smul' (measurable_besselDensity1D' α)
      (ae_of_all _ fun x ↦ by split_ifs <;> simp [ENNReal.ofReal_lt_top])]
  have hind : (fun x : ℝ ↦ ((if 0 < x then ENNReal.ofReal (x ^ α) else 0).toReal) • f x) =
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) := by
    ext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ite_eq_left hx,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le α), Complex.real_smul, mul_comm]
    · rw [Set.indicator_of_notMem (by simpa using hx), ite_eq_right hx,
        ENNReal.toReal_zero, zero_smul]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]

/-- Bounded functions in `L¹(besselMeasure1DSub α)` automatically belong to
`L²(besselMeasure1DSub α)`. -/
theorem memLp_two_besselMeasure1DSub_of_integrableOn_of_bound {α : ℝ} {f : ℝ → ℂ} {M : ℝ}
    (hf_int : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    (hM : ∀ x ∈ Set.Ioi (0 : ℝ), ‖f x‖ ≤ M) :
    MemLp (fun x : PosHalfLine ↦ f x.val) 2 (besselMeasure1DSub α) := by
  have hf1 : Integrable (fun x : PosHalfLine ↦ f x.val) (besselMeasure1DSub α) :=
    integrable_besselMeasure1DSub_iff_integrableOn.mpr hf_int
  have hM0 : 0 ≤ M := (norm_nonneg (f 1)).trans (hM 1 (Set.mem_Ioi.mpr zero_lt_one))
  rw [memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable]
  refine (hf1.norm.const_mul M).mono' (hf1.norm.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM x.val x.prop) (norm_nonneg _)

/-- Uniform `L^∞` bound on `hankelIntegral1D α f` over `[0, ∞)` when `0 ≤ α` and
`f ∈ L¹(besselMeasure1D α)`. -/
theorem norm_hankelIntegral1D_le {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖hankelIntegral1D α f ξ‖ ≤
      (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), ‖f x * ((x ^ α : ℝ) : ℂ)‖ := by
  set Ck : ℝ := (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
  rw [hankelIntegral1D_def]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)‖ ≤
        Ck * ‖f x * ((x ^ α : ℝ) : ℂ)‖ := fun x hx ↦ by
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_hankelKernel1D_le_const hα (mul_nonneg hx0 hξ))
      (norm_nonneg _)
  have hsm_kern : AEStronglyMeasurable
      (fun x : ℝ ↦ (hankelKernel1D α (x * ξ) : ℂ)) (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_hankelKernel1D α).comp (measurable_id.mul_const ξ))).aestronglyMeasurable
  have hsm : AEStronglyMeasurable
      (fun x : ℝ ↦ f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    (hf.aestronglyMeasurable.mul hsm_kern).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hint_k : IntegrableOn
      (fun x : ℝ ↦ ‖f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)‖)
      (Set.Ioi 0) volume :=
    (hf.norm.const_mul Ck).mono' hsm.norm
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x hx)
  calc ‖∫ x in Set.Ioi (0 : ℝ), f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          ‖f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), Ck * ‖f x * ((x ^ α : ℝ) : ℂ)‖ :=
        setIntegral_mono_on hint_k (hf.norm.const_mul Ck) measurableSet_Ioi hpt
    _ = Ck * ∫ x in Set.Ioi (0 : ℝ), ‖f x * ((x ^ α : ℝ) : ℂ)‖ := integral_const_mul Ck _

/-- **Continuity of `hankelIntegral1D`** on `[0, ∞)` for `0 ≤ α` and `f ∈ L¹(besselMeasure1D α)`. -/
theorem continuousOn_hankelIntegral1D {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume) :
    ContinuousOn (hankelIntegral1D α f) (Set.Ici 0) := by
  set Ck : ℝ := (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
  let F : ℝ → ℝ → ℂ := fun ξ x ↦ f x * (hankelKernel1D α (x * ξ) : ℂ) * ((x ^ α : ℝ) : ℂ)
  have hF_eq : hankelIntegral1D α f = fun ξ ↦ ∫ x in Set.Ioi (0 : ℝ), F ξ x := by
    ext ξ; exact hankelIntegral1D_def α f ξ
  rw [hF_eq]
  refine continuousOn_of_dominated (bound := fun x ↦ Ck * ‖f x * ((x ^ α : ℝ) : ℂ)‖) ?_ ?_
    (hf.norm.const_mul Ck) ?_
  · intro ξ _
    have hk : AEStronglyMeasurable (fun x : ℝ ↦ (hankelKernel1D α (x * ξ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_hankelKernel1D α).comp (measurable_id.mul_const ξ))).aestronglyMeasurable
    exact (hf.aestronglyMeasurable.mul hk).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, F]; ring)
  · intro ξ hξ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [F]
    rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_hankelKernel1D_le_const hα (mul_nonneg (Set.mem_Ioi.mp hx).le (Set.mem_Ici.mp hξ)))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hkern_cont : ContinuousOn (fun ξ : ℝ ↦ (hankelKernel1D α (x * ξ) : ℂ)) (Set.Ici 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_hankelKernel1D α).comp (continuous_const.mul continuous_id).continuousOn
          fun ξ hξ ↦ mul_nonneg hx0 (Set.mem_Ici.mp hξ))
        (Set.mapsTo_univ _ _)
    exact (continuousOn_const.mul hkern_cont).mul continuousOn_const

/-! ### 2. Pointwise 1D Unitary Hankel Inversion (`0 ≤ α`) -/

private lemma hankelIntegral1D_hankelIntegral1D_ae_eq {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ}
    (hf_int : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    (hf_L2 : MemLp (fun x : PosHalfLine ↦ f x.val) 2 (besselMeasure1DSub α))
    (hHf_int : IntegrableOn (fun ξ ↦ hankelIntegral1D α f ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume) :
    (fun x : PosHalfLine ↦ hankelIntegral1D α (hankelIntegral1D α f) x.val) =ᵐ[
        besselMeasure1DSub α]
      fun x : PosHalfLine ↦ f x.val := by
  have hα' : -1 < α := by linarith
  let f_Lp : Lp ℂ 2 (besselMeasure1DSub α) := hf_L2.toLp (fun x : PosHalfLine ↦ f x.val)
  have hf_coe : (f_Lp : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ f x.val := hf_L2.coeFn_toLp
  have hf1 : Integrable (f_Lp : PosHalfLine → ℂ) (besselMeasure1DSub α) :=
    (integrable_besselMeasure1DSub_iff_integrableOn.mpr hf_int).congr hf_coe.symm
  let g_Lp : Lp ℂ 2 (besselMeasure1DSub α) := hankelTransform1D α hα' f_Lp
  have hg_coe : (g_Lp : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦ hankelIntegral1D α f ξ.val := by
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_nonneg hα f_Lp hf1] with ξ hξ
    rw [hξ, hankelIntegral1D_congr_ae_besselMeasure1DSub hf_coe ξ.val]
  have hg1 : Integrable (g_Lp : PosHalfLine → ℂ) (besselMeasure1DSub α) :=
    (integrable_besselMeasure1DSub_iff_integrableOn.mpr hHf_int).congr hg_coe.symm
  have hinv_ae : (hankelTransform1D α hα' g_Lp : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ hankelIntegral1D α (hankelIntegral1D α f) x.val := by
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_nonneg hα g_Lp hg1] with x hx
    rw [hx, hankelIntegral1D_congr_ae_besselMeasure1DSub hg_coe x.val]
  have hinv_eq : hankelTransform1D α hα' g_Lp = f_Lp := hankelTransform1D_involutive hα' f_Lp
  exact hinv_ae.symm.trans (hinv_eq ▸ hf_coe)

/-- **Pointwise 1D unitary Hankel inversion** on `(0, ∞)` (`0 ≤ α`). -/
theorem hankelIntegral1D_hankelIntegral1D_eq {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    (hf_L2 : MemLp (fun x : PosHalfLine ↦ f x.val) 2 (besselMeasure1DSub α))
    (hHf_int : IntegrableOn (fun ξ ↦ hankelIntegral1D α f ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume)
    {x : ℝ} (hx : 0 < x) :
    hankelIntegral1D α (hankelIntegral1D α f) x = f x :=
  eqOn_Ioi_of_ae_eq_besselMeasure1DSub (by linarith)
    ((continuousOn_hankelIntegral1D hα hHf_int).mono Ioi_subset_Ici_self) hf_cont
    (hankelIntegral1D_hankelIntegral1D_ae_eq hα hf_int hf_L2 hHf_int) hx

/-- **Pointwise 1D unitary Hankel inversion on `[0, ∞)`** (`0 ≤ α`, including `x = 0`) when `f` is
continuous on `[0, ∞)`. -/
theorem hankelIntegral1D_hankelIntegral1D_eq_of_continuousOn_Ici {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_int : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    (hf_L2 : MemLp (fun x : PosHalfLine ↦ f x.val) 2 (besselMeasure1DSub α))
    (hHf_int : IntegrableOn (fun ξ ↦ hankelIntegral1D α f ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume)
    {x : ℝ} (hx : 0 ≤ x) :
    hankelIntegral1D α (hankelIntegral1D α f) x = f x :=
  eqOn_Ici_of_ae_eq_besselMeasure1DSub (by linarith)
    (continuousOn_hankelIntegral1D hα hHf_int) hf_cont
    (hankelIntegral1D_hankelIntegral1D_ae_eq hα hf_int hf_L2 hHf_int) hx

/-- Bounded-`L¹` corollary of `hankelIntegral1D_hankelIntegral1D_eq`: if `‖f y‖ ≤ M` on `(0, ∞)`,
then `f ∈ L²(besselMeasure1DSub α)` holds automatically. -/
theorem hankelIntegral1D_hankelIntegral1D_eq_of_bound {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℂ} {M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f x * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume)
    (hM : ∀ y ∈ Set.Ioi (0 : ℝ), ‖f y‖ ≤ M)
    (hHf_int : IntegrableOn (fun ξ ↦ hankelIntegral1D α f ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume)
    {x : ℝ} (hx : 0 < x) :
    hankelIntegral1D α (hankelIntegral1D α f) x = f x :=
  hankelIntegral1D_hankelIntegral1D_eq hα hf_cont hf_int
    (memLp_two_besselMeasure1DSub_of_integrableOn_of_bound hf_int hM) hHf_int hx

/-- Compatibility between the real integral Hankel transform and `hankelIntegral1D`. -/
theorem ofReal_integral_mul_hankelKernel1D (α : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    ((∫ x in Set.Ioi (0 : ℝ), f x * hankelKernel1D α (x * ξ) * x ^ α : ℝ) : ℂ) =
      hankelIntegral1D α (fun x ↦ (f x : ℂ)) ξ := by
  rw [hankelIntegral1D_def]
  simpa [Complex.ofReal_mul] using
    (integral_ofReal (𝕜 := ℂ)
      (f := fun x : ℝ ↦ f x * hankelKernel1D α (x * ξ) * x ^ α)).symm

/-- Real-valued specialization of **pointwise 1D unitary Hankel inversion** (`0 ≤ α`). -/
theorem hankelIntegral1D_hankelIntegral1D_real_eq {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : IntegrableOn (fun x ↦ f x * x ^ α) (Set.Ioi 0) volume)
    (hf_L2 : MemLp (fun x : PosHalfLine ↦ (f x.val : ℂ)) 2 (besselMeasure1DSub α))
    (hHf_int : IntegrableOn
      (fun ξ ↦ (∫ y in Set.Ioi (0 : ℝ), f y * hankelKernel1D α (y * ξ) * y ^ α) * ξ ^ α)
      (Set.Ioi 0) volume)
    {x : ℝ} (hx : 0 < x) :
    ∫ ξ in Set.Ioi (0 : ℝ),
        (∫ y in Set.Ioi (0 : ℝ), f y * hankelKernel1D α (y * ξ) * y ^ α) *
          hankelKernel1D α (ξ * x) * ξ ^ α = f x := by
  have hf_intC : IntegrableOn (fun y ↦ (f y : ℂ) * ((y ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume := by
    refine hf_int.ofReal.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  have hHf_intC : IntegrableOn
      (fun ξ ↦ hankelIntegral1D α (fun y ↦ (f y : ℂ)) ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine hHf_int.ofReal.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
    rw [← ofReal_integral_mul_hankelKernel1D]; push_cast; rfl
  have hinv := hankelIntegral1D_hankelIntegral1D_eq hα
    (fun y hy ↦ Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hf_cont y hy))
    hf_intC hf_L2 hHf_intC hx
  have hlhs : ((∫ ξ in Set.Ioi (0 : ℝ),
        (∫ y in Set.Ioi (0 : ℝ), f y * hankelKernel1D α (y * ξ) * y ^ α) *
          hankelKernel1D α (ξ * x) * ξ ^ α : ℝ) : ℂ) =
      hankelIntegral1D α (hankelIntegral1D α (fun y ↦ (f y : ℂ))) x := by
    rw [ofReal_integral_mul_hankelKernel1D, hankelIntegral1D_def, hankelIntegral1D_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [ofReal_integral_mul_hankelKernel1D]
  exact Complex.ofReal_injective (hlhs.trans hinv)

/-! ### 3. Classical Scale-`2` `Real.besselJ` Pointwise Hankel Inversion -/

/-- Classical scale-`2` Bessel–Hankel transform
`(H̃_ν g)(k) = ∫₀^∞ g(r) r^{ν + 1} J_ν(2 k r) dr`. -/
def besselHankelTransform2 (ν : ℝ) (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), g r * r ^ (ν + 1) * Real.besselJ ν (2 * k * r)

/-- Definitional unfolding of `besselHankelTransform2`. -/
theorem besselHankelTransform2_def (ν : ℝ) (g : ℝ → ℝ) (k : ℝ) :
    besselHankelTransform2 ν g k =
      ∫ r in Set.Ioi (0 : ℝ), g r * r ^ (ν + 1) * Real.besselJ ν (2 * k * r) := rfl

/-- Complex bridge relating `besselHankelTransform2 ν g k` to `hankelIntegral1D (2 * ν + 1)` at
`2 * k` for `0 < k`. -/
theorem ofReal_besselHankelTransform2_eq_hankelIntegral1D (ν : ℝ) (g : ℝ → ℝ) {k : ℝ}
    (hk : 0 < k) :
    (besselHankelTransform2 ν g k : ℂ) =
      (((2 * k) ^ ν : ℝ) : ℂ) *
        hankelIntegral1D (2 * ν + 1) (fun r ↦ (g r : ℂ)) (2 * k) := by
  have h2k : 0 < 2 * k := by positivity
  have hreal : besselHankelTransform2 ν g k =
      (2 * k) ^ ν * ∫ r in Set.Ioi (0 : ℝ),
        g r * hankelKernel1D (2 * ν + 1) (r * (2 * k)) * r ^ (2 * ν + 1) := by
    rw [besselHankelTransform2_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hne : r * (2 * k) ≠ 0 := (mul_pos hr0 h2k).ne'
    rw [hankelKernel1D_of_ne_zero (2 * ν + 1) hne,
      show -(2 * ν + 1 - 1) / 2 = -ν by ring, show (2 * ν + 1 - 1) / 2 = ν by ring,
      show r * (2 * k) = 2 * k * r by ring,
      Real.mul_rpow h2k.le hr0.le]
    have h2k_can : (2 * k) ^ ν * (2 * k) ^ (-ν) = 1 := by
      rw [← Real.rpow_add h2k, add_neg_cancel, Real.rpow_zero]
    have hr_pow : r ^ (-ν) * r ^ (2 * ν + 1) = r ^ (ν + 1) := by
      rw [← Real.rpow_add hr0, show -ν + (2 * ν + 1) = ν + 1 by ring]
    calc g r * r ^ (ν + 1) * Real.besselJ ν (2 * k * r)
        = ((2 * k) ^ ν * (2 * k) ^ (-ν)) *
            (g r * (r ^ (-ν) * r ^ (2 * ν + 1)) * Real.besselJ ν (2 * k * r)) := by
          rw [h2k_can, hr_pow, one_mul]
      _ = (2 * k) ^ ν * (g r * ((2 * k) ^ (-ν) * r ^ (-ν) * Real.besselJ ν (2 * k * r)) *
            r ^ (2 * ν + 1)) := by ring
  rw [hreal, Complex.ofReal_mul, ofReal_integral_mul_hankelKernel1D]

/-- Real-part bridge expressing `besselHankelTransform2 ν g k` via `(2 * k) ^ ν` and
`hankelIntegral1D (2 * ν + 1)` for `0 < k`. -/
theorem besselHankelTransform2_eq_hankelIntegral1D (ν : ℝ) (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    besselHankelTransform2 ν g k =
      (2 * k) ^ ν * (hankelIntegral1D (2 * ν + 1) (fun r ↦ (g r : ℂ)) (2 * k)).re := by
  have h := congrArg Complex.re (ofReal_besselHankelTransform2_eq_hankelIntegral1D ν g hk)
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at h

/-- Continuity of `besselHankelTransform2 ν g` on `(0, ∞)` when `-1 / 2 ≤ ν` and
`r ↦ g r * r ^ (2 * ν + 1)` is integrable on `(0, ∞)`. -/
theorem continuousOn_besselHankelTransform2 {ν : ℝ} (hν : -1 / 2 ≤ ν) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ (2 * ν + 1)) (Set.Ioi 0) volume) :
    ContinuousOn (besselHankelTransform2 ν g) (Set.Ioi 0) := by
  have hα : 0 ≤ 2 * ν + 1 := by linarith
  have hg_intC : IntegrableOn (fun r ↦ (g r : ℂ) * ((r ^ (2 * ν + 1) : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine hg_int.ofReal.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  have hcontH : ContinuousOn
      (fun k : ℝ ↦ (hankelIntegral1D (2 * ν + 1) (fun r ↦ (g r : ℂ)) (2 * k)).re)
      (Set.Ioi 0) :=
    Complex.continuous_re.continuousOn.comp
      ((continuousOn_hankelIntegral1D hα hg_intC).comp
        (continuous_const.mul continuous_id).continuousOn
        fun k hk ↦ (mul_pos two_pos (Set.mem_Ioi.mp hk)).le)
      (Set.mapsTo_univ _ _)
  have hcontP : ContinuousOn (fun k : ℝ ↦ (2 * k) ^ ν) (Set.Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn.rpow_const fun k hk ↦
      Or.inl (mul_pos two_pos (Set.mem_Ioi.mp hk)).ne'
  exact (hcontP.mul hcontH).congr fun k hk ↦
    besselHankelTransform2_eq_hankelIntegral1D ν g (Set.mem_Ioi.mp hk)

/-- **Pointwise scale-`2` `Real.besselJ` Hankel inversion** (`-1 / 2 ≤ ν`, `0 < r`):
`4 * ∫ k in Ioi 0, k * besselHankelTransform2 ν g k * J_ν(2 k r) = g r * r ^ ν`. -/
theorem four_mul_integral_besselHankelTransform2 {ν : ℝ} (hν : -1 / 2 ≤ ν) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ (2 * ν + 1)) (Set.Ioi 0) volume)
    (hg_L2 : MemLp (fun x : PosHalfLine ↦ (g x.val : ℂ)) 2 (besselMeasure1DSub (2 * ν + 1)))
    (hHg_int : IntegrableOn (fun k ↦ k ^ (ν + 1) * besselHankelTransform2 ν g k)
      (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    4 * ∫ k in Set.Ioi (0 : ℝ), k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) =
      g r * r ^ ν := by
  set α : ℝ := 2 * ν + 1
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hg_intC : IntegrableOn (fun s ↦ (g s : ℂ) * ((s ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume := by
    refine hg_int.ofReal.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  have hHf_int : IntegrableOn
      (fun ξ ↦ hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ * ((ξ ^ α : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    have hsc : IntegrableOn
        (fun ξ : ℝ ↦ (2 : ℝ) ^ (ν + 1) *
          ((ξ / 2) ^ (ν + 1) * besselHankelTransform2 ν g (ξ / 2)))
        (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun ξ : ℝ ↦ (2⁻¹ * ξ) ^ (ν + 1) *
          besselHankelTransform2 ν g (2⁻¹ * ξ)) (Set.Ioi 0) volume := by
        rw [integrableOn_Ioi_comp_mul_left_iff
          (fun k ↦ k ^ (ν + 1) * besselHankelTransform2 ν g k) 0 (by positivity : (0 : ℝ) < 2⁻¹),
          mul_zero]
        exact hHg_int
      exact (h1.const_mul ((2 : ℝ) ^ (ν + 1))).congr
        (ae_of_all _ fun ξ ↦ by dsimp only; rw [div_eq_inv_mul])
    refine hsc.ofReal.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
    dsimp only
    have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
    have hk0 : 0 < ξ / 2 := half_pos hξ0
    have hrel := ofReal_besselHankelTransform2_eq_hankelIntegral1D ν g hk0
    rw [show 2 * (ξ / 2) = ξ by ring] at hrel
    have hpow' : (2 : ℝ) ^ (ν + 1) * (ξ / 2) ^ (ν + 1) = ξ ^ (ν + 1) := by
      rw [← Real.mul_rpow two_pos.le hk0.le, show 2 * (ξ / 2) = ξ by ring]
    have hξα : ξ ^ α = ξ ^ ν * ξ ^ (ν + 1) := by
      dsimp [α]; rw [← Real.rpow_add hξ0, show ν + (ν + 1) = 2 * ν + 1 by ring]
    calc (((2 : ℝ) ^ (ν + 1) * ((ξ / 2) ^ (ν + 1) * besselHankelTransform2 ν g (ξ / 2)) : ℝ) : ℂ)
        = ((((2 : ℝ) ^ (ν + 1) * (ξ / 2) ^ (ν + 1) : ℝ) : ℂ) *
            (besselHankelTransform2 ν g (ξ / 2) : ℂ)) := by push_cast; ring
      _ = ((ξ ^ (ν + 1) : ℝ) : ℂ) *
            ((((ξ ^ ν : ℝ) : ℂ) * hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ)) := by
          rw [hpow', hrel]
      _ = hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ * ((ξ ^ α : ℝ) : ℂ) := by
          rw [hξα, Complex.ofReal_mul]; ring
  have hinv := hankelIntegral1D_hankelIntegral1D_eq hα
    (fun s hs ↦ Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hg_cont s hs))
    hg_intC hg_L2 hHf_int hr
  have hre := congrArg Complex.re hinv
  change (hankelIntegral1D α (hankelIntegral1D α fun s ↦ (g s : ℂ)) r).re =
    ((g r : ℂ)).re at hre
  rw [Complex.ofReal_re, hankelIntegral1D_def] at hre
  have hre_int : (∫ ξ in Set.Ioi (0 : ℝ),
        hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ *
          (hankelKernel1D α (ξ * r) : ℂ) * ((ξ ^ α : ℝ) : ℂ)).re =
      ∫ ξ in Set.Ioi (0 : ℝ),
        (hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ).re *
          hankelKernel1D α (ξ * r) * ξ ^ α := by
    have hint_full : IntegrableOn
        (fun ξ : ℝ ↦ hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ *
          (hankelKernel1D α (ξ * r) : ℂ) * ((ξ ^ α : ℝ) : ℂ))
        (Set.Ioi 0) volume := by
      set Ck : ℝ := (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
      have hk : AEStronglyMeasurable (fun ξ : ℝ ↦ (hankelKernel1D α (ξ * r) : ℂ))
          (volume.restrict (Set.Ioi 0)) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_hankelKernel1D α).comp (measurable_id.mul_const r))).aestronglyMeasurable
      have hsm : AEStronglyMeasurable
          (fun ξ : ℝ ↦ hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ *
            (hankelKernel1D α (ξ * r) : ℂ) * ((ξ ^ α : ℝ) : ℂ))
          (volume.restrict (Set.Ioi 0)) :=
        (hHf_int.aestronglyMeasurable.mul hk).congr
          (ae_of_all _ fun ξ ↦ by simp only [Pi.mul_apply]; ring)
      refine (hHf_int.norm.const_mul Ck).mono' hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (abs_hankelKernel1D_le_const hα (mul_nonneg (Set.mem_Ioi.mp hξ).le hr.le)) (norm_nonneg _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_full]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    simp [Complex.mul_re]
  rw [hre_int] at hre
  have hsub := integral_comp_mul_left_Ioi
    (fun ξ : ℝ ↦ (hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ).re *
      hankelKernel1D α (ξ * r) * ξ ^ α)
    0 two_pos
  rw [mul_zero, smul_eq_mul] at hsub
  have hlhs_eq : ∫ k in Set.Ioi (0 : ℝ),
        (hankelIntegral1D α (fun s ↦ (g s : ℂ)) (2 * k)).re *
          hankelKernel1D α (2 * k * r) * (2 * k) ^ α =
      2 * r ^ (-ν) * ∫ k in Set.Ioi (0 : ℝ),
        k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have h2k : 0 < 2 * k := mul_pos two_pos hk0
    have h2kr : 0 < 2 * k * r := mul_pos h2k hr
    have hH := besselHankelTransform2_eq_hankelIntegral1D ν g hk0
    have hH' : (hankelIntegral1D α (fun s ↦ (g s : ℂ)) (2 * k)).re =
        (2 * k) ^ (-ν) * besselHankelTransform2 ν g k := by
      dsimp [α]; rw [hH, ← mul_assoc, ← Real.rpow_add h2k, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hH', hankelKernel1D_of_ne_zero α h2kr.ne',
      show -(α - 1) / 2 = -ν by dsimp [α]; ring, show (α - 1) / 2 = ν by dsimp [α]; ring,
      Real.mul_rpow h2k.le hr.le]
    have h2k_pow : (2 * k) ^ (-ν) * (2 * k) ^ (-ν) * (2 * k) ^ α = 2 * k := by
      dsimp [α]
      rw [← Real.rpow_add h2k, ← Real.rpow_add h2k,
        show -ν + -ν + (2 * ν + 1) = 1 by ring, Real.rpow_one]
    calc (2 * k) ^ (-ν) * besselHankelTransform2 ν g k *
          ((2 * k) ^ (-ν) * r ^ (-ν) * Real.besselJ ν (2 * k * r)) * (2 * k) ^ α
        = ((2 * k) ^ (-ν) * (2 * k) ^ (-ν) * (2 * k) ^ α) * r ^ (-ν) *
            besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) := by ring
      _ = 2 * r ^ (-ν) * (k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r)) := by
          rw [h2k_pow]; ring
  have hgr : g r = 4 * r ^ (-ν) * ∫ k in Set.Ioi (0 : ℝ),
      k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) := by
    have hsub' : ∫ ξ in Set.Ioi (0 : ℝ),
          (hankelIntegral1D α (fun s ↦ (g s : ℂ)) ξ).re * hankelKernel1D α (ξ * r) * ξ ^ α =
        2 * ∫ k in Set.Ioi (0 : ℝ),
          (hankelIntegral1D α (fun s ↦ (g s : ℂ)) (2 * k)).re *
            hankelKernel1D α (2 * k * r) * (2 * k) ^ α := by
      linarith [hsub]
    rw [← hre, hsub', hlhs_eq]; ring
  have hr_can : r ^ (-ν) * r ^ ν = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc 4 * ∫ k in Set.Ioi (0 : ℝ),
        k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r)
      = (4 * r ^ (-ν) * ∫ k in Set.Ioi (0 : ℝ),
          k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r)) * r ^ ν := by
        linear_combination (4 * ∫ k in Set.Ioi (0 : ℝ),
          k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r)) * hr_can.symm
    _ = g r * r ^ ν := by rw [← hgr]

/-- Bounded-`g` variant of `four_mul_integral_besselHankelTransform2`. -/
theorem four_mul_integral_besselHankelTransform2_of_bound {ν : ℝ} (hν : -1 / 2 ≤ ν) {g : ℝ → ℝ}
    {M : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ (2 * ν + 1)) (Set.Ioi 0) volume)
    (hM : ∀ s ∈ Set.Ioi (0 : ℝ), |g s| ≤ M)
    (hHg_int : IntegrableOn (fun k ↦ k ^ (ν + 1) * besselHankelTransform2 ν g k)
      (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    4 * ∫ k in Set.Ioi (0 : ℝ), k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) =
      g r * r ^ ν := by
  have hg_intC : IntegrableOn (fun s ↦ (g s : ℂ) * ((s ^ (2 * ν + 1) : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine hg_int.ofReal.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  refine four_mul_integral_besselHankelTransform2 hν hg_cont hg_int
    (memLp_two_besselMeasure1DSub_of_integrableOn_of_bound (M := M) hg_intC fun s hs ↦ ?_)
    hHg_int hr
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hM s hs

/-! ### 4. Sonine–Poisson–Abel Cosine Integral and Projection-Slice Recovery -/

/-- Integrability of the Sonine–Poisson–Abel cosine kernel `(1 - (π ξ / r)^2)^{ν - 1/2}` on
`(0, r / π)` for `-1 / 2 < ν` and `0 < r`. -/
theorem integrableOn_abelCosineKernel {ν r : ℝ} (hν : -1 / 2 < ν) (hr : 0 < r) :
    IntegrableOn (fun ξ : ℝ ↦ (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2))
      (Set.Ioo 0 (r / Real.pi)) volume := by
  have hunit : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Set.Ioo 0 1) volume := by
    have h := (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)).mono_set
      (Set.Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) le_rfl)
    rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h
  have hpi_r : 0 < Real.pi / r := div_pos Real.pi_pos hr
  have hind : Integrable (fun ξ : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator
      (fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) ((Real.pi / r) * ξ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hunit).comp_mul_left' hpi_r.ne'
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine hind.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  by_cases hξ : ξ ∈ Set.Ioo 0 (r / Real.pi)
  · have ht : (Real.pi / r) * ξ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos hpi_r hξ.1, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_one hr]
      linarith [(lt_div_iff₀ Real.pi_pos).mp hξ.2]
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hξ, div_mul_eq_mul_div]
  · have hnt : (Real.pi / r) * ξ ∉ Set.Ioo (0 : ℝ) 1 := fun ht ↦ hξ ⟨by
      have := mul_pos (div_pos hr Real.pi_pos) ht.1
      rwa [← mul_assoc, div_mul_div_cancel₀ Real.pi_ne_zero, div_self hr.ne', one_mul] at this, by
      rw [lt_div_iff₀ Real.pi_pos]
      have h1 : Real.pi * ξ < r :=
        (div_lt_one hr).mp (by linarith [ht.2, div_mul_eq_mul_div Real.pi r ξ])
      linarith⟩
    rw [Set.indicator_of_notMem hnt, Set.indicator_of_notMem hξ]

/-- **Sonine–Poisson–Abel cosine integral**: for `-1 / 2 < ν`, `0 < r`, and `0 < k`,
`∫ ξ in 0..(r / π), (1 - (π ξ / r)^2)^{ν - 1/2} cos(2 π k ξ) =
√π Γ(ν + 1/2) / (2 π k^ν r^{ν - 1}) * J_ν(2 k r)`. -/
theorem integral_abelCosineKernel_mul_cos {ν r k : ℝ} (hν : -1 / 2 < ν) (hr : 0 < r)
    (hk : 0 < k) :
    ∫ ξ in (0 : ℝ)..(r / Real.pi),
        (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * Real.pi * k * ξ) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (2 * Real.pi * k ^ ν * r ^ (ν - 1)) *
        Real.besselJ ν (2 * k * r) := by
  have hpi_r : (Real.pi / r) ≠ 0 := (div_pos Real.pi_pos hr).ne'
  have h2kr : 0 < 2 * k * r := by positivity
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * k * r * t)
  have hrew : ∀ ξ : ℝ,
      (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * Real.pi * k * ξ) =
        g ((Real.pi / r) * ξ) := fun ξ ↦ by
    dsimp [g]
    congr 2
    · rw [div_mul_eq_mul_div]
    · field_simp [hr.ne']
  simp_rw [hrew]
  rw [intervalIntegral.integral_comp_mul_left g hpi_r, mul_zero,
    show (Real.pi / r) * (r / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hr.ne'],
    inv_div, smul_eq_mul]
  have hg_int := Real.intervalIntegrable_poissonBesselJ hν (2 * k * r)
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by norm_num [Set.uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num [Set.uIcc_of_le]) Set.right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, neg_sq, mul_neg, Real.cos_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  have hfull : ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, two_mul]
  have hpois := Real.besselJ_eq_poisson_integral hν h2kr
  change Real.besselJ ν (2 * k * r) =
    (2 * k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, g t at hpois
  rw [show 2 * k * r / 2 = k * r by ring, Real.mul_rpow hk.le hr.le, hfull] at hpois
  set Gν : ℝ := Real.Gamma (ν + 1 / 2)
  set Jν : ℝ := Real.besselJ ν (2 * k * r)
  have hΓ : Gν ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hkν : k ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk ν).ne'
  have hrν : r ^ ν ≠ 0 := (Real.rpow_pos_of_pos hr ν).ne'
  have hrν1 : r * r ^ (ν - 1) = r ^ ν := by
    nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr, show 1 + (ν - 1) = ν by ring]
  have hrν1_ne : r ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (ν - 1)).ne'
  change Jν = k ^ ν * r ^ ν / (Real.sqrt Real.pi * Gν) * (2 * ∫ t in (0 : ℝ)..1, g t) at hpois
  have hI01 : ∫ t in (0 : ℝ)..1, g t =
      Real.sqrt Real.pi * Gν / (2 * k ^ ν * r ^ ν) * Jν := by
    field_simp [hΓ, hsqpi, hkν, hrν] at hpois ⊢
    linarith
  rw [hI01]
  change r / Real.pi * (Real.sqrt Real.pi * Gν / (2 * k ^ ν * r ^ ν) * Jν) =
    Real.sqrt Real.pi * Gν / (2 * Real.pi * k ^ ν * r ^ (ν - 1)) * Jν
  field_simp [Real.pi_ne_zero, hΓ, hsqpi, hkν, hrν, hrν1_ne, hr.ne']
  linear_combination Jν * hrν1

/-- **Abel–cosine projection-slice recovery** (`-1 / 2 < ν`): if `Ψ` is the normalized even cosine
transform of `k^{ν + 1} (besselHankelTransform2 ν g k)`, the Sonine–Poisson–Abel integral on
`(0, r / π)` recovers `g r` at every `0 < r`. -/
theorem abel_recovery_of_even_cosine_hankel {ν : ℝ} (hν : -1 / 2 < ν) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ (2 * ν + 1)) (Set.Ioi 0) volume)
    (hg_L2 : MemLp (fun x : PosHalfLine ↦ (g x.val : ℂ)) 2 (besselMeasure1DSub (2 * ν + 1)))
    (hHg_int : IntegrableOn (fun k ↦ k ^ (ν + 1) * |besselHankelTransform2 ν g k|)
      (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    let Ψ : ℝ → ℝ := fun ξ ↦
      4 / Real.Gamma (ν + 1) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (ν + 1) * besselHankelTransform2 ν g k * Real.cos (2 * Real.pi * k * ξ)
    2 * Real.sqrt Real.pi * Real.Gamma (ν + 1) / (r * Real.Gamma (ν + 1 / 2)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi), (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Ψ ξ =
      g r := by
  intro Ψ
  have hν_le : -1 / 2 ≤ ν := hν.le
  have hr_pi : 0 < r / Real.pi := div_pos hr Real.pi_pos
  have hHg_cont : ContinuousOn (besselHankelTransform2 ν g) (Set.Ioi 0) :=
    continuousOn_besselHankelTransform2 hν_le hg_int
  have hHg_signed : IntegrableOn (fun k ↦ k ^ (ν + 1) * besselHankelTransform2 ν g k)
      (Set.Ioi 0) volume := by
    have hcont : ContinuousOn (fun k : ℝ ↦ k ^ (ν + 1) * besselHankelTransform2 ν g k)
        (Set.Ioi 0) :=
      (continuousOn_id.rpow_const fun k hk ↦ Or.inl (Set.mem_Ioi.mp hk).ne').mul hHg_cont
    refine hHg_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hk) _)]
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo 0 (r / Real.pi))
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let H : ℝ × ℝ → ℝ := fun p ↦
    (1 - (Real.pi * p.1 / r) ^ 2) ^ (ν - 1 / 2) *
      (p.2 ^ (ν + 1) * besselHankelTransform2 ν g p.2 * Real.cos (2 * Real.pi * p.2 * p.1))
  have hH_cont : ContinuousOn H (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - (Real.pi * p.1 / r) ^ 2) ^ (ν - 1 / 2))
        (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) := by
      refine (continuousOn_const.sub
        (((continuous_const.mul continuous_fst).div_const r).pow 2).continuousOn).rpow_const ?_
      intro p hp
      have ht0 : 0 < Real.pi * p.1 / r := div_pos (mul_pos Real.pi_pos hp.1.1) hr
      have ht1 : Real.pi * p.1 / r < 1 :=
        (div_lt_one hr).mpr (by linarith [(lt_div_iff₀ Real.pi_pos).mp hp.1.2])
      refine Or.inl ?_
      simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
      nlinarith
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (ν + 1))
        (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) :=
      continuous_snd.continuousOn.rpow_const fun p hp ↦ Or.inl (Set.mem_Ioi.mp hp.2).ne'
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ besselHankelTransform2 ν g p.2)
        (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) :=
      hHg_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have h4 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.2 * p.1))
        (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) :=
      (Real.continuous_cos.comp
        (((continuous_const.mul continuous_snd).mul continuous_fst))).continuousOn
    exact h1.mul ((h2.mul h3).mul h4)
  have hH_int : Integrable H (μ₁.prod μ₂) := by
    have hsm : AEStronglyMeasurable H (μ₁.prod μ₂) := by
      rw [show μ₁.prod μ₂ = volume.restrict (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) from
        Measure.prod_restrict _ _]
      exact hH_cont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦ (1 - (Real.pi * p.1 / r) ^ 2) ^ (ν - 1 / 2) *
          (p.2 ^ (ν + 1) * |besselHankelTransform2 ν g p.2|))
        (μ₁.prod μ₂) :=
      (integrableOn_abelCosineKernel hν hr).mul_prod hHg_int
    refine hdom.mono' hsm ?_
    rw [show μ₁.prod μ₂ = volume.restrict (Set.Ioo 0 (r / Real.pi) ×ˢ Set.Ioi 0) from
      Measure.prod_restrict _ _]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    have ht0 : 0 < Real.pi * p.1 / r := div_pos (mul_pos Real.pi_pos hp.1.1) hr
    have ht1 : Real.pi * p.1 / r < 1 :=
      (div_lt_one hr).mpr (by linarith [(lt_div_iff₀ Real.pi_pos).mp hp.1.2])
    have hw_nn : 0 ≤ (1 - (Real.pi * p.1 / r) ^ 2) ^ (ν - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith) _
    have hk_pos : 0 < p.2 ^ (ν + 1) := Real.rpow_pos_of_pos (Set.mem_Ioi.mp hp.2) _
    rw [Real.norm_eq_abs]
    dsimp [H]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_pos hk_pos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg hk_pos.le (abs_nonneg _)) (Real.abs_cos_le_one _)) hw_nn
  have hfub : ∫ ξ, (∫ k, H (ξ, k) ∂μ₂) ∂μ₁ = ∫ k, (∫ ξ, H (ξ, k) ∂μ₁) ∂μ₂ := by
    rw [← integral_prod H hH_int, integral_prod_symm H hH_int]
  have hint_lhs : ∫ ξ in (0 : ℝ)..(r / Real.pi),
        (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Ψ ξ =
      4 / Real.Gamma (ν + 1) * ∫ ξ, (∫ k, H (ξ, k) ∂μ₂) ∂μ₁ := by
    rw [intervalIntegral.integral_of_le hr_pi.le, integral_Ioc_eq_integral_Ioo]
    dsimp [Ψ, μ₁, μ₂, H]
    have hpull : (fun ξ : ℝ ↦ (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) *
          (4 / Real.Gamma (ν + 1) * ∫ k in Set.Ioi (0 : ℝ),
            k ^ (ν + 1) * besselHankelTransform2 ν g k * Real.cos (2 * Real.pi * k * ξ))) =
        fun ξ : ℝ ↦ 4 / Real.Gamma (ν + 1) * ∫ k in Set.Ioi (0 : ℝ),
          (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) *
            (k ^ (ν + 1) * besselHankelTransform2 ν g k * Real.cos (2 * Real.pi * k * ξ)) := by
      ext ξ
      rw [mul_left_comm, ← integral_const_mul]
    rw [hpull, integral_const_mul]
  have hinner : ∫ k, (∫ ξ, H (ξ, k) ∂μ₁) ∂μ₂ =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (2 * Real.pi * r ^ (ν - 1)) *
        ∫ k in Set.Ioi (0 : ℝ), k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r) := by
    dsimp [μ₁, μ₂, H]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hpull_k : ∫ ξ in Set.Ioo 0 (r / Real.pi),
          (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) *
            (k ^ (ν + 1) * besselHankelTransform2 ν g k * Real.cos (2 * Real.pi * k * ξ)) =
        (k ^ (ν + 1) * besselHankelTransform2 ν g k) *
          ∫ ξ in (0 : ℝ)..(r / Real.pi),
            (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Real.cos (2 * Real.pi * k * ξ) := by
      rw [intervalIntegral.integral_of_le hr_pi.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ by ring
    rw [hpull_k, integral_abelCosineKernel_mul_cos hν hr hk0]
    have hk_pow : k ^ (ν + 1) = k ^ ν * k := by
      rw [Real.rpow_add hk0, Real.rpow_one]
    have hkν : k ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk0 ν).ne'
    have hrν1 : r ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (ν - 1)).ne'
    rw [hk_pow]
    field_simp [Real.pi_ne_zero, hkν, hrν1]
  have hfour := four_mul_integral_besselHankelTransform2 hν_le hg_cont hg_int hg_L2 hHg_signed hr
  rw [hint_lhs, hfub, hinner]
  set G1 : ℝ := Real.Gamma (ν + 1)
  set Gh : ℝ := Real.Gamma (ν + 1 / 2)
  have hΓ1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓh : Gh ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrν1_mul : r * r ^ (ν - 1) = r ^ ν := by
    nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr, show 1 + (ν - 1) = ν by ring]
  have hrν : r ^ ν ≠ 0 := (Real.rpow_pos_of_pos hr ν).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  set I_k := ∫ k in Set.Ioi (0 : ℝ), k * besselHankelTransform2 ν g k * Real.besselJ ν (2 * k * r)
  calc 2 * Real.sqrt Real.pi * G1 / (r * Gh) *
        (4 / G1 * (Real.sqrt Real.pi * Gh / (2 * Real.pi * r ^ (ν - 1)) * I_k))
      = (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * G1 * Gh * (4 * I_k)) /
          (2 * Real.pi * G1 * Gh * (r * r ^ (ν - 1))) := by ring
    _ = g r := by
        rw [hsq, hfour, hrν1_mul]
        field_simp [Real.pi_ne_zero, hΓ1, hΓh, hrν]

/-- Bounded-`g` variant of `abel_recovery_of_even_cosine_hankel`. -/
theorem abel_recovery_of_even_cosine_hankel_of_bound {ν : ℝ} (hν : -1 / 2 < ν) {g : ℝ → ℝ}
    {M : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ (2 * ν + 1)) (Set.Ioi 0) volume)
    (hM : ∀ s ∈ Set.Ioi (0 : ℝ), |g s| ≤ M)
    (hHg_int : IntegrableOn (fun k ↦ k ^ (ν + 1) * |besselHankelTransform2 ν g k|)
      (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    let Ψ : ℝ → ℝ := fun ξ ↦
      4 / Real.Gamma (ν + 1) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (ν + 1) * besselHankelTransform2 ν g k * Real.cos (2 * Real.pi * k * ξ)
    2 * Real.sqrt Real.pi * Real.Gamma (ν + 1) / (r * Real.Gamma (ν + 1 / 2)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi), (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Ψ ξ =
      g r := by
  have hg_intC : IntegrableOn (fun s ↦ (g s : ℂ) * ((s ^ (2 * ν + 1) : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine hg_int.ofReal.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  exact abel_recovery_of_even_cosine_hankel hν hg_cont hg_int
    (memLp_two_besselMeasure1DSub_of_integrableOn_of_bound (M := M) hg_intC fun s hs ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hM s hs)
    hHg_int hr

/-! ### 5. Concrete Positive Gaussian Witness and Critical-Endpoint Sharpness -/

/-- Closed-form scale-`2` Bessel–Hankel transform of the Gaussian `g(r) = exp(-a r^2)` for
`-1 < ν`, `0 < a`, and `0 < k`:
`besselHankelTransform2 ν (fun r ↦ exp(-a r^2)) k = k^ν / (2 * a^{ν + 1}) * exp(-k^2 / a)`. -/
theorem besselHankelTransform2_exp_neg_mul_sq {ν a k : ℝ} (hν : -1 < ν) (ha : 0 < a)
    (hk : 0 < k) :
    besselHankelTransform2 ν (fun r ↦ Real.exp (-a * r ^ 2)) k =
      k ^ ν / (2 * a ^ (ν + 1)) * Real.exp (-k ^ 2 / a) := by
  rw [besselHankelTransform2_eq_hankelIntegral1D ν _ hk,
    ← ofReal_integral_mul_hankelKernel1D, Complex.ofReal_re,
    integral_exp_neg_mul_sq_mul_hankelKernel1D (by linarith : -1 < 2 * ν + 1) ha
      (mul_pos two_pos hk).le,
    show -(2 * ν + 1 + 1) / 2 = -(ν + 1) by ring,
    show -(2 * k) ^ 2 / (4 * a) = -k ^ 2 / a by ring]
  have h2k : (2 * k) ^ ν = (2 : ℝ) ^ ν * k ^ ν := Real.mul_rpow two_pos.le hk.le
  have h2a : (2 * a) ^ (-(ν + 1)) = ((2 : ℝ) ^ (ν + 1))⁻¹ * (a ^ (ν + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.mul_rpow two_pos.le ha.le, mul_inv]
  have h2pow : (2 : ℝ) ^ (ν + 1) = (2 : ℝ) ^ ν * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos ν).ne'
  have haν : a ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos ha (ν + 1)).ne'
  rw [h2k, h2a, h2pow]
  field_simp [h2ν, haν]

private lemma integrableOn_gaussian_witness_rpow {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    IntegrableOn (fun r ↦ Real.exp (-a * r ^ 2) * r ^ (2 * ν + 1)) (Set.Ioi 0) volume :=
  (integrableOn_rpow_mul_exp_neg_mul_sq ha (by linarith : -1 < 2 * ν + 1)).congr_fun
    (fun r _ ↦ mul_comm _ _) measurableSet_Ioi

private lemma integrableOn_gaussian_hankel_abs {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    IntegrableOn
      (fun k ↦ k ^ (ν + 1) * |besselHankelTransform2 ν (fun r ↦ Real.exp (-a * r ^ 2)) k|)
      (Set.Ioi 0) volume := by
  have hdom : IntegrableOn
      (fun k : ℝ ↦ (2 * a ^ (ν + 1))⁻¹ * (k ^ (2 * ν + 1) * Real.exp (-a⁻¹ * k ^ 2)))
      (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (inv_pos.mpr ha)
      (by linarith : -1 < 2 * ν + 1)).const_mul _
  refine hdom.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
  dsimp only
  have hk0 : 0 < k := Set.mem_Ioi.mp hk
  rw [besselHankelTransform2_exp_neg_mul_sq (by linarith) ha hk0]
  have hpos : 0 ≤ k ^ ν / (2 * a ^ (ν + 1)) * Real.exp (-k ^ 2 / a) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hk0.le _)
      (mul_nonneg two_pos.le (Real.rpow_nonneg ha.le _))) (Real.exp_pos _).le
  rw [abs_of_nonneg hpos]
  have hkpow : k ^ (ν + 1) * k ^ ν = k ^ (2 * ν + 1) := by
    rw [← Real.rpow_add hk0, show (ν + 1) + ν = 2 * ν + 1 by ring]
  rw [show -k ^ 2 / a = -a⁻¹ * k ^ 2 by ring]
  calc (2 * a ^ (ν + 1))⁻¹ * (k ^ (2 * ν + 1) * Real.exp (-a⁻¹ * k ^ 2))
      = (k ^ (ν + 1) * k ^ ν) * (2 * a ^ (ν + 1))⁻¹ * Real.exp (-a⁻¹ * k ^ 2) := by
        rw [hkpow]; ring
    _ = k ^ (ν + 1) * (k ^ ν / (2 * a ^ (ν + 1)) * Real.exp (-a⁻¹ * k ^ 2)) := by
        rw [div_eq_mul_inv]; ring

/-- **Positive Gaussian witness for `four_mul_integral_besselHankelTransform2`**: for `-1 / 2 < ν`,
`0 < a`, and `0 < r`, `g(s) = exp(-a s^2)` satisfies all hypotheses of scale-`2` Bessel–Hankel
inversion and recovers `exp(-a r^2) * r^ν`. -/
theorem four_mul_integral_besselHankelTransform2_exp_neg_mul_sq {ν a r : ℝ} (hν : -1 / 2 < ν)
    (ha : 0 < a) (hr : 0 < r) :
    4 * ∫ k in Set.Ioi (0 : ℝ),
        k * besselHankelTransform2 ν (fun s ↦ Real.exp (-a * s ^ 2)) k *
          Real.besselJ ν (2 * k * r) =
      Real.exp (-a * r ^ 2) * r ^ ν := by
  have hg_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) (Set.Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hHg_signed : IntegrableOn
      (fun k ↦ k ^ (ν + 1) * besselHankelTransform2 ν (fun s ↦ Real.exp (-a * s ^ 2)) k)
      (Set.Ioi 0) volume := by
    refine (integrableOn_gaussian_hankel_abs hν ha).congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
    dsimp only
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    rw [besselHankelTransform2_exp_neg_mul_sq (by linarith) ha hk0]
    have hpos : 0 ≤ k ^ ν / (2 * a ^ (ν + 1)) * Real.exp (-k ^ 2 / a) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hk0.le _)
        (mul_nonneg two_pos.le (Real.rpow_nonneg ha.le _))) (Real.exp_pos _).le
    rw [abs_of_nonneg hpos]
  exact four_mul_integral_besselHankelTransform2_of_bound hν.le hg_cont
    (integrableOn_gaussian_witness_rpow hν ha)
    (fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hs]))
    hHg_signed hr

/-- **Positive Gaussian witness for `abel_recovery_of_even_cosine_hankel`**: for `-1 / 2 < ν`,
`0 < a`, and `0 < r`, `g(s) = exp(-a s^2)` satisfies all hypotheses of the Abel–cosine
projection-slice recovery theorem and recovers `exp(-a r^2)` at every `0 < r`. -/
theorem abel_recovery_exp_neg_mul_sq {ν a r : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) (hr : 0 < r) :
    let Ψ : ℝ → ℝ := fun ξ ↦
      4 / Real.Gamma (ν + 1) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (ν + 1) * besselHankelTransform2 ν (fun s ↦ Real.exp (-a * s ^ 2)) k *
            Real.cos (2 * Real.pi * k * ξ)
    2 * Real.sqrt Real.pi * Real.Gamma (ν + 1) / (r * Real.Gamma (ν + 1 / 2)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi), (1 - (Real.pi * ξ / r) ^ 2) ^ (ν - 1 / 2) * Ψ ξ =
      Real.exp (-a * r ^ 2) := by
  have hg_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) (Set.Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn
  exact abel_recovery_of_even_cosine_hankel_of_bound hν hg_cont
    (integrableOn_gaussian_witness_rpow hν ha)
    (fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hs]))
    (integrableOn_gaussian_hankel_abs hν ha) hr

/-- **Critical-endpoint sharpness at `ν = -1 / 2`**: for every `0 < r`, the Abel kernel
`(1 - (π ξ / r)^2)^{ν - 1/2}` fails to be integrable on `(0, r / π)` when `ν = -1 / 2`. -/
theorem not_integrableOn_abelCosineKernel_neg_half {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun ξ : ℝ ↦ (1 - (Real.pi * ξ / r) ^ 2) ^ ((-1 / 2 : ℝ) - 1 / 2))
      (Set.Ioo 0 (r / Real.pi)) volume := by
  intro hint
  set b : ℝ := r / Real.pi
  have hb : 0 < b := div_pos hr Real.pi_pos
  let F : ℝ → ℝ := fun ξ ↦ (1 - (Real.pi * ξ / r) ^ 2) ^ ((-1 / 2 : ℝ) - 1 / 2)
  change IntegrableOn F (Set.Ioo 0 b) volume at hint
  set M : ℝ := ∫ ξ in Set.Ioo 0 b, F ξ
  set L : ℝ := 2 * max M 0 / b + 1
  have hL : 0 < L := by positivity
  set δ : ℝ := b * Real.exp (-L)
  have hδ_pos : 0 < δ := mul_pos hb (Real.exp_pos _)
  have hδ_lt : δ < b := by
    calc b * Real.exp (-L) < b * 1 :=
          mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)) hb
      _ = b := mul_one b
  have hsub_pos : 0 < b - δ := sub_pos.mpr hδ_lt
  have hF_nn : ∀ᵐ ξ ∂volume.restrict (Set.Ioo 0 b), 0 ≤ F ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have ht1 : Real.pi * ξ / r < 1 :=
      (div_lt_one hr).mpr (by linarith [(lt_div_iff₀ Real.pi_pos).mp hξ.2])
    have ht0 : 0 < Real.pi * ξ / r := div_pos (mul_pos Real.pi_pos hξ.1) hr
    exact Real.rpow_nonneg (by nlinarith) _
  have hmono_set : ∫ ξ in Set.Ioo 0 (b - δ), F ξ ≤ M :=
    setIntegral_mono_set hint hF_nn
      (Eventually.of_forall fun ξ hξ ↦ ⟨hξ.1, hξ.2.trans (sub_lt_self b hδ_pos)⟩)
  have hlow_pt : ∀ ξ ∈ Set.Ioo 0 (b - δ), (b / 2) * (b - ξ)⁻¹ ≤ F ξ := by
    intro ξ hξ
    have hξb : ξ < b := hξ.2.trans (sub_lt_self b hδ_pos)
    have hdiv : Real.pi * ξ / r = ξ / b := by dsimp [b]; field_simp [Real.pi_ne_zero, hr.ne']
    have hpos1 : 0 < 1 - (ξ / b) ^ 2 := by
      have : ξ / b < 1 := (div_lt_one hb).mpr hξb
      have : 0 < ξ / b := div_pos hξ.1 hb
      nlinarith
    have hle2 : 1 - (ξ / b) ^ 2 ≤ (2 / b) * (b - ξ) := by
      have hfac : 1 - (ξ / b) ^ 2 = (1 + ξ / b) * ((b - ξ) / b) := by
        field_simp [hb.ne']; ring
      have h1lt : 1 + ξ / b ≤ 2 := by
        have : ξ / b ≤ 1 := (div_le_one hb).mpr hξb.le
        linarith
      have hpos_sub : 0 ≤ (b - ξ) / b := div_nonneg (sub_nonneg.mpr hξb.le) hb.le
      calc 1 - (ξ / b) ^ 2 = (1 + ξ / b) * ((b - ξ) / b) := hfac
        _ ≤ 2 * ((b - ξ) / b) := mul_le_mul_of_nonneg_right h1lt hpos_sub
        _ = (2 / b) * (b - ξ) := by ring
    dsimp [F]
    rw [show (-1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, hdiv, Real.rpow_neg_one,
      show (b / 2) * (b - ξ)⁻¹ = ((2 / b) * (b - ξ))⁻¹ by field_simp [hb.ne']]
    exact inv_anti₀ hpos1 hle2
  have hlow_int : IntegrableOn (fun ξ : ℝ ↦ (b / 2) * (b - ξ)⁻¹) (Set.Ioo 0 (b - δ)) volume := by
    refine ((ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self)
    exact continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).inv₀ fun ξ hξ ↦ by
        simp only [Pi.sub_apply, id_eq]; linarith [hξ.2])
  have hcmp : ∫ ξ in Set.Ioo 0 (b - δ), (b / 2) * (b - ξ)⁻¹ ≤ ∫ ξ in Set.Ioo 0 (b - δ), F ξ :=
    setIntegral_mono_on hlow_int
      (hint.mono_set fun ξ hξ ↦ ⟨hξ.1, hξ.2.trans (sub_lt_self b hδ_pos)⟩)
      measurableSet_Ioo hlow_pt
  have hlog : ∫ ξ in Set.Ioo 0 (b - δ), (b / 2) * (b - ξ)⁻¹ = (b / 2) * L := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsub_pos.le,
      intervalIntegral.integral_const_mul]
    have hftc : ∫ ξ in (0 : ℝ)..(b - δ), (b - ξ)⁻¹ = -Real.log δ - -Real.log b := by
      have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) (b - δ),
          HasDerivAt (fun x ↦ -Real.log (b - x)) ((b - ξ)⁻¹) ξ := by
        intro ξ hξ
        rw [Set.uIcc_of_le hsub_pos.le] at hξ
        have hpos : b - ξ ≠ 0 := by linarith [hξ.2]
        exact (((hasDerivAt_const ξ b).sub (hasDerivAt_id ξ)).log hpos).neg.congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hci : ContinuousOn (fun ξ : ℝ ↦ (b - ξ)⁻¹) (Set.uIcc 0 (b - δ)) := by
        rw [Set.uIcc_of_le hsub_pos.le]
        exact (continuousOn_const.sub continuousOn_id).inv₀ fun ξ hξ ↦ by
          simp only [Pi.sub_apply, id_eq]; linarith [hξ.2]
      simpa [sub_sub_cancel] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
    rw [hftc]
    have hlog_δ : Real.log δ = Real.log b - L := by
      dsimp [δ]
      rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_δ]
    ring
  have hgt : M < (b / 2) * L := by
    have hprod : (b / 2) * L = max M 0 + b / 2 := by
      dsimp [L]; field_simp [hb.ne']
    linarith [le_max_left M 0, half_pos hb]
  linarith [hlog ▸ hcmp.trans hmono_set]

end MeasureTheory
