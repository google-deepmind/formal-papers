module

public import PaperLib.Analysis.StrongMaximal.DyadicGrid
public import PaperLib.Analysis.StrongMaximal.Marcinkiewicz

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.ReverseHolder
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Strong Muckenhoupt $A_p(\mathcal{R})$ Weights, Slice Reverse Hölder, and Block Iteration

This module develops strong Muckenhoupt weights $A_p(\mathcal{R})$ and dyadic strong weights
$A_p(\mathcal{R}_d)$ (`1 < p < ∞`) on `Fin d → ℝ`, together with sharp one-dimensional dyadic
weighted bounds, dyadic Reverse Hölder inequalities, and Buckley's strong-type `(p, p)` bound:

1. **Strong and dyadic strong Muckenhoupt weights**: `strongMuckenhouptConst`,
   `IsStrongMuckenhouptWeight`, `dyadicStrongMuckenhouptConst`, `IsDyadicStrongMuckenhouptWeight`,
   `dyadicMuckenhouptConst1D`, and `IsDyadicMuckenhouptWeight1D`, with dimension-`1` bridges,
   grid comparison, unit lower bounds, positive finite rectangle mass, conjugate duality, and
   subset concentration.
2. **One-dimensional dyadic weighted bounds**: sharp weak-type `(p, p)` bounds
   (`rpow_mul_withDensity_lt_dyadicMaximal1D_le`, `rpow_mul_withDensity_le_dyadicMaximal1D_le`),
   dyadic Reverse Hölder (`IsDyadicMuckenhouptWeight1D.rpow_setLAverage_interval_le_two_mul`), and
   Buckley's strong-type `(p, p)` bound (`buckleyDyadicBound1D`,
   `eLpNorm_dyadicMaximal1D_withDensity_le`).

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma ae_pos_lt_top_rpow_neg_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ := by
  filter_upwards [hw] with x ⟨hx0, hxtop⟩
  rw [ENNReal.rpow_neg]
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
    ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma mul_rpow_sub_one_eq_rpow_sw {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

private lemma lintegral_mul_le_Lp_mul_Lq_right_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (f : α → ℝ≥0∞) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_pos : ∀ᵐ a ∂ν, 0 < g a ∧ g a < ∞) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq ν (fun a ↦ f a * g a)
  let f₀ : α → ℝ≥0∞ := fun a ↦ u a * (g a)⁻¹
  have hu_ae : u =ᵐ[ν] f₀ * g := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    dsimp [f₀]; rw [mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hatop.ne, mul_one]
  have hf₀_le : ∀ᵐ a ∂ν, f₀ a ^ p ≤ f a ^ p := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    refine ENNReal.rpow_le_rpow ?_ hpq.nonneg; dsimp [f₀]
    calc u a * (g a)⁻¹ ≤ (f a * g a) * (g a)⁻¹ := mul_le_mul_left (hule a) _
      _ = f a := by rw [mul_assoc, ENNReal.mul_inv_cancel ha0.ne' hatop.ne, mul_one]
  calc ∫⁻ a, f a * g a ∂ν = ∫⁻ a, (f₀ * g) a ∂ν := hueq.trans (lintegral_congr_ae hu_ae)
    _ ≤ (∫⁻ a, f₀ a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hum.aemeasurable.mul hg.inv) hg
    _ ≤ _ := mul_le_mul_left
      (ENNReal.rpow_le_rpow (lintegral_mono_ae hf₀_le) (by positivity [hpq.pos])) _

private lemma setLIntegral_rpow_le_withDensity_mul_dual_sw {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 1 < p) {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) {S : Set α} (hSm : MeasurableSet S) (f : α → ℝ≥0∞) :
    (∫⁻ y in S, f y ∂μ) ^ p ≤
      (∫⁻ y in S, f y ^ p ∂(μ.withDensity w)) *
        (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let g₁ : α → ℝ≥0∞ := fun y ↦ f y * w y ^ (1 / p); let g₂ : α → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1 : ∫⁻ y in S, f y ∂μ = ∫⁻ y in S, g₁ y * g₂ y ∂μ :=
    lintegral_congr_ae <| (ae_restrict_of_ae hw_pos).mono fun y ⟨hy0, hytop⟩ ↦ by
      dsimp [g₁, g₂]
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero,
        mul_one]
  have hhold := lintegral_mul_le_Lp_mul_Lq_right_ae (μ.restrict S) hpq g₁ (g := g₂)
    (hw_meas.restrict.pow_const _)
    (ae_restrict_of_ae (ae_pos_lt_top_rpow_neg_sw hw_pos (s := 1 / p) (by positivity)))
  have hg₁p : ∫⁻ y in S, g₁ y ^ p ∂μ = ∫⁻ y in S, f y ^ p ∂(μ.withDensity w) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw_meas.restrict _ hSm
      (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp [g₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm]
  have hg₂q : ∀ y, g₂ y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  calc (∫⁻ y in S, f y ∂μ) ^ p
    _ ≤ ((∫⁻ y in S, g₁ y ^ p ∂μ) ^ (1 / p) *
          (∫⁻ y in S, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))) ^ p :=
      h1 ▸ ENNReal.rpow_le_rpow hhold hp_pos.le
    _ = _ := by
      simp_rw [hg₂q, one_div_div, hg₁p]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]

private lemma withDensity_set_pos_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ y ∂μ, 0 < w y)
    {S : Set α} (hSm : MeasurableSet S) (hS0 : 0 < μ S) : 0 < (μ.withDensity w) S := by
  rw [withDensity_apply _ hSm, lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
    lintegral_pos_iff_support hw_meas.measurable_mk]
  have hae : ∀ᵐ y ∂μ.restrict S, y ∈ Function.support (hw_meas.mk w) := by
    filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
    exact Function.mem_support.mpr (hmk ▸ hy.ne')
  by_contra hle; have huniv : (μ.restrict S) univ = 0 := by
    rw [← union_compl_self (Function.support (hw_meas.mk w))]
    exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
  rw [Measure.restrict_apply_univ] at huniv; exact hS0.ne' huniv

private lemma withDensity_set_lt_top_of_prod_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) {S : Set α} (hSm : MeasurableSet S)
    (hS0 : 0 < μ S) (hStop : μ S < ∞)
    (hprod : (⨍⁻ y in S, w y ∂μ) * (⨍⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) < ∞) :
    (μ.withDensity w) S < ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let σ : α → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
  have havg_σ_pos : 0 < ⨍⁻ y in S, σ y ∂μ := by
    rw [setLAverage_eq, ← withDensity_apply _ hSm]
    exact ENNReal.div_pos (withDensity_set_pos_sw (hw_meas.pow_const _)
      ((ae_pos_lt_top_rpow_neg_sw hw_pos (by positivity)).mono fun _ h ↦ h.1) hSm hS0).ne' hStop.ne
  have havg_σ_top : ⨍⁻ y in S, σ y ∂μ < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have havg_w_pos : ⨍⁻ y in S, w y ∂μ ≠ 0 := by
      rw [setLAverage_eq, ← withDensity_apply _ hSm]
      exact (ENNReal.div_pos
        (withDensity_set_pos_sw hw_meas (hw_pos.mono fun _ h ↦ h.1) hSm hS0).ne' hStop.ne).ne'
    rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top havg_w_pos] at hprod
    exact lt_irrefl ∞ hprod
  have havg_w_lt : ⨍⁻ y in S, w y ∂μ < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (ENNReal.rpow_pos havg_σ_pos havg_σ_top.ne).ne'] at hprod
    exact lt_irrefl ∞ hprod
  rw [withDensity_apply _ hSm, ← measure_mul_setLAverage _ hStop.ne]
  exact ENNReal.mul_lt_top hStop havg_w_lt

private lemma one_le_mul_rpow_setLAverage_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) {S : Set α} (hS0 : 0 < μ S) (hStop : μ S ≠ ∞) :
    1 ≤ (⨍⁻ y in S, w y ∂μ) * (⨍⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let f : α → ℝ≥0∞ := fun y ↦ w y ^ (1 / p); let g : α → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1_ae : (fun _ : α ↦ (1 : ℝ≥0∞)) =ᵐ[μ.restrict S] f * g := by
    filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hytop⟩
    dsimp [f, g]; rw [← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero]
  have hμS : μ S ≤ (∫⁻ y in S, w y ∂μ) ^ (1 / p) *
      (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ ((p - 1) / p) := by
    calc μ S = ∫⁻ y in S, (f * g) y ∂μ := (setLIntegral_one S).symm.trans (lintegral_congr_ae h1_ae)
      _ ≤ (∫⁻ y in S, f y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in S, g y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hpq
          (hw_meas.restrict.pow_const _) (hw_meas.restrict.pow_const _)
      _ = _ := by
        simp_rw [show ∀ y, f y ^ p = w y from fun y ↦ by
            dsimp [f]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one],
          show ∀ y, g y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) from fun y ↦ by
            dsimp [g]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne'],
          one_div_div]
  have hμSp : μ S ^ p ≤ (∫⁻ y in S, w y ∂μ) *
      (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    (ENNReal.rpow_le_rpow hμS hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le]
  calc (1 : ℝ≥0∞)
    _ = μ S ^ p / μ S ^ p := (ENNReal.div_self (ENNReal.rpow_pos hS0 hStop).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hStop)).symm
    _ ≤ ((∫⁻ y in S, w y ∂μ) * (∫⁻ y in S, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) / μ S ^ p :=
      ENNReal.div_le_div_right hμSp _
    _ = _ := by
      rw [← mul_rpow_sub_one_eq_rpow_sw hS0.ne' hStop p, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (.inl hS0.ne') (.inl hStop), ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]; ring

private lemma rpow_div_measure_mul_withDensity_set_le_sw {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 1 < p) {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) {R S : Set α} (hRm : MeasurableSet R)
    (hR0 : 0 < μ R) (hRtop : μ R ≠ ∞) (hSm : MeasurableSet S) (hSR : S ⊆ R) :
    (μ S / μ R) ^ p * (μ.withDensity w) R ≤
      ((⨍⁻ y in R, w y ∂μ) * (⨍⁻ y in R, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
        (μ.withDensity w) S := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let f : α → ℝ≥0∞ := S.indicator fun _ ↦ 1
  have hfp : (fun y ↦ f y ^ p) = f := by
    ext y; by_cases hy : y ∈ S <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp_pos]
  have hhold := setLIntegral_rpow_le_withDensity_mul_dual_sw hp hw_meas hw_pos hRm f
  rw [setLIntegral_indicator hSm, setLIntegral_one, inter_eq_left.mpr hSR, hfp,
    setLIntegral_indicator hSm, setLIntegral_one, inter_eq_left.mpr hSR] at hhold
  rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, ENNReal.div_eq_inv_mul]
  calc ((μ R ^ p)⁻¹ * μ S ^ p) * (μ.withDensity w) R
    _ ≤ ((μ R ^ p)⁻¹ * ((μ.withDensity w) S *
          (∫⁻ y in R, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) * (μ.withDensity w) R :=
      mul_le_mul_left (mul_le_mul_right hhold _) _
    _ = ((μ R ^ p)⁻¹ * μ R ^ p) *
          (((⨍⁻ y in R, w y ∂μ) * (⨍⁻ y in R, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
            (μ.withDensity w) S) := by
      rw [withDensity_apply w hRm, ← measure_mul_setLAverage w hRtop,
        ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hRtop,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← mul_rpow_sub_one_eq_rpow_sw hR0.ne' hRtop p]; ring
    _ = _ := by
      rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos hR0 hRtop).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hRtop), one_mul]

private lemma ae_of_ae_withDensity_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {P : α → Prop} (hP : ∀ᵐ x ∂(μ.withDensity w), P x) : ∀ᵐ x ∂μ, P x := by
  let S := toMeasurable (μ.withDensity w) {x | ¬ P x}
  have hS_μ : μ S = 0 := by
    by_contra h0
    exact (withDensity_set_pos_sw hw_meas hw_pos (measurableSet_toMeasurable _ _)
      (pos_iff_ne_zero.mpr h0)).ne' (by rw [measure_toMeasurable]; exact ae_iff.mp hP)
  exact (ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hS_μ)).mono fun _ h ↦ h

private lemma laverage_prod_congr_ae_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w₁ w₂ : α → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) (p : ℝ) (S : Set α) :
    (⨍⁻ x in S, w₁ x ∂μ) * (⨍⁻ x in S, w₁ x ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) =
      (⨍⁻ x in S, w₂ x ∂μ) * (⨍⁻ x in S, w₂ x ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
  congr 1; · exact laverage_congr (ae_restrict_of_ae h)
  · congr 1; exact laverage_congr ((ae_restrict_of_ae h).mono fun y hy ↦ by dsimp; rw [hy])

end Helpers

/-! ### 1. Strong and Dyadic Strong Muckenhoupt Weights -/

section StrongMuckenhoupt

/-- The strong Muckenhoupt $A_p(\mathcal{R})$ characteristic `[w]_{A_p(\mathcal{R})}` on
`Fin d → ℝ`, taking the supremum over all axis-parallel rectangles `R`. -/
@[expose] noncomputable def strongMuckenhouptConst (d : ℕ) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R),
    (⨍⁻ x in R, w x ∂volume) * (⨍⁻ x in R, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)

theorem strongMuckenhouptConst_def (d : ℕ) (p : ℝ) (w : (Fin d → ℝ) → ℝ≥0∞) :
    strongMuckenhouptConst d p w = ⨆ (R : Set (Fin d → ℝ)) (_ : IsAxisParallelRect d R),
      (⨍⁻ x in R, w x ∂volume) * (⨍⁻ x in R, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := rfl

theorem mul_rpow_setLAverage_le_strongMuckenhouptConst {d : ℕ} (p : ℝ) (w : (Fin d → ℝ) → ℝ≥0∞)
    {R : Set (Fin d → ℝ)} (hR : IsAxisParallelRect d R) :
    (⨍⁻ x in R, w x ∂volume) * (⨍⁻ x in R, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      strongMuckenhouptConst d p w := le_iSup₂_of_le R hR le_rfl

theorem strongMuckenhouptConst_le_iff {d : ℕ} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞} {K : ℝ≥0∞} :
    strongMuckenhouptConst d p w ≤ K ↔ ∀ R : Set (Fin d → ℝ), IsAxisParallelRect d R →
      (⨍⁻ x in R, w x ∂volume) * (⨍⁻ x in R, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤ K :=
  ⟨fun h _ hR ↦ (mul_rpow_setLAverage_le_strongMuckenhouptConst p w hR).trans h, iSup₂_le⟩

theorem strongMuckenhouptConst_congr_ae {d : ℕ} {p : ℝ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (h : w₁ =ᵐ[volume] w₂) : strongMuckenhouptConst d p w₁ = strongMuckenhouptConst d p w₂ :=
  iSup_congr fun R ↦ iSup_congr fun _ ↦ laverage_prod_congr_ae_sw h p R

/-- A weight `w : (Fin d → ℝ) → ℝ≥0∞` belongs to the strong Muckenhoupt class $A_p(\mathcal{R})$. -/
@[expose] def IsStrongMuckenhouptWeight (d : ℕ) (p : ℝ) (w : (Fin d → ℝ) → ℝ≥0∞) : Prop :=
  AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ strongMuckenhouptConst d p w < ∞

theorem isStrongMuckenhouptWeight_def (d : ℕ) (p : ℝ) (w : (Fin d → ℝ) → ℝ≥0∞) :
    IsStrongMuckenhouptWeight d p w = (AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ strongMuckenhouptConst d p w < ∞) := rfl

@[simp, grind =]
theorem isStrongMuckenhouptWeight_iff {d : ℕ} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞} :
    IsStrongMuckenhouptWeight d p w ↔ AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ strongMuckenhouptConst d p w < ∞ := Iff.rfl

theorem IsStrongMuckenhouptWeight.congr_ae {d : ℕ} {p : ℝ} {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞}
    (h : IsStrongMuckenhouptWeight d p w₁) (heq : w₁ =ᵐ[volume] w₂) :
    IsStrongMuckenhouptWeight d p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    strongMuckenhouptConst_congr_ae heq ▸ h.2.2⟩

/-- The dyadic strong Muckenhoupt $A_p(\mathcal{R}_d)$ characteristic `[w]_{A_p(\mathcal{R}_d)}`. -/
@[expose] noncomputable def dyadicStrongMuckenhouptConst {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : Fin d → ℤ) (m : Fin d → ℤ),
    (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) *
      (⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)

theorem dyadicStrongMuckenhouptConst_def {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst 𝒟 p w = ⨆ (k : Fin d → ℤ) (m : Fin d → ℤ),
      (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) *
        (⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := rfl

theorem mul_rpow_setLAverage_dyadicRect_le {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) (k m : Fin d → ℤ) :
    (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) *
      (⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      dyadicStrongMuckenhouptConst 𝒟 p w := le_iSup₂_of_le k m le_rfl

theorem dyadicStrongMuckenhouptConst_le_iff {d : ℕ} {𝒟 : Fin d → DyadicGrid} {p : ℝ}
    {w : (Fin d → ℝ) → ℝ≥0∞} {K : ℝ≥0∞} :
    dyadicStrongMuckenhouptConst 𝒟 p w ≤ K ↔ ∀ k m : Fin d → ℤ,
      (⨍⁻ x in dyadicRect 𝒟 k m, w x ∂volume) *
        (⨍⁻ x in dyadicRect 𝒟 k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤ K :=
  ⟨fun h k m ↦ (mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m).trans h, iSup₂_le⟩

theorem dyadicStrongMuckenhouptConst_congr_ae {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞} (h : w₁ =ᵐ[volume] w₂) :
    dyadicStrongMuckenhouptConst 𝒟 p w₁ = dyadicStrongMuckenhouptConst 𝒟 p w₂ :=
  iSup_congr fun k ↦ iSup_congr fun m ↦ laverage_prod_congr_ae_sw h p (dyadicRect 𝒟 k m)

/-- A weight `w : (Fin d → ℝ) → ℝ≥0∞` belongs to the dyadic strong Muckenhoupt class
$A_p(\mathcal{R}_d)$. -/
@[expose] def IsDyadicStrongMuckenhouptWeight {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) : Prop :=
  AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧
    dyadicStrongMuckenhouptConst 𝒟 p w < ∞

theorem isDyadicStrongMuckenhouptWeight_def {d : ℕ} (𝒟 : Fin d → DyadicGrid) (p : ℝ)
    (w : (Fin d → ℝ) → ℝ≥0∞) :
    IsDyadicStrongMuckenhouptWeight 𝒟 p w = (AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ dyadicStrongMuckenhouptConst 𝒟 p w < ∞) := rfl

@[simp, grind =]
theorem isDyadicStrongMuckenhouptWeight_iff {d : ℕ} {𝒟 : Fin d → DyadicGrid} {p : ℝ}
    {w : (Fin d → ℝ) → ℝ≥0∞} :
    IsDyadicStrongMuckenhouptWeight 𝒟 p w ↔ AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ dyadicStrongMuckenhouptConst 𝒟 p w < ∞ := Iff.rfl

theorem IsDyadicStrongMuckenhouptWeight.congr_ae {d : ℕ} {𝒟 : Fin d → DyadicGrid} {p : ℝ}
    {w₁ w₂ : (Fin d → ℝ) → ℝ≥0∞} (h : IsDyadicStrongMuckenhouptWeight 𝒟 p w₁)
    (heq : w₁ =ᵐ[volume] w₂) : IsDyadicStrongMuckenhouptWeight 𝒟 p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    dyadicStrongMuckenhouptConst_congr_ae 𝒟 p heq ▸ h.2.2⟩

/-- The one-dimensional dyadic Muckenhoupt $A_p(G)$ characteristic `[w]_{A_p(G)}` on `ℝ`. -/
@[expose] noncomputable def dyadicMuckenhouptConst1D (G : DyadicGrid) (p : ℝ)
    (w : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (m : ℤ),
    (⨍⁻ x in G.interval k m, w x ∂volume) *
      (⨍⁻ x in G.interval k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)

theorem dyadicMuckenhouptConst1D_def (G : DyadicGrid) (p : ℝ) (w : ℝ → ℝ≥0∞) :
    dyadicMuckenhouptConst1D G p w = ⨆ (k : ℤ) (m : ℤ),
      (⨍⁻ x in G.interval k m, w x ∂volume) *
        (⨍⁻ x in G.interval k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := rfl

theorem mul_rpow_setLAverage_interval_le (G : DyadicGrid) (p : ℝ) (w : ℝ → ℝ≥0∞) (k m : ℤ) :
    (⨍⁻ x in G.interval k m, w x ∂volume) *
      (⨍⁻ x in G.interval k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤
      dyadicMuckenhouptConst1D G p w := le_iSup₂_of_le k m le_rfl

theorem dyadicMuckenhouptConst1D_le_iff {G : DyadicGrid} {p : ℝ} {w : ℝ → ℝ≥0∞} {K : ℝ≥0∞} :
    dyadicMuckenhouptConst1D G p w ≤ K ↔ ∀ k m : ℤ,
      (⨍⁻ x in G.interval k m, w x ∂volume) *
        (⨍⁻ x in G.interval k m, w x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) ≤ K :=
  ⟨fun h k m ↦ (mul_rpow_setLAverage_interval_le G p w k m).trans h, iSup₂_le⟩

theorem dyadicMuckenhouptConst1D_congr_ae (G : DyadicGrid) (p : ℝ) {w₁ w₂ : ℝ → ℝ≥0∞}
    (h : w₁ =ᵐ[volume] w₂) : dyadicMuckenhouptConst1D G p w₁ = dyadicMuckenhouptConst1D G p w₂ :=
  iSup_congr fun k ↦ iSup_congr fun m ↦ laverage_prod_congr_ae_sw h p (G.interval k m)

/-- A weight `w : ℝ → ℝ≥0∞` belongs to the one-dimensional dyadic Muckenhoupt class $A_p(G)$. -/
@[expose] def IsDyadicMuckenhouptWeight1D (G : DyadicGrid) (p : ℝ) (w : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable w volume ∧ (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ dyadicMuckenhouptConst1D G p w < ∞

theorem isDyadicMuckenhouptWeight1D_def (G : DyadicGrid) (p : ℝ) (w : ℝ → ℝ≥0∞) :
    IsDyadicMuckenhouptWeight1D G p w = (AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ dyadicMuckenhouptConst1D G p w < ∞) := rfl

@[simp, grind =]
theorem isDyadicMuckenhouptWeight1D_iff {G : DyadicGrid} {p : ℝ} {w : ℝ → ℝ≥0∞} :
    IsDyadicMuckenhouptWeight1D G p w ↔ AEMeasurable w volume ∧
      (∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) ∧ dyadicMuckenhouptConst1D G p w < ∞ := Iff.rfl

theorem IsDyadicMuckenhouptWeight1D.congr_ae {G : DyadicGrid} {p : ℝ} {w₁ w₂ : ℝ → ℝ≥0∞}
    (h : IsDyadicMuckenhouptWeight1D G p w₁) (heq : w₁ =ᵐ[volume] w₂) :
    IsDyadicMuckenhouptWeight1D G p w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    dyadicMuckenhouptConst1D_congr_ae G p heq ▸ h.2.2⟩

/-- Identification of `dyadicStrongMuckenhouptConst` in dimension `d = 1` with
`dyadicMuckenhouptConst1D (𝒟 0)`. -/
theorem dyadicStrongMuckenhouptConst_fin_one_eq (𝒟 : Fin 1 → DyadicGrid) (p : ℝ)
    (w : (Fin 1 → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst 𝒟 p w =
      dyadicMuckenhouptConst1D (𝒟 0) p (fun t ↦ w (fun _ ↦ t)) := by
  rw [dyadicStrongMuckenhouptConst_def, dyadicMuckenhouptConst1D_def,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.iSup_comp]
  refine iSup_congr fun k₀ ↦ ?_; rw [← (Equiv.funUnique (Fin 1) ℤ).symm.iSup_comp]
  refine iSup_congr fun m₀ ↦ ?_
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e.symm volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  set R : Set (Fin 1 → ℝ) :=
    dyadicRect 𝒟 ((Equiv.funUnique (Fin 1) ℤ).symm k₀) ((Equiv.funUnique (Fin 1) ℤ).symm m₀)
  have hpre : e.symm ⁻¹' R = (𝒟 0).interval k₀ m₀ := by
    ext t; simp [R, e, dyadicRect_def, Equiv.funUnique]
  have hvol : volume R = volume ((𝒟 0).interval k₀ m₀) := by
    rw [← hpre, ← he.map_eq, Measure.map_apply e.symm.measurable (measurableSet_dyadicRect _ _ _)]
  have havg : ∀ g : (Fin 1 → ℝ) → ℝ≥0∞,
      ⨍⁻ x in R, g x ∂volume = ⨍⁻ t in (𝒟 0).interval k₀ m₀, g (fun _ ↦ t) ∂volume := fun g ↦ by
    rw [setLAverage_eq, setLAverage_eq, hvol, ← hpre]
    congr 1; exact (he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding g R).symm
  rw [havg w, havg (fun x ↦ w x ^ (-(1 / (p - 1))))]

/-- Dimension-`1` equivalence between `IsDyadicStrongMuckenhouptWeight` and
`IsDyadicMuckenhouptWeight1D`. -/
theorem isDyadicStrongMuckenhouptWeight_fin_one_iff (𝒟 : Fin 1 → DyadicGrid) (p : ℝ)
    (w : (Fin 1 → ℝ) → ℝ≥0∞) :
    IsDyadicStrongMuckenhouptWeight 𝒟 p w ↔
      IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun t ↦ w (fun _ ↦ t)) := by
  have he : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he' : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [isDyadicStrongMuckenhouptWeight_iff, isDyadicMuckenhouptWeight1D_iff,
    dyadicStrongMuckenhouptConst_fin_one_eq]
  refine ⟨fun h ↦ ⟨h.1.comp_quasiMeasurePreserving he.quasiMeasurePreserving,
      he.quasiMeasurePreserving.ae h.2.1, h.2.2⟩, fun h ↦ ⟨?_, ?_, h.2.2⟩⟩
  · exact (h.1.comp_quasiMeasurePreserving he'.quasiMeasurePreserving).congr (.of_forall fun x ↦ by
      dsimp [MeasurableEquiv.funUnique]; congr 1; ext i; fin_cases i; rfl)
  · filter_upwards [he'.quasiMeasurePreserving.ae h.2.1] with x hx
    have hxeq : (fun _ : Fin 1 ↦ MeasurableEquiv.funUnique (Fin 1) ℝ x) = x := by
      ext i; fin_cases i; rfl
    rwa [hxeq] at hx

/-- Grid comparison `dyadicStrongMuckenhouptConst 𝒟 p w ≤ strongMuckenhouptConst d p w`. -/
theorem dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    (p : ℝ) (w : (Fin d → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst 𝒟 p w ≤ strongMuckenhouptConst d p w :=
  dyadicStrongMuckenhouptConst_le_iff.mpr fun k m ↦
    mul_rpow_setLAverage_le_strongMuckenhouptConst p w
      (dyadicRect_isDyadicRect 𝒟 k m).isAxisParallelRect

/-- Every strong $A_p(\mathcal{R})$ weight belongs to $A_p(\mathcal{R}_d)$ for every `𝒟`. -/
theorem IsStrongMuckenhouptWeight.isDyadicStrongMuckenhouptWeight {d : ℕ} {p : ℝ}
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsStrongMuckenhouptWeight d p w) (𝒟 : Fin d → DyadicGrid) :
    IsDyadicStrongMuckenhouptWeight 𝒟 p w :=
  ⟨hw.1, hw.2.1, (dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst 𝒟 p w).trans_lt hw.2.2⟩

/-- Unit lower bound `1 ≤ dyadicMuckenhouptConst1D G p w` for `1 < p`. -/
theorem one_le_dyadicMuckenhouptConst1D {G : DyadicGrid} {p : ℝ} (hp : 1 < p) {w : ℝ → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    1 ≤ dyadicMuckenhouptConst1D G p w :=
  (one_le_mul_rpow_setLAverage_sw hp hw_meas hw_pos
    (G.volume_interval_pos 0 0) (G.volume_interval_ne_top 0 0)).trans
    (mul_rpow_setLAverage_interval_le G p w 0 0)

/-- Unit lower bound `1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w` for `1 < p`. -/
theorem one_le_dyadicStrongMuckenhouptConst {d : ℕ} {𝒟 : Fin d → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
  (one_le_mul_rpow_setLAverage_sw hp hw_meas hw_pos
    (volume_dyadicRect_pos 𝒟 0 0) (volume_dyadicRect_ne_top 𝒟 0 0)).trans
    (mul_rpow_setLAverage_dyadicRect_le 𝒟 p w 0 0)

theorem IsDyadicMuckenhouptWeight1D.withDensity_interval_pos {G : DyadicGrid} {p : ℝ}
    {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w) (k m : ℤ) :
    0 < (volume.withDensity w) (G.interval k m) :=
  withDensity_set_pos_sw hw.1 (hw.2.1.mono fun _ h ↦ h.1)
    (G.measurableSet_interval k m) (G.volume_interval_pos k m)

theorem IsDyadicMuckenhouptWeight1D.withDensity_interval_lt_top {G : DyadicGrid} {p : ℝ}
    {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w) (hp : 1 < p) (k m : ℤ) :
    (volume.withDensity w) (G.interval k m) < ∞ :=
  withDensity_set_lt_top_of_prod_lt hp hw.1 hw.2.1 (G.measurableSet_interval k m)
    (G.volume_interval_pos k m) (lt_top_iff_ne_top.mpr (G.volume_interval_ne_top k m))
    ((mul_rpow_setLAverage_interval_le G p w k m).trans_lt hw.2.2)

theorem IsDyadicStrongMuckenhouptWeight.withDensity_dyadicRect_pos {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (k m : Fin d → ℤ) :
    0 < (volume.withDensity w) (dyadicRect 𝒟 k m) :=
  withDensity_set_pos_sw hw.1 (hw.2.1.mono fun _ h ↦ h.1)
    (measurableSet_dyadicRect 𝒟 k m) (volume_dyadicRect_pos 𝒟 k m)

theorem IsDyadicStrongMuckenhouptWeight.withDensity_dyadicRect_lt_top {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p) (k m : Fin d → ℤ) :
    (volume.withDensity w) (dyadicRect 𝒟 k m) < ∞ :=
  withDensity_set_lt_top_of_prod_lt hp hw.1 hw.2.1 (measurableSet_dyadicRect 𝒟 k m)
    (volume_dyadicRect_pos 𝒟 k m) (lt_top_iff_ne_top.mpr (volume_dyadicRect_ne_top 𝒟 k m))
    ((mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m).trans_lt hw.2.2)

private lemma rpow_dual_term_eq_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {w : α → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) (S : Set α) :
    (⨍⁻ x in S, w x ^ (-(1 / (p - 1))) ∂μ) *
        (⨍⁻ x in S, (w x ^ (-(1 / (p - 1)))) ^ (-(1 / (q - 1))) ∂μ) ^ (q - 1) =
      ((⨍⁻ x in S, w x ∂μ) * (⨍⁻ x in S, w x ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hmul1 : (p - 1) * (q - 1) = 1 := by nlinarith [hpq.mul_eq_add]
  have hdual_inv : (fun y ↦ (w y ^ (-(1 / (p - 1)))) ^ (-(1 / (q - 1)))) =ᵐ[μ] w := by
    filter_upwards [hw] with y _
    rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * -(1 / (q - 1)) = 1 by
      rw [neg_mul_neg, one_div_mul_one_div, hmul1, div_one], ENNReal.rpow_one]
  rw [laverage_congr (ae_restrict_of_ae hdual_inv), ENNReal.mul_rpow_of_nonneg _ _ hq1.le,
    ← ENNReal.rpow_mul, hmul1, ENNReal.rpow_one, mul_comm]

private lemma dual_weight_iff_of_const_eq_sw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {C₁ C₂ : ℝ≥0∞} (hC : C₂ = C₁ ^ (q - 1)) :
    (AEMeasurable (fun x ↦ w x ^ (-(1 / (p - 1)))) μ ∧
      (∀ᵐ x ∂μ, 0 < w x ^ (-(1 / (p - 1))) ∧ w x ^ (-(1 / (p - 1))) < ∞) ∧ C₂ < ∞) ↔
    (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ C₁ < ∞) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos; rw [hC]
  refine ⟨fun ⟨_, _, hlt⟩ ↦ ⟨hw_meas, hw, ?_⟩, fun ⟨_, _, hlt⟩ ↦
    ⟨hw_meas.pow_const _, ae_pos_lt_top_rpow_neg_sw hw (one_div_nonneg.mpr hpq.sub_one_pos.le),
      ENNReal.rpow_lt_top_of_nonneg hq1.le hlt.ne⟩⟩
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_rpow_of_pos hq1] at hlt; exact lt_irrefl ∞ hlt

/-- Conjugate-exponent duality for `dyadicMuckenhouptConst1D` (`hpq : p.HolderConjugate q`). -/
theorem dyadicMuckenhouptConst1D_dual_eq (G : DyadicGrid) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : ℝ → ℝ≥0∞} (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    dyadicMuckenhouptConst1D G q (fun x ↦ w x ^ (-(1 / (p - 1)))) =
      dyadicMuckenhouptConst1D G p w ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  rw [dyadicMuckenhouptConst1D_def, dyadicMuckenhouptConst1D_def, ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun k ↦ ?_; rw [ENNReal.iSup_rpow_of_pos hq1]
  exact iSup_congr fun m ↦ rpow_dual_term_eq_sw hpq hw (G.interval k m)

/-- Conjugate-exponent duality for `IsDyadicMuckenhouptWeight1D`. -/
theorem isDyadicMuckenhouptWeight1D_dual_iff (G : DyadicGrid) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : ℝ → ℝ≥0∞} (hw_meas : AEMeasurable w volume) (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    IsDyadicMuckenhouptWeight1D G q (fun x ↦ w x ^ (-(1 / (p - 1)))) ↔
      IsDyadicMuckenhouptWeight1D G p w :=
  dual_weight_iff_of_const_eq_sw hpq hw_meas hw (dyadicMuckenhouptConst1D_dual_eq G hpq hw)

/-- Conjugate-exponent duality for `dyadicStrongMuckenhouptConst` (`hpq : p.HolderConjugate q`). -/
theorem dyadicStrongMuckenhouptConst_dual_eq {d : ℕ} (𝒟 : Fin d → DyadicGrid) {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    dyadicStrongMuckenhouptConst 𝒟 q (fun x ↦ w x ^ (-(1 / (p - 1)))) =
      dyadicStrongMuckenhouptConst 𝒟 p w ^ (q - 1) := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  rw [dyadicStrongMuckenhouptConst_def, dyadicStrongMuckenhouptConst_def,
    ENNReal.iSup_rpow_of_pos hq1]
  refine iSup_congr fun k ↦ ?_; rw [ENNReal.iSup_rpow_of_pos hq1]
  exact iSup_congr fun m ↦ rpow_dual_term_eq_sw hpq hw (dyadicRect 𝒟 k m)

/-- Conjugate-exponent duality for `IsDyadicStrongMuckenhouptWeight`. -/
theorem isDyadicStrongMuckenhouptWeight_dual_iff {d : ℕ} (𝒟 : Fin d → DyadicGrid) {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : (Fin d → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    IsDyadicStrongMuckenhouptWeight 𝒟 q (fun x ↦ w x ^ (-(1 / (p - 1)))) ↔
      IsDyadicStrongMuckenhouptWeight 𝒟 p w :=
  dual_weight_iff_of_const_eq_sw hpq hw_meas hw (dyadicStrongMuckenhouptConst_dual_eq 𝒟 hpq hw)

/-- Subset concentration on one-dimensional dyadic intervals `G.interval k m` (`1 < p`). -/
theorem IsDyadicMuckenhouptWeight1D.rpow_div_volume_mul_withDensity_interval_le {G : DyadicGrid}
    {p : ℝ} {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w) (hp : 1 < p) (k m : ℤ)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSI : S ⊆ G.interval k m) :
    (volume S / volume (G.interval k m)) ^ p * (volume.withDensity w) (G.interval k m) ≤
      dyadicMuckenhouptConst1D G p w * (volume.withDensity w) S :=
  (rpow_div_measure_mul_withDensity_set_le_sw hp hw.1 hw.2.1 (G.measurableSet_interval k m)
    (G.volume_interval_pos k m) (G.volume_interval_ne_top k m) hSm hSI).trans
    (mul_le_mul_left (mul_rpow_setLAverage_interval_le G p w k m) _)

/-- Subset concentration on product dyadic rectangles `dyadicRect 𝒟 k m` (`1 < p`). -/
theorem IsDyadicStrongMuckenhouptWeight.rpow_div_volume_mul_withDensity_le {d : ℕ}
    {𝒟 : Fin d → DyadicGrid} {p : ℝ} {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) (hp : 1 < p) (k m : Fin d → ℤ)
    {S : Set (Fin d → ℝ)} (hSm : MeasurableSet S) (hSR : S ⊆ dyadicRect 𝒟 k m) :
    (volume S / volume (dyadicRect 𝒟 k m)) ^ p * (volume.withDensity w) (dyadicRect 𝒟 k m) ≤
      dyadicStrongMuckenhouptConst 𝒟 p w * (volume.withDensity w) S :=
  (rpow_div_measure_mul_withDensity_set_le_sw hp hw.1 hw.2.1 (measurableSet_dyadicRect 𝒟 k m)
    (volume_dyadicRect_pos 𝒟 k m) (volume_dyadicRect_ne_top 𝒟 k m) hSm hSR).trans
    (mul_le_mul_left (mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m) _)

end StrongMuckenhoupt

/-! ### 2. One-Dimensional Dyadic Weighted Bounds -/

section DyadicWeighted1D

private def czSubintervalFamily (a b : ℝ) (Q : (Σ n : ℕ, Fin (2 ^ n)) → Prop)
    (q : Σ n : ℕ, Fin (2 ^ n)) : Set ℝ := {x ∈ dyadicSubinterval a b q.1 q.2 | Q q}

private lemma czSubintervalFamily_eq_of_pos {a b : ℝ} {Q : (Σ n : ℕ, Fin (2 ^ n)) → Prop}
    {q : Σ n : ℕ, Fin (2 ^ n)} (hq : Q q) :
    czSubintervalFamily a b Q q = dyadicSubinterval a b q.1 q.2 :=
  ext fun _ ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hq⟩⟩

private lemma czSubintervalFamily_eq_empty {a b : ℝ} {Q : (Σ n : ℕ, Fin (2 ^ n)) → Prop}
    {q : Σ n : ℕ, Fin (2 ^ n)} (hq : ¬ Q q) : czSubintervalFamily a b Q q = ∅ :=
  ext fun _ ↦ ⟨fun h ↦ (hq h.2).elim, False.elim⟩

private lemma measurableSet_czSubintervalFamily (a b : ℝ) (Q : (Σ n : ℕ, Fin (2 ^ n)) → Prop)
    (q : Σ n : ℕ, Fin (2 ^ n)) : MeasurableSet (czSubintervalFamily a b Q q) := by
  by_cases hq : Q q
  · rw [czSubintervalFamily_eq_of_pos hq]; exact measurableSet_dyadicSubinterval _ _ _ _
  · rw [czSubintervalFamily_eq_empty hq]; exact MeasurableSet.empty

private lemma pairwise_disjoint_czSubintervalFamily {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ≥0∞)
    (t : ℝ≥0∞) {Q : (Σ n : ℕ, Fin (2 ^ n)) → Prop}
    (hQ : ∀ q, Q q → IsMaximalDyadic a b w t q) :
    Pairwise (Disjoint on czSubintervalFamily a b Q) := fun _ _ hne ↦
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ disjoint_left.mp
    (pairwiseDisjoint_dyadicSubinterval_of_isMaximalDyadic hab w t
      (fun h ↦ hne (congrArg Subtype.val h) :
        (⟨_, hQ _ hx₁.2⟩ : {q // IsMaximalDyadic a b w t q}) ≠ ⟨_, hQ _ hx₂.2⟩)) hx₁.1 hx₂.1

private lemma dyadicSubinterval_subset_of_mem_of_le {a b : ℝ} (hab : a < b)
    {q r : Σ n : ℕ, Fin (2 ^ n)} (hle : q.1 ≤ r.1)
    {x : ℝ} (hxQ : x ∈ dyadicSubinterval a b q.1 q.2)
    (hxR : x ∈ dyadicSubinterval a b r.1 r.2) :
    dyadicSubinterval a b r.1 r.2 ⊆ dyadicSubinterval a b q.1 q.2 := by
  rcases dyadicSubinterval_dichotomy hab.le q.2 r.2 with hsub | hsub | hdisj
  · have heq : q.1 = r.1 := by
      by_contra hne; have hv := measure_mono hsub (μ := volume)
      rw [volume_dyadicSubinterval, volume_dyadicSubinterval, ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))] at hv
      exact not_lt.mpr ((div_le_div_iff_of_pos_left (sub_pos.mpr hab) (by positivity)
        (by positivity)).mp hv) (pow_lt_pow_right₀ one_lt_two (lt_of_le_of_ne hle hne))
    rcases q with ⟨n, j₁⟩; rcases r with ⟨m, j₂⟩; dsimp only at heq; subst heq
    have hba : 0 < b - a := sub_pos.mpr hab; have h2 : (0 : ℝ) < 2 ^ n := by positivity
    by_contra hnsub; obtain ⟨y, hy₂, hy₁⟩ := not_subset.mp hnsub
    rw [dyadicSubinterval_def, mem_Ico] at hy₁ hy₂ hxQ hxR
    have hle_j : (j₂ : ℝ) ≤ (j₁ : ℝ) := by
      by_contra hgt; push Not at hgt
      have h1 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast (Nat.cast_lt.mp hgt)
      linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hba.le) h2.le]
    have hge_j : (j₁ : ℝ) ≤ (j₂ : ℝ) := by
      by_contra hlt'; push Not at hlt'
      have h1 : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast (Nat.cast_lt.mp hlt')
      linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hba.le) h2.le]
    have hj_eq : j₁ = j₂ := Fin.ext (Nat.cast_injective (le_antisymm hge_j hle_j))
    subst hj_eq
    exact hy₁ hy₂
  · exact hsub
  · exact (disjoint_left.mp hdisj hxQ hxR).elim

private lemma withDensity_dyadic_cz_four_mul_le {G : DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} {K : ℝ≥0} (hK : dyadicMuckenhouptConst1D G p w ≤ K) (k m : ℤ) {t : ℝ≥0∞}
    (ht_ge : ⨍⁻ x in G.interval k m, w x ∂volume ≤ t) (ht_pos : 0 < t) (ht_top : t ≠ ∞)
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    let a := G.origin k + (m : ℝ) * (2 : ℝ) ^ k
    let b := G.origin k + ((m : ℝ) + 1) * (2 : ℝ) ^ k
    (volume.withDensity w) (calderonZygmundSet a b w (4 * t)) ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K) *
        (volume.withDensity w) (calderonZygmundSet a b w t) := by
  intro a b
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hab : a < b := by dsimp [a, b]; linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) k]
  have hK1 : 1 ≤ K :=
    ENNReal.coe_le_coe.mp ((one_le_dyadicMuckenhouptConst1D hp hw_meas hw_pos).trans hK)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let P := czSubintervalFamily a b (IsMaximalDyadic a b w t)
  have hdisj_P := pairwise_disjoint_czSubintervalFamily hab.le w t fun _ h ↦ h
  have hcz_eq : calderonZygmundSet a b w t = ⋃ q, P q := by
    ext x; simp only [calderonZygmundSet_def, mem_iUnion, P, czSubintervalFamily, mem_ofPred_eq]
    exact ⟨fun ⟨⟨q, hq⟩, hx⟩ ↦ ⟨q, hx, hq⟩, fun ⟨q, hx, hq⟩ ↦ ⟨⟨q, hq⟩, hx⟩⟩
  have hU_part : calderonZygmundSet a b w (4 * t) =
      ⋃ q, P q ∩ calderonZygmundSet a b w (4 * t) := by
    rw [← iUnion_inter, ← hcz_eq, inter_eq_right.mpr
      (calderonZygmundSet_anti hab w (le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)))]
  rw [hU_part, measure_iUnion (fun _ _ hne ↦ (hdisj_P hne).mono inter_subset_left inter_subset_left)
    (fun q ↦ (measurableSet_czSubintervalFamily _ _ _ q).inter
      (measurableSet_calderonZygmundSet _ _ _ _)),
    hcz_eq, measure_iUnion hdisj_P (measurableSet_czSubintervalFamily _ _ _),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q ↦ ?_
  by_cases hq : IsMaximalDyadic a b w t q
  · rw [czSubintervalFamily_eq_of_pos hq]
    let Q : Set ℝ := dyadicSubinterval a b q.1 q.2
    let E : Set ℝ := Q ∩ calderonZygmundSet a b w (4 * t)
    have hQm : MeasurableSet Q := measurableSet_dyadicSubinterval _ _ _ _
    have hEm : MeasurableSet E := hQm.inter (measurableSet_calderonZygmundSet _ _ _ _)
    have hQ0 : 0 < volume Q := by
      rw [volume_dyadicSubinterval]
      exact ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hab) (by positivity))
    have hQtop : volume Q ≠ ∞ := by rw [volume_dyadicSubinterval]; exact ENNReal.ofReal_ne_top
    obtain ⟨k', m', hkm'⟩ :=
      G.mem_intervals_iff.mp (G.dyadicSubinterval_mem_intervals k m q.1 q.2)
    change Q = G.interval k' m' at hkm'
    have hμw_top : (volume.withDensity w) Q ≠ ∞ := by
      rw [hkm']
      exact (withDensity_set_lt_top_of_prod_lt hp hw_meas hw_pos (G.measurableSet_interval k' m')
        (G.volume_interval_pos k' m') (lt_top_iff_ne_top.mpr (G.volume_interval_ne_top k' m'))
        ((mul_rpow_setLAverage_interval_le G p w k' m').trans_lt
          (hK.trans_lt ENNReal.coe_lt_top))).ne
    let R := czSubintervalFamily a b fun r : Σ n : ℕ, Fin (2 ^ n) ↦
      IsMaximalDyadic a b w (4 * t) r ∧ dyadicSubinterval a b r.1 r.2 ⊆ Q
    have hdisj_R := pairwise_disjoint_czSubintervalFamily hab.le w (4 * t)
      (Q := fun r : Σ n : ℕ, Fin (2 ^ n) ↦
        IsMaximalDyadic a b w (4 * t) r ∧ dyadicSubinterval a b r.1 r.2 ⊆ Q) fun _ h ↦ h.1
    have hE_union : E = ⋃ r, R r := by
      ext x; dsimp only [E, R, czSubintervalFamily]
      rw [calderonZygmundSet_def, mem_inter_iff, mem_iUnion, mem_iUnion]
      refine ⟨fun ⟨hxQ, ⟨r, hr⟩, hxR⟩ ↦ ⟨r, hxR, hr, ?_⟩,
        fun ⟨r, hxR, hr, hsub⟩ ↦ ⟨hsub hxR, ⟨r, hr⟩, hxR⟩⟩
      rcases le_or_gt q.1 r.1 with hle | hlt
      · exact dyadicSubinterval_subset_of_mem_of_le hab hle hxQ hxR
      · exact absurd ((le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans_lt hr.1)
          (not_lt.mpr (hq.2 r.1 hlt r.2 (dyadicSubinterval_subset_of_mem_of_le hab hlt.le hxR hxQ)))
    have h4t_le : (4 * t) * volume E ≤ (2 * t) * volume Q := by
      rw [hE_union, measure_iUnion hdisj_R (measurableSet_czSubintervalFamily _ _ _),
        ← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum (g := fun r ↦ ∫⁻ x in R r, w x ∂volume) fun r ↦ ?_).trans ?_
      · dsimp only [R]
        by_cases h : IsMaximalDyadic a b w (4 * t) r ∧ dyadicSubinterval a b r.1 r.2 ⊆ Q
        · rw [czSubintervalFamily_eq_of_pos h, ← measure_mul_setLAverage w (by
              rw [volume_dyadicSubinterval (a := a) (b := b) r.1 r.2]; exact ENNReal.ofReal_ne_top),
            mul_comm (volume _)]
          exact mul_le_mul_left h.1.1.le _
        · rw [czSubintervalFamily_eq_empty (Q := fun r : Σ n : ℕ, Fin (2 ^ n) ↦
            IsMaximalDyadic a b w (4 * t) r ∧ dyadicSubinterval a b r.1 r.2 ⊆ Q) h]; simp
      · rw [← lintegral_iUnion (measurableSet_czSubintervalFamily _ _ _) hdisj_R, ← hE_union]
        refine (lintegral_mono_set inter_subset_left).trans ?_
        rw [← measure_mul_setLAverage w hQtop, mul_comm]
        exact mul_le_mul_left
          (setLAverage_dyadicSubinterval_le_two_mul hab (G.interval_def k m ▸ ht_ge) hq) _
    have hhalf_le : volume Q / 2 ≤ volume (Q \ E) := by
      have h2_le : volume E * 2 ≤ volume Q := by
        rw [mul_comm]; refine (ENNReal.mul_le_mul_iff_right
          (mul_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht_pos.ne')
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ht_top)).mp ?_
        exact (show (2 * t) * (2 * volume E) = (4 * t) * volume E by
          rw [← mul_assoc]; congr 1; ring).trans_le h4t_le
      have hE_half : volume E ≤ volume Q / 2 :=
        (ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          ENNReal.ofNat_ne_top).symm.trans_le (ENNReal.div_le_div_right h2_le 2)
      exact (ENNReal.add_le_add_iff_left
        (ne_top_of_le_ne_top hQtop (measure_mono inter_subset_left))).mp <|
        (add_le_add_left hE_half _).trans_eq ((ENNReal.add_halves _).trans
          (by rw [← measure_union disjoint_sdiff_self_right (hQm.diff hEm),
            union_sdiff_cancel inter_subset_left]))
    have hconc : (volume (Q \ E) / volume Q) ^ p * (volume.withDensity w) Q ≤
        (K : ℝ≥0∞) * (volume.withDensity w) (Q \ E) := by
      have h1 := rpow_div_measure_mul_withDensity_set_le_sw hp hw_meas hw_pos hQm hQ0 hQtop
        (hQm.diff hEm) sdiff_subset
      rw [hkm'] at h1 ⊢
      exact h1.trans (mul_le_mul_left ((mul_rpow_setLAverage_interval_le G p w k' m').trans hK) _)
    let c : ℝ := (2 ^ p * (K : ℝ))⁻¹
    have hc_pos : 0 < c :=
      inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos p) (NNReal.coe_pos.mpr hK_pos))
    have hcompl_ge : ENNReal.ofReal c * (volume.withDensity w) Q ≤
        (volume.withDensity w) (Q \ E) := by
      have hratio : ((2 : ℝ≥0∞) ^ p)⁻¹ ≤ (volume (Q \ E) / volume Q) ^ p :=
        (ENNReal.inv_rpow 2 p).symm.trans_le <| ENNReal.rpow_le_rpow ((le_of_eq (by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
            ENNReal.inv_mul_cancel hQ0.ne' hQtop, mul_one])).trans
          (ENNReal.div_le_div_right hhalf_le _)) hp_pos.le
      rw [show ENNReal.ofReal c = ((2 : ℝ≥0∞) ^ p * (K : ℝ≥0∞))⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos p)
          (NNReal.coe_pos.mpr hK_pos)), ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_coe_nnreal]; norm_num,
        ENNReal.mul_inv (.inl (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne')
          (.inl (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)),
        mul_comm ((2 : ℝ≥0∞) ^ p)⁻¹, mul_assoc]
      exact (mul_le_mul_right ((mul_le_mul_left hratio _).trans hconc) _).trans_eq
        (by rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hK_pos.ne')
          ENNReal.coe_ne_top, one_mul])
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hμw_top)).mp
      ((add_le_add_right hcompl_ge _).trans_eq ?_)
    rw [← measure_union disjoint_sdiff_self_right (hQm.diff hEm),
      union_sdiff_cancel inter_subset_left, ← add_mul,
      ← ENNReal.ofReal_add (reverseHolderDecayFactor_nonneg hp_pos.le hK1) hc_pos.le,
      reverseHolderDecayFactor_def, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  · simp [czSubintervalFamily_eq_empty hq]

private lemma telescoping_sum_le_two_mul_sw {a β M : ℝ} (ha : 1 ≤ a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ha_le : a ≤ 1 + (1 - β) / 2) (hM : 0 ≤ M) {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_bound : ∀ k, u k ≤ β ^ k * M) (N : ℕ) :
    (M - u 0) + ∑ k ∈ Finset.range N, a ^ (k + 1) * (u k - u (k + 1)) ≤ 2 * M := by
  have hpart : ∀ n : ℕ, (M - u 0) + ∑ k ∈ Finset.range n, a ^ (k + 1) * (u k - u (k + 1)) =
      M + (a - 1) * (∑ k ∈ Finset.range n, a ^ k * u k) - a ^ n * u n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ, pow_succ]
      ring
  have haβ_lt : a * β < 1 := by
    have := mul_le_mul_of_nonneg_right ha_le hβ0; nlinarith [sq_nonneg (1 - β)]
  have h1sub : 0 < 1 - a * β := sub_pos.mpr haβ_lt
  have hgeom : ∑ k ∈ Finset.range N, a ^ k * u k ≤ M / (1 - a * β) :=
    (Finset.sum_le_sum fun k _ ↦ (mul_pow a β k ▸ mul_assoc (a ^ k) (β ^ k) M ▸
      mul_le_mul_of_nonneg_left (hu_bound k) (pow_nonneg (zero_le_one.trans ha) k))).trans
      (by rw [← Finset.sum_mul, div_eq_inv_mul, geom_sum_eq haβ_lt.ne, ← neg_div_neg_eq, neg_sub,
            neg_sub, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (inv_nonneg.mpr h1sub.le)
            (sub_le_self 1 (pow_nonneg (mul_nonneg (zero_le_one.trans ha) hβ0) N))) hM)
  have hcoef : (a - 1) / (1 - a * β) ≤ 1 := by
    rw [div_le_one h1sub]
    nlinarith [mul_le_mul_of_nonneg_right ha_le (by linarith : 0 ≤ 1 + β), sq_nonneg (1 - β)]
  rw [hpart]
  linarith [mul_nonneg (pow_nonneg (zero_le_one.trans ha) N) (hu_nonneg N),
    mul_le_mul_of_nonneg_left hgeom (sub_nonneg.mpr ha), mul_le_mul_of_nonneg_right hcoef hM,
    show (a - 1) * (M / (1 - a * β)) = ((a - 1) / (1 - a * β)) * M by ring]

/-- **Dyadic-grid Reverse Hölder inequality.** For `1 < p`, `w ∈ IsDyadicMuckenhouptWeight1D G p`
with `dyadicMuckenhouptConst1D G p w ≤ K` (`K : ℝ≥0`), and `0 < δ ≤ reverseHolderExponent p K`,
`⨍⁻ x in G.interval k m, w x ^ (1 + δ) ∂volume ≤
2 * (⨍⁻ x in G.interval k m, w x ∂volume) ^ (1 + δ)`. -/
theorem IsDyadicMuckenhouptWeight1D.rpow_setLAverage_interval_le_two_mul {G : DyadicGrid} {p : ℝ}
    {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : dyadicMuckenhouptConst1D G p w ≤ K) (k m : ℤ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    ⨍⁻ x in G.interval k m, w x ^ (1 + δ) ∂volume ≤
      2 * (⨍⁻ x in G.interval k m, w x ∂volume) ^ (1 + δ) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hK1 : 1 ≤ K :=
    ENNReal.coe_le_coe.mp ((one_le_dyadicMuckenhouptConst1D hp hw.1 hw.2.1).trans hK)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let a : ℝ := G.origin k + (m : ℝ) * (2 : ℝ) ^ k
  let b : ℝ := G.origin k + ((m : ℝ) + 1) * (2 : ℝ) ^ k
  have hab : a < b := by dsimp [a, b]; linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) k]
  have hI_eq : G.interval k m = Ico a b := G.interval_def k m
  let ν : Measure ℝ := volume.withDensity w; let I : Set ℝ := Ico a b
  let A : ℝ≥0∞ := ⨍⁻ x in I, w x ∂volume
  let U : ℕ → Set ℝ := fun n ↦ calderonZygmundSet a b w ((4 : ℝ≥0∞) ^ n * A)
  let β : ℝ := reverseHolderDecayFactor p K
  have hβ0 : 0 ≤ β := reverseHolderDecayFactor_nonneg hp_pos.le hK1
  have hβ1 : β < 1 := reverseHolderDecayFactor_lt_one p hK_pos
  have hνI_pos : 0 < ν I := by dsimp [ν, I]; rw [← hI_eq]; exact hw.withDensity_interval_pos k m
  have hνI_top : ν I ≠ ∞ := by
    dsimp [ν, I]; rw [← hI_eq]; exact (hw.withDensity_interval_lt_top hp k m).ne
  have hA_pos : 0 < A := by
    dsimp [A]; rw [setLAverage_eq, ← withDensity_apply w measurableSet_Ico]
    exact ENNReal.div_pos hνI_pos.ne' (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hA_top : A ≠ ∞ := by
    dsimp [A]; rw [setLAverage_eq, ← withDensity_apply w measurableSet_Ico]
    exact ENNReal.div_ne_top hνI_top
      (by rw [Real.volume_Ico]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  have hU_meas : ∀ n, MeasurableSet (U n) := fun _ ↦ measurableSet_calderonZygmundSet _ _ _ _
  have hU_sub_I : ∀ n, U n ⊆ I := fun _ ↦ calderonZygmundSet_subset_Ico hab.le _ _
  have hU_anti : Antitone U := fun _ _ hmn ↦ calderonZygmundSet_anti hab w
    (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 4) hmn) A)
  have hU_decay : ∀ n, ν (U n) ≤ ENNReal.ofReal (β ^ n) * ν I := by
    intro n; induction n with
    | zero => simpa only [pow_zero, one_mul, ENNReal.ofReal_one] using measure_mono (hU_sub_I 0)
    | succ n ih =>
      have hstep := withDensity_dyadic_cz_four_mul_le hp hK k m
        ((show A = ⨍⁻ x in G.interval k m, w x ∂volume by dsimp [A, I]; rw [hI_eq]) ▸
          le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 4)))
        (ENNReal.mul_pos (pow_ne_zero n (by norm_num : (4 : ℝ≥0∞) ≠ 0)) hA_pos.ne')
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hA_top) hw.1 hw.2.1
      dsimp only at hstep
      rw [show (4 : ℝ≥0∞) * ((4 : ℝ≥0∞) ^ n * A) = (4 : ℝ≥0∞) ^ (n + 1) * A by
        rw [pow_succ']; ring] at hstep
      exact (hstep.trans (mul_le_mul_right ih _)).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul hβ0, pow_succ'])
  have hU_top : ∀ n, ν (U n) ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hνI_top (measure_mono (hU_sub_I n))
  have hinter_zero : ν (⋂ n, U n) = 0 := by
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (β ^ n) * ν I) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)) (.inr hνI_top)
      rw [ENNReal.ofReal_zero, zero_mul] at h1
      exact h1
    exact le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦
        (measure_mono (iInter_subset U n)).trans (hU_decay n)) bot_le
  have hI_part : I = (I \ U 0) ∪ (⋃ n : ℕ, U n \ U (n + 1)) ∪ (⋂ n : ℕ, U n) := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hx0 : x ∈ U 0
      · by_cases hall : ∀ n, x ∈ U n
        · exact Or.inr (mem_iInter.mpr hall)
        · push Not at hall; classical
          cases hm : Nat.find hall with
          | zero => exact (Nat.find_spec hall (hm ▸ hx0)).elim
          | succ n => exact Or.inl (Or.inr (mem_iUnion.mpr
              ⟨n, not_not.mp fun hnk ↦ Nat.find_min hall (hm ▸ Nat.lt_succ_self n) hnk,
                hm ▸ Nat.find_spec hall⟩))
      · exact Or.inl (Or.inl ⟨hx, hx0⟩)
    · rintro ((⟨hx, _⟩ | hx) | hx)
      · exact hx
      · obtain ⟨n, hxn, _⟩ := mem_iUnion.mp hx; exact hU_sub_I n hxn
      · exact hU_sub_I 0 (mem_iInter.mp hx 0)
  have hdisj_shell : Pairwise (Disjoint on fun n : ℕ ↦ U n \ U (n + 1)) := by
    intro j l hne; wlog hlt : j < l generalizing j l
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    exact disjoint_left.mpr fun _ hxj hxl ↦ hxj.2 (hU_anti (Nat.succ_le_of_lt hlt) hxl.1)
  have hdisj_0_shell : Disjoint (I \ U 0) (⋃ n : ℕ, U n \ U (n + 1)) :=
    disjoint_left.mpr fun _ hx0 hxs ↦ by
      obtain ⟨n, hxn, _⟩ := mem_iUnion.mp hxs; exact hx0.2 (hU_anti (Nat.zero_le n) hxn)
  have hdisj_inter : Disjoint ((I \ U 0) ∪ (⋃ n : ℕ, U n \ U (n + 1))) (⋂ n : ℕ, U n) :=
    disjoint_left.mpr fun _ hx hxi ↦ hx.elim (fun h ↦ h.2 (mem_iInter.mp hxi 0)) fun hxs ↦ by
      obtain ⟨n, _, hxnk⟩ := mem_iUnion.mp hxs; exact hxnk (mem_iInter.mp hxi (n + 1))
  have hlhs_eq : ∫⁻ x in I, w x ^ (1 + δ) ∂volume = ∫⁻ x in I, w x ^ δ ∂ν := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
      measurableSet_Ico (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae (ae_restrict_of_ae (hw.2.1.mono fun x ⟨hx0, hxtop⟩ ↦ ?_))
    dsimp; rw [ENNReal.rpow_add 1 δ hx0.ne' hxtop.ne, ENNReal.rpow_one]
  have hν_ae_le : ∀ n : ℕ, ∀ᵐ x ∂ν, x ∈ I \ U n → w x ≤ (4 : ℝ≥0∞) ^ n * A := fun _ ↦
    (withDensity_absolutelyContinuous volume w) <| ae_le_of_not_mem_calderonZygmundSet hab hw.1
      (by rw [← withDensity_apply w measurableSet_Ico]; exact hνI_top) _
  have hterm0 : ∫⁻ x in I \ U 0, w x ^ δ ∂ν ≤ A ^ δ * ν (I \ U 0) :=
    (lintegral_mono_ae <| by
      filter_upwards [ae_restrict_of_ae (hν_ae_le 0),
        ae_restrict_mem (measurableSet_Ico.diff (hU_meas 0))] with _ hx hxm
      simpa only [pow_zero, one_mul] using ENNReal.rpow_le_rpow (hx hxm) hδ.1.le).trans_eq
      (setLIntegral_const (I \ U 0) (A ^ δ))
  have htermn : ∀ n : ℕ, ∫⁻ x in U n \ U (n + 1), w x ^ δ ∂ν ≤
      A ^ δ * (ENNReal.ofReal ((4 ^ δ) ^ (n + 1)) * ν (U n \ U (n + 1))) := fun n ↦
    (lintegral_mono_ae (g := fun _ ↦ ((4 : ℝ≥0∞) ^ (n + 1) * A) ^ δ) <| by
      filter_upwards [ae_restrict_of_ae (hν_ae_le (n + 1)),
        ae_restrict_mem ((hU_meas n).diff (hU_meas (n + 1)))] with _ hx ⟨hxn, hxnk⟩
      exact ENNReal.rpow_le_rpow (hx ⟨hU_sub_I n hxn, hxnk⟩) hδ.1.le).trans_eq <| by
      rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hδ.1.le, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm ((n + 1 : ℕ) : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast,
        show (4 : ℝ≥0∞) ^ δ = ENNReal.ofReal ((4 : ℝ) ^ δ) by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) δ)]; ring
  have hseries_le : ν (I \ U 0) +
      ∑' n : ℕ, ENNReal.ofReal ((4 ^ δ) ^ (n + 1)) * ν (U n \ U (n + 1)) ≤ 2 * ν I := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]; refine iSup_le fun N ↦ ?_
    let u : ℕ → ℝ := fun n ↦ (ν (U n)).toReal; let M : ℝ := (ν I).toReal
    have ha_le : (4 : ℝ) ^ δ ≤ 1 + (1 - β) / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ.2).trans_eq <| by
        rw [four_rpow_reverseHolderExponent p hK_pos]; dsimp [β]
        rw [reverseHolderDecayFactor_def]; ring
    have hu_bound : ∀ n, u n ≤ β ^ n * M := fun n ↦ by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hβ0 n)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνI_top) (hU_decay n)
    have hdiff0 : ν (I \ U 0) = ENNReal.ofReal (M - u 0) := by
      rw [measure_sdiff (hU_sub_I 0) (hU_meas 0).nullMeasurableSet (hU_top 0),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top hνI_top),
        ENNReal.toReal_sub_of_le (measure_mono (hU_sub_I 0)) hνI_top]
    have hdiffn : ∀ n, ν (U n \ U (n + 1)) = ENNReal.ofReal (u n - u (n + 1)) := fun n ↦ by
      rw [measure_sdiff (hU_anti (Nat.le_succ n)) (hU_meas (n + 1)).nullMeasurableSet (hU_top _),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hU_top n)),
        ENNReal.toReal_sub_of_le (measure_mono (hU_anti (Nat.le_succ n))) (hU_top n)]
    have hterm_nonneg : ∀ n, 0 ≤ ((4 : ℝ) ^ δ) ^ (n + 1) * (u n - u (n + 1)) := fun n ↦
      mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) δ) _)
        (sub_nonneg.mpr (ENNReal.toReal_mono (hU_top n) (measure_mono (hU_anti (Nat.le_succ n)))))
    rw [hdiff0, show ∑ n ∈ Finset.range N, ENNReal.ofReal ((4 ^ δ) ^ (n + 1)) *
        ν (U n \ U (n + 1)) = ENNReal.ofReal (∑ n ∈ Finset.range N,
          ((4 : ℝ) ^ δ) ^ (n + 1) * (u n - u (n + 1))) by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hterm_nonneg n]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [hdiffn n, ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg (by norm_num) δ) _)],
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ENNReal.toReal_mono hνI_top
        (measure_mono (hU_sub_I 0)))) (Finset.sum_nonneg fun n _ ↦ hterm_nonneg n),
      show 2 * ν I = ENNReal.ofReal (2 * M) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hνI_top]; norm_num]
    exact ENNReal.ofReal_le_ofReal (telescoping_sum_le_two_mul_sw
      (Real.one_le_rpow (by norm_num) hδ.1.le) hβ0 hβ1 ha_le ENNReal.toReal_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) hu_bound N)
  have hint_le : ∫⁻ x in I, w x ^ (1 + δ) ∂volume ≤ 2 * A ^ δ * ν I := by
    rw [hlhs_eq]; conv_lhs => rw [hI_part]
    rw [lintegral_union (MeasurableSet.iInter hU_meas) hdisj_inter,
      setLIntegral_measure_zero _ _ hinter_zero, add_zero,
      lintegral_union (MeasurableSet.iUnion fun n ↦ (hU_meas n).diff (hU_meas _)) hdisj_0_shell,
      lintegral_iUnion (fun n ↦ (hU_meas n).diff (hU_meas _)) hdisj_shell]
    refine (add_le_add hterm0 (tsum_le_tsum htermn)).trans ?_
    rw [ENNReal.tsum_mul_left, ← mul_add]; exact (mul_le_mul_right hseries_le _).trans_eq (by ring)
  rw [hI_eq, setLAverage_eq]; refine (ENNReal.div_le_div_right hint_le _).trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, withDensity_apply w measurableSet_Ico,
    show (volume I)⁻¹ * (2 * A ^ δ * ∫⁻ x in I, w x ∂volume) =
      2 * (A ^ δ * ((volume I)⁻¹ * ∫⁻ x in I, w x ∂volume)) by ring,
    ← ENNReal.div_eq_inv_mul, ← setLAverage_eq, mul_comm (A ^ δ) A,
    ENNReal.rpow_add 1 δ hA_pos.ne' hA_top, ENNReal.rpow_one]

/-- **Sharp one-dimensional dyadic weak-type `(p, p)` inequality (`<` level set).** -/
theorem rpow_mul_withDensity_lt_dyadicMaximal1D_le {G : DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞)
    {F : Type*} [ENorm F] (f : ℝ → F) {t : ℝ} (_ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < dyadicMaximal1D G f x} ≤
      dyadicMuckenhouptConst1D G p w * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let ν : Measure ℝ := volume.withDensity w
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) 0 with hf0 | hf_ne0
  · have hM0 : ∀ x, dyadicMaximal1D G f x = 0 := fun _ ↦
      le_antisymm (dyadicMaximal1D_le fun k m _ ↦ by
        let I : Set ℝ := G.interval k m; let w' : ℝ → ℝ≥0∞ := hw_meas.mk w
        let E : ℕ → Set ℝ := fun n ↦ I ∩ {y | (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ w' y}
        have hEm : ∀ n, MeasurableSet (E n) := fun _ ↦
          (G.measurableSet_interval k m).inter
            (measurableSet_le measurable_const hw_meas.measurable_mk)
        have hpq : p.HolderConjugate (p / (p - 1)) :=
          (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
        have hEn_f0 : ∀ n, ∫⁻ y in E n, ‖f y‖ₑ ∂volume = 0 := fun n ↦ by
          have hEn_zero : ∫⁻ y in E n, ‖f y‖ₑ ^ p ∂volume = 0 := by
            have hmul0 : ∫⁻ y in E n, w' y * ‖f y‖ₑ ^ p ∂volume = 0 := by
              rw [← le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq hf0) zero_le,
                setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
                  hw_meas.restrict _ (hEm n) (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))]
              exact lintegral_congr_ae (ae_restrict_of_ae (hw_meas.ae_eq_mk.mono fun y hy ↦ by
                change w' y * _ = w y * _; rw [hy]))
            refine le_antisymm (le_trans ?_ ((lintegral_const_mul' ((n + 1 : ℕ) : ℝ≥0∞) _
              (ENNReal.natCast_ne_top (n + 1))).le.trans (by rw [hmul0, mul_zero]))) zero_le
            refine setLIntegral_mono_ae' (hEm n) (.of_forall fun y hy ↦ ?_)
            have h1 : (1 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * w' y :=
              (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
                (ENNReal.natCast_ne_top (n + 1))).symm.trans_le (mul_le_mul_right hy.2 _)
            exact (one_mul _).symm.trans_le ((mul_le_mul_left h1 _).trans_eq (mul_assoc _ _ _))
          obtain ⟨g, hgm, hgle, hgeq⟩ :=
            exists_measurable_le_lintegral_eq (volume.restrict (E n)) (fun y ↦ ‖f y‖ₑ)
          have hgp0 : ∫⁻ y in E n, g y ^ p ∂volume = 0 := le_antisymm
            ((lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hgle y) hp_pos.le).trans_eq hEn_zero)
            zero_le
          have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (E n)) hpq
            hgm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
          simp only [Pi.mul_apply, mul_one, hgp0,
            ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p), zero_mul] at hhold
          exact hgeq.trans (le_antisymm hhold zero_le)
        have hI_ae : (⋃ n : ℕ, E n) =ᵐ[volume] I := by
          filter_upwards [hw_pos, hw_meas.ae_eq_mk] with y hy hmk
          simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun ⟨_, hyI, _⟩ ↦ hyI, fun hyI ↦ ?_⟩
          have hw'y : w' y ≠ 0 := by dsimp [w']; rw [← hmk]; exact hy.1.ne'
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hw'y
          exact ⟨n, hyI, (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))).trans hn.le⟩
        rw [setLAverage_eq, ← Measure.restrict_congr_set hI_ae,
          le_antisymm ((lintegral_iUnion_le _ _).trans (by simp [hEn_f0])) zero_le,
          ENNReal.zero_div])
      zero_le
    simp [show {x | ENNReal.ofReal t < dyadicMaximal1D G f x} = ∅ from
      ext fun x ↦ by simp [hM0 x]]
  rcases eq_or_ne (dyadicMuckenhouptConst1D G p w) ∞ with hC_top | hC_fin
  · rw [hC_top, ENNReal.top_mul hf_ne0]; exact le_top
  let M_trunc : ℕ → ℝ → ℝ≥0∞ := fun N x ↦
    ⨆ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ⨍⁻ y in G.interval k (G.index k x), ‖f y‖ₑ ∂volume
  have hM_sup : ∀ x, dyadicMaximal1D G f x = ⨆ N : ℕ, M_trunc N x := fun x ↦
    le_antisymm (dyadicMaximal1D_le fun k m hx ↦ (G.mem_interval_iff.mp hx) ▸
      (le_iSup₂_of_le k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl).trans
        (le_iSup (fun N : ℕ ↦ M_trunc N x) k.natAbs))
      (iSup_le fun _ ↦ iSup₂_le fun k _ ↦
        setLAverage_le_dyadicMaximal1D f (G.mem_interval_index k x))
  have hset_eq : {x | ENNReal.ofReal t < dyadicMaximal1D G f x} =
      ⋃ N : ℕ, {x | ENNReal.ofReal t < M_trunc N x} := by
    ext x; simp only [hM_sup x, mem_ofPred_eq, lt_iSup_iff, mem_iUnion]
  have hset_mono : Monotone fun N : ℕ ↦ {x | ENNReal.ofReal t < M_trunc N x} := by
    intro N₁ N₂ hN x hx
    simp only [M_trunc, mem_ofPred_eq] at hx ⊢
    exact hx.trans_le (iSup₂_mono' fun k hk ↦
      ⟨k, Finset.Icc_subset_Icc (by omega) (by omega) hk, le_rfl⟩)
  rw [hset_eq, hset_mono.measure_iUnion, ENNReal.mul_iSup]; refine iSup_le fun N ↦ ?_
  let T : Set (ℤ × ℤ) := {q | -(N : ℤ) ≤ q.1 ∧ q.1 ≤ N ∧
    ENNReal.ofReal t < ⨍⁻ y in G.interval q.1 q.2, ‖f y‖ₑ ∂volume}
  obtain ⟨T', hT'T, hT'disj, hT'cov⟩ :=
    G.exists_subset_pairwiseDisjoint_interval_of_le (T := T) (N := N) (fun _ hq ↦ hq.2.1)
  have hsub_cov : {x | ENNReal.ofReal t < M_trunc N x} ⊆ ⋃ q ∈ T', G.interval q.1 q.2 := by
    intro x hx; simp only [M_trunc, mem_ofPred_eq, lt_iSup_iff, Finset.mem_Icc] at hx
    obtain ⟨k, ⟨hk_lo, hk_hi⟩, hk_gt⟩ := hx
    obtain ⟨q', hq'T', hsub⟩ := hT'cov (k, G.index k x) ⟨hk_lo, hk_hi, hk_gt⟩
    exact mem_biUnion hq'T' (hsub (G.mem_interval_index k x))
  have : Countable T' := (Set.to_countable T').to_subtype
  have hmeas_union : ν {x | ENNReal.ofReal t < M_trunc N x} ≤
      ∑' q : T', ν (G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2) :=
    (measure_mono hsub_cov).trans_eq
      (measure_biUnion (Set.to_countable T') hT'disj fun q _ ↦ G.measurableSet_interval q.1 q.2)
  calc ENNReal.ofReal t ^ p * ν {x | ENNReal.ofReal t < M_trunc N x}
    _ ≤ ENNReal.ofReal t ^ p * ∑' q : T', ν (G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2) :=
        mul_le_mul_right hmeas_union _
    _ = ∑' q : T', ENNReal.ofReal t ^ p * ν (G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' q : T',
          dyadicMuckenhouptConst1D G p w *
            ∫⁻ y in G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2, ‖f y‖ₑ ^ p ∂ν := by
        refine tsum_le_tsum fun q ↦ ?_
        let I : Set ℝ := G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2
        have hI0 : 0 < volume I := G.volume_interval_pos (q : ℤ × ℤ).1 (q : ℤ × ℤ).2
        have hItop : volume I ≠ ∞ := G.volume_interval_ne_top (q : ℤ × ℤ).1 (q : ℤ × ℤ).2
        have hgt : ENNReal.ofReal t * volume I ≤ ∫⁻ y in I, ‖f y‖ₑ ∂volume := by
          have h := (hT'T q.property).2.2.le; rw [setLAverage_eq] at h
          exact (ENNReal.le_div_iff_mul_le (.inl hI0.ne') (.inl hItop)).mp h
        have hpow_f : ENNReal.ofReal t ^ p * volume I ^ p ≤ (∫⁻ y in I, ‖f y‖ₑ ∂volume) ^ p :=
          (ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le).symm.trans_le
            (ENNReal.rpow_le_rpow hgt hp_pos.le)
        have hhold := setLIntegral_rpow_le_withDensity_mul_dual_sw hp hw_meas hw_pos
          (G.measurableSet_interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2) (fun y ↦ ‖f y‖ₑ)
        have hvol_cancel : (volume I ^ p)⁻¹ * volume I ^ p = 1 :=
          ENNReal.inv_mul_cancel (ENNReal.rpow_pos hI0 hItop).ne'
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hItop)
        calc ENNReal.ofReal t ^ p * ν I
          _ = ((volume I ^ p)⁻¹ * (ENNReal.ofReal t ^ p * volume I ^ p)) * ν I := by
              rw [mul_left_comm (volume I ^ p)⁻¹, hvol_cancel, mul_one]
          _ ≤ ((volume I ^ p)⁻¹ * ((∫⁻ y in I, ‖f y‖ₑ ^ p ∂ν) *
                (∫⁻ y in I, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1))) * ν I :=
              mul_le_mul_left (mul_le_mul_right (hpow_f.trans hhold) _) _
          _ = ((⨍⁻ y in I, w y ∂volume) *
                (⨍⁻ y in I, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)) *
                ∫⁻ y in I, ‖f y‖ₑ ^ p ∂ν := by
              rw [withDensity_apply w (G.measurableSet_interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2),
                ← measure_mul_setLAverage w hItop,
                ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hItop,
                ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
              have hring : ((volume I ^ p)⁻¹ * ((∫⁻ y in I, ‖f y‖ₑ ^ p ∂ν) *
                    (volume I ^ (p - 1) * (⨍⁻ y in I, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)))) *
                    (volume I * ⨍⁻ y in I, w y ∂volume) =
                  ((volume I ^ p)⁻¹ * (volume I * volume I ^ (p - 1))) *
                    (((⨍⁻ y in I, w y ∂volume) *
                      (⨍⁻ y in I, w y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1)) *
                      ∫⁻ y in I, ‖f y‖ₑ ^ p ∂ν) := by ring
              rw [hring, mul_rpow_sub_one_eq_rpow_sw hI0.ne' hItop p, hvol_cancel, one_mul]
          _ ≤ dyadicMuckenhouptConst1D G p w * ∫⁻ y in I, ‖f y‖ₑ ^ p ∂ν :=
              mul_le_mul_left (mul_rpow_setLAverage_interval_le G p w (q : ℤ × ℤ).1 (q : ℤ × ℤ).2) _
    _ = dyadicMuckenhouptConst1D G p w *
          ∑' q : T', ∫⁻ y in G.interval (q : ℤ × ℤ).1 (q : ℤ × ℤ).2, ‖f y‖ₑ ^ p ∂ν :=
        ENNReal.tsum_mul_left
    _ ≤ dyadicMuckenhouptConst1D G p w * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
        rw [← lintegral_biUnion (Set.to_countable T')
          (fun q _ ↦ G.measurableSet_interval q.1 q.2) hT'disj]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Sharp one-dimensional dyadic weak-type `(p, p)` inequality (`≤` level set).** -/
theorem rpow_mul_withDensity_le_dyadicMaximal1D_le {G : DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞)
    {F : Type*} [ENorm F] (f : ℝ → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t ≤ dyadicMaximal1D G f x} ≤
      dyadicMuckenhouptConst1D G p w * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; let ν : Measure ℝ := volume.withDensity w
  rcases eq_or_ne (dyadicMuckenhouptConst1D G p w * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ∞ with htop | hfin
  · rw [htop]; exact le_top
  let s : ℕ → ℝ := fun n ↦ t * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by dsimp [s]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hs_mono : Monotone s := fun n m hnm ↦ by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; nlinarith
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (t * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, mul_one] at h1
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [s, Function.comp_def]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  let E : ℕ → Set ℝ := fun n ↦ {x | ENNReal.ofReal (s n) < dyadicMaximal1D G f x}
  have hE_anti : Antitone E := fun _ _ hnm _ hx ↦
    (ENNReal.ofReal_le_ofReal (hs_mono hnm)).trans_lt hx
  have hE_inter : {x | ENNReal.ofReal t ≤ dyadicMaximal1D G f x} = ⋂ n : ℕ, E n := by
    ext x; simp only [E, mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (hs_lt n)).trans_le hx, fun hall ↦ ?_⟩
    exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto)
      tendsto_const_nhds fun n ↦ (hall n).le
  have hE0_fin : ν (E 0) ≠ ∞ := fun hinf ↦ hfin <| top_le_iff.mp <|
    (ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hs_pos 0))
      ENNReal.ofReal_ne_top).ne') ▸ hinf ▸
      rpow_mul_withDensity_lt_dyadicMaximal1D_le (G := G) hp hw_meas hw_pos f (hs_pos 0)
  rw [hE_inter]
  exact le_of_tendsto (ENNReal.Tendsto.mul ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto))
      (.inr (ne_top_of_le_ne_top hE0_fin (measure_mono (iInter_subset E 0))))
      (tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_lt aemeasurable_const
        (measurable_dyadicMaximal1D G f).aemeasurable) hE_anti ⟨0, hE0_fin⟩)
      (.inr (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)))
    (Eventually.of_forall fun n ↦
      rpow_mul_withDensity_lt_dyadicMaximal1D_le (G := G) hp hw_meas hw_pos f (hs_pos n))

private lemma eLpNorm_withDensity_le_of_weak_rpow {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {p r C : ℝ} (hp : 1 < p) (hr_pos : 0 < r) (hrp : r < p) (hC_pos : 0 < C)
    {T : (α → F) → α → ℝ≥0∞} [NormedAddCommGroup F]
    (hT_meas : ∀ g : α → F, StronglyMeasurable g → Measurable (T g))
    (hT_congr : ∀ {g₁ g₂ : α → F}, g₁ =ᵐ[μ] g₂ → T g₁ = T g₂)
    (hT_add : ∀ {g₁ g₂ : α → F}, StronglyMeasurable g₁ → StronglyMeasurable g₂ →
      ∀ x, T (g₁ + g₂) x ≤ T g₁ x + T g₂ x)
    (hT_le : ∀ (g : α → F) (b : ℝ≥0∞), (∀ y, ‖g y‖ₑ ≤ b) → ∀ x, T g x ≤ b)
    (hT_weak : ∀ (g : α → F) (s : Set α), StronglyMeasurable g → MeasurableSet s →
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t ^ r * (μ.withDensity w) {y | ENNReal.ofReal t < T (s.indicator g) y} ≤
          ENNReal.ofReal C * ∫⁻ x, ‖s.indicator g x‖ₑ ^ r ∂(μ.withDensity w))
    (f : α → F) :
    eLpNorm (T f) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal ((p * 2 ^ p / (p - r) * C) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hsub : 0 < p - r := sub_pos.mpr hrp
  let ν : Measure α := μ.withDensity w
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hf : AEStronglyMeasurable f ν
  · set f₀ : α → F := hf.mk f; have hf₀_sm : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
    rw [hT_congr (ae_of_ae_withDensity_sw hw_meas hw_pos hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top (hT_meas f₀ hf₀_sm).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf₀_sm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hint := lintegral_rpow_le_of_weak_rpow_of_le_const (μ := ν) (ν := ν)
      (T := T) (f := f₀) hf₀_sm.eNorm.aemeasurable (hT_meas f₀ hf₀_sm).aemeasurable hr_pos hrp
      (fun s hs ↦ Eventually.of_forall fun x ↦ by
        conv_lhs => rw [← indicator_self_add_compl s f₀]
        exact hT_add (hf₀_sm.indicator hs) (hf₀_sm.indicator hs.compl) x)
      (fun g b hgb ↦ Eventually.of_forall fun x ↦ hT_le g b hgb x)
      (fun s hs t ht ↦ hT_weak f₀ s hf₀_sm hs t ht)
    refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hC_pos,
      ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) hC_pos.le]
  · change eLpNorm (T f) (ENNReal.ofReal p) ν ≤ _ * eLpNorm f (ENNReal.ofReal p) ν
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne']; exact le_top

/-- Explicit Buckley strong-type `(p, p)` constant factor `buckleyDyadicBound1D p K` on `ℝ`,
depending only on `p` and the dyadic $A_p(G)$ upper bound `K : ℝ≥0`. -/
@[expose] noncomputable def buckleyDyadicBound1D (p : ℝ) (K : ℝ≥0) : ℝ :=
  let q : ℝ := p / (p - 1); let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
  let δ : ℝ := reverseHolderExponent q Kq; let r : ℝ := 1 + (p - 1) / (1 + δ)
  (p * 2 ^ p / (p - r)) ^ (1 / p) * 2 ^ ((p - 1) / (p * (1 + δ))) *
    (K : ℝ) ^ (1 / p - 1 / (p - 1))

theorem buckleyDyadicBound1D_def (p : ℝ) (K : ℝ≥0) :
    buckleyDyadicBound1D p K =
      let q : ℝ := p / (p - 1); let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
      let δ : ℝ := reverseHolderExponent q Kq; let r : ℝ := 1 + (p - 1) / (1 + δ)
      (p * 2 ^ p / (p - r)) ^ (1 / p) * 2 ^ ((p - 1) / (p * (1 + δ))) *
        (K : ℝ) ^ (1 / p - 1 / (p - 1)) := rfl

/-- Positivity of `buckleyDyadicBound1D p K` whenever `1 < p` and `0 < K`. -/
theorem buckleyDyadicBound1D_pos {p : ℝ} (hp : 1 < p) {K : ℝ≥0} (hK : 0 < K) :
    0 < buckleyDyadicBound1D p K := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK_real : 0 < (K : ℝ) := NNReal.coe_pos.mpr hK
  let q : ℝ := p / (p - 1)
  have hq1 : 0 < q - 1 := by
    dsimp [q]; rw [show p / (p - 1) - 1 = 1 / (p - 1) by field_simp [hp1.ne']; ring]; positivity
  let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
  let δ : ℝ := reverseHolderExponent q Kq
  have hδ_pos : 0 < δ :=
    reverseHolderExponent_pos q (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hK_real _))
  let r : ℝ := 1 + (p - 1) / (1 + δ)
  have hpr : 0 < p - r := by
    dsimp [r]; rw [show p - (1 + (p - 1) / (1 + δ)) = (p - 1) * δ / (1 + δ) by
      field_simp [show 1 + δ ≠ 0 by linarith]; ring]; positivity
  rw [buckleyDyadicBound1D_def]; dsimp only [q, Kq, δ, r]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos hK_real _)

/-- **Buckley's one-dimensional dyadic strong-type `(p, p)` inequality.** For `1 < p`, a general
dyadic grid `G`, `w ∈ IsDyadicMuckenhouptWeight1D G p` with `dyadicMuckenhouptConst1D G p w ≤ K`,
and any `f : ℝ → F` (`[NormedAddCommGroup F]`),
`eLpNorm (dyadicMaximal1D G f) (ENNReal.ofReal p) (volume.withDensity w) ≤
ENNReal.ofReal (buckleyDyadicBound1D p K * K ^ (1 / (p - 1))) *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_dyadicMaximal1D_withDensity_le {G : DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w) {K : ℝ≥0}
    (hK : dyadicMuckenhouptConst1D G p w ≤ K) {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    eLpNorm (dyadicMaximal1D G f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (buckleyDyadicBound1D p K * (K : ℝ) ^ (1 / (p - 1))) *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK1 : 1 ≤ K :=
    ENNReal.coe_le_coe.mp ((one_le_dyadicMuckenhouptConst1D hp hw.1 hw.2.1).trans hK)
  have hK_real : 0 < (K : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le hK1)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt; have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  let σ : ℝ → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
  have hσ : IsDyadicMuckenhouptWeight1D G q σ :=
    (isDyadicMuckenhouptWeight1D_dual_iff G hpq hw.1 hw.2.1).mpr hw
  let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
  have hKq_coe : (Kq : ℝ) = (K : ℝ) ^ (q - 1) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg hK_real.le _)
  have hσ_K : dyadicMuckenhouptConst1D G q σ ≤ Kq := by
    rw [dyadicMuckenhouptConst1D_dual_eq G hpq hw.2.1]
    refine (ENNReal.rpow_le_rpow hK hq1.le).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hK_real, ← hKq_coe,
      ENNReal.ofReal_coe_nnreal]
  let δ : ℝ := reverseHolderExponent q Kq
  have hδ_pos : 0 < δ :=
    reverseHolderExponent_pos q (NNReal.coe_pos.mp (hKq_coe ▸ Real.rpow_pos_of_pos hK_real _))
  let r : ℝ := 1 + (p - 1) / (1 + δ)
  have hr1 : 0 < r - 1 := by dsimp [r]; rw [add_sub_cancel_left]; positivity
  have hr : 1 < r := by linarith
  have hrp : r < p := by
    have : (p - 1) / (1 + δ) < p - 1 := div_lt_self hp1 (by linarith); dsimp [r]; linarith
  have hr_const : dyadicMuckenhouptConst1D G r w ≤
      ENNReal.ofReal (2 ^ ((p - 1) / (1 + δ)) * (K : ℝ)) := by
    refine dyadicMuckenhouptConst1D_le_iff.mpr fun k m ↦ ?_
    have hexp_eq : -(1 / (r - 1)) = -(1 / (p - 1)) * (1 + δ) := by
      dsimp [r]; rw [add_sub_cancel_left]; field_simp [hp1.ne', show 1 + δ ≠ 0 by linarith]
    have hσ_pow : (fun x ↦ w x ^ (-(1 / (r - 1)))) = fun x ↦ σ x ^ (1 + δ) := by
      ext x; dsimp [σ]; rw [← ENNReal.rpow_mul, hexp_eq]
    have hRH := hσ.rpow_setLAverage_interval_le_two_mul hq hσ_K k m ⟨hδ_pos, le_rfl⟩
    rw [hσ_pow]
    have hpow_le : (⨍⁻ x in G.interval k m, σ x ^ (1 + δ) ∂volume) ^ (r - 1) ≤
        ENNReal.ofReal (2 ^ ((p - 1) / (1 + δ))) *
          (⨍⁻ x in G.interval k m, σ x ∂volume) ^ (p - 1) :=
      (ENNReal.rpow_le_rpow hRH hr1.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le, ← ENNReal.rpow_mul,
          show (1 + δ) * (r - 1) = p - 1 by dsimp [r]; rw [add_sub_cancel_left]; field_simp,
          show (r - 1 : ℝ) = (p - 1) / (1 + δ) by dsimp [r]; rw [add_sub_cancel_left],
          ← ENNReal.ofReal_rpow_of_pos two_pos]; norm_num
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ENNReal.ofReal_coe_nnreal]
    dsimp only [σ]; refine (mul_le_mul_right hpow_le _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right ((mul_rpow_setLAverage_interval_le G p w k m).trans hK) _
  have hsub : 0 < p - r := sub_pos.mpr hrp
  refine (eLpNorm_withDensity_le_of_weak_rpow hw.1 (hw.2.1.mono fun _ h ↦ h.1) hp
    (zero_lt_one.trans hr) hrp (by positivity) (fun g _ ↦ measurable_dyadicMaximal1D G g)
    (fun h ↦ dyadicMaximal1D_congr_ae (h.mono fun _ hy ↦ congrArg _ hy))
    (fun h₁ _ x ↦ dyadicMaximal1D_add_le h₁.eNorm.aemeasurable x)
    (fun _ _ hgb x ↦ dyadicMaximal1D_le_of_forall_le hgb x)
    (fun g s _ _ t ht ↦ (rpow_mul_withDensity_lt_dyadicMaximal1D_le hr hw.1 hw.2.1
      (s.indicator g) ht).trans (mul_le_mul_left hr_const _)) f).trans_eq ?_
  rw [buckleyDyadicBound1D_def]; dsimp only [q, Kq, δ, r]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  generalize reverseHolderExponent (p / (p - 1)) ((K : ℝ) ^ (p / (p - 1) - 1)).toNNReal = d
  congr 2
  rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hK_real.le, ← Real.rpow_mul two_pos.le,
    show ((p - 1) / (1 + d)) * (1 / p) = (p - 1) / (p * (1 + d)) by
      rw [div_mul_div_comm, mul_one]; congr 1; ring, ← mul_assoc]
  conv_rhs => rw [mul_assoc, ← Real.rpow_add hK_real, sub_add_cancel]

end DyadicWeighted1D

end MeasureTheory
