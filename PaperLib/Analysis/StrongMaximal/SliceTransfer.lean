module

public import PaperLib.Analysis.StrongMaximal.BlockTransfer

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fubini Slice Lifting and Three-Lattice Transfer for Strong Maximal Operators

This module develops the coordinate-slice Fubini lifting lemmas and the continuous-to-dyadic
three-lattice transfer theorems on `Fin d → ℝ` with respect to weighted measures
`volume.withDensity w`:

1. **One-coordinate Fubini slice lifting (`lintegral_withDensity_piFinSuccAbove`,
   `eLpNorm_withDensity_le_of_piFinSuccAbove`, `rpow_mul_withDensity_lt_le_of_piFinSuccAbove`,
   `eLpNorm_dyadicCoordMaximal1D_withDensity_le_of_slice`,
   `rpow_mul_withDensity_lt_dyadicCoordMaximal1D_le_of_slice`)**: lifting weighted strong-type
   `(p, p)` and weak-type `(p, p)` bounds from `1`-coordinate slices along `i : Fin (d + 1)` to
   `Fin (d + 1) → ℝ`.
2. **Two-coordinate Fubini slice lifting (`lintegral_withDensity_piFinTwoProd`,
   `eLpNorm_withDensity_le_of_piFinTwoProd`, `rpow_mul_withDensity_lt_le_of_piFinTwoProd`,
   `eLpNorm_dyadicCoordPairMaximal_withDensity_le_of_slice`,
   `rpow_mul_withDensity_lt_dyadicCoordPairMaximal_le_of_slice`)**: lifting weighted strong-type
   `(p, p)` and weak-type `(p, p)` bounds from `2`-coordinate slices along `(0, 1)` to
   `Fin (d + 2) → ℝ`.
3. **Three-lattice transfer (`eLpNorm_strongMaximal_withDensity_le_of_dyadic`,
   `rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic`,
   `rpow_mul_withDensity_le_strongMaximal_le_of_dyadic`): transferring uniform weighted
   strong-type and weak-type `(p, p)` estimates across all product dyadic grids
   `𝒟 : Fin d → DyadicGrid` with `dyadicStrongMuckenhouptConst 𝒟 p w ≤ K` to the continuous
   strong maximal operator `strongMaximal` under `strongMuckenhouptConst d p w ≤ K`.

## Main declarations

* `MeasureTheory.lintegral_withDensity_piFinSuccAbove`,
  `MeasureTheory.eLpNorm_withDensity_le_of_piFinSuccAbove`,
  `MeasureTheory.rpow_mul_withDensity_lt_le_of_piFinSuccAbove`,
  `MeasureTheory.eLpNorm_dyadicCoordMaximal1D_withDensity_le_of_slice`,
  `MeasureTheory.rpow_mul_withDensity_lt_dyadicCoordMaximal1D_le_of_slice`.
* `MeasureTheory.lintegral_withDensity_piFinTwoProd`,
  `MeasureTheory.eLpNorm_withDensity_le_of_piFinTwoProd`,
  `MeasureTheory.rpow_mul_withDensity_lt_le_of_piFinTwoProd`,
  `MeasureTheory.eLpNorm_dyadicCoordPairMaximal_withDensity_le_of_slice`,
  `MeasureTheory.rpow_mul_withDensity_lt_dyadicCoordPairMaximal_le_of_slice`.
* `MeasureTheory.eLpNorm_strongMaximal_withDensity_le_of_dyadic`,
  `MeasureTheory.rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic`,
  `MeasureTheory.rpow_mul_withDensity_le_strongMaximal_le_of_dyadic`.

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma ae_of_ae_withDensity_st {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {P : α → Prop} (hP : ∀ᵐ x ∂(μ.withDensity w), P x) : ∀ᵐ x ∂μ, P x := by
  let S := toMeasurable (μ.withDensity w) {x | ¬ P x}
  have hS_pos : ∀ {T : Set α}, MeasurableSet T → 0 < μ T → 0 < (μ.withDensity w) T := by
    intro T hTm hT0
    rw [withDensity_apply _ hTm, lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
      lintegral_pos_iff_support hw_meas.measurable_mk]
    have hae : ∀ᵐ y ∂μ.restrict T, y ∈ Function.support (hw_meas.mk w) := by
      filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
      exact Function.mem_support.mpr (hmk ▸ hy.ne')
    by_contra hle
    have huniv : (μ.restrict T) univ = 0 := by
      rw [← union_compl_self (Function.support (hw_meas.mk w))]
      exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
    rw [Measure.restrict_apply_univ] at huniv
    exact hT0.ne' huniv
  have hS_μ : μ S = 0 := by
    by_contra h0
    exact (hS_pos (measurableSet_toMeasurable _ _) (pos_iff_ne_zero.mpr h0)).ne'
      (by rw [measure_toMeasurable]; exact ae_iff.mp hP)
  exact (ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hS_μ)).mono fun _ h ↦ h

private lemma ae_ae_slice_of_mp_st {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂κ, ∀ᵐ z ∂ν, P (e.symm (z, y)) := by
  exact Measure.ae_ae_of_ae_prod
    ((he.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hP)

private lemma aemeasurable_slice_of_mp_st {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∀ᵐ y ∂κ, AEMeasurable (fun z ↦ f (e.symm (z, y))) ν := by
  filter_upwards [ae_ae_slice_of_mp_st e he hf.ae_eq_mk] with y hy
  have hmeas : Measurable fun z : β ↦ hf.mk f (e.symm (z, y)) :=
    hf.measurable_mk.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  exact hmeas.aemeasurable.congr (hy.mono fun _ h ↦ h.symm)

private lemma rpow_three_mul_eighteen_rpow_le_fifty_four_rpow (d : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (3 : ℝ) ^ d * (18 : ℝ) ^ ((d : ℝ) * p) ≤ (54 : ℝ) ^ ((d : ℝ) * p) := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h3_le : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ ((d : ℝ) * p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_right hd hp)
  calc (3 : ℝ) ^ d * (18 : ℝ) ^ ((d : ℝ) * p)
      ≤ (3 : ℝ) ^ ((d : ℝ) * p) * (18 : ℝ) ^ ((d : ℝ) * p) :=
        mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg (by norm_num) _)
    _ = ((3 : ℝ) * 18) ^ ((d : ℝ) * p) :=
        (Real.mul_rpow (by norm_num) (by norm_num)).symm
    _ = (54 : ℝ) ^ ((d : ℝ) * p) := by norm_num

end Helpers

/-! ### 1. Fubini Slice Lifting of Weighted Strong-Type and Weak-Type Bounds -/

section FubiniLifting

private lemma lintegral_withDensity_of_mp_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, g x ∂(μ.withDensity w) =
      ∫⁻ y : γ, ∫⁻ z : β, g (e.symm (z, y)) ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) ∂κ := by
  have hprod : ∫⁻ x, w x * g x ∂μ =
      ∫⁻ p : β × γ, w (e.symm p) * g (e.symm p) ∂(ν.prod κ) :=
    (he.lintegral_comp_emb e.symm.measurableEmbedding (fun x ↦ w x * g x)).symm
  calc ∫⁻ x, g x ∂(μ.withDensity w)
      = ∫⁻ x, w x * g x ∂μ := lintegral_withDensity_eq_lintegral_mul₀ hw hg
    _ = ∫⁻ p : β × γ, w (e.symm p) * g (e.symm p) ∂(ν.prod κ) := hprod
    _ = ∫⁻ y : γ, ∫⁻ z : β, w (e.symm (z, y)) * g (e.symm (z, y)) ∂ν ∂κ :=
        lintegral_prod_symm _ ((hw.mul hg).comp_quasiMeasurePreserving he.quasiMeasurePreserving)
    _ = ∫⁻ y : γ, ∫⁻ z : β, g (e.symm (z, y)) ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) ∂κ := by
        refine lintegral_congr_ae ?_
        filter_upwards [aemeasurable_slice_of_mp_st e he hw, aemeasurable_slice_of_mp_st e he hg]
          with y hwy hgy
        exact (lintegral_withDensity_eq_lintegral_mul₀ hwy hgy).symm

private lemma aemeasurable_lintegral_withDensity_of_mp_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun y : γ ↦
      ∫⁻ z : β, g (e.symm (z, y)) ∂(ν.withDensity fun z ↦ w (e.symm (z, y)))) κ := by
  have hprod_ae : AEMeasurable (fun q : γ × β ↦
      w (e.symm (q.2, q.1)) * g (e.symm (q.2, q.1))) (κ.prod ν) := by
    change AEMeasurable (fun q : γ × β ↦ (w * g) ((MeasurableEquiv.prodComm.trans e.symm) q))
      (κ.prod ν)
    exact (hw.mul hg).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap.trans he).quasiMeasurePreserving
  refine (AEMeasurable.lintegral_prod_right
    (f := fun y z ↦ w (e.symm (z, y)) * g (e.symm (z, y))) hprod_ae).congr ?_
  filter_upwards [aemeasurable_slice_of_mp_st e he hw, aemeasurable_slice_of_mp_st e he hg]
    with y hwy hgy
  exact (lintegral_withDensity_eq_lintegral_mul₀ hwy hgy).symm

private lemma eLpNorm_withDensity_le_of_mp_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {p : ℝ} (hp : 0 < p)
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {F : Type*} [NormedAddCommGroup F] {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    {f : α → F} (hf : AEStronglyMeasurable f (μ.withDensity w)) {C : ℝ≥0∞}
    (hslice : ∀ᵐ y : γ ∂κ,
      eLpNorm (fun z : β ↦ u (e.symm (z, y))) (ENNReal.ofReal p)
          (ν.withDensity fun z ↦ w (e.symm (z, y))) ≤
        C * eLpNorm (fun z : β ↦ f (e.symm (z, y))) (ENNReal.ofReal p)
          (ν.withDensity fun z ↦ w (e.symm (z, y)))) :
    eLpNorm u (ENNReal.ofReal p) (μ.withDensity w) ≤
      C * eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (hu.mono_ac (withDensity_absolutelyContinuous μ w)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf, ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  have hf_mu : f =ᵐ[μ] hf.mk f := ae_of_ae_withDensity_st hw_meas hw_pos hf.ae_eq_mk
  have hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ :=
    hf.stronglyMeasurable_mk.eNorm.aemeasurable.congr (hf_mu.mono fun _ hx ↦ by simp [hx])
  have hae_f : ∀ᵐ y : γ ∂κ, AEStronglyMeasurable (fun z : β ↦ f (e.symm (z, y))) ν := by
    filter_upwards [ae_ae_slice_of_mp_st e he hf_mu] with y hy
    have hsm_y : StronglyMeasurable fun z : β ↦ hf.mk f (e.symm (z, y)) :=
      hf.stronglyMeasurable_mk.comp_measurable
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    exact hsm_y.aestronglyMeasurable.congr (hy.mono fun _ h ↦ h.symm)
  have hslice_int : ∀ᵐ y : γ ∂κ,
      ∫⁻ z : β, u (e.symm (z, y)) ^ p ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) ≤
        C ^ p * ∫⁻ z : β, ‖f (e.symm (z, y))‖ₑ ^ p ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) := by
    filter_upwards [hslice, aemeasurable_slice_of_mp_st e he hu, hae_f] with y hy huy hfy
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (huy.mono_ac (withDensity_absolutelyContinuous ν _)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (hfy.mono_ac (withDensity_absolutelyContinuous ν _)), ENNReal.toReal_ofReal hp.le] at hy
    simp only [eNorm_eq_self] at hy
    have hrpow := ENNReal.rpow_le_rpow hy hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one] at hrpow
  have hint_le : ∫⁻ x, u x ^ p ∂(μ.withDensity w) ≤
      C ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
    rw [lintegral_withDensity_of_mp_prod e he hw_meas (hu.pow_const p),
      lintegral_withDensity_of_mp_prod e he hw_meas (hf_enorm.pow_const p),
      ← lintegral_const_mul'' (C ^ p)
        (aemeasurable_lintegral_withDensity_of_mp_prod e he hw_meas (hf_enorm.pow_const p))]
    exact lintegral_mono_ae hslice_int
  refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma rpow_mul_withDensity_lt_le_of_mp_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {p : ℝ}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) {F : Type*} [ENorm F]
    {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) {f : α → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    {C : ℝ≥0∞} {t : ℝ}
    (hslice : ∀ᵐ y : γ ∂κ,
      ENNReal.ofReal t ^ p *
          (ν.withDensity fun z ↦ w (e.symm (z, y))) {z : β | ENNReal.ofReal t < u (e.symm (z, y))} ≤
        C * ∫⁻ z : β, ‖f (e.symm (z, y))‖ₑ ^ p ∂(ν.withDensity fun z ↦ w (e.symm (z, y)))) :
    ENNReal.ofReal t ^ p * (μ.withDensity w) {x | ENNReal.ofReal t < u x} ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  let E : Set α := {x | ENNReal.ofReal t < u x}
  rcases (nullMeasurableSet_lt aemeasurable_const hu : MeasureTheory.NullMeasurableSet E μ) with
    ⟨T, hTm, hET⟩
  have hslice_ind : ∀ᵐ y : γ ∂κ,
      ∫⁻ z : β, T.indicator (1 : α → ℝ≥0∞) (e.symm (z, y))
        ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) =
      (ν.withDensity fun z ↦ w (e.symm (z, y))) {z : β | ENNReal.ofReal t < u (e.symm (z, y))} := by
    filter_upwards [aemeasurable_slice_of_mp_st e he hu, ae_ae_slice_of_mp_st e he hET]
      with y huy hyET
    let Ey : Set β := {z : β | ENNReal.ofReal t < u (e.symm (z, y))}
    rcases (nullMeasurableSet_lt aemeasurable_const huy : MeasureTheory.NullMeasurableSet Ey ν) with
      ⟨Ty, hTym, hEyTy⟩
    have h_ae_ind : (fun z : β ↦ T.indicator (1 : α → ℝ≥0∞) (e.symm (z, y))) =ᵐ[ν]
        Ty.indicator 1 := by
      filter_upwards [hyET, hEyTy] with z hz hzTy
      have hiff : (e.symm (z, y) ∈ T) ↔ (z ∈ Ty) := hz.symm.trans hzTy
      by_cases hzT : e.symm (z, y) ∈ T
      · simp [hzT, hiff.mp hzT]
      · have hzTy' : z ∉ Ty := fun h ↦ hzT (hiff.mpr h)
        simp [hzT, hzTy']
    rw [lintegral_congr_ae (withDensity_absolutelyContinuous ν _ h_ae_ind),
      lintegral_indicator_one hTym,
      measure_congr (withDensity_absolutelyContinuous ν _ hEyTy)]
  have hT_ind : AEMeasurable (T.indicator (1 : α → ℝ≥0∞)) μ :=
    aemeasurable_const.indicator hTm
  calc ENNReal.ofReal t ^ p * (μ.withDensity w) E
      = ENNReal.ofReal t ^ p * (μ.withDensity w) T := by
        rw [measure_congr (withDensity_absolutelyContinuous μ w hET)]
    _ = ENNReal.ofReal t ^ p * ∫⁻ y : γ,
          ∫⁻ z : β, T.indicator (1 : α → ℝ≥0∞) (e.symm (z, y))
            ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) ∂κ := by
        rw [← lintegral_indicator_one hTm, lintegral_withDensity_of_mp_prod e he hw_meas hT_ind]
    _ = ∫⁻ y : γ,
          ENNReal.ofReal t ^ p *
            (ν.withDensity fun z ↦ w (e.symm (z, y)))
              {z : β | ENNReal.ofReal t < u (e.symm (z, y))} ∂κ := by
        rw [← lintegral_const_mul'' (ENNReal.ofReal t ^ p)
          (aemeasurable_lintegral_withDensity_of_mp_prod e he hw_meas hT_ind)]
        refine lintegral_congr_ae ?_
        filter_upwards [hslice_ind] with y hy; rw [hy]
    _ ≤ ∫⁻ y : γ,
          C * ∫⁻ z : β, ‖f (e.symm (z, y))‖ₑ ^ p ∂(ν.withDensity fun z ↦ w (e.symm (z, y))) ∂κ :=
        lintegral_mono_ae hslice
    _ = C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
        rw [lintegral_withDensity_of_mp_prod e he hw_meas (hf.pow_const p),
          ← lintegral_const_mul'' C
            (aemeasurable_lintegral_withDensity_of_mp_prod e he hw_meas (hf.pow_const p))]

/-- Fubini/Tonelli decomposition of a weighted integral on `Fin (d + 1) → ℝ` along coordinate
`i : Fin (d + 1)` into an outer integral over `y : Fin d → ℝ` and an inner weighted slice
integral over `t : ℝ`. -/
theorem lintegral_withDensity_piFinSuccAbove {d : ℕ} (i : Fin (d + 1))
    {w g : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume) (hg : AEMeasurable g volume) :
    ∫⁻ x, g x ∂(volume.withDensity w) =
      ∫⁻ y : Fin d → ℝ,
        ∫⁻ t : ℝ, g (i.insertNth t y) ∂(volume.withDensity fun t ↦ w (i.insertNth t y)) ∂volume :=
  lintegral_withDensity_of_mp_prod (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i)
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm hw hg

/-- **Fubini lifting of strong-type `(p, p)` bounds from `1`-coordinate slices.** If `u` and `f`
satisfy the weighted `L^p` slice bound along coordinate `i : Fin (d + 1)` for `volume`-almost
every `y : Fin d → ℝ`, then `eLpNorm u (ENNReal.ofReal p) (volume.withDensity w) ≤ C * eLpNorm f
(ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_withDensity_le_of_piFinSuccAbove {d : ℕ} (i : Fin (d + 1)) {p : ℝ} (hp : 0 < p)
    {w : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {F : Type*} [NormedAddCommGroup F]
    {u : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hu : AEMeasurable u volume)
    {f : (Fin (d + 1) → ℝ) → F} (hf : AEStronglyMeasurable f (volume.withDensity w))
    {C : ℝ≥0∞}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      eLpNorm (fun t : ℝ ↦ u (i.insertNth t y)) (ENNReal.ofReal p)
          (volume.withDensity fun t ↦ w (i.insertNth t y)) ≤
        C * eLpNorm (fun t : ℝ ↦ f (i.insertNth t y)) (ENNReal.ofReal p)
          (volume.withDensity fun t ↦ w (i.insertNth t y))) :
    eLpNorm u (ENNReal.ofReal p) (volume.withDensity w) ≤
      C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) :=
  eLpNorm_withDensity_le_of_mp_prod (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i)
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm hp hw_meas hw_pos hu hf
    hslice

/-- **Fubini lifting of weak-type `(p, p)` bounds from `1`-coordinate slices.** If `u` and `f`
satisfy the weighted weak-type `(p, p)` slice bound along coordinate `i : Fin (d + 1)` at level `t`
for `volume`-almost every `y : Fin d → ℝ`, then the same weak-type `(p, p)` bound holds on
`Fin (d + 1) → ℝ`. -/
theorem rpow_mul_withDensity_lt_le_of_piFinSuccAbove {d : ℕ} (i : Fin (d + 1)) {p : ℝ}
    {w : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    {F : Type*} [ENorm F] {u : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hu : AEMeasurable u volume)
    {f : (Fin (d + 1) → ℝ) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    {C : ℝ≥0∞} {t : ℝ}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      ENNReal.ofReal t ^ p *
          (volume.withDensity fun s ↦ w (i.insertNth s y))
            {s : ℝ | ENNReal.ofReal t < u (i.insertNth s y)} ≤
        C * ∫⁻ s : ℝ, ‖f (i.insertNth s y)‖ₑ ^ p
          ∂(volume.withDensity fun s ↦ w (i.insertNth s y))) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < u x} ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) :=
  rpow_mul_withDensity_lt_le_of_mp_prod (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i)
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm hw_meas hu hf hslice

/-- Weighted strong-type `(p, p)` Fubini lifting for `dyadicCoordMaximal1D 𝒟 i`. -/
theorem eLpNorm_dyadicCoordMaximal1D_withDensity_le_of_slice {d : ℕ}
    (𝒟 : Fin (d + 1) → DyadicGrid) (i : Fin (d + 1)) {p : ℝ} (hp : 0 < p)
    {w : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {F : Type*} [NormedAddCommGroup F]
    {f : (Fin (d + 1) → ℝ) → F} (hf : AEStronglyMeasurable f (volume.withDensity w))
    {C : ℝ≥0∞}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      eLpNorm (dyadicMaximal1D (𝒟 i) (fun s : ℝ ↦ f (i.insertNth s y))) (ENNReal.ofReal p)
          (volume.withDensity fun s ↦ w (i.insertNth s y)) ≤
        C * eLpNorm (fun s : ℝ ↦ f (i.insertNth s y)) (ENNReal.ofReal p)
          (volume.withDensity fun s ↦ w (i.insertNth s y))) :
    eLpNorm (dyadicCoordMaximal1D 𝒟 i f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hf_vol : f =ᵐ[volume] hf.mk f := ae_of_ae_withDensity_st hw_meas hw_pos hf.ae_eq_mk
  have hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume :=
    hf.stronglyMeasurable_mk.eNorm.aemeasurable.congr (hf_vol.mono fun _ hx ↦ by simp [hx])
  refine eLpNorm_withDensity_le_of_piFinSuccAbove i hp hw_meas hw_pos
    (aemeasurable_dyadicCoordMaximal1D 𝒟 i hf_enorm) hf ?_
  filter_upwards [hslice] with y hy
  simpa only [dyadicCoordMaximal1D_insertNth] using hy

/-- Weighted weak-type `(p, p)` Fubini lifting for `dyadicCoordMaximal1D 𝒟 i`. -/
theorem rpow_mul_withDensity_lt_dyadicCoordMaximal1D_le_of_slice {d : ℕ}
    (𝒟 : Fin (d + 1) → DyadicGrid) (i : Fin (d + 1)) {p : ℝ}
    {w : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    {F : Type*} [ENorm F] {f : (Fin (d + 1) → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {C : ℝ≥0∞} {t : ℝ}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      ENNReal.ofReal t ^ p *
          (volume.withDensity fun s ↦ w (i.insertNth s y))
            {s : ℝ | ENNReal.ofReal t <
              dyadicMaximal1D (𝒟 i) (fun r : ℝ ↦ f (i.insertNth r y)) s} ≤
        C * ∫⁻ s : ℝ, ‖f (i.insertNth s y)‖ₑ ^ p
          ∂(volume.withDensity fun s ↦ w (i.insertNth s y))) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t < dyadicCoordMaximal1D 𝒟 i f x} ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  refine rpow_mul_withDensity_lt_le_of_piFinSuccAbove i hw_meas
    (aemeasurable_dyadicCoordMaximal1D 𝒟 i hf) hf ?_
  filter_upwards [hslice] with y hy
  simpa only [dyadicCoordMaximal1D_insertNth] using hy

/-- Fubini/Tonelli decomposition of a weighted integral on `Fin (d + 2) → ℝ` along the leading
two coordinates into an outer integral over `y : Fin d → ℝ` and an inner weighted slice integral
over `z : Fin 2 → ℝ`. -/
theorem lintegral_withDensity_piFinTwoProd {d : ℕ}
    {w g : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume) (hg : AEMeasurable g volume) :
    ∫⁻ x, g x ∂(volume.withDensity w) =
      ∫⁻ y : Fin d → ℝ,
        ∫⁻ z : Fin 2 → ℝ, g (Fin.cons (z 0) (Fin.cons (z 1) y))
          ∂(volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y))) ∂volume := by
  simpa only [piFinTwoProdEquiv_symm_apply] using
    lintegral_withDensity_of_mp_prod (piFinTwoProdEquiv d)
      (volume_preserving_piFinTwoProdEquiv d).symm hw hg

/-- **Fubini lifting of strong-type `(p, p)` bounds from `2`-coordinate slices.** If `u` and `f`
satisfy the weighted `L^p` slice bound on `2`-coordinate slices
`z ↦ Fin.cons (z 0) (Fin.cons (z 1) y)` for `volume`-almost every `y : Fin d → ℝ`, then
`eLpNorm u (ENNReal.ofReal p) (volume.withDensity w) ≤ C * eLpNorm f (ENNReal.ofReal p) ...`. -/
theorem eLpNorm_withDensity_le_of_piFinTwoProd {d : ℕ} {p : ℝ} (hp : 0 < p)
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {F : Type*} [NormedAddCommGroup F]
    {u : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hu : AEMeasurable u volume)
    {f : (Fin (d + 2) → ℝ) → F} (hf : AEStronglyMeasurable f (volume.withDensity w))
    {C : ℝ≥0∞}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      eLpNorm (fun z : Fin 2 → ℝ ↦ u (Fin.cons (z 0) (Fin.cons (z 1) y))) (ENNReal.ofReal p)
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
        C * eLpNorm (fun z : Fin 2 → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y))) (ENNReal.ofReal p)
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))) :
    eLpNorm u (ENNReal.ofReal p) (volume.withDensity w) ≤
      C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  refine eLpNorm_withDensity_le_of_mp_prod (piFinTwoProdEquiv d)
    (volume_preserving_piFinTwoProdEquiv d).symm hp hw_meas hw_pos hu hf ?_
  simpa only [piFinTwoProdEquiv_symm_apply] using hslice

/-- **Fubini lifting of weak-type `(p, p)` bounds from `2`-coordinate slices.** If `u` and `f`
satisfy the weighted weak-type `(p, p)` slice bound on `2`-coordinate slices
`z ↦ Fin.cons (z 0) (Fin.cons (z 1) y)` at level `t` for `volume`-almost every `y : Fin d → ℝ`,
then the same weak-type `(p, p)` bound holds on `Fin (d + 2) → ℝ`. -/
theorem rpow_mul_withDensity_lt_le_of_piFinTwoProd {d : ℕ} {p : ℝ}
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    {F : Type*} [ENorm F] {u : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hu : AEMeasurable u volume)
    {f : (Fin (d + 2) → ℝ) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    {C : ℝ≥0∞} {t : ℝ}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      ENNReal.ofReal t ^ p *
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))
            {z : Fin 2 → ℝ | ENNReal.ofReal t < u (Fin.cons (z 0) (Fin.cons (z 1) y))} ≤
        C * ∫⁻ z : Fin 2 → ℝ, ‖f (Fin.cons (z 0) (Fin.cons (z 1) y))‖ₑ ^ p
          ∂(volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < u x} ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  refine rpow_mul_withDensity_lt_le_of_mp_prod (piFinTwoProdEquiv d)
    (volume_preserving_piFinTwoProdEquiv d).symm hw_meas hu hf ?_
  simpa only [piFinTwoProdEquiv_symm_apply] using hslice

/-- Weighted strong-type `(p, p)` Fubini lifting for `dyadicCoordPairMaximal 𝒟 0 1`. -/
theorem eLpNorm_dyadicCoordPairMaximal_withDensity_le_of_slice {d : ℕ}
    (𝒟 : Fin (d + 2) → DyadicGrid) {p : ℝ} (hp : 0 < p)
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) {F : Type*} [NormedAddCommGroup F]
    {f : (Fin (d + 2) → ℝ) → F} (hf : AEStronglyMeasurable f (volume.withDensity w))
    {C : ℝ≥0∞}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      eLpNorm (dyadicStrongMaximal ![𝒟 0, 𝒟 1]
            (fun w' : Fin 2 → ℝ ↦ f (Fin.cons (w' 0) (Fin.cons (w' 1) y))))
          (ENNReal.ofReal p)
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
        C * eLpNorm (fun z : Fin 2 → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y)))
          (ENNReal.ofReal p)
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))) :
    eLpNorm (dyadicCoordPairMaximal 𝒟 0 1 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hf_vol : f =ᵐ[volume] hf.mk f := ae_of_ae_withDensity_st hw_meas hw_pos hf.ae_eq_mk
  have hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume :=
    hf.stronglyMeasurable_mk.eNorm.aemeasurable.congr (hf_vol.mono fun _ hx ↦ by simp [hx])
  refine eLpNorm_withDensity_le_of_piFinTwoProd hp hw_meas hw_pos
    (aemeasurable_dyadicCoordPairMaximal 𝒟 0 1 hf_enorm) hf ?_
  filter_upwards [hslice] with y hy
  simpa only [dyadicCoordPairMaximal_zero_one_cons] using hy

/-- Weighted weak-type `(p, p)` Fubini lifting for `dyadicCoordPairMaximal 𝒟 0 1`. -/
theorem rpow_mul_withDensity_lt_dyadicCoordPairMaximal_le_of_slice {d : ℕ}
    (𝒟 : Fin (d + 2) → DyadicGrid) {p : ℝ}
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    {F : Type*} [ENorm F] {f : (Fin (d + 2) → ℝ) → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {C : ℝ≥0∞} {t : ℝ}
    (hslice : ∀ᵐ y : Fin d → ℝ ∂volume,
      ENNReal.ofReal t ^ p *
          (volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))
            {z : Fin 2 → ℝ | ENNReal.ofReal t <
              dyadicStrongMaximal ![𝒟 0, 𝒟 1]
                (fun w' : Fin 2 → ℝ ↦ f (Fin.cons (w' 0) (Fin.cons (w' 1) y))) z} ≤
        C * ∫⁻ z : Fin 2 → ℝ, ‖f (Fin.cons (z 0) (Fin.cons (z 1) y))‖ₑ ^ p
          ∂(volume.withDensity fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)))) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t < dyadicCoordPairMaximal 𝒟 0 1 f x} ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  refine rpow_mul_withDensity_lt_le_of_piFinTwoProd hw_meas
    (aemeasurable_dyadicCoordPairMaximal 𝒟 0 1 hf) hf ?_
  filter_upwards [hslice] with y hy
  simpa only [dyadicCoordPairMaximal_zero_one_cons] using hy

end FubiniLifting

/-! ### 2. Three-Lattice Transfer to the Continuous Strong Maximal Operator -/

section ThreeLatticeTransfer

/-- **Three-lattice strong-type `(p, p)` transfer.** If `strongMuckenhouptConst d p w ≤ K`
(`1 ≤ p`) and every product dyadic grid `𝒟 : Fin d → DyadicGrid` with
`dyadicStrongMuckenhouptConst 𝒟 p w ≤ K` satisfies
`eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤ C * eLpNorm ...`,
then `eLpNorm (strongMaximal f) (ENNReal.ofReal p) (volume.withDensity w) ≤ ENNReal.ofReal
((18 : ℝ) ^ d) * C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_strongMaximal_withDensity_le_of_dyadic {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {w : (Fin d → ℝ) → ℝ≥0∞} {K C : ℝ≥0∞} (hK : strongMuckenhouptConst d p w ≤ K)
    {F : Type*} [TopologicalSpace F] [ENorm F] (f : (Fin d → ℝ) → F)
    (hdyadic : ∀ 𝒟 : Fin d → DyadicGrid, dyadicStrongMuckenhouptConst 𝒟 p w ≤ K →
      eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)) :
    eLpNorm (strongMaximal f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal ((18 : ℝ) ^ d) * C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  let M_shift : (Fin d → Fin 3) → (Fin d → ℝ) → ℝ≥0∞ :=
    fun ω x ↦ dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω i)) f x
  have hsum_meas : Measurable fun x : Fin d → ℝ ↦ ∑ ω : Fin d → Fin 3, M_shift ω x :=
    Finset.measurable_sum Finset.univ fun ω _ ↦ measurable_dyadicStrongMaximal _ f
  have hpt : ∀ x : Fin d → ℝ,
      ‖strongMaximal f x‖ₑ ≤ ‖(6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x‖ₑ :=
    fun x ↦ strongMaximal_le_six_pow_mul_sum_shifted f x
  have hle_step :
      eLpNorm (strongMaximal f) (ENNReal.ofReal p) ν ≤
        eLpNorm (fun x ↦ (6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x)
          (ENNReal.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt_top
        (measurable_strongMaximal f).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt_top
        (hsum_meas.const_mul _).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    exact ENNReal.rpow_le_rpow
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp_pos.le) (by positivity)
  have hsmul :
      eLpNorm (fun x ↦ (6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x)
          (ENNReal.ofReal p) ν =
        (6 : ℝ≥0∞) ^ d *
          eLpNorm (fun x ↦ ∑ ω : Fin d → Fin 3, M_shift ω x) (ENNReal.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt_top
        (hsum_meas.const_mul _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt_top hsum_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
    have hpull :
        (∫⁻ x, ((6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x) ^ p ∂ν) =
          ((6 : ℝ≥0∞) ^ d) ^ p * ∫⁻ x, (∑ ω : Fin d → Fin 3, M_shift ω x) ^ p ∂ν := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      exact lintegral_const_mul _ (hsum_meas.pow_const p)
    rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hsum_fn : (fun x ↦ ∑ ω : Fin d → Fin 3, M_shift ω x) = ∑ ω : Fin d → Fin 3, M_shift ω := by
    ext x; simp
  calc eLpNorm (strongMaximal f) (ENNReal.ofReal p) ν
      ≤ eLpNorm (fun x ↦ (6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x)
          (ENNReal.ofReal p) ν := hle_step
    _ = (6 : ℝ≥0∞) ^ d * eLpNorm (fun x ↦ ∑ ω : Fin d → Fin 3, M_shift ω x)
          (ENNReal.ofReal p) ν := hsmul
    _ ≤ (6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, eLpNorm (M_shift ω) (ENNReal.ofReal p) ν := by
        rw [hsum_fn]
        exact mul_le_mul_right (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)) _
    _ ≤ (6 : ℝ≥0∞) ^ d * ∑ _ : Fin d → Fin 3, C * eLpNorm f (ENNReal.ofReal p) ν := by
        refine mul_le_mul_right (Finset.sum_le_sum fun ω _ ↦ ?_) _
        exact hdyadic (fun i ↦ DyadicGrid.shifted (ω i))
          ((dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst _ p w).trans hK)
    _ = ((6 : ℝ≥0∞) ^ d * (3 : ℝ≥0∞) ^ d) * (C * eLpNorm f (ENNReal.ofReal p) ν) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    _ = ENNReal.ofReal ((18 : ℝ) ^ d) * C * eLpNorm f (ENNReal.ofReal p) ν := by
        rw [← mul_pow, show (6 : ℝ≥0∞) * 3 = ENNReal.ofReal 18 by norm_num,
          ENNReal.ofReal_pow (by positivity), mul_assoc]

/-- **Three-lattice weak-type `(p, p)` transfer (`<` level set).** If `strongMuckenhouptConst
d p w ≤ K` (`1 ≤ p`) and every product dyadic grid `𝒟 : Fin d → DyadicGrid` with
`dyadicStrongMuckenhouptConst 𝒟 p w ≤ K` satisfies the weak-type `(p, p)` bound with constant `C`,
then `ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < strongMaximal f x} ≤
ENNReal.ofReal ((54 : ℝ) ^ (d * p)) * C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w)` for every
`t > 0`. -/
theorem rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {w : (Fin d → ℝ) → ℝ≥0∞} {K C : ℝ≥0∞} (hK : strongMuckenhouptConst d p w ≤ K)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F)
    (hdyadic : ∀ (𝒟 : Fin d → DyadicGrid) (s : ℝ),
      dyadicStrongMuckenhouptConst 𝒟 p w ≤ K → 0 < s →
        ENNReal.ofReal s ^ p *
            (volume.withDensity w) {x | ENNReal.ofReal s < dyadicStrongMaximal 𝒟 f x} ≤
          C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < strongMaximal f x} ≤
      ENNReal.ofReal ((54 : ℝ) ^ ((d : ℝ) * p)) * C *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  let M_shift : (Fin d → Fin 3) → (Fin d → ℝ) → ℝ≥0∞ :=
    fun ω x ↦ dyadicStrongMaximal (fun i ↦ DyadicGrid.shifted (ω i)) f x
  let s : ℝ := t / (18 : ℝ) ^ d
  have hs_pos : 0 < s := div_pos ht (pow_pos (by norm_num) d)
  have hcov : {x | ENNReal.ofReal t < strongMaximal f x} ⊆
      ⋃ ω : Fin d → Fin 3, {x | ENNReal.ofReal s < M_shift ω x} := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    by_contra hnot
    rw [mem_iUnion, not_exists] at hnot
    have hle : ∀ ω : Fin d → Fin 3, M_shift ω x ≤ ENNReal.ofReal s := fun ω ↦
      not_lt.mp fun hlt ↦ hnot ω (mem_ofPred_eq.mpr hlt)
    have hsum : ∑ ω : Fin d → Fin 3, M_shift ω x ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal s :=
      (Finset.sum_le_sum fun ω _ ↦ hle ω).trans_eq <| by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbig : strongMaximal f x ≤ ENNReal.ofReal t := by
      calc strongMaximal f x
          ≤ (6 : ℝ≥0∞) ^ d * ∑ ω : Fin d → Fin 3, M_shift ω x :=
            strongMaximal_le_six_pow_mul_sum_shifted f x
        _ ≤ (6 : ℝ≥0∞) ^ d * ((3 : ℝ≥0∞) ^ d * ENNReal.ofReal s) :=
            mul_le_mul_right hsum _
        _ = ((6 : ℝ≥0∞) * 3) ^ d * ENNReal.ofReal s := by rw [← mul_assoc, ← mul_pow]
        _ = ENNReal.ofReal ((18 : ℝ) ^ d) * ENNReal.ofReal s := by
            rw [show (6 : ℝ≥0∞) * 3 = ENNReal.ofReal 18 by norm_num,
              ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal ((18 : ℝ) ^ d * s) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal t := by
            dsimp [s]; rw [mul_div_cancel₀ _ (pow_ne_zero d (by norm_num))]
    exact lt_irrefl _ (hx.trans_le hbig)
  have ht_eq : ENNReal.ofReal t ^ p =
      ENNReal.ofReal ((18 : ℝ) ^ ((d : ℝ) * p)) * ENNReal.ofReal s ^ p := by
    have h18_pos : (0 : ℝ) < (18 : ℝ) ^ d := pow_pos (by norm_num) d
    rw [show t = (18 : ℝ) ^ d * s by
        dsimp [s]; rw [mul_div_cancel₀ _ (pow_ne_zero d (by norm_num))],
      ENNReal.ofReal_mul h18_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_pos h18_pos, ← Real.rpow_natCast (18 : ℝ) d,
      ← Real.rpow_mul (by norm_num)]
  have hmeas_union : ν {x | ENNReal.ofReal t < strongMaximal f x} ≤
      ∑ ω : Fin d → Fin 3, ν {x | ENNReal.ofReal s < M_shift ω x} :=
    (measure_mono hcov).trans (measure_iUnion_fintype_le ν _)
  calc ENNReal.ofReal t ^ p * ν {x | ENNReal.ofReal t < strongMaximal f x}
      ≤ ENNReal.ofReal t ^ p * ∑ ω : Fin d → Fin 3, ν {x | ENNReal.ofReal s < M_shift ω x} :=
        mul_le_mul_right hmeas_union _
    _ = ∑ ω : Fin d → Fin 3,
          ENNReal.ofReal ((18 : ℝ) ^ ((d : ℝ) * p)) *
            (ENNReal.ofReal s ^ p * ν {x | ENNReal.ofReal s < M_shift ω x}) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [ht_eq, mul_assoc]
    _ ≤ ∑ _ : Fin d → Fin 3,
          ENNReal.ofReal ((18 : ℝ) ^ ((d : ℝ) * p)) *
            (C * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_right ?_ _
        exact hdyadic (fun i ↦ DyadicGrid.shifted (ω i)) s
          ((dyadicStrongMuckenhouptConst_le_strongMuckenhouptConst _ p w).trans hK) hs_pos
    _ = ENNReal.ofReal ((3 : ℝ) ^ d * (18 : ℝ) ^ ((d : ℝ) * p)) * C *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ ENNReal.ofReal ((54 : ℝ) ^ ((d : ℝ) * p)) * C * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
        gcongr
        exact rpow_three_mul_eighteen_rpow_le_fifty_four_rpow d hp

/-- **Three-lattice weak-type `(p, p)` transfer (`≤` level set).** Under the hypotheses of
`rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic`, the same weak-type `(p, p)` bound holds for
the closed superlevel sets `{x | ENNReal.ofReal t ≤ strongMaximal f x}`. -/
theorem rpow_mul_withDensity_le_strongMaximal_le_of_dyadic {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {w : (Fin d → ℝ) → ℝ≥0∞} {K C : ℝ≥0∞} (hK : strongMuckenhouptConst d p w ≤ K)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F)
    (hdyadic : ∀ (𝒟 : Fin d → DyadicGrid) (s : ℝ),
      dyadicStrongMuckenhouptConst 𝒟 p w ≤ K → 0 < s →
        ENNReal.ofReal s ^ p *
            (volume.withDensity w) {x | ENNReal.ofReal s < dyadicStrongMaximal 𝒟 f x} ≤
          C * ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t ≤ strongMaximal f x} ≤
      ENNReal.ofReal ((54 : ℝ) ^ ((d : ℝ) * p)) * C *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  let B := ENNReal.ofReal ((54 : ℝ) ^ ((d : ℝ) * p)) * C * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν
  rcases eq_or_ne B ∞ with htop | hfin
  · change ENNReal.ofReal t ^ p * ν {x | ENNReal.ofReal t ≤ strongMaximal f x} ≤ B
    rw [htop]
    exact le_top
  let s : ℕ → ℝ := fun n ↦ t * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by
    dsimp [s]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hs_mono : Monotone s := fun n m hnm ↦ by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; nlinarith
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (t * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, mul_one] at h1
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [s, Function.comp_def]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  let E : ℕ → Set (Fin d → ℝ) := fun n ↦ {x | ENNReal.ofReal (s n) < strongMaximal f x}
  have hE_anti : Antitone E := fun _ _ hnm _ hx ↦
    (ENNReal.ofReal_le_ofReal (hs_mono hnm)).trans_lt hx
  have hE_inter : {x | ENNReal.ofReal t ≤ strongMaximal f x} = ⋂ n : ℕ, E n := by
    ext x; simp only [E, mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (hs_lt n)).trans_le hx, fun hall ↦ ?_⟩
    exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto)
      tendsto_const_nhds fun n ↦ (hall n).le
  have hE0_fin : ν (E 0) ≠ ∞ := fun hinf ↦ hfin <| top_le_iff.mp <|
    (ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hs_pos 0))
      ENNReal.ofReal_ne_top).ne') ▸ hinf ▸
      rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic hp hK f hdyadic (hs_pos 0)
  rw [hE_inter]
  exact le_of_tendsto (ENNReal.Tendsto.mul ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto))
      (.inr (ne_top_of_le_ne_top hE0_fin (measure_mono (iInter_subset E 0))))
      (tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_lt measurable_const
        (measurable_strongMaximal f)).nullMeasurableSet) hE_anti ⟨0, hE0_fin⟩)
      (.inr (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)))
    (Eventually.of_forall fun n ↦
      rpow_mul_withDensity_lt_strongMaximal_le_of_dyadic hp hK f hdyadic (hs_pos n))

end ThreeLatticeTransfer

end MeasureTheory
