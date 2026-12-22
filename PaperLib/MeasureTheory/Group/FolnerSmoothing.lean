/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Function.Lp.RightTranslation

import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Namioka Layer-Cake Identities and Convolution Smoothing for Følner Sets

Layer-cake identities, continuity of symmetric-difference measures under group translations,
joint measurability and weighted level-set selection without second-countability, compactly
supported $L^1$ mollification of indicator functions, and superlevel-set Følner boundary
estimates on locally compact Hausdorff groups. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.MeasureTheory.modularCharacter_eq_one_of_isMulRightInvariant`: a left Haar measure
  that is also right-invariant has trivial modular character.
- `PaperLib.MeasureTheory.toReal_symmDiff_left_eq_norm`,
  `PaperLib.MeasureTheory.toReal_symmDiff_right_eq_norm`,
  `PaperLib.MeasureTheory.continuous_measure_symmDiff_left`,
  `PaperLib.MeasureTheory.continuous_measure_symmDiff_right`: norm identities and continuity of
  $y \mapsto \mu((y \cdot E) \triangle E)$ and $y \mapsto \mu((E \cdot y) \triangle E)$.
- `PaperLib.MeasureTheory.lintegral_Ioc_measure_le_eq`,
  `PaperLib.MeasureTheory.lintegral_Ioc_measure_symmDiff_preimage_eq`,
  `PaperLib.MeasureTheory.measurable_prod_measure_symmDiff_preimage`,
  `PaperLib.MeasureTheory.lintegral_Ioc_weighted_symmDiff_le`,
  `PaperLib.MeasureTheory.exists_mem_Ioc_lt_mul_measure`: Namioka's layer-cake identities,
  joint measurability, and level-set selection.
- `PaperLib.MeasureTheory.exists_smooth_left_approx`,
  `PaperLib.MeasureTheory.superlevel_pos_and_band_le`,
  `PaperLib.MeasureTheory.measure_leftProduct_symmDiff_le`,
  `PaperLib.MeasureTheory.measure_rightProduct_symmDiff_le`: convolution smoothing of compact
  indicators and superlevel-set Følner boundary bounds.

## References

- I. Namioka, *Folner's Conditions for Amenable Semi-Groups*, Mathematica Scandinavica (1964),
  `doi:10.7146/math.scand.a-10723`.
- W. R. Emerson and F. P. Greenleaf, *Covering properties and Følner conditions for locally
  compact groups*, Mathematische Zeitschrift (1967), `doi:10.1007/bf01111075`.
- A. L. T. Paterson, *Amenability*, American Mathematical Society, Providence, 1988,
  `doi:10.1090/surv/029`.
- H. Reiter and J. D. Stegeman, *Classical Harmonic Analysis and Locally Compact Groups*,
  2nd ed., Oxford University Press, 2000, `doi:10.1093/oso/9780198511892.001.0001`.
-/

open scoped CompactlySupported ENNReal NNReal Pointwise Topology symmDiff
open Filter MeasureTheory Set

namespace PaperLib.MeasureTheory

/-- A left Haar measure that is also right-invariant has modular character identically equal to
`1`. -/
public theorem modularCharacter_eq_one_of_isMulRightInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (g : G) :
    Measure.modularCharacter g = 1 := by
  change Measure.modularCharacterFun g = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g]
  simp only [map_mul_right_eq_self, Measure.haarScalarFactor_self]

private lemma toReal_symmDiff_eq_two_mul_sub {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {A B : Set G} (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hAfin : μ A ≠ ⊤)
    (hBeq : μ B = μ A) :
    (μ (symmDiff B A)).toReal = 2 * (μ A).toReal - 2 * (μ (A ∩ B)).toReal := by
  have hBfin : μ B ≠ ⊤ := hBeq.symm ▸ hAfin
  have hdisj1 : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hdisj2 : Disjoint (A ∩ B) (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hset2 : (A ∩ B) ∪ (B \ A) = B := by rw [Set.inter_comm A B, Set.inter_union_sdiff]
  have h1 : (μ A).toReal = (μ (A ∩ B)).toReal + (μ (A \ B)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)),
      ← measure_union hdisj1 (hAm.diff hBm), Set.inter_union_sdiff]
  have h2 : (μ B).toReal = (μ (A ∩ B)).toReal + (μ (B \ A)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)),
      ← measure_union hdisj2 (hBm.diff hAm), hset2]
  have hsymm : (μ (symmDiff B A)).toReal = (μ (B \ A)).toReal + (μ (A \ B)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)),
      ← measure_union disjoint_sdiff_sdiff (hAm.diff hBm)]
    rfl
  rw [hBeq] at h2
  linarith

private lemma measurableSet_snd_le_comp {G : Type*} [MeasurableSpace G] {h : G → ℝ}
    (hhm : Measurable h) {φ : G → G} (hφ : Measurable φ) :
    MeasurableSet {p : G × ℝ | p.2 ≤ h (φ p.1)} := by
  have heq : {p : G × ℝ | p.2 ≤ h (φ p.1)} =
      (⋃ q : ℚ, ((h ∘ φ) ⁻¹' Iio (q : ℝ)) ×ˢ Ioi (q : ℝ))ᶜ := by
    ext ⟨x, t⟩
    simp only [mem_compl_iff, mem_iUnion, mem_prod, mem_preimage, Function.comp_apply, mem_Iio,
      mem_Ioi, mem_ofPred_eq, not_exists, not_and, not_lt]
    exact ⟨fun hle q hq ↦ hle.trans hq.le, fun hforall ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact (hq2.not_ge (hforall q hq1)).elim⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun q ↦
    ((hhm.comp hφ) measurableSet_Iio).prod measurableSet_Ioi).compl

private lemma lintegral_Ioc_abs_sub_indicator_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    ∫⁻ t in Ioc 0 M,
        ENNReal.ofReal |(if t ≤ a then (1 : ℝ) else 0) - (if t ≤ b then 1 else 0)| =
      ENNReal.ofReal |a - b| := by
  have aux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ M →
      ∫⁻ t in Ioc 0 M,
          ENNReal.ofReal |(if t ≤ u then (1 : ℝ) else 0) - (if t ≤ v then 1 else 0)| =
        ENNReal.ofReal (v - u) := fun {u v} hu0 huv hvM ↦ by
    have hfun : (fun t : ℝ ↦
        ENNReal.ofReal |(if t ≤ u then (1 : ℝ) else 0) - (if t ≤ v then 1 else 0)|) =
        (Ioc u v).indicator (fun _ ↦ 1) := by
      ext t
      by_cases htu : t ≤ u <;> by_cases htv : t ≤ v
      · simp [htu, htv, mem_Ioc]
      · exact False.elim (htv (htu.trans huv))
      · simp [mem_Ioc.mpr ⟨lt_of_not_ge htu, htv⟩, htu, htv]
      · simp [htu, htv, mem_Ioc]
    rw [hfun, lintegral_indicator measurableSet_Ioc, lintegral_const,
      Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hu0 hvM), Real.volume_Ioc, one_mul]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact aux ha0 hab hbM
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [abs_sub_comm] using aux hb0 hba haM

private lemma lintegral_Ioc_indicator_le {a M : ℝ} (haM : a ≤ M) :
    ∫⁻ t in Ioc 0 M, (if t ≤ a then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal a := by
  have hfun : (fun t : ℝ ↦ if t ≤ a then (1 : ℝ≥0∞) else 0) =
      (Iic a).indicator (fun _ ↦ 1) := by
    ext t; by_cases h : t ≤ a <;> simp [h]
  rw [hfun, lintegral_indicator measurableSet_Iic, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Ioc_of_le haM, Real.volume_Ioc, sub_zero, one_mul]

/-- Layer-cake identity on `(0, M]` for a nonnegative measurable integrable function `h ≤ M`. -/
public theorem lintegral_Ioc_measure_le_eq {G : Type*} [MeasurableSpace G]
    {μ : Measure G} [SigmaFinite μ] {h : G → ℝ} (hhm : Measurable h)
    (hhi : Integrable h μ) (hh0 : ∀ x, 0 ≤ h x) {M : ℝ} (hM : ∀ x, h x ≤ M) :
    ∫⁻ t in Ioc 0 M, μ {x | t ≤ h x} = ENNReal.ofReal (∫ x, h x ∂μ) := by
  let F : G → ℝ → ℝ≥0∞ := fun x t ↦ if t ≤ h x then 1 else 0
  have hFm : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = {p : G × ℝ | p.2 ≤ h p.1}.indicator (fun _ ↦ 1) := by
      ext ⟨x, t⟩; by_cases ht : t ≤ h x <;> simp [F, ht]
    rw [heq]; exact measurable_const.indicator (measurableSet_snd_le_comp hhm measurable_id)
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioc 0 M)) hFm.aemeasurable
  have hL : ∫⁻ t in Ioc 0 M, μ {x | t ≤ h x} = ∫⁻ t in Ioc 0 M, ∫⁻ x, F x t ∂μ := by
    refine lintegral_congr_ae (.of_forall fun t ↦ ?_)
    have htm : MeasurableSet {x : G | t ≤ h x} := hhm measurableSet_Ici
    dsimp only
    rw [← lintegral_indicator_one htm]
    exact lintegral_congr_ae (.of_forall fun x ↦ by by_cases hx : t ≤ h x <;> simp [F, hx])
  have hR : ∫⁻ x, (∫⁻ t in Ioc 0 M, F x t) ∂μ = ENNReal.ofReal (∫ x, h x ∂μ) := by
    have heq : (fun x ↦ ∫⁻ t in Ioc 0 M, F x t) = fun x ↦ ENNReal.ofReal (h x) := by
      ext x; exact lintegral_Ioc_indicator_le (hM x)
    rw [heq]
    exact (ofReal_integral_eq_lintegral_ofReal hhi (.of_forall hh0)).symm
  rw [hL, ← hswap, hR]

/-- Namioka's symmetric-difference layer-cake identity: integrating the measure of the symmetric
difference of superlevel sets of `h` and `h ∘ φ` over `t ∈ (0, M]` equals `‖h ∘ φ - h‖₁`. -/
public theorem lintegral_Ioc_measure_symmDiff_preimage_eq {G : Type*} [MeasurableSpace G]
    {μ : Measure G} [SigmaFinite μ] {h : G → ℝ} (hhm : Measurable h) (hhi : Integrable h μ)
    (hh0 : ∀ x, 0 ≤ h x) {M : ℝ} (hM : ∀ x, h x ≤ M) {φ : G → G}
    (hφ_mp : MeasurePreserving φ μ μ) :
    ∫⁻ t in Ioc 0 M, μ (symmDiff (φ ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) =
      ENNReal.ofReal (∫ x, |h (φ x) - h x| ∂μ) := by
  let S₁ : Set (G × ℝ) := {p | p.2 ≤ h (φ p.1)}
  let S₂ : Set (G × ℝ) := {p | p.2 ≤ h p.1}
  let F : G → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal |(if t ≤ h (φ x) then (1 : ℝ) else 0) - (if t ≤ h x then 1 else 0)|
  have hFm : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = (symmDiff S₁ S₂).indicator (fun _ ↦ 1) := by
      ext ⟨x, t⟩
      by_cases h1 : t ≤ h (φ x) <;> by_cases h2 : t ≤ h x <;>
        simp [F, S₁, S₂, Set.mem_symmDiff, h1, h2]
    rw [heq]
    exact measurable_const.indicator
      ((measurableSet_snd_le_comp hhm hφ_mp.measurable).symmDiff
        (measurableSet_snd_le_comp hhm measurable_id))
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioc 0 M)) hFm.aemeasurable
  have hL : ∫⁻ t in Ioc 0 M, μ (symmDiff (φ ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) =
      ∫⁻ t in Ioc 0 M, ∫⁻ x, F x t ∂μ := by
    refine lintegral_congr_ae (.of_forall fun t ↦ ?_)
    have hm2 : MeasurableSet {x : G | t ≤ h x} := hhm measurableSet_Ici
    have hm1 : MeasurableSet (φ ⁻¹' {x : G | t ≤ h x}) := hm2.preimage hφ_mp.measurable
    dsimp only
    rw [← lintegral_indicator_one (hm1.symmDiff hm2)]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases h1 : t ≤ h (φ x) <;> by_cases h2 : t ≤ h x <;>
      simp [F, Set.mem_symmDiff, h1, h2]
  have hR : ∫⁻ x, (∫⁻ t in Ioc 0 M, F x t) ∂μ =
      ENNReal.ofReal (∫ x, |h (φ x) - h x| ∂μ) := by
    have heq : (fun x ↦ ∫⁻ t in Ioc 0 M, F x t) =
        fun x ↦ ENNReal.ofReal |h (φ x) - h x| := by
      ext x; exact lintegral_Ioc_abs_sub_indicator_le (hh0 (φ x)) (hM (φ x)) (hh0 x) (hM x)
    rw [heq]
    have hhi_comp : Integrable (fun x ↦ h (φ x)) μ :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hhi).comp_measurePreserving hφ_mp)
    exact (ofReal_integral_eq_lintegral_ofReal (hhi_comp.sub hhi).abs
      (.of_forall fun _ ↦ abs_nonneg _)).symm
  rw [hL, ← hswap, hR]

/-- Left-translate symmetric-difference measure of a finite-measure measurable set `E` equals the
`L¹(μ)` norm of the corresponding left translation of `1_E`. -/
public theorem toReal_symmDiff_left_eq_norm {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant] {E : Set G} (hEm : MeasurableSet E)
    (hE_ne : μ E ≠ ⊤) (y : G) :
    (μ (symmDiff (y • E) E)).toReal =
      ‖Lp.leftTranslation μ 1 ℝ y (indicatorConstLp 1 hEm hE_ne (1 : ℝ)) -
        indicatorConstLp 1 hEm hE_ne (1 : ℝ)‖ := by
  let eL1 : Lp ℝ 1 μ := indicatorConstLp 1 hEm hE_ne (1 : ℝ)
  change (μ (symmDiff (y • E) E)).toReal = ‖Lp.leftTranslation μ 1 ℝ y eL1 - eL1‖
  rw [L1.norm_eq_integral_norm]
  have h_int : ∫ x, ‖((Lp.leftTranslation μ 1 ℝ y eL1 - eL1 : Lp ℝ 1 μ) : G → ℝ) x‖ ∂μ =
      ∫ x, (symmDiff (y • E) E).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.leftTranslation μ 1 ℝ y eL1) eL1,
      Lp.coeFn_leftTranslation (𝕜 := ℝ) y eL1,
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))),
      indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2]; dsimp only [eL1]; rw [h3, h4, Real.norm_eq_abs]
    by_cases hyx : y⁻¹ * x ∈ E <;> by_cases hx : x ∈ E <;>
      simp [Set.mem_smul_set_iff_inv_smul_mem, hyx, hx, Set.mem_symmDiff]
  have hmL : MeasurableSet (y • E) := by
    have : y • E = (fun x ↦ y⁻¹ * x) ⁻¹' E := by ext x; exact Set.mem_smul_set_iff_inv_smul_mem
    rw [this]; exact hEm.preimage (measurable_const_mul y⁻¹)
  rw [h_int, integral_indicator (hmL.symmDiff hEm), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def]

/-- Right-translate symmetric-difference measure of a finite-measure measurable set `E` under a
bi-invariant Haar measure equals the `L¹(μ)` norm of the corresponding right translation of
`1_E`. -/
public theorem toReal_symmDiff_right_eq_norm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] {E : Set G}
    (hEm : MeasurableSet E) (hE_ne : μ E ≠ ⊤) (y : G) :
    (μ (symmDiff (E * {y}) E)).toReal =
      ‖Lp.rightTranslation μ 1 ℝ y⁻¹ (indicatorConstLp 1 hEm hE_ne (1 : ℝ)) -
        indicatorConstLp 1 hEm hE_ne (1 : ℝ)‖ := by
  let eL1 : Lp ℝ 1 μ := indicatorConstLp 1 hEm hE_ne (1 : ℝ)
  change (μ (symmDiff (E * {y}) E)).toReal = ‖Lp.rightTranslation μ 1 ℝ y⁻¹ eL1 - eL1‖
  rw [L1.norm_eq_integral_norm]
  have hmod : (Measure.modularCharacter (y⁻¹)⁻¹ : ℝ) = 1 := by
    rw [inv_inv, modularCharacter_eq_one_of_isMulRightInvariant (μ := μ) y, NNReal.coe_one]
  have h_int : ∫ x, ‖((Lp.rightTranslation μ 1 ℝ y⁻¹ eL1 - eL1 : Lp ℝ 1 μ) : G → ℝ) x‖ ∂μ =
      ∫ x, (symmDiff (E * {y}) E).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.rightTranslation μ 1 ℝ y⁻¹ eL1) eL1,
      Lp.coeFn_rightTranslation (𝕜 := ℝ) y⁻¹ eL1,
      (measurePreserving_mul_right μ y⁻¹).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))),
      indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, ENNReal.toReal_one, inv_one, Real.rpow_one, hmod, one_smul]
    dsimp only [eL1]; rw [h3, h4, Real.norm_eq_abs]
    have hmem : x ∈ E * {y} ↔ x * y⁻¹ ∈ E := by simp
    by_cases hxy : x * y⁻¹ ∈ E <;> by_cases hx : x ∈ E <;>
      simp [hxy, hx, Set.mem_symmDiff]
  have hmR : MeasurableSet (E * {y}) := by
    have : E * {y} = (fun x ↦ x * y⁻¹) ⁻¹' E := by ext x; simp
    rw [this]; exact hEm.preimage (measurable_id.mul_const y⁻¹)
  rw [h_int, integral_indicator (hmR.symmDiff hEm), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def]

/-- Continuity of $y \mapsto \mu((y \cdot E) \triangle E)$ for measurable finite-measure `E`. -/
public theorem continuous_measure_symmDiff_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {E : Set G} (hEm : MeasurableSet E)
    (hE_ne : μ E ≠ ⊤) :
    Continuous fun y : G ↦ (μ (symmDiff (y • E) E)).toReal := by
  simp_rw [toReal_symmDiff_left_eq_norm hEm hE_ne]
  exact ((Lp.continuous_leftTranslation_apply ENNReal.one_ne_top _).sub continuous_const).norm

/-- Continuity of $y \mapsto \mu((E \cdot y) \triangle E)$ for measurable finite-measure `E`
under a bi-invariant Haar measure. -/
public theorem continuous_measure_symmDiff_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] {E : Set G}
    (hEm : MeasurableSet E) (hE_ne : μ E ≠ ⊤) :
    Continuous fun y : G ↦ (μ (symmDiff (E * {y}) E)).toReal := by
  simp_rw [toReal_symmDiff_right_eq_norm hEm hE_ne]
  exact (((Lp.continuous_rightTranslation_apply ENNReal.one_ne_top _).comp continuous_inv).sub
    continuous_const).norm

/-- Joint measurability of `(t, y) ↦ if 0 < t then μ (symmDiff ((f y) ⁻¹' E t) (E t)) else 0`
on `ℝ × G` without requiring `SecondCountableTopology G`. -/
public theorem measurable_prod_measure_symmDiff_preimage {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {h : G → ℝ}
    (hhc : Continuous h) (hhs : HasCompactSupport h) {f : G → G → G}
    (hf_mp : ∀ y, MeasurePreserving (f y) μ μ)
    (hf_symm_cont : ∀ {E : Set G}, IsCompact E → μ E ≠ ⊤ →
      Continuous fun y : G ↦ (μ (symmDiff ((f y) ⁻¹' E) E)).toReal) :
    Measurable (fun p : ℝ × G ↦
      if 0 < p.1 then μ (symmDiff ((f p.2) ⁻¹' {x | p.1 ≤ h x}) {x | p.1 ≤ h x}) else 0) := by
  let E : ℝ → Set G := fun t ↦ {x | t ≤ h x}
  have hE_comp : ∀ {t : ℝ}, 0 < t → IsCompact (E t) := fun {t} ht ↦
    hhs.isCompact.of_isClosed_subset (isClosed_le continuous_const hhc) fun x hx ↦ by
      by_contra hx_not; linarith [image_eq_zero_of_notMem_tsupport hx_not, show t ≤ h x from hx]
  have hE_meas : ∀ t, MeasurableSet (E t) :=
    fun t ↦ (isClosed_le continuous_const hhc).measurableSet
  have hE_fin : ∀ {t : ℝ}, 0 < t → μ (E t) ≠ ⊤ := fun ht ↦ (hE_comp ht).measure_lt_top.ne
  have hI_cont : ∀ {t : ℝ}, 0 < t →
      Continuous fun y : G ↦ (μ (E t ∩ (f y) ⁻¹' E t)).toReal := fun {t} ht ↦ by
    have heq : (fun y : G ↦ (μ (E t ∩ (f y) ⁻¹' E t)).toReal) = fun y : G ↦
        (μ (E t)).toReal - (1 / 2 : ℝ) * (μ (symmDiff ((f y) ⁻¹' E t) (E t))).toReal := by
      ext y
      have h_eq := toReal_symmDiff_eq_two_mul_sub (hE_meas t)
        ((hE_meas t).preimage (hf_mp y).measurable) (hE_fin ht)
        ((hf_mp y).measure_preimage (hE_meas t).nullMeasurableSet)
      linarith
    rw [heq]
    exact continuous_const.sub (continuous_const.mul (hf_symm_cont (hE_comp ht) (hE_fin ht)))
  let I : ℝ × G → ℝ := fun p ↦ if 0 < p.1 then (μ (E p.1 ∩ (f p.2) ⁻¹' E p.1)).toReal else 0
  have hI_meas : Measurable I := by
    refine measurable_of_Ici fun c ↦ ?_
    rcases le_or_gt c 0 with hc | hc
    · have : I ⁻¹' Ici c = univ := by
        ext p; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, I]
        split_ifs <;> linarith [@ENNReal.toReal_nonneg (μ (E p.1 ∩ (f p.2) ⁻¹' E p.1))]
      rw [this]; exact MeasurableSet.univ
    · have heq : I ⁻¹' Ici c = (Ioi (0 : ℝ) ×ˢ (univ : Set G)) ∩
          ⋂ q : {q : ℚ // 0 < (q : ℝ)},
            (Iic (q.val : ℝ) ×ˢ univ) ∪
              (univ ×ˢ {y : G | c ≤ (μ (E q.val ∩ (f y) ⁻¹' E q.val)).toReal}) := by
        ext ⟨t, y⟩
        simp only [mem_preimage, mem_Ici, mem_inter_iff, mem_prod, mem_Ioi, mem_univ, and_true,
          mem_iInter, mem_union, mem_Iic, mem_ofPred_eq, true_and, I]
        constructor
        · intro hct
          have ht : 0 < t := by by_contra ht0; simp [ht0] at hct; linarith
          simp only [ht, ↓reduceIte] at hct
          refine ⟨ht, fun q ↦ ?_⟩
          rcases le_or_gt t (q.val : ℝ) with hle | hlt
          · exact Or.inl hle
          · exact Or.inr (hct.trans (ENNReal.toReal_mono
              (ne_top_of_le_ne_top (hE_fin q.property) (measure_mono inter_subset_left))
              (measure_mono (inter_subset_inter (fun _ hx ↦ hlt.le.trans hx)
                (preimage_mono fun _ hx ↦ hlt.le.trans hx)))))
        · rintro ⟨ht, hq⟩
          simp only [ht, ↓reduceIte]
          have hex : ∀ n : ℕ, ∃ q : ℚ, max (t / 2) (t - t / (n + 2)) < q ∧ (q : ℝ) < t :=
            fun n ↦ exists_rat_btwn (max_lt (by linarith)
              (by linarith [div_pos ht (show (0 : ℝ) < n + 2 by positivity)]))
          choose q₀ hq₀_gt hq₀_lt using hex
          let r : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).sup' ⟨0, by simp⟩ q₀
          have hr_mono : Monotone r := fun m n hmn ↦
            Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hmn)) _
          have hr_pos : ∀ n, 0 < (r n : ℝ) := fun n ↦ by
            have h0 : (0 : ℝ) < q₀ 0 :=
              (show (0 : ℝ) < t / 2 by linarith).trans ((le_max_left _ _).trans_lt (hq₀_gt 0))
            exact h0.trans_le (Rat.cast_le.mpr
              (Finset.le_sup' q₀ (Finset.mem_range.mpr (Nat.zero_lt_succ n))))
          have hr_lt : ∀ n, (r n : ℝ) < t := fun n ↦ by
            obtain ⟨k, _, hk⟩ :=
              Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ q₀
            have h : r n = q₀ k := hk
            rw [h]; exact hq₀_lt k
          have hr_tendsto : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 t) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le
              (g := fun n : ℕ ↦ t - t / ((n : ℝ) + 2)) (h := fun _ ↦ t) ?_ tendsto_const_nhds
              (fun n ↦ ?_) (fun n ↦ (hr_lt n).le)
            · simpa using (tendsto_const_nhds (x := t)).sub
                (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            · have hle : q₀ n ≤ r n := Finset.le_sup' q₀ (Finset.mem_range.mpr (Nat.lt_succ_self n))
              exact ((le_max_right _ _).trans (hq₀_gt n).le).trans (Rat.cast_le.mpr hle)
          let A : ℕ → Set G := fun n ↦ E (r n) ∩ (f y) ⁻¹' E (r n)
          have hA_anti : Antitone A := fun m n hmn ↦ by
            have hle : (r m : ℝ) ≤ r n := Rat.cast_le.mpr (hr_mono hmn)
            exact inter_subset_inter (fun _ hx ↦ hle.trans hx)
              (preimage_mono fun _ hx ↦ hle.trans hx)
          have hA_inter : (⋂ n, A n) = E t ∩ (f y) ⁻¹' E t := by
            ext x
            simp only [A, mem_iInter, mem_inter_iff, mem_preimage, E, mem_ofPred_eq]
            exact ⟨fun hx ↦ ⟨le_of_tendsto hr_tendsto (.of_forall fun n ↦ (hx n).1),
                le_of_tendsto hr_tendsto (.of_forall fun n ↦ (hx n).2)⟩,
              fun ⟨hx1, hx2⟩ n ↦ ⟨(hr_lt n).le.trans hx1, (hr_lt n).le.trans hx2⟩⟩
          have hA_tendsto := tendsto_measure_iInter_atTop
            (fun n ↦ ((hE_meas _).inter ((hE_meas _).preimage
              (hf_mp y).measurable)).nullMeasurableSet) hA_anti
            ⟨0, ne_top_of_le_ne_top (hE_fin (hr_pos 0)) (measure_mono inter_subset_left)⟩
          rw [hA_inter] at hA_tendsto
          have hreal_tendsto : Tendsto (fun n ↦ (μ (A n)).toReal) atTop
              (𝓝 (μ (E t ∩ (f y) ⁻¹' E t)).toReal) :=
            (ENNReal.continuousAt_toReal
              (ne_top_of_le_ne_top (hE_fin ht) (measure_mono inter_subset_left))).tendsto.comp
              hA_tendsto
          refine ge_of_tendsto hreal_tendsto (Eventually.of_forall fun n ↦ ?_)
          rcases hq ⟨r n, hr_pos n⟩ with hle | hge
          · exact False.elim ((hr_lt n).not_ge hle)
          · exact hge
      rw [heq]
      refine (measurableSet_Ioi.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun q ↦ ?_)
      refine (measurableSet_Iic.prod MeasurableSet.univ).union (MeasurableSet.univ.prod ?_)
      exact (isClosed_le continuous_const (hI_cont q.property)).measurableSet
  let J : ℝ → ℝ := fun t ↦ if 0 < t then (μ (E t)).toReal else 0
  have hJ_meas : Measurable J := by
    refine measurable_of_Ici fun c ↦ ?_
    rcases le_or_gt c 0 with hc | hc
    · have : J ⁻¹' Ici c = univ := by
        ext t; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, J]
        split_ifs <;> linarith [@ENNReal.toReal_nonneg (μ (E t))]
      rw [this]; exact MeasurableSet.univ
    · have hS_conn : OrdConnected (J ⁻¹' Ici c) := ⟨fun a ha b hb t ht ↦ by
        simp only [mem_preimage, mem_Ici, J] at ha hb ⊢
        have ha0 : 0 < a := by by_contra h0; simp [h0] at ha; linarith
        have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
        have hb0 : 0 < b := lt_of_lt_of_le ha0 (ht.1.trans ht.2)
        simp only [ht0, ↓reduceIte]; simp only [hb0, ↓reduceIte] at hb
        exact hb.trans (ENNReal.toReal_mono (hE_fin ht0)
          (measure_mono fun _ hx ↦ ht.2.trans hx))⟩
      exact hS_conn.measurableSet
  have heq_fn : (fun p : ℝ × G ↦
      if 0 < p.1 then μ (symmDiff ((f p.2) ⁻¹' E p.1) (E p.1)) else 0) =
      fun p : ℝ × G ↦ ENNReal.ofReal (2 * J p.1 - 2 * I p) := by
    ext ⟨t, y⟩
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, I, J]
      have hfin1 := hE_fin ht
      have hfin2 : μ ((f y) ⁻¹' E t) ≠ ⊤ := by
        rw [(hf_mp y).measure_preimage (hE_meas t).nullMeasurableSet]; exact hfin1
      rw [← ENNReal.ofReal_toReal (measure_symmDiff_ne_top hfin2 hfin1),
        toReal_symmDiff_eq_two_mul_sub (hE_meas t)
          ((hE_meas t).preimage (hf_mp y).measurable) hfin1
          ((hf_mp y).measure_preimage (hE_meas t).nullMeasurableSet)]
    · simp [ht, I, J]
  rw [heq_fn]
  exact ((hJ_meas.comp measurable_fst).const_mul 2 |>.sub (hI_meas.const_mul 2)).ennreal_ofReal

/-- Weighted Namioka layer-cake bound: if `k` is a continuous nonnegative probability density and
`h` has $L^1$-displacement at most `η` under all shifts in `tsupport k`, then the `(0, M]` integral
of the `k`-averaged symmetric-difference measure of `{x | t ≤ h x}` is at most
`ENNReal.ofReal η`. -/
public theorem lintegral_Ioc_weighted_symmDiff_le {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [SigmaFinite μ]
    [IsFiniteMeasureOnCompacts μ] {k h : G → ℝ} (hkc : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (hk1 : ∫ y, k y ∂μ = 1) (hki : Integrable k μ) (hhc : Continuous h) (hhs : HasCompactSupport h)
    (hhi : Integrable h μ) (hh0 : ∀ x, 0 ≤ h x) {M : ℝ} (hM : ∀ x, h x ≤ M) {f : G → G → G}
    (hf_mp : ∀ y, MeasurePreserving (f y) μ μ)
    (hf_symm_cont : ∀ {E : Set G}, IsCompact E → μ E ≠ ⊤ →
      Continuous fun y : G ↦ (μ (symmDiff ((f y) ⁻¹' E) E)).toReal)
    {η : ℝ} (hbound : ∀ y ∈ tsupport k, ∫ x, |h (f y x) - h x| ∂μ ≤ η) :
    ∫⁻ t in Ioc 0 M,
        ∫⁻ y, ENNReal.ofReal (k y) *
          μ (symmDiff ((f y) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) ∂μ ≤
      ENNReal.ofReal η := by
  let F : ℝ → G → ℝ≥0∞ := fun t y ↦
    ENNReal.ofReal (k y) *
      (if 0 < t then μ (symmDiff ((f y) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0)
  have hFm : Measurable (Function.uncurry F) :=
    ((hkc.measurable.comp measurable_snd).ennreal_ofReal).mul
      (measurable_prod_measure_symmDiff_preimage hhc hhs hf_mp hf_symm_cont)
  have hswap :=
    lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 M)) (ν := μ) hFm.aemeasurable
  have hL : ∫⁻ t in Ioc 0 M, ∫⁻ y, ENNReal.ofReal (k y) *
        μ (symmDiff ((f y) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) ∂μ =
      ∫⁻ t in Ioc 0 M, ∫⁻ y, F t y ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    simp [F, ht.1]
  rw [hL, hswap]
  calc ∫⁻ y, (∫⁻ t in Ioc 0 M, F t y) ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal (k y) * ENNReal.ofReal η ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        have heq : (fun t ↦ F t y) =ᵐ[volume.restrict (Ioc 0 M)] fun t ↦
            ENNReal.ofReal (k y) * μ (symmDiff ((f y) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) :=
          (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by simp [F, ht.1])
        rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioc_measure_symmDiff_preimage_eq hhc.measurable hhi hh0 hM (hf_mp y)]
        by_cases hy : y ∈ tsupport k
        · gcongr; exact hbound y hy
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = (∫⁻ y, ENNReal.ofReal (k y) ∂μ) * ENNReal.ofReal η :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal η := by
        rw [← ofReal_integral_eq_lintegral_ofReal hki (.of_forall hk0), hk1, ENNReal.ofReal_one,
          one_mul]

/-- Level-set selection (Namioka): if `h ≥ 0` and
`∫⁻ t in Ioc 0 M, Φ t < ENNReal.ofReal δ * ENNReal.ofReal (∫ x, h x ∂μ)`, then some `t ∈ Ioc 0 M`
satisfies `Φ t < ENNReal.ofReal δ * μ {x | t ≤ h x}`. -/
public theorem exists_mem_Ioc_lt_mul_measure {G : Type*} [MeasurableSpace G]
    {μ : Measure G} [SigmaFinite μ] {h : G → ℝ} (hhm : Measurable h)
    (hhi : Integrable h μ) (hh0 : ∀ x, 0 ≤ h x) {M : ℝ} (hM : ∀ x, h x ≤ M)
    {Φ : ℝ → ℝ≥0∞} {δ : ℝ}
    (hΦ : ∫⁻ t in Ioc 0 M, Φ t < ENNReal.ofReal δ * ENNReal.ofReal (∫ x, h x ∂μ)) :
    ∃ t ∈ Ioc 0 M, Φ t < ENNReal.ofReal δ * μ {x | t ≤ h x} := by
  by_contra hnot; push Not at hnot
  have hle : ENNReal.ofReal δ * ∫⁻ t in Ioc 0 M, μ {x | t ≤ h x} ≤ ∫⁻ t in Ioc 0 M, Φ t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ hnot t ht)
  rw [lintegral_Ioc_measure_le_eq hhm hhi hh0 hM] at hle
  exact hΦ.not_ge hle

/-- Smooth approximation of the indicator `1_E` of a compact set `E` by convolving a clipped
compactly supported continuous approximation `u₀` with a probability kernel `k`. -/
public theorem exists_smooth_left_approx {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {k : G → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k) (hk0 : ∀ y, 0 ≤ k y)
    (hk1 : ∫ y, k y ∂μ = 1) {V : Set G} {ε : ℝ}
    (hV : ∀ v ∈ V,
      ‖Lp.leftTranslation μ 1 ℝ v⁻¹ ((hkc.integrable_of_hasCompactSupport hks).toL1 k) -
        (hkc.integrable_of_hasCompactSupport hks).toL1 k‖ < ε)
    {E : Set G} (hEc : IsCompact E) {gap : ℝ} (hgap : 0 < gap) :
    ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ v ∈ V, ∀ x, |φ (v * x) - φ x| < ε) ∧
      ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤
        gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
  let hki := hkc.integrable_of_hasCompactSupport (μ := μ) hks
  let kL1 := hki.toL1 k
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  let eL1 : Lp ℝ 1 μ := indicatorConstLp 1 hEm hE_ne (1 : ℝ)
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℝ) (μ := μ) ENNReal.one_ne_top
  obtain ⟨uu, huu_mem, huu_dist⟩ :=
    Metric.mem_closure_iff.mp (hD.closure_eq ▸ mem_univ eL1) gap hgap
  obtain ⟨u₁, hu₁c, hu₁s, huu_ae⟩ := huu_mem
  let hu₁i := hu₁c.integrable_of_hasCompactSupport (μ := μ) hu₁s
  have huu_eq : uu = hu₁i.toL1 u₁ := Lp.ext (huu_ae.trans hu₁i.coeFn_toL1.symm)
  subst huu_eq
  let u₀ : G → ℝ := fun x ↦ min (max (u₁ x) 0) 1
  have hu₀c : Continuous u₀ := (hu₁c.max continuous_const).min continuous_const
  have hu₀s : HasCompactSupport u₀ :=
    HasCompactSupport.of_support_subset_isCompact hu₁s fun x hx ↦
      subset_tsupport _ (fun h0 ↦ hx (by simp [u₀, h0]))
  have hu₀_01 : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1 := fun x ↦
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  let hu₀i := hu₀c.integrable_of_hasCompactSupport (μ := μ) hu₀s
  have hu₀_dist : ‖hu₀i.toL1 u₀ - eL1‖ < gap := by
    refine lt_of_le_of_lt ?_ (by simpa [dist_comm, dist_eq_norm] using huu_dist)
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine integral_mono_ae (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm ?_
    filter_upwards [Lp.coeFn_sub (hu₀i.toL1 u₀) eL1, Lp.coeFn_sub eL1 (hu₁i.toL1 u₁),
      hu₀i.coeFn_toL1, hu₁i.coeFn_toL1,
      indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
    dsimp only [eL1]; rw [h5, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [u₀]
    by_cases hxE : x ∈ E
    · simp only [hxE, indicator_of_mem]
      rcases le_total (u₁ x) 0 with h0 | h0 <;> rcases le_total (u₁ x) 1 with h1' | h1'
      · rw [max_eq_right h0, min_eq_left zero_le_one, abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · exact False.elim (by linarith)
      · rw [max_eq_left h0, min_eq_left h1', abs_sub_comm]
      · rw [max_eq_left h0, min_eq_right h1', sub_self, abs_zero]; exact abs_nonneg _
    · rw [indicator_of_notMem hxE, sub_zero, zero_sub, abs_neg]
      rcases le_total (u₁ x) 0 with h0 | h0 <;> rcases le_total (u₁ x) 1 with h1' | h1'
      · rw [max_eq_right h0, min_eq_left zero_le_one, abs_zero]; exact abs_nonneg _
      · exact False.elim (by linarith)
      · rw [max_eq_left h0, min_eq_left h1', abs_of_nonneg h0]
      · rw [max_eq_left h0, min_eq_right h1', abs_one, abs_of_nonneg h0]; exact h1'
  let φ : G → ℝ := fun x ↦ ∫ y, k y * u₀ (y⁻¹ * x) ∂μ
  have hφc : Continuous φ := by
    refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hks ?_
      fun x y _ hy ↦ ?_
    · exact ((hkc.comp continuous_snd).mul
        (hu₀c.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (hks.mul hu₀s) fun x hx ↦ ?_
    by_contra hx_not; apply hx
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change k y * u₀ (y⁻¹ * x) = 0
    by_cases hy : y ∈ tsupport k
    · have hyx : y⁻¹ * x ∉ tsupport u₀ :=
        fun h ↦ hx_not (Set.mem_mul.mpr ⟨y, hy, y⁻¹ * x, h, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hφ_01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦ by
    have hi : Integrable (fun y ↦ k y * u₀ (y⁻¹ * x)) μ :=
      (hkc.mul (hu₀c.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hk0 y) (hu₀_01 _).1, ?_⟩
    calc ∫ y, k y * u₀ (y⁻¹ * x) ∂μ
        ≤ ∫ y, k y * 1 ∂μ := integral_mono_of_nonneg
          (.of_forall fun y ↦ mul_nonneg (hk0 y) (hu₀_01 _).1) (hki.mul_const 1)
          (.of_forall fun y ↦ mul_le_mul_of_nonneg_left (hu₀_01 _).2 (hk0 y))
      _ = 1 := by simp [hk1]
  have hφ_V : ∀ v ∈ V, ∀ x, |φ (v * x) - φ x| < ε := fun v hv x ↦ by
    have hshift : φ (v * x) = ∫ y, k (v * y) * u₀ (y⁻¹ * x) ∂μ := by
      dsimp only [φ]
      rw [← integral_mul_left_eq_self (fun y ↦ k y * u₀ (y⁻¹ * (v * x))) v]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [mul_assoc]
    have hi1 : Integrable (fun y ↦ k (v * y) * u₀ (y⁻¹ * x)) μ :=
      ((hkc.comp (continuous_const.mul continuous_id)).mul
        (hu₀c.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hks.smul v⁻¹) fun y hy ↦
          Set.mem_smul_set.mpr ⟨v * y, subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)),
            by simp⟩)
    have hi2 : Integrable (fun y ↦ k y * u₀ (y⁻¹ * x)) μ :=
      (hkc.mul (hu₀c.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hi_abs : Integrable (fun y ↦ |k (v * y) - k y|) μ :=
      (((hkc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hks.smul v⁻¹) fun y hy ↦
          Set.mem_smul_set.mpr
            ⟨v * y, subset_tsupport _ (by simpa using hy), by simp⟩)).sub hki).abs
    have hnorm_k : ∫ y, |k (v * y) - k y| ∂μ = ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.leftTranslation μ 1 ℝ v⁻¹ kL1) kL1,
        Lp.coeFn_leftTranslation (𝕜 := ℝ) v⁻¹ kL1,
        (measurePreserving_mul_left μ (v⁻¹)⁻¹).quasiMeasurePreserving.ae hki.coeFn_toL1,
        hki.coeFn_toL1] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, inv_inv, Real.norm_eq_abs]
    calc |φ (v * x) - φ x|
        = |∫ y, (k (v * y) - k y) * u₀ (y⁻¹ * x) ∂μ| := by
          rw [hshift, ← integral_sub hi1 hi2]; simp_rw [sub_mul]
      _ ≤ ∫ y, |k (v * y) - k y| ∂μ := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_abs
              (.of_forall fun y ↦ ?_))
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by rw [abs_of_nonneg (hu₀_01 _).1]; exact (hu₀_01 _).2)
      _ = ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := hnorm_k
      _ < ε := hV v hv
  have hφ_L1 : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤
      gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
    let hφi := hφc.integrable_of_hasCompactSupport (μ := μ) hφs
    have hconv_eq : hφi.toL1 φ = Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hu₀i.toL1 u₀) := by
      refine Lp.ext ?_
      have hcoe := Lp.convolutionL_toL1_ae_eq (μ := μ) hkc hks hu₀c hu₀s
      simp only [smul_eq_mul] at hcoe
      exact hφi.coeFn_toL1.trans hcoe.symm
    have hL1_eq : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ = ‖hφi.toL1 φ - eL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hφi.toL1 φ) eL1, hφi.coeFn_toL1,
        indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2]; dsimp only [eL1]; rw [h3, Real.norm_eq_abs]
    have hnorm_kL1 : ‖kL1‖ = 1 := by
      rw [L1.norm_eq_integral_of_nonneg]
      · exact (integral_congr_ae hki.coeFn_toL1).trans hk1
      · rw [← Lp.coeFn_nonneg kL1]
        filter_upwards [hki.coeFn_toL1] with y hy; exact hy ▸ hk0 y
    have hconv_eL1 : ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖ ≤
        (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
      have hsub_int : Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1 =
          ∫ y, k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1) ∂μ := by
        rw [Lp.convolutionL_apply]
        have hconv_coe : ∫ y, (kL1 : G → ℝ) y • Lp.leftTranslation μ 1 ℝ y eL1 ∂μ =
            ∫ y, k y • Lp.leftTranslation μ 1 ℝ y eL1 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hki.coeFn_toL1] with y hy; rw [hy]
        have heq_e : eL1 = ∫ y, k y • eL1 ∂μ := by rw [integral_smul_const, hk1, one_smul]
        rw [hconv_coe]; conv_lhs => rhs; rw [heq_e]
        rw [← integral_sub (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top hki eL1)
          (hki.smul_const eL1)]
        refine integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
      have h_symm_le : ∀ y : G, μ (symmDiff (y • E) E) ≤ 2 * μ E := fun y ↦ by
        have h_smul : μ (y • E) = μ E := by
          rw [show y • E = (fun x ↦ y⁻¹ * x) ⁻¹' E from by
            ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]
        calc μ (symmDiff (y • E) E) ≤ μ (y • E \ E) + μ (E \ y • E) := measure_union_le _ _
          _ ≤ μ (y • E) + μ E := add_le_add (measure_mono sdiff_subset) (measure_mono sdiff_subset)
          _ = 2 * μ E := by rw [h_smul, two_mul]
      have hlint_ne_top :
          ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≠ ⊤ := by
        have h1 : ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≤
            ∫⁻ y, ENNReal.ofReal (k y) * (2 * μ E) ∂μ := by
          refine lintegral_mono fun y ↦ ?_; gcongr; exact h_symm_le y
        have h2 : ∫⁻ y, ENNReal.ofReal (k y) * (2 * μ E) ∂μ = 2 * μ E := by
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by norm_num) hE_ne),
            ← ofReal_integral_eq_lintegral_ofReal hki (.of_forall hk0), hk1, ENNReal.ofReal_one,
            one_mul]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hE_ne) (h1.trans_eq h2)
      have hint_lhs : Integrable (fun y ↦ k y * (μ (symmDiff (y • E) E)).toReal) μ := by
        refine (hki.mul_const (2 * (μ E).toReal)).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact (hkc.mul (continuous_measure_symmDiff_left hEm hE_ne)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 y) ENNReal.toReal_nonneg)]
          refine mul_le_mul_of_nonneg_left ?_ (hk0 y)
          simpa [ENNReal.toReal_mul] using
            ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hE_ne) (h_symm_le y)
      have hnorm_int : ∫ y, k y * (μ (symmDiff (y • E) E)).toReal ∂μ ≤
          (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hlint_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint_lhs
            (.of_forall fun y ↦ mul_nonneg (hk0 y) ENNReal.toReal_nonneg)]
        refine lintegral_mono fun y ↦ ?_
        have h_smul_ne : μ (y • E) ≠ ⊤ := by
          rw [show y • E = (fun x ↦ y⁻¹ * x) ⁻¹' E from by
            ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]; exact hE_ne
        rw [ENNReal.ofReal_mul (hk0 y),
          ENNReal.ofReal_toReal (measure_symmDiff_ne_top h_smul_ne hE_ne)]
      calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖
          = ‖∫ y, k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1) ∂μ‖ := by rw [hsub_int]
        _ ≤ ∫ y, ‖k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = ∫ y, k y * (μ (symmDiff (y • E) E)).toReal ∂μ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 y)]
            dsimp only [eL1]; rw [toReal_symmDiff_left_eq_norm hEm hE_ne y]
        _ ≤ (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := hnorm_int
    rw [hL1_eq, hconv_eq]
    calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hu₀i.toL1 u₀) - eL1‖
        ≤ ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hu₀i.toL1 u₀ - eL1)‖ +
            ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖ := by
          simpa [map_sub] using norm_add_le
            (Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hu₀i.toL1 u₀ - eL1))
            (Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1)
      _ ≤ ‖kL1‖ * ‖hu₀i.toL1 u₀ - eL1‖ +
            (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal :=
          add_le_add (Lp.norm_convolutionL_apply_le _ _) hconv_eL1
      _ ≤ gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
          rw [hnorm_kL1, one_mul]; exact add_le_add hu₀_dist.le le_rfl
  exact ⟨φ, hφc, hφs, hφ_01, hφ_V, hφ_L1⟩

/-- Superlevel set `{x | b ≤ φ x}` and transition-band `(a, b)` measure bounds for an
$L^1$-approximation `φ` of the compact indicator `1_E`. -/
public theorem superlevel_pos_and_band_le {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {φ : G → ℝ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) {E : Set G} (hEc : IsCompact E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1)
    {η : ℝ} (hη : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤ η)
    (hη_small : η < (1 - b) * (μ E).toReal) :
    let F : Set G := {x | b ≤ φ x}
    IsCompact F ∧ 0 < μ F ∧ (μ E).toReal - η / (1 - b) ≤ (μ F).toReal ∧
      (μ {x | a < φ x ∧ φ x < b}).toReal ≤ η / min a (1 - b) := by
  intro F
  have hb0 : 0 < b := ha.trans hab
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
  have hm_pos : 0 < min a (1 - b) := lt_min ha h1b_pos
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hF_comp : IsCompact F :=
    hφs.isCompact.of_isClosed_subset (isClosed_le continuous_const hφc) fun x hx ↦ by
      by_contra hx_not
      linarith [image_eq_zero_of_notMem_tsupport hx_not, show b ≤ φ x from hx]
  have hFm : MeasurableSet F := hF_comp.isClosed.measurableSet
  have hF_ne : μ F ≠ ⊤ := hF_comp.measure_lt_top.ne
  have hint : Integrable (fun x ↦ |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x|) μ :=
    ((hφc.integrable_of_hasCompactSupport hφs).sub
      ((integrable_indicator_iff hEm).mpr (integrableOn_const hE_ne))).abs
  have hEF_ne : μ (E \ F) ≠ ⊤ := ne_top_of_le_ne_top hE_ne (measure_mono sdiff_subset)
  have hEF_le : (μ (E \ F)).toReal ≤ η / (1 - b) := by
    have hsub : (E \ F).indicator (fun _ ↦ (1 - b : ℝ)) ≤
        fun x ↦ |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| := fun x ↦ by
      dsimp only
      by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F
      · have hmem : x ∉ E \ F := fun h ↦ h.2 hxF
        rw [indicator_of_notMem hmem]; positivity
      · have hmem : x ∈ E \ F := ⟨hxE, hxF⟩
        rw [indicator_of_mem hmem, indicator_of_mem hxE]
        have h1 : φ x < b := lt_of_not_ge hxF
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hmem : x ∉ E \ F := fun h ↦ hxE h.1
        rw [indicator_of_notMem hmem]; positivity
      · have hmem : x ∉ E \ F := fun h ↦ hxE h.1
        rw [indicator_of_notMem hmem]; positivity
    have hle := integral_mono
      ((integrable_indicator_iff (hEm.diff hFm)).mpr (integrableOn_const (C := 1 - b) hEF_ne))
      hint hsub
    rw [integral_indicator (hEm.diff hFm), setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (le_div_iff₀ h1b_pos).mpr (hle.trans hη)
  have hE_le_F : (μ E).toReal - η / (1 - b) ≤ (μ F).toReal := by
    have h1 : (μ E).toReal ≤ (μ F).toReal + (μ (E \ F)).toReal := by
      rw [← ENNReal.toReal_add hF_ne hEF_ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF_ne, hEF_ne⟩)
        ((measure_mono fun x hx ↦ by by_cases hxf : x ∈ F <;> simp [hx, hxf]).trans
          (measure_union_le _ _))
    linarith
  have hF_pos : 0 < μ F := by
    have hη_div : η / (1 - b) < (μ E).toReal := (div_lt_iff₀' h1b_pos).mpr hη_small
    by_contra h0
    have h0' : μ F = 0 := le_antisymm (not_lt.mp h0) bot_le
    simp [h0'] at hE_le_F
    linarith
  let B : Set G := {x | a < φ x ∧ φ x < b}
  have hBm : MeasurableSet B :=
    (isOpen_lt continuous_const hφc).measurableSet.inter
      (isOpen_lt hφc continuous_const).measurableSet
  have hB_ne : μ B ≠ ⊤ := by
    have hsub : B ⊆ tsupport φ := fun x hx ↦ by
      by_contra hx_not; linarith [image_eq_zero_of_notMem_tsupport hx_not, hx.1]
    exact ne_top_of_le_ne_top hφs.isCompact.measure_lt_top.ne (measure_mono hsub)
  have hB_le : (μ B).toReal ≤ η / min a (1 - b) := by
    have hsub : B.indicator (fun _ ↦ min a (1 - b)) ≤
        fun x ↦ |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| := fun x ↦ by
      dsimp only
      by_cases hxB : x ∈ B <;> by_cases hxE : x ∈ E
      · rw [indicator_of_mem hxB, indicator_of_mem hxE]
        rw [abs_of_nonpos (by linarith [hxB.2])]
        exact (min_le_right a (1 - b)).trans (by linarith [hxB.2])
      · rw [indicator_of_mem hxB, indicator_of_notMem hxE, sub_zero]
        rw [abs_of_nonneg (by linarith [hxB.1])]
        exact (min_le_left a (1 - b)).trans hxB.1.le
      · rw [indicator_of_notMem hxB]; positivity
      · rw [indicator_of_notMem hxB]; positivity
    have hle := integral_mono
      ((integrable_indicator_iff hBm).mpr (integrableOn_const (C := min a (1 - b)) hB_ne))
      hint hsub
    rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (le_div_iff₀ hm_pos).mpr (hle.trans hη)
  exact ⟨hF_comp, hF_pos, hE_le_F, hB_le⟩

/-- Left-product Følner boundary bound for the superlevel set `F = {x | b ≤ φ x}` of a
`V`-oscillation-bounded function `φ ∈ C_c(G)`. -/
public theorem measure_leftProduct_symmDiff_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] {φ : G → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) {K V : Set G}
    (hKc : IsCompact K) (hKne : K.Nonempty) {S : Finset G} (hK_cov : K ⊆ ⋃ s ∈ S, (s * ·) '' V)
    {a b r : ℝ} (ha : 0 < a) (hab : a + r < b)
    (hV : ∀ v ∈ V, ∀ x, |φ (v⁻¹ * x) - φ x| ≤ r) :
    let F : Set G := {x | b ≤ φ x}
    (μ (symmDiff (K * F) F)).toReal ≤
      2 * ((μ {x | a < φ x ∧ φ x < b}).toReal +
        (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ) := by
  intro F
  obtain ⟨k₀, hk₀⟩ := hKne
  obtain ⟨_, _, v₀, hv₀, _⟩ := mem_iUnion₂.mp (hK_cov hk₀)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hV v₀ hv₀ 1)
  have hb0 : 0 < b := by linarith
  have hbar : 0 < b - a - r := by linarith
  have hF_comp : IsCompact F :=
    hφs.isCompact.of_isClosed_subset (isClosed_le continuous_const hφc) fun x hx ↦ by
      by_contra hx_not
      linarith [image_eq_zero_of_notMem_tsupport hx_not, show b ≤ φ x from hx]
  have hKF_ne : μ (K * F) ≠ ⊤ := (hKc.mul hF_comp).measure_lt_top.ne
  have hF_ne : μ F ≠ ⊤ := hF_comp.measure_lt_top.ne
  let B : Set G := {x | a < φ x ∧ φ x < b}
  have hB_ne : μ B ≠ ⊤ := ne_top_of_le_ne_top hφs.isCompact.measure_lt_top.ne
    (measure_mono fun x hx ↦ by
      by_contra hx_not; linarith [image_eq_zero_of_notMem_tsupport hx_not, hx.1])
  have hdiff_sub : (K * F) \ F ⊆ B ∪ ⋃ s ∈ S, {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|} := by
    intro x ⟨hxKF, hxF⟩
    rcases lt_or_ge a (φ x) with hgt | hle
    · exact Or.inl ⟨hgt, lt_of_not_ge (fun h ↦ hxF h)⟩
    · right
      obtain ⟨g, hgK, y, hyF, rfl⟩ := Set.mem_mul.mp hxKF
      obtain ⟨s, hsS, v, hvV, rfl⟩ := mem_iUnion₂.mp (hK_cov hgK)
      refine mem_iUnion₂.mpr ⟨s, hsS, ?_⟩
      change b - a - r ≤ |φ (s⁻¹ * (s * v * y)) - φ (s * v * y)|
      have h1 : φ (v⁻¹ * (s⁻¹ * (s * v * y))) = φ y := by simp [mul_assoc]
      have h2 := hV v hvV (s⁻¹ * (s * v * y))
      rw [h1] at h2
      have h3 : b ≤ φ y := hyF
      have h4 : b - r ≤ φ (s⁻¹ * (s * v * y)) := by linarith [(abs_le.mp h2).2]
      exact (by linarith : b - a - r ≤ φ (s⁻¹ * (s * v * y)) - φ (s * v * y)).trans (le_abs_self _)
  have hT_ne : ∀ s : G, μ {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|} ≠ ⊤ := fun s ↦ by
    have hsub : {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|} ⊆ s • tsupport φ ∪ tsupport φ :=
      fun x hx ↦ by
        by_contra hnot
        have h1 : s⁻¹ * x ∉ tsupport φ := fun h ↦
          hnot (Or.inl (Set.mem_smul_set.mpr ⟨s⁻¹ * x, h, by simp⟩))
        have h2 : x ∉ tsupport φ := fun h ↦ hnot (Or.inr h)
        have hx' : b - a - r ≤ |φ (s⁻¹ * x) - φ x| := hx
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero,
          abs_zero] at hx'
        linarith
    exact ne_top_of_le_ne_top ((hφs.smul s).union hφs).measure_lt_top.ne (measure_mono hsub)
  have hS_term : ∀ s : G, (μ {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|}).toReal ≤
      (b - a - r)⁻¹ * ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ := fun s ↦ by
    let T : Set G := {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|}
    have hTm : MeasurableSet T :=
      (isClosed_le continuous_const
        ((hφc.comp (continuous_const.mul continuous_id)).sub hφc).abs).measurableSet
    have hint : Integrable (fun x ↦ |φ (s⁻¹ * x) - φ x|) μ :=
      (((hφc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (hφs.comp_homeomorph (Homeomorph.mulLeft s⁻¹))).sub
        (hφc.integrable_of_hasCompactSupport hφs)).abs
    have hle := integral_mono
      ((integrable_indicator_iff hTm).mpr (integrableOn_const (C := b - a - r) (hT_ne s)))
      hint fun x ↦ by
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]; exact hx
        · rw [indicator_of_notMem hx]; positivity
    rw [integral_indicator hTm, setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (le_inv_mul_iff₀ hbar).mpr (by linarith)
  have hdiff_le : (μ ((K * F) \ F)).toReal ≤
      (μ B).toReal + (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ := by
    have h1 : μ ((K * F) \ F) ≤ μ B + ∑ s ∈ S, μ {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|} :=
      (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB_ne,
      ENNReal.sum_ne_top.mpr fun s _ ↦ hT_ne s⟩) h1
    rw [ENNReal.toReal_add hB_ne (ENNReal.sum_ne_top.mpr fun s _ ↦ hT_ne s),
      ENNReal.toReal_sum (fun s _ ↦ hT_ne s)] at h2
    calc (μ ((K * F) \ F)).toReal
        ≤ (μ B).toReal + ∑ s ∈ S, (μ {x | b - a - r ≤ |φ (s⁻¹ * x) - φ x|}).toReal := h2
      _ ≤ (μ B).toReal + ∑ s ∈ S, (b - a - r)⁻¹ * ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ hS_term s)
      _ = (μ B).toReal + (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ := by
          rw [Finset.mul_sum]
  have hsymm_sdiff : μ (F \ (K * F)) ≤ μ ((K * F) \ F) := by
    have hsub1 : F \ (K * F) ⊆ F \ (k₀ • F) :=
      Set.sdiff_subset_sdiff_right fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
        exact Set.mem_mul.mpr ⟨k₀, hk₀, y, hy, rfl⟩
    have h_eq : μ (F \ (k₀ • F)) = μ ((k₀ • F) \ F) := by
      have hmF : MeasurableSet F := hF_comp.isClosed.measurableSet
      have hmkF : MeasurableSet (k₀ • F) := (hF_comp.smul k₀).isClosed.measurableSet
      have hdisj1 : Disjoint (F \ (k₀ • F)) (F ∩ (k₀ • F)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hdisj2 : Disjoint ((k₀ • F) \ F) (F ∩ (k₀ • F)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
      have h1 : μ (F \ (k₀ • F)) + μ (F ∩ (k₀ • F)) = μ F := by
        rw [← measure_union hdisj1 (hmF.inter hmkF), sdiff_union_inter]
      have h2 : μ ((k₀ • F) \ F) + μ (F ∩ (k₀ • F)) = μ (k₀ • F) := by
        rw [← measure_union hdisj2 (hmF.inter hmkF)]
        congr 1; ext x; by_cases hx1 : x ∈ F <;> by_cases hx2 : x ∈ k₀ • F <;> simp [hx1, hx2]
      have h_smul : μ (k₀ • F) = μ F := by
        rw [show k₀ • F = (fun x ↦ k₀⁻¹ * x) ⁻¹' F from by
          ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]
      exact (ENNReal.add_left_inj (ne_top_of_le_ne_top hF_ne
        (measure_mono inter_subset_left))).mp (h1.trans (h_smul.symm.trans h2.symm))
    have hsub2 : (k₀ • F) \ F ⊆ (K * F) \ F :=
      Set.sdiff_subset_sdiff_left fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
        exact Set.mem_mul.mpr ⟨k₀, hk₀, y, hy, rfl⟩
    exact (measure_mono hsub1).trans (h_eq.le.trans (measure_mono hsub2))
  have hsymm_le : (μ (symmDiff (K * F) F)).toReal ≤ 2 * (μ ((K * F) \ F)).toReal := by
    have h1 : μ (symmDiff (K * F) F) ≤ 2 * μ ((K * F) \ F) := by
      calc μ (symmDiff (K * F) F) ≤ μ ((K * F) \ F) + μ (F \ (K * F)) := measure_union_le _ _
        _ ≤ μ ((K * F) \ F) + μ ((K * F) \ F) := add_le_add le_rfl hsymm_sdiff
        _ = 2 * μ ((K * F) \ F) := (two_mul _).symm
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hKF_ne (measure_mono sdiff_subset))) h1
  linarith

/-- Right-product Følner boundary bound for the superlevel set `F = {x | b ≤ φ x}` of a
`V`-right-oscillation-bounded function `φ ∈ C_c(G)` with respect to a right-invariant measure. -/
public theorem measure_rightProduct_symmDiff_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {φ : G → ℝ} (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) {K V : Set G} (hKc : IsCompact K) (hKne : K.Nonempty)
    {S : Finset G} (hK_cov : K ⊆ ⋃ s ∈ S, (· * s) '' V)
    {a b r : ℝ} (ha : 0 < a) (hab : a + r < b)
    (hV : ∀ v ∈ V, ∀ x, |φ (x * v⁻¹) - φ x| ≤ r) :
    let F : Set G := {x | b ≤ φ x}
    (μ (symmDiff (F * K) F)).toReal ≤
      2 * ((μ {x | a < φ x ∧ φ x < b}).toReal +
        (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ) := by
  intro F
  obtain ⟨k₀, hk₀⟩ := hKne
  obtain ⟨_, _, v₀, hv₀, _⟩ := mem_iUnion₂.mp (hK_cov hk₀)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hV v₀ hv₀ 1)
  have hb0 : 0 < b := by linarith
  have hbar : 0 < b - a - r := by linarith
  have hF_comp : IsCompact F :=
    hφs.isCompact.of_isClosed_subset (isClosed_le continuous_const hφc) fun x hx ↦ by
      by_contra hx_not
      linarith [image_eq_zero_of_notMem_tsupport hx_not, show b ≤ φ x from hx]
  have hFK_ne : μ (F * K) ≠ ⊤ := (hF_comp.mul hKc).measure_lt_top.ne
  have hF_ne : μ F ≠ ⊤ := hF_comp.measure_lt_top.ne
  let B : Set G := {x | a < φ x ∧ φ x < b}
  have hB_ne : μ B ≠ ⊤ := ne_top_of_le_ne_top hφs.isCompact.measure_lt_top.ne
    (measure_mono fun x hx ↦ by
      by_contra hx_not; linarith [image_eq_zero_of_notMem_tsupport hx_not, hx.1])
  have hdiff_sub : (F * K) \ F ⊆ B ∪ ⋃ s ∈ S, {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|} := by
    intro x ⟨hxFK, hxF⟩
    rcases lt_or_ge a (φ x) with hgt | hle
    · exact Or.inl ⟨hgt, lt_of_not_ge (fun h ↦ hxF h)⟩
    · right
      obtain ⟨y, hyF, g, hgK, rfl⟩ := Set.mem_mul.mp hxFK
      obtain ⟨s, hsS, v, hvV, rfl⟩ := mem_iUnion₂.mp (hK_cov hgK)
      refine mem_iUnion₂.mpr ⟨s, hsS, ?_⟩
      change b - a - r ≤ |φ (y * (v * s) * s⁻¹) - φ (y * (v * s))|
      have h1 : φ (y * (v * s) * s⁻¹ * v⁻¹) = φ y := by simp [mul_assoc]
      have h2 := hV v hvV (y * (v * s) * s⁻¹)
      rw [h1] at h2
      have h3 : b ≤ φ y := hyF
      have h4 : b - r ≤ φ (y * (v * s) * s⁻¹) := by linarith [(abs_le.mp h2).2]
      exact (by linarith :
        b - a - r ≤ φ (y * (v * s) * s⁻¹) - φ (y * (v * s))).trans (le_abs_self _)
  have hT_ne : ∀ s : G, μ {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|} ≠ ⊤ := fun s ↦ by
    have hsub : {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|} ⊆ (tsupport φ * {s}) ∪ tsupport φ :=
      fun x hx ↦ by
        by_contra hnot
        have h1 : x * s⁻¹ ∉ tsupport φ := fun h ↦
          hnot (Or.inl (Set.mem_mul.mpr ⟨x * s⁻¹, h, s, mem_singleton s, by simp⟩))
        have h2 : x ∉ tsupport φ := fun h ↦ hnot (Or.inr h)
        have hx' : b - a - r ≤ |φ (x * s⁻¹) - φ x| := hx
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero,
          abs_zero] at hx'
        linarith
    exact ne_top_of_le_ne_top ((hφs.mul isCompact_singleton).union hφs).measure_lt_top.ne
      (measure_mono hsub)
  have hS_term : ∀ s : G, (μ {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|}).toReal ≤
      (b - a - r)⁻¹ * ∫ x, |φ (x * s⁻¹) - φ x| ∂μ := fun s ↦ by
    let T : Set G := {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|}
    have hTm : MeasurableSet T :=
      (isClosed_le continuous_const
        ((hφc.comp (continuous_id.mul continuous_const)).sub hφc).abs).measurableSet
    have hint : Integrable (fun x ↦ |φ (x * s⁻¹) - φ x|) μ :=
      (((hφc.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
        (hφs.comp_homeomorph (Homeomorph.mulRight s⁻¹))).sub
        (hφc.integrable_of_hasCompactSupport hφs)).abs
    have hle := integral_mono
      ((integrable_indicator_iff hTm).mpr (integrableOn_const (C := b - a - r) (hT_ne s)))
      hint fun x ↦ by
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]; exact hx
        · rw [indicator_of_notMem hx]; positivity
    rw [integral_indicator hTm, setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (le_inv_mul_iff₀ hbar).mpr (by linarith)
  have hdiff_le : (μ ((F * K) \ F)).toReal ≤
      (μ B).toReal + (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ := by
    have h1 : μ ((F * K) \ F) ≤ μ B + ∑ s ∈ S, μ {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|} :=
      (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB_ne,
      ENNReal.sum_ne_top.mpr fun s _ ↦ hT_ne s⟩) h1
    rw [ENNReal.toReal_add hB_ne (ENNReal.sum_ne_top.mpr fun s _ ↦ hT_ne s),
      ENNReal.toReal_sum (fun s _ ↦ hT_ne s)] at h2
    calc (μ ((F * K) \ F)).toReal
        ≤ (μ B).toReal + ∑ s ∈ S, (μ {x | b - a - r ≤ |φ (x * s⁻¹) - φ x|}).toReal := h2
      _ ≤ (μ B).toReal + ∑ s ∈ S, (b - a - r)⁻¹ * ∫ x, |φ (x * s⁻¹) - φ x| ∂μ :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ hS_term s)
      _ = (μ B).toReal + (b - a - r)⁻¹ * ∑ s ∈ S, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ := by
          rw [Finset.mul_sum]
  have hsymm_sdiff : μ (F \ (F * K)) ≤ μ ((F * K) \ F) := by
    have hsub1 : F \ (F * K) ⊆ F \ (F * {k₀}) :=
      Set.sdiff_subset_sdiff_right fun x ⟨y, hy, _, hk, hyk⟩ ↦ by
        rw [mem_singleton_iff] at hk; rw [hk] at hyk; exact Set.mem_mul.mpr ⟨y, hy, k₀, hk₀, hyk⟩
    have h_eq : μ (F \ (F * {k₀})) = μ ((F * {k₀}) \ F) := by
      have hmF : MeasurableSet F := hF_comp.isClosed.measurableSet
      have hmFk₀ : MeasurableSet (F * {k₀}) :=
        (hF_comp.mul isCompact_singleton).isClosed.measurableSet
      have hdisj1 : Disjoint (F \ (F * {k₀})) (F ∩ (F * {k₀})) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hdisj2 : Disjoint ((F * {k₀}) \ F) (F ∩ (F * {k₀})) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
      have h1 : μ (F \ (F * {k₀})) + μ (F ∩ (F * {k₀})) = μ F := by
        rw [← measure_union hdisj1 (hmF.inter hmFk₀), sdiff_union_inter]
      have h2 : μ ((F * {k₀}) \ F) + μ (F ∩ (F * {k₀})) = μ (F * {k₀}) := by
        rw [← measure_union hdisj2 (hmF.inter hmFk₀)]
        congr 1; ext x; by_cases hx1 : x ∈ F <;> simp [hx1]
      have h_mul : μ (F * {k₀}) = μ F := by
        rw [show F * {k₀} = (fun x ↦ x * k₀⁻¹) ⁻¹' F from by ext x; simp,
          measure_preimage_mul_right]
      exact (ENNReal.add_left_inj (ne_top_of_le_ne_top hF_ne
        (measure_mono inter_subset_left))).mp (h1.trans (h_mul.symm.trans h2.symm))
    have hsub2 : (F * {k₀}) \ F ⊆ (F * K) \ F :=
      Set.sdiff_subset_sdiff_left fun x ⟨y, hy, _, hk, hyk⟩ ↦ by
        rw [mem_singleton_iff] at hk; rw [hk] at hyk; exact Set.mem_mul.mpr ⟨y, hy, k₀, hk₀, hyk⟩
    exact (measure_mono hsub1).trans (h_eq.le.trans (measure_mono hsub2))
  have hsymm_le : (μ (symmDiff (F * K) F)).toReal ≤ 2 * (μ ((F * K) \ F)).toReal := by
    have h1 : μ (symmDiff (F * K) F) ≤ 2 * μ ((F * K) \ F) := by
      calc μ (symmDiff (F * K) F) ≤ μ ((F * K) \ F) + μ (F \ (F * K)) := measure_union_le _ _
        _ ≤ μ ((F * K) \ F) + μ ((F * K) \ F) := add_le_add le_rfl hsymm_sdiff
        _ = 2 * μ ((F * K) \ F) := (two_mul _).symm
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top hFK_ne (measure_mono sdiff_subset))) h1
  linarith

end PaperLib.MeasureTheory
