module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic Periodicity, Scale-Separated Independence, and Kolmogorov–Smirnov Subadditivity

This module develops periodic dilation invariance on `[0, 1]` and `unitInterval`, exact
probabilistic independence between coarse-scale dyadic filtrations and fine-scale periodic
functions, mutual independence of dyadic-scale-separated random variable sequences, and
Kolmogorov–Smirnov convolution contractivity and subadditivity for sums of independent real random
variables.

## Main declarations

* `MeasureTheory.map_fract_mul_restrict_Ico`,
  `MeasureTheory.measurePreserving_fract_mul_restrict_Icc`,
  `MeasureTheory.map_mul_restrict_Icc_of_periodic_one`,
  `ProbabilityTheory.identDistrib_mul_restrict_Icc_of_periodic_one`,
  `MeasureTheory.integrableOn_mul_Icc_iff_of_periodic_one`,
  `MeasureTheory.setIntegral_mul_Icc_of_periodic_one`: integer dilation law and integral invariance
  for `1`-periodic functions on `(ℝ, volume.restrict (Set.Icc 0 1))`.
* `unitInterval.fractMul`, `unitInterval.map_fractMul_restrict_cellIdx`,
  `unitInterval.measurePreserving_fractMul`,
  `MeasureTheory.map_unitInterval_mul_of_periodic_one`,
  `ProbabilityTheory.identDistrib_unitInterval_mul_of_periodic_one`,
  `MeasureTheory.integrable_unitInterval_mul_iff_of_periodic_one`,
  `MeasureTheory.integral_unitInterval_mul_of_periodic_one`: sawtooth endomorphisms and `1`-periodic
  integer dilation invariance on `(unitInterval, volume)`.
* `ProbabilityTheory.indepFun_cellIdx_fractMul`,
  `ProbabilityTheory.indepFun_cellIdx_periodic`,
  `ProbabilityTheory.volume_inter_cellIdx_two_pow_periodic`,
  `ProbabilityTheory.indep_dyadicFiltration_two_pow_periodic`,
  `ProbabilityTheory.indep_dyadicFiltration_periodic_of_le`,
  `ProbabilityTheory.indepFun_of_measurable_dyadicFiltration_ae_periodic`,
  `ProbabilityTheory.indepFun_of_ae_dyadicFiltration_ae_periodic`: independence between
  equipartition / dyadic filtrations and periodic observables.
* `ProbabilityTheory.iIndepFun_of_dyadicFiltration_ae_periodic_of_lt`,
  `ProbabilityTheory.iIndepFun_nat_of_dyadicFiltration_ae_periodic`,
  `ProbabilityTheory.iIndepFun_fin_of_dyadicFiltration_ae_periodic`,
  `ProbabilityTheory.iIndepSet_of_dyadicFiltration_ae_periodic_of_lt`,
  `ProbabilityTheory.iIndepSet_nat_of_dyadicFiltration_ae_periodic`: mutual independence of
  dyadic-scale-separated sequences of random variables and events on `(unitInterval, volume)`.
* `ProbabilityTheory.cdf_conv`,
  `ProbabilityTheory.kolmogorovSmirnovDist_conv_right_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_conv_left_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_conv_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_div_const_eq`,
  `ProbabilityTheory.kolmogorovSmirnovDist_finsetSum_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_fin_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_range_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_finsetSum_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_fin_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_sum_range_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_div_sqrt_sum_fin_gaussianReal_le`: Kolmogorov–Smirnov
  convolution contractivity, subadditivity for independent sums, scale invariance, and
  variance-matched Gaussian sum bounds.
* `ProbabilityTheory.dyadicRademacher`, `ProbabilityTheory.dyadicRademacherWave`,
  `ProbabilityTheory.iIndepFun_dyadicRademacher`,
  `ProbabilityTheory.map_dyadicRademacher_eq_rademacherMeasure`,
  `ProbabilityTheory.integral_dyadicRademacher`,
  `ProbabilityTheory.variance_dyadicRademacher`,
  `ProbabilityTheory.not_indepFun_dyadicRademacher_overlap_witness`,
  `ProbabilityTheory.not_iIndepFun_dyadicRademacher_drop_step_witness`,
  `ProbabilityTheory.not_iIndepFun_dyadicRademacher_drop_intra_witness`: canonical dyadic Rademacher
  positive witness and hypothesis-sharpness counterexamples on `(unitInterval, volume)`.

## References

* Christoph Aistleitner, Lorenz Frühwirth, Joscha Prochno, *Diophantine conditions in the law of
  the iterated logarithm for lacunary systems*, arXiv:2310.20257 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology unitInterval

/-! ### Section 1: Integer Dilation Invariance of `1`-Periodic Functions on `[0, 1]` and `I` -/

namespace MeasureTheory

private lemma periodic_one_comp_fract {α : Type*} {g : ℝ → α} (hg : Function.Periodic g 1)
    (x : ℝ) : g (Int.fract x) = g x := by
  rw [← Int.self_sub_floor]
  simpa only [mul_one] using hg.sub_int_mul_eq (x := x) ⌊x⌋

private lemma preimage_fract_mul_inter_Ico {M a : ℕ} (hM : 0 < M) (s : Set ℝ) :
    ((fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) ⁻¹' s) ∩
        Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ)) =
      (fun x : ℝ ↦ (M : ℝ) * x - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro ⟨hxs, hlo, hhi⟩
    have ha_le : (a : ℝ) ≤ (M : ℝ) * x := (div_le_iff₀' hMR).mp hlo
    have ha_lt : (M : ℝ) * x < (a : ℝ) + 1 := (lt_div_iff₀' hMR).mp hhi
    have hfl : ⌊(M : ℝ) * x⌋ = (a : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast ha_le, by exact_mod_cast ha_lt⟩
    have hfr : Int.fract ((M : ℝ) * x) = (M : ℝ) * x - (a : ℝ) := by
      rw [← Int.self_sub_floor, hfl, Int.cast_natCast]
    exact ⟨hfr ▸ hxs, by linarith, by linarith⟩
  · rintro ⟨hxs, h0, h1⟩
    have ha_le : (a : ℝ) ≤ (M : ℝ) * x := by linarith
    have ha_lt : (M : ℝ) * x < (a : ℝ) + 1 := by linarith
    have hfl : ⌊(M : ℝ) * x⌋ = (a : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast ha_le, by exact_mod_cast ha_lt⟩
    have hfr : Int.fract ((M : ℝ) * x) = (M : ℝ) * x - (a : ℝ) := by
      rw [← Int.self_sub_floor, hfl, Int.cast_natCast]
    exact ⟨hfr.symm ▸ hxs, (div_le_iff₀' hMR).mpr ha_le, (lt_div_iff₀' hMR).mpr ha_lt⟩

/-- Restricting Lebesgue measure on `ℝ` to any `M`-equipartition cell `[a / M, (a + 1) / M)`
(`a < M`) and pushing forward along `x ↦ Int.fract (M * x)` yields `(M : ℝ≥0∞)⁻¹` times
`volume.restrict (Set.Icc 0 1)`. -/
theorem map_fract_mul_restrict_Ico {M a : ℕ} (ha : a < M) :
    Measure.map (fun x : ℝ ↦ Int.fract ((M : ℝ) * x))
        (volume.restrict (Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ)))) =
      (M : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hM : 0 < M := Nat.zero_lt_of_lt ha
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmeas_T : Measurable (fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_T hs, Measure.restrict_apply (hmeas_T hs), _root_.smul_apply,
    smul_eq_mul, Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc.symm,
    Measure.restrict_apply hs, preimage_fract_mul_inter_Ico hM s]
  have hcomp : (fun x : ℝ ↦ (M : ℝ) * x - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1) =
      ((M : ℝ) * ·) ⁻¹' ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)) := rfl
  have hm_meas : MeasurableSet ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)) :=
    (measurable_id.sub measurable_const) (hs.inter measurableSet_Ico)
  have hmul_vol : volume (((M : ℝ) * ·) ⁻¹' ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1))) =
      ENNReal.ofReal |(M : ℝ)⁻¹| *
        volume ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)) := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)))
      (Real.map_volume_mul_left hMR.ne')
    rw [Measure.map_apply (measurable_const_mul (M : ℝ)) hm_meas,
      _root_.smul_apply, smul_eq_mul] at hmap
    exact hmap
  have hsub_add : ((· - (a : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)) =
      ((· + (-(a : ℝ))) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1)) := by
    ext x; simp [sub_eq_add_neg]
  rw [hcomp, hmul_vol, hsub_add, measure_preimage_add_right]
  congr 1
  rw [abs_of_pos (inv_pos.mpr hMR), ENNReal.ofReal_inv_of_pos hMR, ENNReal.ofReal_natCast]

private lemma iUnion_Ico_div_eq_Ico {M : ℕ} (hM : 0 < M) :
    (⋃ a ∈ Finset.range M, Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ))) =
      Set.Ico (0 : ℝ) 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico]
  constructor
  · rintro ⟨a, ha, hlo, hhi⟩
    refine ⟨(div_nonneg (Nat.cast_nonneg a) hMR.le).trans hlo, hhi.trans_le ?_⟩
    rw [div_le_one hMR]
    exact_mod_cast Nat.succ_le_of_lt ha
  · rintro ⟨hx0, hx1⟩
    have hMx0 : 0 ≤ (M : ℝ) * x := mul_nonneg hMR.le hx0
    have hMxM : (M : ℝ) * x < (M : ℝ) := by nlinarith
    refine ⟨⌊(M : ℝ) * x⌋₊, (Nat.floor_lt hMx0).mpr hMxM, ?_, ?_⟩
    · rw [div_le_iff₀' hMR]; exact Nat.floor_le hMx0
    · rw [lt_div_iff₀' hMR]; exact Nat.lt_floor_add_one ((M : ℝ) * x)

private lemma pairwiseDisjoint_Ico_div (M : ℕ) :
    (↑(Finset.range M) : Set ℕ).PairwiseDisjoint
      (fun a : ℕ ↦ Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ))) := by
  intro a ha b hb hab
  rcases eq_or_ne M 0 with rfl | hM0
  · exact (Finset.notMem_empty a ha).elim
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hle : ((a : ℝ) + 1) / (M : ℝ) ≤ (b : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMR]; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxa.2, hxb.1]
  · exact hab rfl
  · have hle : ((b : ℝ) + 1) / (M : ℝ) ≤ (a : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMR]; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hxb.2, hxa.1]

/-- For every positive integer `M`, the fractional dilation `x ↦ Int.fract (M * x)` preserves
Lebesgue measure restricted to `[0, 1]`. -/
theorem measurePreserving_fract_mul_restrict_Icc {M : ℕ} (hM : 0 < M) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract ((M : ℝ) * x))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  measurable := measurable_fract.comp (measurable_const.mul measurable_id)
  map_eq := by
    have hmeas_T : Measurable (fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) :=
      measurable_fract.comp (measurable_const.mul measurable_id)
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hmeas_T hs]
    conv_lhs =>
      rw [Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc.symm,
        Measure.restrict_apply (hmeas_T hs), ← iUnion_Ico_div_eq_Ico hM, Set.inter_iUnion₂]
    have hdisj : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint
        (fun a : ℕ ↦ ((fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) ⁻¹' s) ∩
          Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ))) :=
      (pairwiseDisjoint_Ico_div M).mono fun _ ↦ Set.inter_subset_right
    rw [measure_biUnion_finset hdisj fun _ _ ↦ (hmeas_T hs).inter measurableSet_Ico]
    have hterm (a : ℕ) (ha : a ∈ Finset.range M) :
        volume (((fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) ⁻¹' s) ∩
            Set.Ico ((a : ℝ) / (M : ℝ)) (((a : ℝ) + 1) / (M : ℝ))) =
          (M : ℝ≥0∞)⁻¹ * (volume.restrict (Set.Icc (0 : ℝ) 1)) s := by
      have hmap := congrArg (fun μ : Measure ℝ ↦ μ s)
        (map_fract_mul_restrict_Ico (Finset.mem_range.mp ha))
      simpa only [Measure.map_apply hmeas_T hs, Measure.restrict_apply (hmeas_T hs),
        _root_.smul_apply, smul_eq_mul] using hmap
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M), one_mul]

/-- **Integer dilation law invariance on `[0, 1]`**: if `g : ℝ → α` is `1`-periodic and
a.e.-measurable with respect to `volume.restrict (Set.Icc 0 1)`, then `x ↦ g (M * x)` has the same
pushforward law under `volume.restrict (Set.Icc 0 1)` as `g` for every `0 < M`. -/
theorem map_mul_restrict_Icc_of_periodic_one {α : Type*} [MeasurableSpace α] {g : ℝ → α}
    (hg : AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) (hper : Function.Periodic g 1)
    {M : ℕ} (hM : 0 < M) :
    Measure.map (fun x : ℝ ↦ g ((M : ℝ) * x)) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      Measure.map g (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmp := measurePreserving_fract_mul_restrict_Icc hM
  have heq : (fun x : ℝ ↦ g ((M : ℝ) * x)) = g ∘ fun x : ℝ ↦ Int.fract ((M : ℝ) * x) :=
    funext fun x ↦ (periodic_one_comp_fract hper ((M : ℝ) * x)).symm
  have hg' : AEMeasurable g
      (Measure.map (fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    hmp.map_eq.symm ▸ hg
  rw [heq, ← hg'.map_map_of_aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]

/-- Integrability of `x ↦ f (M * x)` on `Set.Icc (0 : ℝ) 1` is equivalent to integrability of `f`
on `Set.Icc (0 : ℝ) 1` for every `1`-periodic `f : ℝ → E` and `0 < M`. -/
theorem integrableOn_mul_Icc_iff_of_periodic_one {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hper : Function.Periodic f 1) {M : ℕ} (hM : 0 < M) :
    IntegrableOn (fun x : ℝ ↦ f ((M : ℝ) * x)) (Set.Icc (0 : ℝ) 1) volume ↔
      IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := by
  have hmp := measurePreserving_fract_mul_restrict_Icc hM
  have heq : (fun x : ℝ ↦ f ((M : ℝ) * x)) = f ∘ fun x : ℝ ↦ Int.fract ((M : ℝ) * x) :=
    funext fun x ↦ (periodic_one_comp_fract hper ((M : ℝ) * x)).symm
  refine ⟨fun h ↦ ?_, fun hf ↦ heq ▸ hmp.integrable_comp_of_integrable hf⟩
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsub : Set.Ico (0 : ℝ) (1 / (M : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.le.trans ((div_le_one hMR).mpr (by exact_mod_cast hM))⟩
  have h_ico : IntegrableOn (fun x : ℝ ↦ f ((M : ℝ) * x)) (Set.Ico (0 : ℝ) (1 / (M : ℝ))) volume :=
    h.mono_set hsub
  rw [← integrable_indicator_iff measurableSet_Ico] at h_ico
  have hind_eq : (Set.Ico (0 : ℝ) (1 / (M : ℝ))).indicator (fun x : ℝ ↦ f ((M : ℝ) * x)) =
      fun x : ℝ ↦ ((Set.Ico (0 : ℝ) 1).indicator f) ((M : ℝ) * x) := by
    funext x
    have hmem : x ∈ Set.Ico (0 : ℝ) (1 / (M : ℝ)) ↔ (M : ℝ) * x ∈ Set.Ico (0 : ℝ) 1 := by
      simp only [Set.mem_Ico, lt_div_iff₀' hMR, mul_nonneg_iff_of_pos_left hMR]
    by_cases hx : x ∈ Set.Ico (0 : ℝ) (1 / (M : ℝ))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [hind_eq, integrable_comp_mul_left_iff _ hMR.ne',
    integrable_indicator_iff measurableSet_Ico] at h_ico
  rwa [IntegrableOn, Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc.symm]

/-- **Integer dilation integral invariance on `[0, 1]`**: for any `1`-periodic integrable function
`f : ℝ → E` on `Set.Icc (0 : ℝ) 1` and any `0 < M`,
`∫ x in Set.Icc 0 1, f (M * x) = ∫ x in Set.Icc 0 1, f x`. -/
theorem setIntegral_mul_Icc_of_periodic_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (hper : Function.Periodic f 1)
    {M : ℕ} (hM : 0 < M) :
    ∫ x in Set.Icc (0 : ℝ) 1, f ((M : ℝ) * x) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  have hmp := measurePreserving_fract_mul_restrict_Icc hM
  have heq : (fun x : ℝ ↦ f ((M : ℝ) * x)) = f ∘ fun x : ℝ ↦ Int.fract ((M : ℝ) * x) :=
    funext fun x ↦ (periodic_one_comp_fract hper ((M : ℝ) * x)).symm
  have hf_aesm : AEStronglyMeasurable f
      (Measure.map (fun x : ℝ ↦ Int.fract ((M : ℝ) * x)) (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [heq, Function.comp_def, ← integral_map hmp.measurable.aemeasurable hf_aesm, hmp.map_eq]

end MeasureTheory

namespace ProbabilityTheory

/-- `IdentDistrib` form of `1`-periodic integer dilation invariance on
`(ℝ, volume.restrict (Set.Icc 0 1))`. -/
theorem identDistrib_mul_restrict_Icc_of_periodic_one {α : Type*} [MeasurableSpace α] {g : ℝ → α}
    (hg : AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) (hper : Function.Periodic g 1)
    {M : ℕ} (hM : 0 < M) :
    IdentDistrib (fun x : ℝ ↦ g ((M : ℝ) * x)) g
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  aemeasurable_fst := by
    have hmp := measurePreserving_fract_mul_restrict_Icc hM
    have heq : (fun x : ℝ ↦ g ((M : ℝ) * x)) = g ∘ fun x : ℝ ↦ Int.fract ((M : ℝ) * x) :=
      funext fun x ↦ (MeasureTheory.periodic_one_comp_fract hper ((M : ℝ) * x)).symm
    exact heq ▸ hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  aemeasurable_snd := hg
  map_eq := map_mul_restrict_Icc_of_periodic_one hg hper hM

end ProbabilityTheory

namespace unitInterval

/-- The `m`-fold fractional-part (sawtooth) endomorphism `x ↦ Int.fract (m * x)` of the unit
interval `I`. -/
def fractMul (m : ℕ) (x : I) : I :=
  ⟨Int.fract ((m : ℝ) * (x : ℝ)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- Function-level unfolding equation for `unitInterval.fractMul`. -/
lemma fractMul_def (m : ℕ) :
    fractMul m = fun x : I ↦
      ⟨Int.fract ((m : ℝ) * (x : ℝ)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ := by
  rfl

/-- Coercion of `unitInterval.fractMul m x` to `ℝ`. -/
@[simp, grind =]
lemma coe_fractMul (m : ℕ) (x : I) : ((fractMul m x : I) : ℝ) = Int.fract ((m : ℝ) * (x : ℝ)) := by
  rfl

/-- Zero-multiplier evaluation for `unitInterval.fractMul`. -/
@[simp, grind =]
lemma fractMul_zero_left (x : I) : fractMul 0 x = 0 :=
  Subtype.ext (by simp)

/-- Left-endpoint evaluation for `unitInterval.fractMul`. -/
@[simp, grind =]
lemma fractMul_zero_right (m : ℕ) : fractMul m 0 = 0 :=
  Subtype.ext (by simp)

/-- Right-endpoint evaluation for `unitInterval.fractMul`. -/
@[simp, grind =]
lemma fractMul_one_right (m : ℕ) : fractMul m 1 = 0 :=
  Subtype.ext (by simp)

/-- `unitInterval.fractMul m` is Borel measurable for every `m : ℕ`. -/
@[fun_prop]
theorem measurable_fractMul (m : ℕ) : Measurable (fractMul m) :=
  Measurable.subtype_mk (measurable_fract.comp (measurable_const.mul measurable_subtypeVal))

private lemma cellIdx_eq_and_ne_one_iff {m j : ℕ} (hj : j < m) (x : I) :
    (TauCeti.unitInterval.cellIdx m x = j ∧ x ≠ 1) ↔
      (j : ℝ) / (m : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < ((j : ℝ) + 1) / (m : ℝ) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hj
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hj1 : j + 1 < m
  · rw [TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hj1]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hx1 ↦ ?_⟩⟩
    have hlt1 : ((j : ℝ) + 1) / (m : ℝ) < 1 :=
      (div_lt_one hmR).mpr (by exact_mod_cast hj1)
    have hx_val : (x : ℝ) = 1 := congrArg Subtype.val hx1
    linarith [h.2]
  · have hjm : j = m - 1 := by omega
    subst hjm
    rw [TauCeti.unitInterval.cellIdx_eq_sub_one_iff x]
    have htop : (((m - 1 : ℕ) : ℝ) + 1) / (m : ℝ) = 1 := by
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
      rw [hcast, div_self hmR.ne']
    rw [htop]
    refine ⟨fun ⟨hlo, hne⟩ ↦ ⟨hlo, lt_of_le_of_ne x.property.2 (fun h ↦ hne (Subtype.ext h))⟩,
      fun ⟨hlo, hlt⟩ ↦ ⟨hlo, fun h ↦ hlt.ne (congrArg Subtype.val h)⟩⟩

/-- Restricting `volume` on `unitInterval` to a single `m`-equipartition cell
`TauCeti.unitInterval.cellIdx m ⁻¹' {j}` (`j < m`) and pushing forward along `fractMul m` yields
`(m : ℝ≥0∞)⁻¹ • volume`. -/
theorem map_fractMul_restrict_cellIdx {m j : ℕ} (hj : j < m) :
    Measure.map (fractMul m) (volume.restrict (TauCeti.unitInterval.cellIdx m ⁻¹' {j})) =
      (m : ℝ≥0∞)⁻¹ • (volume : Measure I) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hj
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmeas_F : Measurable (fractMul m) := measurable_fractMul m
  have hmeas_T : Measurable (fun r : ℝ ↦ Int.fract ((m : ℝ) * r)) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_F hs,
    Measure.restrict_apply (hmeas_F hs), _root_.smul_apply, smul_eq_mul]
  have hdiff : volume (fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) =
      volume ((fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) \ {(1 : I)}) :=
    (measure_sdiff_null (measure_singleton (1 : I))).symm
  rw [hdiff, unitInterval.volume_apply]
  have himg : Subtype.val ''
        ((fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) \ {(1 : I)}) =
      ((fun r : ℝ ↦ Int.fract ((m : ℝ) * r)) ⁻¹' (Subtype.val '' s)) ∩
        Set.Ico ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ)) := by
    ext r
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_Ico]
    constructor
    · rintro ⟨x, ⟨⟨hxs, hxj⟩, hx1⟩, rfl⟩
      have hbounds := (cellIdx_eq_and_ne_one_iff hj x).mp ⟨hxj, hx1⟩
      exact ⟨⟨fractMul m x, hxs, rfl⟩, hbounds⟩
    · rintro ⟨⟨y, hys, hy_eq⟩, hlo, hhi⟩
      have hr0 : 0 ≤ r := (div_nonneg (Nat.cast_nonneg j) hmR.le).trans hlo
      have hr1 : r ≤ 1 := hhi.le.trans ((div_le_one hmR).mpr (by exact_mod_cast hj))
      let x : I := ⟨r, ⟨hr0, hr1⟩⟩
      have hx_cell := (cellIdx_eq_and_ne_one_iff hj x).mpr ⟨hlo, hhi⟩
      have hfx : fractMul m x = y := Subtype.ext hy_eq.symm
      exact ⟨x, ⟨⟨hfx ▸ hys, hx_cell.1⟩, hx_cell.2⟩, rfl⟩
  have hs_img : MeasurableSet (Subtype.val '' s) :=
    measurableEmbedding_subtypeVal.measurableSet_image' hs
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Subtype.val '' s))
    (MeasureTheory.map_fract_mul_restrict_Ico hj)
  simp only [Measure.map_apply hmeas_T hs_img, Measure.restrict_apply (hmeas_T hs_img),
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs_img] at hmap
  have hinter : Subtype.val '' s ∩ Set.Icc (0 : ℝ) 1 = Subtype.val '' s :=
    Set.inter_eq_left.mpr (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  rw [himg, hmap, hinter, ← unitInterval.volume_apply]

/-- For every `0 < m`, `unitInterval.fractMul m` preserves `volume` on `unitInterval`. -/
theorem measurePreserving_fractMul {m : ℕ} (hm : 0 < m) :
    MeasurePreserving (fractMul m) volume volume where
  measurable := measurable_fractMul m
  map_eq := by
    have hmeas_F : Measurable (fractMul m) := measurable_fractMul m
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hmeas_F hs]
    have huniv : (fractMul m ⁻¹' s) =
        ⋃ j ∈ Finset.range m, fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j} := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun hx ↦ ⟨TauCeti.unitInterval.cellIdx m x,
        TauCeti.unitInterval.cellIdx_lt hm x, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint
        (fun j : ℕ ↦ fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      exact hij (hxi.2.symm.trans hxj.2)
    rw [huniv, measure_biUnion_finset hdisj fun j _ ↦
      (hmeas_F hs).inter (TauCeti.unitInterval.measurableSet_preimage_cellIdx m j)]
    have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
        volume (fractMul m ⁻¹' s ∩ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) =
          (m : ℝ≥0∞)⁻¹ * volume s := by
      have hmap := congrArg (fun μ : Measure I ↦ μ s)
        (map_fractMul_restrict_cellIdx (Finset.mem_range.mp hj))
      simpa only [Measure.map_apply hmeas_F hs, Measure.restrict_apply (hmeas_F hs),
        _root_.smul_apply, smul_eq_mul] using hmap
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m), one_mul]

end unitInterval

namespace MeasureTheory

/-- **Integer dilation law invariance on `unitInterval`**: if `g : ℝ → α` is `1`-periodic and
`x ↦ g (x : ℝ)` is `volume`-a.e. measurable on `unitInterval`, then `x ↦ g (M * x)` has the same
law on `(unitInterval, volume)` as `x ↦ g x` for every `0 < M`. -/
theorem map_unitInterval_mul_of_periodic_one {α : Type*} [MeasurableSpace α] {g : ℝ → α}
    (hg : AEMeasurable (fun x : I ↦ g (x : ℝ)) volume) (hper : Function.Periodic g 1)
    {M : ℕ} (hM : 0 < M) :
    Measure.map (fun x : I ↦ g ((M : ℝ) * (x : ℝ))) volume =
      Measure.map (fun x : I ↦ g (x : ℝ)) volume := by
  have hmp := unitInterval.measurePreserving_fractMul hM
  have heq : (fun x : I ↦ g ((M : ℝ) * (x : ℝ))) =
      (fun y : I ↦ g (y : ℝ)) ∘ unitInterval.fractMul M :=
    funext fun x ↦ (periodic_one_comp_fract hper ((M : ℝ) * (x : ℝ))).symm
  have hg' : AEMeasurable (fun y : I ↦ g (y : ℝ)) (Measure.map (unitInterval.fractMul M) volume) :=
    hmp.map_eq.symm ▸ hg
  rw [heq, ← hg'.map_map_of_aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]

/-- Integrability of `x ↦ f (M * x)` on `(unitInterval, volume)` is equivalent to integrability of
`x ↦ f x` for every `1`-periodic `f : ℝ → E` and `0 < M`. -/
theorem integrable_unitInterval_mul_iff_of_periodic_one {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hper : Function.Periodic f 1) {M : ℕ} (hM : 0 < M) :
    Integrable (fun x : I ↦ f ((M : ℝ) * (x : ℝ))) volume ↔
      Integrable (fun x : I ↦ f (x : ℝ)) volume := by
  have h1 := unitInterval.measurePreserving_subtypeVal.integrable_comp_emb
    unitInterval.measurableEmbedding_subtypeVal (g := fun r : ℝ ↦ f ((M : ℝ) * r))
  have h2 := unitInterval.measurePreserving_subtypeVal.integrable_comp_emb
    unitInterval.measurableEmbedding_subtypeVal (g := f)
  exact h1.trans ((integrableOn_mul_Icc_iff_of_periodic_one hper hM).trans h2.symm)

/-- **Integer dilation integral invariance on `unitInterval`**: for any `1`-periodic `f : ℝ → E`
with `x ↦ f x` integrable on `(unitInterval, volume)` and any `0 < M`,
`∫ x : I, f (M * x) = ∫ x : I, f x`. -/
theorem integral_unitInterval_mul_of_periodic_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable (fun x : I ↦ f (x : ℝ)) volume)
    (hper : Function.Periodic f 1) {M : ℕ} (hM : 0 < M) :
    ∫ x : I, f ((M : ℝ) * (x : ℝ)) = ∫ x : I, f (x : ℝ) := by
  have hmp := unitInterval.measurePreserving_fractMul hM
  have heq : (fun x : I ↦ f ((M : ℝ) * (x : ℝ))) =
      (fun y : I ↦ f (y : ℝ)) ∘ unitInterval.fractMul M :=
    funext fun x ↦ (periodic_one_comp_fract hper ((M : ℝ) * (x : ℝ))).symm
  have hf_aesm : AEStronglyMeasurable (fun y : I ↦ f (y : ℝ))
      (Measure.map (unitInterval.fractMul M) volume) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [heq, Function.comp_def, ← integral_map hmp.measurable.aemeasurable hf_aesm, hmp.map_eq]

end MeasureTheory

namespace ProbabilityTheory

/-- `IdentDistrib` form of `1`-periodic integer dilation invariance on `(unitInterval, volume)`. -/
theorem identDistrib_unitInterval_mul_of_periodic_one {α : Type*} [MeasurableSpace α] {g : ℝ → α}
    (hg : AEMeasurable (fun x : I ↦ g (x : ℝ)) volume) (hper : Function.Periodic g 1)
    {M : ℕ} (hM : 0 < M) :
    IdentDistrib (fun x : I ↦ g ((M : ℝ) * (x : ℝ))) (fun x : I ↦ g (x : ℝ)) volume volume where
  aemeasurable_fst := by
    have hmp := unitInterval.measurePreserving_fractMul hM
    have heq : (fun x : I ↦ g ((M : ℝ) * (x : ℝ))) =
        (fun y : I ↦ g (y : ℝ)) ∘ unitInterval.fractMul M :=
      funext fun x ↦ (MeasureTheory.periodic_one_comp_fract hper ((M : ℝ) * (x : ℝ))).symm
    exact heq ▸ hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  aemeasurable_snd := hg
  map_eq := map_unitInterval_mul_of_periodic_one hg hper hM

/-! ### Section 2: Independence of Periodic Observables from `cellIdx` and `dyadicFiltration` -/

/-- For every `0 < m`, the `m`-equipartition cell index `TauCeti.unitInterval.cellIdx m` and the
fractional dilation `unitInterval.fractMul m` are independent on `(unitInterval, volume)`. -/
theorem indepFun_cellIdx_fractMul {m : ℕ} (hm : 0 < m) :
    IndepFun (TauCeti.unitInterval.cellIdx m) (unitInterval.fractMul m) (volume : Measure I) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ hB
  classical
  let F : Finset ℕ := (Finset.range m).filter (· ∈ A)
  have hpreA : TauCeti.unitInterval.cellIdx m ⁻¹' A =
      ⋃ j ∈ F, TauCeti.unitInterval.cellIdx m ⁻¹' {j} := by
    ext x
    simp only [F, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨TauCeti.unitInterval.cellIdx m x,
      ⟨TauCeti.unitInterval.cellIdx_lt hm x, hx⟩, rfl⟩, fun ⟨_, ⟨_, hjA⟩, hxj⟩ ↦ hxj ▸ hjA⟩
  have hdisjA : (↑F : Set ℕ).PairwiseDisjoint
      (fun j : ℕ ↦ TauCeti.unitInterval.cellIdx m ⁻¹' {j}) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hdisjAB : (↑F : Set ℕ).PairwiseDisjoint
      (fun j : ℕ ↦ TauCeti.unitInterval.cellIdx m ⁻¹' {j} ∩ unitInterval.fractMul m ⁻¹' B) :=
    hdisjA.mono fun _ ↦ Set.inter_subset_left
  have hmeas_F : Measurable (unitInterval.fractMul m) := unitInterval.measurable_fractMul m
  have hcell_inter (j : ℕ) (hj : j ∈ F) :
      volume (TauCeti.unitInterval.cellIdx m ⁻¹' {j} ∩ unitInterval.fractMul m ⁻¹' B) =
        volume (TauCeti.unitInterval.cellIdx m ⁻¹' {j}) *
          volume (unitInterval.fractMul m ⁻¹' B) := by
    have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hmap := congrArg (fun μ : Measure I ↦ μ B)
      (unitInterval.map_fractMul_restrict_cellIdx hj_lt)
    simp only [Measure.map_apply hmeas_F hB, Measure.restrict_apply (hmeas_F hB),
      _root_.smul_apply, smul_eq_mul] at hmap
    rw [Set.inter_comm, hmap, TauCeti.unitInterval.volume_preimage_cellIdx hj_lt,
      (unitInterval.measurePreserving_fractMul hm).measure_preimage hB.nullMeasurableSet]
  rw [hpreA, Set.iUnion₂_inter,
    measure_biUnion_finset hdisjAB fun j _ ↦
      (TauCeti.unitInterval.measurableSet_preimage_cellIdx m j).inter (hmeas_F hB),
    measure_biUnion_finset hdisjA fun j _ ↦
      TauCeti.unitInterval.measurableSet_preimage_cellIdx m j,
    Finset.sum_congr rfl hcell_inter, ← Finset.sum_mul]

/-- Any Borel-measurable `(m : ℝ)⁻¹`-periodic function `f : ℝ → α` (`0 < m`) is independent of
`TauCeti.unitInterval.cellIdx m` on `(unitInterval, volume)`. -/
theorem indepFun_cellIdx_periodic {α : Type*} [MeasurableSpace α] {m : ℕ} (hm : 0 < m)
    {f : ℝ → α} (hf : Measurable f) (hper : Function.Periodic f ((m : ℝ)⁻¹)) :
    IndepFun (TauCeti.unitInterval.cellIdx m) (fun x : I ↦ f (x : ℝ)) volume := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let g : I → α := fun u ↦ f ((u : ℝ) / (m : ℝ))
  have hg_meas : Measurable g := hf.comp (measurable_subtypeVal.div_const (m : ℝ))
  have heq : (fun x : I ↦ f (x : ℝ)) = g ∘ unitInterval.fractMul m := by
    funext x
    dsimp only [g, Function.comp_apply]
    rw [unitInterval.coe_fractMul, ← Int.self_sub_floor, sub_div, mul_div_cancel_left₀ (x : ℝ) hmR,
      div_eq_mul_inv]
    exact (hper.sub_int_mul_eq (x := (x : ℝ)) ⌊(m : ℝ) * (x : ℝ)⌋).symm
  rw [heq]
  exact (indepFun_cellIdx_fractMul hm).comp measurable_id hg_meas

/-- Exact cell-factorization identity for `(2 ^ p : ℝ)⁻¹`-periodic measurable functions against
every dyadic cell `TauCeti.unitInterval.cellIdx (2 ^ p) ⁻¹' {j}` on `(unitInterval, volume)`. -/
theorem volume_inter_cellIdx_two_pow_periodic {α : Type*} [MeasurableSpace α] (p j : ℕ)
    {f : ℝ → α} (hf : Measurable f) (hper : Function.Periodic f ((2 ^ p : ℝ)⁻¹))
    {B : Set α} (hB : MeasurableSet B) :
    volume ((TauCeti.unitInterval.cellIdx (2 ^ p) ⁻¹' {j}) ∩
        (fun x : I ↦ f (x : ℝ)) ⁻¹' B) =
      volume (TauCeti.unitInterval.cellIdx (2 ^ p) ⁻¹' {j}) *
        volume ((fun x : I ↦ f (x : ℝ)) ⁻¹' B) := by
  have hper' : Function.Periodic f (((2 ^ p : ℕ) : ℝ)⁻¹) := by simpa using hper
  exact (indepFun_cellIdx_periodic (Nat.two_pow_pos p) hf hper').measure_inter_preimage_eq_mul
    {j} B trivial hB

/-- **Dyadic filtration vs. fine-periodic independence**: the sub-σ-algebra
`TauCeti.unitInterval.dyadicFiltration (2 ^ p)` is independent of any measurable
`(2 ^ p : ℝ)⁻¹`-periodic observable `x ↦ f (x : ℝ)` on `(unitInterval, volume)`. -/
theorem indep_dyadicFiltration_two_pow_periodic {α : Type*} [mα : MeasurableSpace α] (p : ℕ)
    {f : ℝ → α} (hf : Measurable f) (hper : Function.Periodic f ((2 ^ p : ℝ)⁻¹)) :
    Indep (TauCeti.unitInterval.dyadicFiltration (2 ^ p))
      (MeasurableSpace.comap (fun x : I ↦ f (x : ℝ)) mα) (volume : Measure I) := by
  rw [TauCeti.unitInterval.dyadicFiltration_two_pow_eq_comap p]
  have hper' : Function.Periodic f (((2 ^ p : ℕ) : ℝ)⁻¹) := by simpa using hper
  exact (IndepFun_iff_Indep _ _ _).mp
    (indepFun_cellIdx_periodic (Nat.two_pow_pos p) hf hper')

/-- Monotonicity corollary: for any `N ≤ 2 ^ p`, `TauCeti.unitInterval.dyadicFiltration N` is
independent of any measurable `(2 ^ p : ℝ)⁻¹`-periodic observable on `(unitInterval, volume)`. -/
theorem indep_dyadicFiltration_periodic_of_le {α : Type*} [mα : MeasurableSpace α] {N p : ℕ}
    (hN : N ≤ 2 ^ p) {f : ℝ → α} (hf : Measurable f)
    (hper : Function.Periodic f ((2 ^ p : ℝ)⁻¹)) :
    Indep (TauCeti.unitInterval.dyadicFiltration N)
      (MeasurableSpace.comap (fun x : I ↦ f (x : ℝ)) mα) (volume : Measure I) :=
  indep_of_indep_of_le_left (indep_dyadicFiltration_two_pow_periodic p hf hper)
    (TauCeti.unitInterval.dyadicFiltration.mono hN)

/-- **`=ᵐ[volume]` independence transfer** (measurable coarse observable): if `X : I → β` is
measurable with respect to `TauCeti.unitInterval.dyadicFiltration (2 ^ p)` and `Y : I → α` agrees
`volume`-a.e. with `x ↦ f (x : ℝ)` for a measurable `(2 ^ p : ℝ)⁻¹`-periodic `f : ℝ → α`, then
`IndepFun X Y volume`. -/
theorem indepFun_of_measurable_dyadicFiltration_ae_periodic {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {p : ℕ} {X : I → β} {Y : I → α} {f : ℝ → α}
    (hX : Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ p)] X)
    (hf : Measurable f) (hper : Function.Periodic f ((2 ^ p : ℝ)⁻¹))
    (hY : Y =ᵐ[volume] fun x : I ↦ f (x : ℝ)) :
    IndepFun X Y (volume : Measure I) := by
  have hind : IndepFun X (fun x : I ↦ f (x : ℝ)) (volume : Measure I) :=
    (IndepFun_iff_Indep _ _ _).mpr <|
      indep_of_indep_of_le_left (indep_dyadicFiltration_two_pow_periodic p hf hper) hX.comap_le
  exact hind.congr Filter.EventuallyEq.rfl hY.symm

/-- Two-sided `=ᵐ[volume]` independence transfer: if `X =ᵐ[volume] X'` for a
`dyadicFiltration (2 ^ p)`-measurable `X'` and `Y =ᵐ[volume] fun x : I ↦ f (x : ℝ)` for a
measurable `(2 ^ p : ℝ)⁻¹`-periodic `f`, then `IndepFun X Y volume`. -/
theorem indepFun_of_ae_dyadicFiltration_ae_periodic {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {p : ℕ} {X X' : I → β} {Y : I → α} {f : ℝ → α}
    (hX' : Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ p)] X')
    (hX : X =ᵐ[volume] X') (hf : Measurable f) (hper : Function.Periodic f ((2 ^ p : ℝ)⁻¹))
    (hY : Y =ᵐ[volume] fun x : I ↦ f (x : ℝ)) :
    IndepFun X Y (volume : Measure I) :=
  (indepFun_of_measurable_dyadicFiltration_ae_periodic hX' hf hper hY).congr
    hX.symm Filter.EventuallyEq.rfl

/-! ### Section 3: Mutual Independence of Dyadic-Scale-Separated Sequences -/

/-- **Mutual independence of dyadic-scale-separated random variables** over any linearly ordered
index set `ι`: if `i < j → q i ≤ p j`, each `X i` agrees `volume`-a.e. with a
`dyadicFiltration (2 ^ q i)`-measurable map, and each `X i` agrees `volume`-a.e. with a measurable
`(2 ^ p i : ℝ)⁻¹`-periodic function on `ℝ`, then `iIndepFun X volume`. -/
theorem iIndepFun_of_dyadicFiltration_ae_periodic_of_lt {ι : Type*} [LinearOrder ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {p q : ι → ℕ}
    (hsep : ∀ ⦃i j : ι⦄, i < j → q i ≤ p j) {X : ∀ i, I → α i}
    (hmeas : ∀ i, ∃ X' : I → α i,
      Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] X' ∧ X i =ᵐ[volume] X')
    (hper : ∀ i, ∃ f : ℝ → α i, Measurable f ∧ Function.Periodic f ((2 ^ p i : ℝ)⁻¹) ∧
      X i =ᵐ[volume] fun x : I ↦ f (x : ℝ)) :
    iIndepFun X (volume : Measure I) := by
  choose X' hX'_meas hX'_ae using hmeas
  choose f hf_meas hf_per hf_ae using hper
  refine (iIndepFun_congr hX'_ae).mpr ?_
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  suffices ∀ n : ℕ, ∀ T : Finset ι, T.card = n →
      (∀ i ∈ T, MeasurableSet (A i)) →
      volume (⋂ i ∈ T, X' i ⁻¹' A i) = ∏ i ∈ T, volume (X' i ⁻¹' A i) from
    this S.card S rfl hA
  intro n
  induction n with
  | zero =>
    intro T hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp [measure_univ]
  | succ n ih =>
    intro T hcard hAT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let k : ι := T.max' hne
    have hk : k ∈ T := T.max'_mem hne
    let T' : Finset ι := T.erase k
    have hT'_card : T'.card = n := by
      dsimp only [T']
      rw [Finset.card_erase_of_mem hk]
      omega
    have hAT' : ∀ i ∈ T', MeasurableSet (A i) :=
      fun i hi ↦ hAT i (Finset.mem_of_mem_erase hi)
    have hE_meas : MeasurableSet[TauCeti.unitInterval.dyadicFiltration (2 ^ p k)]
        (⋂ j ∈ T', X' j ⁻¹' A j) := by
      refine MeasurableSet.biInter T'.countable_toSet fun j hj ↦ ?_
      have hlt : j < k := lt_of_le_of_ne (T.le_max' j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
      have hmono := TauCeti.unitInterval.dyadicFiltration.mono
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (hsep hlt))
      exact hmono _ (hX'_meas j (hAT' j hj))
    let E : Set I := ⋂ j ∈ T', X' j ⁻¹' A j
    let Ek : Set I := X' k ⁻¹' A k
    let Fk : Set I := (fun x : I ↦ f k (x : ℝ)) ⁻¹' A k
    have hk_ae : X' k =ᵐ[volume] fun x : I ↦ f k (x : ℝ) := (hX'_ae k).symm.trans (hf_ae k)
    have hEk_Fk : (Ek : Set I) =ᵐ[volume] Fk :=
      hk_ae.mono fun x hx ↦ show X' k x ∈ A k ↔ f k (x : ℝ) ∈ A k by rw [hx]
    have hvol_Ek : volume Ek = volume Fk := measure_congr hEk_Fk
    have hvol_inter : volume (Ek ∩ E) = volume (Fk ∩ E) :=
      measure_congr (hEk_Fk.inter Filter.EventuallyEqSet.rfl)
    have hind_k := indep_dyadicFiltration_two_pow_periodic (p k) (hf_meas k) (hf_per k)
    have hfact : volume (E ∩ Fk) = volume E * volume Fk :=
      (Indep_iff _ _ _).mp hind_k E Fk hE_meas ⟨A k, hAT k hk, rfl⟩
    have hins : T = insert k T' := (Finset.insert_erase hk).symm
    calc
      volume (⋂ i ∈ T, X' i ⁻¹' A i)
          = volume (Ek ∩ E) := by rw [hins, Finset.set_biInter_insert]
      _ = volume (E ∩ Fk) := by rw [hvol_inter, Set.inter_comm]
      _ = volume E * volume Fk := hfact
      _ = volume Ek * ∏ j ∈ T', volume (X' j ⁻¹' A j) := by
          rw [← hvol_Ek, ih T' hT'_card hAT', mul_comm]
      _ = ∏ i ∈ T, volume (X' i ⁻¹' A i) :=
          Finset.mul_prod_erase T (fun i ↦ volume (X' i ⁻¹' A i)) hk

private lemma sep_of_chain_nat {p q : ℕ → ℕ} (hpq : ∀ i, p i ≤ q i)
    (hqp : ∀ i, q i ≤ p (i + 1)) ⦃i j : ℕ⦄ (hij : i < j) : q i ≤ p j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => simpa using hqp i
  | succ d ih =>
    have h1 : q i ≤ p (i + d + 1) := by simpa [Nat.add_assoc] using ih (by omega)
    have h2 : p (i + d + 1) ≤ q (i + d + 1) := hpq (i + d + 1)
    have h3 : q (i + d + 1) ≤ p (i + (d + 1) + 1) := by simpa [Nat.add_assoc] using hqp (i + d + 1)
    exact h1.trans (h2.trans h3)

/-- **`ℕ`-indexed dyadic block-separation theorem**: if `p i ≤ q i` and `q i ≤ p (i + 1)` for all
`i : ℕ`, each `X i` is `=ᵐ[volume]` equal to a `dyadicFiltration (2 ^ q i)`-measurable map, and
each `X i` is `=ᵐ[volume]` equal to a measurable `(2 ^ p i : ℝ)⁻¹`-periodic map on `ℝ`, then the
sequence `X` is mutually independent on `(unitInterval, volume)`. -/
theorem iIndepFun_nat_of_dyadicFiltration_ae_periodic {α : ℕ → Type*}
    [∀ i, MeasurableSpace (α i)] {p q : ℕ → ℕ} (hpq : ∀ i, p i ≤ q i)
    (hqp : ∀ i, q i ≤ p (i + 1)) {X : ∀ i, I → α i}
    (hmeas : ∀ i, ∃ X' : I → α i,
      Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] X' ∧ X i =ᵐ[volume] X')
    (hper : ∀ i, ∃ f : ℝ → α i, Measurable f ∧ Function.Periodic f ((2 ^ p i : ℝ)⁻¹) ∧
      X i =ᵐ[volume] fun x : I ↦ f (x : ℝ)) :
    iIndepFun X (volume : Measure I) :=
  iIndepFun_of_dyadicFiltration_ae_periodic_of_lt (sep_of_chain_nat hpq hqp) hmeas hper

/-- **`Fin K`-indexed dyadic block-separation theorem**: finite-horizon specialization of
`iIndepFun_of_dyadicFiltration_ae_periodic_of_lt` under `p i ≤ q i` and adjacent separation
`q i ≤ p ⟨i + 1, hi⟩`. -/
theorem iIndepFun_fin_of_dyadicFiltration_ae_periodic {K : ℕ} {α : Fin K → Type*}
    [∀ i, MeasurableSpace (α i)] {p q : Fin K → ℕ} (hpq : ∀ i : Fin K, p i ≤ q i)
    (hqp : ∀ (i : Fin K) (hi : i.val + 1 < K), q i ≤ p ⟨i.val + 1, hi⟩) {X : ∀ i, I → α i}
    (hmeas : ∀ i, ∃ X' : I → α i,
      Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] X' ∧ X i =ᵐ[volume] X')
    (hper : ∀ i, ∃ f : ℝ → α i, Measurable f ∧ Function.Periodic f ((2 ^ p i : ℝ)⁻¹) ∧
      X i =ᵐ[volume] fun x : I ↦ f (x : ℝ)) :
    iIndepFun X (volume : Measure I) := by
  refine iIndepFun_of_dyadicFiltration_ae_periodic_of_lt ?_ hmeas hper
  intro i j hij
  have hlt : i.val < j.val := hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hchain : ∀ r : ℕ, (hr : i.val + r + 1 < K) → q i ≤ p ⟨i.val + r + 1, hr⟩ := by
    intro r
    induction r with
    | zero => intro hr; simpa using hqp i hr
    | succ r ih =>
      intro hr
      have hr' : i.val + r + 1 < K := by omega
      exact (ih hr').trans ((hpq ⟨i.val + r + 1, hr'⟩).trans (hqp ⟨i.val + r + 1, hr'⟩ hr))
  have hj_eq : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
  exact hj_eq ▸ hchain d (by omega)

/-- Event (`iIndepSet`) specialization of dyadic-scale-separated mutual independence over any
linearly ordered index type `ι`. -/
theorem iIndepSet_of_dyadicFiltration_ae_periodic_of_lt {ι : Type*} [LinearOrder ι]
    {p q : ι → ℕ} (hsep : ∀ ⦃i j : ι⦄, i < j → q i ≤ p j) {E : ι → Set I}
    (hmeas : ∀ i, ∃ E' : Set I,
      MeasurableSet[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] E' ∧ E i =ᵐ[volume] E')
    (hper : ∀ i, ∃ B : Set ℝ, MeasurableSet B ∧
      Function.Periodic (· ∈ B) ((2 ^ p i : ℝ)⁻¹) ∧ E i =ᵐ[volume] Subtype.val ⁻¹' B) :
    iIndepSet E (volume : Measure I) := by
  have hm_set : ∀ {Ω : Type} {m : MeasurableSpace Ω} {S : Set Ω},
      MeasurableSet[m] S → @Measurable Ω Prop m ⊤ (· ∈ S) := by
    intro Ω m S hS U _
    by_cases hT : True ∈ U <;> by_cases hF : False ∈ U
    · convert @MeasurableSet.univ Ω m; ext ω; by_cases h : ω ∈ S <;> simp [h, hT, hF]
    · convert hS; ext ω; by_cases h : ω ∈ S <;> simp [h, hT, hF]
    · convert hS.compl; ext ω; by_cases h : ω ∈ S <;> simp [h, hT, hF]
    · convert @MeasurableSet.empty Ω m; ext ω; by_cases h : ω ∈ S <;> simp [h, hT, hF]
  have hind : @iIndepFun I ι _ (fun _ ↦ Prop) (fun _ ↦ ⊤) (fun i x ↦ x ∈ E i) volume := by
    refine @iIndepFun_of_dyadicFiltration_ae_periodic_of_lt ι _ (fun _ ↦ Prop) (fun _ ↦ ⊤)
      p q hsep (fun i x ↦ x ∈ E i) ?_ ?_
    · intro i
      obtain ⟨E', hE'_m, hE'_ae⟩ := hmeas i
      exact ⟨(· ∈ E'), hm_set hE'_m, hE'_ae.mono fun _ ↦ propext⟩
    · intro i
      obtain ⟨B, hB_m, hB_per, hB_ae⟩ := hper i
      exact ⟨(· ∈ B), hm_set hB_m, hB_per, hB_ae.mono fun _ ↦ propext⟩
  exact iIndep_comap_mem_iff.mp hind

/-- `ℕ`-indexed `iIndepSet` corollary for dyadic-scale-separated events on `unitInterval`. -/
theorem iIndepSet_nat_of_dyadicFiltration_ae_periodic {p q : ℕ → ℕ}
    (hpq : ∀ i, p i ≤ q i) (hqp : ∀ i, q i ≤ p (i + 1)) {E : ℕ → Set I}
    (hmeas : ∀ i, ∃ E' : Set I,
      MeasurableSet[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] E' ∧ E i =ᵐ[volume] E')
    (hper : ∀ i, ∃ B : Set ℝ, MeasurableSet B ∧
      Function.Periodic (· ∈ B) ((2 ^ p i : ℝ)⁻¹) ∧ E i =ᵐ[volume] Subtype.val ⁻¹' B) :
    iIndepSet E (volume : Measure I) :=
  iIndepSet_of_dyadicFiltration_ae_periodic_of_lt (sep_of_chain_nat hpq hqp) hmeas hper

/-! ### Section 4: Kolmogorov–Smirnov Subadditivity for Independent Sums & Gaussian Targets -/

section KolmogorovSmirnovConvolution

private lemma integrable_cdf_sub_arg (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (fun y : ℝ ↦ cdf μ (t - y)) ν := by
  have hm : Measurable (fun y : ℝ ↦ cdf μ (t - y)) :=
    (monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (cdf_nonneg μ (t - y))]
  exact cdf_le_one μ (t - y)

/-- Convolution integral representation of the cumulative distribution function of `μ ∗ ν` for
probability measures `μ, ν` on `ℝ`: `cdf (μ ∗ ν) t = ∫ y, cdf μ (t - y) ∂ν`. -/
theorem cdf_conv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    cdf (μ ∗ ν) t = ∫ y : ℝ, cdf μ (t - y) ∂ν := by
  have hint := integrable_cdf_sub_arg μ ν t
  have hofReal : ENNReal.ofReal (cdf (μ ∗ ν) t) =
      ENNReal.ofReal (∫ y : ℝ, cdf μ (t - y) ∂ν) := by
    rw [ofReal_cdf (μ ∗ ν) t, Measure.conv_comm μ ν, ← lintegral_indicator_one measurableSet_Iic,
      Measure.lintegral_conv (f := (Set.Iic t).indicator 1)
        (measurable_one.indicator measurableSet_Iic)]
    have hinner (y : ℝ) :
        (∫⁻ x : ℝ, (Set.Iic t).indicator 1 (y + x) ∂μ) = ENNReal.ofReal (cdf μ (t - y)) := by
      have heq : (fun x : ℝ ↦ (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) (y + x)) =
          (Set.Iic (t - y)).indicator 1 := by
        ext x
        by_cases hx : y + x ≤ t
        · have hx' : x ≤ t - y := by linarith
          simp [hx, hx']
        · have hx' : ¬ x ≤ t - y := by linarith
          simp [hx, hx']
      rw [heq, lintegral_indicator_one measurableSet_Iic, ofReal_cdf μ (t - y)]
    simp_rw [hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ cdf_nonneg μ (t - y))).symm
  have hnn_int : 0 ≤ ∫ y : ℝ, cdf μ (t - y) ∂ν := integral_nonneg fun y ↦ cdf_nonneg μ (t - y)
  simpa only [ENNReal.toReal_ofReal (cdf_nonneg _ _), ENNReal.toReal_ofReal hnn_int] using
    congrArg ENNReal.toReal hofReal

/-- **Right convolution contractivity of Kolmogorov–Smirnov distance** on Borel probability
measures on `ℝ`. -/
theorem kolmogorovSmirnovDist_conv_right_le (μ₁ μ₂ ν : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] :
    kolmogorovSmirnovDist (μ₁ ∗ ν) (μ₂ ∗ ν) ≤ kolmogorovSmirnovDist μ₁ μ₂ := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  have h1 := integrable_cdf_sub_arg μ₁ ν t
  have h2 := integrable_cdf_sub_arg μ₂ ν t
  rw [cdf_conv μ₁ ν t, cdf_conv μ₂ ν t, ← integral_sub h1 h2]
  calc
    |∫ y : ℝ, (cdf μ₁ (t - y) - cdf μ₂ (t - y)) ∂ν|
        ≤ ∫ y : ℝ, |cdf μ₁ (t - y) - cdf μ₂ (t - y)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, kolmogorovSmirnovDist μ₁ μ₂ ∂ν :=
        integral_mono (h1.sub h2).abs (integrable_const _) fun y ↦
          abs_cdf_sub_le_kolmogorovSmirnovDist μ₁ μ₂ (t - y)
    _ = kolmogorovSmirnovDist μ₁ μ₂ := by simp [probReal_univ]

/-- **Left convolution contractivity of Kolmogorov–Smirnov distance** on Borel probability
measures on `ℝ`. -/
theorem kolmogorovSmirnovDist_conv_left_le (ν μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    kolmogorovSmirnovDist (ν ∗ μ₁) (ν ∗ μ₂) ≤ kolmogorovSmirnovDist μ₁ μ₂ := by
  rw [Measure.conv_comm ν μ₁, Measure.conv_comm ν μ₂]
  exact kolmogorovSmirnovDist_conv_right_le μ₁ μ₂ ν

/-- **Pairwise convolution subadditivity of Kolmogorov–Smirnov distance** on Borel probability
measures on `ℝ`. -/
theorem kolmogorovSmirnovDist_conv_le (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    kolmogorovSmirnovDist (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      kolmogorovSmirnovDist μ₁ μ₂ + kolmogorovSmirnovDist ν₁ ν₂ :=
  (kolmogorovSmirnovDist_triangle (μ₁ ∗ ν₁) (μ₂ ∗ ν₁) (μ₂ ∗ ν₂)).trans <|
    add_le_add (kolmogorovSmirnovDist_conv_right_le μ₁ μ₂ ν₁)
      (kolmogorovSmirnovDist_conv_left_le μ₂ ν₁ ν₂)

/-- Positive rescaling invariance of `kolmogorovSmirnovDist` on Borel probability measures:
dividing both measures by any `0 < c` preserves `kolmogorovSmirnovDist` exactly. -/
theorem kolmogorovSmirnovDist_map_div_const_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) :
    kolmogorovSmirnovDist (μ.map (· / c)) (ν.map (· / c)) = kolmogorovSmirnovDist μ ν := by
  have hm_div : Measurable (fun x : ℝ ↦ x / c) := measurable_id.div_const c
  have hcdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
      cdf (ρ.map (· / c)) t = cdf ρ (t * c) := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm_div measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hc]
  rw [kolmogorovSmirnovDist_def, kolmogorovSmirnovDist_def]
  congr 1
  ext r
  simp only [Set.mem_range, hcdf μ, hcdf ν]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t * c, ht⟩, fun ⟨u, hu⟩ ↦ ⟨u / c, by rwa [div_mul_cancel₀ u hc.ne']⟩⟩

private lemma map_finsetSum_insert_eq_conv {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {a : ι} {t : Finset ι}
    (ha : a ∉ t) (hX : iIndepFun ((insert a t).restrict X) P)
    (hX_meas : ∀ i ∈ insert a t, AEMeasurable (X i) P) :
    P.map (fun ω ↦ ∑ i ∈ insert a t, X i ω) =
      (P.map (X a)) ∗ (P.map (fun ω ↦ ∑ j ∈ t, X j ω)) := by
  let a' : ↑(insert a t) := ⟨a, Finset.mem_insert_self a t⟩
  let emb : ↑t ↪ ↑(insert a t) :=
    ⟨fun j ↦ ⟨j.val, Finset.mem_insert_of_mem j.property⟩,
      fun j₁ j₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let t' : Finset ↑(insert a t) := Finset.univ.map emb
  have ha'_notMem : a' ∉ t' := by
    simp only [t', Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    rintro ⟨j, hj⟩ hEq
    exact ha (Subtype.mk.inj hEq ▸ hj)
  have hind_sum : IndepFun (∑ j ∈ t', ((insert a t).restrict X) j)
      (((insert a t).restrict X) a') P :=
    hX.indepFun_finsetSum_of_notMem₀ (fun i ↦ hX_meas i.val i.property) ha'_notMem
  have hsum_eq : (fun ω ↦ (∑ j ∈ t', ((insert a t).restrict X) j) ω) =
      fun ω ↦ ∑ j ∈ t, X j ω := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_map]
    exact Finset.sum_coe_sort t (fun j ↦ X j ω)
  have hind' : IndepFun (X a) (fun ω ↦ ∑ j ∈ t, X j ω) P := by
    have h1 : IndepFun (fun ω ↦ ∑ j ∈ t, X j ω) (X a) P := hsum_eq ▸ hind_sum
    exact h1.symm
  have ht_meas : AEMeasurable (fun ω ↦ ∑ j ∈ t, X j ω) P :=
    t.aemeasurable_fun_sum fun j hj ↦ hX_meas j (Finset.mem_insert_of_mem hj)
  have hadd : (fun ω ↦ ∑ i ∈ insert a t, X i ω) = X a + fun ω ↦ ∑ j ∈ t, X j ω := by
    funext ω; simp [Finset.sum_insert ha]
  rw [hadd]
  exact hind'.map_add_eq_map_conv_map₀ (hX_meas a (Finset.mem_insert_self a t)) ht_meas

/-- **Kolmogorov–Smirnov subadditivity for finite sums of mutually independent random variables**
indexed by `s : Finset ι` across two probability spaces `(Ω, P)` and `(Ω', P')`. -/
theorem kolmogorovSmirnovDist_finsetSum_le {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (s : Finset ι) {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : iIndepFun (s.restrict X) P) (hY : iIndepFun (s.restrict Y) P')
    (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P) (hY_meas : ∀ i ∈ s, AEMeasurable (Y i) P') :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) (P'.map (fun ω' ↦ ∑ i ∈ s, Y i ω')) ≤
      ∑ i ∈ s, kolmogorovSmirnovDist (P.map (X i)) (P'.map (Y i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [Measure.map_const, measure_univ, kolmogorovSmirnovDist_self]
  | insert a t ha ih =>
    have hX_t : iIndepFun (t.restrict X) P :=
      hX.precomp (g := fun j : ↑t ↦ (⟨j.val, Finset.mem_insert_of_mem j.property⟩ : ↑(insert a t)))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hY_t : iIndepFun (t.restrict Y) P' :=
      hY.precomp (g := fun j : ↑t ↦ (⟨j.val, Finset.mem_insert_of_mem j.property⟩ : ↑(insert a t)))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hX_conv := map_finsetSum_insert_eq_conv ha hX hX_meas
    have hY_conv := map_finsetSum_insert_eq_conv ha hY hY_meas
    rw [hX_conv, hY_conv, Finset.sum_insert ha]
    exact (kolmogorovSmirnovDist_conv_le _ _ _ _).trans <|
      add_le_add le_rfl (ih hX_t hY_t
        (fun j hj ↦ hX_meas j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hY_meas j (Finset.mem_insert_of_mem hj)))

/-- `Fin K` specialization of `kolmogorovSmirnovDist_finsetSum_le` for mutually independent
families `X : Fin K → Ω → ℝ` and `Y : Fin K → Ω' → ℝ`. -/
theorem kolmogorovSmirnovDist_sum_fin_le {K : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : Fin K → Ω → ℝ} {Y : Fin K → Ω' → ℝ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P')
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P') :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i : Fin K, X i ω))
        (P'.map (fun ω' ↦ ∑ i : Fin K, Y i ω')) ≤
      ∑ i : Fin K, kolmogorovSmirnovDist (P.map (X i)) (P'.map (Y i)) :=
  kolmogorovSmirnovDist_finsetSum_le Finset.univ (hX.restrict Finset.univ)
    (hY.restrict Finset.univ) (fun i _ ↦ hX_meas i) (fun i _ ↦ hY_meas i)

/-- `Finset.range K` specialization of `kolmogorovSmirnovDist_finsetSum_le` for `ℕ`-indexed
mutually independent sequences. -/
theorem kolmogorovSmirnovDist_sum_range_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (K : ℕ) {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P')
    (hX_meas : ∀ i < K, AEMeasurable (X i) P) (hY_meas : ∀ i < K, AEMeasurable (Y i) P') :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i ∈ Finset.range K, X i ω))
        (P'.map (fun ω' ↦ ∑ i ∈ Finset.range K, Y i ω')) ≤
      ∑ i ∈ Finset.range K, kolmogorovSmirnovDist (P.map (X i)) (P'.map (Y i)) :=
  kolmogorovSmirnovDist_finsetSum_le (Finset.range K) (hX.restrict _) (hY.restrict _)
    (fun i hi ↦ hX_meas i (Finset.mem_range.mp hi))
    (fun i hi ↦ hY_meas i (Finset.mem_range.mp hi))

/-- **Gaussian-target Kolmogorov–Smirnov subadditivity** on `s : Finset ι`: for mutually
independent `X : ι → Ω → ℝ`, mean parameters `m : ι → ℝ`, and variance parameters `v : ι → ℝ≥0`,
the KS distance from `∑ i ∈ s, X i` to `gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)` is bounded by
`∑ i ∈ s, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal (m i) (v i))`, with no auxiliary
probability space required. -/
theorem kolmogorovSmirnovDist_finsetSum_gaussianReal_le {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : iIndepFun (s.restrict X) P) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P)
    (m : ι → ℝ) (v : ι → ℝ≥0) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i ∈ s, X i ω))
        (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal (m i) (v i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [Measure.map_const, measure_univ, gaussianReal_zero_var, kolmogorovSmirnovDist_self]
  | insert a t ha ih =>
    have hX_t : iIndepFun (t.restrict X) P :=
      hX.precomp (g := fun j : ↑t ↦ (⟨j.val, Finset.mem_insert_of_mem j.property⟩ : ↑(insert a t)))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hX_conv := map_finsetSum_insert_eq_conv ha hX hX_meas
    rw [hX_conv, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ← gaussianReal_conv_gaussianReal]
    exact (kolmogorovSmirnovDist_conv_le _ _ _ _).trans <|
      add_le_add le_rfl (ih hX_t fun j hj ↦ hX_meas j (Finset.mem_insert_of_mem hj))

/-- `Fin K` Gaussian-target Kolmogorov–Smirnov subadditivity for mutually independent real random
variables. -/
theorem kolmogorovSmirnovDist_sum_fin_gaussianReal_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin K → Ω → ℝ}
    (hX : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i : Fin K, X i ω))
        (gaussianReal (∑ i : Fin K, m i) (∑ i : Fin K, v i)) ≤
      ∑ i : Fin K, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal (m i) (v i)) :=
  kolmogorovSmirnovDist_finsetSum_gaussianReal_le Finset.univ (hX.restrict Finset.univ)
    (fun i _ ↦ hX_meas i) m v

/-- `Finset.range K` Gaussian-target Kolmogorov–Smirnov subadditivity for `ℕ`-indexed mutually
independent sequences. -/
theorem kolmogorovSmirnovDist_sum_range_gaussianReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (K : ℕ) {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hX_meas : ∀ i < K, AEMeasurable (X i) P)
    (m : ℕ → ℝ) (v : ℕ → ℝ≥0) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ i ∈ Finset.range K, X i ω))
        (gaussianReal (∑ i ∈ Finset.range K, m i) (∑ i ∈ Finset.range K, v i)) ≤
      ∑ i ∈ Finset.range K, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal (m i) (v i)) :=
  kolmogorovSmirnovDist_finsetSum_gaussianReal_le (Finset.range K) (hX.restrict _)
    (fun i hi ↦ hX_meas i (Finset.mem_range.mp hi)) m v

/-- Standardized `gaussianReal 0 1` corollary: when `V = ∑ i : Fin K, v i ≠ 0`, dividing the
centered sum `∑ i : Fin K, X i ω` by `√V` satisfies
`kolmogorovSmirnovDist (P.map (fun ω ↦ (∑ i, X i ω) / √V)) (gaussianReal 0 1) ≤
  ∑ i, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal 0 (v i))`. -/
theorem kolmogorovSmirnovDist_div_sqrt_sum_fin_gaussianReal_le {K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin K → Ω → ℝ}
    (hX : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P) (v : Fin K → ℝ≥0)
    (hV : ∑ i : Fin K, v i ≠ 0) :
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ (∑ i : Fin K, X i ω) / Real.sqrt ((∑ i : Fin K, v i : ℝ≥0) : ℝ)))
        (gaussianReal 0 1) ≤
      ∑ i : Fin K, kolmogorovSmirnovDist (P.map (X i)) (gaussianReal 0 (v i)) := by
  set V : ℝ≥0 := ∑ i : Fin K, v i
  have hV_pos : 0 < (V : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hV)
  have hs_pos : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.mpr hV_pos
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin K, X i ω) P :=
    Finset.univ.aemeasurable_fun_sum fun i _ ↦ hX_meas i
  have hmap_S : P.map (fun ω ↦ (∑ i : Fin K, X i ω) / Real.sqrt (V : ℝ)) =
      (P.map (fun ω ↦ ∑ i : Fin K, X i ω)).map (· / Real.sqrt (V : ℝ)) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.div_const _).aemeasurable hS_meas).symm
  have hmap_G : (gaussianReal 0 V).map (· / Real.sqrt (V : ℝ)) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt hV_pos.le, div_self hV_pos.ne']
  rw [hmap_S, ← hmap_G, kolmogorovSmirnovDist_map_div_const_eq _ _ hs_pos]
  simpa [V] using kolmogorovSmirnovDist_sum_fin_gaussianReal_le hX hX_meas (fun _ ↦ 0) v

end KolmogorovSmirnovConvolution

/-! ### Section 5: Canonical Dyadic Rademacher Witnesses and Hypothesis Sharpness -/

section DyadicRademacherWitnesses

/-- The `n`-th dyadic Rademacher function on `unitInterval`, equal to `+1` on even level-`(n + 1)`
dyadic cells and `-1` on odd level-`(n + 1)` dyadic cells. -/
def dyadicRademacher (n : ℕ) (x : I) : ℝ :=
  1 - 2 * ((TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x % 2 : ℕ) : ℝ)

/-- Function-level unfolding equation for `ProbabilityTheory.dyadicRademacher`. -/
lemma dyadicRademacher_def (n : ℕ) :
    dyadicRademacher n =
      fun x : I ↦ 1 - 2 * ((TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x % 2 : ℕ) : ℝ) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.dyadicRademacher`. -/
@[grind =]
lemma dyadicRademacher_apply (n : ℕ) (x : I) :
    dyadicRademacher n x =
      1 - 2 * ((TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x % 2 : ℕ) : ℝ) := by
  rfl

/-- Periodic real-line square wave underlying `dyadicRademacher n`, equal to `+1` when
`Int.fract (2 ^ n * t) < 1 / 2` and `-1` otherwise. -/
def dyadicRademacherWave (n : ℕ) (t : ℝ) : ℝ :=
  if Int.fract ((2 ^ n : ℝ) * t) < 1 / 2 then 1 else -1

/-- Function-level unfolding equation for `ProbabilityTheory.dyadicRademacherWave`. -/
lemma dyadicRademacherWave_def (n : ℕ) :
    dyadicRademacherWave n =
      fun t : ℝ ↦ if Int.fract ((2 ^ n : ℝ) * t) < 1 / 2 then 1 else -1 := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.dyadicRademacherWave`. -/
@[simp, grind =]
lemma dyadicRademacherWave_apply (n : ℕ) (t : ℝ) :
    dyadicRademacherWave n t = if Int.fract ((2 ^ n : ℝ) * t) < 1 / 2 then 1 else -1 := by
  rfl

/-- `dyadicRademacher n` is measurable with respect to
`TauCeti.unitInterval.dyadicFiltration (2 ^ (n + 1))`. -/
theorem measurable_dyadicRademacher_dyadicFiltration (n : ℕ) :
    Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ (n + 1))] (dyadicRademacher n) := by
  rw [TauCeti.unitInterval.dyadicFiltration_two_pow_eq_comap (n + 1)]
  change Measurable[MeasurableSpace.comap (TauCeti.unitInterval.cellIdx (2 ^ (n + 1))) ⊤]
    ((fun k : ℕ ↦ 1 - 2 * ((k % 2 : ℕ) : ℝ)) ∘ TauCeti.unitInterval.cellIdx (2 ^ (n + 1)))
  exact measurable_from_top.comp (Measurable.of_comap_le le_rfl)

/-- `dyadicRademacher n` is Borel measurable on `unitInterval`. -/
@[fun_prop]
theorem measurable_dyadicRademacher (n : ℕ) : Measurable (dyadicRademacher n) :=
  (measurable_dyadicRademacher_dyadicFiltration n).mono
    (TauCeti.unitInterval.dyadicFiltration.le _) le_rfl

/-- `dyadicRademacherWave n` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_dyadicRademacherWave (n : ℕ) : Measurable (dyadicRademacherWave n) :=
  Measurable.ite ((measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Iio)
    measurable_const measurable_const

/-- `dyadicRademacherWave n` is `(2 ^ n : ℝ)⁻¹`-periodic on `ℝ`. -/
theorem periodic_dyadicRademacherWave (n : ℕ) :
    Function.Periodic (dyadicRademacherWave n) ((2 ^ n : ℝ)⁻¹) := by
  intro t
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  simp only [dyadicRademacherWave_apply, mul_add, mul_inv_cancel₀ h2n, Int.fract_add_one]

/-- On `unitInterval`, `dyadicRademacher n` agrees `volume`-almost everywhere (in fact at every
`x ≠ 1`) with `x ↦ dyadicRademacherWave n (x : ℝ)`. -/
theorem dyadicRademacher_ae_eq_wave (n : ℕ) :
    dyadicRademacher n =ᵐ[volume] fun x : I ↦ dyadicRademacherWave n (x : ℝ) := by
  have hae : ∀ᵐ x : I ∂volume, x ≠ 1 := by
    rw [ae_iff]; simp
  refine hae.mono fun x hx1 ↦ ?_
  dsimp only
  set j : ℕ := TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x
  have hj_lt : j < 2 ^ (n + 1) :=
    TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos (n + 1)) x
  have hbounds := (unitInterval.cellIdx_eq_and_ne_one_iff hj_lt x).mp ⟨rfl, hx1⟩
  have h2n1 : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * (2 ^ n : ℝ) := by push_cast; ring
  have hlo : (j : ℝ) / 2 ≤ (2 ^ n : ℝ) * (x : ℝ) := by
    have h := hbounds.1; rw [h2n1] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 ^ n : ℝ))).mp h
    linarith
  have hhi : (2 ^ n : ℝ) * (x : ℝ) < ((j : ℝ) + 1) / 2 := by
    have h := hbounds.2; rw [h2n1] at h
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 ^ n : ℝ))).mp h
    linarith
  let q : ℕ := j / 2
  let r : ℕ := j % 2
  have hj_qr : j = 2 * q + r := (Nat.div_add_mod j 2).symm
  have hr_cases : r = 0 ∨ r = 1 := Nat.mod_two_eq_zero_or_one j
  have hj_cast : (j : ℝ) = 2 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hj_qr
  rcases hr_cases with hr0 | hr1
  · have hq_lo : (q : ℝ) ≤ (2 ^ n : ℝ) * (x : ℝ) := by
      linarith [hj_cast, show (r : ℝ) = 0 by exact_mod_cast hr0]
    have hq_hi : (2 ^ n : ℝ) * (x : ℝ) < (q : ℝ) + 1 / 2 := by
      linarith [hj_cast, show (r : ℝ) = 0 by exact_mod_cast hr0]
    have hfl : ⌊(2 ^ n : ℝ) * (x : ℝ)⌋ = (q : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq_lo, by push_cast; linarith⟩
    have hfr : Int.fract ((2 ^ n : ℝ) * (x : ℝ)) < 1 / 2 := by
      rw [← Int.self_sub_floor, hfl, Int.cast_natCast]; linarith
    rw [dyadicRademacher_apply, dyadicRademacherWave_apply,
      show TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x % 2 = 0 from hr0]
    split_ifs; norm_num
  · have hq_lo : (q : ℝ) + 1 / 2 ≤ (2 ^ n : ℝ) * (x : ℝ) := by
      linarith [hj_cast, show (r : ℝ) = 1 by exact_mod_cast hr1]
    have hq_hi : (2 ^ n : ℝ) * (x : ℝ) < (q : ℝ) + 1 := by
      linarith [hj_cast, show (r : ℝ) = 1 by exact_mod_cast hr1]
    have hfl : ⌊(2 ^ n : ℝ) * (x : ℝ)⌋ = (q : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by exact_mod_cast hq_hi⟩
    have hfr : ¬ Int.fract ((2 ^ n : ℝ) * (x : ℝ)) < 1 / 2 := by
      rw [← Int.self_sub_floor, hfl, Int.cast_natCast]; linarith
    rw [dyadicRademacher_apply, dyadicRademacherWave_apply,
      show TauCeti.unitInterval.cellIdx (2 ^ (n + 1)) x % 2 = 1 from hr1]
    split_ifs; norm_num

/-- **Positive witness**: the sequence `dyadicRademacher : ℕ → I → ℝ` is mutually independent on
`(unitInterval, volume)`. -/
theorem iIndepFun_dyadicRademacher : iIndepFun dyadicRademacher (volume : Measure I) :=
  iIndepFun_nat_of_dyadicFiltration_ae_periodic (p := id) (q := fun n ↦ n + 1)
    (fun n ↦ Nat.le_succ n) (fun _ ↦ le_rfl)
    (fun n ↦ ⟨dyadicRademacher n, measurable_dyadicRademacher_dyadicFiltration n,
      Filter.EventuallyEq.rfl⟩)
    (fun n ↦ ⟨dyadicRademacherWave n, measurable_dyadicRademacherWave n,
      periodic_dyadicRademacherWave n, dyadicRademacher_ae_eq_wave n⟩)

/-- Every `dyadicRademacher n` has pushforward law `TauCeti.Probability.rademacherMeasure` under
`(unitInterval, volume)`. -/
theorem map_dyadicRademacher_eq_rademacherMeasure (n : ℕ) :
    (volume : Measure I).map (dyadicRademacher n) = TauCeti.Probability.rademacherMeasure := by
  have hper0 : Function.Periodic (dyadicRademacherWave 0) 1 := by
    have h := periodic_dyadicRademacherWave 0
    rwa [pow_zero, inv_one] at h
  have hwave_eq (t : ℝ) : dyadicRademacherWave n t =
      dyadicRademacherWave 0 (((2 ^ n : ℕ) : ℝ) * t) := by
    simp [dyadicRademacherWave_apply]
  have hmap_n : (volume : Measure I).map (dyadicRademacher n) =
      (volume : Measure I).map (fun x : I ↦ dyadicRademacherWave 0 (x : ℝ)) := by
    rw [Measure.map_congr (dyadicRademacher_ae_eq_wave n)]
    simp_rw [hwave_eq]
    exact MeasureTheory.map_unitInterval_mul_of_periodic_one
      ((measurable_dyadicRademacherWave 0).comp measurable_subtypeVal).aemeasurable
      hper0 (Nat.two_pow_pos n)
  rw [hmap_n, ← Measure.map_congr (dyadicRademacher_ae_eq_wave 0)]
  refine Measure.ext fun s hs ↦ ?_
  classical
  rw [Measure.map_apply (measurable_dyadicRademacher 0) hs,
    TauCeti.Probability.rademacherMeasure_eq]
  simp only [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply' _ hs]
  have hv0 : volume (TauCeti.unitInterval.cellIdx 2 ⁻¹' ({0} : Set ℕ)) = (1 / 2 : ℝ≥0∞) := by
    simpa using TauCeti.unitInterval.volume_preimage_cellIdx (m := 2) (i := 0) (by norm_num)
  have hv1 : volume (TauCeti.unitInterval.cellIdx 2 ⁻¹' ({1} : Set ℕ)) = (1 / 2 : ℝ≥0∞) := by
    simpa using TauCeti.unitInterval.volume_preimage_cellIdx (m := 2) (i := 1) (by norm_num)
  have hcell_cases (x : I) :
      TauCeti.unitInterval.cellIdx 2 x = 0 ∨ TauCeti.unitInterval.cellIdx 2 x = 1 := by
    have hlt := TauCeti.unitInterval.cellIdx_lt (by norm_num : 0 < 2) x
    omega
  have hm1_val : (1 : ℝ) - 2 = -1 := by norm_num
  by_cases h1s : (1 : ℝ) ∈ s <;> by_cases hm1s : (-1 : ℝ) ∈ s
  · have huniv : dyadicRademacher 0 ⁻¹' s = Set.univ := by
      ext x
      rcases hcell_cases x with h0 | h1
      · simp [dyadicRademacher_apply, h0, h1s]
      · simp [dyadicRademacher_apply, h1, hm1_val, hm1s]
    rw [huniv, measure_univ]
    simp [h1s, hm1s, ENNReal.inv_two_add_inv_two]
  · have hpre : dyadicRademacher 0 ⁻¹' s = TauCeti.unitInterval.cellIdx 2 ⁻¹' ({0} : Set ℕ) := by
      ext x
      rcases hcell_cases x with h0 | h1
      · simp [dyadicRademacher_apply, h0, h1s]
      · simp [dyadicRademacher_apply, h1, hm1_val, hm1s]
    rw [hpre, hv0]
    simp [h1s, hm1s]
  · have hpre : dyadicRademacher 0 ⁻¹' s = TauCeti.unitInterval.cellIdx 2 ⁻¹' ({1} : Set ℕ) := by
      ext x
      rcases hcell_cases x with h0 | h1
      · simp [dyadicRademacher_apply, h0, h1s]
      · simp [dyadicRademacher_apply, h1, hm1_val, hm1s]
    rw [hpre, hv1]
    simp [h1s, hm1s]
  · have hempty : dyadicRademacher 0 ⁻¹' s = ∅ := by
      ext x
      rcases hcell_cases x with h0 | h1
      · simp [dyadicRademacher_apply, h0, h1s]
      · simp [dyadicRademacher_apply, h1, hm1_val, hm1s]
    rw [hempty, measure_empty]
    simp [h1s, hm1s]

/-- Every `dyadicRademacher n` has zero mean on `(unitInterval, volume)`. -/
@[simp]
theorem integral_dyadicRademacher (n : ℕ) : ∫ x : I, dyadicRademacher n x = 0 := by
  have hid : ∫ y : ℝ, id y ∂((volume : Measure I).map (dyadicRademacher n)) = 0 := by
    rw [map_dyadicRademacher_eq_rademacherMeasure]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  rw [integral_map (measurable_dyadicRademacher n).aemeasurable aestronglyMeasurable_id] at hid
  exact hid

/-- Every `dyadicRademacher n` has unit variance on `(unitInterval, volume)`. -/
@[simp]
theorem variance_dyadicRademacher (n : ℕ) : variance (dyadicRademacher n) volume = 1 := by
  have hmap := map_dyadicRademacher_eq_rademacherMeasure n
  have hvar := TauCeti.Probability.variance_id_rademacherMeasure
  rw [← hmap, variance_id_map (measurable_dyadicRademacher n).aemeasurable] at hvar
  exact hvar

/-- **Sharpness witness 1** (dropping `q 0 ≤ p 1`): `dyadicRademacher 0 + dyadicRademacher 1` is
`dyadicFiltration 4`-measurable and a.e. `1`-periodic (`p 0 = 0`, `q 0 = 2`), and
`dyadicRademacher 0` is `dyadicFiltration 2`-measurable and a.e. `1`-periodic (`p 1 = 0`,
`q 1 = 1`), yet they are **not** independent on `(unitInterval, volume)`. -/
theorem not_indepFun_dyadicRademacher_overlap_witness :
    ¬ IndepFun (dyadicRademacher 0 + dyadicRademacher 1) (dyadicRademacher 0)
        (volume : Measure I) := by
  intro hind
  have hmeas_inter := hind.measure_inter_preimage_eq_mul {(2 : ℝ)} {(-1 : ℝ)}
    (measurableSet_singleton 2) (measurableSet_singleton (-1))
  have hempty : ((dyadicRademacher 0 + dyadicRademacher 1) ⁻¹' {(2 : ℝ)}) ∩
      (dyadicRademacher 0 ⁻¹' {(-1 : ℝ)}) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hsum hr0
    have hr1_le : dyadicRademacher 1 x ≤ 1 := by
      have hmod := Nat.mod_two_eq_zero_or_one (TauCeti.unitInterval.cellIdx 4 x)
      rcases hmod with h | h <;> simp [dyadicRademacher_apply, h]
    linarith
  have hpre2 : (dyadicRademacher 0 + dyadicRademacher 1) ⁻¹' {(2 : ℝ)} =
      (dyadicRademacher 0 ⁻¹' {(1 : ℝ)}) ∩ (dyadicRademacher 1 ⁻¹' {(1 : ℝ)}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply, Set.mem_inter_iff]
    have hm0 := Nat.mod_two_eq_zero_or_one (TauCeti.unitInterval.cellIdx 2 x)
    have hm1 := Nat.mod_two_eq_zero_or_one (TauCeti.unitInterval.cellIdx 4 x)
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
      simp [dyadicRademacher_apply, h0, h1] <;> norm_num
  have hr_prob (k : ℕ) (v : ℝ) (hv : v = -1 ∨ v = 1) :
      volume (dyadicRademacher k ⁻¹' {v}) = (1 / 2 : ℝ≥0∞) := by
    rw [← Measure.map_apply (measurable_dyadicRademacher k) (measurableSet_singleton v),
      map_dyadicRademacher_eq_rademacherMeasure k]
    simp [TauCeti.Probability.rademacherMeasure_singleton, hv]
  have hind01 : IndepFun (dyadicRademacher 0) (dyadicRademacher 1) (volume : Measure I) :=
    iIndepFun_dyadicRademacher.indepFun (by decide : (0 : ℕ) ≠ 1)
  have hv2 : volume ((dyadicRademacher 0 + dyadicRademacher 1) ⁻¹' {(2 : ℝ)}) =
      (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
    rw [hpre2, hind01.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton 1) (measurableSet_singleton 1),
      hr_prob 0 1 (Or.inr rfl), hr_prob 1 1 (Or.inr rfl)]
  rw [hempty, measure_empty, hv2, hr_prob 0 (-1) (Or.inl rfl)] at hmeas_inter
  have hreal := congrArg ENNReal.toReal hmeas_inter
  norm_num at hreal

/-- Bundled `Fin 2` hypothesis-sharpness witness showing
`iIndepFun_fin_of_dyadicFiltration_ae_periodic` fails when `q 0 ≤ p 1` is omitted, even though
`p i ≤ q i`, dyadic measurability, and a.e. periodicity all hold. -/
theorem not_iIndepFun_dyadicRademacher_drop_step_witness :
    ∃ (p q : Fin 2 → ℕ) (X : Fin 2 → I → ℝ),
      (∀ i, p i ≤ q i) ∧
      (∀ i, Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] (X i)) ∧
      (∀ i, ∃ f : ℝ → ℝ, Measurable f ∧ Function.Periodic f ((2 ^ p i : ℝ)⁻¹) ∧
        X i =ᵐ[volume] fun x : I ↦ f (x : ℝ)) ∧
      ¬ iIndepFun X (volume : Measure I) := by
  have hp0 : Function.Periodic (dyadicRademacherWave 0) 1 := by
    have h := periodic_dyadicRademacherWave 0
    rwa [pow_zero, inv_one] at h
  refine ⟨![0, 0], ![2, 1], ![dyadicRademacher 0 + dyadicRademacher 1, dyadicRademacher 0],
    ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · dsimp
      have hm0 : Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ 2)] (dyadicRademacher 0) :=
        (measurable_dyadicRademacher_dyadicFiltration 0).mono
          (TauCeti.unitInterval.dyadicFiltration.mono (by norm_num : 2 ^ 1 ≤ 2 ^ 2)) le_rfl
      exact hm0.add (measurable_dyadicRademacher_dyadicFiltration 1)
    · dsimp
      exact measurable_dyadicRademacher_dyadicFiltration 0
  · intro i
    fin_cases i
    · dsimp
      rw [pow_zero, inv_one]
      refine ⟨dyadicRademacherWave 0 + dyadicRademacherWave 1,
        (measurable_dyadicRademacherWave 0).add (measurable_dyadicRademacherWave 1), ?_,
        (dyadicRademacher_ae_eq_wave 0).add (dyadicRademacher_ae_eq_wave 1)⟩
      have hp1 : Function.Periodic (dyadicRademacherWave 1) 1 := by
        simpa using (periodic_dyadicRademacherWave 1).nat_mul 2
      exact hp0.add hp1
    · dsimp
      rw [pow_zero, inv_one]
      exact ⟨dyadicRademacherWave 0, measurable_dyadicRademacherWave 0, hp0,
        dyadicRademacher_ae_eq_wave 0⟩
  · intro hind
    exact not_indepFun_dyadicRademacher_overlap_witness
      (hind.indepFun (by decide : (0 : Fin 2) ≠ 1))

/-- **Sharpness witness 2** (dropping `p i ≤ q i`): on `Fin 3`, taking `p = ![1, 2, 1]`,
`q = ![2, 0, 2]`, and `X = ![dyadicRademacher 1, 0, dyadicRademacher 1]` satisfies adjacent
separation `q 0 ≤ p 1` and `q 1 ≤ p 2`, dyadic measurability, and a.e. periodicity, yet fails
`iIndepFun X volume` because `p 1 ≤ q 1` fails. -/
theorem not_iIndepFun_dyadicRademacher_drop_intra_witness :
    ∃ (p q : Fin 3 → ℕ) (X : Fin 3 → I → ℝ),
      (∀ (i : Fin 3) (hi : i.val + 1 < 3), q i ≤ p ⟨i.val + 1, hi⟩) ∧
      (∀ i, Measurable[TauCeti.unitInterval.dyadicFiltration (2 ^ q i)] (X i)) ∧
      (∀ i, ∃ f : ℝ → ℝ, Measurable f ∧ Function.Periodic f ((2 ^ p i : ℝ)⁻¹) ∧
        X i =ᵐ[volume] fun x : I ↦ f (x : ℝ)) ∧
      ¬ iIndepFun X (volume : Measure I) := by
  refine ⟨![1, 2, 1], ![2, 0, 2], ![dyadicRademacher 1, 0, dyadicRademacher 1],
    ?_, ?_, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i
    fin_cases i
    · dsimp; exact measurable_dyadicRademacher_dyadicFiltration 1
    · dsimp; exact measurable_const
    · dsimp; exact measurable_dyadicRademacher_dyadicFiltration 1
  · intro i
    fin_cases i
    · dsimp; exact ⟨dyadicRademacherWave 1, measurable_dyadicRademacherWave 1,
        periodic_dyadicRademacherWave 1, dyadicRademacher_ae_eq_wave 1⟩
    · dsimp; exact ⟨0, measurable_const, fun _ ↦ rfl, Filter.EventuallyEq.rfl⟩
    · dsimp; exact ⟨dyadicRademacherWave 1, measurable_dyadicRademacherWave 1,
        periodic_dyadicRademacherWave 1, dyadicRademacher_ae_eq_wave 1⟩
  · intro hind
    have h02 : IndepFun (dyadicRademacher 1) (dyadicRademacher 1) (volume : Measure I) :=
      hind.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hprob := h02.measure_inter_preimage_eq_mul {(1 : ℝ)} {(1 : ℝ)}
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hv1 : volume (dyadicRademacher 1 ⁻¹' {(1 : ℝ)}) = (1 / 2 : ℝ≥0∞) := by
      rw [← Measure.map_apply (measurable_dyadicRademacher 1) (measurableSet_singleton 1),
        map_dyadicRademacher_eq_rademacherMeasure 1]
      simp [TauCeti.Probability.rademacherMeasure_singleton]
    rw [Set.inter_self, hv1] at hprob
    have hreal := congrArg ENNReal.toReal hprob
    norm_num at hreal

end DyadicRademacherWitnesses

end ProbabilityTheory
