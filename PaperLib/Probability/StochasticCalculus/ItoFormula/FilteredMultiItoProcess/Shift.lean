/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.StochasticInterval

/-!
# Time-Shift Invariance of Filtered Brownian Motions and Multi-Brownian Itô Processes

This module establishes deterministic time-shift (`s ↦ t₀ + s`) invariance relative to the
shifted filtration `ℱ.comp (monotone_id.const_add t₀)` for filtered independent Brownian
motions, predictability, local Brownian integrability, localized multi-Brownian Itô integrals, and
`ProbabilityTheory.IsFilteredMultiItoProcess`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Predictability and square-energy shift invariance**
   (`PaperLib.MeasureTheory.IsStronglyPredictable.shift_add`,
   `PaperLib.LocallyBrownianIntegrable.shift_add`, `PaperLib.BrownianIntegrable.shift_add`).
2. **Shifted filtered independent Brownian motions**
   (`PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.shift`): the post-`t₀` increment process
   `(i, s, ω) ↦ B i (t₀ + s) ω - B i t₀ ω` is filtered independent pre-Brownian relative to
   `ℱ.comp (monotone_id.const_add t₀)` under `P`.
3. **Additivity of localized Itô integrals and process shift**
   (`PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_shift_indist`,
   `PaperLib.ProbabilityTheory.IsFilteredMultiItoProcess.shift`).

## Main results

* `PaperLib.MeasureTheory.IsStronglyPredictable.shift_add`,
  `PaperLib.LocallyBrownianIntegrable.shift_add`,
  `PaperLib.BrownianIntegrable.shift_add`.
* `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.shift`.
* `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.multiLocalItoIntegral_shift_indist`,
  `PaperLib.ProbabilityTheory.IsFilteredMultiItoProcess.shift`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts
  in Mathematics 113, Springer, New York, 1991 (`doi:10.1007/978-1-4612-0949-2`).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999 (`doi:10.1007/978-3-662-06400-9`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021 (`doi:10.1007/978-3-030-61871-1`).
* K. Itô, *Stochastic integral*, Proc. Imp. Acad. Tokyo 20 (1944), 519–524
  (`doi:10.3792/pia/1195572786`); *On a formula concerning stochastic differentials*, Nagoya Math.
  J. 3 (1951), 55–65 (`doi:10.1017/s0027763000012216`).
* H. Kunita and S. Watanabe, *On square integrable martingales*, Nagoya Math. J. 30 (1967),
  209–245 (`doi:10.1017/s0027763000012484`).
* Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen, *Concentration of Stochastic System
  Trajectories with Time-varying Contraction Conditions*, arXiv:2604.01403 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib

/-! ### 1. Predictability and measure-translation helpers -/

section PrivateShiftHelpers

private lemma measurable_shift_add_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ≥0) :
    Measurable[(ℱ.comp (monotone_id.const_add t₀)).predictable, ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) := by
  rw [measurable_iff_comap_le]
  refine MeasurableSpace.comap_le_iff_le_map.mpr
    (measurableSpace_le_predictable_of_measurableSet ?_ ?_)
  · intro A hA
    rw [MeasurableSpace.map_def]
    rcases eq_or_ne t₀ 0 with rfl | ht0
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (0 + p.1, p.2)) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) = {0} ×ˢ A := by
        ext ⟨s, ω⟩
        simp
      rw [hpre]
      have hA' : MeasurableSet[(ℱ.comp (monotone_id.const_add 0)) ⊥] A := by
        rw [MeasureTheory.Filtration.measurableSet_comp_iff, NNReal.bot_eq_zero, zero_add]
        exact NNReal.bot_eq_zero ▸ hA
      exact measurableSet_predictable_singleton_bot_prod hA'
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) = ∅ := by
        ext ⟨s, ω⟩
        simp only [NNReal.bot_eq_zero, mem_preimage, mem_prod, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro hsum _
        exact ht0 (le_bot_iff.mp (le_self_add.trans_eq hsum))
      rw [hpre]
      exact @MeasurableSet.empty _ (ℱ.comp (monotone_id.const_add t₀)).predictable
  · intro i A hA
    rw [MeasurableSpace.map_def]
    rcases lt_or_ge i t₀ with hlt | hge
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Ioi i ×ˢ A) =
          ({0} ×ˢ A) ∪ (Ioi 0 ×ˢ A) := by
        ext ⟨s, ω⟩
        simp only [mem_preimage, mem_prod, mem_Ioi, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨_, hω⟩
          rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs0
          · exact Or.inl ⟨rfl, hω⟩
          · exact Or.inr ⟨hs0, hω⟩
        · rintro (⟨rfl, hω⟩ | ⟨_, hω⟩)
          · exact ⟨hlt.trans_le le_self_add, hω⟩
          · exact ⟨hlt.trans_le le_self_add, hω⟩
      rw [hpre]
      have hA0 : MeasurableSet[(ℱ.comp (monotone_id.const_add t₀)) 0] A := by
        rw [MeasureTheory.Filtration.measurableSet_comp_iff, id_eq, add_zero]
        exact ℱ.mono hlt.le _ hA
      exact (measurableSet_predictable_singleton_bot_prod hA0).union
        (measurableSet_predictable_Ioi_prod hA0)
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Ioi i ×ˢ A) = Ioi (i - t₀) ×ˢ A := by
        ext ⟨s, ω⟩
        simp only [mem_preimage, mem_prod, mem_Ioi]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(tsub_lt_iff_left hge).mpr h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(tsub_lt_iff_left hge).mp h1, h2⟩
      rw [hpre]
      have hAi : MeasurableSet[(ℱ.comp (monotone_id.const_add t₀)) (i - t₀)] A := by
        rw [MeasureTheory.Filtration.measurableSet_comp_iff, id_eq, add_tsub_cancel_of_le hge]
        exact hA
      exact measurableSet_predictable_Ioi_prod hAi

private lemma measurableEmbedding_add_left_nnreal (t₀ : ℝ≥0) :
    MeasurableEmbedding (fun s : ℝ≥0 ↦ t₀ + s) where
  injective := add_right_injective t₀
  measurable := (continuous_const.add continuous_id).measurable
  measurableSet_image' s hs := by
    have heq : (fun x : ℝ≥0 ↦ t₀ + x) '' s = (fun u : ℝ≥0 ↦ u - t₀) ⁻¹' s ∩ Ici t₀ := by
      ext u
      simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simpa using hx, le_self_add⟩
      · rintro ⟨hu, hle⟩
        exact ⟨u - t₀, hu, add_tsub_cancel_of_le hle⟩
    rw [heq]
    exact ((continuous_id.sub continuous_const).measurable hs).inter measurableSet_Ici

private lemma map_add_left_nnvolume_restrict_Ioc (t₀ T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map (fun s : ℝ≥0 ↦ t₀ + s) =
      nnvolume.restrict (Ioc t₀ (t₀ + T)) := by
  ext S hS
  rw [Measure.map_apply (measurableEmbedding_add_left_nnreal t₀).measurable hS,
    Measure.restrict_apply ((measurableEmbedding_add_left_nnreal t₀).measurable hS),
    Measure.restrict_apply hS, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  let E : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' (S ∩ Ioc t₀ (t₀ + T))
  have himg : ((↑) : ℝ≥0 → ℝ) '' ((fun s : ℝ≥0 ↦ t₀ + s) ⁻¹' S ∩ Ioc 0 T) =
      (fun y : ℝ ↦ (t₀ : ℝ) + y) ⁻¹' E := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc, E]
    constructor
    · rintro ⟨s, ⟨hsS, hs0, hsT⟩, rfl⟩
      refine ⟨t₀ + s, ⟨hsS, lt_add_of_pos_right t₀ hs0, add_le_add_right hsT t₀⟩, ?_⟩
      simp
    · rintro ⟨u, ⟨huS, hut₀, huT⟩, hux⟩
      have hcoe0 : (t₀ : ℝ) < (u : ℝ) := by exact_mod_cast hut₀
      have hcoeT : (u : ℝ) ≤ (t₀ : ℝ) + (T : ℝ) := by exact_mod_cast huT
      have hx0 : 0 < x := by linarith
      have hxT : x ≤ T := by linarith
      refine ⟨x.toNNReal, ⟨?_, Real.toNNReal_pos.mpr hx0, Real.toNNReal_le_iff_le_coe.mpr hxT⟩,
        Real.coe_toNNReal x hx0.le⟩
      have hu_eq : t₀ + x.toNNReal = u := by
        ext
        simp only [NNReal.coe_add, Real.coe_toNNReal x hx0.le, ← hux]
      rwa [hu_eq]
  rw [himg, ← Measure.map_apply (measurable_const_add (t₀ : ℝ))
    (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
      (hS.inter measurableSet_Ioc)),
    Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := volume) (t₀ : ℝ)]

private lemma map_prod_add_left_timeMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (t₀ T : ℝ≥0) :
    ((timeMeasure T).prod P).map (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) =
      (nnvolume.restrict (Ioc t₀ (t₀ + T))).prod P := by
  have hprod_map : ((nnvolume.restrict (Ioc 0 T)).prod P).map
      (Prod.map (fun s : ℝ≥0 ↦ t₀ + s) (id : Ω → Ω)) =
      ((nnvolume.restrict (Ioc 0 T)).map (fun s : ℝ≥0 ↦ t₀ + s)).prod (P.map id) :=
    (Measure.map_prod_map (nnvolume.restrict (Ioc 0 T)) P
      (measurableEmbedding_add_left_nnreal t₀).measurable measurable_id).symm
  rw [show (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) =
      Prod.map (fun s : ℝ≥0 ↦ t₀ + s) (id : Ω → Ω) from rfl]
  simpa only [timeMeasure_def, ← nnvolume_def, Measure.map_id,
    map_add_left_nnvolume_restrict_Ioc] using hprod_map

private lemma ae_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T := by
  rw [timeMeasure_def, ← nnvolume_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

private lemma integrableOn_shift_add_iff {t₀ T : ℝ≥0} {f : ℝ≥0 → ℝ} :
    IntegrableOn (fun s ↦ f (t₀ + s)) (Ioc 0 T) nnvolume ↔
      IntegrableOn f (Ioc t₀ (t₀ + T)) nnvolume := by
  have hemb := measurableEmbedding_add_left_nnreal t₀
  rw [IntegrableOn, IntegrableOn, ← map_add_left_nnvolume_restrict_Ioc t₀ T,
    hemb.integrable_map_iff]
  rfl

private lemma integral_Ioc_shift_add {t₀ T : ℝ≥0} (f : ℝ≥0 → ℝ) :
    ∫ s in Ioc 0 T, f (t₀ + s) ∂nnvolume = ∫ u in Ioc t₀ (t₀ + T), f u ∂nnvolume := by
  have hemb := measurableEmbedding_add_left_nnreal t₀
  rw [← map_add_left_nnvolume_restrict_Ioc t₀ T, hemb.integral_map]

end PrivateShiftHelpers

/-! ### 2. Predictability and Brownian integrability under deterministic time shifts -/

namespace MeasureTheory.IsStronglyPredictable

/-- Shifting a strongly predictable process by a deterministic time `t₀ : ℝ≥0` yields a process
strongly predictable relative to `ℱ.comp (monotone_id.const_add t₀)`. -/
theorem shift_add {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → E}
    (hH : IsStronglyPredictable ℱ H) (t₀ : ℝ≥0) :
    IsStronglyPredictable (ℱ.comp (monotone_id.const_add t₀)) (fun s ω ↦ H (t₀ + s) ω) :=
  hH.comp_measurable (measurable_shift_add_predictable ℱ t₀)

end MeasureTheory.IsStronglyPredictable

namespace LocallyBrownianIntegrable

/-- Shifting a `LocallyBrownianIntegrable` process by `t₀ : ℝ≥0` preserves local Brownian
integrability relative to `ℱ.comp (monotone_id.const_add t₀)`. -/
theorem shift_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    LocallyBrownianIntegrable (ℱ.comp (monotone_id.const_add t₀)) P
      (fun s ω ↦ H (t₀ + s) ω) := by
  have hpred := MeasureTheory.IsStronglyPredictable.shift_add hH.isStronglyPredictable t₀
  refine ⟨hpred, hH.ae_memLp.mono fun ω hω T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem := hω (t₀ + T)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmem
  have hmono : MemLp (fun u ↦ H u ω) 2 ((nnvolume.restrict (Ioc 0 T)).map (fun s ↦ t₀ + s)) := by
    rw [map_add_left_nnvolume_restrict_Ioc]
    exact hmem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le) le_rfl)
  exact (memLp_map_measure_iff hmono.aestronglyMeasurable
    (measurableEmbedding_add_left_nnreal t₀).measurable.aemeasurable).mp hmono

end LocallyBrownianIntegrable

namespace BrownianIntegrable

/-- Shifting a `BrownianIntegrable` process by `t₀ : ℝ≥0` preserves Brownian integrability
relative to `ℱ.comp (monotone_id.const_add t₀)`. -/
theorem shift_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    BrownianIntegrable (ℱ.comp (monotone_id.const_add t₀)) P (fun s ω ↦ H (t₀ + s) ω) := by
  have hpred := MeasureTheory.IsStronglyPredictable.shift_add hH.isStronglyPredictable t₀
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← Probability.timeMeasure_def]
  have hmem := hH.memLp (t₀ + T)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmem
  let φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun p ↦ (t₀ + p.1, p.2)
  have hφ_meas : Measurable φ :=
    ((measurableEmbedding_add_left_nnreal t₀).measurable.comp measurable_fst).prodMk measurable_snd
  have hmono : MemLp (Function.uncurry H) 2 (((Probability.timeMeasure T).prod P).map φ) := by
    rw [map_prod_add_left_timeMeasure]
    exact hmem.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le)
      le_rfl) le_rfl)
  exact (memLp_map_measure_iff hmono.aestronglyMeasurable hφ_meas.aemeasurable).mp hmono

end BrownianIntegrable

/-! ### 3. Shifted filtered Brownian motions and localized Itô integrals -/

namespace ProbabilityTheory

/-- Shifting a filtered independent pre-Brownian family `B` by a deterministic time `t₀ : ℝ≥0`
yields a filtered independent pre-Brownian family `(i, s, ω) ↦ B i (t₀ + s) ω - B i t₀ ω`
relative to `ℱ.comp (monotone_id.const_add t₀)`. -/
theorem IsFilteredIndepPreBrownian.shift {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (t₀ : ℝ≥0) :
    IsFilteredIndepPreBrownian (ℱ.comp (monotone_id.const_add t₀))
      (fun i s ω ↦ B i (t₀ + s) ω - B i t₀ ω) P := by
  refine ⟨hB.isProbabilityMeasure,
    fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).shift t₀).toIsPreBrownianReal,
    fun i ↦ ((hB.coord_isFilteredPreBrownianReal i).shift t₀).adapted, fun s t hst ↦ ?_⟩
  have hsub : (fun i ω ↦ (B i (t₀ + t) ω - B i t₀ ω) - (B i (t₀ + s) ω - B i t₀ ω)) =
      fun i ω ↦ B i (t₀ + t) ω - B i (t₀ + s) ω := by
    ext i ω
    ring
  have hsub' : (fun ω i ↦ (B i (t₀ + t) ω - B i t₀ ω) - (B i (t₀ + s) ω - B i t₀ ω)) =
      fun ω i ↦ B i (t₀ + t) ω - B i (t₀ + s) ω := by
    ext ω i
    ring
  rw [hsub, hsub', MeasureTheory.Filtration.comp_apply]
  exact hB.2.2.2 (add_le_add_right hst t₀)

section ShiftIntegralHelpers

private lemma simpleHolding_shift_add {Ω : Type*} (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (t₀ s : ℝ≥0) (ω : Ω) :
    simpleHolding (fun j ↦ t₀ + τ j) n a (t₀ + s) ω = simpleHolding τ n a s ω := by
  simp only [simpleHolding_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : t₀ + s ∈ Ioc (t₀ + τ j) (t₀ + τ (j + 1)) ↔ s ∈ Ioc (τ j) (τ (j + 1)) := by
    simp only [mem_Ioc, add_lt_add_iff_left, add_le_add_iff_left]
  by_cases hs : s ∈ Ioc (τ j) (τ (j + 1))
  · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
  · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]

private lemma simpleHolding_shift_eq_zero_of_le {Ω : Type*} (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) {t₀ u : ℝ≥0} (hu : u ≤ t₀) (ω : Ω) :
    simpleHolding (fun j ↦ t₀ + τ j) n a u ω = 0 := by
  simp only [simpleHolding_def]
  exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
    (fun (h : u ∈ Ioc (t₀ + τ j) (t₀ + τ (j + 1))) ↦ (hu.trans_lt (le_self_add.trans_lt h.1)).false)
    _

private lemma simpleGains_shift_add {Ω : Type*} (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    simpleGains (fun j ↦ t₀ + τ j) n a W (t₀ + t) ω =
      simpleGains τ n a (fun s ω' ↦ W (t₀ + s) ω' - W t₀ ω') t ω := by
  simp only [simpleGains_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [min_add_add_left, min_add_add_left]
  ring

private lemma itoIntegral_shift_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {G : ℝ≥0 → Ω → ℝ} (hG : BrownianIntegrable ℱ P G) (t₀ : ℝ≥0) :
    (hW.shift t₀).itoIntegral (fun s ω ↦ G (t₀ + s) ω) ≡ᵐ[P]
      fun t ω ↦ hW.itoIntegral G (t₀ + t) ω - hW.itoIntegral G t₀ ω := by
  have hprob := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.shift t₀
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ W (t₀ + s) ω - W t₀ ω
  have hc' : ∀ᵐ ω ∂P, Continuous (fun s ↦ W' s ω) :=
    hc.mono fun _ hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  let G' : ℝ≥0 → Ω → ℝ := fun s ω ↦ G (t₀ + s) ω
  have hG' : BrownianIntegrable (ℱ.comp (monotone_id.const_add t₀)) P G' :=
    BrownianIntegrable.shift_add hG t₀
  -- Step 1: Split `G` at `t₀` into pre-`t₀` and post-`t₀` parts.
  let G_before : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t₀ then G u ω else 0
  let G_after : ℝ≥0 → Ω → ℝ := fun u ω ↦ if t₀ < u then G u ω else 0
  have hG_before : BrownianIntegrable ℱ P G_before := hG.ite_le_const t₀
  have hG_after_eq : G_after = G - G_before := by
    ext u ω
    simp only [Pi.sub_apply, G_after, G_before]
    rcases lt_or_ge t₀ u with hlt | hle
    · rw [ite_eq_left hlt, ite_eq_right hlt.not_ge, sub_zero]
    · rw [ite_eq_right hle.not_gt, ite_eq_left hle, sub_self]
  have hG_after : BrownianIntegrable ℱ P G_after := hG_after_eq ▸ hG.sub hG_before
  have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.itoIntegral G (t₀ + t) ω -
      hW.itoIntegral G t₀ ω) :=
    (hW.ae_continuous_itoIntegral hc hG).mono fun _ hω ↦
      (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_itoIntegral hc' hG') hcont_rhs]
  intro t
  -- Step 2: Translate `L²`-approximating simple processes for `G'` to `[t₀, t₀ + t]`.
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hG'.exists_seq_simpleHolding_tendsto_eLpNorm
  let τ' (m j : ℕ) : ℝ≥0 := t₀ + τ m j
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Iic (n m)) := fun i hi j hj hij ↦
    add_le_add_right ((hτ m).monotoneOn hi hj hij) t₀
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (a m j) :=
    (MeasureTheory.Filtration.stronglyMeasurable_comp_iff ℱ (monotone_id.const_add t₀) (τ m j)).mp
      (ha m j hj)
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound
      ((ha m j hj).mono ((ℱ.comp (monotone_id.const_add t₀)).le _)).aestronglyMeasurable
      (C m) (.of_forall fun ω ↦ hb m j hj ω)
  have herr_after : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
      simpleHolding (τ' m) (n m) (a m) p.1 p.2 - G_after p.1 p.2) 2
      ((timeMeasure (t₀ + t)).prod P)) atTop (𝓝 0) := by
    let A : Set (ℝ≥0 × Ω) := Ioc t₀ (t₀ + t) ×ˢ (univ : Set Ω)
    have hA_meas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
    let φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun p ↦ (t₀ + p.1, p.2)
    have hφ_meas : Measurable φ :=
      ((measurableEmbedding_add_left_nnreal t₀).measurable.comp measurable_fst).prodMk
        measurable_snd
    have hnorm_eq (m : ℕ) :
        eLpNorm (fun p : ℝ≥0 × Ω ↦
            simpleHolding (τ' m) (n m) (a m) p.1 p.2 - G_after p.1 p.2) 2
          ((timeMeasure (t₀ + t)).prod P) =
        eLpNorm (fun p : ℝ≥0 × Ω ↦
            simpleHolding (τ m) (n m) (a m) p.1 p.2 - G' p.1 p.2) 2
          ((timeMeasure t).prod P) := by
      let F_m : ℝ≥0 × Ω → ℝ := fun p ↦
        simpleHolding (τ' m) (n m) (a m) p.1 p.2 - G_after p.1 p.2
      have hbi_m : BrownianIntegrable ℱ P (simpleHolding (τ' m) (n m) (a m)) :=
        brownianIntegrable_simpleHolding (ha' m) (ha₂ m)
      have hFm_aem : AEStronglyMeasurable F_m ((timeMeasure (t₀ + t)).prod P) :=
        ((hbi_m.sub hG_after).memLp_timeMeasure (t₀ + t)).aestronglyMeasurable
      have hInd : F_m =ᵐ[(timeMeasure (t₀ + t)).prod P] A.indicator F_m := by
        filter_upwards [ae_mem_Ioc_timeMeasure_prod P (t₀ + t)] with ⟨u, ω⟩ hu
        by_cases htu : t₀ < u
        · rw [indicator_of_mem (show (u, ω) ∈ A from ⟨⟨htu, hu.2⟩, trivial⟩)]
        · have hle : u ≤ t₀ := not_lt.mp htu
          rw [indicator_of_notMem (fun (h : (u, ω) ∈ A) ↦ htu h.1.1)]
          simp only [F_m, G_after, τ',
            simpleHolding_shift_eq_zero_of_le (τ m) (n m) (a m) hle ω, ite_eq_right htu, sub_self]
      have hrest : ((timeMeasure (t₀ + t)).prod P).restrict A =
          (nnvolume.restrict (Ioc t₀ (t₀ + t))).prod P := by
        dsimp only [A]
        rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
          Set.prod_inter_prod, inter_univ, inter_eq_left.mpr (Ioc_subset_Ioc_left zero_le)]
      have hmap_res := map_prod_add_left_timeMeasure P t₀ t
      rw [eLpNorm_congr_ae hInd, eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet,
        hrest, ← hmap_res,
        eLpNorm_map_measure (hFm_aem.mono_measure (by
          rw [hmap_res, timeMeasure_def, ← nnvolume_def]
          exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le) le_rfl)
            le_rfl)) hφ_meas.aemeasurable]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_mem_Ioc_timeMeasure_prod P t] with ⟨s, ω⟩ hs
      change simpleHolding (τ' m) (n m) (a m) (t₀ + s) ω - G_after (t₀ + s) ω =
        simpleHolding (τ m) (n m) (a m) s ω - G' s ω
      have hgt : t₀ < t₀ + s := lt_add_of_pos_right t₀ hs.1
      rw [simpleHolding_shift_add, show G_after (t₀ + s) ω = G' s ω by simp [G_after, G', hgt]]
    simpa only [hnorm_eq] using herr t
  -- Step 3: Identify the `L²` limits and subtract the pre-`t₀` integral.
  have h1 : hW'.itoIntegral G' t =ᵐ[P] hW.itoIntegral G_after (t₀ + t) :=
    ae_eq_of_tendsto_eLpNorm_two
      (fun m ↦ hW'.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
      (hW'.memLp_itoIntegral hc' hG' t)
      (hW.memLp_itoIntegral hc hG_after (t₀ + t))
      ((hW'.isBrownianItoIntegral_itoIntegral hc' hG').tendsto_simpleGains t n τ a
        (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))
      ((hW.isBrownianItoIntegral_itoIntegral hc hG_after).tendsto_simpleGains (t₀ + t)
        n τ' a hτ' ha' ha₂ herr_after |>.congr fun m ↦ by
        congr 1
        ext ω
        simp only [Pi.sub_apply]
        dsimp only [τ']
        rw [simpleGains_shift_add])
  filter_upwards [h1,
    (hW.itoIntegral_sub_indist hc hG hG_before).ae_eq_eval (t₀ + t),
    (hW.itoIntegral_indicator_Iic_indist hc hG t₀).ae_eq_eval (t₀ + t)] with ω hω1 hω2 hω3
  have hω2' : hW.itoIntegral G_after (t₀ + t) ω =
      hW.itoIntegral G (t₀ + t) ω - hW.itoIntegral G_before (t₀ + t) ω := by
    rw [hG_after_eq]; exact hω2
  have hω3' : hW.itoIntegral G_before (t₀ + t) ω = hW.itoIntegral G t₀ ω := by
    simpa only [min_eq_right (le_self_add : t₀ ≤ t₀ + t)] using hω3
  rw [hω1, hω2', hω3']

private lemma localItoIntegral_shift_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) (t₀ : ℝ≥0) :
    (hW.shift t₀).localItoIntegral (fun s ω ↦ H (t₀ + s) ω) ≡ᵐ[P]
      fun t ω ↦ hW.localItoIntegral H (t₀ + t) ω - hW.localItoIntegral H t₀ ω := by
  have hprob := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW' := hW.shift t₀
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ W (t₀ + s) ω - W t₀ ω
  have hc' : ∀ᵐ ω ∂P, Continuous (fun s ↦ W' s ω) :=
    hc.mono fun _ hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  let H' : ℝ≥0 → Ω → ℝ := fun s ω ↦ H (t₀ + s) ω
  have hH' : LocallyBrownianIntegrable (ℱ.comp (monotone_id.const_add t₀)) P H' :=
    LocallyBrownianIntegrable.shift_add hH t₀
  have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.localItoIntegral H (t₀ + t) ω -
      hW.localItoIntegral H t₀ ω) :=
    (hW.ae_continuous_localItoIntegral hc hH).mono fun _ hω ↦
      (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_localItoIntegral hc' hH') hcont_rhs]
  intro t
  -- Step 1: Shift the localizing sequence `τ` to `σ n = τ n - t₀` on
  -- `ℱ.comp (monotone_id.const_add t₀)`.
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let σ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := WithTop.map (fun u ↦ u - t₀) (τ n ω)
  have hσ_st (n : ℕ) : IsStoppingTime (ℱ.comp (monotone_id.const_add t₀)) (σ n) := by
    intro s
    have heq : {ω | σ n ω ≤ (s : WithTop ℝ≥0)} =
        {ω | τ n ω ≤ ((t₀ + s : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, σ]
      by_cases htop : τ n ω = ⊤
      · rw [htop, WithTop.map_top]
        exact ⟨fun h ↦ absurd h (WithTop.not_top_le_coe _),
          fun h ↦ absurd h (WithTop.not_top_le_coe _)⟩
      · have hu : ((τ n ω).untop htop : WithTop ℝ≥0) = τ n ω := WithTop.coe_untop _ htop
        rw [← hu, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact tsub_le_iff_left
    rw [heq, MeasureTheory.Filtration.comp_apply]
    exact (hτ_loc.isStoppingTime n) (t₀ + s)
  -- Step 2: Compare stopped integrands `H'σ n` and shifted `Hτ n` on `(0, T] × Ω`.
  let Hτ (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if (u : WithTop ℝ≥0) ≤ τ n ω then H u ω else 0
  let H'σ (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ σ n ω then H' s ω else 0
  have hH'σ_eq_pos (n : ℕ) {s : ℝ≥0} (hs : 0 < s) (ω : Ω) :
      H'σ n s ω = Hτ n (t₀ + s) ω := by
    by_cases htop : τ n ω = ⊤
    · simp only [H'σ, Hτ, H', σ, htop, WithTop.map_top, le_top, ↓reduceIte]
    · obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, τ n ω = u := ⟨(τ n ω).untop htop, (WithTop.coe_untop _ htop).symm⟩
      simp only [H'σ, Hτ, H', σ, hu, WithTop.map_coe, WithTop.coe_le_coe]
      have hiff : s ≤ u - t₀ ↔ t₀ + s ≤ u := by
        constructor
        · intro hle
          have hpos : 0 < u - t₀ := hs.trans_le hle
          have htu : t₀ ≤ u := (tsub_pos_iff_lt.mp hpos).le
          exact (le_tsub_iff_left htu).mp hle
        · intro hle
          exact (le_tsub_iff_left (le_self_add.trans hle)).mpr hle
      by_cases h1 : s ≤ u - t₀
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hH'σ_ae (n : ℕ) (T : ℝ≥0) :
      Function.uncurry (H'σ n) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ Hτ n (t₀ + s) ω) := by
    filter_upwards [ae_mem_Ioc_timeMeasure_prod P T] with ⟨s, ω⟩ hs
    exact hH'σ_eq_pos n hs.1 ω
  have hH'σ_bi (n : ℕ) :
      BrownianIntegrable (ℱ.comp (monotone_id.const_add t₀)) P (H'σ n) := by
    refine (BrownianIntegrable.shift_add (hτ_bi n) t₀).congr
      (hH'.isStronglyPredictable.ite_le (hσ_st n)) fun T ↦ ?_
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def, Hτ]
      using (hH'σ_ae n T).symm
  -- Step 3: Paste the stopped Brownian Itô-integral identities above `t₀ + t < τ n ω`.
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ (hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc' hH'
      (hσ_st n) (hH'σ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hW'.itoIntegral_congr_indist hc' (hH'σ_bi n)
      (BrownianIntegrable.shift_add (hτ_bi n) t₀).isStronglyPredictable
      (hH'σ_ae n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (itoIntegral_shift_indist hW hc (hτ_bi n) t₀).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval (t₀ + t),
    ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval t₀]
    with ω htop hstop' hcongr hsh hstop_tt hstop_0
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top (t₀ + t)))).exists
  have ht_σ : (t : WithTop ℝ≥0) ≤ σ n ω := by
    dsimp only [σ]
    by_cases htop' : τ n ω = ⊤
    · rw [htop', WithTop.map_top]
      exact le_top
    · obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, τ n ω = u :=
        ⟨(τ n ω).untop htop', (WithTop.coe_untop _ htop').symm⟩
      rw [hu, WithTop.coe_lt_coe] at hn
      rw [hu, WithTop.map_coe, WithTop.coe_le_coe]
      exact (le_tsub_iff_left (le_self_add.trans hn.le)).mpr hn.le
  have ht0_τ : (t₀ : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr le_self_add).trans hn.le
  have hs1 := hstop' n
  rw [_root_.MeasureTheory.stoppedProcess_eq_of_le ht_σ] at hs1
  have hs2 := hcongr n
  have hs3 := hsh n
  have hs4 := hstop_tt n
  rw [_root_.MeasureTheory.stoppedProcess_eq_of_le hn.le] at hs4
  have hs5 := hstop_0 n
  rw [_root_.MeasureTheory.stoppedProcess_eq_of_le ht0_τ] at hs5
  change hW'.localItoIntegral H' t ω =
    hW.localItoIntegral H (t₀ + t) ω - hW.localItoIntegral H t₀ ω
  rw [hs1, hs2, hs3, hs4, hs5]

end ShiftIntegralHelpers

/-- **Time-shift additivity of `multiLocalItoIntegral`**: shifting both the filtered independent
Brownian family and the integrands by `t₀ : ℝ≥0` yields a localized multidimensional Itô integral
`P`-indistinguishable from
`t ↦ multiLocalItoIntegral hB H (t₀ + t) - multiLocalItoIntegral hB H t₀`. -/
theorem IsFilteredIndepPreBrownian.multiLocalItoIntegral_shift_indist
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (t₀ : ℝ≥0) :
    multiLocalItoIntegral (IsFilteredIndepPreBrownian.shift hB t₀)
        (fun i s ω ↦ H i (t₀ + s) ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hB H (t₀ + t) ω - multiLocalItoIntegral hB H t₀ ω := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦
    localItoIntegral_shift_indist (hB.coord_isFilteredPreBrownianReal i) (hc i) (hH i) t₀]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hω i t

/-- **Time-shift invariance of `IsFilteredMultiItoProcess`**: shifting a filtered multi-Brownian
Itô process `(X, X₀, a, b)` by a deterministic starting time `t₀ : ℝ≥0` produces an
`IsFilteredMultiItoProcess` on the shifted filtration `ℱ.comp (monotone_id.const_add t₀)`
driven by the post-`t₀` Brownian increments `s ↦ B i (t₀ + s) - B i t₀`, with initial value `X t₀`,
drift `s ↦ a (t₀ + s)`, and diffusions `i s ↦ b i (t₀ + s)`. -/
theorem IsFilteredMultiItoProcess.shift {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsFilteredMultiItoProcess ℱ B P X X₀ a b) (t₀ : ℝ≥0) :
    IsFilteredMultiItoProcess (ℱ.comp (monotone_id.const_add t₀))
      (fun i s ω ↦ B i (t₀ + s) ω - B i t₀ ω) P
      (fun s ω ↦ X (t₀ + s) ω) (X t₀) (fun s ω ↦ a (t₀ + s) ω)
      (fun i s ω ↦ b i (t₀ + s) ω) := by
  have hB := hX.isFilteredIndepPreBrownian
  refine ⟨IsFilteredIndepPreBrownian.shift hB t₀,
    fun i ↦ (hX.ae_continuous_B i).mono fun _ hω ↦
      (hω.comp (continuous_const.add continuous_id)).sub continuous_const,
    MeasureTheory.IsStronglyPredictable.shift_add hX.isStronglyPredictable_X t₀,
    hX.ae_continuous_X.mono fun _ hω ↦ hω.comp (continuous_const.add continuous_id),
    MeasureTheory.IsStronglyPredictable.shift_add hX.isStronglyPredictable_drift t₀,
    hX.ae_integrableOn_drift.mono fun ω hω T ↦ integrableOn_shift_add_iff.mpr
      ((hω (t₀ + T)).mono_set (Ioc_subset_Ioc_left zero_le)),
    fun i ↦ LocallyBrownianIntegrable.shift_add (hX.locallyBrownianIntegrable_diff i) t₀, ?_⟩
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
    IsFilteredIndepPreBrownian.multiLocalItoIntegral_shift_indist hB hX.ae_continuous_B
      hX.locallyBrownianIntegrable_diff t₀] with ω hXω hia hmi t
  have hsplit : ∫ u in Ioc 0 (t₀ + t), a u ω ∂nnvolume =
      (∫ u in Ioc 0 t₀, a u ω ∂nnvolume) + ∫ u in Ioc t₀ (t₀ + t), a u ω ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le le_self_add]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hia (t₀ + t)).mono_set (Ioc_subset_Ioc_right le_self_add))
      ((hia (t₀ + t)).mono_set (Ioc_subset_Ioc_left zero_le))
  rw [hXω (t₀ + t), hXω t₀, hsplit, integral_Ioc_shift_add (fun u ↦ a u ω), hmi t]
  ring

end ProbabilityTheory

end PaperLib

end
end
