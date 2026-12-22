module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.NakadaExtension
public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
import PaperLib.Dynamics.Ergodic.BilateralExtension
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Ergodicity of Nakada's Natural Extension and Jager's Equidistribution Theorem

This module proves ergodicity of Nakada's planar natural extension
`(\Omega, \bar\nu_G, \mathcal{G})` and establishes Jager's almost-sure equidistribution theorem
for the `\mathcal{G}`-orbits of the basepoints `(x, 0)`:

- Defines the symmetric backward Nakada map `nakadaInvMap`, the full-measure bijective irrational
  core `nakadaIrrDomain = ((0, 1) \ ℚ)^2`, and the measurable equivalence `nakadaIrrEquiv`
  agreeing `\bar\nu_G`-almost everywhere with `nakadaMap`.
- Constructs a measure-preserving isomorphism between `(\Omega, \bar\nu_G, \mathcal{G})` and
  Rokhlin's bilateral natural extension
  `(BilateralExtension gaussMap, bilateralShift gaussMap)` to deduce
  `Ergodic nakadaMap nakadaMeasure` from `ergodic_gaussMap`.
- Proves exponential 2-step contraction
  `|\mathcal{G}^n(x, y).2 - \mathcal{G}^n(x, 0).2| ≤ (1 / 2) ^ (n / 2)` along irrational
  basepoints and combines this with `ae_tendsto_perturbed_occupationMeasure_map_of_ergodic`
  to prove Jager's theorem: for Lebesgue-a.e. `x ∈ [0, 1)`, the empirical occupation measures of
  `t ↦ \mathcal{G}^t(x, 0)` converge weakly to `\bar\nu_G`, hitting indicators converge to
  `\bar\nu_G.real Δ` for every `\bar\nu_G`-continuity set `Δ`, and cumulative first-return times
  satisfy `j_n(Δ, (x, 0)) / n → 1 / \bar\nu_G.real Δ`.

## Main declarations

- **Backward map, irrational core, and ergodicity**: `GenContFract.nakadaInvMap`,
  `GenContFract.nakadaInvMap_def`, `GenContFract.nakadaInvMap_of_ne_zero`,
  `GenContFract.measurable_nakadaInvMap`, `GenContFract.nakadaIrrDomain`,
  `GenContFract.nakadaIrrDomain_def`, `GenContFract.measurableSet_nakadaIrrDomain`,
  `GenContFract.nakadaIrrDomain_subset_nakadaDomain`,
  `GenContFract.nakadaMeasure_nakadaIrrDomain_compl`,
  `GenContFract.nakadaMap_mem_nakadaIrrDomain`, `GenContFract.nakadaInvMap_mem_nakadaIrrDomain`,
  `GenContFract.nakadaInvMap_nakadaMap_of_mem`, `GenContFract.nakadaMap_nakadaInvMap_of_mem`,
  `GenContFract.nakadaIrrEquiv`, `GenContFract.nakadaIrrEquiv_ae_eq_nakadaMap`,
  `GenContFract.measurePreserving_nakadaInvMap`, `GenContFract.ergodic_nakadaMap`.
- **Jager's equidistribution and return-time asymptotics**: `GenContFract.nakadaReturnTimeSum`,
  `GenContFract.nakadaReturnTimeSum_zero`, `GenContFract.nakadaReturnTimeSum_succ`,
  `GenContFract.ae_tendsto_birkhoffAverage_nakadaMap_zero`,
  `GenContFract.ae_tendsto_indicator_nakadaMap_zero_of_null_frontier`,
  `GenContFract.ae_tendsto_nakadaReturnTimeSum_div`.
- **Witnesses**: `GenContFract.nakadaMap_ergodic_separation_witness`,
  `GenContFract.nakadaEquidistribution_rectangle_witness`.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### 1. Backward Nakada Map, Full-Measure Irrational Core, and Ergodicity -/

section ErgodicitySection

/-- Formal backward Nakada map `𝒢⁻¹ : ℝ × ℝ → ℝ × ℝ`, defined symmetrically via coordinate swap:
`nakadaInvMap z = Prod.swap (nakadaMap (Prod.swap z))`. -/
noncomputable def nakadaInvMap (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.swap (nakadaMap (Prod.swap z))

/-- Definitional unfolding of `GenContFract.nakadaInvMap`. -/
theorem nakadaInvMap_def (z : ℝ × ℝ) :
    nakadaInvMap z = Prod.swap (nakadaMap (Prod.swap z)) := rfl

/-- Coordinate formula for `nakadaInvMap (x, y)` when `y ≠ 0`. -/
theorem nakadaInvMap_of_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    nakadaInvMap (x, y) = (((gaussDigit y : ℝ) + x)⁻¹, gaussMap y) := by
  simp [nakadaInvMap, nakadaMap_of_ne_zero hy]

/-- Global Borel measurability of `nakadaInvMap`. -/
theorem measurable_nakadaInvMap : Measurable nakadaInvMap :=
  measurable_swap.comp (measurable_nakadaMap.comp measurable_swap)

/-- The full-measure bijective core `Ω_irr = ((0, 1) \ ℚ) × ((0, 1) \ ℚ)` of irrational pairs in
the interior of `nakadaDomain`. -/
def nakadaIrrDomain : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ Irrational z.1 ∧ Irrational z.2}

/-- Definitional unfolding of `GenContFract.nakadaIrrDomain`. -/
theorem nakadaIrrDomain_def : nakadaIrrDomain =
    {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ Irrational z.1 ∧ Irrational z.2} :=
  rfl

private lemma measurableSet_irrational : MeasurableSet {x : ℝ | Irrational x} := by
  have hcomp : {x : ℝ | Irrational x}ᶜ = Set.range (Rat.cast : ℚ → ℝ) := by
    ext x
    simp [Irrational, eq_comm]
  rw [← MeasurableSet.compl_iff, hcomp]
  exact (Set.countable_range (Rat.cast : ℚ → ℝ)).measurableSet

/-- Borel measurability of `nakadaIrrDomain`. -/
theorem measurableSet_nakadaIrrDomain : MeasurableSet nakadaIrrDomain := by
  have heq : nakadaIrrDomain =
      (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x}) ×ˢ (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x}) := by
    ext ⟨x, y⟩
    simp only [nakadaIrrDomain_def, mem_ofPred_eq, mem_prod, mem_inter_iff]
    tauto
  rw [heq]
  exact (measurableSet_Ioo.inter measurableSet_irrational).prod
    (measurableSet_Ioo.inter measurableSet_irrational)

/-- Inclusion `nakadaIrrDomain ⊆ nakadaDomain`. -/
theorem nakadaIrrDomain_subset_nakadaDomain : nakadaIrrDomain ⊆ nakadaDomain := fun _ hz ↦
  ⟨Ioo_subset_Ico_self hz.1, Ioo_subset_Icc_self hz.2.1⟩

private lemma volume_irrational_compl : (volume : Measure ℝ) {x : ℝ | ¬ Irrational x} = 0 := by
  have heq : {x : ℝ | ¬ Irrational x} = Set.range (Rat.cast : ℚ → ℝ) := by
    ext x; simp [Irrational, eq_comm]
  rw [heq]
  exact (Set.countable_range _).measure_zero volume

/-- `nakadaIrrDomainᶜ` has `nakadaMeasure` zero. -/
theorem nakadaMeasure_nakadaIrrDomain_compl : nakadaMeasure nakadaIrrDomainᶜ = 0 := by
  have h01 : (volume : Measure ℝ) {0, 1} = 0 :=
    ((Set.countable_singleton 1).insert 0).measure_zero volume
  have hsub : nakadaIrrDomainᶜ ∩ nakadaDomain ⊆
      ({0} ×ˢ Icc (0 : ℝ) 1) ∪ (Ico (0 : ℝ) 1 ×ˢ {0, 1}) ∪
        ({x : ℝ | ¬ Irrational x} ×ˢ Icc (0 : ℝ) 1) ∪
        (Ico (0 : ℝ) 1 ×ˢ {x : ℝ | ¬ Irrational x}) := by
    rintro ⟨x, y⟩ ⟨hnot, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    by_cases hx_zero : x = 0
    · left; left; left; exact ⟨hx_zero, hy0, hy1⟩
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx0 (Ne.symm hx_zero), hx1⟩
    by_cases hy_zero : y = 0
    · left; left; right; exact ⟨⟨hx0, hx1⟩, Or.inl hy_zero⟩
    by_cases hy_one : y = 1
    · left; left; right; exact ⟨⟨hx0, hx1⟩, Or.inr hy_one⟩
    have hy_oo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hy0 (Ne.symm hy_zero), lt_of_le_of_ne hy1 hy_one⟩
    by_cases hirr1 : Irrational x
    · right
      refine ⟨⟨hx0, hx1⟩, fun hirr2 ↦ hnot ⟨hx_oo, hy_oo, hirr1, hirr2⟩⟩
    · left; right
      exact ⟨hirr1, hy0, hy1⟩
  have hvol : volume (nakadaIrrDomainᶜ ∩ nakadaDomain) = 0 := by
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, h01, mul_zero]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_irrational_compl, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_irrational_compl, mul_zero]
  exact nakadaMeasure_eq_zero_iff.mpr hvol

/-- `nakadaMap` preserves `nakadaIrrDomain`. -/
theorem nakadaMap_mem_nakadaIrrDomain {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    nakadaMap z ∈ nakadaIrrDomain := by
  rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hirrx, hirry⟩
  have hx_ne : z.1 ≠ 0 := hx0.ne'
  have hdig : (1 : ℝ) ≤ gaussDigit z.1 := by
    have h1 : (1 : ℤ) ≤ gaussDigit z.1 := by
      rw [gaussDigit_eq_floor_inv, Int.le_floor]
      exact_mod_cast ((one_lt_inv₀ hx0).mpr hx1).le
    exact_mod_cast h1
  have hirr_gm : Irrational (gaussMap z.1) := Irrational.gaussMap hirrx
  have hirr_snd : Irrational (((gaussDigit z.1 : ℝ) + z.2)⁻¹) :=
    (hirry.intCast_add (gaussDigit z.1)).inv
  rw [show nakadaMap z = nakadaMap (z.1, z.2) by rfl, nakadaMap_of_ne_zero hx_ne]
  refine ⟨⟨lt_of_le_of_ne (gaussMap_mem_Ico z.1).1 (Ne.symm hirr_gm.ne_zero),
    (gaussMap_mem_Ico z.1).2⟩, ?_, hirr_gm, hirr_snd⟩
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- `nakadaInvMap` preserves `nakadaIrrDomain`. -/
theorem nakadaInvMap_mem_nakadaIrrDomain {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    nakadaInvMap z ∈ nakadaIrrDomain := by
  have hswap : Prod.swap z ∈ nakadaIrrDomain := ⟨hz.2.1, hz.1, hz.2.2.2, hz.2.2.1⟩
  have hmap := nakadaMap_mem_nakadaIrrDomain hswap
  exact ⟨hmap.2.1, hmap.1, hmap.2.2.2, hmap.2.2.1⟩

/-- Left-inverse identity `nakadaInvMap (nakadaMap z) = z` on `nakadaIrrDomain`. -/
theorem nakadaInvMap_nakadaMap_of_mem {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    nakadaInvMap (nakadaMap z) = z := by
  rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, _, _⟩
  have hx_ne : z.1 ≠ 0 := hx0.ne'
  have hdig : (1 : ℝ) ≤ gaussDigit z.1 := by
    have h1 : (1 : ℤ) ≤ gaussDigit z.1 := by
      rw [gaussDigit_eq_floor_inv, Int.le_floor]
      exact_mod_cast ((one_lt_inv₀ hx0).mpr hx1).le
    exact_mod_cast h1
  have hy'_pos : (((gaussDigit z.1 : ℝ) + z.2)⁻¹) ≠ 0 := by positivity
  rw [show nakadaMap z = nakadaMap (z.1, z.2) by rfl, nakadaMap_of_ne_zero hx_ne,
    nakadaInvMap_of_ne_zero hy'_pos]
  have hgd : gaussDigit (((gaussDigit z.1 : ℝ) + z.2)⁻¹) = gaussDigit z.1 := by
    simpa [gaussBranch_eq_inv] using gaussDigit_gaussBranch (gaussDigit z.1) hy0.le hy1
  have hgm : gaussMap (((gaussDigit z.1 : ℝ) + z.2)⁻¹) = z.2 := by
    simpa [gaussBranch_eq_inv] using gaussMap_gaussBranch (gaussDigit z.1) hy0.le hy1
  ext <;> simp [hgd, hgm]

/-- Right-inverse identity `nakadaMap (nakadaInvMap z) = z` on `nakadaIrrDomain`. -/
theorem nakadaMap_nakadaInvMap_of_mem {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    nakadaMap (nakadaInvMap z) = z := by
  have hswap : Prod.swap z ∈ nakadaIrrDomain := ⟨hz.2.1, hz.1, hz.2.2.2, hz.2.2.1⟩
  have h := congrArg Prod.swap (nakadaInvMap_nakadaMap_of_mem hswap)
  simpa [nakadaInvMap] using h

/-- Measurable equivalence agreeing with `nakadaMap` on the full-measure core `nakadaIrrDomain`
and equal to the identity outside `nakadaIrrDomain`. -/
noncomputable def nakadaIrrEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun z := @ite _ (z ∈ nakadaIrrDomain) (Classical.dec _) (nakadaMap z) z
  invFun z := @ite _ (z ∈ nakadaIrrDomain) (Classical.dec _) (nakadaInvMap z) z
  left_inv z := by
    classical
    by_cases hz : z ∈ nakadaIrrDomain
    · simp only [hz, ↓reduceIte, nakadaMap_mem_nakadaIrrDomain hz,
        nakadaInvMap_nakadaMap_of_mem hz]
    · simp only [hz, ↓reduceIte]
  right_inv z := by
    classical
    by_cases hz : z ∈ nakadaIrrDomain
    · simp only [hz, ↓reduceIte, nakadaInvMap_mem_nakadaIrrDomain hz,
        nakadaMap_nakadaInvMap_of_mem hz]
    · simp only [hz, ↓reduceIte]
  measurable_toFun := by
    classical
    exact Measurable.ite measurableSet_nakadaIrrDomain measurable_nakadaMap measurable_id
  measurable_invFun := by
    classical
    exact Measurable.ite measurableSet_nakadaIrrDomain measurable_nakadaInvMap measurable_id

/-- `nakadaIrrEquiv` agrees `nakadaMeasure`-almost everywhere with `nakadaMap`. -/
theorem nakadaIrrEquiv_ae_eq_nakadaMap :
    (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) =ᵐ[nakadaMeasure] nakadaMap := by
  have hnull : nakadaMeasure {z | nakadaIrrEquiv z ≠ nakadaMap z} = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) nakadaMeasure_nakadaIrrDomain_compl
    intro hmem
    exact hz (by
      simp only [nakadaIrrEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hmem, ↓reduceIte])
  exact ae_iff.mpr hnull

/-- `nakadaInvMap` preserves `nakadaMeasure`. -/
theorem measurePreserving_nakadaInvMap :
    MeasurePreserving nakadaInvMap nakadaMeasure nakadaMeasure := by
  refine ⟨measurable_nakadaInvMap, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_nakadaInvMap hB,
    ← measurePreserving_nakadaMap.measure_preimage (measurable_nakadaInvMap hB).nullMeasurableSet]
  have hae : nakadaMap ⁻¹' (nakadaInvMap ⁻¹' B) =ᵐ[nakadaMeasure] B := by
    have hdiff : {z | ¬(z ∈ nakadaMap ⁻¹' (nakadaInvMap ⁻¹' B) ↔ z ∈ B)} ⊆
        nakadaIrrDomainᶜ := fun z hz hmem ↦ by
      apply hz
      change nakadaInvMap (nakadaMap z) ∈ B ↔ z ∈ B
      rw [nakadaInvMap_nakadaMap_of_mem hmem]
    exact ae_iff.mpr (measure_mono_null hdiff nakadaMeasure_nakadaIrrDomain_compl)
  exact measure_congr hae

private noncomputable def nakadaToBilateralSeq (z : ℝ × ℝ) (k : ℤ) : ℝ :=
  @ite _ (z ∈ nakadaIrrDomain) (Classical.dec _)
    (match k with
    | Int.ofNat n => gaussMap^[n] z.1
    | Int.negSucc m => (nakadaInvMap^[m + 1] z).1)
    0

private lemma nakadaInvMap_iterate_mem {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) (k : ℕ) :
    nakadaInvMap^[k] z ∈ nakadaIrrDomain := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact nakadaInvMap_mem_nakadaIrrDomain ih

private lemma nakadaToBilateral_orbit (z : ℝ × ℝ) (k : ℤ) :
    gaussMap (nakadaToBilateralSeq z k) = nakadaToBilateralSeq z (k + 1) := by
  classical
  by_cases hz : z ∈ nakadaIrrDomain
  · simp only [nakadaToBilateralSeq, hz, ↓reduceIte]
    cases k with
    | ofNat n =>
      have hsucc : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
      rw [hsucc]
      exact (Function.iterate_succ_apply' gaussMap n z.1).symm
    | negSucc m =>
      cases m with
      | zero =>
        change gaussMap (nakadaInvMap z).1 = gaussMap^[0] z.1
        have hy_ne : z.2 ≠ 0 := hz.2.1.1.ne'
        rw [show (gaussMap^[0] z.1) = z.1 by rfl, show z = (z.1, z.2) by rfl,
          nakadaInvMap_of_ne_zero hy_ne]
        simpa [gaussBranch_eq_inv] using
          gaussMap_gaussBranch (gaussDigit z.2) hz.1.1.le hz.1.2
      | succ m =>
        have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        rw [hsucc]
        let w : ℝ × ℝ := nakadaInvMap^[m + 1] z
        have hw : w ∈ nakadaIrrDomain := nakadaInvMap_iterate_mem hz (m + 1)
        have hstep : nakadaInvMap^[m + 2] z = nakadaInvMap w :=
          Function.iterate_succ_apply' nakadaInvMap (m + 1) z
        change gaussMap ((nakadaInvMap^[m + 2] z).1) = w.1
        rw [hstep]
        have hwy : w.2 ≠ 0 := hw.2.1.1.ne'
        rw [show w = (w.1, w.2) by rfl, nakadaInvMap_of_ne_zero hwy]
        have hleft := gaussMap_gaussBranch (gaussDigit w.2) hw.1.1.le hw.1.2
        rw [gaussBranch_eq_inv] at hleft
        exact hleft
  · simp [nakadaToBilateralSeq, hz, gaussMap_zero]

private noncomputable def nakadaToBilateral (z : ℝ × ℝ) : BilateralExtension (gaussMap : ℝ → ℝ) :=
  ⟨nakadaToBilateralSeq z, nakadaToBilateral_orbit z⟩

private lemma measurable_nakadaToBilateral : Measurable nakadaToBilateral := by
  classical
  refine Measurable.subtype_mk (Measurable.of_eval fun k ↦ ?_)
  have heq : (fun z : ℝ × ℝ ↦ nakadaToBilateralSeq z k) =
      fun z ↦ if z ∈ nakadaIrrDomain then
        (match k with
        | Int.ofNat n => gaussMap^[n] z.1
        | Int.negSucc m => (nakadaInvMap^[m + 1] z).1)
      else 0 := rfl
  rw [heq]
  refine Measurable.ite measurableSet_nakadaIrrDomain ?_ measurable_const
  cases k with
  | ofNat n => exact (measurable_gaussMap.iterate n).comp measurable_fst
  | negSucc m => exact measurable_fst.comp (measurable_nakadaInvMap.iterate (m + 1))

private lemma map_nakadaToBilateral :
    nakadaMeasure.map nakadaToBilateral =
      bilateralExtensionMeasure measurePreserving_gaussMap := by
  have hprob : IsProbabilityMeasure (nakadaMeasure.map nakadaToBilateral) :=
    (Measure.isProbabilityMeasure_map_iff measurable_nakadaToBilateral.aemeasurable).mpr
      inferInstance
  refine bilateralExtensionMeasure_unique measurePreserving_gaussMap fun k hk ↦ ?_
  rw [Measure.map_map (measurable_bilateralProj (gaussMap : ℝ → ℝ) k) measurable_nakadaToBilateral]
  cases k with
  | ofNat n =>
    change (n : ℤ) ≤ 0 at hk
    have hk0 : n = 0 := by omega
    subst hk0
    have hae : (bilateralProj (gaussMap : ℝ → ℝ) 0 ∘ nakadaToBilateral) =ᵐ[nakadaMeasure]
        Prod.fst := by
      have hsub : {z | (bilateralProj (gaussMap : ℝ → ℝ) 0 ∘ nakadaToBilateral) z ≠ z.1} ⊆
          nakadaIrrDomainᶜ := fun z hz hmem ↦
        hz (by simp [nakadaToBilateral, nakadaToBilateralSeq, hmem])
      exact ae_iff.mpr (measure_mono_null hsub nakadaMeasure_nakadaIrrDomain_compl)
    rw [show (Int.ofNat 0 : ℤ) = 0 from rfl, Measure.map_congr hae,
      measurePreserving_fst_nakadaMeasure.map_eq]
  | negSucc m =>
    have hae : (bilateralProj (gaussMap : ℝ → ℝ) (Int.negSucc m) ∘ nakadaToBilateral) =ᵐ[
        nakadaMeasure] (fun z ↦ (nakadaInvMap^[m + 1] z).1) := by
      have hsub : {z | (bilateralProj (gaussMap : ℝ → ℝ) (Int.negSucc m) ∘ nakadaToBilateral) z ≠
          (nakadaInvMap^[m + 1] z).1} ⊆ nakadaIrrDomainᶜ := fun z hz hmem ↦
        hz (by simp [nakadaToBilateral, nakadaToBilateralSeq, hmem])
      exact ae_iff.mpr (measure_mono_null hsub nakadaMeasure_nakadaIrrDomain_compl)
    rw [Measure.map_congr hae]
    have hcomp : (fun z ↦ (nakadaInvMap^[m + 1] z).1) = Prod.fst ∘ nakadaInvMap^[m + 1] := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_nakadaInvMap.iterate (m + 1)),
      (measurePreserving_nakadaInvMap.iterate (m + 1)).map_eq,
      measurePreserving_fst_nakadaMeasure.map_eq]

private def bilateralIrrSet : Set (BilateralExtension (gaussMap : ℝ → ℝ)) :=
  {ω | ∀ k : ℤ, ω.val k ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ω.val k)}

private lemma measurableSet_bilateralIrrSet : MeasurableSet bilateralIrrSet := by
  have heq : bilateralIrrSet =
      ⋂ k : ℤ, bilateralProj (gaussMap : ℝ → ℝ) k ⁻¹'
        (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x}) := by
    ext ω
    simp only [bilateralIrrSet, mem_ofPred_eq, mem_iInter, mem_preimage, mem_inter_iff]
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    (measurable_bilateralProj (gaussMap : ℝ → ℝ) k)
      (measurableSet_Ioo.inter measurableSet_irrational)

private noncomputable def bilateralDigit (ω : BilateralExtension (gaussMap : ℝ → ℝ)) (n : ℕ) : ℕ :=
  if n = 0 then 0 else cfDigit (ω.val (-(n : ℤ))) 1

private noncomputable def bilateralToNakada (ω : BilateralExtension (gaussMap : ℝ → ℝ)) : ℝ × ℝ :=
  @ite _ (ω ∈ bilateralIrrSet) (Classical.dec _) (ω.val 0, infEvalInt 0 (bilateralDigit ω)) (0, 0)

private lemma measurable_bilateralDigit (n : ℕ) :
    Measurable fun ω : BilateralExtension (gaussMap : ℝ → ℝ) ↦ bilateralDigit ω n := by
  by_cases hn : n = 0
  · subst hn; simp [bilateralDigit, measurable_const]
  · simp only [bilateralDigit, hn, ↓reduceIte]
    have heq : (fun ω : BilateralExtension (gaussMap : ℝ → ℝ) ↦ cfDigit (ω.val (-(n : ℤ))) 1) =
        fun ω ↦ (gaussDigit (bilateralProj (gaussMap : ℝ → ℝ) (-(n : ℤ)) ω)).toNat := by
      ext ω
      rw [cfDigit_succ, Function.iterate_zero_apply, bilateralProj_def]
    rw [heq]
    exact (measurable_from_top (α := ℤ) (β := ℕ) (f := Int.toNat)).comp
      (measurable_gaussDigit.comp (measurable_bilateralProj (gaussMap : ℝ → ℝ) _))

private lemma measurable_cfDenSeq_bilateralDigit (k : ℕ) :
    Measurable fun ω : BilateralExtension (gaussMap : ℝ → ℝ) ↦ cfDenSeq (bilateralDigit ω) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [measurable_const]
  | one => simp [cfDenSeq_one, measurable_bilateralDigit 1]
  | more k ih0 ih1 =>
    simp_rw [cfDenSeq_add_two]
    exact ((measurable_bilateralDigit (k + 2)).mul ih1).add ih0

private lemma measurable_cfNumSeqInt_bilateralDigit (k : ℕ) :
    Measurable fun ω : BilateralExtension (gaussMap : ℝ → ℝ) ↦
      cfNumSeqInt 0 (bilateralDigit ω) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [measurable_const]
  | one => simp [measurable_const]
  | more k ih0 ih1 =>
    simp_rw [cfNumSeqInt_add_two]
    exact ((measurable_from_top.comp (measurable_bilateralDigit (k + 2))).mul ih1).add ih0

private lemma one_le_bilateralDigit {ω : BilateralExtension (gaussMap : ℝ → ℝ)}
    (hω : ω ∈ bilateralIrrSet) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bilateralDigit ω n := by
  have hn0 : n ≠ 0 := by omega
  simp only [bilateralDigit, hn0, ↓reduceIte, cfDigit_succ, Function.iterate_zero_apply]
  have hmem := (hω (-(n : ℤ))).1
  have h1 : (1 : ℤ) ≤ gaussDigit (ω.val (-(n : ℤ))) := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]
    exact_mod_cast ((one_lt_inv₀ hmem.1).mpr hmem.2).le
  omega

private lemma measurable_bilateralToNakada : Measurable bilateralToNakada := by
  classical
  have heq : bilateralToNakada = fun ω ↦
      (if ω ∈ bilateralIrrSet then ω.val 0 else 0,
       if ω ∈ bilateralIrrSet then infEvalInt 0 (bilateralDigit ω) else 0) := by
    ext ω <;> by_cases hω : ω ∈ bilateralIrrSet <;> simp [bilateralToNakada, hω]
  rw [heq]
  refine Measurable.prodMk
    (Measurable.ite measurableSet_bilateralIrrSet
      (measurable_bilateralProj (gaussMap : ℝ → ℝ) 0) measurable_const)
    ?_
  let approx : ℕ → BilateralExtension (gaussMap : ℝ → ℝ) → ℝ := fun N ω ↦
    if ω ∈ bilateralIrrSet then
      (cfNumSeqInt 0 (bilateralDigit ω) N : ℝ) / cfDenSeq (bilateralDigit ω) N
    else 0
  have happrox_meas : ∀ N, Measurable (approx N) := fun N ↦ by
    refine Measurable.ite measurableSet_bilateralIrrSet ?_ measurable_const
    exact (measurable_from_top.comp (measurable_cfNumSeqInt_bilateralDigit N)).div
      (measurable_from_top.comp (measurable_cfDenSeq_bilateralDigit N))
  have htend : ∀ ω, Tendsto (fun N ↦ approx N ω) atTop
      (𝓝 (if ω ∈ bilateralIrrSet then infEvalInt 0 (bilateralDigit ω) else 0)) := fun ω ↦ by
    by_cases hω : ω ∈ bilateralIrrSet
    · simp only [approx, hω, ↓reduceIte]
      have hd : ∀ j, 1 ≤ j → 1 ≤ bilateralDigit ω j := fun j hj ↦ one_le_bilateralDigit hω hj
      have hcongr : ∀ N,
          (cfNumSeqInt 0 (bilateralDigit ω) N : ℝ) / cfDenSeq (bilateralDigit ω) N =
            finEvalInt 0 (bilateralDigit ω) N := fun N ↦
        (finEvalInt_eq_div 0 fun j hj _ ↦ hd j hj).symm
      simp_rw [hcongr]
      exact tendsto_finEvalInt 0 hd
    · simp only [approx, hω, ↓reduceIte]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

private lemma nakadaInvMap_iterate_snd {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) (k : ℕ) :
    (nakadaInvMap^[k] z).2 = gaussMap^[k] z.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw := nakadaInvMap_iterate_mem hz k
    have hwy : (nakadaInvMap^[k] z).2 ≠ 0 := hw.2.1.1.ne'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show nakadaInvMap^[k] z = ((nakadaInvMap^[k] z).1, (nakadaInvMap^[k] z).2) by rfl,
      nakadaInvMap_of_ne_zero hwy, ih]

private lemma infEvalInt_zero_congr {a b : ℕ → ℕ} (hab : ∀ n, 1 ≤ n → a n = b n)
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) : infEvalInt 0 a = infEvalInt 0 b := by
  have hb : ∀ n, 1 ≤ n → 1 ≤ b n := fun n hn ↦ by rw [← hab n hn]; exact ha n hn
  have hfin : finEvalInt 0 a = finEvalInt 0 b := funext fun N ↦ by
    rw [finEvalInt_def, finEvalInt_def]
    congr 1
    exact List.map_congr_left fun i _ ↦ hab (i + 1) (Nat.succ_pos i)
  have ht1 := tendsto_finEvalInt 0 ha
  have ht2 := tendsto_finEvalInt 0 hb
  rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma bilateralToNakada_nakadaToBilateral {z : ℝ × ℝ} (hz : z ∈ nakadaIrrDomain) :
    bilateralToNakada (nakadaToBilateral z) = z := by
  have hmem : nakadaToBilateral z ∈ bilateralIrrSet := fun k ↦ by
    cases k with
    | ofNat n =>
      have hval : (nakadaToBilateral z).val (Int.ofNat n) = gaussMap^[n] z.1 := by
        simp [nakadaToBilateral, nakadaToBilateralSeq, hz]
      rw [hval]
      have hirr : Irrational (gaussMap^[n] z.1) := by
        simpa [Int.fract_eq_self.mpr ⟨hz.1.1.le, hz.1.2⟩] using
          Irrational.iterate_gaussMap_fract hz.2.2.1 n
      have hico := iterate_gaussMap_mem_Ico ⟨hz.1.1.le, hz.1.2⟩ n
      exact ⟨⟨lt_of_le_of_ne hico.1 (Ne.symm hirr.ne_zero), hico.2⟩, hirr⟩
    | negSucc m =>
      have hval : (nakadaToBilateral z).val (Int.negSucc m) = (nakadaInvMap^[m + 1] z).1 := by
        simp [nakadaToBilateral, nakadaToBilateralSeq, hz]
      rw [hval]
      have hw := nakadaInvMap_iterate_mem hz (m + 1)
      exact ⟨hw.1, hw.2.2.1⟩
  have hdig : ∀ n : ℕ, 1 ≤ n → bilateralDigit (nakadaToBilateral z) n = cfDigit z.2 n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [bilateralDigit, hne0, ↓reduceIte]
    have hval : (nakadaToBilateral z).val (-((m + 1 : ℕ) : ℤ)) = (nakadaInvMap^[m + 1] z).1 := by
      have hidx : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
      rw [hidx]
      simp [nakadaToBilateral, nakadaToBilateralSeq, hz]
    rw [hval]
    let w := nakadaInvMap^[m] z
    have hw : w ∈ nakadaIrrDomain := nakadaInvMap_iterate_mem hz m
    have hwy : w.2 ≠ 0 := hw.2.1.1.ne'
    have hstep : nakadaInvMap^[m + 1] z = nakadaInvMap w :=
      Function.iterate_succ_apply' nakadaInvMap m z
    rw [hstep, show w = (w.1, w.2) by rfl, nakadaInvMap_of_ne_zero hwy]
    have hgd : gaussDigit (((gaussDigit w.2 : ℝ) + w.1)⁻¹) = gaussDigit w.2 := by
      simpa [gaussBranch_eq_inv] using gaussDigit_gaussBranch (gaussDigit w.2) hw.1.1.le hw.1.2
    rw [cfDigit_succ, Function.iterate_zero_apply, hgd, nakadaInvMap_iterate_snd hz m, cfDigit_succ]
  have heval : infEvalInt 0 (bilateralDigit (nakadaToBilateral z)) = z.2 := by
    have hcf : ∀ n, 1 ≤ n → 1 ≤ cfDigit z.2 n :=
      (irrational_iff_forall_one_le_cfDigit ⟨hz.2.1.1.le, hz.2.1.2⟩).mp hz.2.2.2
    have hcongr := infEvalInt_zero_congr hdig fun j hj ↦ by rw [hdig j hj]; exact hcf j hj
    have h2 := eq_infEvalInt_of_one_le_cfDigit ⟨hz.2.1.1.le, hz.2.1.2⟩ hcf
    exact hcongr.trans h2.symm
  have h0 : (nakadaToBilateral z).val 0 = z.1 := by
    simp [nakadaToBilateral, nakadaToBilateralSeq, hz]
  simp only [bilateralToNakada, hmem, ↓reduceIte, h0, heval]

private lemma bilateralToNakada_semiconj_ae :
    ∀ᵐ ω ∂(bilateralExtensionMeasure measurePreserving_gaussMap),
      bilateralToNakada (bilateralShift gaussMap ω) = nakadaMap (bilateralToNakada ω) := by
  let ν := bilateralExtensionMeasure measurePreserving_gaussMap
  have hbad_k : ∀ k : ℤ, ν {ω | ¬ (ω.val k ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ω.val k))} = 0 := by
    intro k
    have hproj := (measurePreserving_bilateralProj measurePreserving_gaussMap k).measure_preimage
      (s := (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x})ᶜ)
      (measurableSet_Ioo.inter measurableSet_irrational).compl.nullMeasurableSet
    have hgm : gaussMeasure (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x})ᶜ = 0 := by
      have h01 : (volume : Measure ℝ) {0, 1} = 0 :=
        ((Set.countable_singleton 1).insert 0).measure_zero volume
      have hsub : (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x})ᶜ ∩ Icc (0 : ℝ) 1 ⊆
          {0, 1} ∪ {x : ℝ | Irrational x}ᶜ := by
        intro x ⟨hx_not, hx01⟩
        by_cases hx0 : x = 0
        · left; simp [hx0]
        by_cases hx1 : x = 1
        · left; simp [hx1]
        right
        intro hirr
        exact hx_not ⟨⟨lt_of_le_of_ne hx01.1 (Ne.symm hx0), lt_of_le_of_ne hx01.2 hx1⟩, hirr⟩
      have hg01 : gaussMeasure {0, 1} = 0 := by
        rw [gaussMeasure_def, genGaussMeasure_apply zero_lt_one
          ((measurableSet_singleton 1).insert 0)]
        have hv01 : (volume : Measure ℝ) ({0, 1} ∩ Icc (0 : ℝ) 1) = 0 :=
          measure_mono_null inter_subset_left h01
        rw [Measure.restrict_eq_zero.mpr hv01, integral_zero_measure, ENNReal.ofReal_zero]
      have hgQ : gaussMeasure {x : ℝ | Irrational x}ᶜ = 0 := by
        rw [gaussMeasure_def, genGaussMeasure_apply zero_lt_one measurableSet_irrational.compl]
        have hvQ : (volume : Measure ℝ) ({x : ℝ | Irrational x}ᶜ ∩ Icc (0 : ℝ) 1) = 0 :=
          measure_mono_null inter_subset_left volume_irrational_compl
        rw [Measure.restrict_eq_zero.mpr hvQ, integral_zero_measure, ENNReal.ofReal_zero]
      have hle : gaussMeasure (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x})ᶜ ≤
          gaussMeasure {0, 1} + gaussMeasure {x : ℝ | Irrational x}ᶜ := by
        rw [gaussMeasure_def, ← genGaussMeasure_inter_Icc 1]
        exact (measure_mono hsub).trans (measure_union_le _ _)
      rw [hg01, hgQ, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hpre : ν {ω | ¬ (ω.val k ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ω.val k))} =
        ν (bilateralProj (gaussMap : ℝ → ℝ) k ⁻¹'
          (Ioo (0 : ℝ) 1 ∩ {x : ℝ | Irrational x})ᶜ) := by
      congr 1
    exact hpre.trans (hproj.trans hgm)
  have hcompl : ν bilateralIrrSetᶜ = 0 := by
    have heq : bilateralIrrSetᶜ =
        ⋃ k : ℤ, {ω : BilateralExtension (gaussMap : ℝ → ℝ) |
          ¬ (ω.val k ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ω.val k))} := by
      ext ω; simp [bilateralIrrSet]
    rw [heq]
    exact measure_iUnion_null hbad_k
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  have hω' : bilateralShift gaussMap ω ∈ bilateralIrrSet := fun k ↦ hω (k + 1)
  have hx_ne : ω.val 0 ≠ 0 := (hω 0).1.1.ne'
  simp only [bilateralToNakada, hω', hω, ↓reduceIte, nakadaMap_of_ne_zero hx_ne]
  have h1 : (bilateralShift gaussMap ω).val 0 = gaussMap (ω.val 0) := (ω.property 0).symm
  have hshift_dig : ∀ i, 1 ≤ i →
      bilateralDigit (bilateralShift gaussMap ω) (i + 1) = bilateralDigit ω i := fun i hi ↦ by
    have hi0 : i ≠ 0 := by omega
    simp only [bilateralDigit, Nat.succ_ne_zero, ↓reduceIte, hi0]
    congr 1
    simp [bilateralShift_apply_val]
  have hhead : bilateralDigit (bilateralShift gaussMap ω) 1 = (gaussDigit (ω.val 0)).toNat := by
    simp [bilateralDigit, bilateralShift_apply_val, cfDigit_succ]
  have hd_shift : ∀ i, 1 ≤ i → 1 ≤ bilateralDigit (bilateralShift gaussMap ω) i :=
    fun i hi ↦ one_le_bilateralDigit hω' hi
  have hy_eq : infEvalInt 0 (bilateralDigit (bilateralShift gaussMap ω)) =
      ((gaussDigit (ω.val 0) : ℝ) + infEvalInt 0 (bilateralDigit ω))⁻¹ := by
    rw [infEvalInt_zero_congr (fun i hi ↦ rfl) hd_shift,
      infEvalInt_zero_eq_gaussBranch hd_shift, gaussBranch_eq_inv]
    have heval_tail : infEvalInt 0 (fun i ↦ bilateralDigit (bilateralShift gaussMap ω) (i + 1)) =
        infEvalInt 0 (bilateralDigit ω) :=
      infEvalInt_zero_congr (fun i hi ↦ hshift_dig i hi) fun i hi ↦ hd_shift (i + 1) (by omega)
    have h1_nonneg : 0 ≤ gaussDigit (ω.val 0) := by
      rw [gaussDigit_eq_floor_inv]
      exact Int.floor_nonneg.mpr (inv_nonneg.mpr (hω 0).1.1.le)
    rw [heval_tail, hhead]
    congr 2
    exact_mod_cast Int.toNat_of_nonneg h1_nonneg
  exact Prod.ext h1 hy_eq

/-- **Ergodicity of Nakada's natural extension** `(\Omega, \bar\nu_G, \mathcal{G})`, deduced from
ergodicity of the classical Gauss map (`ergodic_gaussMap`) via Rokhlin's bilateral natural
extension (`BilateralExtension`). -/
theorem ergodic_nakadaMap : Ergodic nakadaMap nakadaMeasure := by
  let ν := bilateralExtensionMeasure measurePreserving_gaussMap
  have hmap_ν : nakadaMeasure.map nakadaToBilateral = ν := map_nakadaToBilateral
  have hErgB : Ergodic (bilateralShift gaussMap) ν := ergodic_gaussMap.bilateralShift
  have hΨ_mp : MeasurePreserving bilateralToNakada ν nakadaMeasure := by
    refine ⟨measurable_bilateralToNakada, ?_⟩
    rw [← hmap_ν, Measure.map_map measurable_bilateralToNakada measurable_nakadaToBilateral]
    have hae : (bilateralToNakada ∘ nakadaToBilateral) =ᵐ[nakadaMeasure] id := by
      have hsub : {z | (bilateralToNakada ∘ nakadaToBilateral) z ≠ z} ⊆ nakadaIrrDomainᶜ :=
        fun z hz hmem ↦ hz (bilateralToNakada_nakadaToBilateral hmem)
      exact ae_iff.mpr (measure_mono_null hsub nakadaMeasure_nakadaIrrDomain_compl)
    rw [Measure.map_congr hae, Measure.map_id]
  refine Ergodic.of_preimage_eq measurePreserving_nakadaMap fun E hE hinv ↦ ?_
  have hF_meas : MeasurableSet (bilateralToNakada ⁻¹' E) :=
    measurable_bilateralToNakada hE
  have hF_inv : (bilateralShift gaussMap) ⁻¹' (bilateralToNakada ⁻¹' E) =ᵐ[ν]
      (bilateralToNakada ⁻¹' E) := by
    filter_upwards [bilateralToNakada_semiconj_ae] with ω hω
    change bilateralToNakada (bilateralShift gaussMap ω) ∈ E ↔ bilateralToNakada ω ∈ E
    rw [hω]
    change bilateralToNakada ω ∈ nakadaMap ⁻¹' E ↔ bilateralToNakada ω ∈ E
    rw [hinv]
  rw [eventuallyEmptyOrUniv_iff']
  rcases hErgB.prob_eq_zero_or_one hF_meas.nullMeasurableSet hF_inv with h0 | h1
  · left
    have hE0 : nakadaMeasure E = 0 := by
      rw [← hΨ_mp.measure_preimage hE.nullMeasurableSet]
      exact h0
    exact ae_eq_empty.mpr hE0
  · right
    have hE1 : nakadaMeasure E = nakadaMeasure univ := by
      rw [← hΨ_mp.measure_preimage hE.nullMeasurableSet, h1, measure_univ]
    exact (ae_eq_univ_iff_measure_eq hE.nullMeasurableSet).mpr hE1

end ErgodicitySection

/-! ### 2. Jager's Equidistribution Theorem and Return-Time Asymptotics -/

section EquidistributionSection

private lemma ae_restrict_Ico_of_ae_nakadaMeasure {P : ℝ → Prop}
    (hP : ∀ᵐ z ∂nakadaMeasure, P z.1) :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), P x := by
  rw [ae_nakadaMeasure_eq, ae_iff, Measure.restrict_apply' measurableSet_nakadaDomain] at hP
  have heq : {z : ℝ × ℝ | ¬ P z.1} ∩ nakadaDomain =
      ({x : ℝ | ¬ P x} ∩ Ico (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_nakadaDomain_iff, mem_prod, mem_Ico, mem_Icc]
    tauto
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] at hP
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
  exact hP

private lemma nakadaMap_iterate_snd_nonexpansive {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hx_ne : ∀ k : ℕ, gaussMap^[k] x ≠ 0) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (nakadaMap^[n] (x, y₁)).2 ∧ 0 ≤ (nakadaMap^[n] (x, y₂)).2 ∧
      |(nakadaMap^[n + 2] (x, y₁)).2 - (nakadaMap^[n + 2] (x, y₂)).2| ≤
        (1 / 4 : ℝ) * |(nakadaMap^[n] (x, y₁)).2 - (nakadaMap^[n] (x, y₂)).2| := by
  have hnn : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → ∀ k : ℕ, 0 ≤ (nakadaMap^[k] (x, y)).2 := by
    intro y hy k
    exact (iterate_nakadaMap_mem_nakadaDomain (z := (x, y)) ⟨hx, hy⟩ k).2.1
  have ha_ge : ∀ k : ℕ, (1 : ℝ) ≤ gaussDigit (gaussMap^[k] x) := fun k ↦ by
    have hk := iterate_gaussMap_mem_Ico hx k
    have hpos : 0 < gaussMap^[k] x := lt_of_le_of_ne hk.1 (Ne.symm (hx_ne k))
    have h1 : (1 : ℤ) ≤ gaussDigit (gaussMap^[k] x) := by
      rw [gaussDigit_eq_floor_inv, Int.le_floor]
      exact_mod_cast ((one_lt_inv₀ hpos).mpr hk.2).le
    exact_mod_cast h1
  refine ⟨hnn hy₁ n, hnn hy₂ n, ?_⟩
  let u₁ := (nakadaMap^[n] (x, y₁)).2
  let u₂ := (nakadaMap^[n] (x, y₂)).2
  let a := (gaussDigit (gaussMap^[n] x) : ℝ)
  let b := (gaussDigit (gaussMap^[n + 1] x) : ℝ)
  have hu₁ : 0 ≤ u₁ := hnn hy₁ n
  have hu₂ : 0 ≤ u₂ := hnn hy₂ n
  have ha : 1 ≤ a := ha_ge n
  have hb : 1 ≤ b := ha_ge (n + 1)
  have hstep1 : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      (nakadaMap^[n + 1] (x, y)).2 = (a + (nakadaMap^[n] (x, y)).2)⁻¹ := fun {y} _ ↦ by
    have hne : (nakadaMap^[n] (x, y)).1 ≠ 0 := by rw [iterate_nakadaMap_fst]; exact hx_ne n
    rw [Function.iterate_succ_apply',
      show nakadaMap^[n] (x, y) = ((nakadaMap^[n] (x, y)).1, (nakadaMap^[n] (x, y)).2) by rfl,
      nakadaMap_of_ne_zero hne, iterate_nakadaMap_fst]
  have hstep2 : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      (nakadaMap^[n + 2] (x, y)).2 = (b + (a + (nakadaMap^[n] (x, y)).2)⁻¹)⁻¹ := fun {y} hy ↦ by
    have hne : (nakadaMap^[n + 1] (x, y)).1 ≠ 0 := by
      rw [iterate_nakadaMap_fst]; exact hx_ne (n + 1)
    rw [show n + 2 = (n + 1) + 1 from rfl, Function.iterate_succ_apply',
      show nakadaMap^[n + 1] (x, y) =
        ((nakadaMap^[n + 1] (x, y)).1, (nakadaMap^[n + 1] (x, y)).2) by rfl,
      nakadaMap_of_ne_zero hne, iterate_nakadaMap_fst, hstep1 hy]
  rw [hstep2 hy₁, hstep2 hy₂]
  have hA : 0 < a + u₁ := by linarith
  have hB : 0 < a + u₂ := by linarith
  have hD₁ : 2 ≤ b * a + 1 + b * u₁ := by nlinarith
  have hD₂ : 2 ≤ b * a + 1 + b * u₂ := by nlinarith
  have hdiff : (b + (a + u₁)⁻¹)⁻¹ - (b + (a + u₂)⁻¹)⁻¹ =
      (u₁ - u₂) / ((b * a + 1 + b * u₁) * (b * a + 1 + b * u₂)) := by
    have hBA₁ : b + (a + u₁)⁻¹ ≠ 0 := by positivity
    have hBA₂ : b + (a + u₂)⁻¹ ≠ 0 := by positivity
    field_simp [hA.ne', hB.ne', hBA₁, hBA₂]
    ring
  have hpos1 : 0 < b * a + 1 + b * u₁ := by nlinarith
  have hpos2 : 0 < b * a + 1 + b * u₂ := by nlinarith
  rw [hdiff, abs_div, abs_of_pos (mul_pos hpos1 hpos2)]
  calc |u₁ - u₂| / ((b * a + 1 + b * u₁) * (b * a + 1 + b * u₂))
      ≤ |u₁ - u₂| / (2 * 2) := by gcongr
    _ = (1 / 4 : ℝ) * |u₁ - u₂| := by ring

private lemma dist_iterate_nakadaMap_zero_le {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hx_ne : ∀ k : ℕ, gaussMap^[k] x ≠ 0) (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (nakadaMap^[n] (x, 0)) (nakadaMap^[n] (x, y)) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
  have hfst : (nakadaMap^[n] (x, 0)).1 = (nakadaMap^[n] (x, y)).1 := by
    rw [iterate_nakadaMap_fst, iterate_nakadaMap_fst]
  have hdist_eq : dist (nakadaMap^[n] (x, 0)) (nakadaMap^[n] (x, y)) =
      |(nakadaMap^[n] (x, 0)).2 - (nakadaMap^[n] (x, y)).2| := by
    rw [Prod.dist_eq, hfst, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  rw [hdist_eq]
  have hy0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsnd_le : ∀ k : ℕ, |(nakadaMap^[k] (x, 0)).2 - (nakadaMap^[k] (x, y)).2| ≤ 1 := fun k ↦ by
    have h1 := (iterate_nakadaMap_mem_nakadaDomain (z := (x, 0)) ⟨hx, hy0⟩ k).2
    have h2 := (iterate_nakadaMap_mem_nakadaDomain (z := (x, y)) ⟨hx, hy⟩ k).2
    simpa using abs_sub_le_of_le_of_le h1.1 h1.2 h2.1 h2.2
  have htwo : ∀ m : ℕ, |(nakadaMap^[2 * m] (x, 0)).2 - (nakadaMap^[2 * m] (x, y)).2| ≤
      (1 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simpa using hsnd_le 0
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 from by omega, pow_succ']
      have hstep := (nakadaMap_iterate_snd_nonexpansive hx hx_ne hy0 hy (2 * m)).2.2
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have htwo_odd : ∀ m : ℕ, |(nakadaMap^[2 * m + 1] (x, 0)).2 - (nakadaMap^[2 * m + 1] (x, y)).2| ≤
      (1 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simpa using hsnd_le 1
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by omega, pow_succ']
      have hstep := (nakadaMap_iterate_snd_nonexpansive hx hx_ne hy0 hy (2 * m + 1)).2.2
      exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hpow : (1 / 4 : ℝ) ^ (n / 2) ≤ (1 / 2 : ℝ) ^ (n / 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n / 2)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : (m + m) / 2 = m := by omega
    rw [hev, ← two_mul]
    exact (htwo m).trans (by rw [← hev]; exact hpow)
  · have hodd : (2 * m + 1) / 2 = m := by omega
    rw [hodd]
    exact (htwo_odd m).trans (by rw [← hodd]; exact hpow)

private lemma tendsto_dist_iterate_nakadaMap_zero {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hx_ne : ∀ k : ℕ, gaussMap^[k] x ≠ 0) (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ dist (nakadaMap^[t] (x, 0)) (nakadaMap^[t] (x, y))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t / 2)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hhalf.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun t ht ↦ by omega⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ ↦ dist_nonneg) (dist_iterate_nakadaMap_zero_le hx hx_ne hy)

/-- **Jager's equidistribution theorem (`weak convergence` and Birkhoff averages along `(x, 0)`)**:
for Lebesgue-almost every `x ∈ [0, 1)`, the empirical occupation measures along
`t ↦ \mathcal{G}^t(x, 0)` converge weakly to `\bar\nu_G`, and
`(T : ℝ)⁻¹ * ∑ t ∈ range T, f (\mathcal{G}^t(x, 0)) → ∫ z, f z ∂\bar\nu_G`
for every bounded continuous observable `f : BoundedContinuousFunction (ℝ × ℝ) ℝ`. -/
theorem ae_tendsto_birkhoffAverage_nakadaMap_zero :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun T : ℕ ↦ occupationProbMeasure (fun t ↦ nakadaMap^[t] (x, 0)) T) atTop
        (𝓝 nakadaMeasure.toProbabilityMeasure) ∧
      ∀ f : BoundedContinuousFunction (ℝ × ℝ) ℝ,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (nakadaMap^[t] (x, 0)))
          atTop (𝓝 (∫ z, f z ∂nakadaMeasure)) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ae : ∀ᵐ z ∂nakadaMeasure, z ∈ K := by
    rw [ae_iff]
    refine measure_mono_null (s := {z | z ∉ K}) (t := nakadaDomainᶜ)
      (fun z hz hD ↦ hz (nakadaDomain_subset_Icc_prod_Icc hD))
      nakadaMeasure_compl_nakadaDomain
  have hpert := ae_tendsto_perturbed_occupationMeasure_map_of_ergodic ergodic_nakadaMap
    hK measurable_id hK_ae
  have hae_z : ∀ᵐ z ∂nakadaMeasure,
      Tendsto (fun T : ℕ ↦ occupationProbMeasure (fun t ↦ nakadaMap^[t] (z.1, 0)) T) atTop
        (𝓝 nakadaMeasure.toProbabilityMeasure) ∧
      ∀ f : BoundedContinuousFunction (ℝ × ℝ) ℝ,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (nakadaMap^[t] (z.1, 0)))
          atTop (𝓝 (∫ u, f u ∂nakadaMeasure)) := by
    filter_upwards [hpert, ae_iff.mpr nakadaMeasure_nakadaIrrDomain_compl] with z hz hzIrr
    have hx_ne : ∀ k : ℕ, gaussMap^[k] z.1 ≠ 0 := fun k ↦ by
      simpa [Int.fract_eq_self.mpr ⟨hzIrr.1.1.le, hzIrr.1.2⟩] using
        Irrational.iterate_gaussMap_fract_ne_zero hzIrr.2.2.1 k
    have hw_mem : ∀ t : ℕ, nakadaMap^[t] (z.1, 0) ∈ K := fun t ↦
      nakadaDomain_subset_Icc_prod_Icc
        (iterate_nakadaMap_mem_nakadaDomain (z := (z.1, 0))
          ⟨Ioo_subset_Ico_self hzIrr.1, ⟨le_rfl, zero_le_one⟩⟩ t)
    have hdist : Tendsto (fun t ↦ dist (nakadaMap^[t] (z.1, 0)) (nakadaMap^[t] z)) atTop (𝓝 0) :=
      tendsto_dist_iterate_nakadaMap_zero (Ioo_subset_Ico_self hzIrr.1) hx_ne
        (Ioo_subset_Icc_self hzIrr.2.1)
    obtain ⟨hw_prob, hw_int⟩ := hz hK (Eventually.of_forall hw_mem) hdist
    have hid : (Measure.map id nakadaMeasure).toProbabilityMeasure =
        nakadaMeasure.toProbabilityMeasure := by
      ext s; simp [Measure.map_id]
    rw [hid] at hw_prob
    rw [Measure.map_id] at hw_int
    refine ⟨hw_prob, fun f ↦ ?_⟩
    have hcongr : ∀ T : ℕ, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (nakadaMap^[t] (z.1, 0)) =
        ∫ u, f u ∂occupationMeasure (fun t ↦ nakadaMap^[t] (z.1, 0)) T := fun T ↦ by
      rw [integral_occupationMeasure_of_stronglyMeasurable _ T f.continuous.stronglyMeasurable,
        smul_eq_mul]
    simp_rw [hcongr]
    exact hw_int f
  exact ae_restrict_Ico_of_ae_nakadaMeasure hae_z

/-- **Jager's equidistribution theorem (continuity-set frequency form)**: for Lebesgue-almost
every `x ∈ [0, 1)`, simultaneously for **all** `\bar\nu_G`-continuity sets `Δ : Set (ℝ × ℝ)`
(i.e., `nakadaMeasure (frontier Δ) = 0`),
`(n : ℝ)⁻¹ * ∑ k ∈ range n, Δ.indicator 1 (nakadaMap^[k] (x, 0)) → nakadaMeasure.real Δ`. -/
theorem ae_tendsto_indicator_nakadaMap_zero_of_null_frontier :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (Δ : Set (ℝ × ℝ)), nakadaMeasure (frontier Δ) = 0 →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0)))
          atTop (𝓝 (nakadaMeasure.real Δ)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_nakadaMap_zero] with x hx
  intro Δ hΔ
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hx.1
    (by simpa using hΔ)
  have hreal : Tendsto (fun T : ℕ ↦ ((occupationProbMeasure (fun t ↦ nakadaMap^[t] (x, 0)) T :
      Measure (ℝ × ℝ)) Δ).toReal) atTop (𝓝 (nakadaMeasure.real Δ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top nakadaMeasure Δ)).comp hlim
  have heq : ∀ m : ℕ,
      ((occupationProbMeasure (fun t ↦ nakadaMap^[t] (x, 0)) m :
          Measure (ℝ × ℝ)) Δ).toReal =
        ((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (m + 1), Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0)) := by
    intro m
    change (occupationMeasure (fun t ↦ nakadaMap^[t] (x, 0)) (m + 1) Δ).toReal = _
    have hsum : occupationMeasure (fun t ↦ nakadaMap^[t] (x, 0)) (m + 1) Δ =
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ t ∈ Finset.range (m + 1),
            ENNReal.ofReal (Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[t] (x, 0))) := by
      simp only [occupationMeasure_def, smul_apply, smul_eq_mul]
      congr 1
      have hfin : (∑ t ∈ Finset.range (m + 1), Measure.dirac (nakadaMap^[t] (x, 0))) Δ =
          ∑ t ∈ Finset.range (m + 1), Measure.dirac (nakadaMap^[t] (x, 0)) Δ := by
        induction (Finset.range (m + 1)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hfin]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Measure.dirac_apply]
      by_cases ht : nakadaMap^[t] (x, 0) ∈ Δ <;> simp [ht]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ENNReal.toReal_ofReal ?_
    by_cases ht : nakadaMap^[t] (x, 0) ∈ Δ <;> simp [ht]
  have hsucc : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (m + 1), Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0)))
      atTop (𝓝 (nakadaMeasure.real Δ)) :=
    hreal.congr heq
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Cumulative hitting-time index
`j_n(Δ, z) = ∑_{k=0}^{n-1} firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[k] z)`
recording the index `j_n ≥ 1` of the `n`-th strict visit (`≥ 1`) of `z` to `Δ` under `nakadaMap`. -/
noncomputable def nakadaReturnTimeSum (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) : ℕ∞ :=
  ∑ k ∈ Finset.range n, firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[k] z)

/-- At `n = 0`, `nakadaReturnTimeSum Δ z 0 = 0`. -/
@[simp, grind =]
theorem nakadaReturnTimeSum_zero (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    nakadaReturnTimeSum Δ z 0 = 0 := by
  simp [nakadaReturnTimeSum]

/-- Inductive recurrence for `nakadaReturnTimeSum`:
`nakadaReturnTimeSum Δ z (n + 1)` adds the next `firstReturnTime` step. -/
@[simp, grind =]
theorem nakadaReturnTimeSum_succ (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) :
    nakadaReturnTimeSum Δ z (n + 1) =
      nakadaReturnTimeSum Δ z n +
        firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[n] z) := by
  simp [nakadaReturnTimeSum, Finset.sum_range_succ]

private lemma nakadaReturnTimeSum_strict_visits {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : ∀ M : ℕ, ∃ m : ℕ, M < m ∧ nakadaMap^[m] z ∈ Δ) :
    ∀ n : ℕ,
      nakadaReturnTimeSum Δ z n ≠ ⊤ ∧
        (inducedMap nakadaMap Δ)^[n] z =
          nakadaMap^[(nakadaReturnTimeSum Δ z n).toNat] z ∧
        n ≤ (nakadaReturnTimeSum Δ z n).toNat ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ (nakadaReturnTimeSum Δ z n).toNat →
          (nakadaMap^[m] z ∈ Δ ↔
            ∃ k ∈ Finset.Icc 1 n, m = (nakadaReturnTimeSum Δ z k).toNat)) ∧
        StrictMono (fun k : ℕ ↦ (nakadaReturnTimeSum Δ z k).toNat) := by
  have hstep : ∀ k : ℕ, nakadaReturnTimeSum Δ z k ≠ ⊤ ∧
      (inducedMap nakadaMap Δ)^[k] z = nakadaMap^[(nakadaReturnTimeSum Δ z k).toNat] z ∧
      k ≤ (nakadaReturnTimeSum Δ z k).toNat := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨hk_ne, hiter, hle⟩
      set j := (nakadaReturnTimeSum Δ z k).toNat
      obtain ⟨m, hm_gt, hmΔ⟩ := hinf j
      have hsub_pos : 0 < m - j := Nat.sub_pos_of_lt hm_gt
      have hhit : nakadaMap^[m - j] ((inducedMap nakadaMap Δ)^[k] z) ∈ Δ := by
        rw [hiter, ← Function.iterate_add_apply, Nat.sub_add_cancel hm_gt.le]
        exact hmΔ
      have hfr_ne : firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[k] z) ≠ ⊤ :=
        firstReturnTime_ne_top_iff.mpr ⟨m - j, hsub_pos, hhit⟩
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfr_ne
      have hd1 : 1 ≤ d := by
        have h1 := one_le_firstReturnTime (T := nakadaMap) (A := Δ)
          (x := (inducedMap nakadaMap Δ)^[k] z)
        rw [← hd] at h1
        exact_mod_cast h1
      have hne_succ : nakadaReturnTimeSum Δ z (k + 1) ≠ ⊤ := by
        rw [nakadaReturnTimeSum_succ, ← hd]
        exact WithTop.add_ne_top.mpr ⟨hk_ne, ENat.natCast_ne_top d⟩
      have htoNat : (nakadaReturnTimeSum Δ z (k + 1)).toNat = j + d := by
        rw [nakadaReturnTimeSum_succ, ← ENat.natCast_toNat hk_ne, ← hd,
          ← Nat.cast_add, ENat.toNat_natCast]
      have hiter_succ : (inducedMap nakadaMap Δ)^[k + 1] z = nakadaMap^[j + d] z := by
        rw [Function.iterate_succ_apply', inducedMap_of_firstReturnTime_eq_nat hd.symm, hiter,
          ← Function.iterate_add_apply, add_comm]
      refine ⟨hne_succ, ?_, ?_⟩
      · rwa [htoNat]
      · rw [htoNat]; omega
  have hlt_succ : ∀ k : ℕ,
      (nakadaReturnTimeSum Δ z k).toNat < (nakadaReturnTimeSum Δ z (k + 1)).toNat := by
    intro k
    rcases hstep k with ⟨hk_ne, _, _⟩
    have hne_succ := (hstep (k + 1)).1
    have hfr_ne : firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[k] z) ≠ ⊤ := by
      intro htop
      rw [nakadaReturnTimeSum_succ, htop, add_top] at hne_succ
      exact hne_succ rfl
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfr_ne
    have hd1 : 1 ≤ d := by
      have h1 := one_le_firstReturnTime (T := nakadaMap) (A := Δ)
        (x := (inducedMap nakadaMap Δ)^[k] z)
      rw [← hd] at h1
      exact_mod_cast h1
    rw [nakadaReturnTimeSum_succ, ← ENat.natCast_toNat hk_ne, ← hd, ← Nat.cast_add,
      ENat.toNat_natCast, ENat.toNat_natCast]
    omega
  have hmono : StrictMono (fun k : ℕ ↦ (nakadaReturnTimeSum Δ z k).toNat) :=
    strictMono_nat_of_lt_succ hlt_succ
  intro n
  refine ⟨(hstep n).1, (hstep n).2.1, (hstep n).2.2, ?_, hmono⟩
  induction n with
  | zero =>
    intro m hm1 hm0
    simp only [nakadaReturnTimeSum_zero, ENat.toNat_zero] at hm0
    omega
  | succ n ih =>
    rcases hstep n with ⟨hne_n, hiter_n, _⟩
    have hne_succ := (hstep (n + 1)).1
    have hlt_n := hlt_succ n
    have hfr_ne : firstReturnTime nakadaMap Δ ((inducedMap nakadaMap Δ)^[n] z) ≠ ⊤ := by
      intro htop
      rw [nakadaReturnTimeSum_succ, htop, add_top] at hne_succ
      exact hne_succ rfl
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfr_ne
    have hd_spec := firstReturnTime_eq_nat_iff.mp hd.symm
    have hj_succ : (nakadaReturnTimeSum Δ z (n + 1)).toNat =
        (nakadaReturnTimeSum Δ z n).toNat + d := by
      rw [nakadaReturnTimeSum_succ, ← ENat.natCast_toNat hne_n, ← hd, ← Nat.cast_add,
        ENat.toNat_natCast, ENat.toNat_natCast]
    intro m hm1 hm_le
    rw [hj_succ] at hm_le
    rcases le_or_gt m (nakadaReturnTimeSum Δ z n).toNat with hm_le_n | hm_gt_n
    · rw [ih m hm1 hm_le_n]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn1⟩
        rcases lt_or_eq_of_le hkn1 with hlt | rfl
        · exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.lt_succ_iff.mp hlt⟩, rfl⟩
        · exfalso; linarith [hm_le_n, hlt_n]
    · have hsub_pos : 0 < m - (nakadaReturnTimeSum Δ z n).toNat := Nat.sub_pos_of_lt hm_gt_n
      have hsub_le : m - (nakadaReturnTimeSum Δ z n).toNat ≤ d := by omega
      rcases hsub_le.eq_or_lt with hsub_eq | hsub_lt
      · have hm_eq : m = (nakadaReturnTimeSum Δ z (n + 1)).toNat := by
          rw [hj_succ]; omega
        rw [hm_eq]
        refine ⟨fun _ ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩, fun _ ↦ ?_⟩
        rw [hj_succ, add_comm, Function.iterate_add_apply, ← hiter_n]
        exact hd_spec.2.1
      · have hnot : nakadaMap^[m] z ∉ Δ := by
          rw [show m = (m - (nakadaReturnTimeSum Δ z n).toNat) + (nakadaReturnTimeSum Δ z n).toNat
            from by omega, Function.iterate_add_apply, ← hiter_n]
          exact hd_spec.2.2 _ hsub_pos hsub_lt
        refine ⟨fun h ↦ False.elim (hnot h), fun ⟨k, hk, hmk⟩ ↦ False.elim ?_⟩
        rcases Finset.mem_Icc.mp hk with ⟨_, hkn1⟩
        rcases lt_or_eq_of_le hkn1 with hlt | rfl
        · have hle_k := hmono.monotone (Nat.lt_succ_iff.mp hlt)
          omega
        · rw [hj_succ] at hmk
          omega

/-- **Jager's equidistribution theorem (cumulative return-time ratio form)**: for Lebesgue-almost
every `x ∈ [0, 1)`, for every `\bar\nu_G`-continuity set `Δ` with `0 < nakadaMeasure.real Δ`,
the orbit of `(x, 0)` visits `Δ` infinitely often (`nakadaReturnTimeSum Δ (x, 0) n ≠ ⊤`) and
`(nakadaReturnTimeSum Δ (x, 0) n).toNat / n → (nakadaMeasure.real Δ)⁻¹`. -/
theorem ae_tendsto_nakadaReturnTimeSum_div :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (Δ : Set (ℝ × ℝ)), 0 < nakadaMeasure.real Δ → nakadaMeasure (frontier Δ) = 0 →
        (∀ n : ℕ, nakadaReturnTimeSum Δ (x, 0) n ≠ ⊤) ∧
          Tendsto (fun n : ℕ ↦ ((nakadaReturnTimeSum Δ (x, 0) n).toNat : ℝ) / (n : ℝ))
            atTop (𝓝 (nakadaMeasure.real Δ)⁻¹) := by
  filter_upwards [ae_tendsto_indicator_nakadaMap_zero_of_null_frontier] with x hx
  classical
  intro Δ hΔ_pos hΔ_fr
  have hfreq := hx Δ hΔ_fr
  have hinf : ∀ M : ℕ, ∃ m : ℕ, M < m ∧ nakadaMap^[m] (x, 0) ∈ Δ := by
    intro M
    by_contra hnone
    push Not at hnone
    have hbdd : ∀ N : ℕ,
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0)) ≤
          ((M + 1 : ℕ) : ℝ) / (N : ℝ) := fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      have hsum_le : ∑ k ∈ Finset.range N, Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0)) ≤
          ((M + 1 : ℕ) : ℝ) := by
        calc ∑ k ∈ Finset.range N, Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0))
            ≤ ∑ k ∈ Finset.range N,
                (if k ≤ M then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk : k ≤ M
              · simp only [hk, ↓reduceIte]
                by_cases hmem : nakadaMap^[k] (x, 0) ∈ Δ <;> simp [hmem]
              · have hnot : nakadaMap^[k] (x, 0) ∉ Δ := hnone k (not_le.mp hk)
                simp [hk, hnot]
          _ ≤ ∑ k ∈ Finset.range (M + 1), (1 : ℝ) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ zero_le_one)
              simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
              omega
          _ = ((M + 1 : ℕ) : ℝ) := by simp
      calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[k] (x, 0))
          ≤ (N : ℝ)⁻¹ * ((M + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((M + 1 : ℕ) : ℝ) / (N : ℝ) := by ring
    have hzero : Tendsto (fun N : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hle0 : nakadaMeasure.real Δ ≤ 0 :=
      le_of_tendsto_of_tendsto hfreq hzero (Eventually.of_forall hbdd)
    linarith
  have hvis := nakadaReturnTimeSum_strict_visits hinf
  refine ⟨fun n ↦ (hvis n).1, ?_⟩
  let j : ℕ → ℕ := fun n ↦ (nakadaReturnTimeSum Δ (x, 0) n).toNat
  let c : ℝ := Δ.indicator (fun _ ↦ (1 : ℝ)) (x, 0)
  have hsum_eq : ∀ n : ℕ,
      ∑ m ∈ Finset.range (j n + 1), Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[m] (x, 0)) =
        c + (n : ℝ) := fun n ↦ by
    rw [Finset.sum_range_succ', Function.iterate_zero_apply, add_comm]
    congr 1
    have hfilter :
        (Finset.Icc 1 (j n)).filter (fun m ↦ nakadaMap^[m] (x, 0) ∈ Δ) =
          (Finset.Icc 1 n).image j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hm_le⟩, hmΔ⟩
        rcases ((hvis n).2.2.2.1 m hm1 hm_le).mp hmΔ with ⟨k, hk, rfl⟩
        exact ⟨k, Finset.mem_Icc.mp hk, rfl⟩
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        have hle_j : j k ≤ j n := (hvis n).2.2.2.2.monotone hkn
        have hk_le : k ≤ j k := (hvis k).2.2.1
        have h1_j : 1 ≤ j k := Nat.le_trans hk1 hk_le
        exact ⟨⟨h1_j, hle_j⟩, ((hvis n).2.2.2.1 (j k) h1_j hle_j).mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, rfl⟩⟩
    have hsplit :
        ∑ m ∈ Finset.range (j n), Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[m + 1] (x, 0)) =
          ∑ m ∈ (Finset.Icc 1 (j n)).filter (fun m ↦ nakadaMap^[m] (x, 0) ∈ Δ), (1 : ℝ) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' (fun m ↦
        Δ.indicator (fun _ ↦ (1 : ℝ)) (nakadaMap^[m] (x, 0))) 0 (j n) 1, zero_add,
        ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc 1 (j n), Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : nakadaMap^[m] (x, 0) ∈ Δ <;> simp [hm]
    rw [hsplit, hfilter, Finset.sum_image (fun a _ b _ hab ↦ (hvis n).2.2.2.2.injective hab)]
    simp
  have hj_tend : Tendsto (fun n : ℕ ↦ j n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦
      Nat.le_trans hn (Nat.le_succ_of_le (hvis n).2.2.1)⟩
  have hcomp : Tendsto (fun n : ℕ ↦ (c + (n : ℝ)) / ((j n : ℝ) + 1)) atTop
      (𝓝 (nakadaMeasure.real Δ)) := by
    refine (hfreq.comp hj_tend).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hsum_eq n]
    push_cast
    ring
  have hinv := hcomp.inv₀ hΔ_pos.ne'
  have hinv_eq : ∀ n : ℕ, ((c + (n : ℝ)) / ((j n : ℝ) + 1))⁻¹ = ((j n : ℝ) + 1) / (c + (n : ℝ)) :=
    fun n ↦ inv_div _ _
  simp_rw [hinv_eq] at hinv
  have hcn : Tendsto (fun n : ℕ ↦ (c + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ c / (n : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hmul : Tendsto (fun n : ℕ ↦ ((j n : ℝ) + 1) / (n : ℝ)) atTop
      (𝓝 ((nakadaMeasure.real Δ)⁻¹ * 1)) := by
    have hp := hinv.mul hcn
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hc_nn : 0 ≤ c := by by_cases hx0 : (x, 0) ∈ Δ <;> simp [c, hx0]
    have hcn_ne : c + (n : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hcn_ne, hn0]
  have hsub : Tendsto (fun n : ℕ ↦ ((j n : ℝ) + 1) / (n : ℝ) - 1 / (n : ℝ)) atTop
      (𝓝 ((nakadaMeasure.real Δ)⁻¹ * 1 - 0)) :=
    hmul.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_one, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [j]
  field_simp [hn0]
  ring

end EquidistributionSection

/-! ### 3. Ergodic Separation and Equidistribution Witnesses -/

section Witnesses

/-- **Ergodic separation witness**: the identity map `id` preserves `nakadaMeasure` yet fails
ergodicity (via the half-square `A = [0, 1/2) × [0, 1]` of intermediate measure
`log (3 / 2) / log 2 ∈ (0, 1)`), whereas `nakadaMap` is genuinely `Ergodic` on `nakadaMeasure`. -/
theorem nakadaMap_ergodic_separation_witness :
    MeasurePreserving id nakadaMeasure nakadaMeasure ∧
      ¬ Ergodic id nakadaMeasure ∧
      Ergodic nakadaMap nakadaMeasure := by
  refine ⟨MeasurePreserving.id nakadaMeasure, ?_, ergodic_nakadaMap⟩
  intro hErg
  let A : Set (ℝ × ℝ) := Ico (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1
  have hA_meas : MeasurableSet A := measurableSet_Ico.prod measurableSet_Icc
  have hA_inv : id ⁻¹' A =ᵐ[nakadaMeasure] A := by rfl
  have hA_real : nakadaMeasure.real A = Real.log (3 / 2) / Real.log 2 := by
    rw [nakadaMeasure_real_Ico_prod_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < nakadaMeasure.real A := by
    rw [hA_real]; exact div_pos (Real.log_pos (by norm_num)) hlog2
  have hlt1 : nakadaMeasure.real A < 1 := by
    rw [hA_real]; exact (div_lt_one hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  rcases hErg.prob_eq_zero_or_one hA_meas.nullMeasurableSet hA_inv with h0 | h1
  · have : nakadaMeasure.real A = 0 := by simp [measureReal_def, h0]
    linarith
  · have : nakadaMeasure.real A = 1 := by simp [measureReal_def, h1]
    linarith

/-- **Concrete equidistribution witness**: for Lebesgue-almost every `x ∈ [0, 1)`, the empirical
visiting frequency of `t ↦ \mathcal{G}^t(x, 0)` in the continuity rectangle
`[0, 1 / 2] × [0, 1 / 2]` converges to `Real.log (5 / 4) / Real.log 2`. -/
theorem nakadaEquidistribution_rectangle_witness :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
            (nakadaMap^[k] (x, 0)))
        atTop (𝓝 (Real.log (5 / 4) / Real.log 2)) := by
  let Δ : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)
  have hfr_null : nakadaMeasure (frontier Δ) = 0 := by
    rw [nakadaMeasure_eq_zero_iff]
    refine measure_mono_null inter_subset_left ?_
    have hfr_eq : frontier Δ = (Icc (0 : ℝ) (1 / 2) ×ˢ {0, 1 / 2}) ∪
        ({0, 1 / 2} ×ˢ Icc (0 : ℝ) (1 / 2)) := by
      have h1 : frontier (Icc (0 : ℝ) (1 / 2)) = {0, 1 / 2} :=
        frontier_Icc (by norm_num)
      rw [frontier_prod_eq, isClosed_Icc.closure_eq, h1]
    rw [hfr_eq]
    have h01 : (volume : Measure ℝ) {0, (1 / 2 : ℝ)} = 0 :=
      ((Set.countable_singleton (1 / 2 : ℝ)).insert 0).measure_zero volume
    refine measure_union_null ?_ ?_ <;>
      rw [Measure.volume_eq_prod, Measure.prod_prod, h01] <;> simp
  have hval : nakadaMeasure.real Δ = Real.log (5 / 4) / Real.log 2 := by
    rw [nakadaMeasure_real_Icc_prod_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  filter_upwards [ae_tendsto_indicator_nakadaMap_zero_of_null_frontier] with x hx
  rw [← hval]
  exact hx Δ hfr_null

end Witnesses

end GenContFract
