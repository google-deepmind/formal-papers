/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.SetTheory.Descriptive.VitaliSet
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Lipschitz Images of Haar- and Lebesgue-Null-Measurable Sets (Fremlin 262E)

This module formalizes Fremlin's Proposition 262E: if `E` and `F` are finite-dimensional real normed
spaces with `Module.finrank ℝ E ≤ Module.finrank ℝ F`, equipped with additive Haar measures `μ` on
`E` and `ν` on `F`, then any map `f : E → F` that is Lipschitz on a `μ`-null-measurable set
`s : Set E` maps `s` to a `ν`-null-measurable set `f '' s`.

The proof combines inner regularity of Haar measures on finite-dimensional spaces with the
null-preservation theorem `LipschitzOnWith.addHaar_image_eq_zero`:
1. Exhaust a Borel subset `t ⊆ s` with `μ (s \ t) = 0` by compact sets `K n ⊆ s` whose union `C`
   satisfies `μ (s \ C) = 0`
   (`MeasureTheory.NullMeasurableSet.exists_iUnion_isCompact_subset_null`).
2. Since `f` is continuous on each `K n`, each image `f '' K n` is compact and hence closed and
   Borel measurable in `F`, so `B := ⋃ n, f '' K n = f '' C` is Borel measurable.
3. Since `(f '' s) \ B ⊆ f '' (s \ C)` and `μ (s \ C) = 0`, `LipschitzOnWith.addHaar_image_eq_zero`
   forces `ν ((f '' s) \ B) = 0`, establishing `NullMeasurableSet (f '' s) ν`.

From this core theorem we deduce `volume` specializations, countable piecewise Lipschitz versions,
`LocallyLipschitzOn` / `LocallyLipschitz` extensions via Lindelöf coverings in second-countable
spaces, and sharpness counterexamples on `ℝ` and `ℝ × ℝ`.

## Main declarations

- `MeasureTheory.NullMeasurableSet.exists_iUnion_isCompact_subset_null`: inner compact exhaustion
  up to a null set for compact-inner-regular Borel measures on `σ`-compact Hausdorff spaces.
- `LipschitzOnWith.nullMeasurableSet_image`, `LipschitzWith.nullMeasurableSet_image`:
  Fremlin Proposition 262E for additive Haar measures (`LipschitzOnWith` and `LipschitzWith`).
- `LipschitzOnWith.nullMeasurableSet_image_volume`, `LipschitzWith.nullMeasurableSet_image_volume`:
  specializations to the canonical Lebesgue/volume measures on `E` and `F`.
- `MeasureTheory.NullMeasurableSet.image_of_lipschitzOnWith`,
  `LipschitzOnWith.nullMeasurableSet_iUnion_image`,
  `MeasureTheory.NullMeasurableSet.image_of_countable_lipschitzOnWith`:
  dot-notation and countable piecewise Lipschitz extensions.
- `LocallyLipschitzOn.nullMeasurableSet_image`, `LocallyLipschitz.nullMeasurableSet_image`,
  `LocallyLipschitzOn.nullMeasurableSet_image_volume`,
  `LocallyLipschitz.nullMeasurableSet_image_volume`:
  preservation of null-measurability under locally Lipschitz maps.
- `MeasureTheory.exists_lipschitzWith_nullMeasurableSet_not_nullMeasurableSet_image_prod_fst`,
  `MeasureTheory.exists_nullMeasurableSet_id_image_not_measurableSet_prod`,
  `MeasureTheory.exists_continuous_null_not_nullMeasurableSet_image_real`:
  counterexamples showing sharpness of the dimension inequality, non-upgradeability to Borel
  measurability, and failure of continuity without the Lipschitz hypothesis.

## References

* Tristan Milne, Étienne Bilocq, Adrian Nachman, *Trust the Critics: Generatorless and
  Multipurpose WGANs with Initial Convergence Guarantees*, arXiv:2111.15099 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

section CompactExhaustion

namespace MeasureTheory.NullMeasurableSet

/-- Every null-measurable set with respect to a compact-inner-regular, compact-finite Borel
measure on a $\sigma$-compact Hausdorff space contains a countable union of compact subsets whose
complement in the set has measure zero. -/
theorem exists_iUnion_isCompact_subset_null {X : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [InnerRegularCompactLTTop μ]
    {s : Set X} (hs : NullMeasurableSet s μ) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) ⊆ s ∧ μ (s \ ⋃ n, K n) = 0 := by
  obtain ⟨t, hts, htm, htae⟩ := hs.exists_measurable_subset_ae_eq
  let A : ℕ → Set X := fun m ↦ t ∩ compactCovering X m
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    htm.inter (isCompact_compactCovering X m).isClosed.measurableSet
  have hA_ne_top : ∀ m, μ (A m) ≠ ∞ := fun m ↦
    ((measure_mono inter_subset_right).trans_lt
      (isCompact_compactCovering X m).measure_lt_top).ne
  have hA_iUnion : (⋃ m, A m) = t := by
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  have h_approx : ∀ m k : ℕ,
      ∃ K ⊆ A m, IsCompact K ∧ μ (A m \ K) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun m k ↦ (hA_meas m).exists_isCompact_sdiff_lt (hA_ne_top m)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  choose K' hK'_sub hK'_comp hK'_lt using h_approx
  let K : ℕ → Set X := fun n ↦ K' (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨K, fun n ↦ hK'_comp _ _, ?_, ?_⟩
  · refine iUnion_subset fun n ↦ ?_
    exact (hK'_sub _ _).trans (inter_subset_left.trans hts)
  · have hK'_le : ∀ m k, K' m k ⊆ ⋃ n, K n := fun m k ↦
      subset_iUnion_of_subset (Nat.pair m k) (by simp [K])
    have hAm_null : ∀ m, μ (A m \ ⋃ n, K n) = 0 := by
      intro m
      refine le_antisymm ?_ zero_le
      have htend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k : ℕ ↦
        (measure_mono (sdiff_subset_sdiff_right (hK'_le m k))).trans (hK'_lt m k).le
    have ht_null : μ (t \ ⋃ n, K n) = 0 := by
      rw [← hA_iUnion, iUnion_sdiff]
      exact measure_iUnion_null hAm_null
    have hst_null : μ (s \ t) = 0 := (ae_eq_set.mp htae).2
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hst_null ht_null)
    by_cases hxt : x ∈ t
    · exact Or.inr ⟨hxt, hx.2⟩
    · exact Or.inl ⟨hx.1, hxt⟩

end MeasureTheory.NullMeasurableSet

end CompactExhaustion

section Fremlin262E

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

namespace LipschitzOnWith

/-- **Lipschitz images of Haar-null-measurable sets.** If `E` and `F` are finite-dimensional real
normed spaces with `finrank ℝ E ≤ finrank ℝ F`, equipped with additive Haar measures `μ` on `E` and
`ν` on `F`, and `f : E → F` is Lipschitz on a `μ`-null-measurable set `s`, then `f '' s` is
`ν`-null-measurable. -/
theorem nullMeasurableSet_image (μ : Measure E) [IsAddHaarMeasure μ]
    (ν : Measure F) [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F)
    {K : ℝ≥0} {f : E → F} {s : Set E} (hf : LipschitzOnWith K f s)
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (f '' s) ν := by
  obtain ⟨L, hL_comp, hL_sub, hL_null⟩ := hs.exists_iUnion_isCompact_subset_null
  let B : Set F := ⋃ n, f '' L n
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hcont : ContinuousOn f (L n) := hf.continuousOn.mono ((subset_iUnion L n).trans hL_sub)
    exact ((hL_comp n).image_of_continuousOn hcont).isClosed.measurableSet
  have hB_eq : B = f '' ⋃ n, L n := by simp [B, image_iUnion]
  have hB_sub : B ⊆ f '' s := hB_eq ▸ image_mono hL_sub
  have hdiff_sub : (f '' s) \ B ⊆ f '' (s \ ⋃ n, L n) := by
    rintro y ⟨⟨x, hxs, rfl⟩, hxB⟩
    refine ⟨x, ⟨hxs, fun hxU ↦ hxB ?_⟩, rfl⟩
    rw [hB_eq]
    exact ⟨x, hxU, rfl⟩
  have hdiff_null : ν ((f '' s) \ B) = 0 :=
    measure_mono_null hdiff_sub ((hf.mono sdiff_subset).addHaar_image_eq_zero μ ν hdim hL_null)
  rw [← union_sdiff_cancel hB_sub]
  exact hB_meas.nullMeasurableSet.union_null hdiff_null

/-- **Countable piecewise Lipschitz preservation of null-measurability.** If `s : ι → Set E` is a
countable family of `μ`-null-measurable sets and `f : E → F` is Lipschitz on each piece `s j`, then
`f '' ⋃ j, s j` is `ν`-null-measurable whenever `finrank ℝ E ≤ finrank ℝ F`. -/
theorem nullMeasurableSet_iUnion_image {ι : Sort*} [Countable ι]
    (μ : Measure E) [IsAddHaarMeasure μ] (ν : Measure F) [IsAddHaarMeasure ν]
    (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ι → ℝ≥0} {f : E → F} {s : ι → Set E}
    (hf : ∀ j, LipschitzOnWith (K j) f (s j)) (hs : ∀ j, NullMeasurableSet (s j) μ) :
    NullMeasurableSet (f '' ⋃ j, s j) ν := by
  rw [image_iUnion]
  exact NullMeasurableSet.iUnion fun j ↦ (hf j).nullMeasurableSet_image μ ν hdim (hs j)

end LipschitzOnWith

namespace LipschitzWith

/-- Global Lipschitz maps between finite-dimensional real normed spaces with
`finrank ℝ E ≤ finrank ℝ F` preserve Haar-null-measurability. -/
theorem nullMeasurableSet_image (μ : Measure E) [IsAddHaarMeasure μ]
    (ν : Measure F) [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F)
    {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) {s : Set E}
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (f '' s) ν :=
  hf.lipschitzOnWith.nullMeasurableSet_image μ ν hdim hs

end LipschitzWith

namespace MeasureTheory.NullMeasurableSet

/-- Dot-notation form of `LipschitzOnWith.nullMeasurableSet_image` on a `μ`-null-measurable set
`s : Set E`. -/
theorem image_of_lipschitzOnWith {μ : Measure E} [IsAddHaarMeasure μ]
    (ν : Measure F) [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F)
    {K : ℝ≥0} {f : E → F} {s : Set E} (hs : NullMeasurableSet s μ)
    (hf : LipschitzOnWith K f s) : NullMeasurableSet (f '' s) ν :=
  hf.nullMeasurableSet_image μ ν hdim hs

/-- If a `μ`-null-measurable set `s : Set E` is covered by a countable family of `μ`-null-measurable
sets `t j` on each of which `f : E → F` is Lipschitz, and `finrank ℝ E ≤ finrank ℝ F`, then
`f '' s` is `ν`-null-measurable. -/
theorem image_of_countable_lipschitzOnWith {ι : Sort*} [Countable ι]
    {μ : Measure E} [IsAddHaarMeasure μ] (ν : Measure F) [IsAddHaarMeasure ν]
    (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ι → ℝ≥0} {f : E → F}
    {s : Set E} {t : ι → Set E} (hs : NullMeasurableSet s μ)
    (ht : ∀ j, NullMeasurableSet (t j) μ) (hcov : s ⊆ ⋃ j, t j)
    (hf : ∀ j, LipschitzOnWith (K j) f (t j)) : NullMeasurableSet (f '' s) ν := by
  have hs_eq : s = ⋃ j, s ∩ t j := by
    rw [← inter_iUnion, inter_eq_left.mpr hcov]
  rw [hs_eq]
  exact LipschitzOnWith.nullMeasurableSet_iUnion_image μ ν hdim
    (fun j ↦ (hf j).mono inter_subset_right) (fun j ↦ hs.inter (ht j))

end MeasureTheory.NullMeasurableSet

namespace LocallyLipschitzOn

/-- Locally Lipschitz maps on a `μ`-null-measurable set `s : Set E` send `s` to a
`ν`-null-measurable set whenever `finrank ℝ E ≤ finrank ℝ F`. -/
theorem nullMeasurableSet_image (μ : Measure E) [IsAddHaarMeasure μ]
    (ν : Measure F) [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F)
    {f : E → F} {s : Set E} (hf : LocallyLipschitzOn s f)
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (f '' s) ν := by
  have hopen : ∀ x ∈ s, ∃ U : Set E, ∃ K : ℝ≥0,
      IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K f (s ∩ U) := by
    intro x hx
    obtain ⟨K, t, ht, hft⟩ := hf hx
    obtain ⟨U, hUo, hxU, hUt⟩ := mem_nhdsWithin.mp ht
    exact ⟨U, K, hUo, hxU, hft.mono (by simpa only [inter_comm s U] using hUt)⟩
  choose U K hUo hxU hLip using fun x : s ↦ hopen x.val x.property
  obtain ⟨D, hDc, hDU⟩ := isOpen_iUnion_countable U hUo
  have hcov : s ⊆ ⋃ d : D, U d.val := by
    intro x hx
    have hxU' : x ∈ ⋃ y : s, U y := mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    rw [← hDU] at hxU'
    obtain ⟨d, hdD, hxd⟩ := mem_iUnion₂.mp hxU'
    exact mem_iUnion.mpr ⟨⟨d, hdD⟩, hxd⟩
  have : Countable D := hDc.to_subtype
  have hs_eq : s = ⋃ d : D, s ∩ U d.val := by
    rw [← inter_iUnion, inter_eq_left.mpr hcov]
  rw [hs_eq]
  exact LipschitzOnWith.nullMeasurableSet_iUnion_image μ ν hdim
    (fun d : D ↦ hLip d.val)
    (fun d : D ↦ hs.inter (hUo d.val).measurableSet.nullMeasurableSet)

end LocallyLipschitzOn

namespace LocallyLipschitz

/-- Every globally locally Lipschitz map between finite-dimensional real normed spaces with
`finrank ℝ E ≤ finrank ℝ F` preserves Haar-null-measurability. -/
theorem nullMeasurableSet_image (μ : Measure E) [IsAddHaarMeasure μ]
    (ν : Measure F) [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F)
    {f : E → F} (hf : LocallyLipschitz f) {s : Set E}
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (f '' s) ν :=
  hf.locallyLipschitzOn.nullMeasurableSet_image μ ν hdim hs

end LocallyLipschitz

end Fremlin262E

section VolumeSpecializations

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)]

/-- Volume specialization of `LipschitzOnWith.nullMeasurableSet_image`. -/
theorem LipschitzOnWith.nullMeasurableSet_image_volume
    (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ℝ≥0} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith K f s) (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (f '' s) volume :=
  hf.nullMeasurableSet_image volume volume hdim hs

/-- Volume specialization of `LipschitzWith.nullMeasurableSet_image`. -/
theorem LipschitzWith.nullMeasurableSet_image_volume
    (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) {s : Set E} (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (f '' s) volume :=
  hf.nullMeasurableSet_image volume volume hdim hs

/-- Volume specialization of `LocallyLipschitzOn.nullMeasurableSet_image`. -/
theorem LocallyLipschitzOn.nullMeasurableSet_image_volume
    (hdim : finrank ℝ E ≤ finrank ℝ F) {f : E → F} {s : Set E}
    (hf : LocallyLipschitzOn s f) (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (f '' s) volume :=
  hf.nullMeasurableSet_image volume volume hdim hs

/-- Volume specialization of `LocallyLipschitz.nullMeasurableSet_image`. -/
theorem LocallyLipschitz.nullMeasurableSet_image_volume
    (hdim : finrank ℝ E ≤ finrank ℝ F) {f : E → F}
    (hf : LocallyLipschitz f) {s : Set E} (hs : NullMeasurableSet s volume) :
    NullMeasurableSet (f '' s) volume :=
  hf.nullMeasurableSet_image volume volume hdim hs

end VolumeSpecializations

section Counterexamples

namespace MeasureTheory

private lemma volume_prod_univ_singleton_zero :
    (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma nullMeasurableSet_vitaliSetIco_prod_singleton_zero :
    NullMeasurableSet (Descriptive.vitaliSetIco ×ˢ ({0} : Set ℝ)) (volume : Measure (ℝ × ℝ)) :=
  NullMeasurableSet.of_null
    (measure_mono_null (prod_mono (subset_univ _) Subset.rfl) volume_prod_univ_singleton_zero)

/-- **Dimension-inequality sharpness:** $\pi_1 : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is
$1$-Lipschitz, yet there exists a `volume`-null-measurable subset of $\mathbb{R} \times \mathbb{R}$
whose image under $\pi_1$ is not Lebesgue null-measurable. -/
theorem exists_lipschitzWith_nullMeasurableSet_not_nullMeasurableSet_image_prod_fst :
    LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) ∧ ∃ s : Set (ℝ × ℝ),
      NullMeasurableSet s volume ∧ ¬ NullMeasurableSet (Prod.fst '' s) volume := by
  refine ⟨LipschitzWith.prod_fst, Descriptive.vitaliSetIco ×ˢ ({0} : Set ℝ),
    nullMeasurableSet_vitaliSetIco_prod_singleton_zero, ?_⟩
  rw [fst_image_prod _ (singleton_nonempty 0)]
  exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet

/-- **Non-upgradeability to Borel measurability:** even for the $1$-Lipschitz identity map on
$\mathbb{R} \times \mathbb{R}$, a `volume`-null-measurable subset need not map to a Borel
measurable set. -/
theorem exists_nullMeasurableSet_id_image_not_measurableSet_prod :
    ∃ s : Set (ℝ × ℝ), NullMeasurableSet s volume ∧ ¬ MeasurableSet (id '' s) := by
  refine ⟨Descriptive.vitaliSetIco ×ˢ ({0} : Set ℝ),
    nullMeasurableSet_vitaliSetIco_prod_singleton_zero, ?_⟩
  rw [image_id]
  intro hmeas
  have hpre : MeasurableSet ((fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹'
      (Descriptive.vitaliSetIco ×ˢ ({0} : Set ℝ))) :=
    (continuous_id.prodMk continuous_const).measurable hmeas
  have hEq : (fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹' (Descriptive.vitaliSetIco ×ˢ ({0} : Set ℝ)) =
      Descriptive.vitaliSetIco := by
    ext x
    simp
  rw [hEq] at hpre
  exact Descriptive.isVitaliSet_vitaliSetIco.not_measurableSet hpre

private lemma volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ (ENNReal.ofReal (2 / 3)) ^ n := by
  induction n with
  | zero =>
    rw [preCantorSet_zero, pow_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  | succ n ih =>
    rw [preCantorSet_succ]
    have hsmul1 : (fun x : ℝ ↦ x / 3) '' preCantorSet n = (3⁻¹ : ℝ) • preCantorSet n := by
      ext y
      simp only [mem_image, mem_smul_set, smul_eq_mul, div_eq_inv_mul]
    have hsmul2 : (fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n =
        (2 / 3 : ℝ) +ᵥ ((3⁻¹ : ℝ) • preCantorSet n) := by
      ext y
      simp only [mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
        mem_smul_set_iff_inv_smul_mem₀ (show (3⁻¹ : ℝ) ≠ 0 by positivity), smul_eq_mul, inv_inv]
      constructor
      · rintro ⟨x, hx, rfl⟩
        convert hx using 1
        ring
      · intro hy
        refine ⟨3 * y - 2, ?_, by ring⟩
        convert hy using 1
        ring
    have hvol1 : volume ((fun x : ℝ ↦ x / 3) '' preCantorSet n) =
        ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
      rw [hsmul1, addHaar_smul volume (3⁻¹ : ℝ) (preCantorSet n)]
      simp [abs_of_nonneg (show (0 : ℝ) ≤ 3⁻¹ by positivity), one_div]
    have hvol2 : volume ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) =
        ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
      rw [hsmul2, measure_vadd, addHaar_smul volume (3⁻¹ : ℝ) (preCantorSet n)]
      simp [abs_of_nonneg (show (0 : ℝ) ≤ 3⁻¹ by positivity), one_div]
    calc
      volume ((fun x ↦ x / 3) '' preCantorSet n ∪ (fun x ↦ (2 + x) / 3) '' preCantorSet n)
          ≤ volume ((fun x ↦ x / 3) '' preCantorSet n) +
              volume ((fun x ↦ (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
      _ = (ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3)) * volume (preCantorSet n) := by
            rw [hvol1, hvol2, add_mul]
      _ = ENNReal.ofReal (2 / 3) * volume (preCantorSet n) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            norm_num
      _ ≤ ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (2 / 3)) ^ n := by gcongr
      _ = (ENNReal.ofReal (2 / 3)) ^ (n + 1) := by rw [pow_succ']

private lemma volume_cantorSet_eq_zero : volume cantorSet = 0 := by
  refine le_antisymm ?_ zero_le
  have hle : ∀ n : ℕ, volume cantorSet ≤ (ENNReal.ofReal (2 / 3)) ^ n := fun n ↦
    (measure_mono (Set.iInter_subset _ n)).trans (volume_preCantorSet_le n)
  have htend : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (2 / 3)) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr (by norm_num))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle

/-- **Lipschitzness sharpness:** continuity alone does not preserve Lebesgue null-measurability on
$\mathbb{R}$; there exists a continuous map $f : \mathbb{R} \to \mathbb{R}$ and a Lebesgue-null
set $s \subseteq \mathbb{R}$ whose image $f(s)$ is not Lebesgue null-measurable. -/
theorem exists_continuous_null_not_nullMeasurableSet_image_real :
    ∃ f : ℝ → ℝ, Continuous f ∧
      ∃ s : Set ℝ, volume s = 0 ∧ ¬ NullMeasurableSet (f '' s) volume := by
  let toFin2 : (ℕ → Bool) → (ℕ → Fin 2) := fun b i ↦ cond (b i) (1 : Fin 2) 0
  have htoFin2_cont : Continuous toFin2 := continuous_pi fun i ↦ by
    refine Continuous.comp (g := fun t : Bool ↦ cond t (1 : Fin 2) 0)
      continuous_of_discreteTopology (continuous_apply i)
  let φ : cantorSet → ℝ := fun x ↦ Real.ofDigits (toFin2 (cantorSetHomeomorphNatToBool x))
  have hφ_cont : Continuous φ :=
    Real.continuous_ofDigits.comp (htoFin2_cont.comp cantorSetHomeomorphNatToBool.continuous)
  have hφ_surj : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ x : cantorSet, φ x = y := by
    intro y hy
    obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two hy
    let b : ℕ → Bool := fun i ↦ decide (d i = 1)
    have hdb : toFin2 b = d := by
      ext i
      have hdi : d i = 0 ∨ d i = 1 := by omega
      rcases hdi with h | h <;> simp [toFin2, b, h]
    refine ⟨cantorSetHomeomorphNatToBool.symm b, ?_⟩
    simp [φ, hdb, hd]
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_cantorSet ⟨φ, hφ_cont⟩
  refine ⟨g, g.continuous, cantorSet ∩ g ⁻¹' Descriptive.vitaliSetIco, ?_, ?_⟩
  · exact measure_mono_null inter_subset_left volume_cantorSet_eq_zero
  · have himg : g '' (cantorSet ∩ g ⁻¹' Descriptive.vitaliSetIco) = Descriptive.vitaliSetIco := by
      ext y
      constructor
      · rintro ⟨x, ⟨_, hgx⟩, rfl⟩
        exact hgx
      · intro hy
        have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 :=
          Ico_subset_Icc_self (Descriptive.vitaliSetIco_subset_Ico hy)
        obtain ⟨⟨x, hxC⟩, hφx⟩ := hφ_surj y hyIcc
        have hgx : g x = y := by
          have hg' := DFunLike.congr_fun hg ⟨x, hxC⟩
          simpa [ContinuousMap.restrict_apply, φ] using hg'.trans hφx
        exact ⟨x, ⟨hxC, by simpa [mem_preimage, hgx] using hy⟩, hgx⟩
    rw [himg]
    exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet

end MeasureTheory

end Counterexamples
