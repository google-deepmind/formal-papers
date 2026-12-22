/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.BrezisLieb
public import Mathlib.MeasureTheory.Function.UnifTight

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform Integrability, Tail Concentration, and Bochner–Vitali Convergence

This module develops uniform integrability and tail concentration (`UI&T`) for families of
Bochner-integrable functions on arbitrary measure spaces `(α, μ)` and establishes the Bochner
`L¹` Vitali convergence theorem, Riesz–Scheffé `L¹` criterion, continuous composition under
convergence in measure, and separation witnesses on `(ℝ, volume)`:

1. **Equi-integrability, tail concentration, and `UI&T` (`IsEquiIntegrable`,
   `IsTailConcentrated`, `IsUIAndTight`)**: explicit `L¹` tail definitions, unfolding APIs,
   finite-measure simplification (`isUIAndTight_of_finiteMeasure`), and exact equivalences with
   Mathlib's `UniformIntegrable g 1 μ` and `UnifTight g 1 μ`
   (`bddAbove_and_isEquiIntegrable_iff_uniformIntegrable`, `isTailConcentrated_iff_unifTight`,
   `isUIAndTight_iff_uniformIntegrable_and_unifTight`).
2. **Bochner–Vitali `L¹` convergence (`tendsto_integral_norm_sub_iff_isUIAndTight`,
   `tendsto_integral_sub_of_tendsto_integral_norm_sub`)**: for sequences of `μ`-integrable
   functions `g n` and `g₀`, `∫ x, ‖g n x - g₀ x‖ ∂μ → 0` if and only if `g n → g₀` in
   `μ`-measure and `{g n}` is `UI&T` (implying `∫ x, g n x ∂μ → ∫ x, g₀ x ∂μ` when `E` is a
   real Banach space).
3. **Riesz–Scheffé `L¹` criterion and continuous composition in measure**:
   `tendsto_integral_norm_sub_and_isUIAndTight_of_tendstoInMeasure` (deducing `L¹` convergence
   and `UI&T` from convergence in measure plus `∫ ‖g n‖ → ∫ ‖g₀‖` via the Brezis–Lieb /
   Riesz–Scheffé theorem) and `TendstoInMeasure.comp_continuous_of_integrable` (preserving
   convergence in measure under continuous maps on proper normed spaces when the limit is
   integrable).
4. **Separation witnesses on `(ℝ, volume)`**: `isUIAndTight_const`,
   `isEquiIntegrable_escapingBubbleSeq` paired with `not_isTailConcentrated_escapingBubbleSeq`
   (translating unit intervals `1_{[n, n + 1]}`), and `isTailConcentrated_spikeSeq` paired with
   `not_isEquiIntegrable_spikeSeq` (contracting spikes `(n + 1) * 1_{(0, 1/(n+1))}`).

## Main declarations

* `MeasureTheory.IsEquiIntegrable`, `MeasureTheory.isEquiIntegrable_def`,
  `MeasureTheory.isEquiIntegrable_iff`.
* `MeasureTheory.IsTailConcentrated`, `MeasureTheory.isTailConcentrated_def`,
  `MeasureTheory.isTailConcentrated_iff`.
* `MeasureTheory.IsUIAndTight`, `MeasureTheory.isUIAndTight_def`, `MeasureTheory.isUIAndTight_iff`.
* `MeasureTheory.bddAbove_and_isEquiIntegrable_iff_uniformIntegrable`,
  `MeasureTheory.isTailConcentrated_iff_unifTight`,
  `MeasureTheory.isUIAndTight_iff_uniformIntegrable_and_unifTight`,
  `MeasureTheory.isTailConcentrated_of_finiteMeasure`,
  `MeasureTheory.isUIAndTight_of_finiteMeasure`.
* `MeasureTheory.tendsto_integral_norm_sub_iff_isUIAndTight`,
  `MeasureTheory.tendsto_integral_sub_of_tendsto_integral_norm_sub`,
  `MeasureTheory.tendsto_integral_norm_sub_and_isUIAndTight_of_tendstoInMeasure`,
  `MeasureTheory.TendstoInMeasure.comp_continuous_of_integrable`.
* `MeasureTheory.isUIAndTight_const`, `MeasureTheory.escapingBubbleSeq`,
  `MeasureTheory.isEquiIntegrable_escapingBubbleSeq`,
  `MeasureTheory.not_isTailConcentrated_escapingBubbleSeq`, `MeasureTheory.spikeSeq`,
  `MeasureTheory.isTailConcentrated_spikeSeq`, `MeasureTheory.not_isEquiIntegrable_spikeSeq`.

## References

* Mahesh Godavarti, *Convergence of Differential Entropies -- II*, arXiv:2602.13493 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Definitions

variable {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- A family `g : ι → α → E` is *equi-integrable* with respect to `μ` if each `g i` is
integrable and for every `ε > 0` there exists `M > 0` such that
`∫ x in {x | M < ‖g i x‖}, ‖g i x‖ ∂μ < ε` for all `i`. -/
def IsEquiIntegrable (g : ι → α → E) (μ : Measure α) : Prop :=
  (∀ i, Integrable (g i) μ) ∧ ∀ ε > 0, ∃ M > 0, ∀ i, ∫ x in {x | M < ‖g i x‖}, ‖g i x‖ ∂μ < ε

/-- Definitional unfolding of `IsEquiIntegrable`. -/
theorem isEquiIntegrable_def (g : ι → α → E) (μ : Measure α) :
    IsEquiIntegrable g μ ↔
      (∀ i, Integrable (g i) μ) ∧
        ∀ ε > 0, ∃ M > 0, ∀ i, ∫ x in {x | M < ‖g i x‖}, ‖g i x‖ ∂μ < ε :=
  Iff.rfl

/-- Simp/grind normal form for `IsEquiIntegrable`. -/
@[simp, grind =]
theorem isEquiIntegrable_iff {g : ι → α → E} {μ : Measure α} :
    IsEquiIntegrable g μ ↔
      (∀ i, Integrable (g i) μ) ∧
        ∀ ε > 0, ∃ M > 0, ∀ i, ∫ x in {x | M < ‖g i x‖}, ‖g i x‖ ∂μ < ε :=
  Iff.rfl

/-- A family `g : ι → α → E` is *tail-concentrated* (tight in `L¹(μ)`) if each `g i` is
integrable and for every `ε > 0` there exists `K : Set α` with `μ K < ∞` such that
`∫ x in Kᶜ, ‖g i x‖ ∂μ < ε` for all `i`. -/
def IsTailConcentrated (g : ι → α → E) (μ : Measure α) : Prop :=
  (∀ i, Integrable (g i) μ) ∧ ∀ ε > 0, ∃ K : Set α, μ K < ∞ ∧ ∀ i, ∫ x in Kᶜ, ‖g i x‖ ∂μ < ε

/-- Definitional unfolding of `IsTailConcentrated`. -/
theorem isTailConcentrated_def (g : ι → α → E) (μ : Measure α) :
    IsTailConcentrated g μ ↔
      (∀ i, Integrable (g i) μ) ∧
        ∀ ε > 0, ∃ K : Set α, μ K < ∞ ∧ ∀ i, ∫ x in Kᶜ, ‖g i x‖ ∂μ < ε :=
  Iff.rfl

/-- Simp/grind normal form for `IsTailConcentrated`. -/
@[simp, grind =]
theorem isTailConcentrated_iff {g : ι → α → E} {μ : Measure α} :
    IsTailConcentrated g μ ↔
      (∀ i, Integrable (g i) μ) ∧
        ∀ ε > 0, ∃ K : Set α, μ K < ∞ ∧ ∀ i, ∫ x in Kᶜ, ‖g i x‖ ∂μ < ε :=
  Iff.rfl

/-- A family `g : ι → α → E` is *uniformly integrable and tight* (`UI&T`) with respect to `μ` if
the `L¹` norms `∫ x, ‖g i x‖ ∂μ` are uniformly bounded above, `g` is equi-integrable, and `g` is
tail-concentrated. -/
def IsUIAndTight (g : ι → α → E) (μ : Measure α) : Prop :=
  BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) ∧ IsEquiIntegrable g μ ∧ IsTailConcentrated g μ

/-- Definitional unfolding of `IsUIAndTight`. -/
theorem isUIAndTight_def (g : ι → α → E) (μ : Measure α) :
    IsUIAndTight g μ ↔
      BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) ∧
        IsEquiIntegrable g μ ∧ IsTailConcentrated g μ :=
  Iff.rfl

/-- Simp/grind normal form for `IsUIAndTight`. -/
@[simp, grind =]
theorem isUIAndTight_iff {g : ι → α → E} {μ : Measure α} :
    IsUIAndTight g μ ↔
      BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) ∧
        IsEquiIntegrable g μ ∧ IsTailConcentrated g μ :=
  Iff.rfl

variable {g : ι → α → E} {μ : Measure α}

/-- Every member of an equi-integrable family is Bochner integrable. -/
theorem IsEquiIntegrable.integrable (hg : IsEquiIntegrable g μ) (i : ι) : Integrable (g i) μ :=
  hg.1 i

/-- Every member of a tail-concentrated family is Bochner integrable. -/
theorem IsTailConcentrated.integrable (hg : IsTailConcentrated g μ) (i : ι) : Integrable (g i) μ :=
  hg.1 i

/-- Every member of a `UI&T` family is Bochner integrable. -/
theorem IsUIAndTight.integrable (hg : IsUIAndTight g μ) (i : ι) : Integrable (g i) μ :=
  hg.2.1.integrable i

/-- The `L¹` norms `∫ x, ‖g i x‖ ∂μ` of a `UI&T` family are uniformly bounded above. -/
theorem IsUIAndTight.bddAbove_integral_norm (hg : IsUIAndTight g μ) :
    BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) :=
  hg.1

/-- A `UI&T` family is equi-integrable. -/
theorem IsUIAndTight.equiIntegrable (hg : IsUIAndTight g μ) : IsEquiIntegrable g μ :=
  hg.2.1

/-- A `UI&T` family is tail-concentrated. -/
theorem IsUIAndTight.tailConcentrated (hg : IsUIAndTight g μ) : IsTailConcentrated g μ :=
  hg.2.2

/-- Reindexing preserves equi-integrability. -/
theorem IsEquiIntegrable.comp {ι' : Type*} (hg : IsEquiIntegrable g μ) (φ : ι' → ι) :
    IsEquiIntegrable (g ∘ φ) μ := by
  refine ⟨fun j ↦ hg.integrable (φ j), fun ε hε ↦ ?_⟩
  obtain ⟨M, hM, hbound⟩ := hg.2 ε hε
  exact ⟨M, hM, fun j ↦ hbound (φ j)⟩

/-- Reindexing preserves tail concentration. -/
theorem IsTailConcentrated.comp {ι' : Type*} (hg : IsTailConcentrated g μ) (φ : ι' → ι) :
    IsTailConcentrated (g ∘ φ) μ := by
  refine ⟨fun j ↦ hg.integrable (φ j), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hbound⟩ := hg.2 ε hε
  exact ⟨K, hK, fun j ↦ hbound (φ j)⟩

/-- Reindexing preserves `UI&T`. -/
theorem IsUIAndTight.comp {ι' : Type*} (hg : IsUIAndTight g μ) (φ : ι' → ι) :
    IsUIAndTight (g ∘ φ) μ :=
  ⟨hg.bddAbove_integral_norm.mono (Set.range_comp_subset_range φ (fun i ↦ ∫ x, ‖g i x‖ ∂μ)),
    hg.equiIntegrable.comp φ, hg.tailConcentrated.comp φ⟩

end Definitions

section MathlibEquivalences

variable {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {g : ι → α → E} {μ : Measure α}

private lemma integral_norm_eq_toReal_eLpNorm_one {h : α → E} (hh : Integrable h μ) :
    ∫ x, ‖h x‖ ∂μ = (eLpNorm h 1 μ).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma ofReal_setIntegral_norm_eq_eLpNorm_indicator {h : α → E} (hh : Integrable h μ)
    {s : Set α} (hs : NullMeasurableSet s μ) :
    ENNReal.ofReal (∫ x in s, ‖h x‖ ∂μ) = eLpNorm (s.indicator h) 1 μ := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs,
    eLpNorm_one_eq_lintegral_eNorm hh.restrict.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hh.restrict]

private lemma setIntegral_norm_eq_toReal_eLpNorm_indicator {h : α → E} (hh : Integrable h μ)
    {s : Set α} (hs : NullMeasurableSet s μ) :
    ∫ x in s, ‖h x‖ ∂μ = (eLpNorm (s.indicator h) 1 μ).toReal := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, integral_norm_eq_toReal_eLpNorm_one hh.restrict]

/-- Equi-integrability of an integrable family `g` implies Mathlib's `UnifIntegrable g 1 μ`. -/
theorem IsEquiIntegrable.unifIntegrable (hg : IsEquiIntegrable g μ) : UnifIntegrable g 1 μ := by
  refine unifIntegrable_of le_rfl ENNReal.one_ne_top
    (fun i ↦ (hg.integrable i).aestronglyMeasurable) fun ε hε ↦ ?_
  rcases eq_top_or_lt_top ε with rfl | hε_top
  · exact ⟨0, fun _ ↦ le_top⟩
  obtain ⟨M, _, hM⟩ := hg.2 ε.toReal (ENNReal.toReal_pos hε.ne' hε_top.ne)
  refine ⟨(M + 1).toNNReal, fun i ↦ ?_⟩
  let s : Set α := {x : α | (M + 1).toNNReal ≤ ‖g i x‖₊}
  have hs_meas : NullMeasurableSet s μ :=
    nullMeasurableSet_le aemeasurable_const
      (hg.integrable i).aestronglyMeasurable.nnNorm.aemeasurable
  rw [← ENNReal.ofReal_toReal hε_top.ne,
    ← ofReal_setIntegral_norm_eq_eLpNorm_indicator (hg.integrable i) hs_meas]
  refine ENNReal.ofReal_le_ofReal
    ((setIntegral_mono_set (hg.integrable i).norm.integrableOn ?_ ?_).trans (hM i).le)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards with x hx
    change (M + 1).toNNReal ≤ ‖g i x‖₊ at hx
    exact lt_of_lt_of_le (by linarith) ((NNReal.coe_le_coe.mpr hx).trans' (Real.le_coe_toNNReal _))

/-- Uniform `L¹` boundedness together with equi-integrability is equivalent to Mathlib's
`UniformIntegrable g 1 μ` on any measure space. -/
theorem bddAbove_and_isEquiIntegrable_iff_uniformIntegrable :
    (BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) ∧ IsEquiIntegrable g μ) ↔
      UniformIntegrable g 1 μ := by
  refine ⟨fun ⟨⟨C, hC⟩, heq⟩ ↦ ⟨heq.unifIntegrable,
      lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le fun i ↦ ?_) (by finiteness)⟩,
    fun hUI ↦ ?_⟩
  · have hi := heq.integrable i
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    exact ENNReal.ofReal_le_ofReal (hC ⟨i, rfl⟩)
  · have hg : ∀ i, Integrable (g i) μ := fun i ↦
      memLp_one_iff_integrable.mp (hUI.memLp one_ne_zero i)
    refine ⟨⟨(⨆ j, eLpNorm (g j) 1 μ).toReal, ?_⟩, hg, fun ε hε ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [integral_norm_eq_toReal_eLpNorm_one (hg i)]
      exact ENNReal.toReal_mono hUI.iSup_eLpNorm_lt.ne (le_iSup (fun j ↦ eLpNorm (g j) 1 μ) i)
    · obtain ⟨M, hM⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top
        (ENNReal.ofReal_pos.mpr (half_pos hε))
      refine ⟨(M : ℝ) + 1, by positivity, fun i ↦ ?_⟩
      let s : Set α := {x : α | M ≤ ‖g i x‖₊}
      have hs_meas : NullMeasurableSet s μ :=
        nullMeasurableSet_le aemeasurable_const
          (hg i).aestronglyMeasurable.nnNorm.aemeasurable
      have hsub : {x : α | (M : ℝ) + 1 < ‖g i x‖} ≤ᵐ[μ] s :=
        Eventually.of_forall fun x hx ↦ by
          change (M : ℝ) + 1 < ‖g i x‖ at hx
          change M ≤ ‖g i x‖₊
          exact NNReal.coe_le_coe.mp (by change (M : ℝ) ≤ ‖g i x‖; linarith)
      have hmono := setIntegral_mono_set (hg i).norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub
      rw [setIntegral_norm_eq_toReal_eLpNorm_indicator (hg i) hs_meas] at hmono
      have hle : (eLpNorm (s.indicator (g i)) 1 μ).toReal ≤ ε / 2 :=
        ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hM i)
      linarith

/-- For an integrable family `g`, tail concentration is equivalent to Mathlib's
`UnifTight g 1 μ`. -/
theorem isTailConcentrated_iff_unifTight (hg : ∀ i, Integrable (g i) μ) :
    IsTailConcentrated g μ ↔ UnifTight g 1 μ := by
  refine ⟨fun htc ε hε ↦ ?_, fun hut ↦ ⟨hg, fun ε hε ↦ ?_⟩⟩
  · rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, by simp⟩
    obtain ⟨K, hK, hbound⟩ := htc.2 ε.toReal (ENNReal.toReal_pos hε.ne' hε_top.ne)
    refine ⟨toMeasurable μ K, (measure_toMeasurable K).symm ▸ hK.ne, fun i ↦ ?_⟩
    let s : Set α := (toMeasurable μ K)ᶜ
    have hmeas : NullMeasurableSet s μ :=
      (measurableSet_toMeasurable μ K).compl.nullMeasurableSet
    rw [← ENNReal.ofReal_toReal hε_top.ne,
      ← ofReal_setIntegral_norm_eq_eLpNorm_indicator (hg i) hmeas]
    exact ENNReal.ofReal_le_ofReal
      ((setIntegral_mono_set (hg i).norm.integrableOn (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x hx ↦
          compl_subset_compl.mpr (subset_toMeasurable μ K) hx)).trans (hbound i).le)
  · obtain ⟨K, hKm, hK, hbound⟩ :=
      hut.exists_measurableSet_indicator (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    refine ⟨K, hK, fun i ↦ ?_⟩
    rw [setIntegral_norm_eq_toReal_eLpNorm_indicator (hg i) hKm.compl.nullMeasurableSet]
    have hle : (eLpNorm (Kᶜ.indicator (g i)) 1 μ).toReal ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hbound i)
    linarith

/-- On any measure space, `IsUIAndTight g μ` is equivalent to `UniformIntegrable g 1 μ ∧
UnifTight g 1 μ`. -/
theorem isUIAndTight_iff_uniformIntegrable_and_unifTight :
    IsUIAndTight g μ ↔ UniformIntegrable g 1 μ ∧ UnifTight g 1 μ := by
  rw [isUIAndTight_iff, ← and_assoc, bddAbove_and_isEquiIntegrable_iff_uniformIntegrable]
  refine ⟨fun ⟨hUI, htc⟩ ↦ ⟨hUI, (isTailConcentrated_iff_unifTight
      (fun i ↦ memLp_one_iff_integrable.mp (hUI.memLp one_ne_zero i))).mp htc⟩,
    fun ⟨hUI, hut⟩ ↦ ⟨hUI, (isTailConcentrated_iff_unifTight
      (fun i ↦ memLp_one_iff_integrable.mp (hUI.memLp one_ne_zero i))).mpr hut⟩⟩

/-- On a finite measure space, every family of integrable functions is automatically
tail-concentrated. -/
theorem isTailConcentrated_of_finiteMeasure [IsFiniteMeasure μ] (hg : ∀ i, Integrable (g i) μ) :
    IsTailConcentrated g μ :=
  (isTailConcentrated_iff_unifTight hg).mpr (fun ε _ ↦ ⟨Set.univ, measure_ne_top μ _, fun i ↦ by
    simp⟩)

/-- On a finite measure space, an equi-integrable family has uniformly bounded `L¹` norms. -/
theorem IsEquiIntegrable.bddAbove_of_finiteMeasure [IsFiniteMeasure μ]
    (hg : IsEquiIntegrable g μ) :
    BddAbove (Set.range fun i ↦ ∫ x, ‖g i x‖ ∂μ) := by
  obtain ⟨M, _, hM⟩ := hg.2 1 zero_lt_one
  refine ⟨M * μ.real Set.univ + 1, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  let s : Set α := {x | M < ‖g i x‖}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const (hg.integrable i).aestronglyMeasurable.norm.aemeasurable
  have hsplit := integral_add_compl₀ hs (hg.integrable i).norm
  have h1 : ∫ x in sᶜ, ‖g i x‖ ∂μ ≤ M * μ.real Set.univ := by
    calc ∫ x in sᶜ, ‖g i x‖ ∂μ
        ≤ ∫ _ in sᶜ, M ∂μ := setIntegral_mono_ae_restrict (hg.integrable i).norm.integrableOn
            (integrableOn_const (by finiteness))
            (by filter_upwards [ae_restrict_mem₀ hs.compl] with x hx; exact not_lt.mp hx)
      _ = M * μ.real sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * μ.real Set.univ := mul_le_mul_of_nonneg_left
            (measureReal_mono (subset_univ _) (measure_ne_top μ _)) (by positivity)
  linarith [hM i]

/-- On a finite measure space, `IsUIAndTight g μ`, `IsEquiIntegrable g μ`, and
`UniformIntegrable g 1 μ` all coincide. -/
theorem isUIAndTight_of_finiteMeasure [IsFiniteMeasure μ] :
    IsUIAndTight g μ ↔ UniformIntegrable g 1 μ := by
  rw [isUIAndTight_iff_uniformIntegrable_and_unifTight]
  exact and_iff_left fun ε _ ↦ ⟨Set.univ, measure_ne_top μ _, fun i ↦ by simp⟩

end MathlibEquivalences

section VitaliAndRieszScheffe

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}

/-- **Bochner–Vitali `L¹` convergence theorem**: for sequences of `μ`-integrable functions
`g n` and `g₀`, `∫ x, ‖g n x - g₀ x‖ ∂μ → 0` if and only if `g n → g₀` in `μ`-measure and
`{g n}` is `UI&T`. -/
theorem tendsto_integral_norm_sub_iff_isUIAndTight
    {g : ℕ → α → E} {g₀ : α → E}
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : Integrable g₀ μ) :
    Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0) ↔
      TendstoInMeasure μ g atTop g₀ ∧ IsUIAndTight g μ := by
  have h_eLp : ∀ n, eLpNorm (g n - g₀) 1 μ = ENNReal.ofReal (∫ x, ‖g n x - g₀ x‖ ∂μ) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hg n).sub hg₀).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hg n).sub hg₀)]
    rfl
  have h_tendsto :
      Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ eLpNorm (g n - g₀) 1 μ) atTop (𝓝 0) := by
    simp_rw [h_eLp]
    refine ⟨fun h ↦ by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h,
      fun h ↦ ?_⟩
    have htr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [ENNReal.toReal_zero, Function.comp_def] at htr
    exact htr.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [h_tendsto, ← tendstoInMeasure_iff_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n ↦ memLp_one_iff_integrable.mpr (hg n)) (memLp_one_iff_integrable.mpr hg₀),
    isUIAndTight_iff_uniformIntegrable_and_unifTight]
  refine ⟨fun ⟨hm, hui, hut⟩ ↦ ⟨hm, ⟨hui, ?_⟩, hut⟩,
    fun ⟨hm, hui, hut⟩ ↦ ⟨hm, hui.unifIntegrable, hut⟩⟩
  have hL1' : Tendsto (fun n ↦ eLpNorm (g n - g₀) 1 μ) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n ↦ memLp_one_iff_integrable.mpr (hg n))
      (memLp_one_iff_integrable.mpr hg₀)).mp ⟨hm, hui, hut⟩
  obtain ⟨C, hC⟩ := (h_tendsto.mpr hL1').bddAbove_range
  refine lt_of_le_of_lt (b := ENNReal.ofReal (C + ∫ x, ‖g₀ x‖ ∂μ)) (iSup_le fun n ↦ ?_)
    (by finiteness)
  rw [eLpNorm_one_eq_lintegral_eNorm (hg n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hg n)]
  have htri : ∫ x, ‖g n x‖ ∂μ ≤ (∫ x, ‖g n x - g₀ x‖ ∂μ) + ∫ x, ‖g₀ x‖ ∂μ := by
    calc ∫ x, ‖g n x‖ ∂μ
        ≤ ∫ x, (‖g n x - g₀ x‖ + ‖g₀ x‖) ∂μ :=
            integral_mono (hg n).norm (((hg n).sub hg₀).norm.add hg₀.norm)
              fun x ↦ norm_le_norm_sub_add (g n x) (g₀ x)
      _ = (∫ x, ‖g n x - g₀ x‖ ∂μ) + ∫ x, ‖g₀ x‖ ∂μ :=
            integral_add ((hg n).sub hg₀).norm hg₀.norm
  exact ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])

/-- For Bochner-integrable functions valued in a real normed space `E`, `L¹` convergence
`∫ x, ‖g n x - g₀ x‖ ∂μ → 0` implies convergence of Bochner integrals
`∫ x, g n x ∂μ → ∫ x, g₀ x ∂μ`. -/
theorem tendsto_integral_sub_of_tendsto_integral_norm_sub
    [NormedSpace ℝ E] {g : ℕ → α → E} {g₀ : α → E}
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : Integrable g₀ μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hL1
  rw [← integral_sub (hg n) hg₀]
  exact norm_integral_le_integral_norm _

/-- **Riesz–Scheffé `L¹` and `UI&T` criterion**: if `g n, g₀` are `μ`-integrable, `g n → g₀`
in `μ`-measure, and `∫ x, ‖g n x‖ ∂μ → ∫ x, ‖g₀ x‖ ∂μ`, then `∫ x, ‖g n x - g₀ x‖ ∂μ → 0` and
`{g n}` is `UI&T`. -/
theorem tendsto_integral_norm_sub_and_isUIAndTight_of_tendstoInMeasure
    {g : ℕ → α → E} {g₀ : α → E}
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : Integrable g₀ μ)
    (hm : TendstoInMeasure μ g atTop g₀)
    (hnorm : Tendsto (fun n ↦ ∫ x, ‖g n x‖ ∂μ) atTop (𝓝 (∫ x, ‖g₀ x‖ ∂μ))) :
    Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0) ∧ IsUIAndTight g μ := by
  have heLp : Tendsto (fun n ↦ eLpNorm (g n) 1 μ) atTop (𝓝 (eLpNorm g₀ 1 μ)) := by
    have h_eq : ∀ h : α → E, Integrable h μ → ENNReal.ofReal (∫ x, ‖h x‖ ∂μ) = eLpNorm h 1 μ :=
      fun h hh ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hh]
    simpa only [Function.comp_def, h_eq (g _) (hg _), h_eq g₀ hg₀] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hsub := (tendsto_eLpNorm_sub_iff_of_tendstoInMeasure one_ne_zero ENNReal.one_ne_top
    (fun n ↦ memLp_one_iff_integrable.mpr (hg n)) (memLp_one_iff_integrable.mpr hg₀) hm).mpr heLp
  have hL1 : Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0) := by
    have htr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
    simp only [ENNReal.toReal_zero, Function.comp_def] at htr
    exact htr.congr fun n ↦ (integral_norm_eq_toReal_eLpNorm_one ((hg n).sub hg₀)).symm
  exact ⟨hL1, ((tendsto_integral_norm_sub_iff_isUIAndTight hg hg₀).mp hL1).2⟩

/-- Continuous composition preserves convergence in `μ`-measure along any filter when the target
domain is a proper normed space and the limit function `g₀` is `μ`-integrable. -/
theorem TendstoInMeasure.comp_continuous_of_integrable
    {ι F : Type*} [ProperSpace E] [PseudoMetricSpace F]
    {l : Filter ι} {g : ι → α → E} {g₀ : α → E} {φ : E → F}
    (hg₀ : Integrable g₀ μ) (hg : TendstoInMeasure μ g l g₀) (hφ : Continuous φ) :
    TendstoInMeasure μ (fun i x ↦ φ (g i x)) l (fun x ↦ φ (g₀ x)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  set I : ℝ := ∫ x, ‖g₀ x‖ ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨R, hR1, hR_tail⟩ : ∃ R : ℝ, 1 ≤ R ∧ μ {x | R ≤ ‖g₀ x‖} ≤ η / 2 := by
    rcases eq_top_or_lt_top (η / 2) with htop | hlt
    · exact ⟨1, le_rfl, htop ▸ le_top⟩
    have hhalf_pos : 0 < (η / 2).toReal :=
      ENNReal.toReal_pos (ENNReal.half_pos hη.ne').ne' hlt.ne
    refine ⟨max 1 ((I + 1) / (η / 2).toReal), le_max_left _ _, ?_⟩
    set R := max 1 ((I + 1) / (η / 2).toReal)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmarkov : ENNReal.ofReal R * μ {x | R ≤ ‖g₀ x‖} ≤ ENNReal.ofReal I := by
      have hm := mul_meas_ge_le_lintegral₀ hg₀.aestronglyMeasurable.eNorm (ENNReal.ofReal R)
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hg₀] at hm
      have hmeas_eq : {x | ENNReal.ofReal R ≤ ‖g₀ x‖ₑ} = {x | R ≤ ‖g₀ x‖} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
      rwa [hmeas_eq] at hm
    have hle_div : μ {x | R ≤ ‖g₀ x‖} ≤ ENNReal.ofReal I / ENNReal.ofReal R :=
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hR_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top) |>.mpr (by rwa [mul_comm])
    refine hle_div.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hR_pos, ← ENNReal.ofReal_toReal hlt.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hR_pos]
    have hR2 : (I + 1) / (η / 2).toReal ≤ R := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hR2 hhalf_pos.le
    rw [div_mul_cancel₀ _ hhalf_pos.ne'] at hmul
    linarith
  obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous hφ.continuousOn)
    ε hε
  set δ : ℝ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' zero_lt_one
  filter_upwards [(tendstoInMeasure_iff_dist.mp hg δ hδ)
    (Iio_mem_nhds (ENNReal.half_pos hη.ne'))] with i hi
  change μ {x | δ ≤ dist (g i x) (g₀ x)} < η / 2 at hi
  have hsub : {x | ε ≤ dist (φ (g i x)) (φ (g₀ x))} ⊆
      {x | R ≤ ‖g₀ x‖} ∪ {x | δ ≤ dist (g i x) (g₀ x)} := by
    intro x hx
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hg₀_ball : g₀ x ∈ Metric.closedBall (0 : E) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hnot.1]
    have hgi_ball : g i x ∈ Metric.closedBall (0 : E) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖g i x‖ ≤ ‖g₀ x‖ + dist (g i x) (g₀ x) := by
        simpa [dist_eq_norm, add_comm] using norm_add_le (g₀ x) (g i x - g₀ x)
      linarith [hnot.1, hnot.2, min_le_right δ' 1]
    exact not_lt.mpr hx (huc (g i x) hgi_ball (g₀ x) hg₀_ball (lt_of_lt_of_le hnot.2
      (min_le_left δ' 1)))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hR_tail hi.le).trans_eq (ENNReal.add_halves η)))

end VitaliAndRieszScheffe

section Witnesses

noncomputable section

/-- A constant sequence of a single integrable function is `UI&T` on any measure space. -/
theorem isUIAndTight_const {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {g₀ : α → E} (hg₀ : Integrable g₀ μ) :
    IsUIAndTight (fun _ : ι ↦ g₀) μ := by
  rw [isUIAndTight_iff_uniformIntegrable_and_unifTight]
  exact ⟨uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hg₀),
    unifTight_const ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hg₀)⟩

/-- Translating unit intervals `1_{[n, n + 1]}` on `(ℝ, volume)`: equi-integrable and bounded in
`L¹(ℝ)`, yet failing tail concentration (`UI&T`). -/
def escapingBubbleSeq (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ 1)

/-- `escapingBubbleSeq` is equi-integrable and uniformly bounded in `L¹(ℝ)`. -/
theorem isEquiIntegrable_escapingBubbleSeq :
    BddAbove (Set.range fun n ↦ ∫ x, ‖escapingBubbleSeq n x‖) ∧
      IsEquiIntegrable escapingBubbleSeq volume := by
  have hint : ∀ n, Integrable (escapingBubbleSeq n) volume := fun n ↦
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  refine ⟨⟨1, ?_⟩, hint, fun ε hε ↦ ⟨2, zero_lt_two, fun n ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    have hnn : ∀ x, 0 ≤ escapingBubbleSeq n x :=
      Set.indicator_nonneg fun _ _ ↦ zero_le_one
    simp_rw [Real.norm_of_nonneg (hnn _), escapingBubbleSeq, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right zero_le_one)]
    linarith
  · have hempty : {x : ℝ | 2 < ‖escapingBubbleSeq n x‖} = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false, not_lt, Set.mem_ofPred_eq, escapingBubbleSeq]
      by_cases hx : x ∈ Set.Icc (n : ℝ) (n + 1)
      · simp [hx]
      · simp [hx]
    rw [hempty, setIntegral_empty]
    exact hε

/-- `escapingBubbleSeq` fails tail concentration (`IsTailConcentrated`) on `(ℝ, volume)`. -/
theorem not_isTailConcentrated_escapingBubbleSeq :
    ¬ IsTailConcentrated escapingBubbleSeq volume := by
  intro ⟨hint, htc⟩
  obtain ⟨K, hK_lt, hK_bound⟩ := htc (1 / 2) (by norm_num)
  let K' : Set ℝ := toMeasurable volume K
  have hK'_meas : MeasurableSet K' := measurableSet_toMeasurable volume K
  have hK'_lt : volume K' < ∞ := (measure_toMeasurable K).symm ▸ hK_lt
  have hsub : K'ᶜ ⊆ Kᶜ := compl_subset_compl.mpr (subset_toMeasurable volume K)
  have hpiece : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤
      volume (K' ∩ Set.Icc ((2 * k : ℕ) : ℝ) ((2 * k : ℕ) + 1)) := by
    intro k
    let n := 2 * k
    have hsplit := integral_add_compl hK'_meas (hint n)
    have htot : ∫ x, escapingBubbleSeq n x = 1 := by
      simp [escapingBubbleSeq, integral_indicator measurableSet_Icc,
        Real.volume_real_Icc_of_le (le_add_of_nonneg_right zero_le_one)]
    have hcompl : ∫ x in K'ᶜ, escapingBubbleSeq n x < 1 / 2 := by
      have h1 : ∫ x in K'ᶜ, escapingBubbleSeq n x ≤ ∫ x in Kᶜ, ‖escapingBubbleSeq n x‖ := by
        refine (setIntegral_congr_fun hK'_meas.compl fun x _ ↦
          (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)).symm).trans_le ?_
        exact setIntegral_mono_set (hint n).norm.integrableOn
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx)
      linarith [hK_bound n]
    have hK'int : 1 / 2 < ∫ x in K', escapingBubbleSeq n x := by linarith
    have heq : ∫ x in K', escapingBubbleSeq n x =
        volume.real (K' ∩ Set.Icc (n : ℝ) (n + 1)) := by
      rw [escapingBubbleSeq, setIntegral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one]
    rw [heq, Measure.real] at hK'int
    exact ENNReal.ofReal_le_of_le_toReal hK'int.le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (volume K').toReal)
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint
      (K' ∩ Set.Icc ((2 * i : ℕ) : ℝ) ((2 * i : ℕ) + 1))
      (K' ∩ Set.Icc ((2 * j : ℕ) : ℝ) ((2 * j : ℕ) + 1)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [disjoint_left]
    rintro x ⟨_, hi⟩ ⟨_, hj⟩
    have h1 : (2 * (i : ℝ)) + 1 < 2 * (j : ℝ) := by
      have hnat : 2 * i + 1 < 2 * j := by omega
      exact_mod_cast hnat
    simp only [Set.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hi hj
    linarith [hi.2, hj.1]
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ volume K' := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N, volume (K' ∩ Set.Icc ((2 * k : ℕ) : ℝ) ((2 * k : ℕ) + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hpiece k
      _ = volume (⋃ k ∈ Finset.range N, K' ∩ Set.Icc ((2 * k : ℕ) : ℝ) ((2 * k : ℕ) + 1)) :=
          (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ hK'_meas.inter measurableSet_Icc)).symm
      _ ≤ volume K' := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
  have hreal := ENNReal.toReal_mono hK'_lt.ne hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at hreal
  linarith

/-- Contracting tall spikes `(n + 1) * 1_{(0, 1/(n+1))}` on `(ℝ, volume)`: tail-concentrated on
`[0, 1]`, yet failing equi-integrability (`IsEquiIntegrable`). -/
def spikeSeq (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) (fun _ ↦ (n : ℝ) + 1)

/-- `spikeSeq` is tail-concentrated on `(ℝ, volume)`. -/
theorem isTailConcentrated_spikeSeq : IsTailConcentrated spikeSeq volume := by
  have hint : ∀ n, Integrable (spikeSeq n) volume := fun n ↦
    (integrableOn_const (C := (n : ℝ) + 1) (by simp [Real.volume_Ioo])).integrable_indicator
      measurableSet_Ioo
  refine ⟨hint, fun ε hε ↦ ⟨Set.Icc 0 1, by simp [Real.volume_Icc], fun n ↦ ?_⟩⟩
  have hzero : Set.EqOn (spikeSeq n) 0 (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro x hx
    rw [Pi.zero_apply, spikeSeq, Set.indicator_of_notMem]
    intro hmem
    apply hx
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨hmem.1.le, hmem.2.le.trans hle⟩
  have hint0 : ∫ x in (Set.Icc (0 : ℝ) 1)ᶜ, ‖spikeSeq n x‖ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hzero hx]
  linarith

/-- `spikeSeq` fails equi-integrability (`IsEquiIntegrable`) on `(ℝ, volume)`. -/
theorem not_isEquiIntegrable_spikeSeq : ¬ IsEquiIntegrable spikeSeq volume := by
  intro ⟨_, heq⟩
  obtain ⟨M, _, hM⟩ := heq (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hset : {x : ℝ | M < ‖spikeSeq n x‖} = Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
    · rw [spikeSeq, Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
      exact iff_of_true (by linarith) hx
    · rw [spikeSeq, Set.indicator_of_notMem hx, norm_zero]
      exact iff_of_false (by linarith) hx
  have hint_eq : ∫ x in {x : ℝ | M < ‖spikeSeq n x‖}, ‖spikeSeq n x‖ = 1 := by
    rw [hset]
    have hcongr : Set.EqOn (fun x ↦ ‖spikeSeq n x‖) (fun _ ↦ (n : ℝ) + 1)
        (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) := fun x hx ↦ by
      dsimp only
      rw [spikeSeq, Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by positivity), sub_zero, one_div_mul_cancel (by positivity)]
  linarith [hM n]

end

end Witnesses

end MeasureTheory
