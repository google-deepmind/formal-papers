/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Filter-Generalized Vitali Convergence and Uniform Integrability on Atomless Spaces

This module extends Mathlib's sequential Vitali convergence theory to arbitrary countably generated
filters (without requiring `NeBot`), bridges measure-theoretic uniform integrability
(`MeasureTheory.UnifIntegrable`) to Bochner set integrals and probability-theoretic uniform
integrability (`MeasureTheory.UniformIntegrable`) on atomless finite measure spaces, and provides
non-dominated continuous-filter witnesses together with Dirac and sliding-spike sharpness
counterexamples. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.EventuallyUnifIntegrable`: eventual measure-theoretic uniform integrability of a
  family `f : ι → α → β` in `Lᵖ(μ)` along a filter `l : Filter ι`.

## Main results

* `MeasureTheory.eventuallyUnifIntegrable_iff_measurable`,
  `MeasureTheory.UnifIntegrable.eventuallyUnifIntegrable`,
  `MeasureTheory.EventuallyUnifIntegrable.eventually_memLp`: measurable-set characterization,
  closure properties, and automatic `Lᵖ(μ)` membership for `EventuallyUnifIntegrable`.
* `MeasureTheory.unifIntegrable_one_iff_setLIntegral`,
  `MeasureTheory.unifIntegrable_one_iff_setLIntegral_real`,
  `MeasureTheory.unifIntegrable_one_iff_setIntegral`,
  `MeasureTheory.memLp_of_unifIntegrable`, `MeasureTheory.integrable_of_unifIntegrable`:
  extended Lebesgue and Bochner set-integral characterizations of `UnifIntegrable f 1 μ`.
* `MeasureTheory.tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated`,
  `MeasureTheory.EventuallyUnifIntegrable.tendsto_Lp_finite_of_tendstoInMeasure`,
  `MeasureTheory.EventuallyUnifIntegrable.tendsto_Lp_finite_of_tendsto_ae`,
  `MeasureTheory.tendsto_Lp_finite_of_tendsto_ae_filter`,
  `MeasureTheory.tendsto_Lp_finite_of_tendstoInMeasure_filter`,
  `MeasureTheory.tendstoInMeasure_and_eventuallyUnifIntegrable_iff_tendsto_Lp_finite`:
  filter-generalized Vitali `Lᵖ` convergence theorems and full equivalence along countably
  generated filters (without `[NeBot l]`).
* `MeasureTheory.tendsto_integral_norm_sub_zero_of_unifIntegrable`,
  `MeasureTheory.tendsto_integral_norm_sub_zero_of_tendstoInMeasure`,
  `MeasureTheory.tendsto_integral_eq_of_unifIntegrable`,
  `MeasureTheory.tendsto_integral_eq_of_tendstoInMeasure`: Bochner `L¹` Vitali convergence
  corollaries along countably generated filters.
* `MeasureTheory.exists_eLpNorm_le_of_forall_restrict_le_of_noAtoms`,
  `MeasureTheory.exists_eLpNorm_le_of_unifIntegrable_of_noAtoms`,
  `MeasureTheory.uniformIntegrable_of_unifIntegrable_of_noAtoms`,
  `MeasureTheory.uniformIntegrable_one_of_unifIntegrable_of_noAtoms`,
  `MeasureTheory.integrable_and_integral_norm_le_of_unifIntegrable_of_noAtoms`,
  `MeasureTheory.integrable_and_integral_norm_le_of_setLIntegral_of_noAtoms`: uniform `Lᵖ`
  boundedness on atomless finite measure spaces (Bogachev, Proposition 4.5.3).
* `MeasureTheory.vitaliFilter_nonDominated_witness`,
  `MeasureTheory.unifIntegrable_not_uniformIntegrable_dirac`,
  `MeasureTheory.not_tendsto_integral_norm_zero_sliding_spikes`: non-dominated continuous-filter
  witness and sharpness counterexamples for atomlessness and uniform integrability.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, ISBN 978-3-540-34513-8,
  `doi:10.1007/978-3-540-34514-5`, Proposition 4.5.3 and Section 4.5.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021, ISBN 978-3-030-61871-1,
  `doi:10.1007/978-3-030-61871-1`.
* G. Vitali, *Sull'integrazione per serie*, Rend. Circ. Mat. Palermo **23** (1907), 137–155.
* A. R. Mirotin, *On the regularity of generic Hausdorff-type transformations*, arXiv:2508.01452
  (2025) (source licensed under CC BY 4.0).

## Tags

Vitali convergence, uniform integrability, atomless measure, Bochner integral, countably generated
filter
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section DefinitionsAndSetIntegrals

variable {α β ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup β]
  {f g : ι → α → β} {p : ℝ≥0∞}

/-- Eventual uniform integrability of a family `f : ι → α → β` along a filter `l : Filter ι`:
for every `ε > 0`, there exists `δ > 0` such that `l`-eventually `eLpNorm (f i) p (μ.restrict s)
≤ ε` for every `s` with `μ s ≤ δ`. -/
@[expose]
def EventuallyUnifIntegrable {_ : MeasurableSpace α} (f : ι → α → β) (p : ℝ≥0∞)
    (μ : Measure α) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ s : Set α, μ s ≤ δ → eLpNorm (f i) p (μ.restrict s) ≤ ε

/-- Definitional unfolding of `MeasureTheory.EventuallyUnifIntegrable`. -/
theorem eventuallyUnifIntegrable_def (f : ι → α → β) (p : ℝ≥0∞) (μ : Measure α)
    (l : Filter ι) : EventuallyUnifIntegrable f p μ l =
      (∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ s : Set α, μ s ≤ δ → eLpNorm (f i) p (μ.restrict s) ≤ ε) :=
  rfl

/-- Characterization of `MeasureTheory.EventuallyUnifIntegrable`. -/
@[simp, grind =]
theorem eventuallyUnifIntegrable_iff {l : Filter ι} :
    EventuallyUnifIntegrable f p μ l ↔
      ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ s : Set α, μ s ≤ δ →
        eLpNorm (f i) p (μ.restrict s) ≤ ε :=
  Iff.rfl

/-- Measurable-set characterization of `MeasureTheory.EventuallyUnifIntegrable`. -/
theorem eventuallyUnifIntegrable_iff_measurable {l : Filter ι} :
    EventuallyUnifIntegrable f p μ l ↔
      ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ s : Set α, MeasurableSet s → μ s ≤ δ →
        eLpNorm (f i) p (μ.restrict s) ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ'⟩ := h ε hε
    exact ⟨δ, hδ, hδ'.mono fun i hi s _ hμs ↦ hi s hμs⟩
  · obtain ⟨δ, hδ, hδ'⟩ := h ε hε
    refine ⟨δ, hδ, hδ'.mono fun i hi s hμs ↦ ?_⟩
    obtain ⟨t, hst, ht, hμt⟩ := exists_measurable_superset μ s
    exact (eLpNorm_mono_measure (f i) (μ.restrict_mono_set hst)).trans (hi t ht (hμt ▸ hμs))

/-- Any family is eventually uniformly integrable along the bottom filter `⊥`. -/
theorem eventuallyUnifIntegrable_bot : EventuallyUnifIntegrable f p μ ⊥ :=
  fun _ _ ↦ ⟨1, zero_lt_one, by simp⟩

/-- Global `UnifIntegrable` implies `EventuallyUnifIntegrable` along any filter `l`. -/
theorem UnifIntegrable.eventuallyUnifIntegrable (hf : UnifIntegrable f p μ) (l : Filter ι) :
    EventuallyUnifIntegrable f p μ l := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδ'⟩ := unifIntegrable_iff.mp hf ε hε
  exact ⟨δ, hδ, Eventually.of_forall fun i s hμs ↦ hδ' i s hμs⟩

/-- Monotonicity of `EventuallyUnifIntegrable` with respect to smaller filters. -/
theorem EventuallyUnifIntegrable.mono {l₁ l₂ : Filter ι} (hsub : l₁ ≤ l₂)
    (hf : EventuallyUnifIntegrable f p μ l₂) : EventuallyUnifIntegrable f p μ l₁ :=
  fun ε hε ↦ let ⟨δ, hδ, hδ'⟩ := hf ε hε; ⟨δ, hδ, hδ'.filter_mono hsub⟩

/-- Pulling back `EventuallyUnifIntegrable` along a map converging to the target filter. -/
theorem EventuallyUnifIntegrable.comp {κ : Type*} {v : Filter κ} {l : Filter ι} {φ : κ → ι}
    (hf : EventuallyUnifIntegrable f p μ l) (hφ : Tendsto φ v l) :
    EventuallyUnifIntegrable (f ∘ φ) p μ v := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδ'⟩ := hf ε hε
  exact ⟨δ, hδ, hφ.eventually hδ'⟩

/-- `EventuallyUnifIntegrable` is closed under pointwise negation. -/
protected theorem EventuallyUnifIntegrable.neg {l : Filter ι}
    (hf : EventuallyUnifIntegrable f p μ l) : EventuallyUnifIntegrable (-f) p μ l := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδ'⟩ := hf ε hε
  refine ⟨δ, hδ, hδ'.mono fun i hi s hμs ↦ ?_⟩
  simpa only [Pi.neg_apply, eLpNorm_neg] using hi s hμs

/-- `EventuallyUnifIntegrable` is closed under pointwise addition for `1 ≤ p`. -/
protected theorem EventuallyUnifIntegrable.add {l : Filter ι} (hp : 1 ≤ p)
    (hf : EventuallyUnifIntegrable f p μ l) (hg : EventuallyUnifIntegrable g p μ l) :
    EventuallyUnifIntegrable (f + g) p μ l := fun ε hε ↦ by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (h₁.and h₂).mono fun i ⟨hi₁, hi₂⟩ s hμs ↦ ?_⟩
  exact (eLpNorm_add_le hp).trans
    ((add_le_add (hi₁ s (hμs.trans (min_le_left _ _)))
      (hi₂ s (hμs.trans (min_le_right _ _)))).trans_eq (ENNReal.add_halves ε))

/-- `EventuallyUnifIntegrable` is closed under pointwise subtraction for `1 ≤ p`. -/
protected theorem EventuallyUnifIntegrable.sub {l : Filter ι} (hp : 1 ≤ p)
    (hf : EventuallyUnifIntegrable f p μ l) (hg : EventuallyUnifIntegrable g p μ l) :
    EventuallyUnifIntegrable (f - g) p μ l := by
  rw [sub_eq_add_neg]
  exact hf.add hp hg.neg

/-- `EventuallyUnifIntegrable` is preserved under `μ`-a.e. pointwise dominance. -/
protected theorem EventuallyUnifIntegrable.ae_mono {l : Filter ι}
    (hg : EventuallyUnifIntegrable g p μ l) (hf_meas : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ᶠ i in l, (‖f i ·‖ₑ) ≤ᵐ[μ] (‖g i ·‖ₑ)) : EventuallyUnifIntegrable f p μ l :=
  fun ε hε ↦ by
    obtain ⟨δ, hδ, hδ'⟩ := hg ε hε
    refine ⟨δ, hδ, (hf_meas.and (hfg.and hδ')).mono fun i ⟨hfm, hle, hi⟩ s hμs ↦ ?_⟩
    exact (eLpNorm_mono_eNorm_ae hfm.restrict (hle.filter_mono ae_restrict_le)).trans (hi s hμs)

/-- `EventuallyUnifIntegrable` is preserved under `μ`-a.e. equality. -/
protected theorem EventuallyUnifIntegrable.ae_eq {l : Filter ι}
    (hf : EventuallyUnifIntegrable f p μ l) (hfg : ∀ᶠ i in l, f i =ᵐ[μ] g i) :
    EventuallyUnifIntegrable g p μ l := fun ε hε ↦ by
  obtain ⟨δ, hδ, hδ'⟩ := hf ε hε
  refine ⟨δ, hδ, (hfg.and hδ').mono fun i ⟨heq, hi⟩ s hμs ↦ ?_⟩
  exact (eLpNorm_congr_ae (heq.symm.filter_mono ae_restrict_le)).le.trans (hi s hμs)

private lemma exists_pos_ofReal_le {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x ≤ r := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact ⟨1, zero_lt_one, le_top⟩
  · refine ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top, ?_⟩
    rw [ENNReal.ofReal_toReal hr_top]

/-- Extended Lebesgue set-integral characterization of `UnifIntegrable f 1 μ` in `[0, ∞]`. -/
theorem unifIntegrable_one_iff_setLIntegral (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    UnifIntegrable f 1 μ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ i (s : Set α), MeasurableSet s → μ s ≤ δ → ∫⁻ x in s, ‖f i x‖ₑ ∂μ ≤ ε := by
  rw [unifIntegrable_iff']
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  refine forall₄_congr fun i s _ _ ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (hf i).restrict]

/-- Real-parameter extended Lebesgue set-integral characterization of `UnifIntegrable f 1 μ`. -/
theorem unifIntegrable_one_iff_setLIntegral_real (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    UnifIntegrable f 1 μ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ i (s : Set α), MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
          ∫⁻ x in s, ‖f i x‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
  rw [unifIntegrable_one_iff_setLIntegral hf]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ', hδ', hbound⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_ofReal_le hδ'
    exact ⟨δ, hδ_pos, fun i s hs hμs ↦ hbound i s hs (hμs.trans hδ_le)⟩
  · obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_ofReal_le hε
    obtain ⟨δ, hδ_pos, hbound⟩ := h ε₀ hε₀_pos
    exact ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos,
      fun i s hs hμs ↦ (hbound i s hs hμs).trans hε₀_le⟩

/-- Bochner set-integral characterization of `UnifIntegrable f 1 μ` for integrable families. -/
theorem unifIntegrable_one_iff_setIntegral (hf : ∀ i, Integrable (f i) μ) :
    UnifIntegrable f 1 μ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ i (s : Set α), MeasurableSet s → μ s ≤ δ → ∫ x in s, ‖f i x‖ ∂μ ≤ ε := by
  rw [unifIntegrable_one_iff_setLIntegral fun i ↦ (hf i).aestronglyMeasurable]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨δ, hδ, fun i s hs hμs ↦ ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le,
      ofReal_integral_norm_eq_lintegral_eNorm (hf i).integrableOn]
    exact hbound i s hs hμs
  · obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_ofReal_le hε
    obtain ⟨δ, hδ, hbound⟩ := h ε₀ hε₀_pos
    refine ⟨δ, hδ, fun i s hs hμs ↦ ?_⟩
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf i).integrableOn]
    exact (ENNReal.ofReal_le_ofReal (hbound i s hs hμs)).trans hε₀_le

/-- Derives `UnifIntegrable f 1 μ` from uniform Bochner set-integral smallness on small sets. -/
theorem unifIntegrable_one_of_forall_setIntegral_le (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ i (s : Set α), MeasurableSet s → μ s ≤ δ → ∫ x in s, ‖f i x‖ ∂μ ≤ ε) :
    UnifIntegrable f 1 μ :=
  (unifIntegrable_one_iff_setIntegral hf).mpr h

/-- Derives `UnifIntegrable f 1 μ` from uniform Bochner set-integral smallness with real
measure thresholds `μ s ≤ ENNReal.ofReal δ`. -/
theorem unifIntegrable_one_of_forall_setIntegral_le_ofReal (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (s : Set α), MeasurableSet s → μ s ≤ ENNReal.ofReal δ → ∫ x in s, ‖f i x‖ ∂μ ≤ ε) :
    UnifIntegrable f 1 μ := by
  refine unifIntegrable_one_of_forall_setIntegral_le hf fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  exact ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, hbound⟩

private lemma memLp_of_aestronglyMeasurable_of_restrict_le [IsFiniteMeasure μ] (hp : 1 ≤ p)
    {h : α → β} (hh : AEStronglyMeasurable h μ) {δ : ℝ≥0∞} (hδ : 0 < δ) {M : ℝ≥0∞} (hM : M < ∞)
    (hbound : ∀ s : Set α, μ s ≤ δ → eLpNorm h p (μ.restrict s) ≤ M) : MemLp h p μ := by
  let h₀ := hh.mk h
  have hh₀ : StronglyMeasurable h₀ := hh.stronglyMeasurable_mk
  have hheq : h =ᵐ[μ] h₀ := hh.ae_eq_mk
  let s : ℕ → Set α := fun n ↦ {x : α | (n : ℝ) ≤ ‖h₀ x‖}
  have hs_meas : ∀ n, MeasurableSet (s n) :=
    fun n ↦ measurableSet_le measurable_const hh₀.norm.measurable
  have hs_anti : Antitone s := fun _ _ hmn _ hx ↦
    le_trans (Nat.cast_le.mpr hmn) (Set.mem_ofPred_eq.mp hx)
  have hs_inter : (⋂ n : ℕ, s n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le, s]
    exact exists_nat_gt ‖h₀ x‖
  have htend : Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (fun n ↦ (hs_meas n).nullMeasurableSet)
      hs_anti ⟨0, measure_ne_top μ (s 0)⟩
    simpa [hs_inter, Function.comp_def] using hlim
  obtain ⟨N, hN⟩ := (htend.eventually (Iic_mem_nhds hδ)).exists
  have hle_tail : eLpNorm ((s N).indicator h₀) p μ ≤ M := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hs_meas N).nullMeasurableSet,
      ← eLpNorm_congr_ae (hheq.filter_mono ae_restrict_le)]
    exact hbound (s N) hN
  have hbdd_head : ∀ᵐ x ∂μ, ‖(s N)ᶜ.indicator h₀ x‖ ≤ (N : ℝ) := Eventually.of_forall fun x ↦ by
    rw [norm_indicator_eq_indicator_norm]
    by_cases hx : x ∈ (s N)ᶜ
    · rw [Set.indicator_of_mem hx]
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, s] at hx
      exact hx.le
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hle_head : eLpNorm ((s N)ᶜ.indicator h₀) p μ < ∞ :=
    (eLpNorm_le_of_ae_bound (hh₀.aestronglyMeasurable.indicator (hs_meas N).compl)
      hbdd_head).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ _))
        ENNReal.ofReal_lt_top)
  have hsplit : h₀ = (s N).indicator h₀ + (s N)ᶜ.indicator h₀ :=
    (Set.indicator_self_add_compl (s N) h₀).symm
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure, eLpNorm_congr_ae hheq, hsplit]
  exact (eLpNorm_add_le hp).trans_lt (ENNReal.add_lt_top.mpr ⟨hle_tail.trans_lt hM, hle_head⟩)

/-- On a finite measure space, every `μ`-a.e. strongly measurable member of a uniformly integrable
family belongs to `Lᵖ(μ)` (`1 ≤ p ≤ ∞`). -/
theorem memLp_of_unifIntegrable [IsFiniteMeasure μ] (hp : 1 ≤ p) {i : ι}
    (hf : AEStronglyMeasurable (f i) μ) (hui : UnifIntegrable f p μ) : MemLp (f i) p μ := by
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.mp hui 1 zero_lt_one
  exact memLp_of_aestronglyMeasurable_of_restrict_le hp hf hδ ENNReal.one_lt_top
    fun s hμs ↦ hbound i s hμs

/-- On a finite measure space, every `μ`-a.e. strongly measurable member of a `UnifIntegrable f 1 μ`
family is Bochner integrable. -/
theorem integrable_of_unifIntegrable [IsFiniteMeasure μ] {i : ι}
    (hf : AEStronglyMeasurable (f i) μ) (hui : UnifIntegrable f 1 μ) : Integrable (f i) μ :=
  memLp_one_iff_integrable.mp (memLp_of_unifIntegrable le_rfl hf hui)

/-- On a finite measure space, an eventually uniformly integrable family that is `l`-eventually
`μ`-a.e. strongly measurable is `l`-eventually in `Lᵖ(μ)` (`1 ≤ p ≤ ∞`). -/
theorem EventuallyUnifIntegrable.eventually_memLp [IsFiniteMeasure μ] {l : Filter ι}
    (hp : 1 ≤ p) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hui : EventuallyUnifIntegrable f p μ l) : ∀ᶠ i in l, MemLp (f i) p μ := by
  obtain ⟨δ, hδ, hbound⟩ := hui 1 zero_lt_one
  exact (hf.and hbound).mono fun i ⟨hfm, hbi⟩ ↦
    memLp_of_aestronglyMeasurable_of_restrict_le hp hfm hδ ENNReal.one_lt_top hbi

end DefinitionsAndSetIntegrals

section VitaliFilter

variable {α β ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup β]
  {p : ℝ≥0∞}

/-- Convergence `μ`-almost everywhere along a countably generated filter `l` implies convergence in
`μ`-measure along `l` on a finite measure space (no `NeBot l` needed). -/
theorem tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : TendstoInMeasure μ f l g := by
  intro ε hε
  refine tendsto_of_seq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hf)
  let ms : ℕ → ι := fun n ↦ ns (n + N)
  have hms : Tendsto ms atTop l := hns.comp (tendsto_add_atTop_nat N)
  have htm := tendstoInMeasure_of_tendsto_ae (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    (hfg.mono fun x hx ↦ hx.comp hms)
  exact (tendsto_add_atTop_iff_nat N).mp (htm ε hε)

/-- **Filter-generalized Vitali convergence theorem** (from convergence in measure and eventual
uniform integrability) along an arbitrary countably generated filter `l` (no `NeBot l` needed). -/
theorem EventuallyUnifIntegrable.tendsto_Lp_finite_of_tendstoInMeasure [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β}
    {g : α → β} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : MemLp g p μ)
    (hui : EventuallyUnifIntegrable f p μ l) (hfg : TendstoInMeasure μ f l g) :
    Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) := by
  have hmem : ∀ᶠ i in l, MemLp (f i) p μ := hui.eventually_memLp hp hf
  refine tendsto_of_seq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hmem)
  let ms : ℕ → ι := fun n ↦ ns (n + N)
  have hms : Tendsto ms atTop l := hns.comp (tendsto_add_atTop_nat N)
  have hms_mem : ∀ n, MemLp (f (ms n)) p μ := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hms_ui : UnifIntegrable (f ∘ ms) p μ := by
    refine unifIntegrable_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, htail⟩ := hui ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hms.eventually htail)
    let F : Fin M → α → β := fun k ↦ f (ms k)
    have hF : ∀ k, MemLp (F k) p μ := fun k ↦ hms_mem k
    obtain ⟨δ₂, hδ₂, hhead⟩ := unifIntegrable_iff.mp (unifIntegrable_finite hp hp' hF) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n s hμs ↦ ?_⟩
    by_cases hn : n < M
    · exact hhead ⟨n, hn⟩ s (hμs.trans (min_le_right _ _))
    · exact hM n (not_lt.mp hn) s (hμs.trans (min_le_left _ _))
  have hlim := _root_.MeasureTheory.tendsto_Lp_finite_of_tendstoInMeasure hp hp'
    (fun n ↦ (hms_mem n).aestronglyMeasurable) hg hms_ui (hfg.comp hms)
  exact (tendsto_add_atTop_iff_nat N).mp hlim

/-- **Filter-generalized Vitali convergence theorem** (from `μ`-a.e. convergence and eventual
uniform integrability) along an arbitrary countably generated filter `l` (no `NeBot l` needed). -/
theorem EventuallyUnifIntegrable.tendsto_Lp_finite_of_tendsto_ae [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β}
    {g : α → β} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : MemLp g p μ)
    (hui : EventuallyUnifIntegrable f p μ l)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) :=
  hui.tendsto_Lp_finite_of_tendstoInMeasure hp hp' hf hg
    (tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated hf hfg)

/-- **Filter-generalized Vitali convergence theorem (a.e. version)**: on a finite measure space,
if `1 ≤ p < ∞`, `l` is countably generated (without requiring `NeBot l`), each `f i` is a.e.
strongly measurable, `g ∈ Lᵖ(μ)`, `UnifIntegrable f p μ`, and `f i → g` `μ`-a.e. along `l`, then
`eLpNorm (f i - g) p μ → 0` along `l`. -/
theorem tendsto_Lp_finite_of_tendsto_ae_filter [IsFiniteMeasure μ] (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : MemLp g p μ) (hui : UnifIntegrable f p μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) :=
  (hui.eventuallyUnifIntegrable l).tendsto_Lp_finite_of_tendsto_ae hp hp'
    (Eventually.of_forall hf) hg hfg

/-- **Filter-generalized Vitali convergence theorem (in-measure version)**: on a finite measure
space, if `1 ≤ p < ∞`, `l` is countably generated (without requiring `NeBot l`), each `f i` is a.e.
strongly measurable, `g ∈ Lᵖ(μ)`, `UnifIntegrable f p μ`, and `f i → g` in `μ`-measure along `l`,
then `eLpNorm (f i - g) p μ → 0` along `l`. -/
theorem tendsto_Lp_finite_of_tendstoInMeasure_filter [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : MemLp g p μ) (hui : UnifIntegrable f p μ)
    (hfg : TendstoInMeasure μ f l g) : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) :=
  (hui.eventuallyUnifIntegrable l).tendsto_Lp_finite_of_tendstoInMeasure hp hp'
    (Eventually.of_forall hf) hg hfg

/-- **Full Vitali equivalence over countably generated filters**: on a finite measure space with
`1 ≤ p < ∞`, for `l`-eventually `μ`-a.e. strongly measurable functions `f i` and `g ∈ Lᵖ(μ)`,
`eLpNorm (f i - g) p μ → 0` along `l` if and only if `f i → g` in `μ`-measure along `l` and `f`
is eventually uniformly integrable in `Lᵖ(μ)` along `l`. -/
theorem tendstoInMeasure_and_eventuallyUnifIntegrable_iff_tendsto_Lp_finite [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β}
    {g : α → β} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : MemLp g p μ) :
    TendstoInMeasure μ f l g ∧ EventuallyUnifIntegrable f p μ l ↔
      Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0) := by
  refine ⟨fun ⟨htm, hui⟩ ↦ hui.tendsto_Lp_finite_of_tendstoInMeasure hp hp' hf hg htm,
    fun htend ↦ ⟨tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp).ne' htend, ?_⟩⟩
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := hg.eLpNorm_indicator_le hp hp' (ENNReal.half_pos hε.ne')
  have hsmall := (ENNReal.tendsto_nhds_zero.mp htend) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨δ, hδ, hsmall.mono fun i hi s hμs ↦ ?_⟩
  obtain ⟨t, hst, ht, hμt⟩ := exists_measurable_superset μ s
  have hsum : f i = (f i - g) + g := by ext x; simp
  calc eLpNorm (f i) p (μ.restrict s)
      ≤ eLpNorm (f i - g) p (μ.restrict s) + eLpNorm g p (μ.restrict s) := by
        nth_rw 1 [hsum]; exact eLpNorm_add_le hp
    _ ≤ eLpNorm (f i - g) p μ + eLpNorm (t.indicator g) p μ := by
        refine add_le_add (eLpNorm_restrict_le _ _ _ _) ?_
        rw [eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet]
        exact eLpNorm_mono_measure g (μ.restrict_mono_set hst)
    _ ≤ ε / 2 + ε / 2 := add_le_add hi (hgδ t ht.nullMeasurableSet (hμt ▸ hμs))
    _ = ε := ENNReal.add_halves ε

private lemma tendsto_integral_norm_sub_zero_of_tendsto_eLpNorm_one {l : Filter ι}
    {f : ι → α → β} {g : α → β} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun i ↦ eLpNorm (f i - g) 1 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  have hreal : Tendsto (fun i ↦ (eLpNorm (f i - g) 1 μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  refine hreal.congr fun i ↦ ?_
  have hmeas : AEStronglyMeasurable (f i - g) μ := (hf i).sub hg
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← integral_norm_eq_lintegral_eNorm hmeas]
  rfl

/-- **Bochner $L^1$ Vitali convergence over countably generated filters (a.e. version)**:
on a finite measure space, if `f i` are `μ`-a.e. strongly measurable, `g` is integrable,
`UnifIntegrable f 1 μ`, and `f i → g` `μ`-a.e. along `l`, then `∫ x, ‖f i x - g x‖ ∂μ → 0`
along `l`. -/
theorem tendsto_integral_norm_sub_zero_of_unifIntegrable [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ) (hui : UnifIntegrable f 1 μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0) :=
  tendsto_integral_norm_sub_zero_of_tendsto_eLpNorm_one hf hg.aestronglyMeasurable
    (tendsto_Lp_finite_of_tendsto_ae_filter le_rfl ENNReal.one_ne_top hf
      (memLp_one_iff_integrable.mpr hg) hui hfg)

/-- **Bochner $L^1$ Vitali convergence over countably generated filters (in-measure version)**:
on a finite measure space, if `f i` are `μ`-a.e. strongly measurable, `g` is integrable,
`UnifIntegrable f 1 μ`, and `f i → g` in `μ`-measure along `l`, then `∫ x, ‖f i x - g x‖ ∂μ → 0`
along `l`. -/
theorem tendsto_integral_norm_sub_zero_of_tendstoInMeasure [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ) (hui : UnifIntegrable f 1 μ)
    (hfg : TendstoInMeasure μ f l g) : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0) :=
  tendsto_integral_norm_sub_zero_of_tendsto_eLpNorm_one hf hg.aestronglyMeasurable
    (tendsto_Lp_finite_of_tendstoInMeasure_filter le_rfl ENNReal.one_ne_top hf
      (memLp_one_iff_integrable.mpr hg) hui hfg)

/-- Zero-limit specialization of `MeasureTheory.tendsto_integral_norm_sub_zero_of_unifIntegrable`:
`∫ x, ‖f i x‖ ∂μ → 0` along `l`. -/
theorem tendsto_integral_norm_zero_of_unifIntegrable [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → β} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hui : UnifIntegrable f 1 μ) (hf0 : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ‖f i x‖ ∂μ) l (𝓝 0) := by
  simpa using tendsto_integral_norm_sub_zero_of_unifIntegrable hf (integrable_zero α β μ) hui hf0

/-- Zero-limit specialization of `MeasureTheory.tendsto_integral_norm_sub_zero_of_tendstoInMeasure`:
`∫ x, ‖f i x‖ ∂μ → 0` along `l`. -/
theorem tendsto_integral_norm_zero_of_tendstoInMeasure [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → β} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hui : UnifIntegrable f 1 μ) (hf0 : TendstoInMeasure μ f l 0) :
    Tendsto (fun i ↦ ∫ x, ‖f i x‖ ∂μ) l (𝓝 0) := by
  simpa using tendsto_integral_norm_sub_zero_of_tendstoInMeasure hf (integrable_zero α β μ) hui hf0

/-- **Bochner integral Vitali convergence over countably generated filters (a.e. version)**:
under `UnifIntegrable f 1 μ` and `f i → g` `μ`-a.e. along `l`, `∫ x, f i x ∂μ → ∫ x, g x ∂μ`. -/
theorem tendsto_integral_eq_of_unifIntegrable [IsFiniteMeasure μ] [NormedSpace ℝ β]
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ) (hui : UnifIntegrable f 1 μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (tendsto_integral_norm_sub_zero_of_unifIntegrable hf hg hui hfg)
  rw [← integral_sub (integrable_of_unifIntegrable (hf i) hui) hg]
  exact norm_integral_le_integral_norm _

/-- **Bochner integral Vitali convergence over countably generated filters (in-measure version)**:
under `UnifIntegrable f 1 μ` and `f i → g` in `μ`-measure along `l`,
`∫ x, f i x ∂μ → ∫ x, g x ∂μ`. -/
theorem tendsto_integral_eq_of_tendstoInMeasure [IsFiniteMeasure μ] [NormedSpace ℝ β]
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → β} {g : α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ) (hui : UnifIntegrable f 1 μ)
    (hfg : TendstoInMeasure μ f l g) : Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (tendsto_integral_norm_sub_zero_of_tendstoInMeasure hf hg hui hfg)
  rw [← integral_sub (integrable_of_unifIntegrable (hf i) hui) hg]
  exact norm_integral_le_integral_norm _

end VitaliFilter

section AtomlessUniformIntegrable

variable {α β ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup β]
  {f : ι → α → β} {p : ℝ≥0∞}

/-- **Bogachev's single-scale uniform $L^p$ bound on atomless finite measure spaces**: if `μ` is
finite and atomless, `1 ≤ p`, and there exist `δ > 0` and `M : ℝ≥0` such that
`eLpNorm (f i) p (μ.restrict s) ≤ M` for all `i` and all measurable `s` with `μ s ≤ δ`, then
`eLpNorm (f i) p μ` is uniformly bounded by a constant `C : ℝ≥0` independent of `i`. -/
theorem exists_eLpNorm_le_of_forall_restrict_le_of_noAtoms [IsFiniteMeasure μ] [NoAtoms μ]
    (hp : 1 ≤ p) {δ : ℝ≥0∞} (hδ : 0 < δ) {M : ℝ≥0}
    (hbound : ∀ i (s : Set α), MeasurableSet s → μ s ≤ δ → eLpNorm (f i) p (μ.restrict s) ≤ M) :
    ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C := by
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμne
  · have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    exact ⟨0, fun i ↦ by simp [hzero]⟩
  · -- Step 1: Partition `univ` into `N` measurable pieces of equal mass at most `δ`.
    obtain ⟨N, hN_pos, hN_div⟩ : ∃ N : ℕ, 0 < N ∧ μ univ / N ≤ δ := by
      rcases eq_or_ne δ ∞ with rfl | hδ_top
      · exact ⟨1, one_pos, le_top⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal / δ.toReal)
        have hpos_div : 0 < (μ univ).toReal / δ.toReal :=
          div_pos (ENNReal.toReal_pos hμne (measure_ne_top μ univ))
            (ENNReal.toReal_pos hδ.ne' hδ_top)
        have hN_pos : 0 < N := by exact_mod_cast hpos_div.trans hN
        have hmul_real : (μ univ).toReal ≤ (N : ℝ) * δ.toReal :=
          (div_le_iff₀ (ENNReal.toReal_pos hδ.ne' hδ_top)).mp hN.le
        have hmul : μ univ ≤ δ * (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← ENNReal.ofReal_toReal hδ_top,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm] using hmul_real)
        exact ⟨N, hN_pos, ENNReal.div_le_of_le_mul hmul⟩
    have : NeZero N := ⟨hN_pos.ne'⟩
    obtain ⟨B, hB_meas, hB_disj, hB_union, hB_mass⟩ :=
      NoAtoms.exists_partition_measure_eq_div (μ := μ) MeasurableSet.univ (measure_ne_top μ univ) N
    -- Step 2: Decompose each `f i` across the partition and sum the `Lᵖ` bounds.
    refine ⟨N • M, fun i ↦ ?_⟩
    have hdecomp : f i = ∑ k : Fin N, (B k).indicator (f i) := by
      ext x
      have hx : x ∈ ⋃ k : Fin N, B k := by
        rw [hB_union]; exact mem_univ x
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx
      rw [Finset.sum_apply, Finset.sum_eq_single k₀]
      · exact (Set.indicator_of_mem hk₀ (f i)).symm
      · intro k _ hk_ne
        have hnot : x ∉ B k := disjoint_left.mp (hB_disj hk_ne.symm) hk₀
        exact Set.indicator_of_notMem hnot (f i)
      · intro hk_mem; exact (hk_mem (Finset.mem_univ k₀)).elim
    calc eLpNorm (f i) p μ
        = eLpNorm (∑ k : Fin N, (B k).indicator (f i)) p μ := by rw [← hdecomp]
      _ ≤ ∑ k : Fin N, eLpNorm ((B k).indicator (f i)) p μ := eLpNorm_sum_le hp
      _ = ∑ k : Fin N, eLpNorm (f i) p (μ.restrict (B k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact eLpNorm_indicator_eq_eLpNorm_restrict (hB_meas k).nullMeasurableSet
      _ ≤ ∑ _ : Fin N, (M : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact hbound i (B k) (hB_meas k) ((hB_mass k).le.trans hN_div)
      _ = ((N • M : ℝ≥0) : ℝ≥0∞) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On an atomless finite measure space, `UnifIntegrable f p μ` (`1 ≤ p`) automatically implies a
uniform global `eLpNorm` bound `∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C`. -/
theorem exists_eLpNorm_le_of_unifIntegrable_of_noAtoms [IsFiniteMeasure μ] [NoAtoms μ]
    (hp : 1 ≤ p) (hui : UnifIntegrable f p μ) : ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C := by
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff'.mp hui 1 zero_lt_one
  exact exists_eLpNorm_le_of_forall_restrict_le_of_noAtoms hp hδ (M := 1) hbound

/-- On an atomless finite measure space, `UnifIntegrable f p μ` (`1 ≤ p`) upgrades automatically to
`UniformIntegrable f p μ` (Bogachev Proposition 4.5.3). -/
theorem uniformIntegrable_of_unifIntegrable_of_noAtoms [IsFiniteMeasure μ] [NoAtoms μ]
    (hp : 1 ≤ p) (hui : UnifIntegrable f p μ) : UniformIntegrable f p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_unifIntegrable_of_noAtoms hp hui
  exact ⟨hui, (iSup_le hC).trans_lt ENNReal.coe_lt_top⟩

/-- On an atomless finite measure space, `UnifIntegrable f 1 μ` automatically implies a uniform
$L^1$ norm bound `∃ C : ℝ≥0, ∀ i, eLpNorm (f i) 1 μ ≤ C`. -/
theorem eLpNorm_one_le_of_unifIntegrable_of_noAtoms [IsFiniteMeasure μ] [NoAtoms μ]
    (hui : UnifIntegrable f 1 μ) : ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) 1 μ ≤ C :=
  exists_eLpNorm_le_of_unifIntegrable_of_noAtoms le_rfl hui

/-- On an atomless finite measure space, `UnifIntegrable f 1 μ` upgrades automatically to
`UniformIntegrable f 1 μ` (Bogachev Proposition 4.5.3 in $L^1$). -/
theorem uniformIntegrable_one_of_unifIntegrable_of_noAtoms [IsFiniteMeasure μ] [NoAtoms μ]
    (hui : UnifIntegrable f 1 μ) : UniformIntegrable f 1 μ :=
  uniformIntegrable_of_unifIntegrable_of_noAtoms le_rfl hui

private lemma integrable_and_integral_norm_le_of_eLpNorm_one_le {C : ℝ≥0}
    (hC : ∀ i, eLpNorm (f i) 1 μ ≤ C) :
    ∀ i, Integrable (f i) μ ∧ ∫ x, ‖f i x‖ ∂μ ≤ C := fun i ↦ by
  have hmem : MemLp (f i) 1 μ :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr ((hC i).trans_lt ENNReal.coe_lt_top)
  refine ⟨memLp_one_iff_integrable.mp hmem, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using hC i)

/-- On an atomless finite measure space, `UnifIntegrable f 1 μ` implies every `f i` is Bochner
integrable and `∫ x, ‖f i x‖ ∂μ` is uniformly bounded by a constant `C : ℝ≥0`. -/
theorem integrable_and_integral_norm_le_of_unifIntegrable_of_noAtoms [IsFiniteMeasure μ]
    [NoAtoms μ] (hui : UnifIntegrable f 1 μ) :
    ∃ C : ℝ≥0, ∀ i, Integrable (f i) μ ∧ ∫ x, ‖f i x‖ ∂μ ≤ C :=
  let ⟨C, hC⟩ := eLpNorm_one_le_of_unifIntegrable_of_noAtoms hui
  ⟨C, integrable_and_integral_norm_le_of_eLpNorm_one_le hC⟩

/-- On an atomless finite measure space, a single-scale uniform extended-Lebesgue bound on small
measurable sets for `μ`-a.e. strongly measurable functions `f i` implies every `f i` is Bochner
integrable with uniformly bounded `∫ x, ‖f i x‖ ∂μ`. -/
theorem integrable_and_integral_norm_le_of_setLIntegral_of_noAtoms [IsFiniteMeasure μ]
    [NoAtoms μ] (hf : ∀ i, AEStronglyMeasurable (f i) μ) {δ : ℝ≥0∞} (hδ : 0 < δ) {M : ℝ≥0}
    (hbound : ∀ i (s : Set α), MeasurableSet s → μ s ≤ δ → ∫⁻ x in s, ‖f i x‖ₑ ∂μ ≤ M) :
    ∃ C : ℝ≥0, ∀ i, Integrable (f i) μ ∧ ∫ x, ‖f i x‖ ∂μ ≤ C := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_forall_restrict_le_of_noAtoms (p := 1) le_rfl hδ
    (M := M) fun i s hs hμs ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (hf i).restrict]
      exact hbound i s hs hμs
  exact ⟨C, integrable_and_integral_norm_le_of_eLpNorm_one_le hC⟩

end AtomlessUniformIntegrable

section Witnesses

private lemma nonDominatedWitness_aestronglyMeasurable :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ :=
      fun t x ↦ if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0
    ∀ t : ℝ, AEStronglyMeasurable (f t) μ := fun t ↦ by
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    exact aestronglyMeasurable_const.indicator measurableSet_Ioo
  · simp only [ht, ↓reduceIte]
    exact aestronglyMeasurable_zero

private lemma nonDominatedWitness_unifIntegrable :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ :=
      fun t x ↦ if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0
    UnifIntegrable f 1 μ := by
  intro μ f
  refine (unifIntegrable_one_iff_setLIntegral_real nonDominatedWitness_aestronglyMeasurable).mpr
    fun ε hε ↦ ?_
  let ε₀ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  refine ⟨ε₀ ^ 2, sq_pos_of_pos hε₀_pos, fun t s hs hμs ↦ ?_⟩
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]
    have hset_le : ∫⁻ x in s, ‖(Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x‖ₑ ∂μ ≤
        ENNReal.ofReal t := by
      have hle_vol : ∫⁻ x in s, ‖(Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x‖ₑ ∂μ ≤
          ∫⁻ x, ‖(Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x‖ₑ ∂volume :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
      refine hle_vol.trans_eq ?_
      have henorm : (fun x ↦ ‖(Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x‖ₑ) =
          (Ioo t (t + t ^ 2)).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
        ext x
        rw [eNorm_indicator_eq_indicator_eNorm, Real.eNorm_of_nonneg (inv_nonneg.mpr ht.le)]
      rw [henorm, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
        add_sub_cancel_left, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ ht.ne']
    by_cases hte : t ≤ ε₀
    · exact hset_le.trans ((ENNReal.ofReal_le_ofReal hte).trans
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    · have hε₀_lt : ε₀ < t := lt_of_not_ge hte
      have hpt : ∀ x ∈ s, ‖(Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x‖ₑ ≤
          ENNReal.ofReal ε₀⁻¹ := fun x _ ↦ by
        rw [eNorm_indicator_eq_indicator_eNorm]
        by_cases hx : x ∈ Ioo t (t + t ^ 2)
        · rw [Set.indicator_of_mem hx, Real.eNorm_of_nonneg (inv_nonneg.mpr ht.le)]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ hε₀_pos hε₀_lt.le)
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
      refine (setLIntegral_mono_ae' hs (Eventually.of_forall hpt)).trans ?_
      rw [setLIntegral_const]
      calc ENNReal.ofReal ε₀⁻¹ * μ s
          ≤ ENNReal.ofReal ε₀⁻¹ * ENNReal.ofReal (ε₀ ^ 2) := mul_le_mul_right hμs _
        _ = ENNReal.ofReal (ε₀⁻¹ * ε₀ ^ 2) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr hε₀_pos.le)).symm
        _ = ENNReal.ofReal ε₀ := by rw [sq, inv_mul_cancel_left₀ hε₀_pos.ne']
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · simp [ht]

private lemma nonDominatedWitness_tendsto_zero :
    let f : ℝ → ℝ → ℝ :=
      fun t x ↦ if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0
    ∀ x : ℝ, Tendsto (fun t ↦ f t x) (𝓝[>] 0) (𝓝 0) := fun x ↦ by
  rcases le_or_gt x 0 with hx0 | hxpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hnot : x ∉ Ioo t (t + t ^ 2) := fun hxmem ↦ not_lt_of_ge hx0 (ht.trans hxmem.1)
    simp [ht, hnot]
  · refine tendsto_const_nhds.congr' ?_
    have hmem : Ioo (0 : ℝ) (min (x / 2) 1) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min (half_pos hxpos) zero_lt_one)
    filter_upwards [hmem] with t ⟨ht0, hlt_min⟩
    have ht1 : t < x / 2 := hlt_min.trans_le (min_le_left _ _)
    have ht2 : t < 1 := hlt_min.trans_le (min_le_right _ _)
    have hlt : t + t ^ 2 < x := by nlinarith
    have hnot : x ∉ Ioo t (t + t ^ 2) := fun hxmem ↦ not_lt_of_ge hlt.le hxmem.2
    simp [ht0, hnot]

private lemma nonDominatedWitness_not_dominated :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ :=
      fun t x ↦ if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0
    ¬ ∃ G : ℝ → ℝ, Integrable G μ ∧
      ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ᵐ x ∂μ, ‖f q x‖ ≤ G x := by
  intro μ f ⟨G, hG_int, hG_dom⟩
  have hdom_all : ∀ᵐ x ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ‖f q x‖ ≤ G x := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
    · exact (hG_dom q hq).mono fun x hx _ ↦ hx
    · exact Eventually.of_forall fun x hq' ↦ (hq hq').elim
  have hinv_le : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖x⁻¹‖ ≤ G x := by
    have hsub := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hdom_all
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub] with x hx hq_bound
    have h4 : 0 < x ^ 2 / 4 := div_pos (sq_pos_of_pos hx.1) (by norm_num : (0 : ℝ) < 4)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self x h4)
    have hq_pos : (0 : ℝ) < q := by
      have : 0 < x - x ^ 2 / 4 := by nlinarith [hx.1, hx.2]
      exact this.trans hq_lo
    have hq_lt_one : (q : ℝ) < 1 := hq_hi.trans hx.2
    have hq_sq : x < (q : ℝ) + (q : ℝ) ^ 2 := by nlinarith [hx.1, hx.2, hq_lo]
    have hle := hq_bound q ⟨hq_pos, hq_lt_one⟩
    have hfq : f q x = (q : ℝ)⁻¹ := by
      have hmem : x ∈ Ioo (q : ℝ) (q + q ^ 2) := ⟨hq_hi, hq_sq⟩
      simp [f, hq_pos, Set.indicator_of_mem hmem]
    rw [hfq, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)] at hle
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le)]
    exact ((inv_lt_inv₀ hx.1 hq_pos).mpr hq_hi).le.trans hle
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) :=
    (hG_int.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).mono'
      measurable_id.inv.aestronglyMeasurable hinv_le
  have hnot_int : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one, intervalIntegrable_inv_iff]
    norm_num
  exact hnot_int hinv_int

/-- **Non-dominated continuous-filter Vitali witness**: on `([0, 1], volume.restrict (Icc 0 1))`,
the family `f t x = (if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0)` is
`UnifIntegrable`, hence `UniformIntegrable`, converges pointwise everywhere to `0` along `𝓝[>] 0`,
and satisfies `∫ x in Icc 0 1, ‖f t x‖ → 0` along `𝓝[>] 0`, even though no integrable function on
`Icc 0 1` dominates all rational members `f q` (`q ∈ (0, 1)`). -/
theorem vitaliFilter_nonDominated_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ :=
      fun t x ↦ if 0 < t then (Ioo t (t + t ^ 2)).indicator (fun _ ↦ t⁻¹) x else 0
    IsFiniteMeasure μ ∧ NoAtoms μ ∧
      UnifIntegrable f 1 μ ∧ UniformIntegrable f 1 μ ∧
      (∀ x : ℝ, Tendsto (fun t ↦ f t x) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ‖f t x‖) (𝓝[>] 0) (𝓝 0) ∧
      ¬ ∃ G : ℝ → ℝ, Integrable G μ ∧
        ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ᵐ x ∂μ, ‖f q x‖ ≤ G x := by
  intro μ f
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hatomless : NoAtoms μ :=
    (noAtoms_iff μ).mpr fun s ↦ Measure.not_isAtom_of_nullSingletonClass s
  have hui := nonDominatedWitness_unifIntegrable
  have hUI : UniformIntegrable f 1 μ := uniformIntegrable_one_of_unifIntegrable_of_noAtoms hui
  have hpt := nonDominatedWitness_tendsto_zero
  have htend_int : Tendsto (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ‖f t x‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_norm_zero_of_unifIntegrable nonDominatedWitness_aestronglyMeasurable hui
      (Eventually.of_forall hpt)
  exact ⟨hfin, hatomless, hui, hUI, hpt, htend_int, nonDominatedWitness_not_dominated⟩

/-- **Atomlessness sharpness counterexample on a Dirac measure**: on `(ℝ, Measure.dirac 0)`,
the constants `h n = fun _ ↦ (n : ℝ)` satisfy `UnifIntegrable h 1 (Measure.dirac 0)` and are
individually integrable, yet `∫ x, ‖h n x‖ ∂(Measure.dirac 0) = n`, so `h` fails
`UniformIntegrable h 1 (Measure.dirac 0)` and has no uniform `L¹` bound. -/
theorem unifIntegrable_not_uniformIntegrable_dirac :
    let μ : Measure ℝ := Measure.dirac 0
    let h : ℕ → ℝ → ℝ := fun n _ ↦ (n : ℝ)
    IsFiniteMeasure μ ∧ ¬ NoAtoms μ ∧ (∀ n, Integrable (h n) μ) ∧
      UnifIntegrable h 1 μ ∧ (∀ n, ∫ x, ‖h n x‖ ∂μ = n) ∧
      ¬ UniformIntegrable h 1 μ ∧ ¬ ∃ C : ℝ, ∀ n, ∫ x, ‖h n x‖ ∂μ ≤ C := by
  intro μ h
  have hfin : IsFiniteMeasure μ := inferInstance
  have hnot_atomless : ¬ NoAtoms μ := fun hno ↦
    hno.not_isAtom {0} (Measure.isAtom_singleton_iff.mpr (by simp [μ]))
  have hint : ∀ n, Integrable (h n) μ := fun n ↦ integrable_const (n : ℝ)
  have hui : UnifIntegrable h 1 μ := by
    refine unifIntegrable_iff.mpr fun ε _ ↦ ⟨(1 : ℝ≥0∞) / 2, by norm_num, fun n s hμs ↦ ?_⟩
    have hnot0 : (0 : ℝ) ∉ s := fun h0 ↦ by
      have h1 : μ s = 1 := Measure.dirac_apply_of_mem h0
      rw [h1] at hμs
      norm_num at hμs
    have hrest : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr (by simp [μ, hnot0])
    simp [hrest]
  have hint_eq : ∀ n, ∫ x, ‖h n x‖ ∂μ = n := fun n ↦ by
    simp [μ, h]
  have hno_bdd : ¬ ∃ C : ℝ, ∀ n, ∫ x, ‖h n x‖ ∂μ ≤ C := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact (hC n).not_gt ((hint_eq n).symm ▸ hn)
  have hnot_UI : ¬ UniformIntegrable h 1 μ := fun hUI ↦ by
    refine hno_bdd ⟨(⨆ n, eLpNorm (h n) 1 μ).toReal, fun n ↦ ?_⟩
    rw [integral_norm_eq_lintegral_eNorm (hint n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable]
    exact ENNReal.toReal_mono hUI.iSup_eLpNorm_lt.ne (le_iSup (fun k ↦ eLpNorm (h k) 1 μ) n)
  exact ⟨hfin, hnot_atomless, hint, hui, hint_eq, hnot_UI, hno_bdd⟩

/-- **Uniform-integrability sharpness via sliding spikes**: on
`([0, 1], volume.restrict (Icc 0 1))`,
`g t x = if 0 < t then (Ioo 0 t).indicator (fun _ ↦ t⁻¹) x else 0` tends pointwise everywhere to
`0` along `𝓝[>] 0` while `∫ x in Icc 0 1, ‖g t x‖ = 1` for every `t ∈ Ioc 0 1`, so the integral
fails to converge to `0` and `g` cannot be `UnifIntegrable`. -/
theorem not_tendsto_integral_norm_zero_sliding_spikes :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ → ℝ := fun t x ↦ if 0 < t then (Ioo 0 t).indicator (fun _ ↦ t⁻¹) x else 0
    (∀ t, AEStronglyMeasurable (g t) μ) ∧
      (∀ x : ℝ, Tendsto (fun t ↦ g t x) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∫ x in Icc (0 : ℝ) 1, ‖g t x‖ = 1) ∧
      ¬ Tendsto (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ‖g t x‖) (𝓝[>] 0) (𝓝 0) ∧
      ¬ UnifIntegrable g 1 μ := by
  intro μ g
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (g t) μ := fun t ↦ by
    by_cases ht : 0 < t
    · simp only [g, ht, ↓reduceIte]
      exact aestronglyMeasurable_const.indicator measurableSet_Ioo
    · simp only [g, ht, ↓reduceIte]
      exact aestronglyMeasurable_zero
  have hpt : ∀ x : ℝ, Tendsto (fun t ↦ g t x) (𝓝[>] 0) (𝓝 0) := fun x ↦ by
    rcases le_or_gt x 0 with hx0 | hxpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hnot : x ∉ Ioo 0 t := fun hxmem ↦ not_lt_of_ge hx0 hxmem.1
      simp [g, ht, hnot]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hxpos] with t ⟨ht0, htx⟩
      have hnot : x ∉ Ioo 0 t := fun hxmem ↦ not_lt_of_ge htx.le hxmem.2
      simp [g, ht0, hnot]
  have hint1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ x in Icc (0 : ℝ) 1, ‖g t x‖ = 1 := fun t ⟨ht0, ht1⟩ ↦ by
    have hnorm : (fun x ↦ ‖g t x‖) = (Ioo 0 t).indicator (fun _ ↦ t⁻¹) := by
      ext x
      simp only [g, ht0, ↓reduceIte, norm_indicator_eq_indicator_norm, Real.norm_of_nonneg
        (inv_nonneg.mpr ht0.le)]
    rw [hnorm, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht1)),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht0.le, mul_inv_cancel₀ ht0.ne']
  have hnot_tend : ¬ Tendsto (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ‖g t x‖) (𝓝[>] 0) (𝓝 0) := by
    intro htend
    have htend1 : Tendsto (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ‖g t x‖) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact (hint1 t ht).symm
    exact one_ne_zero (tendsto_nhds_unique htend1 htend)
  have hnot_ui : ¬ UnifIntegrable g 1 μ := fun hui ↦
    hnot_tend (tendsto_integral_norm_zero_of_unifIntegrable hmeas hui (Eventually.of_forall hpt))
  exact ⟨hmeas, hpt, hint1, hnot_tend, hnot_ui⟩

end Witnesses

end MeasureTheory
