module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Ball
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.LineSection
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Essential Closure, Closed-Ball Lebesgue Density Spaces, and the Density Topology

Let `μ` be a measure on a pseudometric space `X`. Complementing `TauCeti.essentialInterior`,
`TauCeti.essentialExterior`, and `TauCeti.essentialBoundary`, this module introduces the
**essential closure** `MeasureTheory.essentialClosure μ s := (TauCeti.essentialExterior μ s)ᶜ`
consisting of all points at which `s` does not have `μ`-density zero along concentric closed balls,
records its Kuratowski-type finite union, monotonicity, null-invariance, and boundary-splitting
identities, and unifies the Besicovitch and uniformly locally doubling closed-ball Lebesgue density
regimes under a single typeclass `MeasureTheory.HasClosedBallLebesgueDensity μ`.

Building on `HasClosedBallLebesgueDensity μ`, we formalize `μ`-density-open sets
(`MeasureTheory.IsDensityOpen μ U`) and the Goffman--Neugebauer--Waterman **density topology** on
the type synonym `MeasureTheory.DensitySpace μ`:

1. Arbitrary unions of `μ`-density-open sets are `μ`-density-open whenever `μ` is `σ`-finite and
   satisfies `HasClosedBallLebesgueDensity μ` (`MeasureTheory.isDensityOpen_sUnion`), proved by an
   exhaustion supremum argument over `spanningSets μ` without requiring a Vitali covering at the
   topological layer.
2. On a second-countable pseudometric space with a locally finite open-positive measure satisfying
   `HasClosedBallLebesgueDensity μ`, `DensitySpace μ` carries a canonical `TopologicalSpace`
   structure (`MeasureTheory.instTopologicalSpaceDensitySpace`) that refines the metric topology
   when open sets are measurable (`MeasureTheory.continuous_ofDensitySpace`), strictly so on
   `(ℝ, volume)` (`MeasureTheory.isDensityOpen_compl_rat_real`,
   `MeasureTheory.not_isOpen_compl_rat_real`).
3. Every `μ`-null set is closed, discrete, and has empty interior in `DensitySpace μ`; moreover,
   for arbitrary subsets of `DensitySpace μ`, nowhere-dense sets, meagre sets, and `μ`-null sets
   coincide (`MeasureTheory.isNowhereDense_densitySpace_iff_measure_eq_zero`,
   `MeasureTheory.isMeagre_densitySpace_iff_measure_eq_zero`), making `DensitySpace μ` a Baire
   space (`MeasureTheory.instBaireSpaceDensitySpace`).
4. When `μ` vanishes on singletons (`[NullSingletonClass μ]`), the compact subsets of
   `DensitySpace μ` are precisely the finite subsets
   (`MeasureTheory.isCompact_densitySpace_iff_finite`).

## Main declarations

- `MeasureTheory.essentialClosure`, `MeasureTheory.essentialClosure_def`,
  `MeasureTheory.mem_essentialClosure`, `MeasureTheory.essentialClosure_union`,
  `MeasureTheory.essentialClosure_compl`, `MeasureTheory.essentialClosure_ae_eq`
- `MeasureTheory.HasClosedBallLebesgueDensity`,
  `MeasureTheory.instHasClosedBallLebesgueDensityOfBesicovitch`,
  `MeasureTheory.instHasClosedBallLebesgueDensityOfUnifLocDoubling`,
  `MeasureTheory.not_hasClosedBallLebesgueDensity_count_real`
- `MeasureTheory.IsDensityOpen`, `MeasureTheory.IsOpen.isDensityOpen`,
  `MeasureTheory.isDensityOpen_sUnion`
- `MeasureTheory.DensitySpace`, `MeasureTheory.toDensitySpace`, `MeasureTheory.ofDensitySpace`,
  `MeasureTheory.instTopologicalSpaceDensitySpace`, `MeasureTheory.continuous_ofDensitySpace`,
  `MeasureTheory.isDensityOpen_compl_rat_real`
- `MeasureTheory.isClosed_densitySpace_of_measure_eq_zero`,
  `MeasureTheory.discreteTopology_subtype_densitySpace_of_measure_eq_zero`,
  `MeasureTheory.isNowhereDense_densitySpace_iff_measure_eq_zero`,
  `MeasureTheory.isMeagre_densitySpace_iff_measure_eq_zero`,
  `MeasureTheory.instBaireSpaceDensitySpace`, `MeasureTheory.isCompact_densitySpace_iff_finite`

## References

* M. Laczkovich, *Translating measurable sets*, arXiv:2602.01190 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Essential closure -/

section EssentialClosure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {s t : Set X}
  {x : X}

/-- The **essential closure** of `s` with respect to `μ`: the complement of the essential exterior
`TauCeti.essentialExterior μ s`, i.e., the set of points at which `s` does not have `μ`-density
zero along concentric closed balls. -/
def essentialClosure (μ : Measure X) (s : Set X) : Set X := (TauCeti.essentialExterior μ s)ᶜ

/-- Definitional unfolding of `MeasureTheory.essentialClosure`. -/
theorem essentialClosure_def (μ : Measure X) (s : Set X) :
    essentialClosure μ s = (TauCeti.essentialExterior μ s)ᶜ := rfl

/-- Membership in `MeasureTheory.essentialClosure`: `x` belongs to `essentialClosure μ s` iff `s`
does not have `μ`-density `0` at `x`. -/
@[simp, grind =]
theorem mem_essentialClosure : x ∈ essentialClosure μ s ↔ ¬TauCeti.HasDensityAt μ s x 0 := by
  simp only [essentialClosure_def, mem_compl_iff, TauCeti.mem_essentialExterior]

/-- Membership in `MeasureTheory.essentialClosure` is equivalent to non-membership in
`TauCeti.essentialExterior`. -/
theorem mem_essentialClosure_iff_notMem_essentialExterior :
    x ∈ essentialClosure μ s ↔ x ∉ TauCeti.essentialExterior μ s := Iff.rfl

/-- The complement of the essential closure is the essential exterior. -/
@[simp] theorem compl_essentialClosure : (essentialClosure μ s)ᶜ = TauCeti.essentialExterior μ s :=
  compl_compl (TauCeti.essentialExterior μ s)

/-- The essential interior of `s` is contained in its essential closure. -/
theorem essentialInterior_subset_essentialClosure :
    TauCeti.essentialInterior μ s ⊆ essentialClosure μ s :=
  TauCeti.disjoint_essentialInterior_essentialExterior.subset_compl_right

/-- The essential closure of `s` is contained in its topological closure. -/
theorem essentialClosure_subset_closure : essentialClosure μ s ⊆ closure s :=
  compl_subset_comm.1 TauCeti.compl_closure_subset_essentialExterior

/-- The essential boundary is the set difference between the essential closure and the essential
interior. -/
theorem essentialBoundary_eq_essentialClosure_diff_essentialInterior :
    TauCeti.essentialBoundary μ s = essentialClosure μ s \ TauCeti.essentialInterior μ s := by
  ext y
  simp only [TauCeti.mem_essentialBoundary, TauCeti.mem_essentialInterior,
    TauCeti.mem_essentialExterior, Set.mem_sdiff, mem_essentialClosure, and_comm]

/-- The essential closure decomposes into the essential interior and the essential boundary. -/
theorem essentialClosure_eq_essentialInterior_union_essentialBoundary :
    essentialClosure μ s = TauCeti.essentialInterior μ s ∪ TauCeti.essentialBoundary μ s := by
  ext y
  by_cases hy : TauCeti.HasDensityAt μ s y 1
  · simp only [mem_union, TauCeti.mem_essentialInterior, hy, true_or, iff_true]
    exact essentialInterior_subset_essentialClosure (TauCeti.mem_essentialInterior.2 hy)
  · simp only [mem_essentialClosure, mem_union, TauCeti.mem_essentialBoundary,
      TauCeti.mem_essentialInterior, TauCeti.mem_essentialExterior, hy, false_or, not_false_eq_true,
      true_and]

/-- The essential interior and the essential boundary are disjoint. -/
theorem disjoint_essentialInterior_essentialBoundary :
    Disjoint (TauCeti.essentialInterior μ s) (TauCeti.essentialBoundary μ s) := by
  rw [essentialBoundary_eq_essentialClosure_diff_essentialInterior]
  exact disjoint_sdiff_right

/-- The essential closure depends only on the `μ`-almost-everywhere equivalence class of `s`. -/
theorem essentialClosure_congr_ae (h : s =ᵐ[μ] t) :
    essentialClosure μ s = essentialClosure μ t := by
  rw [essentialClosure_def, essentialClosure_def, TauCeti.essentialExterior_congr_ae h]

/-- The essential closure is monotone with respect to `μ`-almost-everywhere inclusion. -/
theorem essentialClosure_mono_ae (h : s ≤ᵐ[μ] t) :
    essentialClosure μ s ⊆ essentialClosure μ t :=
  compl_subset_compl.2 (TauCeti.essentialExterior_anti_ae h)

/-- The essential closure is monotone with respect to set inclusion. -/
theorem essentialClosure_mono (h : s ⊆ t) : essentialClosure μ s ⊆ essentialClosure μ t :=
  essentialClosure_mono_ae (EventuallySubset.of_subset h)

/-- Every `μ`-null set has empty essential closure. -/
theorem essentialClosure_eq_empty_of_measure_eq_zero (hs : μ s = 0) :
    essentialClosure μ s = ∅ := by
  ext y
  simp only [mem_essentialClosure, mem_empty_iff_false, iff_false, not_not,
    TauCeti.hasDensityAt_iff]
  have hzero (r : ℝ) : μ (s ∩ closedBall y r) / μ (closedBall y r) = 0 := by
    rw [measure_mono_null inter_subset_left hs, ENNReal.zero_div]
  simp only [hzero, tendsto_const_nhds]

/-- The empty set has empty essential closure. -/
@[simp] theorem essentialClosure_empty : essentialClosure μ (∅ : Set X) = ∅ :=
  essentialClosure_eq_empty_of_measure_eq_zero measure_empty

/-- Essential closure distributes over binary unions. -/
@[simp] theorem essentialClosure_union :
    essentialClosure μ (s ∪ t) = essentialClosure μ s ∪ essentialClosure μ t := by
  rw [essentialClosure_def, TauCeti.essentialExterior_union, compl_inter,
    ← essentialClosure_def, ← essentialClosure_def]

/-- The essential closure of an intersection lies in the intersection of the essential closures. -/
theorem essentialClosure_inter_subset :
    essentialClosure μ (s ∩ t) ⊆ essentialClosure μ s ∩ essentialClosure μ t :=
  subset_inter (essentialClosure_mono inter_subset_left) (essentialClosure_mono inter_subset_right)

section OpenPos

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- For a locally finite measure positive on nonempty open sets, the topological interior of `s`
lies in its essential closure. -/
theorem interior_subset_essentialClosure : interior s ⊆ essentialClosure μ s :=
  TauCeti.interior_subset_essentialInterior.trans essentialInterior_subset_essentialClosure

/-- For a locally finite open-positive measure, the essential closure of `Set.univ` is
`Set.univ`. -/
@[simp] theorem essentialClosure_univ : essentialClosure μ (univ : Set X) = univ :=
  eq_univ_of_univ_subset (by simpa only [interior_univ] using
    interior_subset_essentialClosure (μ := μ) (s := univ))

/-- For a locally finite open-positive measure and a `μ`-null-measurable set `s`, the essential
closure of `sᶜ` is the complement of `TauCeti.essentialInterior μ s`. -/
@[simp] theorem essentialClosure_compl (hs : NullMeasurableSet s μ) :
    essentialClosure μ sᶜ = (TauCeti.essentialInterior μ s)ᶜ := by
  rw [essentialClosure_def, TauCeti.essentialExterior_compl hs]

end OpenPos

end EssentialClosure

section Translation

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
  {μ : Measure E} [μ.IsAddRightInvariant] {s : Set E} {h : E}

/-- For a right-translation-invariant measure on a seminormed group, essential closure commutes
with translations. -/
@[simp] theorem essentialClosure_preimage_add_right :
    essentialClosure μ ((· + h) ⁻¹' s) = (· + h) ⁻¹' essentialClosure μ s := by
  rw [essentialClosure_def, essentialClosure_def, TauCeti.essentialExterior_preimage_add_right,
    preimage_compl]

end Translation

/-! ### Unified closed-ball Lebesgue density mixin -/

section HasClosedBallLebesgueDensity

/-- A measure `μ` on a pseudometric space `X` satisfies the **closed-ball Lebesgue density
property** if every `μ`-null-measurable set `s` agrees `μ`-almost everywhere with its essential
interior `TauCeti.essentialInterior μ s` of closed-ball density-one points. -/
class HasClosedBallLebesgueDensity {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop where
  /-- Every `μ`-null-measurable set agrees `μ`-almost everywhere with its essential interior. -/
  essentialInterior_ae_eq : ∀ {s : Set X}, NullMeasurableSet s μ →
    TauCeti.essentialInterior μ s =ᵐ[μ] s

section General

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {s : Set X}

/-- Characterization of `HasClosedBallLebesgueDensity` by almost-everywhere agreement of every
`μ`-null-measurable set with its essential interior. -/
theorem hasClosedBallLebesgueDensity_iff :
    HasClosedBallLebesgueDensity μ ↔
      ∀ ⦃s : Set X⦄, NullMeasurableSet s μ → TauCeti.essentialInterior μ s =ᵐ[μ] s :=
  ⟨fun h _ hs ↦ h.essentialInterior_ae_eq hs, fun h ↦ ⟨fun hs ↦ h hs⟩⟩

variable [HasClosedBallLebesgueDensity μ]

/-- Under `HasClosedBallLebesgueDensity μ`, the essential interior of a `μ`-null-measurable set is
`μ`-null-measurable. -/
theorem HasClosedBallLebesgueDensity.nullMeasurableSet_essentialInterior
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (TauCeti.essentialInterior μ s) μ :=
  hs.congr (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs).symm

/-- Under `HasClosedBallLebesgueDensity μ`, the essential exterior of a `μ`-null-measurable set
agrees `μ`-almost everywhere with its complement. -/
theorem HasClosedBallLebesgueDensity.essentialExterior_ae_eq (hs : NullMeasurableSet s μ) :
    TauCeti.essentialExterior μ s =ᵐ[μ] sᶜ := by
  have hsub₁ : TauCeti.essentialInterior μ sᶜ ⊆ TauCeti.essentialExterior μ s := by
    intro x hx
    rw [TauCeti.mem_essentialInterior] at hx
    rw [TauCeti.mem_essentialExterior]
    simpa only [compl_compl, tsub_self] using hx.compl hs.compl
      (hx.eventually_measure_closedBall_ne_zero_ne_top one_ne_zero)
  have hsub₂ : TauCeti.essentialExterior μ s ⊆ (TauCeti.essentialInterior μ s)ᶜ :=
    TauCeti.disjoint_essentialInterior_essentialExterior.subset_compl_left
  have hle₁ : (sᶜ : Set X) ≤ᵐ[μ] TauCeti.essentialExterior μ s :=
    (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs.compl).symm.subset.trans
      (EventuallySubset.of_subset hsub₁)
  have hle₂ : TauCeti.essentialExterior μ s ≤ᵐ[μ] sᶜ :=
    (EventuallySubset.of_subset hsub₂).trans
      (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs).compl.subset
  exact EventuallySubset.antisymm hle₂ hle₁

/-- Under `HasClosedBallLebesgueDensity μ`, the essential closure of a `μ`-null-measurable set
agrees `μ`-almost everywhere with the set itself. -/
theorem essentialClosure_ae_eq (hs : NullMeasurableSet s μ) :
    essentialClosure μ s =ᵐ[μ] s := by
  simpa only [essentialClosure_def, compl_compl] using
    (HasClosedBallLebesgueDensity.essentialExterior_ae_eq hs).compl

/-- Under `HasClosedBallLebesgueDensity μ`, the essential closure of a `μ`-null-measurable set is
`μ`-null-measurable. -/
theorem HasClosedBallLebesgueDensity.nullMeasurableSet_essentialClosure
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (essentialClosure μ s) μ :=
  hs.congr (essentialClosure_ae_eq hs).symm

/-- **Closed-ball Lebesgue density theorem (indicator form).** Under
`HasClosedBallLebesgueDensity μ`, every `μ`-null-measurable set `s` has density `1` at `μ`-almost
every point of `s` and density `0` at `μ`-almost every point of `sᶜ`. -/
theorem HasClosedBallLebesgueDensity.ae_hasDensityAt_indicator (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, TauCeti.HasDensityAt μ s x (s.indicator 1 x) := by
  have hint := eventuallyEqSet_iff.1 (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs)
  have hext := eventuallyEqSet_iff.1 (HasClosedBallLebesgueDensity.essentialExterior_ae_eq hs)
  filter_upwards [hint, hext] with x hx₁ hx₀
  by_cases hxs : x ∈ s
  · simpa only [indicator_of_mem hxs, Pi.one_apply, ← TauCeti.mem_essentialInterior] using
      hx₁.2 hxs
  · simpa only [indicator_of_notMem hxs, ← TauCeti.mem_essentialExterior] using hx₀.2 hxs

/-- **Closed-ball Lebesgue density theorem (boundary form).** Under
`HasClosedBallLebesgueDensity μ`, the essential boundary of every `μ`-null-measurable set is
`μ`-null. -/
theorem HasClosedBallLebesgueDensity.measure_essentialBoundary (hs : NullMeasurableSet s μ) :
    μ (TauCeti.essentialBoundary μ s) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [HasClosedBallLebesgueDensity.ae_hasDensityAt_indicator hs] with x hx
  rw [TauCeti.mem_essentialBoundary, not_and_or, not_not, not_not,
    TauCeti.mem_essentialInterior, TauCeti.mem_essentialExterior]
  by_cases hxs : x ∈ s
  · exact Or.inl (by simpa only [indicator_of_mem hxs, Pi.one_apply] using hx)
  · exact Or.inr (by simpa only [indicator_of_notMem hxs] using hx)

/-- Under `HasClosedBallLebesgueDensity μ`, essential closure is idempotent on `μ`-null-measurable
sets. -/
@[simp] theorem essentialClosure_essentialClosure (hs : NullMeasurableSet s μ) :
    essentialClosure μ (essentialClosure μ s) = essentialClosure μ s :=
  essentialClosure_congr_ae (essentialClosure_ae_eq hs)

/-- Under `HasClosedBallLebesgueDensity μ`, the essential interior of the essential closure of a
`μ`-null-measurable set coincides with its essential interior. -/
@[simp] theorem essentialInterior_essentialClosure (hs : NullMeasurableSet s μ) :
    TauCeti.essentialInterior μ (essentialClosure μ s) = TauCeti.essentialInterior μ s :=
  TauCeti.essentialInterior_congr_ae (essentialClosure_ae_eq hs)

/-- Under `HasClosedBallLebesgueDensity μ`, the essential closure of the essential interior of a
`μ`-null-measurable set coincides with its essential closure. -/
@[simp] theorem essentialClosure_essentialInterior (hs : NullMeasurableSet s μ) :
    essentialClosure μ (TauCeti.essentialInterior μ s) = essentialClosure μ s :=
  essentialClosure_congr_ae (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs)

end General

/-- Every locally finite Borel measure on a second-countable metric space satisfying the
Besicovitch covering property has the closed-ball Lebesgue density property. -/
instance instHasClosedBallLebesgueDensityOfBesicovitch {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X] [HasBesicovitchCovering X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] : HasClosedBallLebesgueDensity μ where
  essentialInterior_ae_eq hs := TauCeti.essentialInterior_ae_eq hs

/-- Every locally finite uniformly locally doubling Borel measure on a second-countable
pseudometric space has the closed-ball Lebesgue density property. -/
instance instHasClosedBallLebesgueDensityOfUnifLocDoubling {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X] (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] : HasClosedBallLebesgueDensity μ where
  essentialInterior_ae_eq {s} hs := by
    let t := toMeasurable μ s
    have ht_meas : MeasurableSet t := measurableSet_toMeasurable μ s
    have hts : t =ᵐ[μ] s := hs.toMeasurable_ae_eq
    have hvitali :=
      (IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_measure_inter_div_of_measurableSet
        ht_meas
    have ht_ae : TauCeti.essentialInterior μ t =ᵐ[μ] t := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hvitali] with x hx
      have hcb : Tendsto (fun r : ℝ ↦ closedBall x r) (𝓝[>] 0)
          ((IsUnifLocDoublingMeasure.vitaliFamily μ 1).filterAt x) :=
        IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (fun _ ↦ x) id tendsto_id
          (eventually_mem_nhdsWithin.mono fun r hr ↦
            mem_closedBall_self (by simpa using (le_of_lt hr)))
      have hdens : TauCeti.HasDensityAt μ t x (t.indicator 1 x) :=
        TauCeti.hasDensityAt_iff.2 (hx.comp hcb)
      rw [TauCeti.mem_essentialInterior]
      by_cases hxt : x ∈ t
      · simp only [indicator_of_mem hxt, Pi.one_apply] at hdens
        exact iff_of_true hdens hxt
      · simp only [indicator_of_notMem hxt] at hdens
        exact iff_of_false (fun h1 ↦ one_ne_zero (h1.unique hdens)) hxt
    rw [TauCeti.essentialInterior_congr_ae hts.symm]
    exact ht_ae.trans hts

/-- Lebesgue measure on `ℝ` satisfies `HasClosedBallLebesgueDensity`. -/
theorem hasClosedBallLebesgueDensity_volume_real :
    HasClosedBallLebesgueDensity (volume : Measure ℝ) :=
  inferInstance

/-- Counting measure on `ℝ` fails `HasClosedBallLebesgueDensity`: every closed ball of positive
radius around `0` is infinite and hence has infinite counting measure, forcing `{0}` to have empty
essential interior despite having counting measure `1`. -/
theorem not_hasClosedBallLebesgueDensity_count_real :
    ¬HasClosedBallLebesgueDensity (Measure.count : Measure ℝ) := by
  intro h
  have hae := h.essentialInterior_ae_eq (s := ({0} : Set ℝ))
    (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
  have hnotMem : (0 : ℝ) ∉ TauCeti.essentialInterior Measure.count ({0} : Set ℝ) := by
    rw [TauCeti.mem_essentialInterior]
    intro h1
    have h0 : TauCeti.HasDensityAt Measure.count ({0} : Set ℝ) 0 0 := by
      rw [TauCeti.hasDensityAt_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hinf : (closedBall (0 : ℝ) r).Infinite := by
        rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
        exact (Ioo_infinite (neg_lt_self hr)).mono Ioo_subset_Icc_self
      rw [Measure.count_apply_eq_top.2 hinf, ENNReal.div_top]
    exact one_ne_zero (h1.unique h0)
  have hsub : ({0} : Set ℝ) ⊆ ({0} : Set ℝ) \
      TauCeti.essentialInterior Measure.count ({0} : Set ℝ) :=
    singleton_subset_iff.2 ⟨mem_singleton 0, hnotMem⟩
  have hnull : Measure.count (({0} : Set ℝ) \
      TauCeti.essentialInterior Measure.count ({0} : Set ℝ)) = 0 :=
    ae_eq_set.1 hae.symm |>.1
  have hzero : Measure.count ({0} : Set ℝ) = 0 := measure_mono_null hsub hnull
  simp only [Measure.count_singleton, one_ne_zero] at hzero

/-- Both positive and negative witnesses for `HasClosedBallLebesgueDensity` exist on the
nontrivial Borel metric space `ℝ`. -/
theorem exists_hasClosedBallLebesgueDensity_and_not_hasClosedBallLebesgueDensity_real :
    (∃ μ : Measure ℝ, HasClosedBallLebesgueDensity μ) ∧
      (∃ μ : Measure ℝ, ¬HasClosedBallLebesgueDensity μ) :=
  ⟨⟨volume, hasClosedBallLebesgueDensity_volume_real⟩,
    ⟨Measure.count, not_hasClosedBallLebesgueDensity_count_real⟩⟩

end HasClosedBallLebesgueDensity

/-! ### Density-open sets and the Goffman--Neugebauer--Waterman density topology -/

section DensityOpen

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {U V : Set X}

/-- A subset `U ⊆ X` is **`μ`-density-open** if `U` is `μ`-null-measurable and every point of `U`
has `μ`-density `1` in `U` along concentric closed balls (`U ⊆ TauCeti.essentialInterior μ U`). -/
def IsDensityOpen (μ : Measure X) (U : Set X) : Prop :=
  NullMeasurableSet U μ ∧ U ⊆ TauCeti.essentialInterior μ U

/-- Definitional unfolding of `MeasureTheory.IsDensityOpen`. -/
theorem isDensityOpen_def (μ : Measure X) (U : Set X) :
    IsDensityOpen μ U = (NullMeasurableSet U μ ∧ U ⊆ TauCeti.essentialInterior μ U) := rfl

/-- Equivalence unfolding of `MeasureTheory.IsDensityOpen`. -/
@[simp, grind =] theorem isDensityOpen_iff :
    IsDensityOpen μ U ↔ NullMeasurableSet U μ ∧ U ⊆ TauCeti.essentialInterior μ U := Iff.rfl

/-- Every `μ`-density-open set is `μ`-null-measurable. -/
theorem IsDensityOpen.nullMeasurableSet (hU : IsDensityOpen μ U) : NullMeasurableSet U μ :=
  hU.1

/-- Every `μ`-density-open set is contained in its essential interior. -/
theorem IsDensityOpen.subset_essentialInterior (hU : IsDensityOpen μ U) :
    U ⊆ TauCeti.essentialInterior μ U :=
  hU.2

/-- Every point of a `μ`-density-open set `U` is a point of `μ`-density `1` of `U`. -/
theorem IsDensityOpen.hasDensityAt_one {x : X} (hU : IsDensityOpen μ U) (hx : x ∈ U) :
    TauCeti.HasDensityAt μ U x 1 :=
  TauCeti.mem_essentialInterior.1 (hU.2 hx)

/-- Every nonempty `μ`-density-open set has strictly positive `μ`-measure. -/
theorem IsDensityOpen.measure_pos (hU : IsDensityOpen μ U) (hne : U.Nonempty) : 0 < μ U := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx⟩ := hne
  have hxcl : x ∈ essentialClosure μ U :=
    essentialInterior_subset_essentialClosure (hU.2 hx)
  rw [essentialClosure_eq_empty_of_measure_eq_zero h0] at hxcl
  exact notMem_empty x hxcl

/-- A `μ`-density-open set is empty if and only if its `μ`-measure is zero. -/
theorem IsDensityOpen.eq_empty_iff_measure_eq_zero (hU : IsDensityOpen μ U) :
    U = ∅ ↔ μ U = 0 :=
  ⟨fun h ↦ by simp only [h, measure_empty],
    fun h0 ↦ not_nonempty_iff_eq_empty.1 fun hne ↦ (hU.measure_pos hne).ne' h0⟩

/-- The empty set is `μ`-density-open for every measure `μ`. -/
theorem isDensityOpen_empty : IsDensityOpen μ (∅ : Set X) :=
  ⟨MeasurableSet.empty.nullMeasurableSet, empty_subset _⟩

/-- The binary intersection of `μ`-density-open sets is `μ`-density-open. -/
theorem IsDensityOpen.inter (hU : IsDensityOpen μ U) (hV : IsDensityOpen μ V) :
    IsDensityOpen μ (U ∩ V) := by
  refine ⟨hU.1.inter hV.1, ?_⟩
  rw [TauCeti.essentialInterior_inter hU.1]
  exact inter_subset_inter hU.2 hV.2

section OpenPos

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- For a locally finite open-positive measure, the essential interior of `Set.univ` is
`Set.univ`. -/
@[simp] theorem essentialInterior_univ : TauCeti.essentialInterior μ (univ : Set X) = univ :=
  eq_univ_of_univ_subset (by
    simpa only [interior_univ] using TauCeti.interior_subset_essentialInterior (μ := μ) (s := univ))

/-- For a locally finite measure positive on nonempty open sets, the whole space is
`μ`-density-open. -/
theorem isDensityOpen_univ : IsDensityOpen μ (univ : Set X) :=
  ⟨MeasurableSet.univ.nullMeasurableSet, by simp only [essentialInterior_univ, subset_rfl]⟩

/-- The complement of any `μ`-null set is `μ`-density-open whenever `μ` is locally finite and
positive on nonempty open sets. -/
theorem isDensityOpen_compl_of_measure_eq_zero {N : Set X} (hN : μ N = 0) :
    IsDensityOpen μ Nᶜ := by
  have hae : (Nᶜ : Set X) =ᵐ[μ] univ := by
    rw [ae_eq_univ, compl_compl]
    exact hN
  refine ⟨(NullMeasurableSet.of_null hN).compl, ?_⟩
  rw [TauCeti.essentialInterior_congr_ae hae]
  exact (subset_univ _).trans isDensityOpen_univ.2

end OpenPos

/-- Every metric-open subset of `X` is `μ`-density-open for a locally finite open-positive measure
on an opens-measurable space. -/
theorem _root_.IsOpen.isDensityOpen [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hU : IsOpen U) : IsDensityOpen μ U :=
  ⟨hU.measurableSet.nullMeasurableSet,
    by
    simpa only [hU.interior_eq] using TauCeti.interior_subset_essentialInterior (μ := μ) (s := U)⟩

section Density

variable [HasClosedBallLebesgueDensity μ]

/-- Under `HasClosedBallLebesgueDensity μ`, the essential interior of every `μ`-null-measurable set
is `μ`-density-open. -/
theorem isDensityOpen_essentialInterior {s : Set X} (hs : NullMeasurableSet s μ) :
    IsDensityOpen μ (TauCeti.essentialInterior μ s) := by
  have hae := HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs
  exact ⟨hs.congr hae.symm, (TauCeti.essentialInterior_congr_ae hae).symm.subset⟩

/-- Under `HasClosedBallLebesgueDensity μ`, `s ∩ TauCeti.essentialInterior μ s` is the largest
`μ`-density-open subset of any `μ`-null-measurable set `s`. -/
theorem inter_essentialInterior_ae_eq {s : Set X} (hs : NullMeasurableSet s μ) :
    s ∩ TauCeti.essentialInterior μ s =ᵐ[μ] s := by
  have h1 :=
    (EventuallyEqSet.refl (ae μ) s).inter (HasClosedBallLebesgueDensity.essentialInterior_ae_eq hs)
  simpa only [inter_self] using h1

/-- Under `HasClosedBallLebesgueDensity μ`, `s ∩ TauCeti.essentialInterior μ s` is `μ`-density-open
for every `μ`-null-measurable set `s`. -/
theorem isDensityOpen_inter_essentialInterior {s : Set X} (hs : NullMeasurableSet s μ) :
    IsDensityOpen μ (s ∩ TauCeti.essentialInterior μ s) := by
  have hae := inter_essentialInterior_ae_eq hs
  refine ⟨hs.congr hae.symm, ?_⟩
  rw [TauCeti.essentialInterior_congr_ae hae]
  exact inter_subset_right

end Density

section ArbitraryUnion

variable [SigmaFinite μ] [HasClosedBallLebesgueDensity μ]

/-- **Arbitrary unions of `μ`-density-open sets are `μ`-density-open.** For any `σ`-finite measure
`μ` satisfying `HasClosedBallLebesgueDensity μ` (in particular, any locally finite measure on a
second-countable space with `HasClosedBallLebesgueDensity μ`), every arbitrary union `⋃₀ 𝒞` of
`μ`-density-open sets is `μ`-density-open. -/
theorem isDensityOpen_sUnion {𝒞 : Set (Set X)} (h𝒞 : ∀ U ∈ 𝒞, IsDensityOpen μ U) :
    IsDensityOpen μ (⋃₀ 𝒞) := by
  have hsub_int : ⋃₀ 𝒞 ⊆ TauCeti.essentialInterior μ (⋃₀ 𝒞) := by
    intro x hx
    obtain ⟨U, hU𝒞, hxU⟩ := mem_sUnion.1 hx
    exact TauCeti.essentialInterior_mono (subset_sUnion_of_mem hU𝒞) ((h𝒞 U hU𝒞).2 hxU)
  refine ⟨?_, hsub_int⟩
  classical
  let 𝒟 : Set (Set X) := {W | ∃ c : Set (Set X), c.Countable ∧ c ⊆ 𝒞 ∧ W = ⋃₀ c}
  have h𝒟_empty : ∅ ∈ 𝒟 := ⟨∅, countable_empty, empty_subset _, sUnion_empty.symm⟩
  have h𝒟_meas : ∀ {W}, W ∈ 𝒟 → NullMeasurableSet W μ := by
    rintro W ⟨c, hc_cnt, hc_sub, rfl⟩
    exact NullMeasurableSet.sUnion hc_cnt fun U hU ↦ (h𝒞 U (hc_sub hU)).1
  have h𝒟_sub : ∀ {W}, W ∈ 𝒟 → W ⊆ ⋃₀ 𝒞 := by
    rintro W ⟨c, _, hc_sub, rfl⟩
    exact sUnion_mono hc_sub
  have h𝒟_insert : ∀ {W V}, W ∈ 𝒟 → V ∈ 𝒞 → W ∪ V ∈ 𝒟 := by
    rintro W V ⟨c, hc_cnt, hc_sub, rfl⟩ hV
    refine ⟨insert V c, hc_cnt.insert V, insert_subset hV hc_sub, ?_⟩
    rw [sUnion_insert, union_comm]
  let B : ℕ → Set X := spanningSets μ
  let M : ℕ → ℝ≥0∞ := fun k ↦ ⨆ W ∈ 𝒟, μ (W ∩ B k)
  have hM_lt : ∀ k, M k < ∞ := fun k ↦
    (iSup₂_le fun W _ ↦ measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)
  have hex : ∀ p : ℕ × ℕ, ∃ W ∈ 𝒟, M p.1 ≤ μ (W ∩ B p.1) + ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rintro ⟨k, n⟩
    rcases eq_or_ne (M k) 0 with h0 | h0
    · exact ⟨∅, h𝒟_empty, by simp only [h0, zero_le]⟩
    · have hinv_ne : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (n + 1))
      have hlt : M k - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < M k :=
        ENNReal.sub_lt_self (hM_lt k).ne h0 hinv_ne
      simp only [M, lt_iSup_iff] at hlt
      obtain ⟨W, hW𝒟, hW⟩ := hlt
      exact ⟨W, hW𝒟, tsub_le_iff_right.1 hW.le⟩
  choose Wf hWf_mem hWf_le using hex
  let Wstar : Set X := ⋃ p : ℕ × ℕ, Wf p
  have hWstar_mem : Wstar ∈ 𝒟 := by
    choose cf hcf_cnt hcf_sub hcf_eq using hWf_mem
    refine ⟨⋃ p : ℕ × ℕ, cf p, countable_iUnion hcf_cnt, iUnion_subset hcf_sub, ?_⟩
    rw [sUnion_iUnion]
    exact iUnion_congr hcf_eq
  have hWstar_eq : ∀ k, μ (Wstar ∩ B k) = M k := by
    intro k
    refine le_antisymm (le_iSup₂ (f := fun W _ ↦ μ (W ∩ B k)) Wstar hWstar_mem) ?_
    have htend : Tendsto (fun n : ℕ ↦ μ (Wstar ∩ B k) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 (μ (Wstar ∩ B k))) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    refine ge_of_tendsto' htend fun n ↦ (hWf_le (k, n)).trans ?_
    exact add_le_add_left
      (measure_mono (inter_subset_inter_left (B k) (subset_iUnion Wf (k, n)))) _
  have hV_le_ae : ∀ V ∈ 𝒞, V ≤ᵐ[μ] Wstar := by
    intro V hV
    have hset : {x | ¬(x ∈ V → x ∈ Wstar)} = V \ Wstar := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, not_imp]
    change ∀ᵐ x ∂μ, x ∈ V → x ∈ Wstar
    rw [ae_iff, hset]
    have hcov : V \ Wstar = ⋃ k : ℕ, (V \ Wstar) ∩ B k := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [hcov]
    refine measure_iUnion_null fun k ↦ ?_
    have hunion_mem : Wstar ∪ V ∈ 𝒟 := h𝒟_insert hWstar_mem hV
    have hle_M : μ ((Wstar ∪ V) ∩ B k) ≤ μ (Wstar ∩ B k) := by
      rw [hWstar_eq k]
      exact le_iSup₂ (f := fun W _ ↦ μ (W ∩ B k)) (Wstar ∪ V) hunion_mem
    have hsplit : (Wstar ∪ V) ∩ B k = ((V \ Wstar) ∩ B k) ∪ (Wstar ∩ B k) := by
      ext y
      simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint ((V \ Wstar) ∩ B k) (Wstar ∩ B k) :=
      disjoint_left.2 fun _ hy₁ hy₂ ↦ hy₁.1.2 hy₂.1
    have hmeas_WB : NullMeasurableSet (Wstar ∩ B k) μ :=
      (h𝒟_meas hWstar_mem).inter (measurableSet_spanningSets μ k).nullMeasurableSet
    rw [hsplit, measure_union₀ hmeas_WB hdisj.aedisjoint, add_comm] at hle_M
    have hfin : μ (Wstar ∩ B k) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ k)).ne
    have hzero_le : μ (Wstar ∩ B k) + μ ((V \ Wstar) ∩ B k) ≤ μ (Wstar ∩ B k) + 0 := by
      simpa only [add_zero] using hle_M
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hfin).1 hzero_le)
  have hsUnion_sub : ⋃₀ 𝒞 ⊆ TauCeti.essentialInterior μ Wstar := by
    refine sUnion_subset fun V hV ↦ ?_
    exact (h𝒞 V hV).2.trans (TauCeti.essentialInterior_mono_ae (hV_le_ae V hV))
  have hsdiff_null : μ (⋃₀ 𝒞 \ Wstar) = 0 := by
    refine measure_mono_null (sdiff_subset_sdiff hsUnion_sub Subset.rfl) ?_
    exact (ae_eq_set.1
      (HasClosedBallLebesgueDensity.essentialInterior_ae_eq (h𝒟_meas hWstar_mem))).1
  have hae_sUnion : Wstar =ᵐ[μ] ⋃₀ 𝒞 :=
    ae_eq_set.2 ⟨by simp only [sdiff_eq_empty.2 (h𝒟_sub hWstar_mem), measure_empty], hsdiff_null⟩
  exact (h𝒟_meas hWstar_mem).congr hae_sUnion

/-- Indexed unions of `μ`-density-open sets are `μ`-density-open. -/
theorem isDensityOpen_iUnion {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsDensityOpen μ (f i)) :
    IsDensityOpen μ (⋃ i, f i) := by
  rw [← sUnion_range]
  exact isDensityOpen_sUnion (forall_mem_range.2 hf)

/-- Binary unions of `μ`-density-open sets are `μ`-density-open. -/
theorem IsDensityOpen.union (hU : IsDensityOpen μ U) (hV : IsDensityOpen μ V) :
    IsDensityOpen μ (U ∪ V) := by
  rw [union_eq_iUnion]
  exact isDensityOpen_iUnion (Bool.forall_bool.2 ⟨hV, hU⟩)

end ArbitraryUnion

end DensityOpen

/-! ### The canonical `DensitySpace μ` carrier and its topology -/

section DensitySpaceCarrier

/-- Type synonym for `X` equipped with the Goffman--Neugebauer--Waterman **`μ`-density topology**,
whose open sets are the `μ`-density-open subsets of `X`. -/
@[nolint unusedArguments]
def DensitySpace {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (_μ : Measure X) : Type _ :=
  X

section Equiv

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- `DensitySpace μ` inherits nonemptiness from `X`. -/
instance instNonemptyDensitySpace [Nonempty X] : Nonempty (DensitySpace μ) := ‹Nonempty X›

/-- `DensitySpace μ` inherits a default element from `X`. -/
instance instInhabitedDensitySpace [Inhabited X] : Inhabited (DensitySpace μ) := ‹Inhabited X›

/-- `DensitySpace μ` inherits `Subsingleton` from `X`. -/
instance instSubsingletonDensitySpace [Subsingleton X] : Subsingleton (DensitySpace μ) :=
  ‹Subsingleton X›

/-- `DensitySpace μ` inherits nontriviality from `X`. -/
instance instNontrivialDensitySpace [Nontrivial X] : Nontrivial (DensitySpace μ) :=
  ‹Nontrivial X›

/-- `DensitySpace μ` inherits infiniteness from `X`. -/
instance instInfiniteDensitySpace [Infinite X] : Infinite (DensitySpace μ) := ‹Infinite X›

/-- Canonical equivalence from `X` to `DensitySpace μ`. -/
def toDensitySpace : X ≃ DensitySpace μ := Equiv.refl X

/-- Canonical equivalence from `DensitySpace μ` back to the underlying pseudometric space `X`. -/
def ofDensitySpace : DensitySpace μ ≃ X := Equiv.refl X

/-- The inverse of `toDensitySpace` is `ofDensitySpace`. -/
@[simp] theorem toDensitySpace_symm_eq : (toDensitySpace (μ := μ)).symm = ofDensitySpace := rfl

/-- The inverse of `ofDensitySpace` is `toDensitySpace`. -/
@[simp] theorem ofDensitySpace_symm_eq : (ofDensitySpace (μ := μ)).symm = toDensitySpace := rfl

/-- Applying `ofDensitySpace` after `toDensitySpace` is the identity. -/
@[simp, grind =] theorem ofDensitySpace_toDensitySpace (x : X) :
    ofDensitySpace (toDensitySpace (μ := μ) x) = x := rfl

/-- Applying `toDensitySpace` after `ofDensitySpace` is the identity. -/
@[simp, grind =] theorem toDensitySpace_ofDensitySpace (x : DensitySpace μ) :
    toDensitySpace (ofDensitySpace x) = x := rfl

/-- `toDensitySpace` is injective. -/
theorem toDensitySpace_inj {x y : X} :
    toDensitySpace (μ := μ) x = toDensitySpace y ↔ x = y := Iff.rfl

/-- `ofDensitySpace` is injective. -/
theorem ofDensitySpace_inj {x y : DensitySpace μ} :
    ofDensitySpace x = ofDensitySpace y ↔ x = y := Iff.rfl

/-- Forward image under `toDensitySpace` equals preimage under `ofDensitySpace`. -/
@[simp] theorem image_toDensitySpace (s : Set X) :
    toDensitySpace (μ := μ) '' s = ofDensitySpace ⁻¹' s :=
  (toDensitySpace (μ := μ)).image_eq_preimage_symm s

/-- Preimage under `toDensitySpace` equals forward image under `ofDensitySpace`. -/
@[simp] theorem preimage_toDensitySpace (U : Set (DensitySpace μ)) :
    toDensitySpace (μ := μ) ⁻¹' U = ofDensitySpace '' U :=
  ((ofDensitySpace (μ := μ)).image_eq_preimage_symm U).symm

/-- Pushing forward a preimage under `ofDensitySpace` recovers the original set. -/
theorem image_ofDensitySpace_preimage (s : Set X) :
    ofDensitySpace (μ := μ) '' (ofDensitySpace ⁻¹' s) = s :=
  (ofDensitySpace (μ := μ)).image_preimage s

/-- Pulling back an image under `ofDensitySpace` recovers the original set. -/
theorem preimage_ofDensitySpace_image (U : Set (DensitySpace μ)) :
    ofDensitySpace ⁻¹' (ofDensitySpace (μ := μ) '' U) = U :=
  (ofDensitySpace (μ := μ)).preimage_image U

end Equiv

section Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [HasClosedBallLebesgueDensity μ]

/-- **The Goffman--Neugebauer--Waterman density topology** on `DensitySpace μ`: a subset
`U : Set (DensitySpace μ)` is open if and only if `ofDensitySpace '' U` is `μ`-density-open in `X`.
-/
instance instTopologicalSpaceDensitySpace : TopologicalSpace (DensitySpace μ) where
  IsOpen U := IsDensityOpen μ (ofDensitySpace '' U)
  isOpen_univ := by
    rw [(ofDensitySpace (μ := μ)).image_eq_preimage_symm, preimage_univ]
    exact isDensityOpen_univ
  isOpen_inter U V hU hV := by
    rw [image_inter (ofDensitySpace (μ := μ)).injective]
    exact hU.inter hV
  isOpen_sUnion 𝒞 h𝒞 := by
    rw [image_sUnion]
    refine isDensityOpen_sUnion ?_
    rintro _ ⟨U, hU𝒞, rfl⟩
    exact h𝒞 U hU𝒞

/-- A subset of `DensitySpace μ` is open iff its image under `ofDensitySpace` is `μ`-density-open.
-/
@[simp, grind =] theorem isOpen_densitySpace_iff {U : Set (DensitySpace μ)} :
    IsOpen U ↔ IsDensityOpen μ (ofDensitySpace '' U) := Iff.rfl

/-- Preimage openness under `ofDensitySpace` characterizes `μ`-density-open subsets of `X`. -/
theorem isOpen_ofDensitySpace_preimage_iff {U : Set X} :
    IsOpen (ofDensitySpace (μ := μ) ⁻¹' U) ↔ IsDensityOpen μ U := by
  rw [isOpen_densitySpace_iff, image_ofDensitySpace_preimage]

/-- A subset `F` of `DensitySpace μ` is closed if and only if `ofDensitySpace '' F` is
`μ`-null-measurable and contains its `μ`-essential closure. -/
theorem isClosed_densitySpace_iff {F : Set (DensitySpace μ)} :
    IsClosed F ↔ NullMeasurableSet (ofDensitySpace '' F) μ ∧
      essentialClosure μ (ofDensitySpace '' F) ⊆ ofDensitySpace '' F := by
  rw [← isOpen_compl_iff, isOpen_densitySpace_iff, (ofDensitySpace (μ := μ)).image_compl,
    isDensityOpen_iff, NullMeasurableSet.compl_iff]
  refine and_congr_right fun hF ↦ ?_
  rw [TauCeti.essentialInterior_compl hF, ← compl_essentialClosure, compl_subset_compl]

/-- The forgetful bijection `ofDensitySpace : DensitySpace μ → X` to the underlying pseudometric
space is continuous whenever open sets in `X` are measurable: the `μ`-density topology refines the
metric topology. -/
theorem continuous_ofDensitySpace [OpensMeasurableSpace X] :
    Continuous (ofDensitySpace (μ := μ)) :=
  continuous_def.2 fun _ hU ↦ isOpen_ofDensitySpace_preimage_iff.2 hU.isDensityOpen

/-- If the underlying space `X` is Hausdorff and opens-measurable, `DensitySpace μ` is Hausdorff
(`T2Space`), since `ofDensitySpace` is a continuous bijection onto `X`. -/
instance instT2SpaceDensitySpace [OpensMeasurableSpace X] [T2Space X] :
    T2Space (DensitySpace μ) :=
  T2Space.of_injective_continuous (ofDensitySpace (μ := μ)).injective continuous_ofDensitySpace

end Topology

/-- On `(ℝ, volume)`, the complement `(Set.range ((↑) : ℚ → ℝ))ᶜ` of the rationals is
Lebesgue-density-open. -/
theorem isDensityOpen_compl_rat_real :
    IsDensityOpen (volume : Measure ℝ) (Set.range ((↑) : ℚ → ℝ))ᶜ :=
  isDensityOpen_compl_of_measure_eq_zero ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)

/-- On `(ℝ, volume)`, the nonempty Lebesgue-null singleton `{0}` is not Lebesgue-density-open,
witnessing non-tautology of `MeasureTheory.IsDensityOpen` on the nontrivial carrier `ℝ`. -/
theorem not_isDensityOpen_singleton_real : ¬IsDensityOpen (volume : Measure ℝ) ({0} : Set ℝ) := by
  intro h
  have hpos := h.measure_pos (singleton_nonempty 0)
  simp only [measure_singleton, lt_self_iff_false] at hpos

/-- On `(ℝ, volume)`, the complement of the rationals is open in `DensitySpace volume`. -/
theorem isOpen_densitySpace_compl_rat_real :
    IsOpen (ofDensitySpace (μ := (volume : Measure ℝ)) ⁻¹' (Set.range ((↑) : ℚ → ℝ))ᶜ) :=
  isOpen_ofDensitySpace_preimage_iff.2 isDensityOpen_compl_rat_real

/-- In the standard Euclidean topology on `ℝ`, the complement `(Set.range ((↑) : ℚ → ℝ))ᶜ` of the
rationals is not open, witnessing that the Lebesgue density topology strictly refines the standard
topology on `ℝ`. -/
theorem not_isOpen_compl_rat_real : ¬IsOpen ((Set.range ((↑) : ℚ → ℝ))ᶜ : Set ℝ) := by
  intro hopen
  have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  have hne : ((Set.range ((↑) : ℚ → ℝ))ᶜ : Set ℝ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    have hpos : (0 : ℝ≥0∞) < volume (univ : Set ℝ) :=
      isOpen_univ.measure_pos volume univ_nonempty
    rw [← hemp, hnull] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx_compl, hx_rat⟩ := Rat.denseRange_cast.inter_open_nonempty _ hopen hne
  exact hx_compl hx_rat

/-- The map `toDensitySpace : ℝ → DensitySpace (volume : Measure ℝ)` is not continuous, confirming
strict refinement of the Euclidean topology by the Lebesgue density topology. -/
theorem not_continuous_toDensitySpace_volume_real :
    ¬Continuous (toDensitySpace (μ := (volume : Measure ℝ))) := by
  intro hcont
  have hopen := hcont.isOpen_preimage
    (ofDensitySpace (μ := (volume : Measure ℝ)) ⁻¹' (Set.range ((↑) : ℚ → ℝ))ᶜ)
    isOpen_densitySpace_compl_rat_real
  rw [preimage_toDensitySpace, image_ofDensitySpace_preimage] at hopen
  exact not_isOpen_compl_rat_real hopen

end DensitySpaceCarrier

/-! ### Null sets, meagre sets, Baire property, and compact-iff-finite -/

section NullMeagreCompact

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [HasClosedBallLebesgueDensity μ]

/-- Every `μ`-null subset of `DensitySpace μ` is closed in the `μ`-density topology. -/
theorem isClosed_densitySpace_of_measure_eq_zero {E : Set (DensitySpace μ)}
    (hE : μ (ofDensitySpace '' E) = 0) : IsClosed E := by
  rw [← isOpen_compl_iff, isOpen_densitySpace_iff, (ofDensitySpace (μ := μ)).image_compl]
  exact isDensityOpen_compl_of_measure_eq_zero hE

/-- For every `μ`-null set `N ⊆ X`, `ofDensitySpace ⁻¹' N` is closed in `DensitySpace μ`. -/
theorem isClosed_ofDensitySpace_preimage_of_measure_eq_zero {N : Set X} (hN : μ N = 0) :
    IsClosed (ofDensitySpace (μ := μ) ⁻¹' N) := by
  refine isClosed_densitySpace_of_measure_eq_zero ?_
  rwa [image_ofDensitySpace_preimage]

/-- For every `μ`-null set `N ⊆ X`, `toDensitySpace '' N` is closed in `DensitySpace μ`. -/
theorem isClosed_image_toDensitySpace_of_measure_eq_zero {N : Set X} (hN : μ N = 0) :
    IsClosed (toDensitySpace (μ := μ) '' N) := by
  rw [image_toDensitySpace]; exact isClosed_ofDensitySpace_preimage_of_measure_eq_zero hN

/-- Every subset of a `μ`-null set in `DensitySpace μ` is closed in `DensitySpace μ`. -/
theorem isClosed_subset_of_measure_eq_zero {E F : Set (DensitySpace μ)}
    (hE : μ (ofDensitySpace '' E) = 0) (hFE : F ⊆ E) : IsClosed F :=
  isClosed_densitySpace_of_measure_eq_zero (measure_mono_null (image_mono hFE) hE)

/-- Every `μ`-null subset of `DensitySpace μ` carries the discrete subspace topology. -/
theorem discreteTopology_subtype_densitySpace_of_measure_eq_zero {E : Set (DensitySpace μ)}
    (hE : μ (ofDensitySpace '' E) = 0) : DiscreteTopology E := by
  rw [discreteTopology_iff_forall_isClosed]
  intro S
  have hsub : ((↑) '' S : Set (DensitySpace μ)) ⊆ E := Subtype.coe_image_subset E S
  have hclosed : IsClosed ((↑) '' S : Set (DensitySpace μ)) :=
    isClosed_subset_of_measure_eq_zero hE hsub
  have hpre : ((↑) ⁻¹' ((↑) '' S : Set (DensitySpace μ)) : Set E) = S :=
    Subtype.val_injective.preimage_image S
  rw [← hpre]
  exact hclosed.preimage continuous_subtypeVal

/-- Every `μ`-null subset of `DensitySpace μ` has empty interior in the `μ`-density topology. -/
theorem interior_densitySpace_eq_empty_of_measure_eq_zero {E : Set (DensitySpace μ)}
    (hE : μ (ofDensitySpace '' E) = 0) : interior E = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
  have hopen : IsDensityOpen μ (ofDensitySpace '' interior E) :=
    isOpen_densitySpace_iff.1 isOpen_interior
  have hpos : 0 < μ (ofDensitySpace '' interior E) :=
    hopen.measure_pos ⟨ofDensitySpace x, mem_image_of_mem _ hx⟩
  have hzero : μ (ofDensitySpace '' interior E) = 0 :=
    measure_mono_null (image_mono interior_subset) hE
  exact hpos.ne' hzero

/-- Any `μ`-null set `N ⊆ X` has empty interior preimage `ofDensitySpace ⁻¹' N`. -/
theorem interior_ofDensitySpace_preimage_eq_empty_of_measure_eq_zero {N : Set X} (hN : μ N = 0) :
    interior (ofDensitySpace (μ := μ) ⁻¹' N) = ∅ := by
  refine interior_densitySpace_eq_empty_of_measure_eq_zero ?_
  rwa [image_ofDensitySpace_preimage]

/-- For every `μ`-null set `N ⊆ X`, `toDensitySpace '' N` has empty interior in `DensitySpace μ`. -/
theorem interior_image_toDensitySpace_eq_empty_of_measure_eq_zero {N : Set X} (hN : μ N = 0) :
    interior (toDensitySpace (μ := μ) '' N) = ∅ := by
  rw [image_toDensitySpace]
  exact interior_ofDensitySpace_preimage_eq_empty_of_measure_eq_zero hN

/-- **Nowhere-dense sets in `DensitySpace μ` coincide with `μ`-null sets.** For an arbitrary subset
`E` of `DensitySpace μ`, `E` is nowhere dense in `DensitySpace μ` if and only if
`μ (ofDensitySpace '' E) = 0`. -/
theorem isNowhereDense_densitySpace_iff_measure_eq_zero {E : Set (DensitySpace μ)} :
    IsNowhereDense E ↔ μ (ofDensitySpace '' E) = 0 := by
  refine ⟨fun hnd ↦ ?_, fun h0 ↦ ?_⟩
  · let F : Set (DensitySpace μ) := closure E
    have hF_meas : NullMeasurableSet (ofDensitySpace '' F) μ :=
      (isClosed_densitySpace_iff.1 isClosed_closure).1
    let VX : Set X := ofDensitySpace '' F ∩ TauCeti.essentialInterior μ (ofDensitySpace '' F)
    have hVX_open : IsDensityOpen μ VX := isDensityOpen_inter_essentialInterior hF_meas
    have hVX_ae : VX =ᵐ[μ] ofDensitySpace '' F := inter_essentialInterior_ae_eq hF_meas
    let V : Set (DensitySpace μ) := ofDensitySpace ⁻¹' VX
    have hV_open : IsOpen V := isOpen_ofDensitySpace_preimage_iff.2 hVX_open
    have hV_sub : V ⊆ closure E := by
      intro y hy
      have hyF : ofDensitySpace y ∈ ofDensitySpace '' F := hy.1
      rwa [(ofDensitySpace (μ := μ)).injective.mem_set_image] at hyF
    have hV_empty : V = ∅ := eq_empty_of_subset (interior_maximal hV_sub hV_open) hnd
    have hVX_empty : VX = ∅ := by
      simpa only [V, image_ofDensitySpace_preimage, image_empty] using
        congrArg (image (ofDensitySpace (μ := μ))) hV_empty
    have hF_zero : μ (ofDensitySpace '' F) = 0 := by
      rw [← measure_congr hVX_ae, hVX_empty, measure_empty]
    exact measure_mono_null (image_mono subset_closure) hF_zero
  · rw [IsNowhereDense, (isClosed_densitySpace_of_measure_eq_zero h0).closure_eq]
    exact interior_densitySpace_eq_empty_of_measure_eq_zero h0

/-- **Meagre sets in `DensitySpace μ` coincide with `μ`-null sets.** For an arbitrary subset `E` of
`DensitySpace μ`, `E` is meagre in `DensitySpace μ` if and only if `μ (ofDensitySpace '' E) = 0`. -/
theorem isMeagre_densitySpace_iff_measure_eq_zero {E : Set (DensitySpace μ)} :
    IsMeagre E ↔ μ (ofDensitySpace '' E) = 0 := by
  refine ⟨fun hm ↦ ?_, fun h0 ↦ (isNowhereDense_densitySpace_iff_measure_eq_zero.2 h0).isMeagre⟩
  obtain ⟨S, hS_nd, hS_cnt, hES⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hm
  have hsub : ofDensitySpace '' E ⊆ ⋃ t ∈ S, ofDensitySpace '' t := by
    refine (image_mono hES).trans ?_
    rw [image_sUnion, sUnion_image]
  have hnull_union : μ (⋃ t ∈ S, ofDensitySpace '' t) = 0 :=
    (measure_biUnion_null_iff hS_cnt).2 fun t ht ↦
      isNowhereDense_densitySpace_iff_measure_eq_zero.1 (hS_nd t ht)
  exact measure_mono_null hsub hnull_union

/-- Every meagre subset of `DensitySpace μ` is already nowhere dense (and closed). -/
theorem isNowhereDense_densitySpace_iff_isMeagre {E : Set (DensitySpace μ)} :
    IsNowhereDense E ↔ IsMeagre E :=
  isNowhereDense_densitySpace_iff_measure_eq_zero.trans
    isMeagre_densitySpace_iff_measure_eq_zero.symm

/-- A subset of `DensitySpace μ` is residual (comeagre) if and only if its complement is `μ`-null.
-/
theorem mem_residual_densitySpace_iff_measure_compl_eq_zero {E : Set (DensitySpace μ)} :
    E ∈ residual (DensitySpace μ) ↔ μ (ofDensitySpace '' Eᶜ) = 0 := by
  have hiff : E ∈ residual (DensitySpace μ) ↔ IsMeagre Eᶜ := by
    rw [IsMeagre, compl_compl]
  exact hiff.trans isMeagre_densitySpace_iff_measure_eq_zero

/-- **`DensitySpace μ` is a Baire space**: every countable intersection of dense open subsets has a
`μ`-null complement and therefore has empty complement interior. -/
instance instBaireSpaceDensitySpace : BaireSpace (DensitySpace μ) where
  baire_property f ho hd := by
    rw [← interior_compl_eq_empty_iff_dense, compl_iInter]
    have hnull_n : ∀ n, μ (ofDensitySpace '' (f n)ᶜ) = 0 := fun n ↦
      isNowhereDense_densitySpace_iff_measure_eq_zero.1
        (isClosed_compl_and_isNowhereDense_compl.2 ⟨ho n, hd n⟩).2
    have hnull_union : μ (ofDensitySpace '' (⋃ n, (f n)ᶜ)) = 0 := by
      rw [image_iUnion]
      exact measure_iUnion_null hnull_n
    exact interior_densitySpace_eq_empty_of_measure_eq_zero hnull_union

section NullSingleton

variable [NullSingletonClass μ]

/-- When `μ` vanishes on singletons, every singleton in `DensitySpace μ` is `μ`-null and hence
closed, making `DensitySpace μ` a `T1Space` even without Hausdorffness of `X`. -/
instance instT1SpaceDensitySpace : T1Space (DensitySpace μ) where
  t1 x := by
    refine isClosed_densitySpace_of_measure_eq_zero ?_
    rw [image_singleton]
    exact measure_singleton (ofDensitySpace x)

/-- **Compact subsets of `DensitySpace μ` are precisely the finite subsets** whenever `μ` vanishes
on singletons (`[NullSingletonClass μ]`): any infinite subset contains a countably infinite subset,
which is `μ`-null and hence closed and discrete in `DensitySpace μ`. -/
theorem isCompact_densitySpace_iff_finite {K : Set (DensitySpace μ)} :
    IsCompact K ↔ K.Finite := by
  refine ⟨fun hK ↦ ?_, fun hfin ↦ hfin.isCompact⟩
  by_contra hinf_not
  have hK_inf : K.Infinite := hinf_not
  have : Infinite K := infinite_coe_iff.2 hK_inf
  let g : ℕ ↪ K := Infinite.natEmbedding K
  let C : Set (DensitySpace μ) := range (Subtype.val ∘ g)
  have hCK : C ⊆ K := by
    rintro _ ⟨n, rfl⟩
    exact (g n).property
  have hC_cnt : C.Countable := countable_range _
  have hC_inf : C.Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp g.injective)
  have hC_null : μ (ofDensitySpace '' C) = 0 := (hC_cnt.image _).measure_zero μ
  have hC_closed : IsClosed C := isClosed_densitySpace_of_measure_eq_zero hC_null
  have hC_compact : IsCompact C := hK.of_isClosed_subset hC_closed hCK
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC_compact
  have : DiscreteTopology C := discreteTopology_subtype_densitySpace_of_measure_eq_zero hC_null
  have hC_univ_fin : (univ : Set C).Finite := isCompact_iff_finite.1 isCompact_univ
  have : Finite C := finite_univ_iff.1 hC_univ_fin
  exact hC_inf (toFinite C)

end NullSingleton

/-- Although `[0, 1]` is compact in the standard topology on `ℝ`, its preimage in
`DensitySpace (volume : Measure ℝ)` is not compact because `[0, 1]` is infinite. -/
theorem not_isCompact_densitySpace_Icc_real :
    ¬IsCompact (ofDensitySpace (μ := (volume : Measure ℝ)) ⁻¹' Icc (0 : ℝ) 1) := by
  rw [isCompact_densitySpace_iff_finite]
  intro hfin
  have himg : (Icc (0 : ℝ) 1).Finite := by
    simpa only [image_ofDensitySpace_preimage] using hfin.image (ofDensitySpace (μ := volume))
  exact ((Ioo_infinite zero_lt_one).mono Ioo_subset_Icc_self) himg

end NullMeagreCompact

end MeasureTheory
