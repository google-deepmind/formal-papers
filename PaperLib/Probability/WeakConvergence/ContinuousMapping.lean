module

public import PaperLib.Probability.FunctionalLimit.ContinuousMapping

/-!
# Mann–Wald Continuous Mapping in Probability

This module develops the Mann–Wald continuous mapping theorem for probability measures and random
elements at almost-everywhere continuity points under standard Lean axioms:

1. **Almost-everywhere continuous mapping**: probability-one continuity-set transfer
   (`MeasureTheory.ae_continuousAt_of_measureReal_eq_one`) and almost-sure continuous mapping
   (`MeasureTheory.ae_tendsto_comp_of_ae_continuousAt`,
   `MeasureTheory.ae_tendsto_comp_of_measureReal_eq_one`).
2. **Convergence in measure and in distribution**: Mann–Wald continuous mapping for
   `MeasureTheory.TendstoInMeasure` (`MeasureTheory.TendstoInMeasure.comp_of_ae_continuousAt'`,
   `MeasureTheory.TendstoInMeasure.comp_of_ae_continuousAt`,
   `MeasureTheory.TendstoInMeasure.comp_of_measureReal_eq_one`) and for
   `MeasureTheory.TendstoInDistribution`
   (`MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt_limit`,
   `MeasureTheory.TendstoInDistribution.comp_of_measureReal_eq_one`).
3. **Sharpness witness**: a Borel-measurable threshold indicator refuting continuous mapping at a
   point-mass discontinuity (`ProbabilityTheory.not_tendstoInDistribution_indicator_Ioi_of_dirac`).

## Main declarations

* `MeasureTheory.ae_continuousAt_of_measureReal_eq_one`,
  `MeasureTheory.ae_tendsto_comp_of_ae_continuousAt`,
  `MeasureTheory.ae_tendsto_comp_of_measureReal_eq_one`: probability-one continuity transfer and
  almost-everywhere Mann–Wald continuous mapping.
* `MeasureTheory.TendstoInMeasure.comp_of_ae_continuousAt'`,
  `MeasureTheory.TendstoInMeasure.comp_of_ae_continuousAt`,
  `MeasureTheory.TendstoInMeasure.comp_of_measureReal_eq_one`: Mann–Wald continuous mapping for
  `MeasureTheory.TendstoInMeasure`.
* `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt_limit`,
  `MeasureTheory.TendstoInDistribution.comp_of_measureReal_eq_one`: Mann–Wald continuous mapping
  for `MeasureTheory.TendstoInDistribution` from sample-space almost-everywhere continuity.
* `ProbabilityTheory.not_tendstoInDistribution_indicator_Ioi_of_dirac`: hypothesis sharpness
  witness.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Mann–Wald continuous mapping for a.e., in-measure, and distributional limits -/

namespace MeasureTheory

/-- If an a.e.-measurable random element `X₀ : Ω → E` falls with real probability `1` into a set
`C : Set E` (not necessarily assumed measurable) at every point of which `g : E → F` into a
pseudometrizable space `F` is continuous, then `g` is continuous at `X₀ ω` for `μ`-almost every
`ω`. -/
theorem ae_continuousAt_of_measureReal_eq_one {Ω E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [PseudoMetrizableSpace F]
    {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ μ) {g : E → F} {C : Set E}
    (hprob : μ.real {ω | X₀ ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    ∀ᵐ ω ∂μ, ContinuousAt g (X₀ ω) := by
  let _ : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  have hsub : {ω | X₀ ω ∈ C} ⊆ X₀ ⁻¹' {x | ContinuousAt g x} := fun ω hω ↦ hgC (X₀ ω) hω
  have hnm : NullMeasurableSet (X₀ ⁻¹' {x | ContinuousAt g x}) μ :=
    hX₀.nullMeasurable (measurableSet_of_continuousAt g)
  have hle1 : μ.real (X₀ ⁻¹' {x | ContinuousAt g x}) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq (by simp)
  have hreal : μ.real (X₀ ⁻¹' {x | ContinuousAt g x}) = 1 :=
    le_antisymm hle1 (hprob ▸ measureReal_mono hsub)
  have hmeas_eq : μ (X₀ ⁻¹' {x | ContinuousAt g x}) = 1 := by
    rw [← ENNReal.ofReal_one, ← hreal, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [ae_iff]
  change μ (X₀ ⁻¹' {x | ContinuousAt g x})ᶜ = 0
  rw [measure_compl₀ hnm (measure_ne_top μ _), measure_univ, hmeas_eq, tsub_self]

/-- **Mann–Wald continuous mapping theorem** for almost-everywhere convergence: if `X i ω → X₀ ω`
for `μ`-almost every `ω` along `l` and `g` is continuous at `X₀ ω` for `μ`-almost every `ω`, then
`g (X i ω) → g (X₀ ω)` for `μ`-almost every `ω` along `l`. -/
theorem ae_tendsto_comp_of_ae_continuousAt {Ω ι E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [TopologicalSpace E] [TopologicalSpace F] {l : Filter ι}
    {X : ι → Ω → E} {X₀ : Ω → E} {g : E → F}
    (hX : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (X₀ ω)))
    (hg : ∀ᵐ ω ∂μ, ContinuousAt g (X₀ ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (X i ω)) l (𝓝 (g (X₀ ω))) := by
  filter_upwards [hX, hg] with ω hXω hgω using hgω.tendsto.comp hXω

/-- Continuity-locus wrapper for `MeasureTheory.ae_tendsto_comp_of_ae_continuousAt` when `X₀`
belongs with probability `1` to a set `C` of continuity points of `g`. -/
theorem ae_tendsto_comp_of_measureReal_eq_one {Ω ι E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [PseudoMetrizableSpace F] {l : Filter ι}
    {X : ι → Ω → E} {X₀ : Ω → E} (hX₀ : AEMeasurable X₀ μ) {g : E → F} {C : Set E}
    (hX : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (X₀ ω)))
    (hprob : μ.real {ω | X₀ ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (X i ω)) l (𝓝 (g (X₀ ω))) :=
  ae_tendsto_comp_of_ae_continuousAt hX (ae_continuousAt_of_measureReal_eq_one hX₀ hprob hgC)

/-- **Mann–Wald continuous mapping theorem** for `MeasureTheory.TendstoInMeasure` on a finite
measure space along a countably generated filter `l`, assuming `AEStronglyMeasurable` composites
`ω ↦ g (X i ω)` and `μ`-almost-everywhere continuity of `g` at `X₀`. -/
theorem TendstoInMeasure.comp_of_ae_continuousAt' {Ω ι E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → E} {X₀ : Ω → E} {g : E → F}
    (h : TendstoInMeasure μ X l X₀)
    (hgX : ∀ i, AEStronglyMeasurable (fun ω ↦ g (X i ω)) μ)
    (hg : ∀ᵐ ω ∂μ, ContinuousAt g (X₀ ω)) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (X₀ ω)) := by
  intro ε hε
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hXu : TendstoInMeasure μ (fun n ↦ X (u n)) atTop X₀ := fun δ hδ ↦ (h δ hδ).comp hu
  have hgu : TendstoInMeasure μ (fun n ω ↦ g (X (u n) ω)) atTop (fun ω ↦ g (X₀ ω)) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ hgX (u n))]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (hXu.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ns', hns', ae_tendsto_comp_of_ae_continuousAt hae hg⟩
  exact hgu ε hε

/-- **Mann–Wald continuous mapping theorem** for `MeasureTheory.TendstoInMeasure` along a countably
generated filter `l`: if `X` converges in `μ`-measure to `X₀` on a finite measure space, each
`X i` is a.e.-measurable, `g : E → F` into a second-countable pseudometric space is measurable,
and `g` is continuous at `X₀ ω` for `μ`-almost every `ω`, then `g ∘ X i` converges in `μ`-measure
to `g ∘ X₀`. -/
theorem TendstoInMeasure.comp_of_ae_continuousAt {Ω ι E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [PseudoEMetricSpace E] [MeasurableSpace E]
    [PseudoEMetricSpace F] [SecondCountableTopology F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {X₀ : Ω → E} {g : E → F} (h : TendstoInMeasure μ X l X₀)
    (hX : ∀ i, AEMeasurable (X i) μ) (hg_meas : Measurable g)
    (hg : ∀ᵐ ω ∂μ, ContinuousAt g (X₀ ω)) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (X₀ ω)) :=
  h.comp_of_ae_continuousAt' (fun i ↦ (hg_meas.comp_aemeasurable (hX i)).aestronglyMeasurable) hg

/-- Continuity-locus wrapper for `MeasureTheory.TendstoInMeasure.comp_of_ae_continuousAt` when
`X₀` belongs with probability `1` to a set `C : Set E` of continuity points of `g`. -/
theorem TendstoInMeasure.comp_of_measureReal_eq_one {Ω ι E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [PseudoEMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoEMetricSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {X₀ : Ω → E} {g : E → F} {C : Set E}
    (h : TendstoInMeasure μ X l X₀) (hX : ∀ i, AEMeasurable (X i) μ)
    (hX₀ : AEMeasurable X₀ μ) (hg_meas : Measurable g)
    (hprob : μ.real {ω | X₀ ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (X₀ ω)) :=
  h.comp_of_ae_continuousAt hX hg_meas (ae_continuousAt_of_measureReal_eq_one hX₀ hprob hgC)

/-- **Mann–Wald continuous mapping theorem** for `MeasureTheory.TendstoInDistribution` stated
directly from sample-space almost-everywhere continuity `∀ᵐ ω ∂μ', ContinuousAt g (Z ω)` without
requiring metrizability of the target space `F`. -/
theorem TendstoInDistribution.comp_of_ae_continuousAt_limit {ι E F Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter ι} [l.IsCountablyGenerated] {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F}
    (h : TendstoInDistribution X l Z μ μ') (hg : Measurable g)
    (hcont : ∀ᵐ ω ∂μ', ContinuousAt g (Z ω)) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) μ μ' where
  forall_aemeasurable i := hg.comp_aemeasurable (h.forall_aemeasurable i)
  aemeasurable_limit := hg.comp_aemeasurable h.aemeasurable_limit
  tendsto := by
    refine tendsto_of_forall_isClosed_limsup_le' fun K hK ↦ ?_
    let B : Set E := closure (g ⁻¹' K) \ g ⁻¹' K
    have hB_meas : MeasurableSet B := isClosed_closure.measurableSet.diff (hg hK.measurableSet)
    have hB_sub : Z ⁻¹' B ⊆ {ω | ¬ ContinuousAt g (Z ω)} := fun ω hω hcontω ↦
      (closure_preimage_subset_preimage_union_compl_continuousAt (g := g) hK hω.1).elim
        hω.2 (fun hdisc ↦ hdisc hcontω)
    have hB_null : (μ'.map Z) B = 0 := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hB_meas]
      exact measure_mono_null hB_sub (ae_iff.mp hcont)
    have hcl_sub : closure (g ⁻¹' K) ⊆ g ⁻¹' K ∪ B := by
      intro x hx
      by_cases hxK : x ∈ g ⁻¹' K
      · exact Or.inl hxK
      · exact Or.inr ⟨hx, hxK⟩
    have hmap_i (i : ι) :
        ((⟨(μ i).map (fun ω ↦ g (X i ω)), inferInstance⟩ : ProbabilityMeasure F) : Measure F) K =
          ((⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure E) : Measure E) (g ⁻¹' K) := by
      change ((μ i).map (g ∘ X i)) K = ((μ i).map (X i)) (g ⁻¹' K)
      rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable (h.forall_aemeasurable i))
        hK.measurableSet,
        Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) (hg hK.measurableSet),
        preimage_comp]
    have hmap_lim :
        ((⟨μ'.map (fun ω ↦ g (Z ω)), inferInstance⟩ : ProbabilityMeasure F) : Measure F) K =
          (μ'.map Z) (g ⁻¹' K) := by
      change (μ'.map (g ∘ Z)) K = (μ'.map Z) (g ⁻¹' K)
      rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable h.aemeasurable_limit)
        hK.measurableSet,
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit (hg hK.measurableSet),
        preimage_comp]
    calc
      l.limsup (fun i ↦ ((⟨(μ i).map (fun ω ↦ g (X i ω)), inferInstance⟩ :
          ProbabilityMeasure F) : Measure F) K)
          = l.limsup (fun i ↦ ((⟨(μ i).map (X i), inferInstance⟩ :
              ProbabilityMeasure E) : Measure E) (g ⁻¹' K)) := by simp_rw [hmap_i]
      _ ≤ l.limsup (fun i ↦ ((⟨(μ i).map (X i), inferInstance⟩ :
            ProbabilityMeasure E) : Measure E) (closure (g ⁻¹' K))) :=
          limsup_le_limsup (.of_forall fun _ ↦ measure_mono subset_closure)
      _ ≤ ((⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure E) : Measure E)
            (closure (g ⁻¹' K)) :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto isClosed_closure
      _ ≤ (μ'.map Z) (g ⁻¹' K) + (μ'.map Z) B :=
          (measure_mono hcl_sub).trans (measure_union_le _ _)
      _ = ((⟨μ'.map (fun ω ↦ g (Z ω)), inferInstance⟩ : ProbabilityMeasure F) : Measure F) K := by
          rw [hB_null, add_zero, hmap_lim]

/-- Continuity-locus wrapper for `MeasureTheory.TendstoInDistribution.comp_of_ae_continuousAt_limit`
when `Z` belongs with probability `1` to a set `C : Set E` of continuity points of `g`. -/
theorem TendstoInDistribution.comp_of_measureReal_eq_one {ι E F Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] [TopologicalSpace F] [PseudoMetrizableSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {g : E → F} {C : Set E}
    (h : TendstoInDistribution X l Z μ μ') (hg : Measurable g)
    (hprob : μ'.real {ω | Z ω ∈ C} = 1) (hgC : ∀ x ∈ C, ContinuousAt g x) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) μ μ' :=
  h.comp_of_ae_continuousAt_limit hg
    (ae_continuousAt_of_measureReal_eq_one h.aemeasurable_limit hprob hgC)

end MeasureTheory

/-! ### Sharpness of continuity-point hypothesis -/

namespace ProbabilityTheory

/-- **Sharpness of the almost-everywhere continuity hypothesis in the Mann–Wald continuous mapping
theorem**: on `(ℝ, Measure.dirac 0)`, the constant sequence `X n ω = 1 / (n + 1)` converges
everywhere (hence almost surely, in measure, and in distribution) to `X₀ ω = 0`, and the upper
threshold indicator `g = Set.indicator (Set.Ioi 0) 1` is Borel measurable and continuous on
`{0}ᶜ`, yet `g ∘ X n` fails to converge to `g ∘ X₀` almost surely, in measure, or in
distribution. -/
theorem not_tendstoInDistribution_indicator_Ioi_of_dirac :
    let P : Measure ℝ := Measure.dirac 0
    let X : ℕ → ℝ → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
    let X₀ : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) 1
    Measurable g ∧ (∀ x ≠ (0 : ℝ), ContinuousAt g x) ∧
      (∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω))) ∧
      TendstoInMeasure P X atTop X₀ ∧
      TendstoInDistribution X atTop X₀ (fun _ ↦ P) P ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun n ↦ g (X n ω)) atTop (𝓝 (g (X₀ ω)))) ∧
      ¬ TendstoInMeasure P (fun n ω ↦ g (X n ω)) atTop (fun ω ↦ g (X₀ ω)) ∧
      ¬ TendstoInDistribution (fun n ω ↦ g (X n ω)) atTop (fun ω ↦ g (X₀ ω)) (fun _ ↦ P) P := by
  intro P X X₀ g
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hg_cont : ∀ x ≠ (0 : ℝ), ContinuousAt g x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        simp [g, not_lt.mpr hy.le]
      exact continuousAt_const.congr hev.symm
    · have hev : g =ᶠ[𝓝 x] 1 := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        simp [g, hy]
      exact continuousAt_const.congr hev.symm
  have hX_lim : ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X₀ ω)) :=
    fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat
  have hX_meas_lim : TendstoInMeasure P X atTop X₀ :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall hX_lim)
  have hX_dist : TendstoInDistribution X atTop X₀ (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const) aemeasurable_const
      (Eventually.of_forall hX_lim)
  have hgX (n : ℕ) (ω : ℝ) : g (X n ω) = 1 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Set.indicator_of_mem hpos 1
  have hgX₀ (ω : ℝ) : g (X₀ ω) = 0 := by simp [g, X₀]
  have hnot_ae : ¬ (∀ᵐ ω ∂P, Tendsto (fun n ↦ g (X n ω)) atTop (𝓝 (g (X₀ ω)))) := by
    intro hae
    have h0_mem : (0 : ℝ) ∈ {ω : ℝ | ¬ Tendsto (fun n ↦ g (X n ω)) atTop (𝓝 (g (X₀ ω)))} := by
      simp only [mem_ofPred_eq, hgX, hgX₀]
      intro hlim
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
    have h1 : (1 : ℝ≥0∞) ≤ P {ω : ℝ | ¬ Tendsto (fun n ↦ g (X n ω)) atTop (𝓝 (g (X₀ ω)))} := by
      have h0 : P {0} = 1 := by simp [P]
      rw [← h0]
      exact measure_mono (singleton_subset_iff.mpr h0_mem)
    rw [ae_iff.mp hae] at h1
    exact zero_lt_one.not_ge h1
  have hnot_dist :
      ¬ TendstoInDistribution (fun n ω ↦ g (X n ω)) atTop (fun ω ↦ g (X₀ ω)) (fun _ ↦ P) P := by
    intro hd
    have h1 : TendstoInDistribution (fun n ω ↦ g (X n ω)) atTop (fun _ : ℝ ↦ (1 : ℝ))
        (fun _ ↦ P) P := by
      simp_rw [hgX]
      exact tendstoInDistribution_const aemeasurable_const
    have heq : P.map (fun ω ↦ g (X₀ ω)) = P.map (fun _ : ℝ ↦ (1 : ℝ)) :=
      tendstoInDistribution_unique _ hd h1
    simp_rw [hgX₀] at heq
    have hdirac : (Measure.dirac (0 : ℝ) : Measure ℝ) {1} =
        (Measure.dirac (1 : ℝ) : Measure ℝ) {1} := by
      have hm0 : P.map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac 0 := by simp [P]
      have hm1 : P.map (fun _ : ℝ ↦ (1 : ℝ)) = Measure.dirac 1 := by simp [P]
      rw [← hm0, ← hm1, heq]
    simp at hdirac
  have hnot_inmeas :
      ¬ TendstoInMeasure P (fun n ω ↦ g (X n ω)) atTop (fun ω ↦ g (X₀ ω)) := by
    intro hm
    exact hnot_dist
      (hm.tendstoInDistribution fun _ ↦ hg_meas.comp_aemeasurable aemeasurable_const)
  exact ⟨hg_meas, hg_cont, hX_lim, hX_meas_lim, hX_dist, hnot_ae, hnot_inmeas, hnot_dist⟩

end ProbabilityTheory
