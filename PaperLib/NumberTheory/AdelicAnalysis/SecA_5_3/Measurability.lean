module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Polishness, Analytic Product Sets, Measurability, and Functional API

This module establishes the descriptive-set-theoretic and measure-theoretic regularity properties
needed for maximal operators associated with D-sequences on locally compact groups, together with
the pointwise algebraic, monotonicity, `L^∞`, and Bochner-integral API for `dSeqSupMaximal` and
`dSeqMaximal`.

## Main declarations

- `MeasureTheory.polishSpace_of_locallyCompact_secondCountable_group`: every second-countable
  locally compact Hausdorff topological group is a Polish space.
- `MeasureTheory.analyticSet_mul_of_measurableSet` and
  `MeasureTheory.nullMeasurableSet_mul_of_measurableSet`: on a second-countable locally compact
  Hausdorff group, the pointwise product `A * B` of two Borel sets is analytic and therefore
  universally measurable (null-measurable for every s-finite Borel measure).
- `MeasureTheory.measurable_dSeqSupMaximalMeasure`,
  `MeasureTheory.measurable_dSeqTailMaximalMeasure`,
  `MeasureTheory.measurable_dSeqMaximalMeasure`: Borel measurability of the maximal operators of
  an s-finite measure along a Borel D-sequence.
- `MeasureTheory.lowerSemicontinuous_dSeqSupMaximalMeasure`: lower semicontinuity of the
  supremum maximal operator of a regular measure along an open D-sequence.
- `MeasureTheory.measurable_dSeqSupMaximal`, `MeasureTheory.measurable_dSeqTailMaximal`,
  `MeasureTheory.measurable_dSeqMaximal`: Borel measurability of the function maximal operators
  for any function whose extended norm is `AEMeasurable`.
- Order, a.e.-congruence, subadditivity, scaling, `L^∞` bound, truncation, and Bochner-integral
  identities for `dSeqSupMaximal` and `dSeqMaximal`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology Uniformity

namespace MeasureTheory

/-! ### Polish structure and universal measurability of Borel products -/

section PolishAndAnalytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every second-countable locally compact Hausdorff topological group is a Polish space:
its right uniformity is complete (by local compactness) and countably generated (by first
countability), hence completely metrizable. -/
theorem polishSpace_of_locallyCompact_secondCountable_group
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    PolishSpace G := by
  let u : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hright : @IsRightUniformGroup G u _ :=
    @IsRightUniformGroup.mk G u _ inferInstance rfl
  have hcomp : @CompleteSpace G u :=
    @IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G _ u hright _
  have hcg : (@uniformity G u).IsCountablyGenerated := by
    have h𝓤 : @uniformity G u = Filter.comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 (1 : G)) := rfl
    rw [h𝓤]
    exact Filter.comap.isCountablyGenerated _ _
  have hcm : IsCompletelyMetrizableSpace G :=
    @IsCompletelyMetrizableSpace.of_completeSpace_metrizable G u hcomp hcg _
  exact @PolishSpace.mk G _ inferInstance hcm

/-- On a second-countable locally compact Hausdorff group, the pointwise product `A * B` of two
Borel measurable sets is an analytic set. -/
theorem analyticSet_mul_of_measurableSet
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    AnalyticSet (A * B) := by
  have _ : PolishSpace G := polishSpace_of_locallyCompact_secondCountable_group
  have hA' : AnalyticSet A := hA.analyticSet
  have hB' : AnalyticSet B := hB.analyticSet
  simpa only [Set.image2_mul] using
    (AnalyticSet.image2 (f := fun x y : G ↦ x * y) continuous_mul hA' hB')

/-- On a second-countable locally compact Hausdorff group, the pointwise product `A * B` of two
Borel measurable sets is null-measurable for every s-finite Borel measure `ν`. -/
theorem nullMeasurableSet_mul_of_measurableSet
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [SFinite ν]
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    NullMeasurableSet (A * B) ν :=
  (analyticSet_mul_of_measurableSet hA hB).nullMeasurableSet ν

end PolishAndAnalytic

/-! ### Measurability and lower semicontinuity of maximal operators -/

section MeasureMaximalMeasurability

variable {G : Type*} [Group G] [MeasurableSpace G]

private lemma measurable_measure_smul_set [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [SFinite ν] {S : Set G} (hS : MeasurableSet S) :
    Measurable (fun x : G ↦ ν (x • S)) := by
  have hmem : MeasurableSet {p : G × G | p.1⁻¹ * p.2 ∈ S} :=
    (measurable_fst.inv.mul measurable_snd) hS
  have hmeas : Measurable (fun p : G × G ↦
      {p : G × G | p.1⁻¹ * p.2 ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hmem
  have hfun : (fun x : G ↦ ν (x • S)) =
      fun x : G ↦ ∫⁻ y, {p : G × G | p.1⁻¹ * p.2 ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν := by
    ext x
    have hpre : x • S = {y : G | x⁻¹ * y ∈ S} := by
      ext y
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    have hxmeas : MeasurableSet (x • S) := by
      rw [hpre]
      exact (measurable_const_mul x⁻¹) hS
    rw [← setLIntegral_one (x • S), ← lintegral_indicator hxmeas]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ x • S
    · have hy' : x⁻¹ * y ∈ S := by rwa [hpre] at hy
      simp [Set.indicator_of_mem hy, hy']
    · have hy' : x⁻¹ * y ∉ S := by rwa [hpre] at hy
      simp [Set.indicator_of_notMem hy, hy']
  rw [hfun]
  exact hmeas.lintegral_prod_right'

/-- The supremum maximal function of an s-finite measure along a Borel D-sequence is measurable. -/
theorem measurable_dSeqSupMaximalMeasure [MeasurableMul₂ G] [MeasurableInv G]
    (μ ν : Measure G) [SFinite ν] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k)) :
    Measurable (dSeqSupMaximalMeasure μ ν U) := by
  have heq : dSeqSupMaximalMeasure μ ν U = fun x ↦ ⨆ k : ℕ, ν (x • U k) / μ (U k) := by
    ext x
    exact dSeqSupMaximalMeasure_def μ ν U x
  rw [heq]
  exact Measurable.iSup fun k ↦ (measurable_measure_smul_set ν (hU k)).div_const (μ (U k))

/-- The tail supremum maximal function of an s-finite measure along a Borel D-sequence is
measurable. -/
theorem measurable_dSeqTailMaximalMeasure [MeasurableMul₂ G] [MeasurableInv G]
    (μ ν : Measure G) [SFinite ν] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k)) (m : ℕ) :
    Measurable (dSeqTailMaximalMeasure μ ν U m) := by
  have heq : dSeqTailMaximalMeasure μ ν U m =
      dSeqSupMaximalMeasure μ ν (fun k ↦ U (k + m)) := by
    ext x
    exact dSeqTailMaximalMeasure_eq_shift μ ν U m x
  rw [heq]
  exact measurable_dSeqSupMaximalMeasure μ ν fun k ↦ hU (k + m)

/-- The `limsup` maximal function of an s-finite measure along a Borel D-sequence is measurable. -/
theorem measurable_dSeqMaximalMeasure [MeasurableMul₂ G] [MeasurableInv G]
    (μ ν : Measure G) [SFinite ν] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k)) :
    Measurable (dSeqMaximalMeasure μ ν U) := by
  have heq : dSeqMaximalMeasure μ ν U = fun x ↦ ⨅ m : ℕ, dSeqTailMaximalMeasure μ ν U m x := by
    ext x
    exact dSeqMaximalMeasure_eq_iInf_tail μ ν U x
  rw [heq]
  exact Measurable.iInf fun m ↦ measurable_dSeqTailMaximalMeasure μ ν hU m

/-- For a Borel set `B` and a Borel sequence `{U_k}`, the superlevel product
`(B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) * U m` is universally measurable on a
second-countable locally compact Hausdorff group. -/
theorem nullMeasurableSet_inter_lt_dSeqSupMaximalMeasure_mul
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [BorelSpace G]
    (μ ν : Measure G) [SFinite ν] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k))
    {B : Set G} (hB : MeasurableSet B) (α : ℝ≥0∞) (m : ℕ) :
    NullMeasurableSet ((B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) * U m) ν := by
  have hlev : MeasurableSet {x | α < dSeqSupMaximalMeasure μ ν U x} :=
    measurableSet_lt measurable_const (measurable_dSeqSupMaximalMeasure μ ν hU)
  exact nullMeasurableSet_mul_of_measurableSet ν (hB.inter hlev) (hU m)

/-- For a Borel set `B` and a Borel sequence `{U_k}`, the superlevel product
`(B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U m` is universally measurable on a
second-countable locally compact Hausdorff group. -/
theorem nullMeasurableSet_inter_lt_dSeqMaximalMeasure_mul
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [BorelSpace G]
    (μ ν : Measure G) [SFinite ν] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k))
    {B : Set G} (hB : MeasurableSet B) (α : ℝ≥0∞) (m : ℕ) :
    NullMeasurableSet ((B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U m) ν := by
  have hlev : MeasurableSet {x | α < dSeqMaximalMeasure μ ν U x} :=
    measurableSet_lt measurable_const (measurable_dSeqMaximalMeasure μ ν hU)
  exact nullMeasurableSet_mul_of_measurableSet ν (hB.inter hlev) (hU m)

private lemma lowerSemicontinuous_measure_smul_isOpen
    [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
    (ν : Measure G) [ν.InnerRegular] {S : Set G} (hS : IsOpen S) :
    LowerSemicontinuous (fun x : G ↦ ν (x • S)) := by
  intro x y hy
  have hxS : IsOpen (x • S) := hS.smul x
  obtain ⟨K, hKsub, hKcomp, hyK⟩ :=
    hxS.measurableSet.exists_lt_isCompact (μ := ν) hy
  have hcov : ∀ z ∈ K, ∃ W ∈ 𝓝 (1 : G), ∃ O ∈ 𝓝 z, W • O ⊆ x • S := by
    intro z hz
    have hcont : ContinuousAt (fun p : G × G ↦ p.1 * p.2) (1, z) := continuous_mul.continuousAt
    have hmem : (1 : G) * z ∈ x • S := by simpa using hKsub hz
    have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' (x • S) ∈ 𝓝 ((1 : G), z) :=
      hcont (hxS.mem_nhds hmem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨W, hW, O, hO, hWO⟩ := hpre
    refine ⟨W, hW, O, hO, ?_⟩
    rintro _ ⟨w, hw, o, ho, rfl⟩
    exact hWO (show (w, o) ∈ W ×ˢ O from ⟨hw, ho⟩)
  choose W hW O hO hWO using fun z : K ↦ hcov z.val z.property
  have hopenCover : K ⊆ ⋃ z : K, interior (O z) := by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hO ⟨z, hz⟩)⟩
  obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover (fun z : K ↦ interior (O z))
    (fun _ ↦ isOpen_interior) hopenCover
  let V : Set G := ⋂ z ∈ t, W z
  have hV : V ∈ 𝓝 (1 : G) := Filter.biInter_mem t.finite_toSet |>.2 fun z _ ↦ hW z
  have hN : (fun g : G ↦ x * g⁻¹) ⁻¹' V ∈ 𝓝 x := by
    have hcont : ContinuousAt (fun g : G ↦ x * g⁻¹) x :=
      (continuous_const.mul continuous_inv).continuousAt
    exact hcont (by simpa using hV)
  refine Filter.mem_of_superset hN fun g hg ↦ ?_
  have hKsubg : K ⊆ g • S := by
    intro z hz
    obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.1 (ht hz)
    have hgw : x * g⁻¹ ∈ W w := Set.mem_iInter₂.1 hg w hwt
    have hzo : z ∈ O w := interior_subset hzw
    have hmul : (x * g⁻¹) * z ∈ x • S := hWO w ⟨x * g⁻¹, hgw, z, hzo, rfl⟩
    rcases hmul with ⟨s, hs, hsEq⟩
    refine ⟨s, hs, ?_⟩
    have h1 : x * (g⁻¹ * z) = x * s := by simpa [mul_assoc] using hsEq.symm
    have h2 : g⁻¹ * z = s := mul_left_cancel h1
    calc
      g * s = g * (g⁻¹ * z) := by rw [h2]
      _ = z := mul_inv_cancel_left g z
  exact hyK.trans_le (measure_mono hKsubg)

/-- For an inner-regular measure `ν` and an open sequence `{U_k}`, the supremum maximal function
`dSeqSupMaximalMeasure μ ν U` is lower semicontinuous. -/
theorem lowerSemicontinuous_dSeqSupMaximalMeasure
    [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
    (μ ν : Measure G) [ν.InnerRegular] {U : ℕ → Set G} (hU : ∀ k, IsOpen (U k)) :
    LowerSemicontinuous (dSeqSupMaximalMeasure μ ν U) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have heq : dSeqSupMaximalMeasure μ ν U ⁻¹' Set.Ioi y =
      ⋃ k : ℕ, (fun x : G ↦ ν (x • U k) / μ (U k)) ⁻¹' Set.Ioi y := by
    ext x
    simp [lt_dSeqSupMaximalMeasure_iff]
  rw [heq]
  refine isOpen_iUnion fun k ↦ ?_
  rcases eq_or_ne (μ (U k)) 0 with h0 | h0
  · by_cases htop : y < ⊤
    · have hset : (fun x : G ↦ ν (x • U k) / μ (U k)) ⁻¹' Set.Ioi y =
          (fun x : G ↦ ν (x • U k)) ⁻¹' Set.Ioi 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, h0]
        rcases eq_or_ne (ν (x • U k)) 0 with hx0 | hx0
        · simp [hx0]
        · rw [ENNReal.div_zero hx0]
          simp [htop, pos_iff_ne_zero.2 hx0]
      rw [hset]
      exact (lowerSemicontinuous_measure_smul_isOpen ν (hU k)).isOpen_preimage 0
    · have hytop : y = ⊤ := eq_top_iff.2 (not_lt.1 htop)
      simp [hytop]
  · rcases eq_or_ne (μ (U k)) ⊤ with htop | hfin
    · have hset : (fun x : G ↦ ν (x • U k) / μ (U k)) ⁻¹' Set.Ioi y = ∅ := by
        ext x
        simp [htop]
      rw [hset]
      exact isOpen_empty
    · have hset : (fun x : G ↦ ν (x • U k) / μ (U k)) ⁻¹' Set.Ioi y =
          (fun x : G ↦ ν (x • U k)) ⁻¹' Set.Ioi (y * μ (U k)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi]
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl hfin)]
      rw [hset]
      exact (lowerSemicontinuous_measure_smul_isOpen ν (hU k)).isOpen_preimage (y * μ (U k))

end MeasureMaximalMeasurability

/-! ### Measurability of function maximal operators -/

section FunctionMaximalMeasurability

variable {G E : Type*} [Group G] [MeasurableSpace G] [ENorm E]

private lemma measurable_setLIntegral_smul [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] {S : Set G} (hS : MeasurableSet S)
    {g : G → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : G ↦ ∫⁻ y in x • S, g y ∂μ) := by
  have hmem : MeasurableSet {p : G × G | p.1⁻¹ * p.2 ∈ S} :=
    (measurable_fst.inv.mul measurable_snd) hS
  have hmeas : Measurable (fun p : G × G ↦
      {p : G × G | p.1⁻¹ * p.2 ∈ S}.indicator (fun q ↦ g q.2) p) :=
    (hg.comp measurable_snd).indicator hmem
  have hfun : (fun x : G ↦ ∫⁻ y in x • S, g y ∂μ) =
      fun x : G ↦ ∫⁻ y, {p : G × G | p.1⁻¹ * p.2 ∈ S}.indicator (fun q ↦ g q.2) (x, y) ∂μ := by
    ext x
    have hpre : x • S = {y : G | x⁻¹ * y ∈ S} := by
      ext y
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    have hxmeas : MeasurableSet (x • S) := by
      rw [hpre]
      exact (measurable_const_mul x⁻¹) hS
    rw [← lintegral_indicator hxmeas]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ x • S
    · have hy' : x⁻¹ * y ∈ S := by rwa [hpre] at hy
      simp [Set.indicator_of_mem hy, hy']
    · have hy' : x⁻¹ * y ∉ S := by rwa [hpre] at hy
      simp [Set.indicator_of_notMem hy, hy']
  rw [hfun]
  exact hmeas.lintegral_prod_right'

/-- The supremum maximal function `dSeqSupMaximal μ U f` is measurable whenever `{U_k}` are
measurable sets, `μ` is s-finite, and `fun y ↦ ‖f y‖ₑ` is `AEMeasurable`. -/
theorem measurable_dSeqSupMaximal [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k))
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (dSeqSupMaximal μ U f) := by
  have heq : dSeqSupMaximal μ U f =
      fun x ↦ ⨆ k : ℕ, (∫⁻ y in x • U k, hf.mk _ y ∂μ) / μ (U k) := by
    ext x
    rw [dSeqSupMaximal_def]
    refine iSup_congr fun k ↦ ?_
    rw [lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)]
  rw [heq]
  exact Measurable.iSup fun k ↦ (measurable_setLIntegral_smul (hU k) hf.measurable_mk).div_const _

/-- The tail supremum maximal function `dSeqTailMaximal μ U m f` is measurable whenever `{U_k}`
are measurable sets, `μ` is s-finite, and `fun y ↦ ‖f y‖ₑ` is `AEMeasurable`. -/
theorem measurable_dSeqTailMaximal [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k)) (m : ℕ)
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (dSeqTailMaximal μ U m f) := by
  have heq : dSeqTailMaximal μ U m f = dSeqSupMaximal μ (fun k ↦ U (k + m)) f := by
    ext x
    exact dSeqTailMaximal_eq_shift μ U m f x
  rw [heq]
  exact measurable_dSeqSupMaximal (fun k ↦ hU (k + m)) hf

/-- The `limsup` maximal function `dSeqMaximal μ U f` is measurable whenever `{U_k}` are
measurable sets, `μ` is s-finite, and `fun y ↦ ‖f y‖ₑ` is `AEMeasurable`. -/
theorem measurable_dSeqMaximal [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k))
    {f : G → E} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (dSeqMaximal μ U f) := by
  have heq : dSeqMaximal μ U f = fun x ↦ ⨅ m : ℕ, dSeqTailMaximal μ U m f x := by
    ext x
    exact dSeqMaximal_eq_iInf_tail μ U f x
  rw [heq]
  exact Measurable.iInf fun m ↦ measurable_dSeqTailMaximal hU m hf

end FunctionMaximalMeasurability

/-! ### Algebraic, order, `L^∞`, and Bochner-integral API for function maximal operators -/

section FunctionMaximalAPI

variable {G : Type*} [Group G] [MeasurableSpace G]

private lemma limsup_add_le_atTop_ennreal (u v : ℕ → ℝ≥0∞) :
    Filter.limsup (u + v) atTop ≤ Filter.limsup u atTop + Filter.limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat]
  have htail : ∀ m n : ℕ,
      (⨅ k : ℕ, ⨆ i ≥ k, (u i + v i)) ≤ (⨆ i ≥ m, u i) + (⨆ i ≥ n, v i) := by
    intro m n
    refine iInf_le_of_le (max m n) (iSup₂_le fun i hi ↦ ?_)
    exact add_le_add
      (le_iSup₂_of_le i ((le_max_left m n).trans hi) le_rfl)
      (le_iSup₂_of_le i ((le_max_right m n).trans hi) le_rfl)
  rw [ENNReal.iInf_add]
  refine le_iInf fun m ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun n ↦ htail m n

/-- Monotonicity of `dSeqSupMaximal` under almost-everywhere extended-norm inequalities. -/
theorem dSeqSupMaximal_mono_ae {E F : Type*} [ENorm E] [ENorm F]
    {μ : Measure G} {U : ℕ → Set G} {f : G → E} {g : G → F}
    (hfg : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : G) :
    dSeqSupMaximal μ U f x ≤ dSeqSupMaximal μ U g x := by
  rw [dSeqSupMaximal_def, dSeqSupMaximal_def]
  refine iSup_mono fun k ↦ ENNReal.div_le_div_right ?_ (μ (U k))
  exact lintegral_mono_ae (ae_restrict_of_ae hfg)

/-- Monotonicity of `dSeqMaximal` under almost-everywhere extended-norm inequalities. -/
theorem dSeqMaximal_mono_ae {E F : Type*} [ENorm E] [ENorm F]
    {μ : Measure G} {U : ℕ → Set G} {f : G → E} {g : G → F}
    (hfg : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : G) :
    dSeqMaximal μ U f x ≤ dSeqMaximal μ U g x := by
  rw [dSeqMaximal_eq_iInf_tail, dSeqMaximal_eq_iInf_tail]
  refine iInf_mono fun m ↦ ?_
  rw [dSeqTailMaximal_eq_shift, dSeqTailMaximal_eq_shift]
  exact dSeqSupMaximal_mono_ae hfg x

/-- Almost-everywhere congruence for `dSeqSupMaximal`. -/
theorem dSeqSupMaximal_congr_ae {E : Type*} [ENorm E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (hfg : f =ᵐ[μ] g) (x : G) :
    dSeqSupMaximal μ U f x = dSeqSupMaximal μ U g x :=
  le_antisymm
    (dSeqSupMaximal_mono_ae (hfg.mono fun _ h ↦ le_of_eq (congrArg eNorm h)) x)
    (dSeqSupMaximal_mono_ae (hfg.mono fun _ h ↦ le_of_eq (congrArg eNorm h).symm) x)

/-- Almost-everywhere congruence for `dSeqMaximal`. -/
theorem dSeqMaximal_congr_ae {E : Type*} [ENorm E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (hfg : f =ᵐ[μ] g) (x : G) :
    dSeqMaximal μ U f x = dSeqMaximal μ U g x :=
  le_antisymm
    (dSeqMaximal_mono_ae (hfg.mono fun _ h ↦ le_of_eq (congrArg eNorm h)) x)
    (dSeqMaximal_mono_ae (hfg.mono fun _ h ↦ le_of_eq (congrArg eNorm h).symm) x)

/-- Subadditivity of `dSeqSupMaximal` for `ℝ≥0∞`-valued functions. -/
theorem dSeqSupMaximal_add_le_ennreal {μ : Measure G} {U : ℕ → Set G}
    {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ) (x : G) :
    dSeqSupMaximal μ U (f + g) x ≤ dSeqSupMaximal μ U f x + dSeqSupMaximal μ U g x := by
  rw [dSeqSupMaximal_def, dSeqSupMaximal_def, dSeqSupMaximal_def]
  refine iSup_le fun k ↦ ?_
  have hadd : (∫⁻ y in x • U k, ‖(f + g) y‖ₑ ∂μ) =
      (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) + ∫⁻ y in x • U k, ‖g y‖ₑ ∂μ := by
    simp only [Pi.add_apply, eNorm_eq_self]
    exact lintegral_add_left' hf.restrict g
  rw [hadd, ENNReal.add_div]
  exact add_le_add (le_iSup (fun j ↦ (∫⁻ y in x • U j, ‖f y‖ₑ ∂μ) / μ (U j)) k)
    (le_iSup (fun j ↦ (∫⁻ y in x • U j, ‖g y‖ₑ ∂μ) / μ (U j)) k)

/-- Subadditivity of `dSeqMaximal` for `ℝ≥0∞`-valued functions. -/
theorem dSeqMaximal_add_le_ennreal {μ : Measure G} {U : ℕ → Set G}
    {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ) (x : G) :
    dSeqMaximal μ U (f + g) x ≤ dSeqMaximal μ U f x + dSeqMaximal μ U g x := by
  have hle : ∀ k : ℕ,
      (∫⁻ y in x • U k, ‖(f + g) y‖ₑ ∂μ) / μ (U k) ≤
        (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (U k) +
          (∫⁻ y in x • U k, ‖g y‖ₑ ∂μ) / μ (U k) := by
    intro k
    have hadd : (∫⁻ y in x • U k, ‖(f + g) y‖ₑ ∂μ) =
        (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) + ∫⁻ y in x • U k, ‖g y‖ₑ ∂μ := by
      simp only [Pi.add_apply, eNorm_eq_self]
      exact lintegral_add_left' hf.restrict g
    rw [hadd, ENNReal.add_div]
  rw [dSeqMaximal_def, dSeqMaximal_def, dSeqMaximal_def]
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle)).trans
    (limsup_add_le_atTop_ennreal _ _)

/-- Subadditivity of `dSeqSupMaximal` for normed-group-valued functions. -/
theorem dSeqSupMaximal_add_le {E : Type*} [SeminormedAddCommGroup E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : G) :
    dSeqSupMaximal μ U (f + g) x ≤ dSeqSupMaximal μ U f x + dSeqSupMaximal μ U g x := by
  have htri : ∀ᵐ y ∂μ, ‖(f + g) y‖ₑ ≤ ‖(fun z ↦ ‖f z‖ₑ) y + (fun z ↦ ‖g z‖ₑ) y‖ₑ :=
    Filter.Eventually.of_forall fun y ↦ by
      simpa only [Pi.add_apply, eNorm_eq_self] using eNorm_add_le (f y) (g y)
  calc
    dSeqSupMaximal μ U (f + g) x
        ≤ dSeqSupMaximal μ U ((fun z ↦ ‖f z‖ₑ) + (fun z ↦ ‖g z‖ₑ)) x :=
          dSeqSupMaximal_mono_ae htri x
    _ ≤ dSeqSupMaximal μ U (fun z ↦ ‖f z‖ₑ) x + dSeqSupMaximal μ U (fun z ↦ ‖g z‖ₑ) x :=
          dSeqSupMaximal_add_le_ennreal hf x
    _ = dSeqSupMaximal μ U f x + dSeqSupMaximal μ U g x := by
          rw [dSeqSupMaximal_enorm, dSeqSupMaximal_enorm]

/-- Subadditivity of `dSeqMaximal` for normed-group-valued functions. -/
theorem dSeqMaximal_add_le {E : Type*} [SeminormedAddCommGroup E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : G) :
    dSeqMaximal μ U (f + g) x ≤ dSeqMaximal μ U f x + dSeqMaximal μ U g x := by
  have htri : ∀ᵐ y ∂μ, ‖(f + g) y‖ₑ ≤ ‖(fun z ↦ ‖f z‖ₑ) y + (fun z ↦ ‖g z‖ₑ) y‖ₑ :=
    Filter.Eventually.of_forall fun y ↦ by
      simpa only [Pi.add_apply, eNorm_eq_self] using eNorm_add_le (f y) (g y)
  calc
    dSeqMaximal μ U (f + g) x
        ≤ dSeqMaximal μ U ((fun z ↦ ‖f z‖ₑ) + (fun z ↦ ‖g z‖ₑ)) x :=
          dSeqMaximal_mono_ae htri x
    _ ≤ dSeqMaximal μ U (fun z ↦ ‖f z‖ₑ) x + dSeqMaximal μ U (fun z ↦ ‖g z‖ₑ) x :=
          dSeqMaximal_add_le_ennreal hf x
    _ = dSeqMaximal μ U f x + dSeqMaximal μ U g x := by
          rw [dSeqMaximal_enorm, dSeqMaximal_enorm]

/-- Positive homogeneity of `dSeqSupMaximal` for finite scalars in `ℝ≥0∞`. -/
theorem dSeqSupMaximal_const_mul {μ : Measure G} {U : ℕ → Set G}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : G → ℝ≥0∞) (x : G) :
    dSeqSupMaximal μ U (fun y ↦ c * f y) x = c * dSeqSupMaximal μ U f x := by
  rw [dSeqSupMaximal_def, dSeqSupMaximal_def, ENNReal.mul_iSup]
  refine iSup_congr fun k ↦ ?_
  simp only [eNorm_eq_self]
  rw [lintegral_const_mul' c f hc, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- Pointwise `L^∞` bound for `dSeqSupMaximal` on a left-invariant measure. -/
theorem dSeqSupMaximal_le_eLpNormEssSup [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G}
    {E : Type*} [ENorm E] (f : G → E) (x : G) :
    dSeqSupMaximal μ U f x ≤ eLpNormEssSup f μ := by
  rw [dSeqSupMaximal_def]
  refine iSup_le fun k ↦ ?_
  have hle : ∫⁻ y in x • U k, ‖f y‖ₑ ∂μ ≤ eLpNormEssSup f μ * μ (U k) := by
    calc
      ∫⁻ y in x • U k, ‖f y‖ₑ ∂μ
          ≤ ∫⁻ _ in x • U k, eLpNormEssSup f μ ∂μ :=
            lintegral_mono_ae (ae_restrict_of_ae (ae_le_eLpNormEssSup))
      _ = eLpNormEssSup f μ * μ (x • U k) := setLIntegral_const _ _
      _ = eLpNormEssSup f μ * μ (U k) := by rw [measure_smul]
  exact ENNReal.div_le_of_le_mul hle

/-- Pointwise `L^∞` bound for `dSeqMaximal` on a left-invariant measure. -/
theorem dSeqMaximal_le_eLpNormEssSup [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G}
    {E : Type*} [ENorm E] (f : G → E) (x : G) :
    dSeqMaximal μ U f x ≤ eLpNormEssSup f μ :=
  (dSeqMaximal_le_sup μ U f x).trans (dSeqSupMaximal_le_eLpNormEssSup f x)

/-- `dSeqSupMaximal` of a constant function along a D-sequence equals the constant's norm. -/
theorem IsDSequence.dSeqSupMaximal_const [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) {E : Type*} [ENorm E] (c : E) (x : G) :
    dSeqSupMaximal μ U (fun _ ↦ c) x = ‖c‖ₑ := by
  rw [dSeqSupMaximal_def]
  have hterm : ∀ k : ℕ, (∫⁻ _ in x • U k, ‖c‖ₑ ∂μ) / μ (U k) = ‖c‖ₑ := by
    intro k
    rw [setLIntegral_const, measure_smul,
      ENNReal.mul_div_cancel_right (hU.measure_ne_zero k) (hU.measure_ne_top k)]
  simp only [hterm, ciSup_const]

/-- `dSeqMaximal` of a constant function along a D-sequence equals the constant's norm. -/
theorem IsDSequence.dSeqMaximal_const [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) {E : Type*} [ENorm E] (c : E) (x : G) :
    dSeqMaximal μ U (fun _ ↦ c) x = ‖c‖ₑ := by
  rw [dSeqMaximal_def]
  have hterm : ∀ k : ℕ, (∫⁻ _ in x • U k, ‖c‖ₑ ∂μ) / μ (U k) = ‖c‖ₑ := by
    intro k
    rw [setLIntegral_const, measure_smul,
      ENNReal.mul_div_cancel_right (hU.measure_ne_zero k) (hU.measure_ne_top k)]
  simp only [hterm, Filter.limsup_const]

/-- Truncation bound for `dSeqSupMaximal`: splitting `‖f‖ₑ` at height `t` yields
`dSeqSupMaximal μ U f x ≤
  dSeqSupMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun y ↦ ‖f y‖ₑ)) x + t`. -/
theorem IsDSequence.dSeqSupMaximal_le_truncation_add [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) {E : Type*} [ENorm E] {f : G → E}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (t : ℝ≥0∞) (x : G) :
    dSeqSupMaximal μ U f x ≤
      dSeqSupMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun y ↦ ‖f y‖ₑ)) x + t := by
  have hsplit : ∀ y : G, ‖f y‖ₑ ≤
      {y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ) y + t := by
    intro y
    by_cases hy : t < ‖f y‖ₑ
    · rw [Set.indicator_of_mem (show y ∈ {y | t < ‖f y‖ₑ} from hy)]
      exact le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ {y | t < ‖f y‖ₑ} from hy), zero_add]
      exact le_of_not_gt hy
  have hind_meas : AEMeasurable ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) μ :=
    hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf)
  calc
    dSeqSupMaximal μ U f x
        ≤ dSeqSupMaximal μ U (({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) + fun _ ↦ t) x :=
          dSeqSupMaximal_mono_ae (Filter.Eventually.of_forall fun y ↦ by
            simpa only [Pi.add_apply, eNorm_eq_self] using hsplit y) x
    _ ≤ dSeqSupMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) x +
          dSeqSupMaximal μ U (fun _ ↦ t) x :=
          dSeqSupMaximal_add_le_ennreal hind_meas x
    _ = dSeqSupMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) x + t := by
          rw [hU.dSeqSupMaximal_const t x, eNorm_eq_self]

/-- Truncation bound for `dSeqMaximal`: splitting `‖f‖ₑ` at height `t` yields
`dSeqMaximal μ U f x ≤ dSeqMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun y ↦ ‖f y‖ₑ)) x + t`. -/
theorem IsDSequence.dSeqMaximal_le_truncation_add [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) {E : Type*} [ENorm E] {f : G → E}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (t : ℝ≥0∞) (x : G) :
    dSeqMaximal μ U f x ≤
      dSeqMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun y ↦ ‖f y‖ₑ)) x + t := by
  have hsplit : ∀ y : G, ‖f y‖ₑ ≤
      {y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ) y + t := by
    intro y
    by_cases hy : t < ‖f y‖ₑ
    · rw [Set.indicator_of_mem (show y ∈ {y | t < ‖f y‖ₑ} from hy)]
      exact le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ {y | t < ‖f y‖ₑ} from hy), zero_add]
      exact le_of_not_gt hy
  have hind_meas : AEMeasurable ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) μ :=
    hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf)
  calc
    dSeqMaximal μ U f x
        ≤ dSeqMaximal μ U (({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) + fun _ ↦ t) x :=
          dSeqMaximal_mono_ae (Filter.Eventually.of_forall fun y ↦ by
            simpa only [Pi.add_apply, eNorm_eq_self] using hsplit y) x
    _ ≤ dSeqMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) x +
          dSeqMaximal μ U (fun _ ↦ t) x :=
          dSeqMaximal_add_le_ennreal hind_meas x
    _ = dSeqMaximal μ U ({y | t < ‖f y‖ₑ}.indicator (fun z ↦ ‖f z‖ₑ)) x + t := by
          rw [hU.dSeqMaximal_const t x, eNorm_eq_self]

/-- Bridge between `dSeqSupMaximal` and Bochner integrals of `‖f‖` for locally integrable functions
when `closure (U 0)` is compact. -/
theorem IsDSequence.dSeqSupMaximal_eq_iSup_ofReal_integral
    [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : LocallyIntegrable f μ) (x : G) :
    dSeqSupMaximal μ U f x =
      ⨆ k : ℕ, ENNReal.ofReal (∫ y in x • U k, ‖f y‖ ∂μ) / μ (U k) := by
  rw [dSeqSupMaximal_def]
  refine iSup_congr fun k ↦ ?_
  have hcomp : IsCompact (x • closure (U 0)) := hK.smul x
  have hsub : x • U k ⊆ x • closure (U 0) :=
    Set.smul_set_mono ((hU.subset_zero k).trans subset_closure)
  have hint : IntegrableOn f (x • U k) μ :=
    (hf.integrableOn_isCompact hcomp).mono_set hsub
  rw [ofReal_integral_norm_eq_lintegral_eNorm hint]

/-- Bridge between `dSeqMaximal` and Bochner integrals of `‖f‖` for locally integrable functions
when `closure (U 0)` is compact. -/
theorem IsDSequence.dSeqMaximal_eq_limsup_ofReal_integral
    [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : Measure G} {U : ℕ → Set G} {C : ℝ≥0}
    (hU : IsDSequence μ U C) (hK : IsCompact (closure (U 0)))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : LocallyIntegrable f μ) (x : G) :
    dSeqMaximal μ U f x =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (∫ y in x • U k, ‖f y‖ ∂μ) / μ (U k)) atTop := by
  rw [dSeqMaximal_def]
  congr 1
  ext k
  have hcomp : IsCompact (x • closure (U 0)) := hK.smul x
  have hsub : x • U k ⊆ x • closure (U 0) :=
    Set.smul_set_mono ((hU.subset_zero k).trans subset_closure)
  have hint : IntegrableOn f (x • U k) μ :=
    (hf.integrableOn_isCompact hcomp).mono_set hsub
  rw [ofReal_integral_norm_eq_lintegral_eNorm hint]

end FunctionMaximalAPI

end MeasureTheory

end
