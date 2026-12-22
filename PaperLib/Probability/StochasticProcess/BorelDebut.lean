module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.Topology.Instances.NatNat

/-!
# Compact Regularity of Analytic Sets and Dellacherie's Borel Début Theorem

This module establishes Choquet's compact inner regularity and measurable-pullback universal
measurability for analytic subsets of Hausdorff spaces (complementing and re-exporting
`MeasureTheory.AnalyticSet.nullMeasurableSet` from
`TauCeti.MeasureTheory.MeasurableSpace.Analytic`), proves Dellacherie's Borel début theorem on
`ℝ≥0` for Polish-valued everywhere right-continuous adapted processes without assuming right
continuity or completeness on the raw pre-horizon null-measurability step, derives both
measure-family and single-measure stopping-time theorems under filtration right-continuity, and
provides a nontrivial right-continuous jump benchmark on the neither-open-nor-closed Borel interval
`Set.Ico (1 / 2 : ℝ) 1` together with a sharpness counterexample when filtration right-continuity
is omitted.

## Main declarations

* `MeasureTheory.AnalyticSet.exists_isCompact_subset_measure_le`,
  `MeasureTheory.AnalyticSet.measure_eq_iSup_isCompact`,
  `MeasureTheory.AnalyticSet.nullMeasurableSet_of_isFiniteMeasure`,
  `MeasureTheory.AnalyticSet.nullMeasurableSet`,
  `MeasureTheory.AnalyticSet.nullMeasurableSet_preimage`: inner compact approximation, Choquet
  compact inner regularity under σ-finite Borel measures, and Lusin universal measurability (and
  almost-everywhere measurable pullbacks) under s-finite measures on Hausdorff spaces.
* `MeasureTheory.Adapted.nullMeasurableSet_hittingAfter_lt`: for any Polish Borel state space `E`,
  raw filtration `ℱ` on `ℝ≥0`, `ℱ`-adapted everywhere right-continuous process `X`, Borel set
  `B ⊆ E`, finite measure `P`, and times `a, t : ℝ≥0`, the strict entrance event
  `{ω | hittingAfter X B a ω < t}` is `(P.trim (ℱ.le t))`-null-measurable in `ℱ t`.
* `MeasureTheory.Adapted.measurableSet_hittingAfter_lt_of_measurableSet_family`,
  `MeasureTheory.Adapted.measurableSet_hittingAfter_lt_of_measurableSet`,
  `MeasureTheory.Adapted.isStoppingTime_rightCont_hittingAfter_of_measurableSet`,
  `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_measurableSet_family`,
  `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_measurableSet`: pre-horizon `ℱ t`-
  measurability and stopping-time theorems for Borel débuts under family universal completeness or
  single-measure `P`-completeness and right-continuity.
* `MeasureTheory.exists_isStoppingTime_hittingAfter_not_isOpen_not_isClosed`,
  `MeasureTheory.exists_not_isStoppingTime_hittingAfter_of_not_isRightContinuous`: positive
  benchmark on `Set.Ico (1 / 2 : ℝ) 1` with a non-constant filtration and jumping paths, and
  sharpness counterexample refuting `IsStoppingTime` when `[ℱ.IsRightContinuous]` is dropped.

## References

* Fabian Crocce, Ernesto Mordecki, *Optimal stopping for Markov processes with positive jumps*,
  arXiv:2411.08796 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Choquet compact inner regularity and universal measurability of analytic sets -/

section AnalyticUniversalMeasurability

/-- Every continuous image of Baire space `ℕ → ℕ` in a Hausdorff space with measurable open sets
admits inner compact approximations up to any positive outer-measure tolerance `ε ≠ 0` under a
finite measure. -/
private lemma exists_isCompact_subset_range_nat_nat_measure_le
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {φ : (ℕ → ℕ) → Y} (hφ : Continuous φ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ range φ ∧ μ (range φ) ≤ μ K + ε := by
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  have hstep (n : ℕ) (T : Set (ℕ → ℕ)) :
      ∃ M : ℕ, μ (φ '' T) ≤ μ (φ '' (T ∩ {β | β n ≤ M})) + δ n := by
    have hmono : Monotone fun M : ℕ ↦ φ '' (T ∩ {β | β n ≤ M}) := fun M M' hMM' ↦
      image_mono (inter_subset_inter_right _ fun _ hβ ↦ hβ.trans hMM')
    have hunion : ⋃ M : ℕ, φ '' (T ∩ {β | β n ≤ M}) = φ '' T := by
      rw [← image_iUnion, ← inter_iUnion,
        iUnion_eq_univ_iff.2 fun β ↦ ⟨β n, le_refl (β n)⟩, inter_univ]
    have hsup : μ (φ '' T) + δ n = ⨆ M : ℕ, (μ (φ '' (T ∩ {β | β n ≤ M})) + δ n) := by
      rw [← ENNReal.iSup_add, ← hmono.measure_iUnion, hunion]
    obtain ⟨M, hM⟩ := lt_iSup_iff.1 <|
      (ENNReal.lt_add_right (measure_ne_top μ (φ '' T)) (hδ_pos n).ne').trans_eq hsup
    exact ⟨M, hM.le⟩
  choose Mof hMof using hstep
  let F : ℕ → Set (ℕ → ℕ) := fun n ↦ Nat.rec univ (fun k Fk ↦ Fk ∩ {β | β k ≤ Mof k Fk}) n
  let m : ℕ → ℕ := fun n ↦ Mof n (F n)
  have hF_succ (n : ℕ) : F (n + 1) = F n ∩ {β | β n ≤ m n} := rfl
  have hF_eq (n : ℕ) : F n = {β | ∀ k < n, β k ≤ m k} := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      ext β
      simp [hF_succ, ih, Nat.le_iff_lt_or_eq, or_imp, forall_and]
  have hinv (n : ℕ) : μ (range φ) ≤ μ (φ '' F n) + ∑ k ∈ Finset.range n, δ k := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      calc
        μ (range φ) ≤ μ (φ '' F n) + ∑ k ∈ Finset.range n, δ k := ih
        _ ≤ μ (φ '' F (n + 1)) + δ n + ∑ k ∈ Finset.range n, δ k := by
          gcongr
          exact hMof n (F n)
        _ = μ (φ '' F (n + 1)) + ∑ k ∈ Finset.range (n + 1), δ k := by
          rw [Finset.sum_range_succ, add_right_comm, add_assoc]
  have hD_anti : Antitone fun n ↦ closure (φ '' F n) :=
    antitone_nat_of_succ_le fun n ↦
      closure_mono (image_mono (by rw [hF_succ]; exact inter_subset_left))
  have hsub : ⋂ n, closure (φ '' F n) ⊆ φ '' Iic m := by
    simpa only [← hF_eq] using TauCeti.iInter_closure_image_subset_image_Iic hφ m
  have hC : IsCompact (Iic m) := by simpa using isCompact_Icc (a := (⊥ : ℕ → ℕ)) (b := m)
  refine ⟨φ '' Iic m, hC.image hφ, image_subset_range φ _, ?_⟩
  calc
    μ (range φ) ≤ (⨅ n, μ (closure (φ '' F n))) + ε := by
      rw [ENNReal.iInf_add]
      refine le_iInf fun n ↦ (hinv n).trans ?_
      gcongr
      · exact subset_closure
      · exact (_root_.sum_le_tsum _).trans hδ_sum.le
    _ = μ (⋂ n, closure (φ '' F n)) + ε := by
      rw [hD_anti.measure_iInter (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩]
    _ ≤ μ (φ '' Iic m) + ε := by gcongr

/-- **Inner compact approximation of analytic sets**: for any Hausdorff space `Y` with measurable
open sets, finite measure `μ : Measure Y`, analytic set `s ⊆ Y`, and `ε ≠ 0`, there exists a
compact subset `K ⊆ s` such that `μ s ≤ μ K + ε`. -/
theorem AnalyticSet.exists_isCompact_subset_measure_le
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set Y} (hs : AnalyticSet s) (μ : Measure Y) [IsFiniteMeasure μ]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ s ∧ μ s ≤ μ K + ε := by
  obtain ⟨Z, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  rcases isEmpty_or_nonempty Z with _ | _
  · exact ⟨∅, isCompact_empty, empty_subset _, by simp [range_eq_empty f]⟩
  · obtain ⟨g, hg, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
    rw [← hsurj.range_comp f]
    exact exists_isCompact_subset_range_nat_nat_measure_le μ (hf.comp hg) hε

/-- **Lusin's universal measurability theorem for finite measures**: every analytic subset `s` of a
Hausdorff space `Y` with measurable open sets is `μ`-null-measurable for every finite measure `μ`
on `Y`. See `MeasureTheory.AnalyticSet.nullMeasurableSet` for s-finite and σ-finite measures. -/
theorem AnalyticSet.nullMeasurableSet_of_isFiniteMeasure
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set Y} (hs : AnalyticSet s) (μ : Measure Y) [IsFiniteMeasure μ] :
    NullMeasurableSet s μ := by
  choose K hK hKs hμK using fun n : ℕ ↦
    hs.exists_isCompact_subset_measure_le μ (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have hM : MeasurableSet (⋃ n, K n) := .iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hle : μ s ≤ μ (⋃ n, K n) :=
    ge_of_tendsto' (by simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
      fun n ↦ (hμK n).trans (by gcongr; exact subset_iUnion K n)
  exact hM.nullMeasurableSet.congr
    (ae_eq_of_subset_of_measure_ge (iUnion_subset hKs) hle hM.nullMeasurableSet
      (measure_ne_top μ s))

/-- **Choquet compact inner regularity of analytic sets**: on any Hausdorff Borel space `Y` and
under any σ-finite measure `μ` on `Y`, the outer measure of an analytic set `s ⊆ Y` equals the
supremum of `μ K` over all compact subsets `K ⊆ s`. -/
theorem AnalyticSet.measure_eq_iSup_isCompact
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set Y} (hs : AnalyticSet s) (μ : Measure Y) [SigmaFinite μ] :
    μ s = ⨆ (K : Set Y) (_ : K ⊆ s) (_ : IsCompact K), μ K := by
  refine le_antisymm ?_ (iSup₂_le fun K hKs ↦ iSup_le fun _ ↦ measure_mono hKs)
  have hs_union : s = ⋃ n, s ∩ spanningSets μ n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hmono_inter : Monotone fun n ↦ s ∩ spanningSets μ n :=
    fun _ _ hmn ↦ inter_subset_inter_right s (monotone_spanningSets μ hmn)
  conv_lhs => rw [hs_union, hmono_inter.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  let ν : Measure Y := μ.restrict (spanningSets μ n)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_spanningSets_lt_top μ n
  have hsn_an : AnalyticSet (s ∩ spanningSets μ n) :=
    hs.inter_measurableSet (measurableSet_spanningSets μ n)
  refine ge_of_tendsto' (by simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
    fun k ↦ ?_
  obtain ⟨K, hK_comp, hK_sub, hνK⟩ :=
    hsn_an.exists_isCompact_subset_measure_le ν (ε := (k : ℝ≥0∞)⁻¹) (by simp)
  have hμ_sn : ν (s ∩ spanningSets μ n) = μ (s ∩ spanningSets μ n) := by
    rw [Measure.restrict_apply' (measurableSet_spanningSets μ n), inter_assoc, inter_self]
  have hμ_K : ν K = μ K := by
    rw [Measure.restrict_apply' (measurableSet_spanningSets μ n),
      inter_eq_left.2 (hK_sub.trans inter_subset_right)]
  rw [← hμ_sn]
  refine hνK.trans ?_
  rw [hμ_K]
  gcongr
  exact le_iSup₂_of_le K (hK_sub.trans inter_subset_left) (le_iSup_of_le hK_comp le_rfl)

/-- **Measurable-pullback universal measurability of analytic sets**: for any measurable space
`(Ω, mΩ)`, s-finite measure `μ` on `Ω`, Hausdorff space `Y` with measurable open sets, analytic
set `s ⊆ Y`, and `μ`-almost everywhere measurable map `f : Ω → Y`, the preimage `f ⁻¹' s` is
`μ`-null-measurable. -/
theorem AnalyticSet.nullMeasurableSet_preimage
    {Ω Y : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set Y} (hs : AnalyticSet s) {μ : Measure Ω} [SFinite μ]
    {f : Ω → Y} (hf : AEMeasurable f μ) :
    NullMeasurableSet (f ⁻¹' s) μ := by
  obtain ⟨ν, _, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ := μ)
  have : IsFiniteMeasure (ν.map (hf.mk f)) := Measure.isFiniteMeasure_map ν (hf.mk f)
  have hmk : NullMeasurableSet (hf.mk f ⁻¹' s) μ :=
    ((hs.nullMeasurableSet (ν.map (hf.mk f))).preimage
      ⟨hf.measurable_mk.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac hμν
  exact hmk.congr (hf.ae_eq_mk.symm.preimage s)

end AnalyticUniversalMeasurability

/-! ### 2. Dellacherie's Borel début theorem on `ℝ≥0` -/

section BorelDebut

/-- Strictly right-approaching dyadic grid point `(m + 1) / 2 ^ k` in `ℝ≥0`. -/
private noncomputable def dyadicRightPt (k m : ℕ) : ℝ≥0 :=
  ((m : ℝ≥0) + 1) / (2 : ℝ≥0) ^ k

private lemma coe_dyadicRightPt (k m : ℕ) :
    (dyadicRightPt k m : ℝ) = ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
  simp [dyadicRightPt]

/-- For every `s : ℝ≥0` and `k : ℕ`, `dyadicRightPt k ⌊2 ^ k * s⌋₊` lies strictly to the right of
`s` and at distance at most `2 ^ (-k)` from `s`. -/
private lemma lt_dyadicRightPt_floor_and_le (s : ℝ≥0) (k : ℕ) :
    s < dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ ∧
      (dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) + 1 / (2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnonneg : 0 ≤ (2 : ℝ) ^ k * (s : ℝ) := mul_nonneg h2pos.le s.coe_nonneg
  constructor
  · rw [← NNReal.coe_lt_coe, coe_dyadicRightPt, lt_div_iff₀ h2pos, mul_comm]
    exact Nat.lt_floor_add_one ((2 : ℝ) ^ k * (s : ℝ))
  · rw [coe_dyadicRightPt, add_div]
    gcongr
    rw [div_le_iff₀ h2pos]
    exact (Nat.floor_le hnonneg).trans_eq (mul_comm _ _)

/-- As `k → ∞`, `dyadicRightPt k ⌊2 ^ k * s⌋₊` converges to `s` through `Ioi s` (`𝓝[>] s`). -/
private lemma tendsto_dyadicRightPt_floor_nhdsGT (s : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊) atTop (𝓝[>] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ (lt_dyadicRightPt_floor_and_le s k).1⟩
  apply NNReal.tendsto_coe.mp
  have hpow : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hhalf.congr fun k ↦ by rw [inv_pow, one_div]
  have hsum : Tendsto (fun k : ℕ ↦ (s : ℝ) + 1 / (2 : ℝ) ^ k) atTop (𝓝 (s : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (s : ℝ))).add hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k ↦ NNReal.coe_le_coe.mpr (lt_dyadicRightPt_floor_and_le s k).1.le)
    (fun k ↦ (lt_dyadicRightPt_floor_and_le s k).2)

/-- Index subtype of pairs `(k, m) : ℕ × ℕ` whose dyadic grid point `(m + 1) / 2 ^ k` lies in
`[a, t)`. -/
private abbrev DyadicWindow (a t : ℝ≥0) : Type :=
  {p : ℕ × ℕ // a ≤ dyadicRightPt p.1 p.2 ∧ dyadicRightPt p.1 p.2 < t}

/-- Coordinate evaluation at `(k, m)` on `DyadicWindow a t → E` with fallback `e₀`. -/
private noncomputable def dyadicWindowEval {E : Type*} (a t : ℝ≥0) (e₀ : E) (k m : ℕ)
    (u : DyadicWindow a t → E) : E := by
  classical
  exact if h : a ≤ dyadicRightPt k m ∧ dyadicRightPt k m < t then u ⟨(k, m), h⟩ else e₀

private lemma measurable_dyadicWindowEval {E : Type*} [MeasurableSpace E] (a t : ℝ≥0) (e₀ : E)
    (k m : ℕ) : Measurable (dyadicWindowEval a t e₀ k m) := by
  unfold dyadicWindowEval
  split_ifs with h
  · exact measurable_pi_apply (⟨(k, m), h⟩ : DyadicWindow a t)
  · exact measurable_const

/-- Level-`k` right-dyadic trajectory evaluation on `(DyadicWindow a t → E) × ℝ≥0`. -/
private noncomputable def dyadicWindowApprox {E : Type*} (a t : ℝ≥0) (e₀ : E) (k : ℕ)
    (p : (DyadicWindow a t → E) × ℝ≥0) : E :=
  dyadicWindowEval a t e₀ k ⌊(2 : ℝ) ^ k * (p.2 : ℝ)⌋₊ p.1

private lemma measurable_dyadicWindowApprox {E : Type*} [MeasurableSpace E] (a t : ℝ≥0) (e₀ : E)
    (k : ℕ) : Measurable (dyadicWindowApprox a t e₀ k) := by
  have hmul : Continuous (fun s : ℝ≥0 ↦ (2 : ℝ) ^ k * (s : ℝ)) :=
    (continuous_const (y := (2 : ℝ) ^ k)).mul NNReal.continuous_coe
  have hfl : Measurable (fun p : (DyadicWindow a t → E) × ℝ≥0 ↦ ⌊(2 : ℝ) ^ k * (p.2 : ℝ)⌋₊) :=
    hmul.measurable.nat_floor.comp measurable_snd
  intro S hS
  have hpre : dyadicWindowApprox a t e₀ k ⁻¹' S =
      ⋃ m : ℕ, (fun p : (DyadicWindow a t → E) × ℝ≥0 ↦ ⌊(2 : ℝ) ^ k * (p.2 : ℝ)⌋₊) ⁻¹' {m} ∩
        Prod.fst ⁻¹' (dyadicWindowEval a t e₀ k m ⁻¹' S) := by
    ext ⟨u, s⟩
    simp only [mem_preimage, dyadicWindowApprox, mem_iUnion, mem_inter_iff, mem_singleton_iff,
      exists_eq_left']
  rw [hpre]
  exact .iUnion fun m ↦
    (hfl (measurableSet_singleton m)).inter
      (measurable_fst (measurable_dyadicWindowEval a t e₀ k m hS))

/-- Complete-metric core of `Adapted.nullMeasurableSet_hittingAfter_lt` with a single canonical
`MetricSpace E` instance in scope. -/
private lemma nullMeasurableSet_hittingAfter_lt_of_metric
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {B : Set E} (hB : MeasurableSet B)
    (P : Measure Ω) [IsFiniteMeasure P] (a t : ℝ≥0) :
    @NullMeasurableSet Ω (ℱ t) {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)}
      (P.trim (ℱ.le t)) := by
  by_cases hat : a < t
  · rcases isEmpty_or_nonempty E with hE_empty | hE_ne
    · have heq : {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, Function.hittingAfter_lt_iff, mem_empty_iff_false, iff_false,
          not_exists]
        exact fun s ↦ hE_empty.elim (X s ω)
      rw [heq]
      exact @nullMeasurableSet_empty Ω (ℱ t) _
    · obtain ⟨e₀⟩ := hE_ne
      let Q := DyadicWindow a t
      let Φ : Ω → (Q → E) := fun ω q ↦ X (dyadicRightPt q.val.1 q.val.2) ω
      have hΦ_meas : @Measurable Ω (Q → E) (ℱ t) _ Φ :=
        let : MeasurableSpace Ω := ℱ t
        Measurable.of_eval fun q ↦
          (hX (dyadicRightPt q.val.1 q.val.2)).mono (ℱ.mono q.property.2.le) le_rfl
      let W : Set ((Q → E) × ℝ≥0 × E) :=
        {p | a ≤ p.2.1 ∧ p.2.1 < t ∧ p.2.2 ∈ B ∧
          ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
            dist (dyadicWindowApprox a t e₀ k (p.1, p.2.1)) p.2.2 < 1 / ((j : ℝ) + 1)}
      have hW_meas : MeasurableSet W := by
        have h1 : MeasurableSet {p : (Q → E) × ℝ≥0 × E | a ≤ p.2.1} :=
          (measurable_fst.comp measurable_snd) measurableSet_Ici
        have h2 : MeasurableSet {p : (Q → E) × ℝ≥0 × E | p.2.1 < t} :=
          (measurable_fst.comp measurable_snd) measurableSet_Iio
        have h3 : MeasurableSet {p : (Q → E) × ℝ≥0 × E | p.2.2 ∈ B} :=
          (measurable_snd.comp measurable_snd) hB
        have h4 : MeasurableSet {p : (Q → E) × ℝ≥0 × E |
            ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
              dist (dyadicWindowApprox a t e₀ k (p.1, p.2.1)) p.2.2 < 1 / ((j : ℝ) + 1)} := by
          have hset : {p : (Q → E) × ℝ≥0 × E |
              ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
                dist (dyadicWindowApprox a t e₀ k (p.1, p.2.1)) p.2.2 < 1 / ((j : ℝ) + 1)} =
              ⋂ j : ℕ, ⋃ N : ℕ, ⋂ (k : ℕ) (_ : N ≤ k),
                {p | dist (dyadicWindowApprox a t e₀ k (p.1, p.2.1)) p.2.2 <
                  1 / ((j : ℝ) + 1)} := by
            ext p; simp
          rw [hset]
          refine .iInter fun j ↦ .iUnion fun N ↦ .iInter fun k ↦ .iInter fun _ ↦ ?_
          have hdist : Measurable (fun p : (Q → E) × ℝ≥0 × E ↦
              dist (dyadicWindowApprox a t e₀ k (p.1, p.2.1)) p.2.2) :=
            continuous_dist.measurable.comp
              (((measurable_dyadicWindowApprox a t e₀ k).comp (measurable_fst.prodMk
                (measurable_fst.comp measurable_snd))).prodMk
                (measurable_snd.comp measurable_snd))
          exact measurableSet_lt hdist measurable_const
        exact h1.inter (h2.inter (h3.inter h4))
      have hA_an : AnalyticSet (Prod.fst '' W) :=
        hW_meas.analyticSet.image_of_continuous continuous_fst
      have hfk_tendsto (ω : Ω) {s : ℝ≥0} (has : a ≤ s) (hst : s < t) :
          Tendsto (fun k : ℕ ↦ dyadicWindowApprox a t e₀ k (Φ ω, s)) atTop (𝓝 (X s ω)) := by
        have hq_gt : Tendsto (fun k : ℕ ↦ dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊)
            atTop (𝓝[>] s) := tendsto_dyadicRightPt_floor_nhdsGT s
        have hq_nhds : Tendsto (fun k : ℕ ↦ dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊)
            atTop (𝓝 s) := tendsto_nhds_of_tendsto_nhdsWithin hq_gt
        have hev : (fun k : ℕ ↦ X (dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊) ω) =ᶠ[atTop]
            fun k : ℕ ↦ dyadicWindowApprox a t e₀ k (Φ ω, s) := by
          filter_upwards [hq_nhds.eventually (Iio_mem_nhds hst)] with k hk_lt
          have hk_ge : a ≤ dyadicRightPt k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ :=
            has.trans (lt_dyadicRightPt_floor_and_le s k).1.le
          simp only [dyadicWindowApprox, dyadicWindowEval,
            dite_eq_left (And.intro hk_ge hk_lt), Φ]
        exact ((hrc ω s).tendsto.comp hq_gt).congr' hev
      have hpre : Φ ⁻¹' (Prod.fst '' W) =
          {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_preimage, mem_image, Prod.exists, mem_ofPred_eq,
          Function.hittingAfter_lt_iff]
        constructor
        · rintro ⟨_, s, y, ⟨has, hst, hyB, hlim⟩, hΦ_eq⟩
          subst hΦ_eq
          have htend_y : Tendsto (fun k : ℕ ↦ dyadicWindowApprox a t e₀ k (Φ ω, s))
              atTop (𝓝 y) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
            obtain ⟨N, hN⟩ := hlim j
            exact ⟨N, fun k hk ↦ (hN k hk).trans hj⟩
          have heq_y : X s ω = y := tendsto_nhds_unique (hfk_tendsto ω has hst) htend_y
          exact ⟨s, ⟨has, hst⟩, heq_y.symm ▸ hyB⟩
        · rintro ⟨s, ⟨has, hst⟩, hsB⟩
          refine ⟨Φ ω, s, X s ω, ⟨has, hst, hsB, fun j ↦ ?_⟩, rfl⟩
          exact Metric.tendsto_atTop.mp (hfk_tendsto ω has hst)
            (1 / ((j : ℝ) + 1)) (by positivity)
      rw [← hpre]
      let : MeasurableSpace Ω := ℱ t
      exact hA_an.nullMeasurableSet_preimage (μ := P.trim (ℱ.le t)) hΦ_meas.aemeasurable
  · have hta : t ≤ a := not_lt.mp hat
    have heq : {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact Function.le_hittingAfter fun _ hs _ ↦ WithTop.coe_le_coe.mpr (hta.trans hs)
    rw [heq]
    exact @nullMeasurableSet_empty Ω (ℱ t) _

/-- **Dellacherie's pre-horizon Borel début null-measurability theorem**: for any Polish Borel
state space `E`, raw filtration `ℱ : Filtration ℝ≥0 mΩ`, `ℱ`-adapted process `X : ℝ≥0 → Ω → E`
with everywhere right-continuous paths, Borel target `B ⊆ E`, finite measure `P` on `Ω`, and
times `a, t : ℝ≥0`, the strict entrance event `{ω | Function.hittingAfter (X · ω) B a < t}` is
null-measurable in `ℱ t` with respect to the trimmed measure `P.trim (ℱ.le t)`. -/
theorem Adapted.nullMeasurableSet_hittingAfter_lt
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {B : Set E} (hB : MeasurableSet B)
    (P : Measure Ω) [IsFiniteMeasure P] (a t : ℝ≥0) :
    @NullMeasurableSet Ω (ℱ t) {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)}
      (P.trim (ℱ.le t)) := by
  let mE : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  have hcompE : @CompleteSpace E mE.toUniformSpace :=
    TopologicalSpace.complete_completelyMetrizableMetric E
  exact @nullMeasurableSet_hittingAfter_lt_of_metric Ω E mΩ mE hcompE inferInstance _ ‹BorelSpace E›
    ℱ X hX hrc B hB P _ a t

/-- **Pre-horizon `ℱ t`-measurability under family universal completeness**: without assuming
right-continuity of `ℱ`, if `A ∈ ℱ t` holds whenever `A` is `(P i).trim (ℱ.le t)`-null-measurable
for all `i : ι`, then `{ω | Function.hittingAfter (X · ω) B a < t} ∈ ℱ t`. -/
theorem Adapted.measurableSet_hittingAfter_lt_of_measurableSet_family
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : ι → Measure Ω} [∀ i, IsFiniteMeasure (P i)]
    {t : ℝ≥0}
    (hcomp : ∀ A : Set Ω,
      (∀ i : ι, @NullMeasurableSet Ω (ℱ t) A ((P i).trim (ℱ.le t))) →
      MeasurableSet[ℱ t] A)
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun s ↦ X s ω))
    {B : Set E} (hB : MeasurableSet B) (a : ℝ≥0) :
    MeasurableSet[ℱ t] {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)} :=
  hcomp _ fun i ↦ hX.nullMeasurableSet_hittingAfter_lt hrc hB (P i) a t

/-- **Pre-horizon `ℱ t`-measurability under `P`-completeness**: without assuming right-continuity
of `ℱ`, for any finite measure `P` with `[ℱ.IsComplete P]`,
`{ω | Function.hittingAfter (X · ω) B a < t} ∈ ℱ t` holds for every `t : ℝ≥0`. -/
theorem Adapted.measurableSet_hittingAfter_lt_of_measurableSet
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] [ℱ.IsComplete P]
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun s ↦ X s ω))
    {B : Set E} (hB : MeasurableSet B) (a t : ℝ≥0) :
    MeasurableSet[ℱ t] {ω | Function.hittingAfter (X · ω) B a < (t : WithTop ℝ≥0)} :=
  hX.measurableSet_hittingAfter_lt_of_measurableSet_family (P := fun _ : Unit ↦ P)
    (fun A hA ↦ @NullMeasurableSet.measurable_of_complete Ω (ℱ t) (P.trim (ℱ.le t)) A (hA ())
      inferInstance)
    hrc hB a

/-- **Borel début theorem on `ℱ.rightCont`**: for any `P`-complete filtration `ℱ` (`P` finite)
without assuming `[ℱ.IsRightContinuous]`, the Borel début
`fun ω ↦ Function.hittingAfter (X · ω) B a` of an `ℱ`-adapted right-continuous Polish-valued
process `X` is an `ℱ.rightCont`-stopping time. -/
theorem Adapted.isStoppingTime_rightCont_hittingAfter_of_measurableSet
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] [ℱ.IsComplete P]
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun s ↦ X s ω))
    {B : Set E} (hB : MeasurableSet B) (a : ℝ≥0) :
    IsStoppingTime ℱ.rightCont (fun ω ↦ Function.hittingAfter (X · ω) B a) :=
  isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦
    ℱ.le_rightCont t _ (hX.measurableSet_hittingAfter_lt_of_measurableSet P hrc hB a t)

/-- **Dellacherie's Borel début theorem for universally complete right-continuous filtrations**:
given a right-continuous filtration `ℱ` on `ℝ≥0` and a family `P : ι → Measure Ω` of finite
measures such that `ℱ t` is closed under simultaneous `(P i).trim (ℱ.le t)`-null-measurability at
each `t : ℝ≥0`, the hitting time `fun ω ↦ Function.hittingAfter (X · ω) B a` of any Borel set `B`
in a Polish space `E` by an `ℱ`-adapted everywhere right-continuous process `X` is an `ℱ`-stopping
time. -/
theorem Adapted.isStoppingTime_hittingAfter_of_measurableSet_family
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {P : ι → Measure Ω} [∀ i, IsFiniteMeasure (P i)]
    (hcomp : ∀ (t : ℝ≥0) (A : Set Ω),
      (∀ i : ι, @NullMeasurableSet Ω (ℱ t) A ((P i).trim (ℱ.le t))) →
      MeasurableSet[ℱ t] A)
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {B : Set E} (hB : MeasurableSet B) (a : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) B a) :=
  isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦
    hX.measurableSet_hittingAfter_lt_of_measurableSet_family (hcomp t) hrc hB a

/-- **Dellacherie's Borel début theorem under usual conditions (`P`-complete right-continuous
filtrations)**: for any finite measure `P` on `Ω`, right-continuous `P`-complete filtration `ℱ`
on `ℝ≥0`, `ℱ`-adapted everywhere right-continuous Polish-valued process `X`, Borel set `B ⊆ E`,
and starting time `a : ℝ≥0`, `fun ω ↦ Function.hittingAfter (X · ω) B a` is an `ℱ`-stopping
time. -/
theorem Adapted.isStoppingTime_hittingAfter_of_measurableSet
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    (P : Measure Ω) [IsFiniteMeasure P] [ℱ.IsComplete P]
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {B : Set E} (hB : MeasurableSet B) (a : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) B a) :=
  hX.isStoppingTime_hittingAfter_of_measurableSet_family (P := fun _ : Unit ↦ P)
    (fun t A hA ↦ @NullMeasurableSet.measurable_of_complete Ω (ℱ t) (P.trim (ℱ.le t)) A (hA ())
      inferInstance)
    hrc hB a

end BorelDebut

/-! ### 3. Half-open Borel benchmark and filtration right-continuity sharpness -/

section Witnesses

/-- **Positive nontrivial benchmark on a neither-open-nor-closed Borel set**: the half-open interval
`Set.Ico (1 / 2 : ℝ) 1` is Borel measurable, neither open nor closed in `ℝ`, and on `Bool` equipped
with the finite counting measure, a non-constant right-continuous complete filtration
(`ℱ t = ⊥` for `t < 1 / 4`, `ℱ t = ⊤` for `t ≥ 1 / 4`), and an `ℱ`-adapted right-continuous
jumping process `X`, the Borel début `fun ω ↦ Function.hittingAfter (X · ω) (Ico (1 / 2) 1) 0` is an
`ℱ`-stopping time taking distinct finite values `1 / 2` (attained in `Ico (1 / 2) 1`) and `1` (not
attained in `Ico (1 / 2) 1`). -/
theorem exists_isStoppingTime_hittingAfter_not_isOpen_not_isClosed :
    let B : Set ℝ := Set.Ico (1 / 2 : ℝ) 1
    MeasurableSet B ∧ ¬ IsOpen B ∧ ¬ IsClosed B ∧
      ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool))
        (P : Measure Bool) (_ : IsFiniteMeasure P) (_ : ℱ.IsRightContinuous) (_ : ℱ.IsComplete P)
        (X : ℝ≥0 → Bool → ℝ),
        ℱ 0 ≠ ℱ 1 ∧ Adapted ℱ X ∧ (∀ b, IsRightContinuous (fun t ↦ X t b)) ∧
        IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) B 0) ∧
        Function.hittingAfter (X · true) B 0 = ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) ∧
        X (1 / 2 : ℝ≥0) true ∈ B ∧
        Function.hittingAfter (X · false) B 0 = ((1 : ℝ≥0) : WithTop ℝ≥0) ∧
        X (1 : ℝ≥0) false ∉ B := by
  intro B
  have hB_meas : MeasurableSet B := measurableSet_Ico
  have hB_not_open : ¬ IsOpen B := by
    intro ho
    have hmem : (1 / 2 : ℝ) ∈ interior B := ho.interior_eq.symm ▸ ⟨le_rfl, by norm_num⟩
    rw [interior_Ico] at hmem
    exact lt_irrefl _ hmem.1
  have hB_not_closed : ¬ IsClosed B := by
    intro hc
    have hmem : (1 : ℝ) ∈ B :=
      hc.closure_eq ▸ (closure_Ico (by norm_num : (1 / 2 : ℝ) ≠ 1) ▸ ⟨by norm_num, le_rfl⟩)
    exact lt_irrefl _ hmem.2
  let q : ℝ≥0 := 1 / 4
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < q then ⊥ else ⊤
      mono' := fun s t hst ↦ by
        dsimp only
        by_cases h1 : s < q
        · rw [ite_eq_left h1]
          exact bot_le
        · have h2 : ¬ t < q := fun htq ↦ h1 (hst.trans_lt htq)
          rw [ite_eq_right h1, ite_eq_right h2]
      le' := fun _ ↦ le_top }
  let P : Measure Bool := Measure.count
  have hP_fin : IsFiniteMeasure P := inferInstance
  have hℱ_rc : ℱ.IsRightContinuous := by
    refine ⟨fun t ↦ ?_⟩
    by_cases ht : t < q
    · have hmid1 : t < (t + q) / 2 := by
        rw [← NNReal.coe_lt_coe] at ht ⊢; push_cast; linarith
      have hmid2 : (t + q) / 2 < q := by
        rw [← NNReal.coe_lt_coe] at ht ⊢; push_cast; linarith
      have hle : ℱ.rightCont t ≤ ℱ ((t + q) / 2) := by
        rw [ℱ.rightCont_eq]
        exact iInf₂_le ((t + q) / 2) hmid1
      have hFu : ℱ ((t + q) / 2) = ⊥ := ite_eq_left hmid2
      have hFt : ℱ t = ⊥ := ite_eq_left ht
      rwa [hFu, ← hFt] at hle
    · have hFt : ℱ t = ⊤ := ite_eq_right ht
      rw [hFt]
      exact le_top
  have hℱ_comp : ℱ.IsComplete P := by
    refine ⟨fun s hs t ↦ ?_⟩
    have hempty : s = ∅ := Measure.count_eq_zero_iff.mp hs
    subst hempty
    exact @MeasurableSet.empty Bool (ℱ t)
  let X : ℝ≥0 → Bool → ℝ := fun t b ↦
    if t < q then 0 else if b then (t : ℝ) else 2 - (t : ℝ)
  have hℱ_ne : ℱ 0 ≠ ℱ 1 := by
    intro heq
    have h0q : (0 : ℝ≥0) < q := by rw [← NNReal.coe_lt_coe]; norm_num [q]
    have h1q : ¬ ((1 : ℝ≥0) < q) := by rw [not_lt, ← NNReal.coe_le_coe]; norm_num [q]
    have h0 : ℱ 0 = ⊥ := ite_eq_left h0q
    have h1 : ℱ 1 = ⊤ := ite_eq_right h1q
    have htrue : MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool) := by
      rw [← h0, heq, h1]; trivial
    rcases MeasurableSpace.measurableSet_bot_iff.mp htrue with hem | huniv
    · exact (singleton_nonempty true).ne_empty hem
    · have hf : false ∈ ({true} : Set Bool) := huniv ▸ mem_univ false; simp at hf
  have hX_adap : Adapted ℱ X := fun t ↦ by
    by_cases ht : t < q
    · have hFt : ℱ t = ⊥ := ite_eq_left ht
      have hXt : X t = fun _ ↦ (0 : ℝ) := funext fun _ ↦ ite_eq_left ht
      rw [hFt, hXt]
      exact @measurable_const ℝ Bool _ ⊥ 0
    · have hFt : ℱ t = ⊤ := ite_eq_right ht
      rw [hFt]
      exact fun _ _ ↦ trivial
  have hX_rc (b : Bool) : IsRightContinuous (fun t ↦ X t b) := fun t ↦ by
    by_cases ht : t < q
    · have hev : (fun s ↦ X s b) =ᶠ[𝓝[>] t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
        exact ite_eq_left hs
      exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev (ite_eq_left ht)
    · let g : ℝ≥0 → ℝ := fun s ↦ if b then (s : ℝ) else 2 - (s : ℝ)
      have hg : Continuous g := by
        cases b
        · exact (continuous_const (y := (2 : ℝ))).sub NNReal.continuous_coe
        · exact NNReal.continuous_coe
      have hev : (fun s ↦ X s b) =ᶠ[𝓝[>] t] g := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        exact ite_eq_right fun hsq ↦ ht (hs.trans hsq)
      exact hg.continuousWithinAt.congr_of_eventuallyEq hev (ite_eq_right ht)
  have hstop : IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) B 0) :=
    hX_adap.isStoppingTime_hittingAfter_of_measurableSet P hX_rc hB_meas 0
  have hX_true_mem : X (1 / 2 : ℝ≥0) true ∈ B := by
    have hnq : ¬ ((1 / 2 : ℝ≥0) < q) := by
      rw [not_lt, ← NNReal.coe_le_coe]; norm_num [q]
    have hval : X (1 / 2 : ℝ≥0) true = 1 / 2 := by
      change (if (1 / 2 : ℝ≥0) < q then 0 else if true then ((1 / 2 : ℝ≥0) : ℝ) else _) = _
      rw [ite_eq_right hnq]
      norm_num
    rw [hval]
    exact ⟨le_rfl, by norm_num⟩
  have hhit_true : Function.hittingAfter (X · true) B 0 = ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) := by
    refine le_antisymm
      (Function.hittingAfter_le_of_mem (f := (X · true)) (A := B) (t₀ := 0) (t := 1 / 2)
        zero_le hX_true_mem) ?_
    rw [← not_lt, Function.hittingAfter_lt_iff]
    rintro ⟨s, ⟨_, hs_lt⟩, hsB⟩
    have hs_real : (s : ℝ) < 1 / 2 := by exact_mod_cast hs_lt
    by_cases hsq : s < q
    · have hxs : X s true = 0 := ite_eq_left hsq
      rw [hxs] at hsB
      linarith [hsB.1]
    · have hxs : X s true = (s : ℝ) := ite_eq_right hsq
      rw [hxs] at hsB
      linarith [hsB.1]
  have hX_false_nmem : X (1 : ℝ≥0) false ∉ B := by
    have hnq : ¬ ((1 : ℝ≥0) < q) := by
      rw [not_lt, ← NNReal.coe_le_coe]; norm_num [q]
    have hval : X (1 : ℝ≥0) false = 1 := by
      change (if (1 : ℝ≥0) < q then 0 else if false then _ else 2 - ((1 : ℝ≥0) : ℝ)) = 1
      rw [ite_eq_right hnq]
      norm_num
    rw [hval]
    intro hmem
    exact lt_irrefl (1 : ℝ) hmem.2
  have hhit_false : Function.hittingAfter (X · false) B 0 = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · rw [← not_lt]
      intro hgt
      cases hτ : Function.hittingAfter (X · false) B 0 with
      | top =>
        have hnq54 : ¬ ((5 / 4 : ℝ≥0) < q) := by
          rw [not_lt, ← NNReal.coe_le_coe]; norm_num [q]
        have hmem54 : X (5 / 4 : ℝ≥0) false ∈ B := by
          have hval : X (5 / 4 : ℝ≥0) false = 2 - 5 / 4 := by
            change (if (5 / 4 : ℝ≥0) < q then 0 else
              if false then _ else 2 - ((5 / 4 : ℝ≥0) : ℝ)) = _
            rw [ite_eq_right hnq54]
            norm_num
          rw [hval]
          exact ⟨by norm_num, by norm_num⟩
        have hle54 :=
          Function.hittingAfter_le_of_mem (f := (X · false)) (A := B) (t₀ := 0) (t := 5 / 4)
            zero_le hmem54
        rw [hτ] at hle54
        exact WithTop.coe_ne_top (top_le_iff.mp hle54)
      | coe r =>
        have h1r : (1 : ℝ≥0) < r := WithTop.coe_lt_coe.mp (hτ ▸ hgt)
        have hr_real : (1 : ℝ) < (r : ℝ) := by exact_mod_cast h1r
        let s : ℝ≥0 := min (5 / 4 : ℝ≥0) ((1 + r) / 2)
        have hhalf_coe : (((1 + r) / 2 : ℝ≥0) : ℝ) = (1 + (r : ℝ)) / 2 := by
          push_cast; rfl
        have h1s : (1 : ℝ) < (s : ℝ) := by
          simp only [s, NNReal.coe_min, hhalf_coe]
          exact lt_min (by norm_num) (by linarith)
        have hs54 : (s : ℝ) ≤ 5 / 4 := by
          have hle : s ≤ (5 / 4 : ℝ≥0) := min_le_left _ _
          exact_mod_cast hle
        have hsr : s < r := by
          rw [← NNReal.coe_lt_coe]
          refine (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans_lt ?_
          rw [hhalf_coe]; linarith
        have hnq : ¬ (s < q) := by
          rw [not_lt, ← NNReal.coe_le_coe]
          have hq_val : (q : ℝ) = 1 / 4 := by norm_num [q]
          linarith
        have hsB : X s false ∈ B := by
          have hval : X s false = 2 - (s : ℝ) := by
            change (if s < q then 0 else if false then _ else 2 - (s : ℝ)) = 2 - (s : ℝ)
            rw [ite_eq_right hnq]
            rfl
          rw [hval]
          exact ⟨by linarith, by linarith⟩
        have hle_s :=
          Function.hittingAfter_le_of_mem (f := (X · false)) (A := B) (t₀ := 0) (t := s)
            zero_le hsB
        rw [hτ] at hle_s
        exact (WithTop.coe_lt_coe.mpr hsr).not_ge hle_s
    · rw [← not_lt, Function.hittingAfter_lt_iff]
      rintro ⟨s, ⟨_, hs_lt⟩, hsB⟩
      have hs_real : (s : ℝ) < 1 := by exact_mod_cast hs_lt
      by_cases hsq : s < q
      · have hxs : X s false = 0 := ite_eq_left hsq
        rw [hxs] at hsB
        linarith [hsB.1]
      · have hxs : X s false = 2 - (s : ℝ) := by
          change (if s < q then 0 else if false then _ else 2 - (s : ℝ)) = 2 - (s : ℝ)
          rw [ite_eq_right hsq]
          rfl
        rw [hxs] at hsB
        linarith [hsB.2]
  exact ⟨hB_meas, hB_not_open, hB_not_closed, ℱ, P, hP_fin, hℱ_rc, hℱ_comp, X,
    hℱ_ne, hX_adap, hX_rc, hstop, hhit_true, hX_true_mem, hhit_false, hX_false_nmem⟩

/-- **Sharpness of `[ℱ.IsRightContinuous]` in the Borel début theorem**: on `Bool` with the finite
counting measure `P` and the `P`-complete filtration `ℱ 0 = ⊥`, `ℱ t = ⊤` (`t > 0`), the
continuous `ℱ`-adapted process `X t b = if b then t else -t` and open Borel target `Ioi (0 : ℝ)`
satisfy every hypothesis of `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_measurableSet`
except filtration right-continuity, yet `fun ω ↦ Function.hittingAfter (X · ω) (Ioi 0) 0` is
**not** an `ℱ`-stopping time. -/
theorem exists_not_isStoppingTime_hittingAfter_of_not_isRightContinuous :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool))
      (P : Measure Bool) (_ : IsFiniteMeasure P) (_ : ℱ.IsComplete P)
      (X : ℝ≥0 → Bool → ℝ),
      ¬ ℱ.IsRightContinuous ∧ Adapted ℱ X ∧ (∀ b, Continuous (fun t ↦ X t b)) ∧
      (∀ b, IsRightContinuous (fun t ↦ X t b)) ∧
      ¬ IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) (Set.Ioi (0 : ℝ)) 0) := by
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t = 0 then ⊥ else ⊤
      mono' := fun s t hst ↦ by
        dsimp only
        by_cases h1 : s = 0
        · rw [ite_eq_left h1]; exact bot_le
        · have h2 : t ≠ 0 := fun ht0 ↦ h1 (le_antisymm (ht0 ▸ hst) zero_le)
          rw [ite_eq_right h1, ite_eq_right h2]
      le' := fun _ ↦ le_top }
  let P : Measure Bool := Measure.count
  have hP_fin : IsFiniteMeasure P := inferInstance
  have hℱ_comp : ℱ.IsComplete P := by
    refine ⟨fun s hs t ↦ ?_⟩
    have hempty : s = ∅ := Measure.count_eq_zero_iff.mp hs
    subst hempty
    exact @MeasurableSet.empty Bool (ℱ t)
  have hnot_bot_true : ¬ MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool) := by
    intro h
    rcases MeasurableSpace.measurableSet_bot_iff.mp h with hem | huniv
    · exact (singleton_nonempty true).ne_empty hem
    · have hf : false ∈ ({true} : Set Bool) := huniv ▸ mem_univ false; simp at hf
  have hF0 : ℱ 0 = ⊥ := ite_eq_left rfl
  have hℱ_not_rc : ¬ ℱ.IsRightContinuous := by
    intro hrc
    have hmem_rc : MeasurableSet[ℱ.rightCont 0] ({true} : Set Bool) := by
      rw [ℱ.rightCont_eq]
      refine MeasurableSpace.measurableSet_iInf.mpr fun u ↦
        MeasurableSpace.measurableSet_iInf.mpr fun (hu : 0 < u) ↦ ?_
      have hFu : ℱ u = ⊤ := ite_eq_right hu.ne'
      rw [hFu]; trivial
    have hmem_0 : MeasurableSet[ℱ 0] ({true} : Set Bool) := hrc.eq ▸ hmem_rc
    exact hnot_bot_true (hF0 ▸ hmem_0)
  let X : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then (t : ℝ) else -(t : ℝ)
  have hX_adap : Adapted ℱ X := fun t ↦ by
    by_cases ht : t = 0
    · subst ht
      have hX0 : X 0 = fun _ ↦ (0 : ℝ) := by ext b; cases b <;> simp [X]
      rw [hF0, hX0]
      exact @measurable_const ℝ Bool _ ⊥ 0
    · have hFt : ℱ t = ⊤ := ite_eq_right ht
      rw [hFt]
      exact fun _ _ ↦ trivial
  have hX_cont (b : Bool) : Continuous (fun t ↦ X t b) := by
    cases b
    · exact NNReal.continuous_coe.neg
    · exact NNReal.continuous_coe
  have hX_rc (b : Bool) : IsRightContinuous (fun t ↦ X t b) := fun t ↦
    (hX_cont b).continuousWithinAt
  have hhit_true : Function.hittingAfter (X · true) (Set.Ioi (0 : ℝ)) 0 =
      ((0 : ℝ≥0) : WithTop ℝ≥0) := by
    refine le_antisymm ?_ (Function.le_hittingAfter fun _ hs _ ↦ WithTop.coe_le_coe.mpr hs)
    rw [← not_lt]
    intro hpos
    cases hτ : Function.hittingAfter (X · true) (Set.Ioi (0 : ℝ)) 0 with
    | top =>
      have hle1 := Function.hittingAfter_le_of_mem (f := (X · true)) (A := Set.Ioi (0 : ℝ))
        (t₀ := 0) (t := 1) zero_le (by simp [X])
      rw [hτ] at hle1
      exact WithTop.coe_ne_top (top_le_iff.mp hle1)
    | coe r =>
      have hr : (0 : ℝ≥0) < r := WithTop.coe_lt_coe.mp (hτ ▸ hpos)
      have hs_pos : (0 : ℝ) < ((r / 2 : ℝ≥0) : ℝ) := by
        have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        push_cast; linarith
      have hsr : r / 2 < r := by
        have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        rw [← NNReal.coe_lt_coe]; push_cast; linarith
      have hle_half := Function.hittingAfter_le_of_mem (f := (X · true)) (A := Set.Ioi (0 : ℝ))
        (t₀ := 0) (t := r / 2) zero_le (by simpa [X, mem_Ioi] using hs_pos)
      rw [hτ] at hle_half
      exact (WithTop.coe_lt_coe.mpr hsr).not_ge hle_half
  have hhit_false : Function.hittingAfter (X · false) (Set.Ioi (0 : ℝ)) 0 = ⊤ := by
    rw [Function.hittingAfter_eq_top_iff]
    intro s _
    simp only [X, Bool.false_eq_true, ↓reduceIte, mem_Ioi, not_lt]
    exact neg_nonpos.mpr s.coe_nonneg
  have hnot_stop :
      ¬ IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) (Set.Ioi (0 : ℝ)) 0) := by
    intro hst
    have h0 := hst 0
    have hset :
        {b : Bool | Function.hittingAfter (X · b) (Set.Ioi (0 : ℝ)) 0 ≤
          ((0 : ℝ≥0) : WithTop ℝ≥0)} = {true} := by
      ext b
      cases b <;> simp [hhit_true, hhit_false]
    rw [hset, hF0] at h0
    exact hnot_bot_true h0
  exact ⟨ℱ, P, hP_fin, hℱ_comp, X, hℱ_not_rc, hX_adap, hX_cont, hX_rc, hnot_stop⟩

end Witnesses

end MeasureTheory
