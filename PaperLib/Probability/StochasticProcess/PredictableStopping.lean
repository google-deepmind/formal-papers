module

public import PaperLib.Probability.StochasticProcess.Optional.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Predictable and Announced Stopping Times and Open-Set Hitting Times

This module develops predictable and announced stopping times
(`MeasureTheory.IsPredictableStoppingTime`, `MeasureTheory.IsAnnouncedStoppingTime`), proves that
every predictable stopping time is automatically a stopping time via fixed-time predictable slice
measurability (`MeasureTheory.measurableSet_slice_of_predictable`), establishes the four-way
`List.TFAE` equivalence across closed upper rays, strict initial intervals, graphs, and indicator
processes, proves announcing-sequence sufficiency, shifted stopping-time predictability `τ + δ`
(`0 < δ`) on `ℝ≥0`, lattice and countable-supremum closure (`min`, `max`, `iSup`), and discrete
previsibility on `ℕ`, and establishes the universal dense-set hitting identity and
`Filtration.rightCont`-stopping-time measurability of open-set hitting times `hittingAfter X U a`
for right-continuous adapted processes without assuming `NoMaxOrder`.

## Main declarations

* `MeasureTheory.measurableSet_slice_of_predictable`,
  `MeasureTheory.IsPredictableStoppingTime`,
  `MeasureTheory.IsPredictableStoppingTime.isStoppingTime`,
  `MeasureTheory.isPredictableStoppingTime_iff_isPredictable_indicator`,
  `MeasureTheory.isPredictableStoppingTime_iff_stochasticIntervalIio`,
  `MeasureTheory.IsStoppingTime.isPredictableStoppingTime_iff_measurableSet_stochasticGraph`,
  `MeasureTheory.IsStoppingTime.tfae_isPredictableStoppingTime`,
  `MeasureTheory.IsPredictableStoppingTime.min`,
  `MeasureTheory.IsPredictableStoppingTime.max`,
  `MeasureTheory.IsPredictableStoppingTime.iSup`.
* `MeasureTheory.IsAnnouncedStoppingTime`,
  `MeasureTheory.IsAnnouncedStoppingTime.isStoppingTime`,
  `MeasureTheory.IsAnnouncedStoppingTime.isPredictableStoppingTime`,
  `MeasureTheory.isAnnouncedStoppingTime_const_nnreal`,
  `MeasureTheory.isAnnouncedStoppingTime_top_nnreal`,
  `MeasureTheory.IsStoppingTime.isAnnouncedStoppingTime_add_pos_nnreal`,
  `MeasureTheory.IsStoppingTime.isPredictableStoppingTime_add_pos_nnreal`,
  `MeasureTheory.isPredictableStoppingTime_nat_iff`,
  `MeasureTheory.exists_isStoppingTime_not_isPredictableStoppingTime`.
* `MeasureTheory.hittingAfter_lt_eq_empty_of_le`,
  `MeasureTheory.hittingAfter_lt_eq_biUnion_of_dense_of_isOpen`,
  `MeasureTheory.hittingAfter_lt_iff_countable_of_isOpen_of_isRightContinuous`,
  `MeasureTheory.Adapted.measurableSet_hittingAfter_lt_of_isOpen`,
  `MeasureTheory.Adapted.isStoppingTime_rightCont_hittingAfter_of_isOpen`,
  `MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_isOpen`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace MeasureTheory

/-! ### Predictable stopping times, slice measurability, and four-way characterization -/

section PredictableStoppingTimes

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- Every fixed-time slice `{ω | (t, ω) ∈ s}` of a predictable set `s ∈ ℱ.predictable` belongs to
`ℱ t`, unconditionally on any bottomed preorder. -/
theorem measurableSet_slice_of_predictable [Preorder ι] [OrderBot ι]
    {ℱ : Filtration ι m} {s : Set (ι × Ω)} (hs : MeasurableSet[ℱ.predictable] s) (t : ι) :
    MeasurableSet[ℱ t] {ω | (t, ω) ∈ s} := by
  let : MeasurableSpace Ω := ℱ t
  have hmeas : Measurable[ℱ t, ℱ.predictable] (Prod.mk t) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
    · rw [MeasurableSpace.map_def]
      by_cases ht : t = ⊥
      · subst ht
        have : Prod.mk (⊥ : ι) ⁻¹' ({⊥} ×ˢ A) = A := by ext ω; simp
        rw [this]; exact hA
      · have : Prod.mk t ⁻¹' ({⊥} ×ˢ A) = ∅ := by ext ω; simp [ht]
        rw [this]; exact MeasurableSet.empty
    · rw [MeasurableSpace.map_def]
      by_cases hit : i < t
      · have : Prod.mk t ⁻¹' (Ioi i ×ˢ A) = A := by ext ω; simp [hit]
        rw [this]; exact ℱ.mono hit.le _ hA
      · have : Prod.mk t ⁻¹' (Ioi i ×ˢ A) = ∅ := by ext ω; simp [hit]
        rw [this]; exact MeasurableSet.empty
  exact hmeas hs

/-- A random time `τ : Ω → WithTop ι` is a **predictable stopping time** with respect to `ℱ` when
its closed upper stochastic ray `⟦τ, ∞⟦ = stochasticIntervalIci τ` belongs to the predictable
σ-algebra `ℱ.predictable`. -/
def IsPredictableStoppingTime [Preorder ι] [OrderBot ι] (ℱ : Filtration ι m)
    (τ : Ω → WithTop ι) : Prop :=
  MeasurableSet[ℱ.predictable] (stochasticIntervalIci τ)

section PreorderPredictableStopping

variable [Preorder ι] [OrderBot ι] {ℱ : Filtration ι m} {τ : Ω → WithTop ι}

/-- Definitional expansion of `IsPredictableStoppingTime`. -/
theorem isPredictableStoppingTime_def (ℱ : Filtration ι m) (τ : Ω → WithTop ι) :
    IsPredictableStoppingTime ℱ τ = MeasurableSet[ℱ.predictable] (stochasticIntervalIci τ) := rfl

/-- Equivalence characterization of `IsPredictableStoppingTime`. -/
@[simp, grind =]
theorem isPredictableStoppingTime_iff :
    IsPredictableStoppingTime ℱ τ ↔ MeasurableSet[ℱ.predictable] (stochasticIntervalIci τ) := .rfl

/-- For a predictable stopping time `τ`, `⟦τ, ∞⟦` is predictable. -/
theorem IsPredictableStoppingTime.measurableSet_predictable_stochasticIntervalIci
    (hτ : IsPredictableStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] (stochasticIntervalIci τ) := hτ

/-- **Every predictable stopping time is an `ℱ`-stopping time**: predictability of `⟦τ, ∞⟦`
automatically implies `{ω | τ ω ≤ t} ∈ ℱ t` for every `t : ι`. -/
theorem IsPredictableStoppingTime.isStoppingTime (hτ : IsPredictableStoppingTime ℱ τ) :
    IsStoppingTime ℱ τ := fun t ↦
  measurableSet_slice_of_predictable hτ t

/-- The constant infinite time `⊤` is a predictable stopping time. -/
theorem isPredictableStoppingTime_top (ℱ : Filtration ι m) :
    IsPredictableStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ι)) := by simp

/-- A random time `τ` is a predictable stopping time if and only if the real indicator process
`(t, ω) ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω)` is `ℱ`-predictable. -/
theorem isPredictableStoppingTime_iff_isPredictable_indicator :
    IsPredictableStoppingTime ℱ τ ↔
      ℱ.IsPredictable (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) := by
  refine ⟨fun hτ ↦ ?_, fun hind ↦ ?_⟩
  · rw [Filtration.isPredictable_iff]
    have heq : Function.uncurry
        (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) =
        (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) := by ext ⟨t, ω⟩; rfl
    rw [heq]
    exact (@measurable_const ℝ (ι × Ω) _ ℱ.predictable 1).indicator hτ
  · rw [isPredictableStoppingTime_iff]
    have hpre : Function.uncurry
        (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) ⁻¹' {(1 : ℝ)} =
        stochasticIntervalIci τ := by
      ext ⟨t, ω⟩
      by_cases hp : (t, ω) ∈ stochasticIntervalIci τ <;> simp [Function.uncurry, hp]
    exact hpre ▸ hind (measurableSet_singleton (1 : ℝ))

end PreorderPredictableStopping

/-- The constant bottom time `⊥` is a predictable stopping time. -/
theorem isPredictableStoppingTime_bot [LinearOrder ι] [OrderBot ι] (ℱ : Filtration ι m) :
    IsPredictableStoppingTime ℱ (fun _ ↦ (⊥ : WithTop ι)) := by
  rw [isPredictableStoppingTime_iff]
  exact (show stochasticIntervalIci (fun _ : Ω ↦ (⊥ : WithTop ι)) =
      ({⊥} ×ˢ univ) ∪ (Ioi (⊥ : ι) ×ˢ univ) by
      ext ⟨t, _⟩; simp [bot_lt_iff_ne_bot, Classical.em]) ▸
    (measurableSet_predictable_singleton_bot_prod .univ).union
      (measurableSet_predictable_Ioi_prod .univ)

namespace IsPredictableStoppingTime

variable [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- For a predictable stopping time `τ` on a linear order, `⟦0, τ⟦` is predictable. -/
theorem measurableSet_predictable_stochasticIntervalIio (hτ : IsPredictableStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] (stochasticIntervalIio τ) :=
  compl_stochasticIntervalIci τ ▸ hτ.measurableSet_predictable_stochasticIntervalIci.compl

/-- Pointwise minimum of two predictable stopping times is a predictable stopping time. -/
protected theorem min (hσ : IsPredictableStoppingTime ℱ σ) (hτ : IsPredictableStoppingTime ℱ τ) :
    IsPredictableStoppingTime ℱ (fun ω ↦ min (σ ω) (τ ω)) := by
  rw [isPredictableStoppingTime_iff]
  exact (show stochasticIntervalIci (fun ω ↦ min (σ ω) (τ ω)) =
      stochasticIntervalIci σ ∪ stochasticIntervalIci τ by ext p; simp [min_le_iff]) ▸
    hσ.measurableSet_predictable_stochasticIntervalIci.union
      hτ.measurableSet_predictable_stochasticIntervalIci

/-- Pointwise maximum of two predictable stopping times is a predictable stopping time. -/
protected theorem max (hσ : IsPredictableStoppingTime ℱ σ) (hτ : IsPredictableStoppingTime ℱ τ) :
    IsPredictableStoppingTime ℱ (fun ω ↦ max (σ ω) (τ ω)) := by
  rw [isPredictableStoppingTime_iff]
  exact (show stochasticIntervalIci (fun ω ↦ max (σ ω) (τ ω)) =
      stochasticIntervalIci σ ∩ stochasticIntervalIci τ by ext p; simp [max_le_iff]) ▸
    hσ.measurableSet_predictable_stochasticIntervalIci.inter
      hτ.measurableSet_predictable_stochasticIntervalIci

end IsPredictableStoppingTime

/-- Closure of predictable stopping times under countable suprema `ω ↦ ⨆ n, τ n ω` on any
conditionally complete bottomed linear order (`WithTop ι` is a complete linear order). -/
protected theorem IsPredictableStoppingTime.iSup {κ : Type*} [Countable κ]
    [ConditionallyCompleteLinearOrderBot ι] {ℱ : Filtration ι m} {τ : κ → Ω → WithTop ι}
    (hτ : ∀ n, IsPredictableStoppingTime ℱ (τ n)) :
    IsPredictableStoppingTime ℱ (fun ω ↦ ⨆ n, τ n ω) := by
  rw [isPredictableStoppingTime_iff]
  exact (show stochasticIntervalIci (fun ω ↦ ⨆ n, τ n ω) = ⋂ n, stochasticIntervalIci (τ n) by
    ext p; simp [iSup_le_iff]) ▸
    MeasurableSet.iInter fun n ↦ (hτ n).measurableSet_predictable_stochasticIntervalIci

/-- On a linear order, a random time `τ` is a predictable stopping time if and only if its strict
initial interval `⟦0, τ⟦` is predictable. -/
theorem isPredictableStoppingTime_iff_stochasticIntervalIio
    [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} {τ : Ω → WithTop ι} :
    IsPredictableStoppingTime ℱ τ ↔ MeasurableSet[ℱ.predictable] (stochasticIntervalIio τ) :=
  ⟨fun h ↦ h.measurableSet_predictable_stochasticIntervalIio, fun hIio ↦ by
    rw [isPredictableStoppingTime_iff]; exact compl_stochasticIntervalIio τ ▸ hIio.compl⟩

section Characterizations

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {ℱ : Filtration ι m} {τ : Ω → WithTop ι}

/-- For any predictable stopping time `τ`, its graph `⟦τ⟧` is predictable. -/
theorem IsPredictableStoppingTime.measurableSet_predictable_stochasticGraph
    (hτ : IsPredictableStoppingTime ℱ τ) : MeasurableSet[ℱ.predictable] (stochasticGraph τ) :=
  stochasticGraph_eq_inter τ ▸ hτ.measurableSet_predictable_stochasticIntervalIci.inter
    hτ.isStoppingTime.measurableSet_predictable_stochasticIntervalIic

/-- A stopping time `τ` is predictable if and only if its graph `⟦τ⟧` is predictable. -/
theorem IsStoppingTime.isPredictableStoppingTime_iff_measurableSet_stochasticGraph
    (hτ : IsStoppingTime ℱ τ) :
    IsPredictableStoppingTime ℱ τ ↔ MeasurableSet[ℱ.predictable] (stochasticGraph τ) :=
  ⟨fun h ↦ h.measurableSet_predictable_stochasticGraph, fun hgraph ↦ by
    rw [isPredictableStoppingTime_iff]
    exact stochasticIntervalIci_eq_union_stochasticGraph τ ▸
      hτ.measurableSet_predictable_stochasticIntervalIoi.union hgraph⟩

/-- **Four-way `TFAE` characterization of predictable stopping times**: for any `ℱ`-stopping time
`τ` on a second-countable bottomed linear order, the following are equivalent:
1. `IsPredictableStoppingTime ℱ τ` (`⟦τ, ∞⟦ ∈ ℱ.predictable`);
2. `MeasurableSet[ℱ.predictable] (stochasticIntervalIio τ)` (`⟦0, τ⟦ ∈ ℱ.predictable`);
3. `MeasurableSet[ℱ.predictable] (stochasticGraph τ)` (`⟦τ⟧ ∈ ℱ.predictable`);
4. `ℱ.IsPredictable (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω))`. -/
theorem IsStoppingTime.tfae_isPredictableStoppingTime (hτ : IsStoppingTime ℱ τ) :
    List.TFAE
      [IsPredictableStoppingTime ℱ τ,
       MeasurableSet[ℱ.predictable] (stochasticIntervalIio τ),
       MeasurableSet[ℱ.predictable] (stochasticGraph τ),
       ℱ.IsPredictable
         (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ (1 : ℝ)) (t, ω))] := by
  tfae_have 1 ↔ 2 := isPredictableStoppingTime_iff_stochasticIntervalIio
  tfae_have 1 ↔ 3 := hτ.isPredictableStoppingTime_iff_measurableSet_stochasticGraph
  tfae_have 1 ↔ 4 := isPredictableStoppingTime_iff_isPredictable_indicator
  tfae_finish

end Characterizations

/-! ### Announcing sequences, shifted stopping times on `ℝ≥0`, and discrete previsibility -/

section Announced

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]

/-- A random time `τ : Ω → WithTop ι` is **announced** when a pointwise nondecreasing sequence of
stopping times converges pointwise to `τ` and stays strictly below `τ` wherever `⊥ < τ ω`. -/
def IsAnnouncedStoppingTime (ℱ : Filtration ι m) (τ : Ω → WithTop ι) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (σ n)) ∧ (∀ ω, Monotone (fun n ↦ σ n ω)) ∧
    (∀ n ω, ⊥ < τ ω → σ n ω < τ ω) ∧ (∀ ω, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω)))

/-- Definitional expansion of `IsAnnouncedStoppingTime`. -/
theorem isAnnouncedStoppingTime_def (ℱ : Filtration ι m) (τ : Ω → WithTop ι) :
    IsAnnouncedStoppingTime ℱ τ =
      ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (σ n)) ∧ (∀ ω, Monotone (fun n ↦ σ n ω)) ∧
        (∀ n ω, ⊥ < τ ω → σ n ω < τ ω) ∧ (∀ ω, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω))) := rfl

/-- Equivalence characterization of `IsAnnouncedStoppingTime`. -/
@[simp, grind =]
theorem isAnnouncedStoppingTime_iff {ℱ : Filtration ι m} {τ : Ω → WithTop ι} :
    IsAnnouncedStoppingTime ℱ τ ↔
      ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (σ n)) ∧ (∀ ω, Monotone (fun n ↦ σ n ω)) ∧
        (∀ n ω, ⊥ < τ ω → σ n ω < τ ω) ∧ (∀ ω, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω))) := .rfl

/-- The constant bottom time `⊥` is an announced stopping time. -/
theorem isAnnouncedStoppingTime_bot (ℱ : Filtration ι m) :
    IsAnnouncedStoppingTime ℱ (fun _ ↦ (⊥ : WithTop ι)) :=
  ⟨fun _ _ ↦ (⊥ : ι), fun _ ↦ isStoppingTime_const ℱ ⊥, fun _ ↦ monotone_const,
    fun _ _ h ↦ False.elim (lt_irrefl (⊥ : WithTop ι) h), fun _ ↦ tendsto_const_nhds⟩

/-- Every announced random time is automatically a stopping time on the **raw** filtration `ℱ`. -/
theorem IsAnnouncedStoppingTime.isStoppingTime {ℱ : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsAnnouncedStoppingTime ℱ τ) : IsStoppingTime ℱ τ := by
  obtain ⟨σ, hσ, hmono, _, htend⟩ := hτ; intro t
  exact (show {ω | τ ω ≤ t} = ⋂ n, {ω | σ n ω ≤ t} by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h n ↦
      (ge_of_tendsto (htend ω) (eventually_atTop.mpr ⟨n, fun _ hk ↦ hmono ω hk⟩)).trans h,
      le_of_tendsto' (htend ω)⟩) ▸ MeasurableSet.iInter fun n ↦ hσ n t

/-- Every announced random time is a predictable stopping time on any second-countable bottomed
linear order, without requiring right-continuity or completeness of `ℱ`. -/
theorem IsAnnouncedStoppingTime.isPredictableStoppingTime [SecondCountableTopology ι]
    {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsAnnouncedStoppingTime ℱ τ) :
    IsPredictableStoppingTime ℱ τ := by
  rw [isPredictableStoppingTime_iff]
  have hst := hτ.isStoppingTime; obtain ⟨σ, hσ, _, hlt, htend⟩ := hτ
  exact (show stochasticIntervalIci τ = ({⊥} ×ˢ {ω | τ ω ≤ ↑(⊥ : ι)}) ∪
      (Ioi ⊥ ×ˢ {ω | τ ω ≤ ↑(⊥ : ι)}) ∪ (Ioi ⊥ ×ˢ univ ∩ ⋂ n, stochasticIntervalIoi (σ n)) by
    ext p; simp only [mem_stochasticIntervalIci, mem_union, mem_prod, mem_singleton_iff,
      mem_ofPred_eq, mem_Ioi, bot_lt_iff_ne_bot, mem_inter_iff, mem_univ, and_true, mem_iInter,
      mem_stochasticIntervalIoi]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.elim
      (fun ⟨_, hb⟩ ↦ hb.trans (WithTop.coe_le_coe.mpr bot_le))
      (fun ⟨_, hb⟩ ↦ hb.trans (WithTop.coe_le_coe.mpr bot_le)))
      fun ⟨_, hall⟩ ↦ le_of_tendsto' (htend p.2) fun n ↦ (hall n).le⟩
    by_cases hbot : τ p.2 ≤ (⊥ : ι)
    · exact if hp0 : p.1 = ⊥ then Or.inl (Or.inl ⟨hp0, hbot⟩) else Or.inl (Or.inr ⟨hp0, hbot⟩)
    · have hpos : (⊥ : WithTop ι) < τ p.2 := by simpa only [WithTop.coe_bot, not_le] using hbot
      exact Or.inr ⟨fun hp0 ↦ hbot (hp0 ▸ hp), fun n ↦ (hlt n p.2 hpos).trans_le hp⟩) ▸
    ((measurableSet_predictable_singleton_bot_prod (hst ⊥)).union
      (measurableSet_predictable_Ioi_prod (hst ⊥))).union
      ((measurableSet_predictable_Ioi_prod .univ).inter
        (.iInter fun n ↦ (hσ n).measurableSet_predictable_stochasticIntervalIoi))

namespace IsAnnouncedStoppingTime

/-- Pointwise minimum of two announced stopping times is an announced stopping time. -/
protected theorem min {ℱ : Filtration ι m} {τ₁ τ₂ : Ω → WithTop ι}
    (h₁ : IsAnnouncedStoppingTime ℱ τ₁) (h₂ : IsAnnouncedStoppingTime ℱ τ₂) :
    IsAnnouncedStoppingTime ℱ (fun ω ↦ min (τ₁ ω) (τ₂ ω)) := by
  obtain ⟨σ₁, hσ₁, hm₁, hlt₁, ht₁⟩ := h₁; obtain ⟨σ₂, hσ₂, hm₂, hlt₂, ht₂⟩ := h₂
  refine ⟨fun n ω ↦ min (σ₁ n ω) (σ₂ n ω), fun n ↦ (hσ₁ n).min (hσ₂ n), fun ω _ _ h ↦
    min_le_min (hm₁ ω h) (hm₂ ω h), fun n ω hp ↦ lt_min_iff.mpr
      ⟨(min_le_left _ _).trans_lt (hlt₁ n ω (lt_min_iff.mp hp).1),
       (min_le_right _ _).trans_lt (hlt₂ n ω (lt_min_iff.mp hp).2)⟩, fun ω ↦ (ht₁ ω).min (ht₂ ω)⟩

/-- Pointwise maximum of two announced stopping times is an announced stopping time. -/
protected theorem max {ℱ : Filtration ι m} {τ₁ τ₂ : Ω → WithTop ι}
    (h₁ : IsAnnouncedStoppingTime ℱ τ₁) (h₂ : IsAnnouncedStoppingTime ℱ τ₂) :
    IsAnnouncedStoppingTime ℱ (fun ω ↦ max (τ₁ ω) (τ₂ ω)) := by
  obtain ⟨σ₁, hσ₁, hm₁, hlt₁, ht₁⟩ := h₁; obtain ⟨σ₂, hσ₂, hm₂, hlt₂, ht₂⟩ := h₂
  refine ⟨fun n ω ↦ max (σ₁ n ω) (σ₂ n ω), fun n ↦ (hσ₁ n).max (hσ₂ n), fun ω _ _ h ↦
    max_le_max (hm₁ ω h) (hm₂ ω h), fun n ω hpos ↦ max_lt_iff.mpr ⟨?_, ?_⟩,
      fun ω ↦ (ht₁ ω).max (ht₂ ω)⟩
  · exact if h : ⊥ < τ₁ ω then (hlt₁ n ω h).trans_le (le_max_left _ _) else
      ((ge_of_tendsto (ht₁ ω) (eventually_atTop.mpr ⟨n, fun _ hk ↦ hm₁ ω hk⟩)).trans
        (le_of_not_gt h)).trans_lt hpos
  · exact if h : ⊥ < τ₂ ω then (hlt₂ n ω h).trans_le (le_max_right _ _) else
      ((ge_of_tendsto (ht₂ ω) (eventually_atTop.mpr ⟨n, fun _ hk ↦ hm₂ ω hk⟩)).trans
        (le_of_not_gt h)).trans_lt hpos

end IsAnnouncedStoppingTime
end Announced

private lemma isStoppingTime_add_const_nnreal {ℱ : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (c : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ τ ω + (c : WithTop ℝ≥0)) := fun t ↦ by
  by_cases hct : c ≤ t
  · have heq : {ω | τ ω + (c : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        {ω | τ ω ≤ ((t - c : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq]
      cases τ ω with
      | top =>
        rw [WithTop.top_add]
        exact ⟨fun h ↦ False.elim ((WithTop.coe_lt_top t).not_ge h),
          fun h ↦ False.elim ((WithTop.coe_lt_top (t - c)).not_ge h)⟩
      | coe s =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact ⟨le_tsub_of_add_le_right,
          fun hs ↦ (add_le_add_left hs c).trans_eq (tsub_add_cancel_of_le hct)⟩
    rw [heq]; exact ℱ.mono tsub_le_self _ (hτ (t - c))
  · have heq : {ω | τ ω + (c : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      cases τ ω with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe s =>
        rw [← WithTop.coe_add, WithTop.coe_lt_coe]
        exact (lt_of_not_ge hct).trans_le le_add_self
    rw [heq]; exact @MeasurableSet.empty Ω (ℱ t)

/-- Every deterministic finite time `c : ℝ≥0` is an announced stopping time. -/
theorem isAnnouncedStoppingTime_const_nnreal (ℱ : Filtration ℝ≥0 m) (c : ℝ≥0) :
    IsAnnouncedStoppingTime ℱ (fun _ ↦ (c : WithTop ℝ≥0)) := by
  by_cases hc : c = 0
  · subst hc; exact isAnnouncedStoppingTime_bot ℱ
  · refine ⟨fun n _ ↦ ((c - 1 / (n + 1 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0),
      fun n ↦ isStoppingTime_const ℱ _, fun _ _ _ hij ↦ WithTop.coe_le_coe.mpr (by gcongr),
      fun _ _ _ ↦ WithTop.coe_lt_coe.mpr (tsub_lt_self (pos_iff_ne_zero.mpr hc) (by positivity)),
      fun _ ↦ (WithTop.continuous_coe.tendsto c).comp (by
        simpa only [tsub_zero] using (tendsto_const_nhds (x := c)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))⟩

/-- The infinite time `⊤ : WithTop ℝ≥0` is announced by the deterministic horizons `n : ℝ≥0`. -/
theorem isAnnouncedStoppingTime_top_nnreal (ℱ : Filtration ℝ≥0 m) :
    IsAnnouncedStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ℝ≥0)) := by
  refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), fun n ↦ isStoppingTime_const ℱ n,
    fun _ _ _ h ↦ WithTop.coe_le_coe.mpr (Nat.cast_le.mpr h), fun _ _ _ ↦ WithTop.coe_lt_top _,
    fun _ ↦ ?_⟩
  rw [WithTop.tendsto_nhds_top_iff]; intro x; obtain ⟨N, hN⟩ := exists_nat_gt x
  exact eventually_atTop.mpr ⟨N, fun _ h ↦ WithTop.coe_lt_coe.mpr (hN.trans_le (Nat.cast_le.mpr h))⟩

/-- **Shifted stopping times `τ + δ` (`0 < δ`) on `ℝ≥0` are announced**: for any `ℱ`-stopping time
`τ` and strict positive shift `δ : ℝ≥0` (`0 < δ`), `ω ↦ τ ω + (δ : WithTop ℝ≥0)` is announced by
`min (τ + (δ - 1 / (n + 1))) n`. -/
theorem IsStoppingTime.isAnnouncedStoppingTime_add_pos_nnreal {ℱ : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {δ : ℝ≥0} (hδ : 0 < δ) :
    IsAnnouncedStoppingTime ℱ (fun ω ↦ τ ω + (δ : WithTop ℝ≥0)) := by
  let δn : ℕ → ℝ≥0 := fun n ↦ δ - 1 / (n + 1 : ℝ≥0)
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω + (δn n : WithTop ℝ≥0)) (n : ℝ≥0)
  refine ⟨σ, fun n ↦ (isStoppingTime_add_const_nnreal hτ (δn n)).min_const n,
    fun ω i j hij ↦ ?_, fun n ω _ ↦ ?_, fun ω ↦ ?_⟩
  · refine min_le_min ?_ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hij))
    have hle : δn i ≤ δn j := by dsimp [δn]; gcongr
    cases τ ω with
    | top => rw [WithTop.top_add, WithTop.top_add]
    | coe s =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      gcongr
  · dsimp only
    cases h : τ ω with
    | top =>
      have htop : σ n ω = ((n : ℝ≥0) : WithTop ℝ≥0) := by
        change min (τ ω + (δn n : WithTop ℝ≥0)) ((n : ℝ≥0) : WithTop ℝ≥0) = _
        rw [h, WithTop.top_add, min_eq_right le_top]
      rw [htop, WithTop.top_add]
      exact WithTop.coe_lt_top _
    | coe s =>
      refine (min_le_left _ _).trans_lt ?_
      rw [h, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_right (tsub_lt_self hδ (by positivity)) s
  · dsimp only
    cases h : τ ω with
    | top =>
      have heq : (fun n ↦ σ n ω) = fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0) := by
        ext n
        change min (τ ω + (δn n : WithTop ℝ≥0)) ((n : ℝ≥0) : WithTop ℝ≥0) = _
        rw [h, WithTop.top_add, min_eq_right le_top]
      rw [heq, WithTop.top_add, WithTop.tendsto_nhds_top_iff]
      intro x; obtain ⟨N, hN⟩ := exists_nat_gt x
      exact eventually_atTop.mpr
        ⟨N, fun _ hn ↦ WithTop.coe_lt_coe.mpr (hN.trans_le (Nat.cast_le.mpr hn))⟩
    | coe s =>
      obtain ⟨N, hN⟩ := exists_nat_gt (s + δ)
      have hev : (fun n ↦ σ n ω) =ᶠ[atTop] fun n ↦ ((s + δn n : ℝ≥0) : WithTop ℝ≥0) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        change min (τ ω + (δn n : WithTop ℝ≥0)) ((n : ℝ≥0) : WithTop ℝ≥0) = _
        rw [h, ← WithTop.coe_add]
        have hle_n : s + δn n ≤ (n : ℝ≥0) :=
          (add_le_add_right tsub_le_self s).trans (hN.le.trans (Nat.cast_le.mpr hn))
        exact min_eq_left (WithTop.coe_le_coe.mpr hle_n)
      rw [← WithTop.coe_add]
      exact ((WithTop.continuous_coe.tendsto (s + δ)).comp
        (tendsto_const_nhds.add (by
          simpa only [tsub_zero] using (tendsto_const_nhds (x := δ)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))))).congr' hev.symm

/-- Every strictly positively shifted stopping time `τ + δ` (`0 < δ`) on `ℝ≥0` is a predictable
stopping time. -/
theorem IsStoppingTime.isPredictableStoppingTime_add_pos_nnreal {ℱ : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {δ : ℝ≥0} (hδ : 0 < δ) :
    IsPredictableStoppingTime ℱ (fun ω ↦ τ ω + (δ : WithTop ℝ≥0)) :=
  (hτ.isAnnouncedStoppingTime_add_pos_nnreal hδ).isPredictableStoppingTime

/-- In discrete `ℕ` time, a random time `τ` is a predictable stopping time if and only if it is
previsible: `{τ ≤ 0} ∈ ℱ 0` and `{τ ≤ n + 1} ∈ ℱ n` for every `n : ℕ`. -/
theorem isPredictableStoppingTime_nat_iff {ℱ : Filtration ℕ m} {τ : Ω → WithTop ℕ} :
    IsPredictableStoppingTime ℱ τ ↔ MeasurableSet[ℱ 0] {ω | τ ω ≤ (0 : ℕ)} ∧
      ∀ n : ℕ, MeasurableSet[ℱ n] {ω | τ ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} :=
  ⟨fun hp ↦ ⟨hp.isStoppingTime 0, measurableSet_prodMk_add_one_of_predictable hp⟩,
    fun ⟨h0, hs⟩ ↦ by
      rw [isPredictableStoppingTime_iff]
      exact (show stochasticIntervalIci τ = ({0} ×ˢ {ω | τ ω ≤ (0 : ℕ)}) ∪
          ⋃ n : ℕ, {n + 1} ×ˢ {ω | τ ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} by
        ext ⟨k, ω⟩; cases k <;> simp) ▸
      (measurableSet_predictable_singleton_bot_prod h0).union
        (.iUnion fun n ↦ measurableSet_predictable_singleton_prod (hs n))⟩

/-- Nontrivial witness on `Bool` of a stopping time that is **not** a predictable stopping time. -/
theorem exists_isStoppingTime_not_isPredictableStoppingTime :
    ∃ (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (τ : Bool → WithTop ℕ),
      IsStoppingTime ℱ τ ∧ ¬ IsPredictableStoppingTime ℱ τ := by
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
      le' := fun _ ↦ le_top }
  let τ : Bool → WithTop ℕ := fun b ↦ if b then (1 : ℕ) else (2 : ℕ)
  have hnot_bot (h : MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool)) : False := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp h with hempty | huniv
    · exact (singleton_nonempty true).ne_empty hempty
    · have hf : false ∈ ({true} : Set Bool) := huniv ▸ mem_univ false; simp at hf
  refine ⟨ℱ, τ, fun | 0 => ?_ | _ + 1 => trivial, fun hp ↦ hnot_bot
    ((show {b : Bool | τ b ≤ ((0 + 1 : ℕ) : WithTop ℕ)} = {true} by ext b; cases b <;> simp [τ]) ▸
      (isPredictableStoppingTime_nat_iff.mp hp).2 0)⟩
  convert @MeasurableSet.empty Bool (ℱ 0) using 1; ext b; cases b <;> simp [τ]

end PredictableStoppingTimes

/-! ### Open-set hitting times of right-continuous adapted processes -/

section OpenHittingTimes

variable {Ω ι E : Type*} {m : MeasurableSpace Ω}

/-- When `t ≤ a`, the strict before-horizon entrance event
`{ω | Function.hittingAfter (X · ω) U a < t}` is empty. -/
theorem hittingAfter_lt_eq_empty_of_le [ConditionallyCompleteLinearOrder ι]
    (X : ι → Ω → E) (U : Set E) {a t : ι} (hta : t ≤ a) :
    {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  exact (WithTop.coe_le_coe.mpr hta).trans (Function.start_le_hittingAfter (X · ω) U a)

/-- **Strict-before-horizon dense-set identity**: on a densely ordered conditionally complete
linear order with the order topology, for every dense subset `D ⊆ ι`, open set `U ⊆ E`, right-
continuous process `X`, and `a, t : ι`, `{ω | Function.hittingAfter (X · ω) U a < t}` equals
`⋃ q ∈ D ∩ Ico a t, {ω | X q ω ∈ U}`. -/
theorem hittingAfter_lt_eq_biUnion_of_dense_of_isOpen [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι] [TopologicalSpace E]
    {X : ι → Ω → E} {U : Set E} (hU : IsOpen U)
    (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) {D : Set ι} (hD : Dense D) (a t : ι) :
    {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)} =
      ⋃ q ∈ D ∩ Ico a t, {ω | X q ω ∈ U} := by
  ext ω
  simp only [mem_ofPred_eq, Function.hittingAfter_lt_iff, mem_iUnion, mem_inter_iff]
  refine ⟨?_, fun ⟨q, ⟨_, hq⟩, hqU⟩ ↦ ⟨q, hq, hqU⟩⟩
  rintro ⟨s, ⟨has, hst⟩, hsU⟩
  have : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, hst⟩
  obtain ⟨r, hsr, hr⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hst).mp
    (Filter.inter_mem ((hc ω s) (hU.mem_nhds hsU)) (Ioo_mem_nhdsGT hst))
  obtain ⟨q, hqIoo, hqD⟩ := hD.inter_open_nonempty (Ioo s r) isOpen_Ioo (nonempty_Ioo.mpr hsr)
  exact ⟨q, ⟨hqD, has.trans hqIoo.1.le, (hr hqIoo).2.2⟩, (hr hqIoo).1⟩

/-- Without assuming `[DenselyOrdered ι]`, on any second-countable conditionally complete linear
order, strict entrance `Function.hittingAfter (X · ω) U a < t` into an open set `U` is witnessed
on a fixed countable set `S ⊆ ι` independent of `ω`. -/
theorem hittingAfter_lt_iff_countable_of_isOpen_of_isRightContinuous
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [TopologicalSpace E]
    {X : ι → Ω → E} {U : Set E} (hU : IsOpen U)
    (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) (a t : ι) :
    ∃ S : Set ι, S.Countable ∧ ∀ ω,
      (Function.hittingAfter (X · ω) U a < (t : WithTop ι) ↔
        ∃ q ∈ S ∩ Ico a t, X q ω ∈ U) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  let S : Set ι := D ∪ {s : ι | ∃ r, s ⋖ r}
  have hSc : S.Countable := hDc.union countable_setOfPred_covBy_right
  refine ⟨S, hSc, fun ω ↦ ?_⟩; rw [Function.hittingAfter_lt_iff]
  refine ⟨?_, fun ⟨q, ⟨_, hq⟩, hqU⟩ ↦ ⟨q, hq, hqU⟩⟩; rintro ⟨u, ⟨hau, hut⟩, huU⟩
  obtain ⟨v, huv, hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hut).mp
    (Filter.inter_mem ((hc ω u) (hU.mem_nhds huU)) (Ioo_mem_nhdsGT hut))
  by_cases hcov : u ⋖ v
  · exact ⟨u, ⟨Or.inr ⟨v, hcov⟩, hau, hut⟩, huU⟩
  · obtain ⟨q, hqD, huq, hqv⟩ := hDd.exists_mem_open isOpen_Ioo
      ((not_covBy_iff_exists_mem_Ioo huv).mp hcov)
    exact ⟨q, ⟨Or.inl hqD, hau.trans huq.le, (hv ⟨huq, hqv⟩).2.2⟩, (hv ⟨huq, hqv⟩).1⟩

/-- **Strict-before-horizon `ℱ t`-measurability on raw filtrations**: for any `ℱ`-adapted process
`X` with everywhere right-continuous paths on a second-countable conditionally complete linear
order and any open set `U`, `{ω | Function.hittingAfter (X · ω) U a < t} ∈ ℱ t` holds for every
`t : ι` without assuming `[DenselyOrdered ι]`, `[NoMaxOrder ι]`, or `[ℱ.IsRightContinuous]`. -/
theorem Adapted.measurableSet_hittingAfter_lt_of_isOpen
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ℱ : Filtration ι m} {X : ι → Ω → E} (hX : Adapted ℱ X)
    (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) {U : Set E} (hU : IsOpen U) (a t : ι) :
    MeasurableSet[ℱ t] {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)} := by
  obtain ⟨S, hSc, hiff⟩ := hittingAfter_lt_iff_countable_of_isOpen_of_isRightContinuous hU hc a t
  exact (show {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)} =
      ⋃ q ∈ S ∩ Ico a t, X q ⁻¹' U by
    ext ω; simpa only [mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop] using hiff ω) ▸
    MeasurableSet.biUnion (hSc.mono inter_subset_left) fun q hq ↦
      ℱ.mono hq.2.2.le _ (hX q hU.measurableSet)

/-- **Open-set hitting time is an `ℱ.rightCont`-stopping time** on any densely ordered second-
countable conditionally complete linear order (including compact time intervals `[0, T]` with a
maximum element!), without assuming `[NoMaxOrder ι]` or `[ℱ.IsRightContinuous]`. -/
theorem Adapted.isStoppingTime_rightCont_hittingAfter_of_isOpen
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [DenselyOrdered ι] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ℱ : Filtration ι m} {X : ι → Ω → E}
    (hX : Adapted ℱ X) (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {U : Set E} (hU : IsOpen U) (a : ι) :
    IsStoppingTime ℱ.rightCont (fun ω ↦ Function.hittingAfter (X · ω) U a) := by
  have hlt (t : ι) :
      MeasurableSet[ℱ.rightCont t] {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)} :=
    ℱ.le_rightCont t _ (hX.measurableSet_hittingAfter_lt_of_isOpen hc hU a t)
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous' hlt fun t ht_bot ↦ ?_
  have hmax : IsMax t := by
    rw [isMax_iff_forall_not_lt]; intro u htu
    exact (nhdsGT_neBot_of_exists_gt ⟨u, htu⟩).ne ht_bot
  by_cases hat : a ≤ t
  · have heq : {ω | Function.hittingAfter (X · ω) U a = (t : WithTop ι)} =
        {ω | Function.hittingAfter (X · ω) U a < (t : WithTop ι)}ᶜ ∩ (X t ⁻¹' U) := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt, mem_preimage]
      refine ⟨fun h ↦ ⟨h.ge, ?_⟩,
        fun ⟨hge, hXt⟩ ↦ le_antisymm (Function.hittingAfter_le_of_mem hat hXt) hge⟩
      have hle_t : Function.hittingAfter (X · ω) U a ≤ t := h.le
      have hne_top : Function.hittingAfter (X · ω) U a ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hle_t
      rw [ne_eq, Function.hittingAfter_eq_top_iff] at hne_top; push Not at hne_top
      obtain ⟨j, haj, hjU⟩ := hne_top
      rcases (hmax.isTop j).lt_or_eq with hjt | rfl
      · exact False.elim ((Function.hittingAfter_le_of_mem haj hjU).trans_lt
          (WithTop.coe_lt_coe.mpr hjt) |>.ne h)
      · exact hjU
    rw [heq]
    exact (hlt t).compl.inter (ℱ.le_rightCont t _ (hX t hU.measurableSet))
  · push Not at hat
    have heq : {ω | Function.hittingAfter (X · ω) U a = (t : WithTop ι)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact ((WithTop.coe_lt_coe.mpr hat).trans_le
        (Function.start_le_hittingAfter (X · ω) U a)).ne'
    rw [heq]; exact @MeasurableSet.empty Ω (ℱ.rightCont t)

/-- **Open-set hitting time is an `ℱ`-stopping time under `[ℱ.IsRightContinuous]`** on any densely
ordered second-countable conditionally complete linear order (without `[NoMaxOrder ι]`). -/
theorem Adapted.isStoppingTime_hittingAfter_of_isOpen
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [DenselyOrdered ι] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ℱ : Filtration ι m} [ℱ.IsRightContinuous] {X : ι → Ω → E}
    (hX : Adapted ℱ X) (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {U : Set E} (hU : IsOpen U) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) U a) :=
  Filtration.IsRightContinuous.eq (𝓕 := ℱ) ▸
    Adapted.isStoppingTime_rightCont_hittingAfter_of_isOpen hX hc hU a

end OpenHittingTimes

end MeasureTheory
