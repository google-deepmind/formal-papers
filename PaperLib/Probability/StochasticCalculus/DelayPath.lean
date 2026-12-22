module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Clamped Delay Paths and Predictable Delay Regularization

This module develops pathwise delay extensions and predictable backward-shifted regularization for
stochastic processes taking values in finite-dimensional Euclidean spaces (`EuclideanSpace ℝ d`):

1. **Clamping and pathwise delay extension**:
   `ProbabilityTheory.clampDelayTime` clamps real times into `[-(τ : ℝ), 0]`, and
   `ProbabilityTheory.extendedDelayPath` splices a continuous initial path
   `ξ ∈ C(Set.Icc (-(τ : ℝ)) 0, E)` for `t ≤ 0` with a forward path `X : ℝ≥0 → E` for `t > 0`,
   preserving continuity when `X 0 = ξ (clampDelayTime τ 0)`.
2. **Predictable delay sampling**:
   `ProbabilityTheory.delayPredictableSample` pairs `predictableLeftSample X` at positive shifted
   times with `ξ` evaluated at clamped negative shifted times, proving
   `ℱ.predictable`-measurability of backward-shifted time-sample maps `p ↦ (u p.1, p.2)` whenever
   `u s ≤ s` and strong predictability of `delayPredictableSample`.
3. **Local Brownian and pathwise integrability of continuous delay compositions**:
   `ProbabilityTheory.locallyBrownianIntegrable_delay_comp` and
   `ProbabilityTheory.integrableOn_delay_comp`.

## Main declarations

* `ProbabilityTheory.clampDelayTime`, `ProbabilityTheory.clampDelayTime_def`,
  `ProbabilityTheory.clampDelayTime_coe`, `ProbabilityTheory.clampDelayTime_of_mem`,
  `ProbabilityTheory.clampDelayTime_zero`, `ProbabilityTheory.continuous_clampDelayTime`,
  `ProbabilityTheory.measurable_clampDelayTime`
* `ProbabilityTheory.extendedDelayPath`, `ProbabilityTheory.extendedDelayPath_def`,
  `ProbabilityTheory.extendedDelayPath_of_nonpos`, `ProbabilityTheory.extendedDelayPath_of_pos`,
  `ProbabilityTheory.extendedDelayPath_of_nnreal`, `ProbabilityTheory.continuous_extendedDelayPath`,
  `ProbabilityTheory.norm_extendedDelayPath_le`
* `ProbabilityTheory.delayPredictableSample`, `ProbabilityTheory.delayPredictableSample_def`,
  `ProbabilityTheory.delayPredictableSample_apply`,
  `ProbabilityTheory.delayPredictableSample_eq_of_continuous`,
  `ProbabilityTheory.isStronglyPredictable_delayPredictableSample`
* `ProbabilityTheory.locallyBrownianIntegrable_delay_comp`,
  `ProbabilityTheory.integrableOn_delay_comp`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Clamped Delay Paths and Predictable Delay Regularization -/

section DelayPaths

/-- Clamp a real time `t : ℝ` into the closed delay history interval `[-(τ : ℝ), 0]`. -/
@[expose]
def clampDelayTime (τ : ℝ≥0) (t : ℝ) : Set.Icc (-(τ : ℝ)) 0 :=
  ⟨max (-(τ : ℝ)) (min 0 t), le_max_left _ _,
    max_le (neg_nonpos.mpr τ.coe_nonneg) (min_le_left _ _)⟩

/-- Definitional unfolding lemma for `ProbabilityTheory.clampDelayTime`. -/
theorem clampDelayTime_def (τ : ℝ≥0) :
    clampDelayTime τ = fun t : ℝ ↦
      ⟨max (-(τ : ℝ)) (min 0 t), le_max_left _ _,
        max_le (neg_nonpos.mpr τ.coe_nonneg) (min_le_left _ _)⟩ := by rfl

/-- Real value of `clampDelayTime τ t`. -/
@[simp]
theorem clampDelayTime_coe (τ : ℝ≥0) (t : ℝ) :
    ((clampDelayTime τ t : Set.Icc (-(τ : ℝ)) 0) : ℝ) = max (-(τ : ℝ)) (min 0 t) := by rfl

/-- On `Set.Icc (-(τ : ℝ)) 0`, `clampDelayTime τ t` recovers `⟨t, ht⟩`. -/
theorem clampDelayTime_of_mem {τ : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (-(τ : ℝ)) 0) :
    clampDelayTime τ t = ⟨t, ht⟩ := by
  ext; simp [clampDelayTime_coe, min_eq_right ht.2, max_eq_right ht.1]

/-- Evaluation of `clampDelayTime τ` at `0`. -/
@[simp]
theorem clampDelayTime_zero (τ : ℝ≥0) :
    clampDelayTime τ 0 = ⟨0, neg_nonpos.mpr τ.coe_nonneg, le_rfl⟩ := by
  ext; simp [clampDelayTime_coe, neg_nonpos.mpr τ.coe_nonneg]

/-- `clampDelayTime τ` is continuous on `ℝ`. -/
theorem continuous_clampDelayTime (τ : ℝ≥0) : Continuous (clampDelayTime τ) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- `clampDelayTime τ` is measurable on `ℝ`. -/
theorem measurable_clampDelayTime (τ : ℝ≥0) : Measurable (clampDelayTime τ) :=
  (continuous_clampDelayTime τ).measurable

/-- Pathwise extension of `X : ℝ≥0 → E` to `t : ℝ` using `ξ ∈ C(Set.Icc (-(τ : ℝ)) 0, E)`
for `t ≤ 0` (clamped at `-(τ : ℝ)`) and `X t.toNNReal` for `0 < t`. -/
def extendedDelayPath {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    (ξ : C(Set.Icc (-(τ : ℝ)) 0, E)) (X : ℝ≥0 → E) (t : ℝ) : E :=
  if t ≤ 0 then ξ (clampDelayTime τ t) else X t.toNNReal

/-- Definitional unfolding lemma for `ProbabilityTheory.extendedDelayPath`. -/
theorem extendedDelayPath_def {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    (ξ : C(Set.Icc (-(τ : ℝ)) 0, E)) (X : ℝ≥0 → E) :
    extendedDelayPath ξ X = fun t ↦
      if t ≤ 0 then ξ (clampDelayTime τ t) else X t.toNNReal := by rfl

/-- Evaluation of `extendedDelayPath ξ X t` when `t ≤ 0`. -/
@[simp]
theorem extendedDelayPath_of_nonpos {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    (ξ : C(Set.Icc (-(τ : ℝ)) 0, E)) (X : ℝ≥0 → E) {t : ℝ} (ht : t ≤ 0) :
    extendedDelayPath ξ X t = ξ (clampDelayTime τ t) := by
  rw [extendedDelayPath_def]; exact ite_eq_left ht

/-- Evaluation of `extendedDelayPath ξ X t` when `0 < t`. -/
@[simp]
theorem extendedDelayPath_of_pos {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    (ξ : C(Set.Icc (-(τ : ℝ)) 0, E)) (X : ℝ≥0 → E) {t : ℝ} (ht : 0 < t) :
    extendedDelayPath ξ X t = X t.toNNReal := by
  rw [extendedDelayPath_def]; exact ite_eq_right (not_le_of_gt ht)

/-- Evaluation of `extendedDelayPath ξ X (s : ℝ)` for `s : ℝ≥0`
when `X 0 = ξ (clampDelayTime τ 0)`. -/
theorem extendedDelayPath_of_nnreal {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    {ξ : C(Set.Icc (-(τ : ℝ)) 0, E)} {X : ℝ≥0 → E}
    (h0 : X 0 = ξ (clampDelayTime τ 0)) (s : ℝ≥0) :
    extendedDelayPath ξ X (s : ℝ) = X s := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
  · simp [h0]
  · rw [extendedDelayPath_of_pos _ _ (NNReal.coe_pos.mpr hs), Real.toNNReal_coe]

/-- Continuity of `extendedDelayPath ξ X` whenever `X` is continuous and `X 0 = ξ 0`. -/
theorem continuous_extendedDelayPath {E : Type*} [TopologicalSpace E] {τ : ℝ≥0}
    {ξ : C(Set.Icc (-(τ : ℝ)) 0, E)} {X : ℝ≥0 → E}
    (hX : Continuous X) (h0 : X 0 = ξ (clampDelayTime τ 0)) :
    Continuous (extendedDelayPath ξ X) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ ξ (clampDelayTime τ t)) (Set.Iic 0) :=
    (ξ.continuous.comp (continuous_clampDelayTime τ)).continuousOn
  have h2 : ContinuousOn (fun t : ℝ ↦ X t.toNNReal) (Set.Ici 0) :=
    (hX.comp continuous_real_toNNReal).continuousOn
  have heq : ContinuousOn (extendedDelayPath ξ X) (Set.Iic 0 ∪ Set.Ici 0) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact h1.congr fun t ht ↦ extendedDelayPath_of_nonpos ξ X ht
    · refine h2.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le (ht : (0 : ℝ) ≤ t) with rfl | ht0
      · simp [h0]
      · exact extendedDelayPath_of_pos ξ X ht0
  rw [Set.Iic_union_Ici] at heq
  exact continuousOn_univ.mp heq

/-- Uniform norm bound for `extendedDelayPath ξ X s` when `s ≤ (T : ℝ)`. -/
theorem norm_extendedDelayPath_le {E : Type*} [NormedAddCommGroup E] {τ : ℝ≥0}
    {ξ : C(Set.Icc (-(τ : ℝ)) 0, E)} {X : ℝ≥0 → E} {T : ℝ≥0} {M : ℝ}
    (hξ : ‖ξ‖ ≤ M) (hX : ∀ u ≤ T, ‖X u‖ ≤ M) {s : ℝ} (hs : s ≤ (T : ℝ)) :
    ‖extendedDelayPath ξ X s‖ ≤ M := by
  by_cases hs0 : s ≤ 0
  · rw [extendedDelayPath_of_nonpos ξ X hs0]
    exact (ξ.norm_coe_le_norm _).trans hξ
  · have hpos : 0 < s := lt_of_not_ge hs0
    rw [extendedDelayPath_of_pos ξ X hpos]
    exact hX s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs)

/-- Canonical predictable delay sample of `(ξ, X)` along a delay function `τf : ℝ≥0 → ℝ`. -/
def delayPredictableSample {E Ω : Type*} [TopologicalSpace E] [Nonempty E]
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, E))
    (X : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) : E :=
  if (s : ℝ) - τf s ≤ 0 then ξ ω (clampDelayTime τ ((s : ℝ) - τf s))
  else predictableLeftSample X (((s : ℝ) - τf s).toNNReal) ω

/-- Definitional unfolding lemma for `ProbabilityTheory.delayPredictableSample`. -/
theorem delayPredictableSample_def {E Ω : Type*} [TopologicalSpace E] [Nonempty E]
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, E))
    (X : ℝ≥0 → Ω → E) :
    delayPredictableSample τf ξ X = fun (s : ℝ≥0) (ω : Ω) ↦
      if (s : ℝ) - τf s ≤ 0 then ξ ω (clampDelayTime τ ((s : ℝ) - τf s))
      else predictableLeftSample X (((s : ℝ) - τf s).toNNReal) ω := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.delayPredictableSample`. -/
@[simp, grind =]
theorem delayPredictableSample_apply {E Ω : Type*} [TopologicalSpace E] [Nonempty E]
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, E))
    (X : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    delayPredictableSample τf ξ X s ω =
      if (s : ℝ) - τf s ≤ 0 then ξ ω (clampDelayTime τ ((s : ℝ) - τf s))
      else predictableLeftSample X (((s : ℝ) - τf s).toNNReal) ω := by rfl

/-- On any continuous sample path `X · ω`, `delayPredictableSample` agrees everywhere with
`extendedDelayPath (ξ ω) (X · ω) ((s : ℝ) - τf s)`. -/
theorem delayPredictableSample_eq_of_continuous {E Ω : Type*} [TopologicalSpace E] [T2Space E]
    [Nonempty E] {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, E)}
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : Continuous (fun s ↦ X s ω)) (s : ℝ≥0) :
    delayPredictableSample τf ξ X s ω =
      extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s) := by
  rw [delayPredictableSample_apply]
  by_cases hs : (s : ℝ) - τf s ≤ 0
  · rw [ite_eq_left hs, extendedDelayPath_of_nonpos _ _ hs]
  · rw [ite_eq_right hs, extendedDelayPath_of_pos _ _ (lt_of_not_ge hs),
      predictableLeftSample_eq_of_continuous hc]

private lemma measurable_shift_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {u : ℝ≥0 → ℝ≥0} (hu_meas : Measurable u) (hu_le : ∀ s, u s ≤ s) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℱ.predictable ℱ.predictable (fun p ↦ (u p.1, p.2)) := by
  intro V hV
  rw [ℱ.predictable_eq_generateFrom_elementarySets] at hV
  induction V, hV using MeasurableSpace.generateFrom_induction with
  | hC U hU _ =>
    rw [ℱ.mem_elementarySets_iff] at hU
    rcases hU with ⟨A, hA, rfl⟩ | ⟨a, b, A, hA, rfl⟩
    · have heq : (fun p : ℝ≥0 × Ω ↦ (u p.1, p.2)) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) =
          ({(0 : ℝ≥0)} ∩ u ⁻¹' {0}) ×ˢ A ∪ (Prod.fst ⁻¹' (u ⁻¹' {0}) ∩ (Set.Ioi 0 ×ˢ A)) := by
        ext ⟨s, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_inter_iff, Set.mem_Ioi, NNReal.bot_eq_zero]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
        · simp
        · constructor
          · intro ⟨hu0, hω⟩
            exact Or.inr ⟨hu0, hs0, hω⟩
          · rintro (⟨⟨hs', _⟩, _⟩ | ⟨hu0, _, hω⟩)
            · exact absurd hs' (ne_of_gt hs0)
            · exact ⟨hu0, hω⟩
      rw [heq]
      have h0 : MeasurableSet[ℱ.predictable] (({(0 : ℝ≥0)} ∩ u ⁻¹' {0}) ×ˢ A) := by
        by_cases hu0 : u 0 = 0
        · have hs : ({(0 : ℝ≥0)} ∩ u ⁻¹' {0}) = {(⊥ : ℝ≥0)} := by
            ext s; simp [hu0]
          rw [hs]
          exact measurableSet_predictable_singleton_bot_prod hA
        · have hs : ({(0 : ℝ≥0)} ∩ u ⁻¹' {0}) = ∅ := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
              Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact hu0
          rw [hs, Set.empty_prod]
          exact @MeasurableSet.empty _ ℱ.predictable
      have h1 : MeasurableSet[ℱ.predictable] (Prod.fst ⁻¹' (u ⁻¹' {0})) :=
        ((measurableSet_singleton 0).preimage hu_meas).preimage ℱ.measurable_fst_predictable
      exact h0.union (h1.inter (measurableSet_predictable_Ioi_prod hA))
    · have heq : (fun p : ℝ≥0 × Ω ↦ (u p.1, p.2)) ⁻¹' (Ioc a b ×ˢ A) =
          Prod.fst ⁻¹' (u ⁻¹' Ioc a b) ∩ (Set.Ioi a ×ˢ A) := by
        ext ⟨s, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨⟨hau, hub⟩, hω⟩ ↦ ⟨⟨hau, hub⟩, hau.trans_le (hu_le s), hω⟩,
          fun ⟨⟨hau, hub⟩, _, hω⟩ ↦ ⟨⟨hau, hub⟩, hω⟩⟩
      rw [heq]
      exact ((measurableSet_Ioc.preimage hu_meas).preimage ℱ.measurable_fst_predictable).inter
        (measurableSet_predictable_Ioi_prod hA)
  | empty => exact @MeasurableSet.empty _ ℱ.predictable
  | compl _ _ h => exact h.compl
  | iUnion _ _ h => rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion h

private lemma measurable_snd_predictable_of_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (ℱ : Filtration ℝ≥0 mΩ) {ξ : Ω → E} (hξ : Measurable[ℱ 0] ξ) :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ξ p.2) := by
  intro S hS
  have hA : MeasurableSet[ℱ 0] (ξ ⁻¹' S) := hξ hS
  have heq : (fun p : ℝ≥0 × Ω ↦ ξ p.2) ⁻¹' S =
      ({(0 : ℝ≥0)} ×ˢ (ξ ⁻¹' S)) ∪ (Set.Ioi 0 ×ˢ (ξ ⁻¹' S)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ (eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s)).imp
        (fun h ↦ ⟨h.symm, hω⟩) (fun h ↦ ⟨h, hω⟩),
      fun h ↦ h.elim And.right And.right⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod hA).union
    (measurableSet_predictable_Ioi_prod hA)

private lemma measurable_continuousMap_eval_comp {α K E : Type*} (mα : MeasurableSpace α)
    [PseudoMetricSpace K] [TopologicalSpace.SeparableSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {f : α → C(K, E)} (hf : Measurable[mα] f) {g : α → K} (hg : Measurable[mα] g) :
    Measurable[mα] (fun a ↦ f a (g a)) := by
  classical
  let _ : MeasurableSpace α := mα
  let r : ℕ → K := TopologicalSpace.denseSeq K
  have hr : DenseRange r := TopologicalSpace.denseRange_denseSeq K
  have hex (n : ℕ) (y : K) : ∃ k : ℕ, dist y (r k) < 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simpa [Metric.mem_ball, dist_comm] using hr.exists_mem_open Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hpos)
  let idx (n : ℕ) (y : K) : ℕ := Nat.find (hex n y)
  have hidx_meas (n : ℕ) : Measurable (idx n) := by
    intro S _
    have hS : idx n ⁻¹' S = ⋃ k ∈ S, idx n ⁻¹' {k} := by
      ext y; simp
    rw [hS]
    refine MeasurableSet.biUnion (Set.to_countable S) fun k _ ↦ ?_
    have heq : idx n ⁻¹' {k} =
        {y : K | dist y (r k) < 1 / ((n : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range k, {y : K | ¬ dist y (r j) < 1 / ((n : ℝ) + 1)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Finset.mem_range, idx, Nat.find_eq_iff]
    rw [heq]
    refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.inter ?_
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.compl
  have happrox_meas (n : ℕ) : Measurable (fun a ↦ f a (r (idx n (g a)))) := by
    intro S hS
    have heq : (fun a ↦ f a (r (idx n (g a)))) ⁻¹' S =
        ⋃ k : ℕ, ((idx n ∘ g) ⁻¹' {k}) ∩ ((fun a ↦ f a (r k)) ⁻¹' S) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Function.comp_apply,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨idx n (g a), rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      ((hidx_meas n).comp hg (measurableSet_singleton k)).inter
        ((ContinuousMap.measurable_eval (r k)).comp hf hS)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun a ↦ ?_)
  refine (f a).continuous.continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h1 : dist (r (idx n (g a))) (g a) < 1 / ((n : ℝ) + 1) := by
    rw [dist_comm]; exact Nat.find_spec (hex n (g a))
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  exact h1.trans_le (h2.trans hN.le)

private lemma measurable_delay_shift_predictable {d Ω : Type*} [Finite d]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX_ad : Adapted ℱ X) :
    Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ predictableLeftSample X (((p.1 : ℝ) - τf p.1).toNNReal) p.2) := by
  have : Fintype d := Fintype.ofFinite d
  let u : ℝ≥0 → ℝ≥0 := fun s ↦ ((s : ℝ) - τf s).toNNReal
  have hu_meas : Measurable u :=
    continuous_real_toNNReal.measurable.comp (NNReal.continuous_coe.measurable.sub hτf_meas)
  have hu_le : ∀ s, u s ≤ s := fun s ↦ Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
  have hpredX : IsStronglyPredictable ℱ (predictableLeftSample X) :=
    isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  intro S hS
  have h1 : MeasurableSet[ℱ.predictable] (Function.uncurry (predictableLeftSample X) ⁻¹' S) :=
    hpredX.measurable hS
  exact measurable_shift_predictable ℱ hu_meas hu_le h1

private lemma measurable_delay_init_predictable {d Ω : Type*} [Finite d]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) :
    Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ ξ p.2 (clampDelayTime τ ((p.1 : ℝ) - τf p.1))) := by
  have : Fintype d := Fintype.ofFinite d
  have : Nonempty (Set.Icc (-(τ : ℝ)) 0) := ⟨⟨0, neg_nonpos.mpr τ.coe_nonneg, le_rfl⟩⟩
  exact measurable_continuousMap_eval_comp ℱ.predictable
    (measurable_snd_predictable_of_zero ℱ hξ_meas.measurable)
    (((measurable_clampDelayTime τ).comp (NNReal.continuous_coe.measurable.sub hτf_meas)).comp
      ℱ.measurable_fst_predictable)

/-- `delayPredictableSample τf ξ X` is strongly `ℱ`-predictable whenever `τf` is measurable and
nonnegative, `ξ` is `ℱ 0`-strongly measurable, and `X` is `ℱ`-adapted into `EuclideanSpace ℝ d`. -/
theorem isStronglyPredictable_delayPredictableSample {d Ω : Type*} [Finite d]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX_ad : Adapted ℱ X) :
    IsStronglyPredictable ℱ (delayPredictableSample τf ξ X) := by
  have : Fintype d := Fintype.ofFinite d
  have hshift_meas := measurable_delay_shift_predictable (ℱ := ℱ) hτf_meas hτf_nonneg hX_ad
  have hinit_meas := measurable_delay_init_predictable (ℱ := ℱ) (τ := τ) hτf_meas hξ_meas
  have hset : MeasurableSet[ℱ.predictable]
      {p : ℝ≥0 × Ω | (p.1 : ℝ) - τf p.1 ≤ 0} :=
    ((measurableSet_Iic (a := (0 : ℝ))).preimage
      (NNReal.continuous_coe.measurable.sub hτf_meas)).preimage ℱ.measurable_fst_predictable
  have hmeas : Measurable[ℱ.predictable] (Function.uncurry (delayPredictableSample τf ξ X)) := by
    intro S hS
    have heq : Function.uncurry (delayPredictableSample τf ξ X) ⁻¹' S =
        ({p : ℝ≥0 × Ω | (p.1 : ℝ) - τf p.1 ≤ 0} ∩
          (fun p : ℝ≥0 × Ω ↦ ξ p.2 (clampDelayTime τ ((p.1 : ℝ) - τf p.1))) ⁻¹' S) ∪
        ({p : ℝ≥0 × Ω | (p.1 : ℝ) - τf p.1 ≤ 0}ᶜ ∩
          (fun p : ℝ≥0 × Ω ↦
            predictableLeftSample X (((p.1 : ℝ) - τf p.1).toNNReal) p.2) ⁻¹' S) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, delayPredictableSample_apply,
        Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hs : (s : ℝ) - τf s ≤ 0 <;> simp [hs]
    rw [heq]
    exact (hset.inter (hinit_meas hS)).union (hset.compl.inter (hshift_meas hS))
  exact Measurable.stronglyMeasurable (mα := ℱ.predictable) hmeas

/-- Composing any continuous map `F : E × E → ℝ` with `(predictableLeftSample X,
delayPredictableSample τf ξ X)` is `LocallyBrownianIntegrable ℱ P` whenever `X` is `ℱ`-adapted
and `P`-a.s. continuous, `ξ` is `ℱ 0`-measurable, and `0 ≤ τf`. -/
theorem locallyBrownianIntegrable_delay_comp {d Ω : Type*} [Finite d]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d → ℝ}
    (hF : Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ F p.1 p.2)) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ F (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω)) := by
  have : Fintype d := Fintype.ofFinite d
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredX : IsStronglyPredictable ℱ (predictableLeftSample X) :=
    isStronglyPredictable_predictableLeftSample hX_sa
  have hpredD : IsStronglyPredictable ℱ (delayPredictableSample τf ξ X) :=
    isStronglyPredictable_delayPredictableSample hτf_meas hτf_nonneg hξ_meas hX_ad
  have hpredF : IsStronglyPredictable ℱ
      (fun s ω ↦ F (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω)) :=
    hF.stronglyMeasurable.comp_measurable (hpredX.measurable.prodMk hpredD.measurable)
  refine ⟨hpredF, ?_⟩
  filter_upwards [hX_cont] with ω hcX T
  have hK_cpct : IsCompact ((fun t : ℝ≥0 ↦ X t ω) '' Set.Icc 0 T) :=
    isCompact_Icc.image hcX
  obtain ⟨MX, hMX⟩ := hK_cpct.exists_bound_of_continuousOn continuousOn_id
  let R : ℝ := max ‖ξ ω‖ (max MX 0)
  have hR_nonneg : 0 ≤ R := le_max_of_le_right (le_max_right _ _)
  have hB_cpct : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ d) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ d) R) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := hB_cpct.exists_bound_of_continuousOn hF.continuousOn
  have hC_nonneg : 0 ≤ C := by
    have h0 : (0, 0) ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
      simp [hR_nonneg]
    exact (norm_nonneg _).trans (hC (0, 0) h0)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hfin : Fact (nnvolume (Set.Ioc 0 T) < ∞) := ⟨by simp⟩
  refine MemLp.of_bound
    (((hpredF.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hX_bd : ∀ u ≤ T, ‖X u ω‖ ≤ R := fun u hu ↦
    (hMX (X u ω) ⟨u, ⟨zero_le, hu⟩, rfl⟩).trans ((le_max_left MX 0).trans (le_max_right _ _))
  have hs1 : predictableLeftSample X s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
    rw [Metric.mem_closedBall, dist_zero_right, predictableLeftSample_eq_of_continuous hcX s]
    exact hX_bd s hs.2
  have hs2 : delayPredictableSample τf ξ X s ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
    rw [Metric.mem_closedBall, dist_zero_right, delayPredictableSample_eq_of_continuous hcX s]
    exact norm_extendedDelayPath_le (le_max_left _ _) hX_bd
      ((sub_le_self _ (hτf_nonneg s)).trans (NNReal.coe_le_coe.mpr hs.2))
  exact hC (predictableLeftSample X s ω, delayPredictableSample τf ξ X s ω) ⟨hs1, hs2⟩

/-- Pathwise `IntegrableOn (Iic T) nnvolume` for any continuous function `F` composed with a
continuous delay path `(X s ω, extendedDelayPath (ξ ω) (X · ω) ((s : ℝ) - τf s))`. -/
theorem integrableOn_delay_comp {d : Type*} [Finite d] {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    {X : ℝ≥0 → EuclideanSpace ℝ d} (hcX : Continuous X)
    {F : EuclideanSpace ℝ d → EuclideanSpace ℝ d → ℝ}
    (hF : Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ F p.1 p.2))
    (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ F (X s) (extendedDelayPath ξ X ((s : ℝ) - τf s)))
      (Set.Iic T) nnvolume := by
  have : Fintype d := Fintype.ofFinite d
  have hmeas_ext : Measurable (extendedDelayPath ξ X) := by
    refine Measurable.ite measurableSet_Iic
      (ξ.continuous.measurable.comp (measurable_clampDelayTime τ))
      (hcX.measurable.comp measurable_real_toNNReal)
  have hmeas_D : Measurable (fun s : ℝ≥0 ↦ extendedDelayPath ξ X ((s : ℝ) - τf s)) :=
    hmeas_ext.comp (NNReal.continuous_coe.measurable.sub hτf_meas)
  have hmeas : Measurable (fun s : ℝ≥0 ↦ F (X s) (extendedDelayPath ξ X ((s : ℝ) - τf s))) :=
    hF.measurable.comp (hcX.measurable.prodMk hmeas_D)
  obtain ⟨MX, hMX⟩ := (isCompact_Icc.image hcX).exists_bound_of_continuousOn continuousOn_id
  let R : ℝ := max ‖ξ‖ (max MX 0)
  have hR_nonneg : 0 ≤ R := le_max_of_le_right (le_max_right _ _)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ d) R).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ d) R)).exists_bound_of_continuousOn hF.continuousOn
  have hX_bd : ∀ u ≤ T, ‖X u‖ ≤ R := fun u hu ↦
    (hMX (X u) ⟨u, ⟨zero_le, hu⟩, rfl⟩).trans ((le_max_left MX 0).trans (le_max_right _ _))
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Iic T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Iic]; exact ENNReal.coe_lt_top⟩
  refine ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  have hs1 : X s ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hX_bd s hs
  have hs2 : extendedDelayPath ξ X ((s : ℝ) - τf s) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_extendedDelayPath_le (le_max_left _ _) hX_bd
      ((sub_le_self _ (hτf_nonneg s)).trans (NNReal.coe_le_coe.mpr hs))
  exact hC (X s, extendedDelayPath ξ X ((s : ℝ) - τf s)) ⟨hs1, hs2⟩

end DelayPaths

end ProbabilityTheory

end
end
