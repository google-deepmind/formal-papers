module

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Separation.GDelta

/-!
# Unique Ergodicity and Weak Mixing Genericity on Subsystem Spaces

This module develops the ergodic-theoretic descriptive ($G_\delta$) and weak-$*$ continuity
results on the hyperspace `Dynamics.SubsystemSpace f` of compact invariant subsystems of a
compact metric Borel homeomorphism $(X, f)$:

1. **Unique ergodicity $G_\delta$ and continuity of unique invariant measures**:
   `Dynamics.isGδ_uniquelyErgodicSubsystems` via Furstenberg–Oxtoby oscillation on a countable
   dense sequence in $C(X, \mathbb{R})$, the ambient pushforward
   `Dynamics.SubsystemSpace.uniqueInvariantMeasure`, and weak-$*$ continuity
   `Dynamics.continuous_uniqueInvariantMeasure` /
   `Dynamics.continuousOn_uniqueInvariantMeasure_uniquelyErgodicSubsystems`.
2. **Weak mixing $G_\delta$ and minimal weakly mixing criterion**:
   `Dynamics.isGδ_isWeaklyMixing_invariantProbabilityMeasure` via mean ergodic $L^1$ convergence
   on $X \times X$, the subsystem corollary `Dynamics.isGδ_weaklyMixingMeasureSubsystems`, and
   `Dynamics.isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure` (every minimal
   uniquely ergodic subsystem with a weakly mixing measure is topologically weakly mixing).

## Main declarations

- `Dynamics.isGδ_uniquelyErgodicSubsystems`: $G_\delta$ property of `uniquelyErgodicSubsystems f`.
- `Dynamics.SubsystemSpace.uniqueInvariantMeasure`,
  `Dynamics.SubsystemSpace.coe_uniqueInvariantMeasure`,
  `Dynamics.SubsystemSpace.measurePreserving_uniqueInvariantMeasure`,
  `Dynamics.SubsystemSpace.uniqueInvariantMeasure_apply_self`: canonical ambient pushforward of
  the unique invariant probability measure of a uniquely ergodic subsystem.
- `Dynamics.continuous_uniqueInvariantMeasure`,
  `Dynamics.continuousOn_uniqueInvariantMeasure_uniquelyErgodicSubsystems`: weak-$*$ continuity
  of `Y ↦ μ_Y` on `uniquelyErgodicSubsystems f`.
- `Dynamics.isGδ_isWeaklyMixing_invariantProbabilityMeasure`: $G_\delta$ property of weakly
  mixing measures among `f`-invariant Borel probability measures.
- `Dynamics.isGδ_weaklyMixingMeasureSubsystems`: $G_\delta$ property of
  `weaklyMixingMeasureSubsystems f`.
- `Dynamics.isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure`,
  `Dynamics.minimal_inter_weaklyMixingMeasure_subset_topologicallyWeaklyMixing`: minimal uniquely
  ergodic weakly mixing subsystems are topologically weakly mixing.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

/-! ### 1. Unique ergodicity $G_\delta$ and continuity of unique invariant measures -/

section UniqueErgodicityGenericity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma integrable_sum_range {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (φ : ℕ → Y → ℝ) (hφ : ∀ k, Integrable (φ k) μ) (n : ℕ) :
    Integrable (fun y ↦ ∑ k ∈ Finset.range n, φ k y) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hφ n)

private lemma integral_sum_range {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (φ : ℕ → Y → ℝ) (hφ : ∀ k, Integrable (φ k) μ) (n : ℕ) :
    ∫ y, (∑ k ∈ Finset.range n, φ k y) ∂μ = ∑ k ∈ Finset.range n, ∫ y, φ k y ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range φ hφ n) (hφ n), ih]

private lemma integral_comp_measurePreserving {Y : Type*} [MeasurableSpace Y] {T : Y → Y}
    {μ : Measure Y} (hmp : MeasurePreserving T μ μ) {g : Y → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ y, g (T y) ∂μ = ∫ y, g y ∂μ := by
  rw [← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

private lemma integral_birkhoffAverage_eq {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : Y → Y} (hT : Continuous T) {μ : Measure Y}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ) (g : C(Y, ℝ)) {n : ℕ} (hn : 0 < n) :
    ∫ y, birkhoffAverage ℝ T g n y ∂μ = ∫ y, g y ∂μ := by
  have hsum : ∫ y, birkhoffSum T g n y ∂μ = (n : ℝ) * ∫ y, g y ∂μ := by
    simp_rw [birkhoffSum]
    rw [integral_sum_range (fun k y ↦ g (T^[k] y))
      (fun k ↦ (g.continuous.comp (hT.iterate k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) n]
    have heach : ∀ k ∈ Finset.range n, ∫ y, g (T^[k] y) ∂μ = ∫ y, g y ∂μ := fun k _ ↦
      integral_comp_measurePreserving (hmp.iterate k) g.continuous.aestronglyMeasurable
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have havg : (fun y ↦ birkhoffAverage ℝ T g n y) =
      fun y ↦ (n : ℝ)⁻¹ * birkhoffSum T g n y := by
    funext y
    simp [birkhoffAverage, smul_eq_mul]
  rw [havg, integral_const_mul, hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

private lemma integral_continuousMap_eq_of_dense_range {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℕ → C(Y, ℝ)} (hD : DenseRange D)
    (heq : ∀ k : ℕ, ∫ y, D k y ∂μ = ∫ y, D k y ∂ν) (g : C(Y, ℝ)) :
    ∫ y, g y ∂μ = ∫ y, g y ∂ν := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨_, ⟨k, rfl⟩, hgk⟩ := Metric.mem_closure_iff.mp (hD g) (ε / 2) (half_pos hε)
  have hbd : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ],
      |∫ y, g y ∂ρ - ∫ y, D k y ∂ρ| ≤ ‖g - D k‖ := fun ρ _ ↦ by
    have hg_int : Integrable g ρ := g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hk_int : Integrable (D k) ρ := (D k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hg_int hk_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ y, ‖(g - D k) y‖ ∂ρ ≤ ∫ _, ‖g - D k‖ ∂ρ :=
        integral_mono (hg_int.sub hk_int).norm (integrable_const _) fun y ↦
          (g - D k).norm_coe_le_norm y
      _ = ‖g - D k‖ := by simp
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hgk
  linarith [hbd μ, hbd ν, abs_sub_le (∫ y, g y ∂μ) (∫ y, D k y ∂μ) (∫ y, g y ∂ν),
    show |∫ y, D k y ∂μ - ∫ y, g y ∂ν| = |∫ y, g y ∂ν - ∫ y, D k y ∂ν| by
      rw [heq k, abs_sub_comm]]

/-- On a compact metric Borel space `X`, the locus `uniquelyErgodicSubsystems f` is a $G_\delta$
set in `SubsystemSpace f`. -/
theorem isGδ_uniquelyErgodicSubsystems (f : X ≃ₜ X) : IsGδ (uniquelyErgodicSubsystems f) := by
  have : Nonempty C(X, ℝ) := ⟨ContinuousMap.const X 0⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  have heq : uniquelyErgodicSubsystems f =
      ⋂ k : ℕ, ⋂ m : ℕ, ⋃ n : ℕ,
        {Y : SubsystemSpace f | ∀ x ∈ Y, ∀ y ∈ Y,
          |birkhoffAverage ℝ (⇑f) (D k) (n + 1) x - birkhoffAverage ℝ (⇑f) (D k) (n + 1) y| <
            1 / ((m : ℝ) + 1)} := by
    ext Y
    simp only [mem_uniquelyErgodicSubsystems_iff, mem_iInter, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hue k m
      let gY : C(Y, ℝ) := (D k).comp ⟨Subtype.val, continuous_subtypeVal⟩
      have hunif := hue.tendstoUniformly_birkhoffAverage_integral Y.restrictHomeomorph.continuous gY
      have hε : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) _ hε)
      refine ⟨N, fun x hx y hy ↦ ?_⟩
      have hba : ∀ z (hz : z ∈ Y),
          birkhoffAverage ℝ (⇑f) (D k) (N + 1) z =
            birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (N + 1) ⟨z, hz⟩ := fun z hz ↦ by
        simp only [birkhoffAverage, birkhoffSum, gY, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Y.coe_restrictHomeomorph_iterate]
      have hx' := hN (N + 1) (Nat.le_succ N) ⟨x, hx⟩
      have hy' := hN (N + 1) (Nat.le_succ N) ⟨y, hy⟩
      rw [Real.dist_eq, abs_sub_comm] at hx' hy'
      rw [hba x hx, hba y hy]
      have htri := abs_sub_le (birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (N + 1) ⟨x, hx⟩)
        (∫ z, gY z ∂hue.uniqueErgodicMeasure)
        (birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (N + 1) ⟨y, hy⟩)
      have h2 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith [abs_sub_comm (birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (N + 1) ⟨y, hy⟩)
        (∫ z, gY z ∂hue.uniqueErgodicMeasure)]
    · intro h
      obtain ⟨μ₀, hμ₀_mp, _, hμ₀_prob⟩ :=
        exists_measurePreserving_probabilityMeasure Y.restrictHomeomorph.continuous
      have : IsProbabilityMeasure μ₀ := hμ₀_prob
      refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, fun μ ⟨hμ_mp, hμ_prob⟩ ↦ ?_⟩
      have : IsProbabilityMeasure μ := hμ_prob
      have hmap_eq : μ.map Subtype.val = μ₀.map Subtype.val := by
        have : IsProbabilityMeasure (μ.map Subtype.val) :=
          (Measure.isProbabilityMeasure_map_iff
            continuous_subtypeVal.measurable.aemeasurable).mpr hμ_prob
        have : IsProbabilityMeasure (μ₀.map Subtype.val) :=
          (Measure.isProbabilityMeasure_map_iff
            continuous_subtypeVal.measurable.aemeasurable).mpr hμ₀_prob
        refine eq_of_regular_forall_integral_continuousMap_eq
          (integral_continuousMap_eq_of_dense_range hD fun k ↦ ?_)
        refine eq_of_forall_dist_le fun ε hε ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
        obtain ⟨n, hn⟩ := h k m
        rcases Y.nonempty with ⟨y₀, hy₀⟩
        let gY : C(Y, ℝ) := (D k).comp ⟨Subtype.val, continuous_subtypeVal⟩
        have hba : ∀ z : Y,
            birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z =
              birkhoffAverage ℝ (⇑f) (D k) (n + 1) z.val := fun z ↦ by
          simp only [birkhoffAverage, birkhoffSum, gY, ContinuousMap.comp_apply,
            ContinuousMap.coe_mk, Y.coe_restrictHomeomorph_iterate]
        have hbd : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ],
            MeasurePreserving (⇑Y.restrictHomeomorph) ρ ρ →
            |∫ z, gY z ∂ρ - birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀| ≤ 1 / ((m : ℝ) + 1) := by
          intro ρ _ hρ_mp
          rw [← integral_birkhoffAverage_eq Y.restrictHomeomorph.continuous hρ_mp gY
            (Nat.succ_pos n)]
          have hcont :
              Continuous fun z : Y ↦ birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z := by
            simp only [birkhoffAverage, birkhoffSum]
            fun_prop
          have hint :
              Integrable (fun z : Y ↦ birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z) ρ :=
            hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hsub : ∫ z, birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z ∂ρ -
              birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀ =
              ∫ z, (birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z -
                birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀) ∂ρ := by
            rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
          rw [hsub, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc
            ∫ z, ‖birkhoffAverage ℝ (⇑Y.restrictHomeomorph) gY (n + 1) z -
                birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀‖ ∂ρ
                ≤ ∫ _, (1 / ((m : ℝ) + 1)) ∂ρ :=
              integral_mono (hint.sub (integrable_const _)).norm (integrable_const _) fun z ↦ by
                rw [Real.norm_eq_abs, hba z]
                exact (hn z.val z.property y₀ hy₀).le
            _ = 1 / ((m : ℝ) + 1) := by simp
        have h1 : ∫ x, D k x ∂(μ.map Subtype.val) = ∫ z, gY z ∂μ :=
          integral_map continuous_subtypeVal.measurable.aemeasurable
            (D k).continuous.aestronglyMeasurable
        have h2 : ∫ x, D k x ∂(μ₀.map Subtype.val) = ∫ z, gY z ∂μ₀ :=
          integral_map continuous_subtypeVal.measurable.aemeasurable
            (D k).continuous.aestronglyMeasurable
        rw [Real.dist_eq, h1, h2]
        have htri := abs_sub_le (∫ z, gY z ∂μ) (birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀)
          (∫ z, gY z ∂μ₀)
        rw [abs_sub_comm (birkhoffAverage ℝ (⇑f) (D k) (n + 1) y₀)] at htri
        linarith [hbd μ hμ_mp, hbd μ₀ hμ₀_mp]
      exact (MeasurableEmbedding.subtypeVal Y.isClosed.measurableSet).map_injective hmap_eq
  rw [heq]
  refine .iInter fun k ↦ .iInter fun m ↦ (isOpen_iUnion fun n ↦ ?_).isGδ
  let U : Set (X × X) := {p : X × X |
    |birkhoffAverage ℝ (⇑f) (D k) (n + 1) p.1 - birkhoffAverage ℝ (⇑f) (D k) (n + 1) p.2| <
      1 / ((m : ℝ) + 1)}
  have hcont_avg : Continuous fun x : X ↦ birkhoffAverage ℝ (⇑f) (D k) (n + 1) x := by
    simp only [birkhoffAverage, birkhoffSum]
    fun_prop
  have hUo : IsOpen U := isOpen_lt
    ((hcont_avg.comp continuous_fst).sub (hcont_avg.comp continuous_snd)).abs continuous_const
  have hprod_cont : Continuous fun Y : SubsystemSpace f ↦
      Y.toNonemptyCompacts ×ˢ Y.toNonemptyCompacts :=
    NonemptyCompacts.continuous_prod.comp
      (SubsystemSpace.continuous_toNonemptyCompacts.prodMk
        SubsystemSpace.continuous_toNonemptyCompacts)
  have hset_eq : {Y : SubsystemSpace f | ∀ x ∈ Y, ∀ y ∈ Y,
      |birkhoffAverage ℝ (⇑f) (D k) (n + 1) x - birkhoffAverage ℝ (⇑f) (D k) (n + 1) y| <
        1 / ((m : ℝ) + 1)} =
      (fun Y : SubsystemSpace f ↦ Y.toNonemptyCompacts ×ˢ Y.toNonemptyCompacts) ⁻¹'
        {K : NonemptyCompacts (X × X) | (K : Set (X × X)) ⊆ U} := by
    ext Y
    simp only [Set.mem_ofPred_eq, mem_preimage, NonemptyCompacts.coe_prod,
      SubsystemSpace.coe_toNonemptyCompacts, subset_def, Prod.forall, mem_prod, U]
    exact ⟨fun h x y ⟨hx, hy⟩ ↦ h x hx y hy, fun h x hx y hy ↦ h x y ⟨hx, hy⟩⟩
  rw [hset_eq]
  exact (NonemptyCompacts.isOpen_subsets_of_isOpen hUo).preimage hprod_cont

omit [CompactSpace X] in
/-- Pushforward of the unique invariant probability measure on a uniquely ergodic subsystem
`Y ∈ uniquelyErgodicSubsystems f` to a `ProbabilityMeasure X` on the ambient space `X`. -/
noncomputable def SubsystemSpace.uniqueInvariantMeasure {f : X ≃ₜ X} {Y : SubsystemSpace f}
    (hY : Y ∈ uniquelyErgodicSubsystems f) : ProbabilityMeasure X :=
  ⟨hY.uniqueErgodicMeasure.map Subtype.val, by
    have : IsProbabilityMeasure hY.uniqueErgodicMeasure :=
      hY.isProbabilityMeasure_uniqueErgodicMeasure
    exact (Measure.isProbabilityMeasure_map_iff
      continuous_subtypeVal.measurable.aemeasurable).mpr this⟩

omit [CompactSpace X] in
/-- Underlying measure of `SubsystemSpace.uniqueInvariantMeasure`. -/
@[simp]
lemma SubsystemSpace.coe_uniqueInvariantMeasure {f : X ≃ₜ X} {Y : SubsystemSpace f}
    (hY : Y ∈ uniquelyErgodicSubsystems f) :
    ((Y.uniqueInvariantMeasure hY : ProbabilityMeasure X) : Measure X) =
      hY.uniqueErgodicMeasure.map Subtype.val :=
  rfl

omit [CompactSpace X] in
/-- `SubsystemSpace.uniqueInvariantMeasure hY` is `f`-invariant. -/
theorem SubsystemSpace.measurePreserving_uniqueInvariantMeasure {f : X ≃ₜ X}
    {Y : SubsystemSpace f} (hY : Y ∈ uniquelyErgodicSubsystems f) :
    MeasurePreserving (⇑f)
      ((Y.uniqueInvariantMeasure hY : ProbabilityMeasure X) : Measure X)
      ((Y.uniqueInvariantMeasure hY : ProbabilityMeasure X) : Measure X) := by
  refine ⟨f.continuous.measurable, ?_⟩
  rw [coe_uniqueInvariantMeasure, Measure.map_map f.continuous.measurable
    continuous_subtypeVal.measurable]
  have hcomp : (⇑f) ∘ (Subtype.val : Y → X) = Subtype.val ∘ (⇑Y.restrictHomeomorph) := rfl
  rw [hcomp, ← Measure.map_map continuous_subtypeVal.measurable
    Y.restrictHomeomorph.continuous.measurable, hY.measurePreserving_uniqueErgodicMeasure.map_eq]

omit [CompactSpace X] in
/-- `SubsystemSpace.uniqueInvariantMeasure hY` gives full measure `1` to `Y`. -/
theorem SubsystemSpace.uniqueInvariantMeasure_apply_self {f : X ≃ₜ X}
    {Y : SubsystemSpace f} (hY : Y ∈ uniquelyErgodicSubsystems f) :
    ((Y.uniqueInvariantMeasure hY : ProbabilityMeasure X) : Measure X) (Y : Set X) = 1 := by
  have : IsProbabilityMeasure hY.uniqueErgodicMeasure :=
    hY.isProbabilityMeasure_uniqueErgodicMeasure
  rw [coe_uniqueInvariantMeasure, Measure.map_apply continuous_subtypeVal.measurable
    Y.isClosed.measurableSet]
  have hpre : (Subtype.val : Y → X) ⁻¹' (Y : Set X) = Set.univ := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ y.property⟩
  rw [hpre, measure_univ]

/-- The map `Y ↦ Y.uniqueInvariantMeasure` from `uniquelyErgodicSubsystems f` to
`ProbabilityMeasure X` is continuous. -/
theorem continuous_uniqueInvariantMeasure (f : X ≃ₜ X) :
    Continuous (fun Y : uniquelyErgodicSubsystems f ↦ Y.val.uniqueInvariantMeasure Y.property) := by
  rw [continuous_iff_continuousAt]
  intro Y₀
  change Filter.map (fun Y : uniquelyErgodicSubsystems f ↦ Y.val.uniqueInvariantMeasure
      Y.property) (𝓝 Y₀) ≤
    𝓝 (Y₀.val.uniqueInvariantMeasure Y₀.property)
  refine le_nhds_of_unique_clusterPt fun ν hcl ↦ ?_
  have hmp_ν : MeasurePreserving (⇑f) (ν : Measure X) (ν : Measure X) := by
    refine ⟨f.continuous.measurable, ?_⟩
    have : IsProbabilityMeasure ((ν : Measure X).map (⇑f)) :=
      (Measure.isProbabilityMeasure_map_iff f.continuous.measurable.aemeasurable).mpr inferInstance
    refine eq_of_regular_forall_integral_continuousMap_eq fun g ↦ ?_
    rw [integral_map f.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    let φ : ProbabilityMeasure X → ℝ := fun ρ ↦
      ∫ x, g (f x) ∂(ρ : Measure X) - ∫ x, g x ∂(ρ : Measure X)
    have hφ_cont : Continuous φ :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace
        (g.comp ⟨⇑f, f.continuous⟩)).sub
        (ProbabilityMeasure.continuous_integral_of_compactSpace g)
    have hφ_zero : ∀ Y : uniquelyErgodicSubsystems f, φ
        (Y.val.uniqueInvariantMeasure Y.property) = 0 :=
      fun Y ↦ by
        change ∫ x, g (f x) ∂((Y.val.uniqueInvariantMeasure Y.property : ProbabilityMeasure X) :
            Measure X) -
          ∫ x, g x ∂((Y.val.uniqueInvariantMeasure Y.property : ProbabilityMeasure X) : Measure X)
              = 0
        rw [integral_comp_measurePreserving
            (Y.val.measurePreserving_uniqueInvariantMeasure Y.property)
          g.continuous.aestronglyMeasurable, sub_self]
    have hcl_φ : ClusterPt (φ ν)
        (Filter.map (fun Y : uniquelyErgodicSubsystems f ↦ φ
            (Y.val.uniqueInvariantMeasure Y.property))
          (𝓝 Y₀)) := by
      have hmap := hcl.map hφ_cont.continuousAt tendsto_map
      rwa [Filter.map_map] at hmap
    have hmem0 : ({0} : Set ℝ) ∈
        Filter.map (fun Y : uniquelyErgodicSubsystems f ↦ φ
            (Y.val.uniqueInvariantMeasure Y.property))
          (𝓝 Y₀) :=
      Filter.mem_map.mpr (Filter.Eventually.of_forall fun Y ↦ mem_singleton_iff.mpr (hφ_zero Y))
    have hφ0 : φ ν ∈ ({0} : Set ℝ) :=
      (isClosed_singleton (x := (0 : ℝ))).closure_eq ▸
        mem_closure_iff_clusterPt.mpr (hcl_φ.mono (Filter.le_principal_iff.mpr hmem0))
    exact sub_eq_zero.mp (mem_singleton_iff.mp hφ0)
  have hcompl_zero : (ν : Measure X) ((Y₀.val : Set X)ᶜ) = 0 := by
    let g : C(X, ℝ) := ⟨fun x ↦ Metric.infDist x (Y₀.val : Set X), Metric.continuous_infDist_pt _⟩
    have hg_nonneg : ∀ x : X, 0 ≤ g x := fun _ ↦ Metric.infDist_nonneg
    have hint_le : ∀ ε : ℝ, 0 < ε → ∫ x, g x ∂(ν : Measure X) ≤ ε := fun ε hε ↦ by
      let U : Set X := {x : X | g x < ε}
      have hUo : IsOpen U := isOpen_lt g.continuous continuous_const
      have hY₀U : (Y₀.val : Set X) ⊆ U := fun x hx ↦ by
        change Metric.infDist x (Y₀.val : Set X) < ε
        rwa [Metric.infDist_zero_of_mem hx]
      let W : Set (uniquelyErgodicSubsystems f) :=
        Subtype.val ⁻¹' {Z : SubsystemSpace f | (Z : Set X) ⊆ U}
      have hW_nhds : W ∈ 𝓝 Y₀ :=
        ((SubsystemSpace.isOpen_subsets_of_isOpen hUo).preimage
          continuous_subtypeVal).mem_nhds hY₀U
      have hle_on : ∀ Y ∈ W, ∫ x, g x ∂((Y.val.uniqueInvariantMeasure Y.property :
          ProbabilityMeasure X) :
          Measure X) ≤ ε := fun Y hYW ↦ by
        rw [SubsystemSpace.coe_uniqueInvariantMeasure,
          integral_map continuous_subtypeVal.measurable.aemeasurable
            g.continuous.aestronglyMeasurable]
        have : IsProbabilityMeasure Y.property.uniqueErgodicMeasure :=
          Y.property.isProbabilityMeasure_uniqueErgodicMeasure
        calc
          ∫ y : Y.val, g y.val ∂Y.property.uniqueErgodicMeasure ≤
              ∫ _ : Y.val, ε ∂Y.property.uniqueErgodicMeasure :=
            integral_mono
              ((g.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun y ↦ (hYW y.property).le
          _ = ε := by simp
      have hcl_int : ClusterPt (∫ x, g x ∂(ν : Measure X))
          (Filter.map (fun Y : uniquelyErgodicSubsystems f ↦
            ∫ x, g x ∂((Y.val.uniqueInvariantMeasure Y.property : ProbabilityMeasure X) : Measure
                X))
            (𝓝 Y₀)) := by
        have hmap := hcl.map
          (ProbabilityMeasure.continuous_integral_of_compactSpace g).continuousAt tendsto_map
        rwa [Filter.map_map] at hmap
      have hmem_Iic : Set.Iic ε ∈
          Filter.map (fun Y : uniquelyErgodicSubsystems f ↦
            ∫ x, g x ∂((Y.val.uniqueInvariantMeasure Y.property : ProbabilityMeasure X) : Measure
                X))
            (𝓝 Y₀) :=
        Filter.mem_map.mpr (Filter.mem_of_superset hW_nhds hle_on)
      have hmem : ∫ x, g x ∂(ν : Measure X) ∈ Set.Iic ε :=
        (isClosed_Iic (a := ε)).closure_eq ▸
          mem_closure_iff_clusterPt.mpr (hcl_int.mono (Filter.le_principal_iff.mpr hmem_Iic))
      exact hmem
    have hint_zero : ∫ x, g x ∂(ν : Measure X) = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hint_le ε hε)
        (integral_nonneg hg_nonneg)
    have hae : g =ᵐ[(ν : Measure X)] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        hint_zero
    have hsub : (Y₀.val : Set X)ᶜ ⊆ {x : X | g x ≠ 0} := fun x hx hgx ↦
      hx ((Y₀.val.isClosed.mem_iff_infDist_zero Y₀.val.nonempty).mpr hgx)
    exact measure_mono_null hsub hae
  have hY₀_meas : MeasurableEmbedding (Subtype.val : Y₀.val → X) :=
    MeasurableEmbedding.subtypeVal Y₀.val.isClosed.measurableSet
  let ν₀ : Measure Y₀.val := (ν : Measure X).comap Subtype.val
  have hmap_ν₀ : ν₀.map Subtype.val = (ν : Measure X) :=
    (map_comap_subtypeVal Y₀.val.isClosed.measurableSet (ν : Measure X)).trans
      (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl_zero))
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    have h1 : ν₀ Set.univ = (ν : Measure X) (Y₀.val : Set X) := by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ hY₀_meas.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Subtype.coe_image_univ]
    have hadd := measure_add_measure_compl Y₀.val.isClosed.measurableSet (μ := (ν : Measure X))
    rw [hcompl_zero, add_zero] at hadd
    exact h1.trans (hadd.trans measure_univ)
  have hν₀_mp : MeasurePreserving (⇑Y₀.val.restrictHomeomorph) ν₀ ν₀ := by
    refine ⟨Y₀.val.restrictHomeomorph.continuous.measurable, ?_⟩
    refine hY₀_meas.map_injective ?_
    rw [Measure.map_map continuous_subtypeVal.measurable
      Y₀.val.restrictHomeomorph.continuous.measurable]
    have hcomp : (Subtype.val : Y₀.val →
        X) ∘ (⇑Y₀.val.restrictHomeomorph) = (⇑f) ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map f.continuous.measurable continuous_subtypeVal.measurable,
      hmap_ν₀, hmp_ν.map_eq]
  have hν₀_eq : ν₀ = Y₀.property.uniqueErgodicMeasure :=
      Y₀.property.eq_uniqueErgodicMeasure hν₀_mp hν₀_prob
  exact Subtype.ext (hmap_ν₀.symm.trans (congrArg (Measure.map Subtype.val) hν₀_eq))

/-- Continuity on `uniquelyErgodicSubsystems f` of any ambient map sending each uniquely ergodic
subsystem to its unique invariant Borel probability measure. -/
theorem continuousOn_uniqueInvariantMeasure_uniquelyErgodicSubsystems (f : X ≃ₜ X)
    {μ : SubsystemSpace f → ProbabilityMeasure X}
    (hμ : ∀ (Y : SubsystemSpace f) (hY : Y ∈ uniquelyErgodicSubsystems f),
      μ Y = Y.uniqueInvariantMeasure hY) :
    ContinuousOn μ (uniquelyErgodicSubsystems f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (uniquelyErgodicSubsystems f).domRestrict μ =
      fun Y : uniquelyErgodicSubsystems f ↦ Y.val.uniqueInvariantMeasure Y.property :=
    funext fun Y ↦ hμ Y.val Y.property
  rw [heq]
  exact continuous_uniqueInvariantMeasure f

end UniqueErgodicityGenericity

/-! ### 2. Weak mixing $G_\delta$ and minimal weakly mixing criterion -/

section WeakMixingGenericity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma continuous_integral_abs_birkhoffAverage_sub_integral {T : X × X → X × X}
    (hT : Continuous T) (g : C(X × X, ℝ)) (n : ℕ) :
    Continuous fun ρ : ProbabilityMeasure (X × X) ↦
      ∫ p, |birkhoffAverage ℝ T g n p - ∫ q, g q ∂(ρ : Measure (X × X))|
        ∂(ρ : Measure (X × X)) := by
  let A : C(X × X, ℝ) := ⟨fun p ↦ birkhoffAverage ℝ T g n p, by
    simp only [birkhoffAverage, birkhoffSum]; fun_prop⟩
  let c : ProbabilityMeasure (X × X) → ℝ := fun ρ ↦ ∫ q, g q ∂(ρ : Measure (X × X))
  have hc_cont : Continuous c := ProbabilityMeasure.continuous_integral_of_compactSpace g
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let h₀ : C(X × X, ℝ) := ⟨fun p ↦ |A p - c ρ₀|, (A.continuous.sub continuous_const).abs⟩
  have hh₀_cont : Continuous fun ρ : ProbabilityMeasure (X × X) ↦
      ∫ p, h₀ p ∂(ρ : Measure (X × X)) :=
    ProbabilityMeasure.continuous_integral_of_compactSpace h₀
  have h1 : ∀ᶠ ρ : ProbabilityMeasure (X × X) in 𝓝 ρ₀, dist (c ρ) (c ρ₀) < ε / 2 :=
    Metric.tendsto_nhds.mp hc_cont.continuousAt (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ ρ : ProbabilityMeasure (X × X) in 𝓝 ρ₀,
      dist (∫ p, h₀ p ∂(ρ : Measure (X × X))) (∫ p, h₀ p ∂(ρ₀ : Measure (X × X))) < ε / 2 :=
    Metric.tendsto_nhds.mp hh₀_cont.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with ρ hρ1 hρ2
  rw [Real.dist_eq] at hρ1 hρ2 ⊢
  have hint_ρ : Integrable (fun p ↦ |A p - c ρ|) (ρ : Measure (X × X)) :=
    (A.continuous.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_h₀ : Integrable (fun p ↦ h₀ p) (ρ : Measure (X × X)) :=
    h₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : |∫ p, |A p - c ρ| ∂(ρ : Measure (X × X)) -
      ∫ p, h₀ p ∂(ρ : Measure (X × X))| ≤ |c ρ - c ρ₀| := by
    rw [← integral_sub hint_ρ hint_h₀, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ p, ‖|A p - c ρ| - h₀ p‖ ∂(ρ : Measure (X × X))
          ≤ ∫ _, |c ρ - c ρ₀| ∂(ρ : Measure (X × X)) :=
        integral_mono (hint_ρ.sub hint_h₀).norm (integrable_const _) fun p ↦ by
          rw [Real.norm_eq_abs]
          have hstep := abs_abs_sub_abs_le_abs_sub (A p - c ρ) (A p - c ρ₀)
          have hsub : (A p - c ρ) - (A p - c ρ₀) = -(c ρ - c ρ₀) := by ring
          rw [hsub, abs_neg] at hstep
          exact hstep
      _ = |c ρ - c ρ₀| := by simp
  change |∫ p, |A p - c ρ| ∂(ρ : Measure (X × X)) -
    ∫ p, h₀ p ∂(ρ₀ : Measure (X × X))| < ε
  linarith [abs_sub_le (∫ p, |A p - c ρ| ∂(ρ : Measure (X × X)))
    (∫ p, h₀ p ∂(ρ : Measure (X × X))) (∫ p, h₀ p ∂(ρ₀ : Measure (X × X)))]

private lemma ergodic_iff_forall_exists_integral_abs_birkhoffAverage_lt {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Y → Y} (hT : Continuous T) {ρ : Measure Y} [IsProbabilityMeasure ρ]
    (hmp : MeasurePreserving T ρ ρ) {D : ℕ → C(Y, ℝ)} (hD : DenseRange D) :
    Ergodic T ρ ↔
      ∀ k m : ℕ, ∃ n : ℕ,
        ∫ y, |birkhoffAverage ℝ T (D k) (n + 1) y - ∫ z, D k z ∂ρ| ∂ρ < 1 / ((m : ℝ) + 1) := by
  constructor
  · intro herg k m
    have hint : Integrable (D k) ρ := (D k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have htend := herg.tendsto_integral_abs_birkhoffAverage_sub_average hint
    simp_rw [average_eq_integral] at htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨N, ?_⟩
    have hlt := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
    exact hlt
  · intro h
    refine Ergodic.of_preimage_eq hmp fun A hA hTA ↦ ?_
    let ind : Y → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hind_Lp : MemLp ind 1 ρ :=
      memLp_indicator_const 1 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top ρ A))
    have hind_int : Integrable ind ρ := memLp_one_iff_integrable.mp hind_Lp
    have hind_iter : ∀ k : ℕ, ∀ y : Y, ind (T^[k] y) = ind y := fun k y ↦ by
      have hpre : T^[k] ⁻¹' A = A := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hTA]
      have hmem : T^[k] y ∈ A ↔ y ∈ A := by rw [← mem_preimage, hpre]
      by_cases hy : y ∈ A
      · simp [ind, hy, hmem.mpr hy]
      · simp [ind, hy, mt hmem.mp hy]
    have hind_avg : ∀ n : ℕ, birkhoffAverage ℝ T ind (n + 1) = ind := fun n ↦ by
      funext y
      simp only [birkhoffAverage, birkhoffSum, hind_iter, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, smul_eq_mul]
      rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    have hind_integral : ∫ y, ind y ∂ρ = ρ.real A := by
      simp [ind, integral_indicator_const _ hA]
    have hzero : ∫ y, |ind y - ρ.real A| ∂ρ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [zero_add]
      have hε3 : 0 < ε / 3 := by linarith
      have hdense := ContinuousMap.toLp_denseRange ℝ ρ ℝ (p := 1) ENNReal.one_ne_top
      obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp
        (hdense (hind_Lp.toLp ind)) (ε / 6) (by linarith)
      obtain ⟨_, ⟨k, rfl⟩, hgk⟩ := Metric.mem_closure_iff.mp (hD g) (ε / 6) (by linarith)
      have hg_int : Integrable g ρ := g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hk_int : Integrable (D k) ρ := (D k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hg_close : ∫ y, |g y - ind y| ∂ρ < ε / 6 := by
        have hnorm : ∫ y, |g y - ind y| ∂ρ =
            ‖ContinuousMap.toLp 1 ρ ℝ g - hind_Lp.toLp ind‖ := by
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          have hae : (fun y ↦ ((ContinuousMap.toLp 1 ρ ℝ g - hind_Lp.toLp ind : Lp ℝ 1 ρ) y)) =ᵐ[ρ]
              fun y ↦ g y - ind y := by
            filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ ℝ g) (hind_Lp.toLp ind),
              ContinuousMap.coeFn_toLp (p := 1) (μ := ρ) (𝕜 := ℝ) g,
              hind_Lp.coeFn_toLp] with y hsub hg_ae hind_ae
            rw [hsub, Pi.sub_apply, hg_ae, hind_ae]
          have hsub_int : Integrable (fun y ↦ g y - ind y) ρ := hg_int.sub hind_int
          rw [lintegral_congr_ae (hae.mono fun y hy ↦ by dsimp only at hy; rw [hy]),
            ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
        rw [hnorm, ← dist_eq_norm, dist_comm]
        exact hg_dist
      have hgk_close : ∫ y, |D k y - g y| ∂ρ < ε / 6 := by
        calc
          ∫ y, |D k y - g y| ∂ρ ≤ ∫ _, dist (D k) g ∂ρ :=
            integral_mono (hk_int.sub hg_int).abs (integrable_const _) fun y ↦ by
              have hle : dist (D k y) (g y) ≤ dist (D k) g := ContinuousMap.dist_apply_le_dist y
              rwa [Real.dist_eq] at hle
          _ = dist (D k) g := by simp
          _ < ε / 6 := by rwa [dist_comm]
      have hk_close : ∫ y, |D k y - ind y| ∂ρ < ε / 3 := by
        have hle : ∫ y, |D k y - ind y| ∂ρ ≤
            (∫ y, |D k y - g y| ∂ρ) + ∫ y, |g y - ind y| ∂ρ := by
          have h1 : Integrable (fun y ↦ |D k y - g y|) ρ := (hk_int.sub hg_int).abs
          have h2 : Integrable (fun y ↦ |g y - ind y|) ρ := (hg_int.sub hind_int).abs
          rw [← integral_add h1 h2]
          exact integral_mono (hk_int.sub hind_int).abs (h1.add h2) fun y ↦ abs_sub_le _ _ _
        linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε3
      obtain ⟨n, hn⟩ := h k m
      have havg_cont : Continuous (fun y : Y ↦ birkhoffAverage ℝ T (D k) (n + 1) y) := by
        simp only [birkhoffAverage, birkhoffSum]
        fun_prop
      have havg_int : Integrable (fun y : Y ↦ birkhoffAverage ℝ T (D k) (n + 1) y) ρ :=
        havg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hterm1 : ∫ y, |ind y - birkhoffAverage ℝ T (D k) (n + 1) y| ∂ρ < ε / 3 := by
        have hinv_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
          inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
        have hpt : ∀ y, |ind y - birkhoffAverage ℝ T (D k) (n + 1) y| ≤
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
              |D k (T^[j] y) - ind (T^[j] y)| := fun y ↦ by
          have h1 : ind y = birkhoffAverage ℝ T ind (n + 1) y :=
            (congrFun (hind_avg n) y).symm
          rw [h1]
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub,
            ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hinv_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hinv_nonneg
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [abs_sub_comm])
        have hdiff_int : Integrable (fun y ↦ |D k y - ind y|) ρ := (hk_int.sub hind_int).abs
        have hterm_int : ∀ j : ℕ, Integrable (fun y ↦ |D k (T^[j] y) - ind (T^[j] y)|) ρ :=
          fun j ↦ by
            have heq_f : (fun y ↦ |D k (T^[j] y) - ind (T^[j] y)|) =
                fun y ↦ |D k (T^[j] y) - ind y| := funext fun y ↦ by rw [hind_iter]
            rw [heq_f]
            exact ((((D k).continuous.comp (hT.iterate j)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).sub hind_int).abs
        have hint_rhs : Integrable (fun y ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (n + 1), |D k (T^[j] y) - ind (T^[j] y)|) ρ :=
          (integrable_sum_range _ hterm_int (n + 1)).const_mul _
        have hle := integral_mono (hind_int.sub havg_int).abs hint_rhs hpt
        rw [integral_const_mul, integral_sum_range _ hterm_int (n + 1)] at hle
        have heach : ∀ j ∈ Finset.range (n + 1),
            ∫ y, |D k (T^[j] y) - ind (T^[j] y)| ∂ρ = ∫ y, |D k y - ind y| ∂ρ := fun j _ ↦
          integral_comp_measurePreserving (hmp.iterate j) hdiff_int.aestronglyMeasurable
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at hle
        exact hle.trans_lt hk_close
      have hterm3 : |∫ y, D k y ∂ρ - ρ.real A| < ε / 3 := by
        rw [← hind_integral, ← integral_sub hk_int hind_int, ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_lt
          (by simpa [Real.norm_eq_abs] using hk_close)
      have htot : ∫ y, |ind y - ρ.real A| ∂ρ ≤
          (∫ y, |ind y - birkhoffAverage ℝ T (D k) (n + 1) y| ∂ρ) +
          (∫ y, |birkhoffAverage ℝ T (D k) (n + 1) y - ∫ z, D k z ∂ρ| ∂ρ) +
          |∫ z, D k z ∂ρ - ρ.real A| := by
        let f₁ : Y → ℝ := fun y ↦ |ind y - birkhoffAverage ℝ T (D k) (n + 1) y|
        let f₂ : Y → ℝ := fun y ↦ |birkhoffAverage ℝ T (D k) (n + 1) y - ∫ z, D k z ∂ρ|
        let f₃ : Y → ℝ := fun _ ↦ |∫ z, D k z ∂ρ - ρ.real A|
        have h1 : Integrable f₁ ρ := (hind_int.sub havg_int).abs
        have h2 : Integrable f₂ ρ := (havg_int.sub (integrable_const _)).abs
        have h3 : Integrable f₃ ρ := integrable_const _
        have h12 : Integrable (fun y ↦ f₁ y + f₂ y) ρ := h1.add h2
        have hconst : |∫ z, D k z ∂ρ - ρ.real A| = ∫ y, f₃ y ∂ρ := by simp [f₃]
        calc
          ∫ y, |ind y - ρ.real A| ∂ρ
              ≤ ∫ y, ((f₁ y + f₂ y) + f₃ y) ∂ρ :=
            integral_mono (hind_int.sub (integrable_const _)).abs (h12.add h3) fun y ↦ by
              dsimp [f₁, f₂, f₃]
              linarith [abs_sub_le (ind y) (birkhoffAverage ℝ T (D k) (n + 1) y) (ρ.real A),
                abs_sub_le (birkhoffAverage ℝ T (D k) (n + 1) y) (∫ z, D k z ∂ρ) (ρ.real A)]
          _ = (∫ y, (f₁ y + f₂ y) ∂ρ) + ∫ y, f₃ y ∂ρ := integral_add h12 h3
          _ = (∫ y, f₁ y ∂ρ) + (∫ y, f₂ y ∂ρ) + |∫ z, D k z ∂ρ - ρ.real A| := by
            rw [integral_add h1 h2, hconst]
      linarith
    have hae : (fun y ↦ |ind y - ρ.real A|) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
        (hind_int.sub (integrable_const _)).abs).mp hzero
    by_cases h0 : ρ.real A = 0
    · refine eventuallyEmptyOrUniv_iff.mpr (Or.inr ?_)
      filter_upwards [hae] with y hy hyA
      simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero, h0, ind, indicator_of_mem hyA] at hy
      exact one_ne_zero hy
    · refine eventuallyEmptyOrUniv_iff.mpr (Or.inl ?_)
      filter_upwards [hae] with y hy
      by_contra hyA
      simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero, ind, indicator_of_notMem hyA] at hy
      exact h0 hy.symm

/-- For any continuous map `f : X → X` on a compact metric Borel space `X`, the weakly mixing
measures form a $G_\delta$ subset of the space of `f`-invariant Borel probability measures. -/
theorem isGδ_isWeaklyMixing_invariantProbabilityMeasure {f : X → X} (hf : Continuous f) :
    IsGδ {μ : {μ : ProbabilityMeasure X //
        MeasurePreserving f (μ : Measure X) (μ : Measure X)} |
      IsWeaklyMixing f ((μ.val : ProbabilityMeasure X) : Measure X)} := by
  have : Nonempty C(X × X, ℝ) := ⟨ContinuousMap.const (X × X) 0⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq C(X × X, ℝ)
  let Φ : {μ : ProbabilityMeasure X // MeasurePreserving f (μ : Measure X) (μ : Measure X)} →
      ProbabilityMeasure (X × X) := fun μ ↦ μ.val.prod μ.val
  have hΦ_cont : Continuous Φ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_subtypeVal.prodMk continuous_subtypeVal)
  have heq : {μ : {μ : ProbabilityMeasure X //
        MeasurePreserving f (μ : Measure X) (μ : Measure X)} |
      IsWeaklyMixing f ((μ.val : ProbabilityMeasure X) : Measure X)} =
      ⋂ k : ℕ, ⋂ m : ℕ, ⋃ n : ℕ,
        Φ ⁻¹' {ρ : ProbabilityMeasure (X × X) |
          ∫ p, |birkhoffAverage ℝ (Prod.map f f) (D k) (n + 1) p -
            ∫ q, D k q ∂(ρ : Measure (X × X))| ∂(ρ : Measure (X × X)) <
            1 / ((m : ℝ) + 1)} := by
    ext μ
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, Φ]
    have hprod_coe : ((μ.val.prod μ.val : ProbabilityMeasure (X × X)) : Measure (X × X)) =
        (μ.val : Measure X).prod (μ.val : Measure X) := rfl
    rw [μ.property.isWeaklyMixing_iff_ergodic_prod_self]
    simpa only [hprod_coe] using
      ergodic_iff_forall_exists_integral_abs_birkhoffAverage_lt (hf.prodMap hf)
        (μ.property.prod μ.property) hD
  rw [heq]
  refine .iInter fun k ↦ .iInter fun m ↦ (isOpen_iUnion fun n ↦ ?_).isGδ
  exact (isOpen_lt (continuous_integral_abs_birkhoffAverage_sub_integral (hf.prodMap hf) (D k)
    (n + 1)) continuous_const).preimage hΦ_cont

omit [CompactSpace X] in
private lemma isWeaklyMixing_iff_map_subtype_val {f : X ≃ₜ X} {Y : SubsystemSpace f}
    {μ : Measure Y} [IsProbabilityMeasure μ] (hmp : MeasurePreserving (⇑Y.restrictHomeomorph) μ μ) :
    IsWeaklyMixing (⇑Y.restrictHomeomorph) μ ↔ IsWeaklyMixing (⇑f) (μ.map Subtype.val) := by
  have : IsProbabilityMeasure (μ.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtypeVal.measurable.aemeasurable).mpr
      inferInstance
  have hmap_mp : MeasurePreserving (Subtype.val : Y → X) μ (μ.map Subtype.val) :=
    ⟨continuous_subtypeVal.measurable, rfl⟩
  constructor
  · intro hwm
    exact hmap_mp.isWeaklyMixing_of_semiconj hwm f.continuous.measurable
      Y.semiconj_subtype_val_restrictHomeomorph
  · intro hwm
    rw [isWeaklyMixing_prob_iff] at hwm ⊢
    refine ⟨hmp, fun A B hA hB ↦ ?_⟩
    have hEmb := MeasurableEmbedding.subtypeVal Y.isClosed.measurableSet
    have hA' : MeasurableSet (Subtype.val '' A) := hEmb.measurableSet_image.mpr hA
    have hB' : MeasurableSet (Subtype.val '' B) := hEmb.measurableSet_image.mpr hB
    have hmeas_eq : ∀ S : Set Y, MeasurableSet S →
        (μ.map Subtype.val).real (Subtype.val '' S) = μ.real S := fun S _ ↦ by
      have hmap : (μ.map Subtype.val) (Subtype.val '' S) = μ (Subtype.val ⁻¹' (Subtype.val '' S)) :=
        hEmb.map_apply μ (Subtype.val '' S)
      exact congrArg ENNReal.toReal
        (hmap.trans (by rw [Set.preimage_image_eq S Subtype.val_injective]))
    have hinter_eq : ∀ k : ℕ,
        (μ.map Subtype.val).real ((⇑f)^[k] ⁻¹' (Subtype.val '' A) ∩ Subtype.val '' B) =
          μ.real ((⇑Y.restrictHomeomorph)^[k] ⁻¹' A ∩ B) := fun k ↦ by
      have hset : Subtype.val ⁻¹' ((⇑f)^[k] ⁻¹' (Subtype.val '' A) ∩ Subtype.val '' B) =
          (⇑Y.restrictHomeomorph)^[k] ⁻¹' A ∩ B := by
        ext y
        simp only [mem_preimage, mem_inter_iff, ← Y.coe_restrictHomeomorph_iterate,
          Subtype.val_injective.mem_set_image]
      have hmap : (μ.map Subtype.val) ((⇑f)^[k] ⁻¹' (Subtype.val '' A) ∩ Subtype.val '' B) =
          μ (Subtype.val ⁻¹' ((⇑f)^[k] ⁻¹' (Subtype.val '' A) ∩ Subtype.val '' B)) :=
        hEmb.map_apply μ _
      exact congrArg ENNReal.toReal (hmap.trans (by rw [hset]))
    simpa only [hinter_eq, hmeas_eq A hA, hmeas_eq B hB] using hwm.2 hA' hB'

/-- On a compact metric Borel space `X`, the locus `weaklyMixingMeasureSubsystems f` is a $G_\delta$
set in `SubsystemSpace f`. -/
theorem isGδ_weaklyMixingMeasureSubsystems (f : X ≃ₜ X) :
    IsGδ (weaklyMixingMeasureSubsystems f) := by
  let ψ : uniquelyErgodicSubsystems f →
      {μ : ProbabilityMeasure X // MeasurePreserving (⇑f) (μ : Measure X) (μ : Measure X)} :=
    fun Y ↦ ⟨Y.val.uniqueInvariantMeasure Y.property,
        Y.val.measurePreserving_uniqueInvariantMeasure Y.property⟩
  have hψ_cont : Continuous ψ :=
    (continuous_uniqueInvariantMeasure f).subtype_mk _
  let WM : Set {μ : ProbabilityMeasure X //
      MeasurePreserving (⇑f) (μ : Measure X) (μ : Measure X)} :=
    {μ | IsWeaklyMixing (⇑f) ((μ.val : ProbabilityMeasure X) : Measure X)}
  have hpre_gδ : IsGδ (ψ ⁻¹' WM) :=
    (isGδ_isWeaklyMixing_invariantProbabilityMeasure f.continuous).preimage hψ_cont
  obtain ⟨S, hS_open, hS_count, hS_eq⟩ := hpre_gδ
  choose U hU_open hU_pre using fun s (hs : s ∈ S) ↦ isOpen_induced_iff.mp (hS_open s hs)
  have hwm_eq : weaklyMixingMeasureSubsystems f =
      uniquelyErgodicSubsystems f ∩ ⋂ (s : Set (uniquelyErgodicSubsystems f)) (hs : s ∈ S),
        U s hs := by
    ext Y
    simp only [mem_weaklyMixingMeasureSubsystems_iff, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hY, hwm⟩
      refine ⟨hY, fun s hs ↦ ?_⟩
      have : IsProbabilityMeasure hY.uniqueErgodicMeasure :=
        hY.isProbabilityMeasure_uniqueErgodicMeasure
      have hwm' : (⟨Y, hY⟩ : uniquelyErgodicSubsystems f) ∈ ψ ⁻¹' WM :=
        (isWeaklyMixing_iff_map_subtype_val hY.measurePreserving_uniqueErgodicMeasure).mp hwm
      have hmem : (⟨Y, hY⟩ : uniquelyErgodicSubsystems f) ∈ ⋂₀ S := hS_eq.symm ▸ hwm'
      have hs_mem : (⟨Y, hY⟩ : uniquelyErgodicSubsystems f) ∈ s := mem_sInter.mp hmem s hs
      rwa [← hU_pre s hs] at hs_mem
    · rintro ⟨hY, hmem⟩
      refine ⟨hY, ?_⟩
      have : IsProbabilityMeasure hY.uniqueErgodicMeasure :=
        hY.isProbabilityMeasure_uniqueErgodicMeasure
      have hmem_sInter : (⟨Y, hY⟩ : uniquelyErgodicSubsystems f) ∈ ⋂₀ S :=
        mem_sInter.mpr fun s hs ↦ (hU_pre s hs) ▸ hmem s hs
      have hwm' : (⟨Y, hY⟩ : uniquelyErgodicSubsystems f) ∈ ψ ⁻¹' WM := hS_eq ▸ hmem_sInter
      exact (isWeaklyMixing_iff_map_subtype_val hY.measurePreserving_uniqueErgodicMeasure).mpr hwm'
  rw [hwm_eq]
  exact (isGδ_uniquelyErgodicSubsystems f).inter
    (.biInter hS_count fun s hs ↦ (hU_open s hs).isGδ)

/-- Every subsystem that is both minimal and uniquely ergodic with a weakly mixing invariant
measure is topologically weakly mixing. -/
theorem isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure {f : X ≃ₜ X}
    {Y : SubsystemSpace f} (hmin : Y ∈ minimalSubsystems f)
    (hwm : Y ∈ weaklyMixingMeasureSubsystems f) :
    IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) := by
  rcases hwm with ⟨hY, hwm⟩
  have hmin_univ : IsMinimalSubset (⇑Y.restrictHomeomorph) (Set.univ : Set Y) :=
    mem_minimalSubsystems_iff_isMinimalSubset_univ.mp hmin
  have hstrict : IsStrictlyErgodic (⇑Y.restrictHomeomorph) :=
    ⟨Y.restrictHomeomorph.continuous, hmin_univ, hY⟩
  obtain ⟨hY', hopenPos⟩ :=
    (isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure
      Y.restrictHomeomorph.continuous).mp hstrict
  have : IsProbabilityMeasure hY.uniqueErgodicMeasure :=
    hY.isProbabilityMeasure_uniqueErgodicMeasure
  have : hY.uniqueErgodicMeasure.IsOpenPosMeasure := by
    have heq : hY.uniqueErgodicMeasure = hY'.uniqueErgodicMeasure :=
      hY'.eq_uniqueErgodicMeasure hY.measurePreserving_uniqueErgodicMeasure
        hY.isProbabilityMeasure_uniqueErgodicMeasure
    exact heq ▸ hopenPos
  let T : Y × Y → Y × Y := Prod.map (⇑Y.restrictHomeomorph) (⇑Y.restrictHomeomorph)
  let ρ : Measure (Y × Y) := hY.uniqueErgodicMeasure.prod hY.uniqueErgodicMeasure
  have herg : Ergodic T ρ :=
    (hY.measurePreserving_uniqueErgodicMeasure.isWeaklyMixing_iff_ergodic_prod_self).mp hwm
  intro U V hU hUne hV hVne
  let S : Set (Y × Y) := ⋃ n : ℕ, T^[n] ⁻¹' V
  have hT_cont : Continuous T :=
    Y.restrictHomeomorph.continuous.prodMap Y.restrictHomeomorph.continuous
  have hS_open : IsOpen S := isOpen_iUnion fun n ↦ hV.preimage (hT_cont.iterate n)
  have hpre_sub : T ⁻¹' S ⊆ S := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    simpa only [mem_preimage, Function.iterate_succ_apply] using hn
  have hae := herg.ae_empty_or_univ_of_preimage_ae_le hS_open.measurableSet.nullMeasurableSet
    (Filter.Eventually.of_forall fun p hp ↦ hpre_sub hp)
  have hV_pos : ρ V ≠ 0 := hV.measure_ne_zero ρ hVne
  have hS_univ : S =ᵐ[ρ] (Set.univ : Set (Y × Y)) := by
    rcases hae with h0 | h1
    · exfalso
      have hS0 : ρ S = 0 := ae_eq_empty.mp h0
      exact hV_pos (measure_mono_null (subset_iUnion (fun n : ℕ ↦ T^[n] ⁻¹' V) 0) hS0)
    · exact h1
  have hU_pos : ρ U ≠ 0 := hU.measure_ne_zero ρ hUne
  have hUS_ne : (U ∩ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hU_sub : U ⊆ Sᶜ := fun p hpU hpS ↦ by
      have : p ∈ (∅ : Set (Y × Y)) := hne ▸ ⟨hpU, hpS⟩
      exact this
    exact hU_pos (measure_mono_null hU_sub (ae_eq_univ.mp hS_univ))
  rcases hUS_ne with ⟨p, hpU, hpS⟩
  obtain ⟨n, hpn⟩ := mem_iUnion.mp hpS
  exact ⟨n, T^[n] p, ⟨p, hpU, rfl⟩, hpn⟩

/-- Every subsystem in `minimalSubsystems f ∩ weaklyMixingMeasureSubsystems f` belongs to
`topologicallyWeaklyMixingSubsystems f`. -/
theorem minimal_inter_weaklyMixingMeasure_subset_topologicallyWeaklyMixing (f : X ≃ₜ X) :
    minimalSubsystems f ∩ weaklyMixingMeasureSubsystems f ⊆
      topologicallyWeaklyMixingSubsystems f :=
  fun _ ⟨hmin, hwm⟩ ↦ isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure hmin hwm

end WeakMixingGenericity

end Dynamics
