module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import PaperLib.Dynamics.TopologicalEntropy.Metric
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Discrete-Time Misiurewicz Lower Variational Bound for Topological Pressure

This module proves the lower half of the discrete-time variational principle for continuous maps on
compact metric spaces with finite topological entropy, following Misiurewicz (1976), entirely in
standard Lean axioms without any unproved axioms.

## Main declarations

- `Dynamics.exists_measurePreserving_freeEnergy_ge_sub`: for every `ε > 0`, constructs an
  `f`-invariant Borel probability measure `ν` satisfying
  `(topologicalPressure f Φ Set.univ).toReal - ε ≤ (kolmogorovSinaiEntropy f ν).toReal + ∫ Φ ∂ν`.
-/

@[expose] public section

open ENNReal ExpGrowth Filter Finset Function MeasureTheory Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Dynamics

/-! ### Part 3: Lower Variational Bound (Misiurewicz) -/

section LowerBound

private lemma netPartitionSum_ne_top_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) {Φ : X → ℝ} (hΦ : Continuous Φ)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n ≠ ⊤ := by
  classical
  obtain ⟨MΦ, hMΦ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hΦ).isBounded
  have hMΦ' : ∀ x : X, |Φ x| ≤ MΦ := fun x ↦ by
    simpa [Real.norm_eq_abs] using hMΦ (Φ x) (mem_image_of_mem Φ (Set.mem_univ x))
  have hex_η : ∃ η > 0, ∀ u v : X, dist u v < η → ∀ k < n, dist (f^[k] u) (f^[k] v) < δ := by
    induction n with
    | zero => exact ⟨1, one_pos, fun _ _ _ k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩
    | succ m ih =>
      obtain ⟨η₁, hη₁, h1⟩ := ih
      obtain ⟨η₂, hη₂, h2⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (hf.iterate m)) δ hδ
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun u v huv k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · exact h1 u v (huv.trans_le (min_le_left _ _)) k hkm
      · exact h2 (huv.trans_le (min_le_right _ _))
  obtain ⟨η, hη, hη_uc⟩ := hex_η
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x η) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hη⟩)
  have hle : netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n ≤
      ENNReal.ofReal ((t.card : ℝ) * Real.exp ((n : ℝ) * MΦ)) := by
    rw [netPartitionSum_def]
    refine iSup₂_le fun s hs ↦ ?_
    have hpick_ex : ∀ x : X, x ∈ s → ∃ z ∈ t, x ∈ Metric.ball z η := fun x _ ↦ by
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
      exact ⟨z, hz, hxz⟩
    let pick : X → X := fun x ↦ if hx : x ∈ s then (hpick_ex x hx).choose else x
    have hcard : s.card ≤ t.card := by
      refine Finset.card_le_card_of_injOn pick (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      · rw [Finset.mem_coe] at hx ⊢
        simp only [pick, hx, ↓reduceDIte]
        exact (hpick_ex x hx).choose_spec.1
      · rw [Finset.mem_coe] at hx hy
        by_contra hne
        have hzx : pick x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball x := by
          simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
          intro k hk
          have hball : x ∈ Metric.ball (pick x) η := by
            simp only [pick, hx, ↓reduceDIte]; exact (hpick_ex x hx).choose_spec.2
          exact hη_uc _ _ (Metric.mem_ball.mp hball) k hk
        have hzy : pick x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball y := by
          simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
          intro k hk
          have hball : y ∈ Metric.ball (pick x) η := by
            rw [hxy]; simp only [pick, hy, ↓reduceDIte]; exact (hpick_ex y hy).choose_spec.2
          exact hη_uc _ _ (Metric.mem_ball.mp hball) k hk
        exact Set.disjoint_left.mp (hs.2 hx hy hne) hzx hzy
    calc ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x))
        ≤ ∑ _x ∈ s, ENNReal.ofReal (Real.exp ((n : ℝ) * MΦ)) := by
          refine Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          calc birkhoffSum f Φ n x = ∑ k ∈ Finset.range n, Φ (f^[k] x) := rfl
            _ ≤ ∑ _k ∈ Finset.range n, MΦ :=
                Finset.sum_le_sum fun k _ ↦ (abs_le.mp (hMΦ' _)).2
            _ = (n : ℝ) * MΦ := by simp
      _ = ENNReal.ofReal ((s.card : ℝ) * Real.exp ((n : ℝ) * MΦ)) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((t.card : ℝ) * Real.exp ((n : ℝ) * MΦ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hcard) (Real.exp_nonneg _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Existence of a finite measurable `ν`-continuity partition of diameter `< δ`. -/
private lemma exists_null_frontier_partition {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ B ∈ P.parts, MeasurableSet B) ∧
      (∀ B ∈ P.parts, ν (frontier B) = 0) ∧
      (∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) := by
  classical
  have hex_r : ∀ x : X, ∃ r ∈ Set.Ioo (0 : ℝ) (δ / 2), ν (frontier (Metric.ball x r)) = 0 := by
    intro x
    obtain ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x} (half_pos hδ)
    exact ⟨r, hr, by simpa [Metric.thickening_singleton] using hfr⟩
  let rad : X → ℝ := fun x ↦ (hex_r x).choose
  have hrad_pos : ∀ x : X, 0 < rad x := fun x ↦ (hex_r x).choose_spec.1.1
  have hrad_lt : ∀ x : X, rad x < δ / 2 := fun x ↦ (hex_r x).choose_spec.1.2
  have hrad_fr : ∀ x : X, ν (frontier (Metric.ball x (rad x))) = 0 :=
    fun x ↦ (hex_r x).choose_spec.2
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (rad x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
  let m : ℕ := F.card
  let enum : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Fin m → Set X := fun i ↦ Metric.ball (enum i).val (rad (enum i).val)
  have hV_open : ∀ i : Fin m, IsOpen (V i) := fun _ ↦ Metric.isOpen_ball
  have hV_fr : ∀ i : Fin m, ν (frontier (V i)) = 0 := fun i ↦ hrad_fr (enum i).val
  have hV_cov : ∀ x : X, ∃ i : Fin m, x ∈ V i := fun x ↦ by
    obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
    exact ⟨enum.symm ⟨c, hcF⟩, by simpa [V] using hxc⟩
  -- Disjointify `V` into `A i = V i \ ⋃_{j < i} V j`.
  let A : Fin m → Set X := fun i ↦ V i \ ⋃ j ∈ Finset.univ.filter (· < i), V j
  have hA_meas : ∀ i : Fin m, MeasurableSet (A i) := fun i ↦
    (hV_open i).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hV_open j).measurableSet)
  have hA_fr : ∀ i : Fin m, ν (frontier (A i)) = 0 := fun i ↦ by
    have hsub : frontier (A i) ⊆
        frontier (V i) ∪ ⋃ j ∈ Finset.univ.filter (· < i), frontier (V j) := by
      dsimp [A]
      rw [Set.sdiff_eq]
      refine (frontier_inter_subset _ _).trans ?_
      refine Set.union_subset
        ((Set.inter_subset_left).trans Set.subset_union_left)
        ((Set.inter_subset_right).trans ?_)
      rw [frontier_compl]
      exact (Finset.frontier_biUnion_subset _ V).trans Set.subset_union_right
    refine le_antisymm ?_ (by positivity)
    calc ν (frontier (A i))
        ≤ ν (frontier (V i) ∪ ⋃ j ∈ Finset.univ.filter (· < i), frontier (V j)) :=
          measure_mono hsub
      _ ≤ ν (frontier (V i)) + ν (⋃ j ∈ Finset.univ.filter (· < i), frontier (V j)) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ j ∈ Finset.univ.filter (· < i), ν (frontier (V j)) := by
          rw [hV_fr i]
          exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ = 0 := by simp [hV_fr]
  have hA_diam : ∀ i : Fin m, ∀ x ∈ A i, ∀ y ∈ A i, dist x y < δ := fun i x hx y hy ↦ by
    have hxV : dist x (enum i).val < rad (enum i).val := Metric.mem_ball.mp hx.1
    have hyV : dist y (enum i).val < rad (enum i).val := Metric.mem_ball.mp hy.1
    rw [dist_comm] at hyV
    linarith [dist_triangle x (enum i).val y, hrad_lt (enum i).val]
  have hA_disj : ∀ i j : Fin m, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩)
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        hxi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩)
  have hA_cov : ∀ x : X, ∃ i : Fin m, x ∈ A i := fun x ↦ by
    let s := Finset.univ.filter (fun i : Fin m ↦ x ∈ V i)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hV_cov x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ : Fin m := s.min' hs
    have hi₀ : i₀ ∈ s := Finset.min'_mem s hs
    refine ⟨i₀, (Finset.mem_filter.mp hi₀).2, fun hmem ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    exact (Finset.min'_le s j hj_mem).not_gt (Finset.mem_filter.mp hj).2
  let SA : Finset (Set X) := Finset.univ.image A
  have hSA_indep : SA.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    exact hA_disj i₁ i₂ fun h ↦ hne (congrArg A h)
  have hSA_sup : SA.sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, SA,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := hA_cov x
    exact ⟨A i, ⟨i, rfl⟩, hi⟩
  let P : Finpartition (Set.univ : Set X) := Finpartition.ofErase SA hSA_indep hSA_sup
  refine ⟨P, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact hA_meas i
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact hA_fr i
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact hA_diam i

private lemma isProb_map {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → X} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Null-frontier property is preserved under `P.dynamicalRefinement f q` for continuous
measure-preserving `f`. -/
private lemma null_frontier_dynamicalRefinement {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ν : Measure X} (hν : MeasurePreserving f ν ν) {P : Finpartition (Set.univ : Set X)}
    (hfr : ∀ B ∈ P.parts, ν (frontier B) = 0) :
    ∀ (q : ℕ) (D : Set X), D ∈ (P.dynamicalRefinement f q).parts → ν (frontier D) = 0
  | 0, D, hD => by
      have hDu : D = Set.univ := Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hD)
      rw [hDu, frontier_univ, measure_empty]
  | q + 1, D, hD => by
      rw [Finpartition.dynamicalRefinement_succ] at hD
      obtain ⟨_, B, C, ⟨hB, _, hC⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD
      have hfrC : ν (frontier C) = 0 := null_frontier_dynamicalRefinement hf hν hfr q C hC
      have hfr_pre : ν (frontier (f ⁻¹' C)) = 0 := by
        refine le_antisymm ?_ (by positivity)
        calc ν (frontier (f ⁻¹' C))
            ≤ ν (f ⁻¹' frontier C) := measure_mono (hf.frontier_preimage_subset C)
          _ = ν (frontier C) :=
              hν.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet
          _ = 0 := hfrC
      refine le_antisymm ?_ (by positivity)
      calc ν (frontier (B ∩ f ⁻¹' C))
          ≤ ν (frontier B ∩ closure (f ⁻¹' C) ∪ closure B ∩ frontier (f ⁻¹' C)) :=
            measure_mono (frontier_inter_subset _ _)
        _ ≤ ν (frontier B) + ν (frontier (f ⁻¹' C)) :=
            (measure_union_le _ _).trans (add_le_add (measure_mono Set.inter_subset_left)
              (measure_mono Set.inter_subset_right))
        _ = 0 := by rw [hfr B hB, hfr_pre, add_zero]

/-- Misiurewicz block subadditivity for any probability measure `σ` (not necessarily invariant). -/
private lemma block_subadditivity_partitionEntropy {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ B ∈ P.parts, MeasurableSet B) (σ : Measure X) [IsProbabilityMeasure σ]
    {q n : ℕ} (hq : 1 ≤ q) (hn : q ≤ n) (j : ℕ) (hj : j < q) :
    partitionEntropy σ (P.dynamicalRefinement f n) ≤
      (∑ l ∈ Finset.range ((n - j) / q),
        partitionEntropy (σ.map (f^[j + l * q])) (P.dynamicalRefinement f q)) +
        2 * (q : ℝ) * Real.log P.parts.card := by
  let a : ℕ := (n - j) / q
  let r : ℕ := n - (j + a * q)
  have hjaq_le : j + a * q ≤ n := by
    have h1 : a * q ≤ n - j := by rw [mul_comm]; exact Nat.mul_div_le (n - j) q
    omega
  have hr_lt : r < q := by
    have h1 : n - j < (a + 1) * q := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (n - j) hq
    have h2 : (a + 1) * q = a * q + q := by ring
    omega
  have hPq_meas : ∀ D ∈ (P.dynamicalRefinement f q).parts, MeasurableSet D := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf q
  have hblocks : ∀ m : ℕ, ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (P.dynamicalRefinement f (m * q)) ≤
        ∑ l ∈ Finset.range m,
          partitionEntropy (μ.map (f^[l * q])) (P.dynamicalRefinement f q) := by
    intro m
    induction m with
    | zero => intro μ _; simp
    | succ m ih =>
      intro μ _
      have hsucc : (m + 1) * q = q + m * q := by ring
      rw [hsucc, Finpartition.dynamicalRefinement_add]
      have hmpq : MeasurePreserving (f^[q]) μ (μ.map (f^[q])) := ⟨hf.iterate q, rfl⟩
      have hprobq : IsProbabilityMeasure (μ.map (f^[q])) := isProb_map (hf.iterate q)
      have hmeas_mq : ∀ D ∈ (P.dynamicalRefinement f (m * q)).parts, MeasurableSet D := fun _ ↦
        P.measurableSet_of_mem_dynamicalRefinement hP hf (m * q)
      calc partitionEntropy μ (P.dynamicalRefinement f q ⊓
            (P.dynamicalRefinement f (m * q)).preimage (f^[q]))
          ≤ partitionEntropy μ (P.dynamicalRefinement f q) +
            partitionEntropy μ ((P.dynamicalRefinement f (m * q)).preimage (f^[q])) :=
            partitionEntropy_inf_le_add hPq_meas
              (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hmeas_mq (hf.iterate q))
        _ = partitionEntropy μ (P.dynamicalRefinement f q) +
            partitionEntropy (μ.map (f^[q])) (P.dynamicalRefinement f (m * q)) := by
            rw [hmpq.partitionEntropy_preimage hmeas_mq]
        _ ≤ partitionEntropy μ (P.dynamicalRefinement f q) +
            ∑ l ∈ Finset.range m,
              partitionEntropy ((μ.map (f^[q])).map (f^[l * q]))
                (P.dynamicalRefinement f q) :=
            add_le_add le_rfl (@ih (μ.map (f^[q])) hprobq)
        _ = ∑ l ∈ Finset.range (m + 1),
              partitionEntropy (μ.map (f^[l * q])) (P.dynamicalRefinement f q) := by
            rw [Finset.sum_range_succ']
            simp only [zero_mul, Function.iterate_zero, Measure.map_id, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate q), ← Function.iterate_add,
              show l * q + q = (l + 1) * q by ring]
  have hsplit : n = j + (a * q + r) := by omega
  have hmpj : MeasurePreserving (f^[j]) σ (σ.map (f^[j])) := ⟨hf.iterate j, rfl⟩
  have hprobj : IsProbabilityMeasure (σ.map (f^[j])) := isProb_map (hf.iterate j)
  have hmpar : MeasurePreserving (f^[a * q]) (σ.map (f^[j]))
      ((σ.map (f^[j])).map (f^[a * q])) := ⟨hf.iterate (a * q), rfl⟩
  have hprobr : IsProbabilityMeasure ((σ.map (f^[j])).map (f^[a * q])) :=
    @isProb_map X _ _ hprobj _ (hf.iterate (a * q))
  have hmeas_j : ∀ D ∈ (P.dynamicalRefinement f j).parts, MeasurableSet D := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf j
  have hmeas_ar : ∀ D ∈ (P.dynamicalRefinement f (a * q + r)).parts, MeasurableSet D := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf (a * q + r)
  have hmeas_aq : ∀ D ∈ (P.dynamicalRefinement f (a * q)).parts, MeasurableSet D := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf (a * q)
  have hmeas_r : ∀ D ∈ (P.dynamicalRefinement f r).parts, MeasurableSet D := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf r
  have h1 : partitionEntropy σ (P.dynamicalRefinement f n) ≤
      partitionEntropy σ (P.dynamicalRefinement f j) +
        partitionEntropy (σ.map (f^[j])) (P.dynamicalRefinement f (a * q + r)) := by
    rw [hsplit, Finpartition.dynamicalRefinement_add]
    exact (partitionEntropy_inf_le_add hmeas_j
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hmeas_ar (hf.iterate j))).trans_eq
      (by rw [hmpj.partitionEntropy_preimage hmeas_ar])
  have h2 : partitionEntropy (σ.map (f^[j])) (P.dynamicalRefinement f (a * q + r)) ≤
      partitionEntropy (σ.map (f^[j])) (P.dynamicalRefinement f (a * q)) +
        partitionEntropy ((σ.map (f^[j])).map (f^[a * q])) (P.dynamicalRefinement f r) := by
    rw [Finpartition.dynamicalRefinement_add]
    exact (@partitionEntropy_inf_le_add X _ (σ.map (f^[j])) _ _ hprobj hmeas_aq
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hmeas_r (hf.iterate (a * q)))).trans_eq
      (by rw [hmpar.partitionEntropy_preimage hmeas_r])
  have h3 := @hblocks a (σ.map (f^[j])) hprobj
  have h3_eq : ∑ l ∈ Finset.range a,
      partitionEntropy ((σ.map (f^[j])).map (f^[l * q])) (P.dynamicalRefinement f q) =
      ∑ l ∈ Finset.range a,
        partitionEntropy (σ.map (f^[j + l * q])) (P.dynamicalRefinement f q) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate j), ← Function.iterate_add,
      add_comm (l * q) j]
  have hj_bd : partitionEntropy σ (P.dynamicalRefinement f j) ≤ (q : ℝ) * Real.log P.parts.card :=
    (partitionEntropy_dynamicalRefinement_le hf hP j σ).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (Real.log_natCast_nonneg _))
  have hr_bd : partitionEntropy ((σ.map (f^[j])).map (f^[a * q])) (P.dynamicalRefinement f r) ≤
      (q : ℝ) * Real.log P.parts.card :=
    (@partitionEntropy_dynamicalRefinement_le X _ f hf P hP r _ hprobr).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) (Real.log_natCast_nonneg _))
  linarith

/-- **Misiurewicz Lower Variational Bound**: for every continuous map `f` on a compact nonempty
Borel metric space `X` with finite topological entropy, continuous potential `Φ`, and `ε > 0`,
there exists an `f`-invariant Borel probability measure `ν` whose free energy is within `ε` of
`(topologicalPressure f Φ Set.univ).toReal`. -/
theorem exists_measurePreserving_freeEnergy_ge_sub
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {Φ : X → ℝ} (hΦ : Continuous Φ)
    (hent : coverEntropy f (Set.univ : Set X) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving f ν ν ∧
      (topologicalPressure f Φ (Set.univ : Set X)).toReal - ε ≤
        (kolmogorovSinaiEntropy f ν).toReal + ∫ x, Φ x ∂ν := by
  classical
  obtain ⟨MΦ, hMΦ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hΦ).isBounded
  have hMΦ' : ∀ x ∈ (Set.univ : Set X), |Φ x| ≤ MΦ := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hMΦ (Φ x) (mem_image_of_mem Φ (Set.mem_univ x))
  have hP_ne_bot : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊥ :=
    topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _) hMΦ'
  have hP_ne_top : topologicalPressure f Φ (Set.univ : Set X) ≠ ⊤ :=
    topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent hMΦ'
  set Ptop : ℝ := (topologicalPressure f Φ (Set.univ : Set X)).toReal
  have hP_coe : (Ptop : EReal) = topologicalPressure f Φ (Set.univ : Set X) :=
    EReal.coe_toReal hP_ne_top hP_ne_bot
  -- Step 1: Pick `δ > 0` with `Ptop - ε < netPressureEntourage f Φ univ (metricEntourage δ)`.
  have hlt_top : ((Ptop - ε : ℝ) : EReal) < topologicalPressure f Φ (Set.univ : Set X) := by
    rw [← hP_coe, EReal.coe_lt_coe_iff]; linarith
  rw [topologicalPressure_def] at hlt_top
  obtain ⟨U, hU_lt⟩ := lt_iSup_iff.mp hlt_top
  obtain ⟨hU, hU_lt'⟩ := lt_iSup_iff.mp hU_lt
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
  have hsub_U : metricEntourage (X := X) δ ⊆ U := fun p hp ↦ hδU hp
  have hnet_gt : ((Ptop - ε : ℝ) : EReal) <
      netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) :=
    hU_lt'.trans_le (netPressureEntourage_antitone f Φ Set.univ hsub_U)
  have hnet_le_top : netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) ≤
      topologicalPressure f Φ (Set.univ : Set X) :=
    netPressureEntourage_le_topologicalPressure f Φ Set.univ
      (Metric.mem_uniformity_dist.mpr ⟨δ, hδ, fun {_ _} h ↦ h⟩)
  have hnet_ne_top : netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) ≠ ⊤ :=
    (hnet_le_top.trans_lt (lt_top_iff_ne_top.mpr hP_ne_top)).ne
  have hnet_ne_bot : netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) ≠ ⊥ :=
    (EReal.bot_lt_coe (Ptop - ε) |>.trans hnet_gt).ne'
  set α : ℝ := (netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ)).toReal
  have hα_coe : (α : EReal) = netPressureEntourage f Φ (Set.univ : Set X) (metricEntourage δ) :=
    EReal.coe_toReal hnet_ne_top hnet_ne_bot
  have hP_sub_lt_α : Ptop - ε < α := EReal.coe_lt_coe_iff.mp (hnet_gt.trans_eq hα_coe.symm)
  -- Step 2: For each `n`, pick a finite `(metricEntourage δ, n)`-net `E n` with sum ≥ S_n / 2.
  have hex_E : ∀ n : ℕ, ∃ E : Finset X,
      IsDynNetIn f (Set.univ : Set X) (metricEntourage δ) n (E : Set X) ∧
      (1 / 2 : ℝ≥0∞) * netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n ≤
        ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x)) := fun n ↦ by
    let S := netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n
    have hS_pos : 0 < S := netPartitionSum_pos Φ (metricEntourage δ) n Set.univ_nonempty
    have hS_ne_top : S ≠ ⊤ := netPartitionSum_ne_top_of_compact hf hΦ hδ n
    have hhalf_lt : (1 / 2 : ℝ≥0∞) * S < S := by
      have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by
        rw [one_div]; exact ENNReal.inv_lt_one.mpr one_lt_two
      simpa only [mul_comm S, one_mul] using ENNReal.mul_lt_mul_right hS_pos.ne' hS_ne_top hhalf
    rw [show S = ⨆ (E : Finset X) (_ : IsDynNetIn f Set.univ (metricEntourage δ) n E),
      ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x)) from netPartitionSum_def ..]
      at hhalf_lt
    obtain ⟨E, hE_lt⟩ := lt_iSup_iff.mp hhalf_lt
    obtain ⟨hE_net, hE_val⟩ := lt_iSup_iff.mp hE_lt
    exact ⟨E, hE_net, hE_val.le⟩
  let E : ℕ → Finset X := fun n ↦ (hex_E n).choose
  have hE_net : ∀ n : ℕ, IsDynNetIn f (Set.univ : Set X) (metricEntourage δ) n (E n : Set X) :=
    fun n ↦ (hex_E n).choose_spec.1
  have hE_ge : ∀ n : ℕ, (1 / 2 : ℝ≥0∞) *
      netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n ≤
      ∑ x ∈ E n, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x)) :=
    fun n ↦ (hex_E n).choose_spec.2
  let W : ℕ → ℝ := fun n ↦ ∑ x ∈ E n, Real.exp (birkhoffSum f Φ n x)
  have hW_ofReal : ∀ n : ℕ, ENNReal.ofReal (W n) =
      ∑ x ∈ E n, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x)) := fun n ↦
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hW_pos : ∀ n : ℕ, 0 < W n := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (W n) := by
      rw [hW_ofReal]
      have h1 : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) *
          netPartitionSum f Φ (Set.univ : Set X) (metricEntourage δ) n :=
        ENNReal.mul_pos (by simp)
          (netPartitionSum_pos Φ (metricEntourage δ) n Set.univ_nonempty).ne'
      exact h1.trans_le (hE_ge n)
    exact ENNReal.ofReal_pos.mp hpos
  have hW_expGrowth : expGrowthSup (fun n ↦ ENNReal.ofReal (W n)) = (α : EReal) := by
    rw [hα_coe, netPressureEntourage_def]
    apply le_antisymm
    · refine expGrowthSup_monotone fun n ↦ ?_
      rw [hW_ofReal]
      exact le_netPartitionSum_of_isDynNetIn (hE_net n)
    · refine expGrowthSup_of_eventually_ge (b := (1 / 2 : ℝ≥0∞)) (by simp)
        (Eventually.of_forall fun n ↦ ?_)
      rw [hW_ofReal]; exact hE_ge n
  -- Step 3: Define discrete probability measures `σ n` and empirical averages `νSeq n`.
  let w : ℕ → X → ℝ := fun n x ↦ Real.exp (birkhoffSum f Φ n x) / W n
  have hw_pos : ∀ n x, 0 < w n x := fun n x ↦ div_pos (Real.exp_pos _) (hW_pos n)
  have hw_sum : ∀ n, ∑ x ∈ E n, w n x = 1 := fun n ↦ by
    dsimp [w]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self (hW_pos n).ne'
  let σ : ℕ → Measure X := fun n ↦ ∑ x ∈ E n, ENNReal.ofReal (w n x) • Measure.dirac x
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦ ⟨by
    simp only [σ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hw_pos n x).le, hw_sum n, ENNReal.ofReal_one]⟩
  let νSeq : ℕ → Measure X := fun n ↦
    if n = 0 then σ 0
    else ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (σ n).map (f^[k])
  have hνSeq_prob : ∀ n, IsProbabilityMeasure (νSeq n) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [νSeq, hn, ↓reduceIte]; exact hσ_prob 0
    · refine ⟨?_⟩
      simp only [νSeq, hn, ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      have hmap_univ : ∀ k ∈ Finset.range n, ((σ n).map (f^[k])) Set.univ = 1 := fun k _ ↦ by
        rw [Measure.map_apply (hf.iterate k).measurable MeasurableSet.univ, Set.preimage_univ]
        exact @measure_univ X _ (σ n) (hσ_prob n)
      rw [Finset.sum_congr rfl hmap_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  let νProb : ℕ → ProbabilityMeasure X := fun n ↦ ⟨νSeq n, hνSeq_prob n⟩
  -- Helper formulas for integrating continuous functions against `σ n` and `νSeq n`.
  have hint_σ : ∀ (n : ℕ) (g : X → ℝ), Continuous g →
      ∫ x, g x ∂(σ n) = ∑ x ∈ E n, w n x * g x := fun n g hg ↦ by
    have hint : ∀ x ∈ E n, Integrable g (ENNReal.ofReal (w n x) • Measure.dirac x) := fun x _ ↦
      (hg.integrable_of_hasCompactSupport (μ := Measure.dirac x)
        (HasCompactSupport.of_compactSpace g)).smul_measure ENNReal.ofReal_ne_top
    rw [show σ n = ∑ x ∈ E n, ENNReal.ofReal (w n x) • Measure.dirac x from rfl,
      integral_finsetSum_measure hint]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_pos n x).le, integral_dirac, smul_eq_mul]
  have hint_νSeq : ∀ {n : ℕ}, 1 ≤ n → ∀ (g : X → ℝ), Continuous g →
      ∫ x, g x ∂(νSeq n) = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ x, g (f^[k] x) ∂(σ n) := by
    intro n hn g hg
    have hn0 : n ≠ 0 := by omega
    simp only [νSeq, hn0, ↓reduceIte]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),
      smul_eq_mul]
    congr 1
    have hint_k : ∀ k ∈ Finset.range n, Integrable g ((σ n).map (f^[k])) := fun k _ ↦ by
      have hprob_k : IsProbabilityMeasure ((σ n).map (f^[k])) :=
        @isProb_map X _ (σ n) (hσ_prob n) _ (hf.iterate k).measurable
      exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    rw [integral_finsetSum_measure hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_map (hf.iterate k).measurable.aemeasurable hg.aestronglyMeasurable
  -- Step 4: Extract strictly increasing subsequence `ns : ℕ → ℕ` attaining `α`.
  have hfreq_step : ∀ (N : ℕ) (i : ℕ), ∃ n ≥ N, 1 ≤ n ∧
      α - 1 / ((i : ℝ) + 1) ≤ Real.log (W n) / (n : ℝ) := fun N i ↦ by
    have hlt : ((α - 1 / ((i : ℝ) + 1) : ℝ) : EReal) <
        expGrowthSup (fun n ↦ ENNReal.ofReal (W n)) := by
      rw [hW_expGrowth, EReal.coe_lt_coe_iff]
      have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    have hfreq := Filter.frequently_atTop.mp (frequently_exp_le hlt)
    obtain ⟨n, hn_ge, hn_exp⟩ := hfreq (max N 1)
    have hn1 : 1 ≤ n := le_of_max_le_right hn_ge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    refine ⟨n, le_of_max_le_left hn_ge, hn1, ?_⟩
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hn_exp
    have hW_ge : Real.exp ((α - 1 / ((i : ℝ) + 1)) * (n : ℝ)) ≤ W n :=
      (ENNReal.ofReal_le_ofReal_iff (hW_pos n).le).mp hn_exp
    rw [le_div_iff₀ hn_pos]
    calc (α - 1 / ((i : ℝ) + 1)) * (n : ℝ)
        = Real.log (Real.exp ((α - 1 / ((i : ℝ) + 1)) * (n : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (W n) := Real.log_le_log (Real.exp_pos _) hW_ge
  let nsAux : ℕ → {n : ℕ // 1 ≤ n} := fun i ↦
    Nat.rec ⟨(hfreq_step 1 0).choose, (hfreq_step 1 0).choose_spec.2.1⟩
      (fun k prev ↦ ⟨(hfreq_step (prev.val + 1) (k + 1)).choose,
        (hfreq_step (prev.val + 1) (k + 1)).choose_spec.2.1⟩) i
  let ns : ℕ → ℕ := fun i ↦ (nsAux i).val
  have hns_ge1 : ∀ i, 1 ≤ ns i := fun i ↦ (nsAux i).property
  have hns_strict : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.1
  have hns_tendsto : Tendsto ns atTop atTop := hns_strict.tendsto_atTop
  have hns_lb : ∀ i : ℕ, α - 1 / ((i : ℝ) + 1) ≤ Real.log (W (ns i)) / (ns i : ℝ) := by
    intro i
    cases i with
    | zero => exact (hfreq_step 1 0).choose_spec.2.2
    | succ k => exact (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.2.2
  -- Step 5: Extract weak cluster point `νP` of `i ↦ νProb (ns i)` and prove `f`-invariance.
  obtain ⟨νP, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun i ↦ νProb (ns i)) (f := atTop) (by simp)
  obtain ⟨𝒰, h𝒰_le, h𝒰_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let ν : Measure X := (νP : Measure X)
  have hν_inv : MeasurePreserving f ν ν := by
    refine ⟨hf.measurable, ?_⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hg_cont : Continuous (fun x ↦ g x) := g.continuous
    rw [integral_map hf.aemeasurable hg_cont.aestronglyMeasurable]
    let gb : BoundedContinuousFunction X ℝ := g.toBoundedContinuousFunction
    have hcomp_eq : ∫ y, g (f y) ∂ν = ∫ y, (gb ∘ f) y ∂νP := rfl
    have hg_eq : ∫ y, g y ∂ν = ∫ y, gb y ∂νP := rfl
    rw [hcomp_eq, hg_eq]
    refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hcluster (g := gb) ?_
    have htele : ∀ n : ℕ, 1 ≤ n →
        |(∫ y, (gb ∘ f) y ∂(νProb n)) - ∫ y, gb y ∂(νProb n)| ≤ 2 * ‖gb‖ / (n : ℝ) := by
      intro n hn
      have h1 := hint_νSeq hn (gb ∘ f) (gb.continuous.comp hf)
      have h2 := hint_νSeq hn gb gb.continuous
      change |(∫ y, (gb ∘ f) y ∂(νSeq n)) - ∫ y, gb y ∂(νSeq n)| ≤ 2 * ‖gb‖ / (n : ℝ)
      rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
      dsimp only [Function.comp_apply]
      have hsub : ∑ k ∈ Finset.range n,
          ((∫ x, gb (f (f^[k] x)) ∂(σ n)) - ∫ x, gb (f^[k] x) ∂(σ n)) =
          (∫ x, gb (f^[n] x) ∂(σ n)) - ∫ x, gb x ∂(σ n) := by
        have hstep_sum : ∀ k, (∫ x, gb (f (f^[k] x)) ∂(σ n)) =
            ∫ x, gb (f^[k + 1] x) ∂(σ n) := fun k ↦ by
          congr 1; ext x; rw [Function.iterate_succ_apply']
        simp_rw [hstep_sum]
        simpa using Finset.sum_range_sub (fun k ↦ ∫ x, gb (f^[k] x) ∂(σ n)) n
      rw [hsub, abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hb1 : |∫ x, gb (f^[n] x) ∂(σ n)| ≤ ‖gb‖ := by
        rw [hint_σ n (fun x ↦ gb (f^[n] x)) (gb.continuous.comp (hf.iterate n))]
        calc |∑ x ∈ E n, w n x * gb (f^[n] x)|
            ≤ ∑ x ∈ E n, |w n x * gb (f^[n] x)| := Finset.abs_sum_le_sum_abs ..
          _ ≤ ∑ x ∈ E n, w n x * ‖gb‖ := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [abs_mul, abs_of_pos (hw_pos n x)]
              exact mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _) (hw_pos n x).le
          _ = ‖gb‖ := by rw [← Finset.sum_mul, hw_sum n, one_mul]
      have hb2 : |∫ x, gb x ∂(σ n)| ≤ ‖gb‖ := by
        rw [hint_σ n gb gb.continuous]
        calc |∑ x ∈ E n, w n x * gb x|
            ≤ ∑ x ∈ E n, |w n x * gb x| := Finset.abs_sum_le_sum_abs ..
          _ ≤ ∑ x ∈ E n, w n x * ‖gb‖ := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [abs_mul, abs_of_pos (hw_pos n x)]
              exact mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _) (hw_pos n x).le
          _ = ‖gb‖ := by rw [← Finset.sum_mul, hw_sum n, one_mul]
      linarith [abs_sub (∫ x, gb (f^[n] x) ∂(σ n)) (∫ x, gb x ∂(σ n))]
    refine squeeze_zero_norm (a := fun i ↦ 2 * ‖gb‖ / (ns i : ℝ))
      (fun i ↦ by simpa [Real.norm_eq_abs] using htele (ns i) (hns_ge1 i)) ?_
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_tendsto
  -- Step 6: Build a small-diameter `ν`-continuity partition `P`.
  obtain ⟨P, hP_meas, hP_fr, hP_diam⟩ := exists_null_frontier_partition ν hδ
  -- Step 7: Exact separation identity for `σ n`: `H_{σ n}(P^{(n)}) + ∫ S_n Φ d(σ n) = log (W n)`.
  have hsep_id : ∀ n : ℕ, 1 ≤ n →
      partitionEntropy (σ n) (P.dynamicalRefinement f n) +
        (n : ℝ) * ∫ x, Φ x ∂(νSeq n) = Real.log (W n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hint_Φ_ν : (n : ℝ) * ∫ x, Φ x ∂(νSeq n) = ∑ x ∈ E n, w n x * birkhoffSum f Φ n x := by
      rw [hint_νSeq hn Φ hΦ, mul_inv_cancel_left₀ hn_pos.ne']
      calc ∑ k ∈ Finset.range n, ∫ x, Φ (f^[k] x) ∂(σ n)
          = ∑ k ∈ Finset.range n, ∑ x ∈ E n, w n x * Φ (f^[k] x) :=
            Finset.sum_congr rfl fun k _ ↦ hint_σ n _ (hΦ.comp (hf.iterate k))
        _ = ∑ x ∈ E n, ∑ k ∈ Finset.range n, w n x * Φ (f^[k] x) := Finset.sum_comm
        _ = ∑ x ∈ E n, w n x * birkhoffSum f Φ n x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.mul_sum]; rfl
    -- Each atom `D` of `P.dynamicalRefinement f n` contains at most one element of `E n`.
    have hat_most_one : ∀ D ∈ (P.dynamicalRefinement f n).parts,
        ∀ x ∈ E n, ∀ y ∈ E n, x ∈ D → y ∈ D → x = y := by
      intro D hD x hx y hy hxD hyD
      by_contra hne
      have hrefl : (metricEntourage (X := X) δ).IsRefl := ⟨fun _ ↦ by simp [hδ]⟩
      have hxx : x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball x :=
        SetRel.rfl (dynEntourage f (metricEntourage δ) n)
      have hxy : x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball y := by
        simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
        intro k hk
        obtain ⟨B, hB, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hD
        exact hP_diam B hB _ (hDB hyD) _ (hDB hxD)
      exact Set.disjoint_left.mp ((hE_net n).2 hx hy hne) hxx hxy
    have hσ_real_eq : ∀ D ∈ (P.dynamicalRefinement f n).parts,
        (σ n).real D = ∑ x ∈ E n, if x ∈ D then w n x else 0 := fun D hD ↦ by
      have hDmeas : MeasurableSet D :=
        P.measurableSet_of_mem_dynamicalRefinement hP_meas hf.measurable n hD
      rw [Measure.real]
      simp only [σ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hDmeas]
      rw [ENNReal.toReal_sum (fun x _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hx : x ∈ D <;> simp [hx]))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ D <;> simp [hx, (hw_pos n x).le]
    -- Map each `x ∈ E n` to its unique atom `atom x ∈ (P.dynamicalRefinement f n).parts`.
    have hsup_n : (⋃ D ∈ (P.dynamicalRefinement f n).parts, D) = Set.univ := by
      simpa [sup_id_set_eq_sUnion] using (P.dynamicalRefinement f n).sup_parts
    have hex_atom : ∀ x : X, ∃ D ∈ (P.dynamicalRefinement f n).parts, x ∈ D := fun x ↦ by
      obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (hsup_n.symm ▸ Set.mem_univ x)
      exact ⟨D, hD, hxD⟩
    let atom : X → Set X := fun x ↦ (hex_atom x).choose
    have hatom_mem : ∀ x, atom x ∈ (P.dynamicalRefinement f n).parts :=
      fun x ↦ (hex_atom x).choose_spec.1
    have hatom_in : ∀ x, x ∈ atom x := fun x ↦ (hex_atom x).choose_spec.2
    have hatom_inj : Set.InjOn atom (E n : Set X) := fun x hx y hy hxy ↦
      hat_most_one (atom x) (hatom_mem x) x hx y hy (hatom_in x) (hxy ▸ hatom_in y)
    have hσ_atom : ∀ x ∈ E n, (σ n).real (atom x) = w n x := fun x hx ↦ by
      rw [hσ_real_eq (atom x) (hatom_mem x), Finset.sum_eq_single x]
      · simp [hatom_in x]
      · intro y hy hne
        have hnot : y ∉ atom x := fun hyin ↦
          hne (hat_most_one (atom x) (hatom_mem x) y hy x hx hyin (hatom_in x))
        simp [hnot]
      · intro hnot; exact False.elim (hnot hx)
    have hH_eq : partitionEntropy (σ n) (P.dynamicalRefinement f n) =
        ∑ x ∈ E n, Real.negMulLog (w n x) := by
      rw [partitionEntropy_def]
      have hsub : (E n).image atom ⊆ (P.dynamicalRefinement f n).parts :=
        Finset.image_subset_iff.mpr fun x _ ↦ hatom_mem x
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x hx y hy hxy ↦ hatom_inj hx hy hxy)]
        exact Finset.sum_congr rfl fun x hx ↦ congrArg Real.negMulLog (hσ_atom x hx)
      · intro D hD hnot
        have hzero : (σ n).real D = 0 := by
          rw [hσ_real_eq D hD]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxnot : x ∉ D := fun hxD ↦ by
            have hDeq : atom x = D := by
              by_contra hne
              exact Set.disjoint_left.mp
                ((P.dynamicalRefinement f n).disjoint (hatom_mem x) hD hne) (hatom_in x) hxD
            exact hnot (Finset.mem_image.mpr ⟨x, hx, hDeq⟩)
          simp [hxnot]
        rw [hzero, Real.negMulLog_zero]
    rw [hH_eq, hint_Φ_ν, ← Finset.sum_add_distrib]
    have hterm : ∀ x ∈ E n, Real.negMulLog (w n x) + w n x * birkhoffSum f Φ n x =
        w n x * Real.log (W n) := fun x _ ↦ by
      rw [Real.negMulLog]
      dsimp [w]
      rw [Real.log_div (Real.exp_ne_zero _) (hW_pos n).ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hw_sum n, one_mul]
  -- Step 8: Combine block subadditivity with concavity of `negMulLog` for fixed `q ≥ 1`.
  have hq_bound : ∀ q : ℕ, 1 ≤ q →
      α ≤ partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ) + ∫ x, Φ x ∂ν := by
    intro q hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hstep_n : ∀ n : ℕ, q ≤ n →
        Real.log (W n) / (n : ℝ) ≤
          partitionEntropy (νSeq n) (P.dynamicalRefinement f q) / (q : ℝ) +
            ∫ x, Φ x ∂(νSeq n) + 2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := hq.trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsum_j : (q : ℝ) * partitionEntropy (σ n) (P.dynamicalRefinement f n) ≤
          (∑ k ∈ Finset.range n,
            partitionEntropy ((σ n).map (f^[k])) (P.dynamicalRefinement f q)) +
            (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card) := by
        have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range q) ↦
          @block_subadditivity_partitionEntropy X _ f hf.measurable P hP_meas (σ n) (hσ_prob n)
            q n hq hn j (Finset.mem_range.mp hj)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        refine h1.trans (add_le_add ?_ le_rfl)
        -- Every `(j, l)` with `j < q`, `l < (n - j) / q` maps injectively to `j + l * q < n`.
        let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range q).sigma fun j ↦ Finset.range ((n - j) / q)
        let φidx : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ p.1 + p.2 * q
        have hS_sum : ∑ j ∈ Finset.range q, ∑ l ∈ Finset.range ((n - j) / q),
            partitionEntropy ((σ n).map (f^[j + l * q])) (P.dynamicalRefinement f q) =
            ∑ p ∈ S,
              partitionEntropy ((σ n).map (f^[φidx p])) (P.dynamicalRefinement f q) := by
          rw [Finset.sum_sigma']
        have hφ_inj : Set.InjOn φidx (S : Set (Σ _ : ℕ, ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hj₁ : p₁.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
          have hj₂ : p₂.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
          have hmod : p₁.1 = p₂.1 := by
            have h1 := congrArg (· % q) heq
            simpa [φidx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁,
              Nat.mod_eq_of_lt hj₂] using h1
          have hdiv : p₁.2 = p₂.2 := by
            have h2 : p₁.2 * q = p₂.2 * q := by dsimp [φidx] at heq; omega
            exact Nat.eq_of_mul_eq_mul_right hq h2
          exact Sigma.ext hmod (heq_of_eq hdiv)
        have hφ_sub : S.image φidx ⊆ Finset.range n := by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          have hj : p.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
          have hl : p.2 < (n - p.1) / q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
          rw [Finset.mem_range]
          have hmul : (p.2 + 1) * q ≤ n - p.1 := by
            have hle : p.2 + 1 ≤ (n - p.1) / q := hl
            calc (p.2 + 1) * q ≤ ((n - p.1) / q) * q := Nat.mul_le_mul_right q hle
              _ ≤ n - p.1 := by rw [mul_comm]; exact Nat.mul_div_le (n - p.1) q
          have h2 : (p.2 + 1) * q = p.2 * q + q := by ring
          dsimp [φidx]; omega
        rw [hS_sum, ← Finset.sum_image
          (f := fun k ↦ partitionEntropy ((σ n).map (f^[k])) (P.dynamicalRefinement f q))
          (fun p₁ h₁ p₂ h₂ heq ↦ hφ_inj h₁ h₂ heq)]
        refine Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun k _ _ ↦ ?_
        have hprob_k : IsProbabilityMeasure ((σ n).map (f^[k])) :=
          @isProb_map X _ (σ n) (hσ_prob n) _ (hf.iterate k).measurable
        exact @partitionEntropy_nonneg X _ ((σ n).map (f^[k])) hprob_k _
      -- Apply finite concavity of `Real.negMulLog` to average over `k ∈ Finset.range n`.
      have hconc : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          partitionEntropy ((σ n).map (f^[k])) (P.dynamicalRefinement f q) ≤
          partitionEntropy (νSeq n) (P.dynamicalRefinement f q) := by
        simp_rw [partitionEntropy_def]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun D _ ↦ ?_
        have havg : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((σ n).map (f^[k])).real D =
            (νSeq n).real D := by
          have hn0 : n ≠ 0 := by omega
          rw [Measure.real]
          simp only [νSeq, hn0, ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply,
            smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
          congr 1
          refine (ENNReal.toReal_sum fun k _ ↦ ?_).symm
          have hprob_k : IsProbabilityMeasure ((σ n).map (f^[k])) :=
            @isProb_map X _ (σ n) (hσ_prob n) _ (hf.iterate k).measurable
          exact ne_top_of_le_ne_top ENNReal.one_ne_top
            ((measure_mono (Set.subset_univ D)).trans_eq (@measure_univ _ _ _ hprob_k))
        have hjensen := Real.concaveOn_negMulLog.le_map_sum
          (t := Finset.range n) (w := fun _ ↦ (n : ℝ)⁻¹)
          (p := fun k ↦ ((σ n).map (f^[k])).real D)
          (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
          (fun _ _ ↦ measureReal_nonneg)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
        rwa [havg] at hjensen
      -- Assemble with Step 7 (`hsep_id n hn1`).
      have hid := hsep_id n hn1
      have hdiv_nq : partitionEntropy (σ n) (P.dynamicalRefinement f n) / (n : ℝ) ≤
          partitionEntropy (νSeq n) (P.dynamicalRefinement f q) / (q : ℝ) +
            2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ) := by
        have hmul1 : (n : ℝ)⁻¹ * ((q : ℝ) * partitionEntropy (σ n) (P.dynamicalRefinement f n)) ≤
            partitionEntropy (νSeq n) (P.dynamicalRefinement f q) +
              (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hn_pos.le)
          rw [mul_add] at h
          have hlast : (n : ℝ)⁻¹ * ((q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card)) =
              (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ)) := by ring
          linarith
        have hdivq := div_le_div_of_nonneg_right hmul1 hq_pos.le
        have hL : (n : ℝ)⁻¹ * ((q : ℝ) * partitionEntropy (σ n) (P.dynamicalRefinement f n)) /
            (q : ℝ) = partitionEntropy (σ n) (P.dynamicalRefinement f n) / (n : ℝ) := by
          field_simp [hn_pos.ne', hq_pos.ne']
        have hR : (partitionEntropy (νSeq n) (P.dynamicalRefinement f q) +
            (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ))) / (q : ℝ) =
            partitionEntropy (νSeq n) (P.dynamicalRefinement f q) / (q : ℝ) +
              2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ) := by
          field_simp [hq_pos.ne']
        linarith
      have hlog_div : Real.log (W n) / (n : ℝ) =
          partitionEntropy (σ n) (P.dynamicalRefinement f n) / (n : ℝ) + ∫ x, Φ x ∂(νSeq n) := by
        rw [← hid, add_div, mul_div_cancel_left₀ _ hn_pos.ne']
      linarith
    -- Pass to the limit along the ultrafilter `𝒰`.
    have hH_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) (P.dynamicalRefinement f q))
        𝒰 (𝓝 (partitionEntropy ν (P.dynamicalRefinement f q))) := by
      simp_rw [partitionEntropy_def]
      refine tendsto_finsetSum _ fun D hD ↦ ?_
      have hfrD : νP (frontier D) = 0 := by
        have h0 := null_frontier_dynamicalRefinement hf hν_inv hP_fr q D hD
        exact NNReal.eq (by
          change ((ν (frontier D)).toNNReal : ℝ) = 0
          rw [h0]; simp)
      have hmeas_lim :=
        ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h𝒰_lim hfrD
      have hreal_lim : Tendsto (fun i ↦ (νSeq (ns i)).real D) 𝒰 (𝓝 (ν.real D)) := by
        have hreal_lim' : Tendsto (fun i ↦ ((νProb (ns i) D : ℝ≥0) : ℝ)) 𝒰
            (𝓝 ((νP D : ℝ≥0) : ℝ)) :=
          (NNReal.continuous_coe.tendsto _).comp hmeas_lim
        have hfun_eq : (fun i ↦ ((νProb (ns i) D : ℝ≥0) : ℝ)) =
            fun i ↦ (νSeq (ns i)).real D := by
          ext i
          rw [Measure.real, ProbabilityMeasure.coeFn_def]
          rfl
        have hlim_eq : ((νP D : ℝ≥0) : ℝ) = ν.real D := by
          rw [Measure.real, ProbabilityMeasure.coeFn_def]
          rfl
        rwa [hfun_eq, hlim_eq] at hreal_lim'
      exact (Real.continuous_negMulLog.tendsto _).comp hreal_lim
    have hΦ_tendsto : Tendsto (fun i ↦ ∫ x, Φ x ∂(νSeq (ns i))) 𝒰 (𝓝 (∫ x, Φ x ∂ν)) := by
      let Φb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨Φ, hΦ⟩
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h𝒰_lim) Φb
      simpa [Φb, νProb, ν] using h
    have herr_tendsto : Tendsto (fun i ↦
        2 * (q : ℝ) * Real.log P.parts.card / (ns i : ℝ)) 𝒰 (𝓝 0) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_tendsto).mono_left h𝒰_le
    have hrhs_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) (P.dynamicalRefinement f q) / (q : ℝ) +
          ∫ x, Φ x ∂(νSeq (ns i)) + 2 * (q : ℝ) * Real.log P.parts.card / (ns i : ℝ))
        𝒰 (𝓝 (partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ) + ∫ x, Φ x ∂ν)) := by
      simpa using ((hH_tendsto.div_const (q : ℝ)).add hΦ_tendsto).add herr_tendsto
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hev_lb : ∀ᶠ i in (𝒰 : Filter ℕ), α - γ ≤ Real.log (W (ns i)) / (ns i : ℝ) := by
      refine h𝒰_le ?_
      have h1 : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [h1.eventually (Iio_mem_nhds hγ)] with i hi
      linarith [hns_lb i]
    have hev_q : ∀ᶠ i in (𝒰 : Filter ℕ), q ≤ ns i :=
      h𝒰_le (hns_tendsto.eventually (eventually_ge_atTop q))
    have hle_lim : α - γ ≤
        partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ) + ∫ x, Φ x ∂ν := by
      refine ge_of_tendsto hrhs_tendsto ?_
      filter_upwards [hev_lb, hev_q] with i hlb hqi
      exact hlb.trans (hstep_n (ns i) hqi)
    linarith
  -- Step 9: Let `q → ∞` and compare with `kolmogorovSinaiEntropy f ν`.
  have hα_le_dyn : α ≤ dynamicalPartitionEntropy f ν P + ∫ x, Φ x ∂ν :=
    ge_of_tendsto ((hν_inv.tendsto_partitionEntropy_div hP_meas).add_const _)
      ((eventually_ge_atTop 1).mono hq_bound)
  have hks_lt_top : kolmogorovSinaiEntropy f ν < ⊤ :=
    (kolmogorovSinaiEntropy_add_integral_le_topologicalPressure hf hΦ hent hν_inv).1
  have hdyn_le_ks : dynamicalPartitionEntropy f ν P ≤ (kolmogorovSinaiEntropy f ν).toReal := by
    have hofReal : ENNReal.ofReal (dynamicalPartitionEntropy f ν P) ≤
        kolmogorovSinaiEntropy f ν := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
        ENNReal.ofReal (dynamicalPartitionEntropy f ν P₁)) P hP_meas
    calc dynamicalPartitionEntropy f ν P
        = (ENNReal.ofReal (dynamicalPartitionEntropy f ν P)).toReal :=
          (ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg f P)).symm
      _ ≤ (kolmogorovSinaiEntropy f ν).toReal := ENNReal.toReal_mono hks_lt_top.ne hofReal
  exact ⟨ν, inferInstance, hν_inv, by linarith⟩

end LowerBound

end Dynamics
