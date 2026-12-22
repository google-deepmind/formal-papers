module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy
public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Metric Mean Dimension Variational Principles: Misiurewicz Fixed-Scale Bound

This module introduces the small-diameter partition entropy functional
`Dynamics.smallDiamPartitionEntropy` and its invariant-measure supremum
`Dynamics.supSmallDiamPartitionEntropy`, and establishes the fixed-scale Misiurewicz lower bound
for every continuous self-map `f : X → X` on a compact nonempty Borel metric space `X`.

## Main declarations

- `Dynamics.smallDiamPartitionEntropy`, `Dynamics.smallDiamPartitionEntropy_def`:
  infimum of `ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ)` over finite measurable partitions
  `ξ` of `Set.univ` whose parts all have diameter strictly less than `ε`.
- `Dynamics.supSmallDiamPartitionEntropy`, `Dynamics.supSmallDiamPartitionEntropy_def`:
  supremum of `Dynamics.smallDiamPartitionEntropy f μ ε` over all `f`-invariant Borel probability
  measures `μ`.
- `Dynamics.smallDiamPartitionEntropy_le_of_finpartition`,
  `Dynamics.smallDiamPartitionEntropy_anti`, `Dynamics.supSmallDiamPartitionEntropy_anti`,
  `Dynamics.le_supSmallDiamPartitionEntropy`:
  basic monotonicity API.
- `Dynamics.exists_measurePreserving_smallDiamPartitionEntropy_ge_scaleEntropySep`:
  fixed-scale Misiurewicz lower bound constructing an `f`-invariant Borel probability measure `ν`
  whose small-diameter partition entropy (and every `q`-step small Bowen-diameter partition entropy
  divided by `q`) is at least `Dynamics.scaleEntropySep f Set.univ ε`.
-/

@[expose] public section

namespace Dynamics

open Bornology ENNReal ExpGrowth Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory Topology Uniformity symmDiff

/-! ## Section 1: Small-Diameter Partition Entropy Functional -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Small-diameter partition entropy at scale `ε`:
`smallDiamPartitionEntropy f μ ε` is the infimum in `ℝ≥0∞` of
`ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ)` over all finite measurable partitions `ξ` of
`Set.univ` whose parts all have diameter strictly less than `ε`. -/
noncomputable def smallDiamPartitionEntropy (f : X → X) (μ : Measure X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (ξ : Finpartition (Set.univ : Set X))
    (_ : (∀ C ∈ ξ.parts, MeasurableSet C) ∧ (∀ C ∈ ξ.parts, Metric.diam C < ε)),
    ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ)

/-- Definitional unfolding of `Dynamics.smallDiamPartitionEntropy`. -/
lemma smallDiamPartitionEntropy_def (f : X → X) (μ : Measure X) (ε : ℝ) :
    smallDiamPartitionEntropy f μ ε =
      ⨅ (ξ : Finpartition (Set.univ : Set X))
        (_ : (∀ C ∈ ξ.parts, MeasurableSet C) ∧ (∀ C ∈ ξ.parts, Metric.diam C < ε)),
        ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ) := rfl

/-- Supremum of `Dynamics.smallDiamPartitionEntropy f μ ε` over all `f`-invariant Borel probability
measures `μ`. -/
noncomputable def supSmallDiamPartitionEntropy (f : X → X) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (μ : ProbabilityMeasure X) (_ : MeasurePreserving f (μ : Measure X) (μ : Measure X)),
    smallDiamPartitionEntropy f (μ : Measure X) ε

/-- Definitional unfolding of `Dynamics.supSmallDiamPartitionEntropy`. -/
lemma supSmallDiamPartitionEntropy_def (f : X → X) (ε : ℝ) :
    supSmallDiamPartitionEntropy f ε =
      ⨆ (μ : ProbabilityMeasure X) (_ : MeasurePreserving f (μ : Measure X) (μ : Measure X)),
        smallDiamPartitionEntropy f (μ : Measure X) ε := rfl

/-- Any finite measurable partition `ξ` of `Set.univ` with parts of diameter `< ε` bounds
`Dynamics.smallDiamPartitionEntropy f μ ε` from above. -/
theorem smallDiamPartitionEntropy_le_of_finpartition (f : X → X) (μ : Measure X) {ε : ℝ}
    {ξ : Finpartition (Set.univ : Set X)} (hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C)
    (hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε) :
    smallDiamPartitionEntropy f μ ε ≤ ENNReal.ofReal (dynamicalPartitionEntropy f μ ξ) :=
  iInf₂_le ξ ⟨hξ_meas, hξ_diam⟩

/-- `Dynamics.smallDiamPartitionEntropy` is antitone in the diameter scale `ε`. -/
theorem smallDiamPartitionEntropy_anti (f : X → X) (μ : Measure X) :
    Antitone (smallDiamPartitionEntropy f μ) := fun _ _ hε ↦
  le_iInf₂ fun _ ⟨hmeas, hdiam⟩ ↦
    smallDiamPartitionEntropy_le_of_finpartition f μ hmeas fun C hC ↦ (hdiam C hC).trans_le hε

/-- `Dynamics.supSmallDiamPartitionEntropy` is antitone in the diameter scale `ε`. -/
theorem supSmallDiamPartitionEntropy_anti (f : X → X) :
    Antitone (supSmallDiamPartitionEntropy f) := fun _ _ hε ↦
  iSup₂_mono fun μ _ ↦ smallDiamPartitionEntropy_anti f (μ : Measure X) hε

/-- Any `f`-invariant probability measure `μ` bounds `Dynamics.supSmallDiamPartitionEntropy f ε`
from below. -/
theorem le_supSmallDiamPartitionEntropy {f : X → X} (μ : ProbabilityMeasure X)
    (hμ : MeasurePreserving f (μ : Measure X) (μ : Measure X)) (ε : ℝ) :
    smallDiamPartitionEntropy f (μ : Measure X) ε ≤ supSmallDiamPartitionEntropy f ε :=
  le_iSup₂ (f := fun (ν : ProbabilityMeasure X)
    (_ : MeasurePreserving f (ν : Measure X) (ν : Measure X)) ↦
    smallDiamPartitionEntropy f (ν : Measure X) ε) μ hμ

end Defs

/-! ## Section 2: Misiurewicz Fixed-Scale Lower Bound -/

section MisiurewiczFixedScale

@[instance_reducible]
private noncomputable def bowenMetricSpace {X : Type*} [MetricSpace X] (f : X → X)
    (hf : Continuous f) {q : ℕ} (hq : 1 ≤ q) : MetricSpace X :=
  MetricSpace.ofDistTopology (bowenDist f q)
    (bowenDist_self f q) (bowenDist_comm f q) (bowenDist_triangle f q)
    (fun s ↦ by
      constructor
      · intro hs x hxs
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hxs
        refine ⟨r, hr, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        rw [dist_comm]
        exact ((bowenDist_one f x y).symm.trans_le (bowenDist_monotone_time f x y hq)).trans_lt hy
      · intro h
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
        rw [isOpen_iff_mem_nhds]
        intro x hxs
        obtain ⟨r, hr, hball⟩ := h x hxs
        have hnhds : (⋂ k : Fin (m + 1), f^[k.val] ⁻¹' Metric.ball (f^[k.val] x) r) ∈ 𝓝 x :=
          Filter.iInter_mem.mpr fun k ↦
            (hf.iterate k.val).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
        refine Filter.mem_of_superset hnhds fun y hy ↦ hball y ?_
        rw [bowenDist_succ, Finset.sup'_lt_iff]
        intro k _
        rw [dist_comm]
        exact Metric.mem_ball.mp (Set.mem_iInter.mp hy k))
    (fun x y h0 ↦ eq_of_dist_eq_zero (le_antisymm
      (((bowenDist_one f x y).symm.trans_le (bowenDist_monotone_time f x y hq)).trans_eq h0)
      dist_nonneg))

private lemma exists_null_frontier_partition_diam_lt {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Finpartition (Set.univ : Set Y),
      (∀ B ∈ R.parts, MeasurableSet B) ∧ (∀ B ∈ R.parts, ν (frontier B) = 0) ∧
      (∀ B ∈ R.parts, Metric.diam B < ε) := by
  classical
  have hex_r : ∀ x : Y,
      ∃ r ∈ Set.Ioo (0 : ℝ) (ε / 3), ν (frontier (Metric.ball x r)) = 0 := fun x ↦ by
    obtain ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x} (by positivity : 0 < ε / 3)
    exact ⟨r, hr, by simpa [Metric.thickening_singleton] using hfr⟩
  let rad : Y → ℝ := fun x ↦ (hex_r x).choose
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Y ↦ Metric.ball x (rad x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hex_r x).choose_spec.1.1⟩)
  let m : ℕ := F.card
  let enum : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Fin m → Set Y := fun i ↦ Metric.ball (enum i).val (rad (enum i).val)
  let A : Fin m → Set Y := fun i ↦ V i \ ⋃ j ∈ Finset.univ.filter (· < i), V j
  have hA_disj : ∀ i j : Fin m, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩)
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩)
  have hSA_indep : (Finset.univ.image A).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    exact hA_disj i₁ i₂ fun h ↦ hne (congrArg A h)
  have hSA_sup : (Finset.univ.image A).sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    let s := Finset.univ.filter (fun i : Fin m ↦ x ∈ V i)
    have hs : s.Nonempty := by
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
      exact ⟨enum.symm ⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [V] using hxc⟩⟩
    let i₀ : Fin m := s.min' hs
    refine ⟨A i₀, ⟨i₀, rfl⟩, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2, fun hmem ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)).not_gt
      (Finset.mem_filter.mp hj).2
  refine ⟨Finpartition.ofErase _ hSA_indep hSA_sup, ?_, ?_, ?_⟩
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    have hV_fr : ∀ j : Fin m, ν (frontier (V j)) = 0 :=
      fun j ↦ (hex_r (enum j).val).choose_spec.2
    have hsub : frontier (A i) ⊆
        frontier (V i) ∪ ⋃ j ∈ Finset.univ.filter (· < i), frontier (V j) := by
      dsimp [A]; rw [Set.sdiff_eq]
      refine (frontier_inter_subset _ _).trans (Set.union_subset
        (Set.inter_subset_left.trans Set.subset_union_left) (Set.inter_subset_right.trans ?_))
      rw [frontier_compl]; exact (Finset.frontier_biUnion_subset _ V).trans Set.subset_union_right
    exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans <| by
      rw [hV_fr i, zero_add]; exact (measure_biUnion_finset_le _ _).trans_eq (by simp [hV_fr]))
      zero_le
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    have hr := (hex_r (enum i).val).choose_spec.1
    calc Metric.diam (A i) ≤ Metric.diam (V i) := Metric.diam_mono Set.sdiff_subset
            Metric.isBounded_ball
      _ ≤ 2 * rad (enum i).val := Metric.diam_ball hr.1.le
      _ < 2 * (ε / 3) := by linarith [hr.2]
      _ < ε := by linarith

/-- **Null-frontier small-diameter partition approximation**: on any compact nonempty Borel metric
space `Y` with a probability measure `ν`, any finite measurable partition `ξ` of `Set.univ` with
parts of diameter `< ε` (`0 < ε`), and any `η > 0`, there exists a finite measurable partition `Q`
of `Set.univ` whose parts all have diameter `< ε` and `ν`-null frontier, satisfying
`condPartitionEntropy ν Q ξ ≤ η`. -/
private lemma exists_null_frontier_approx_partition {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) {ξ : Finpartition (Set.univ : Set Y)}
    (hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C) (hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finpartition (Set.univ : Set Y),
      (∀ D ∈ Q.parts, MeasurableSet D) ∧ (∀ D ∈ Q.parts, ν (frontier D) = 0) ∧
      (∀ D ∈ Q.parts, Metric.diam D < ε) ∧ condPartitionEntropy ν Q ξ ≤ η := by
  classical
  have huniv_ne : (Set.univ : Set Y) ≠ ⊥ := Set.univ_nonempty.ne_empty
  have hξ_ne : ξ.parts.Nonempty := ξ.parts_nonempty huniv_ne
  let maxDiam : ℝ := ξ.parts.sup' hξ_ne Metric.diam
  have hmaxDiam_lt : maxDiam < ε := (Finset.sup'_lt_iff hξ_ne).mpr hξ_diam
  let r : ℝ := (ε - maxDiam) / 4
  have hr_pos : 0 < r := by dsimp [r]; linarith
  obtain ⟨R, hR_meas, hR_fr, hR_diam⟩ := exists_null_frontier_partition_diam_lt ν hε
  let k : ℕ := ξ.parts.card
  let M : ℕ := R.parts.card
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hξ_ne.card_pos
  have hlog_nn : 0 ≤ Real.log ((k + M : ℕ) : ℝ) := Real.log_natCast_nonneg (k + M)
  let δ₀ : ℝ := min (η / (3 * (Real.log ((k + M : ℕ) : ℝ) + 1))) ((η / 6) ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  -- Inner compact regularity on each `C ∈ ξ.parts`: pick compact `K C ⊆ C` with
  -- `ν (C \ K C) < δ₀ / k`.
  have hK_ex : ∀ C ∈ ξ.parts,
      ∃ K ⊆ C, IsCompact K ∧ ν (C \ K) < ENNReal.ofReal (δ₀ / k) := fun C hC ↦
    (hξ_meas C hC).exists_isCompact_sdiff_lt (measure_ne_top ν C)
      (ENNReal.ofReal_pos.mpr (div_pos hδ₀_pos hk_pos)).ne'
  let K : Set Y → Set Y := fun C ↦ if hC : C ∈ ξ.parts then (hK_ex C hC).choose else ∅
  have hK_sub : ∀ C ∈ ξ.parts, K C ⊆ C := fun C hC ↦ by
    simp only [K, hC, ↓reduceDIte]; exact (hK_ex C hC).choose_spec.1
  have hK_comp : ∀ C ∈ ξ.parts, IsCompact (K C) := fun C hC ↦ by
    simp only [K, hC, ↓reduceDIte]; exact (hK_ex C hC).choose_spec.2.1
  have hK_diff : ∀ C ∈ ξ.parts, ν.real (C \ K C) ≤ δ₀ / k := fun C hC ↦ by
    have hlt : ν (C \ K C) < ENNReal.ofReal (δ₀ / k) := by
      simp only [K, hC, ↓reduceDIte]; exact (hK_ex C hC).choose_spec.2.2
    rw [measureReal_def]
    simpa [ENNReal.toReal_ofReal (div_pos hδ₀_pos hk_pos).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
  -- Pairwise disjoint thickenings of the compact sets `K C` (`C ∈ ξ.parts`):
  have hpair_ex : ∀ p : ξ.parts × ξ.parts,
      ∃ δ > (0 : ℝ), p.1 ≠ p.2 → Disjoint (Metric.thickening δ (K p.1.val))
        (Metric.thickening δ (K p.2.val)) := fun p ↦ by
    by_cases hne : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun h ↦ absurd hne h⟩
    · have hdisj : Disjoint (K p.1.val) (K p.2.val) :=
        (ξ.disjoint p.1.property p.2.property (Subtype.coe_ne_coe.mpr hne)).mono
          (hK_sub p.1.val p.1.property) (hK_sub p.2.val p.2.property)
      obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings (hK_comp p.1.val p.1.property)
        (hK_comp p.2.val p.2.property).isClosed
      exact ⟨δ, hδ, fun _ ↦ hd⟩
  let δPair : ξ.parts × ξ.parts → ℝ := fun p ↦ (hpair_ex p).choose
  let r' : ℝ := (Finset.univ : Finset (ξ.parts × ξ.parts)).inf'
    ⟨(⟨hξ_ne.choose, hξ_ne.choose_spec⟩, ⟨hξ_ne.choose, hξ_ne.choose_spec⟩), Finset.mem_univ _⟩
    (fun p ↦ min r (δPair p))
  have hr'_pos : 0 < r' := (Finset.lt_inf'_iff _).mpr fun p _ ↦
    lt_min hr_pos (hpair_ex p).choose_spec.1
  have hr'_le_r : r' ≤ r :=
    (Finset.inf'_le _ (Finset.mem_univ
      (⟨hξ_ne.choose, hξ_ne.choose_spec⟩, ⟨hξ_ne.choose, hξ_ne.choose_spec⟩))).trans
      (min_le_left _ _)
  -- Null-frontier thickening `V C = Metric.thickening (ρ C) (K C)` for each `C ∈ ξ.parts`:
  have hρ_ex : ∀ C : ξ.parts,
      ∃ ρ ∈ Set.Ioo (0 : ℝ) r', ν (frontier (Metric.thickening ρ (K C.val))) = 0 :=
    fun C ↦ exists_null_frontier_thickening ν (K C.val) hr'_pos
  let V : ξ.parts → Set Y := fun C ↦ Metric.thickening (hρ_ex C).choose (K C.val)
  have hV_open : ∀ C : ξ.parts, IsOpen (V C) := fun _ ↦ Metric.isOpen_thickening
  have hV_fr : ∀ C : ξ.parts, ν (frontier (V C)) = 0 := fun C ↦ (hρ_ex C).choose_spec.2
  have hKV_sub : ∀ C : ξ.parts, K C.val ⊆ V C := fun C ↦
    Metric.self_subset_thickening (hρ_ex C).choose_spec.1.1 _
  have hV_diam : ∀ C : ξ.parts, Metric.diam (V C) < ε := fun C ↦ by
    have hρ := (hρ_ex C).choose_spec.1
    have hC_diam : Metric.diam C.val ≤ maxDiam := Finset.le_sup' Metric.diam C.property
    calc Metric.diam (V C)
        ≤ Metric.diam (K C.val) + 2 * (hρ_ex C).choose :=
          Metric.diam_thickening_le (K C.val) hρ.1.le
      _ ≤ Metric.diam C.val + 2 * r := add_le_add
          (Metric.diam_mono (hK_sub C.val C.property)
            (isCompact_univ.isBounded.subset (Set.subset_univ _)))
          (by linarith [hρ.2, hr'_le_r])
      _ ≤ maxDiam + 2 * ((ε - maxDiam) / 4) := add_le_add hC_diam le_rfl
      _ < ε := by linarith
  have hV_disj : Pairwise (Disjoint on V) := fun C₁ C₂ hne ↦ by
    have h1 : (hρ_ex C₁).choose ≤ δPair (C₁, C₂) :=
      (hρ_ex C₁).choose_spec.1.2.le.trans
        ((Finset.inf'_le _ (Finset.mem_univ (C₁, C₂))).trans (min_le_right _ _))
    have h2 : (hρ_ex C₂).choose ≤ δPair (C₁, C₂) :=
      (hρ_ex C₂).choose_spec.1.2.le.trans
        ((Finset.inf'_le _ (Finset.mem_univ (C₁, C₂))).trans (min_le_right _ _))
    exact ((hpair_ex (C₁, C₂)).choose_spec.2 hne).mono
      (Metric.thickening_mono h1 _) (Metric.thickening_mono h2 _)
  let V_union : Set Y := ⋃ C : ξ.parts, V C
  let V₀ : Set Y := V_unionᶜ
  have hV₀_closed : IsClosed V₀ := (isOpen_iUnion hV_open).isClosed_compl
  have hV₀_fr : ν (frontier V₀) = 0 := by
    have h1 : V_union = ⋃ C ∈ (Finset.univ : Finset ξ.parts), V C := by simp [V_union]
    have hsub : frontier V₀ ⊆ ⋃ C ∈ (Finset.univ : Finset ξ.parts), frontier (V C) := by
      dsimp only [V₀]; rw [frontier_compl, h1]
      exact Finset.frontier_biUnion_subset _ V
    exact le_antisymm
      (((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_eq (by simp [hV_fr]))
      zero_le
  -- Assemble `Q` from `Sum (ξ.parts) (R.parts)` via `Φ : ξ.parts ⊕ R.parts → Set Y`:
  let Φ : ξ.parts ⊕ R.parts → Set Y := Sum.elim V (fun B ↦ V₀ ∩ B.val)
  have hΦ_disj : Pairwise (Disjoint on Φ) := by
    rintro (C₁ | B₁) (C₂ | B₂) hne
    · exact hV_disj fun h ↦ hne (congrArg Sum.inl h)
    · exact Set.disjoint_left.mpr fun x hxV ⟨hxV₀, _⟩ ↦ hxV₀ (Set.mem_iUnion.mpr ⟨C₁, hxV⟩)
    · exact Set.disjoint_left.mpr fun x ⟨hxV₀, _⟩ hxV ↦ hxV₀ (Set.mem_iUnion.mpr ⟨C₂, hxV⟩)
    · exact (R.disjoint B₁.property B₂.property
          (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg Sum.inr h))).mono
        Set.inter_subset_right Set.inter_subset_right
  have hΦ_indep : ((Finset.univ : Finset (ξ.parts ⊕ R.parts)).image Φ).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hΦ_disj fun h ↦ hne (congrArg Φ h)
  have hΦ_sup : ((Finset.univ : Finset (ξ.parts ⊕ R.parts)).image Φ).sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    by_cases hx : x ∈ V_union
    · obtain ⟨C, hxV⟩ := Set.mem_iUnion.mp hx
      exact ⟨V C, ⟨Sum.inl C, rfl⟩, hxV⟩
    · have hRsup : (⋃ B ∈ R.parts, B) = Set.univ := by
        simpa [sup_id_set_eq_sUnion] using R.sup_parts
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hRsup.symm ▸ Set.mem_univ x)
      exact ⟨V₀ ∩ B, ⟨Sum.inr ⟨B, hB⟩, rfl⟩, hx, hxB⟩
  let Q : Finpartition (Set.univ : Set Y) := Finpartition.ofErase _ hΦ_indep hΦ_sup
  have hQ_meas : ∀ D ∈ Q.parts, MeasurableSet D := fun D hD ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD)
    rcases i with C | B
    · exact (hV_open C).measurableSet
    · exact hV₀_closed.measurableSet.inter (hR_meas B.val B.property)
  have hQ_fr : ∀ D ∈ Q.parts, ν (frontier D) = 0 := fun D hD ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD)
    rcases i with C | B
    · exact hV_fr C
    · have hsub : frontier (V₀ ∩ B.val) ⊆ frontier V₀ ∪ frontier B.val :=
        (frontier_inter_subset _ _).trans
          (Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left)
            (Set.inter_subset_right.trans Set.subset_union_right))
      exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
        (by rw [hV₀_fr, hR_fr B.val B.property, add_zero])) zero_le
  have hQ_diam : ∀ D ∈ Q.parts, Metric.diam D < ε := fun D hD ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD)
    rcases i with C | B
    · exact hV_diam C
    · exact (Metric.diam_mono Set.inter_subset_right
        (isCompact_univ.isBounded.subset (Set.subset_univ _))).trans_lt (hR_diam B.val B.property)
  have hQ_card : Q.parts.card ≤ k + M := by
    calc Q.parts.card
        ≤ ((Finset.univ : Finset (ξ.parts ⊕ R.parts)).image Φ).card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (ξ.parts ⊕ R.parts)).card := Finset.card_image_le
      _ = k + M := by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  let Bad : Set Y := ⋃ C ∈ ξ.parts, C \ K C
  have hBad_le : ν.real Bad ≤ δ₀ := by
    calc ν.real Bad ≤ ∑ C ∈ ξ.parts, ν.real (C \ K C) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _C ∈ ξ.parts, (δ₀ / k) := Finset.sum_le_sum hK_diff
      _ = (k : ℝ) * (δ₀ / k) := by simp [k]
      _ = δ₀ := mul_div_cancel₀ _ hk_pos.ne'
  let Ψ : ξ.parts ⊕ ξ.parts → Set Y := Sum.elim (fun C ↦ K C.val) (fun C ↦ C.val \ K C.val)
  have hΨ_disj : Pairwise (Disjoint on Ψ) := by
    rintro (C₁ | C₁) (C₂ | C₂) hne
    · exact (ξ.disjoint C₁.property C₂.property
          (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg Sum.inl h))).mono
        (hK_sub C₁.val C₁.property) (hK_sub C₂.val C₂.property)
    · by_cases heq : C₁ = C₂
      · subst heq; exact Set.disjoint_left.mpr fun _ hxK hxD ↦ hxD.2 hxK
      · exact (ξ.disjoint C₁.property C₂.property (Subtype.coe_ne_coe.mpr heq)).mono
          (hK_sub C₁.val C₁.property) Set.sdiff_subset
    · by_cases heq : C₁ = C₂
      · subst heq; exact Set.disjoint_left.mpr fun _ hxD hxK ↦ hxD.2 hxK
      · exact (ξ.disjoint C₁.property C₂.property (Subtype.coe_ne_coe.mpr heq)).mono
          Set.sdiff_subset (hK_sub C₂.val C₂.property)
    · exact (ξ.disjoint C₁.property C₂.property
          (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg Sum.inr h))).mono
        Set.sdiff_subset Set.sdiff_subset
  have hΨ_indep : ((Finset.univ : Finset (ξ.parts ⊕ ξ.parts)).image Ψ).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hΨ_disj fun h ↦ hne (congrArg Ψ h)
  have hΨ_sup : ((Finset.univ : Finset (ξ.parts ⊕ ξ.parts)).image Ψ).sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using ξ.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    by_cases hxK : x ∈ K C
    · exact ⟨K C, ⟨Sum.inl ⟨C, hC⟩, rfl⟩, hxK⟩
    · exact ⟨C \ K C, ⟨Sum.inr ⟨C, hC⟩, rfl⟩, hxC, hxK⟩
  let ξ' : Finpartition (Set.univ : Set Y) := Finpartition.ofErase _ hΨ_indep hΨ_sup
  have hξ'_meas : ∀ B ∈ ξ'.parts, MeasurableSet B := fun B hB ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    rcases i with C | C
    · exact (hK_comp C.val C.property).isClosed.measurableSet
    · exact (hξ_meas C.val C.property).diff (hK_comp C.val C.property).isClosed.measurableSet
  have hξ'_le : ξ' ≤ ξ := fun B hB ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    rcases i with C | C
    · exact ⟨C.val, C.property, hK_sub C.val C.property⟩
    · exact ⟨C.val, C.property, Set.sdiff_subset⟩
  have hcov : ∀ B ∈ ξ'.parts, (∃ D ∈ Q.parts, B ⊆ D) ∨ B ⊆ Bad := fun B hB ↦ by
    obtain ⟨i, -, hBi⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    rcases i with C | C
    · left
      have hVne : V C ≠ ∅ := fun hVe ↦ ξ'.ne_bot hB (by
        rw [Set.bot_eq_empty, ← hBi]; exact Set.eq_empty_of_subset (hKV_sub C) hVe)
      exact ⟨V C, Finset.mem_erase.mpr ⟨hVne,
        Finset.mem_image.mpr ⟨Sum.inl C, Finset.mem_univ _, rfl⟩⟩, hBi ▸ hKV_sub C⟩
    · right
      rw [← hBi]; exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨C.val, C.property, hx⟩
  have hQ_pos : 0 < (Q.parts.card : ℝ) := Nat.cast_pos.mpr (Q.parts_nonempty huniv_ne).card_pos
  let PBad : Finpartition (Set.univ : Set Y) := Finpartition.splitPartition Set.univ Bad
  have hBad_meas : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun C hC ↦
      (hξ_meas C hC).diff (hK_comp C hC).isClosed.measurableSet
  have hPBad_parts : PBad.parts = ({Bad, Badᶜ} : Finset (Set Y)).erase ∅ := by
    rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
      Set.bot_eq_empty]
  have hPBad_meas : ∀ E ∈ PBad.parts, MeasurableSet E :=
    fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hBad_meas
  have hξ_inf_PBad : ξ ⊓ PBad ≤ ξ' := by
    intro E hE
    obtain ⟨C, hC, hEC⟩ := (inf_le_left : ξ ⊓ PBad ≤ ξ) hE
    obtain ⟨B, hB, hEB⟩ := (inf_le_right : ξ ⊓ PBad ≤ PBad) hE
    rw [hPBad_parts] at hB
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hB) with rfl | hB'
    · have hsub : E ⊆ C \ K C := fun x hx ↦ by
        refine ⟨hEC hx, fun hxK ↦ ?_⟩
        obtain ⟨C', hC', hxC', hxnotK'⟩ := Set.mem_iUnion₂.mp (hEB hx)
        by_cases heq : C' = C
        · exact hxnotK' (heq ▸ hxK)
        · exact Set.disjoint_left.mp (ξ.disjoint hC' hC heq) hxC' (hEC hx)
      have hne : C \ K C ≠ ∅ := fun he ↦ (ξ ⊓ PBad).ne_bot hE (by
        rw [Set.bot_eq_empty]; exact Set.eq_empty_of_subset hsub he)
      exact ⟨C \ K C, Finset.mem_erase.mpr ⟨hne,
        Finset.mem_image.mpr ⟨Sum.inr ⟨C, hC⟩, Finset.mem_univ _, rfl⟩⟩, hsub⟩
    · have hBc : B = Badᶜ := Finset.mem_singleton.mp hB'
      have hsub : E ⊆ K C := fun x hx ↦ by
        by_contra hxnotK
        exact (hBc ▸ hEB hx) (Set.mem_iUnion₂.mpr ⟨C, hC, hEC hx, hxnotK⟩)
      have hne : K C ≠ ∅ := fun he ↦ (ξ ⊓ PBad).ne_bot hE (by
        rw [Set.bot_eq_empty]; exact Set.eq_empty_of_subset hsub he)
      exact ⟨K C, Finset.mem_erase.mpr ⟨hne,
        Finset.mem_image.mpr ⟨Sum.inl ⟨C, hC⟩, Finset.mem_univ _, rfl⟩⟩, hsub⟩
  have hH_ξ'_ξ : condPartitionEntropy ν ξ' ξ ≤ partitionEntropy ν PBad := by
    have h1 : partitionEntropy ν (ξ' ⊓ ξ) ≤ partitionEntropy ν (ξ ⊓ PBad) :=
      partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hξ_meas hPBad_meas)
        (le_inf hξ_inf_PBad inf_le_left)
    have h2 : partitionEntropy ν (ξ ⊓ PBad) ≤ partitionEntropy ν ξ + partitionEntropy ν PBad :=
      partitionEntropy_inf_le_add hξ_meas hPBad_meas
    rw [condPartitionEntropy_def]; linarith
  have hH_PBad : partitionEntropy ν PBad ≤ Real.negMulLog (ν.real Bad) +
      Real.negMulLog (1 - ν.real Bad) := by
    rw [partitionEntropy_def]
    have hsub : PBad.parts ⊆ {Bad, Badᶜ} := hPBad_parts ▸ Finset.erase_subset _ _
    have hnn : ∀ A ∈ ({Bad, Badᶜ} : Finset (Set Y)), 0 ≤ Real.negMulLog (ν.real A) := fun A _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun A hA _ ↦ hnn A hA).trans ?_
    by_cases heq : Bad = Badᶜ
    · exfalso
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      have hmem : y₀ ∈ Bad ↔ y₀ ∉ Bad := by simpa [Set.mem_compl_iff] using congrArg (y₀ ∈ ·) heq
      exact (iff_not_self hmem)
    · rw [Finset.sum_pair heq, probReal_compl_eq_one_sub hBad_meas]
  have hH_chain : condPartitionEntropy ν Q ξ ≤
      condPartitionEntropy ν Q ξ' + condPartitionEntropy ν ξ' ξ := by
    have h1 : partitionEntropy ν (Q ⊓ ξ) ≤ partitionEntropy ν (Q ⊓ ξ') :=
      partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQ_meas hξ'_meas)
        (inf_le_inf_left Q hξ'_le)
    have h2 : ξ' ⊓ ξ = ξ' := inf_eq_left.mpr hξ'_le
    rw [condPartitionEntropy_def, condPartitionEntropy_def, condPartitionEntropy_def, h2]
    linarith
  have hBad_1 : Real.negMulLog (1 - ν.real Bad) ≤ ν.real Bad := by
    have h1 := Real.negMulLog_le_one_sub_self (x := 1 - ν.real Bad) (by
      have : ν.real Bad ≤ 1 := (measureReal_mono (Set.subset_univ Bad)).trans_eq probReal_univ
      linarith)
    linarith
  have hBad_0 : Real.negMulLog (ν.real Bad) ≤ 2 * Real.sqrt (ν.real Bad) := by
    set x := ν.real Bad
    have hx0 : 0 ≤ x := measureReal_nonneg
    rcases hx0.eq_or_lt with h0 | hx_pos
    · rw [← h0, Real.negMulLog_zero, Real.sqrt_zero, mul_zero]
    · have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hlog : Real.log (x⁻¹) = 2 * Real.log (Real.sqrt x)⁻¹ := by
        rw [Real.log_inv, Real.log_inv, Real.log_sqrt hx0]; ring
      have hle : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)).trans (by linarith)
      rw [Real.negMulLog, neg_mul_comm, ← Real.log_inv, hlog]
      calc x * (2 * Real.log (Real.sqrt x)⁻¹)
          ≤ x * (2 * (Real.sqrt x)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hx0
        _ = 2 * (x / Real.sqrt x) := by ring
        _ = 2 * Real.sqrt x := by rw [Real.div_sqrt]
  have hcond_le : condPartitionEntropy ν Q ξ ≤ η := by
    have hQ_ent : condPartitionEntropy ν Q ξ' ≤ δ₀ * Real.log ((k + M : ℕ) : ℝ) :=
      (condPartitionEntropy_le_measureReal_mul_log_card hQ_meas hξ'_meas hcov).trans
        (mul_le_mul hBad_le (Real.log_le_log hQ_pos (by exact_mod_cast hQ_card))
          (Real.log_natCast_nonneg _) hδ₀_pos.le)
    have hδ1 : δ₀ * (Real.log ((k + M : ℕ) : ℝ) + 1) ≤ η / 3 := by
      have hle : δ₀ ≤ η / (3 * (Real.log ((k + M : ℕ) : ℝ) + 1)) := min_le_left _ _
      calc δ₀ * (Real.log ((k + M : ℕ) : ℝ) + 1)
          ≤ η / (3 * (Real.log ((k + M : ℕ) : ℝ) + 1)) * (Real.log ((k + M : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = η / 3 := by field_simp [(by positivity : (0 : ℝ) < Real.log ((k + M : ℕ) : ℝ) + 1).ne']
    have hδ2 : 2 * Real.sqrt (ν.real Bad) ≤ η / 3 := by
      have hsq : Real.sqrt (ν.real Bad) ≤ η / 6 :=
        (Real.sqrt_le_sqrt (hBad_le.trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      linarith
    linarith
  exact ⟨Q, hQ_meas, hQ_fr, hQ_diam, hcond_le⟩

private lemma partitionEntropy_uniformSep_block_le_empAvg {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {f : X → X} (hf : Measurable f) {E : Finset X} {q n : ℕ}
    (hq : 1 ≤ q) (hn : q ≤ n) (hE_pos : 0 < (E.card : ℝ))
    {ε : ℝ} (hE_sep : IsMetricSeparated f Set.univ n ε (E : Set X))
    {P₀ : Finpartition (Set.univ : Set X)} (hP₀_meas : ∀ B ∈ P₀.parts, MeasurableSet B)
    (hP₀_diam : ∀ B ∈ P₀.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < ε)
    {Q : Finpartition (Set.univ : Set X)} (hQ_meas : ∀ D ∈ Q.parts, MeasurableSet D)
    (hQ_diam : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε) :
    Real.log (E.card : ℝ) / (n : ℝ) ≤
      partitionEntropy (ENNReal.ofReal ((n : ℝ)⁻¹) •
        ∑ k ∈ Finset.range n,
          (ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x).map (f^[k])) Q / (q : ℝ) +
        2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ) := by
  classical
  let σ : Measure X := ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x
  have hσ_prob : IsProbabilityMeasure σ := ⟨by
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hE_pos.le),
      inv_mul_cancel₀ hE_pos.ne', ENNReal.ofReal_one]⟩
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (k : ℕ),
      IsProbabilityMeasure (μ.map (f^[k])) := fun {μ} _ k ↦
    ⟨by rw [Measure.map_apply (hf.iterate k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas_P₀ : ∀ m, ∀ B ∈ (P₀.dynamicalRefinement f m).parts, MeasurableSet B := fun m _ ↦
    P₀.measurableSet_of_mem_dynamicalRefinement hP₀_meas hf m
  have hmeas_Qq : ∀ m, ∀ D ∈ (Q.dynamicalRefinement (f^[q]) m).parts, MeasurableSet D := fun m _ ↦
    Q.measurableSet_of_mem_dynamicalRefinement hQ_meas (hf.iterate q) m
  have hblocks_Q : ∀ (m : ℕ) (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (Q.dynamicalRefinement (f^[q]) m) ≤
        ∑ l ∈ Finset.range m, partitionEntropy (μ.map (f^[l * q])) Q := by
    intro m
    induction m with
    | zero => intro μ _; simp
    | succ m ih =>
      intro μ _
      have hprobq := isProb_map (μ := μ) q
      have hmpq : MeasurePreserving (f^[q]) μ (μ.map (f^[q])) := ⟨hf.iterate q, rfl⟩
      rw [Finpartition.dynamicalRefinement_succ]
      have hstep : partitionEntropy μ (Q ⊓ (Q.dynamicalRefinement (f^[q]) m).preimage (f^[q])) ≤
          partitionEntropy μ Q +
            partitionEntropy (μ.map (f^[q])) (Q.dynamicalRefinement (f^[q]) m) := by
        rw [← hmpq.partitionEntropy_preimage (hmeas_Qq m)]
        exact partitionEntropy_inf_le_add hQ_meas
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_Qq m) (hf.iterate q))
      refine hstep.trans ((add_le_add le_rfl (@ih (μ.map (f^[q])) hprobq)).trans_eq ?_)
      rw [Finset.sum_range_succ']
      simp only [zero_mul, Function.iterate_zero, Measure.map_id, add_comm]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate q), ← Function.iterate_add,
        show l * q + q = (l + 1) * q by ring]
  have h_offset : ∀ j : ℕ, j < q →
      Real.log (E.card : ℝ) ≤
        (∑ l ∈ Finset.range ((n - j) / q), partitionEntropy (σ.map (f^[j + l * q])) Q) +
          2 * (q : ℝ) * Real.log P₀.parts.card := fun j hj ↦ by
    let a : ℕ := (n - j) / q
    let r : ℕ := n - (j + a * q)
    have hjaq_le : j + a * q ≤ n := by
      have : a * q ≤ n - j := by rw [mul_comm]; exact Nat.mul_div_le (n - j) q
      omega
    have hr_lt : r < q := by
      have h1 : n - j < (a + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ (n - j) hq
      have h2 : (a + 1) * q = a * q + q := by ring
      omega
    let Rj : Finpartition (Set.univ : Set X) :=
      P₀.dynamicalRefinement f j ⊓
        ((Q.dynamicalRefinement (f^[q]) a).preimage (f^[j]) ⊓
          (P₀.dynamicalRefinement f r).preimage (f^[j + a * q]))
    have hRj_meas_mid : ∀ D ∈ ((Q.dynamicalRefinement (f^[q]) a).preimage (f^[j])).parts,
        MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_Qq a) (hf.iterate j)
    have hRj_meas_tail : ∀ D ∈ ((P₀.dynamicalRefinement f r).preimage (f^[j + a * q])).parts,
        MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_P₀ r) (hf.iterate (j + a * q))
    have hRj_meas : ∀ D ∈ Rj.parts, MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf (hmeas_P₀ j)
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hRj_meas_mid hRj_meas_tail)
    have hat_most_one : ∀ D ∈ Rj.parts, ∀ x ∈ E, ∀ y ∈ E, x ∈ D → y ∈ D → x = y := by
      intro D hD x hx y hy hxD hyD
      by_contra hne
      obtain ⟨k, hk_lt_n, hdist_ge⟩ := hE_sep.2 hx hy hne
      obtain ⟨D_pre, hD_pre, hsub_pre⟩ := (inf_le_left : Rj ≤ P₀.dynamicalRefinement f j) hD
      obtain ⟨D_mid, hD_mid, hsub_mid⟩ :=
        (inf_le_right.trans inf_le_left : Rj ≤ (Q.dynamicalRefinement (f^[q]) a).preimage (f^[j]))
          hD
      obtain ⟨D_tail, hD_tail, hsub_tail⟩ :=
        (inf_le_right.trans inf_le_right :
          Rj ≤ (P₀.dynamicalRefinement f r).preimage (f^[j + a * q])) hD
      have hdist_lt : dist (f^[k] x) (f^[k] y) < ε := by
        by_cases hk1 : k < j
        · obtain ⟨B, hB, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk1 hD_pre
          exact hP₀_diam B hB _ (hDB (hsub_pre hxD)) _ (hDB (hsub_pre hyD))
        · by_cases hk2 : k < j + a * q
          · have hk_ge_j : j ≤ k := not_lt.mp hk1
            let l : ℕ := (k - j) / q
            let s : ℕ := (k - j) % q
            have hl_lt : l < a := by
              have hkj : k - j < a * q := by omega
              exact (Nat.div_lt_iff_lt_mul hq).mpr hkj
            have hs_lt : s < q := Nat.mod_lt (k - j) hq
            have hk_eq : k = s + (l * q + j) := by
              have hdivmod := Nat.div_add_mod (k - j) q
              dsimp only [l, s]
              have : q * ((k - j) / q) + (k - j) % q = k - j := hdivmod
              have hmul_c : q * ((k - j) / q) = ((k - j) / q) * q := mul_comm _ _
              omega
            obtain ⟨_, E_mid, hE_mid, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD_mid
            obtain ⟨C, hC, hEC⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hl_lt hE_mid
            have hfx : ((f^[q])^[l] (f^[j] x)) ∈ C := hEC (hsub_mid hxD)
            have hfy : ((f^[q])^[l] (f^[j] y)) ∈ C := hEC (hsub_mid hyD)
            have hbow : bowenDist f q ((f^[q])^[l] (f^[j] x)) ((f^[q])^[l] (f^[j] y)) < ε :=
              hQ_diam C hC _ hfx _ hfy
            obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
            rw [bowenDist_succ, Finset.sup'_lt_iff] at hbow
            have hs_step := hbow ⟨s, hs_lt⟩ (Finset.mem_univ _)
            dsimp only at hs_step
            have hidx_eq : s + l * (q' + 1) + j = k := by omega
            have hx_it : f^[s] ((f^[q' + 1])^[l] (f^[j] x)) = f^[k] x := by
              rw [← Function.iterate_mul, mul_comm (q' + 1) l, ← Function.iterate_add_apply,
                ← Function.iterate_add_apply, hidx_eq]
            have hy_it : f^[s] ((f^[q' + 1])^[l] (f^[j] y)) = f^[k] y := by
              rw [← Function.iterate_mul, mul_comm (q' + 1) l, ← Function.iterate_add_apply,
                ← Function.iterate_add_apply, hidx_eq]
            rwa [hx_it, hy_it] at hs_step
          · have hk_ge : j + a * q ≤ k := not_lt.mp hk2
            have ht_lt : k - (j + a * q) < r := by omega
            obtain ⟨_, E_tail, hE_tail, rfl⟩ :=
              Finpartition.mem_parts_preimage_iff.mp hD_tail
            obtain ⟨B, hB, hEB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement ht_lt hE_tail
            have hfx : f^[k - (j + a * q)] (f^[j + a * q] x) ∈ B := hEB (hsub_tail hxD)
            have hfy : f^[k - (j + a * q)] (f^[j + a * q] y) ∈ B := hEB (hsub_tail hyD)
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk_ge] at hfx hfy
            exact hP₀_diam B hB _ hfx _ hfy
      exact not_lt_of_ge hdist_ge hdist_lt
    have hσ_real : ∀ D ∈ Rj.parts,
        σ.real D = (E.card : ℝ)⁻¹ * ∑ x ∈ E, if x ∈ D then (1 : ℝ) else 0 := fun D hD ↦ by
      have hDm : MeasurableSet D := hRj_meas D hD
      rw [Measure.real]
      simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        Measure.dirac_apply' _ hDm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hE_pos.le)]
      congr 1; rw [ENNReal.toReal_sum (fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx])]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx]
    have hsup_Rj : (⋃ D ∈ Rj.parts, D) = Set.univ := by
      simpa [sup_id_set_eq_sUnion] using Rj.sup_parts
    have hex_atom : ∀ x : X, ∃ D ∈ Rj.parts, x ∈ D := fun x ↦
      let ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (hsup_Rj.symm ▸ Set.mem_univ x); ⟨D, hD, hxD⟩
    let atom : X → Set X := fun x ↦ (hex_atom x).choose
    have hatom_mem : ∀ x, atom x ∈ Rj.parts := fun x ↦ (hex_atom x).choose_spec.1
    have hatom_in : ∀ x, x ∈ atom x := fun x ↦ (hex_atom x).choose_spec.2
    have hatom_inj : Set.InjOn atom (E : Set X) := fun x hx y hy hxy ↦
      hat_most_one (atom x) (hatom_mem x) x hx y hy (hatom_in x) (hxy ▸ hatom_in y)
    have hσ_atom : ∀ x ∈ E, σ.real (atom x) = (E.card : ℝ)⁻¹ := fun x hx ↦ by
      rw [hσ_real (atom x) (hatom_mem x), Finset.sum_eq_single x]
      · simp [hatom_in x]
      · intro y hy hne
        simp [show y ∉ atom x from fun hyin ↦
          hne (hat_most_one (atom x) (hatom_mem x) y hy x hx hyin (hatom_in x))]
      · exact fun hnot ↦ False.elim (hnot hx)
    have hH_eq : partitionEntropy σ Rj = Real.log (E.card : ℝ) := by
      rw [partitionEntropy_def,
        ← Finset.sum_subset (Finset.image_subset_iff.mpr fun x _ ↦ hatom_mem x)]
      · rw [Finset.sum_image (fun x hx y hy hxy ↦ hatom_inj hx hy hxy),
          Finset.sum_congr rfl fun x hx ↦ congrArg Real.negMulLog (hσ_atom x hx),
          Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
        field_simp [hE_pos.ne']
      · intro D hD hnot
        have hzero : σ.real D = 0 := by
          rw [hσ_real D hD, mul_eq_zero]
          refine Or.inr (Finset.sum_eq_zero fun x hx ↦ ?_)
          have hxnot : x ∉ D := fun hxD ↦ hnot (Finset.mem_image.mpr ⟨x, hx, by_contra fun hne ↦
            Set.disjoint_left.mp (Rj.disjoint (hatom_mem x) hD hne) (hatom_in x) hxD⟩)
          simp [hxnot]
        rw [hzero, Real.negMulLog_zero]
    have hprobj := isProb_map (μ := σ) j
    have hprobjaq := isProb_map (μ := σ) (j + a * q)
    have hmp_j : MeasurePreserving (f^[j]) σ (σ.map (f^[j])) := ⟨hf.iterate j, rfl⟩
    have hmp_jaq : MeasurePreserving (f^[j + a * q]) σ (σ.map (f^[j + a * q])) :=
      ⟨hf.iterate (j + a * q), rfl⟩
    have hsub1 : partitionEntropy σ Rj ≤
        partitionEntropy σ (P₀.dynamicalRefinement f j) +
          (partitionEntropy (σ.map (f^[j])) (Q.dynamicalRefinement (f^[q]) a) +
            partitionEntropy (σ.map (f^[j + a * q])) (P₀.dynamicalRefinement f r)) := by
      refine (partitionEntropy_inf_le_add (hmeas_P₀ j)
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hRj_meas_mid hRj_meas_tail)).trans
        (add_le_add le_rfl ?_)
      rw [← hmp_j.partitionEntropy_preimage (hmeas_Qq a),
        ← hmp_jaq.partitionEntropy_preimage (hmeas_P₀ r)]
      exact partitionEntropy_inf_le_add hRj_meas_mid hRj_meas_tail
    have hmid_le : partitionEntropy (σ.map (f^[j])) (Q.dynamicalRefinement (f^[q]) a) ≤
        ∑ l ∈ Finset.range a, partitionEntropy (σ.map (f^[j + l * q])) Q :=
      (@hblocks_Q a (σ.map (f^[j])) hprobj).trans_eq <| Finset.sum_congr rfl fun l _ ↦ by
        rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate j), ← Function.iterate_add,
          add_comm (l * q) j]
    have hj_bd : partitionEntropy σ (P₀.dynamicalRefinement f j) ≤
        (q : ℝ) * Real.log P₀.parts.card :=
      (partitionEntropy_dynamicalRefinement_le hf hP₀_meas j σ).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (Real.log_natCast_nonneg _))
    have hr_bd : partitionEntropy (σ.map (f^[j + a * q])) (P₀.dynamicalRefinement f r) ≤
        (q : ℝ) * Real.log P₀.parts.card :=
      (@partitionEntropy_dynamicalRefinement_le X _ f hf P₀ hP₀_meas r _ hprobjaq).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) (Real.log_natCast_nonneg _))
    linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hq.trans hn)
  let νn : Measure X := ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, σ.map (f^[k])
  have hsum_j : (q : ℝ) * Real.log (E.card : ℝ) ≤
      (∑ k ∈ Finset.range n, partitionEntropy (σ.map (f^[k])) Q) +
        (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card) := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range q) ↦
      h_offset j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    let S : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range q).sigma fun j ↦ Finset.range ((n - j) / q)
    let φidx : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ p.1 + p.2 * q
    have hφ_inj : Set.InjOn φidx (S : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hj₁ : p₁.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
      have hj₂ : p₂.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
      have hmod : p₁.1 = p₂.1 := by
        simpa [φidx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁,
          Nat.mod_eq_of_lt hj₂] using congrArg (· % q) heq
      exact Sigma.ext hmod (heq_of_eq <|
        Nat.eq_of_mul_eq_mul_right hq (by dsimp [φidx] at heq; omega))
    have hφ_sub : S.image φidx ⊆ Finset.range n := by
      intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hj : p.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hl : p.2 < (n - p.1) / q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
      have hmul : (p.2 + 1) * q ≤ n - p.1 :=
        (Nat.mul_le_mul_right q hl).trans (by rw [mul_comm]; exact Nat.mul_div_le (n - p.1) q)
      have h2 : (p.2 + 1) * q = p.2 * q + q := by ring
      rw [Finset.mem_range]; dsimp [φidx]; omega
    rw [show ∑ j ∈ Finset.range q, ∑ l ∈ Finset.range ((n - j) / q),
        partitionEntropy (σ.map (f^[j + l * q])) Q =
        ∑ p ∈ S, partitionEntropy (σ.map (f^[φidx p])) Q
        from Finset.sum_sigma' ..,
      ← Finset.sum_image (f := fun k ↦ partitionEntropy (σ.map (f^[k])) Q)
        (fun p₁ h₁ p₂ h₂ heq ↦ hφ_inj h₁ h₂ heq)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun k _ _ ↦
      @partitionEntropy_nonneg X _ _ (isProb_map k) _
  have hconc : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, partitionEntropy (σ.map (f^[k])) Q ≤
      partitionEntropy νn Q := by
    simp_rw [partitionEntropy_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have havg : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (σ.map (f^[k])).real D = νn.real D := by
      rw [Measure.real]
      simp only [νn, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
      congr 1; refine (ENNReal.toReal_sum fun k _ ↦ ?_).symm
      have _ := isProb_map (μ := σ) k; exact measure_ne_top _ D
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.range n)
      (w := fun _ ↦ (n : ℝ)⁻¹) (p := fun k ↦ (σ.map (f^[k])).real D)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen; rwa [havg] at hjensen
  have hmul1 : (n : ℝ)⁻¹ * ((q : ℝ) * Real.log (E.card : ℝ)) ≤
      partitionEntropy νn Q + (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hn_pos.le)
    rw [mul_add] at h
    have hlast : (n : ℝ)⁻¹ * ((q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card)) =
        (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ)) := by ring
    linarith
  have hdivq := div_le_div_of_nonneg_right hmul1 hq_pos.le
  have hL : (n : ℝ)⁻¹ * ((q : ℝ) * Real.log (E.card : ℝ)) / (q : ℝ) =
      Real.log (E.card : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hq_pos.ne']
  have hR : (partitionEntropy νn Q +
      (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ))) / (q : ℝ) =
      partitionEntropy νn Q / (q : ℝ) +
        2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ) := by field_simp [hq_pos.ne']
  linarith

private lemma measurePreserving_of_empAvg_mapClusterPt_local
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → X} (hf : Continuous f) {σ : ℕ → Measure X}
    (hσ : ∀ n, IsProbabilityMeasure (σ n)) {ns : ℕ → ℕ} (hns_ge1 : ∀ i, 1 ≤ ns i)
    (hns_top : Tendsto ns atTop atTop) {νProb : ℕ → ProbabilityMeasure X}
    (hν_def : ∀ {n : ℕ}, 1 ≤ n →
      (νProb n : Measure X) = ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (σ n).map (f^[k]))
    {νP : ProbabilityMeasure X} (hcluster : MapClusterPt νP atTop (fun i ↦ νProb (ns i))) :
    MeasurePreserving f (νP : Measure X) (νP : Measure X) := by
  let ν : Measure X := (νP : Measure X)
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (k : ℕ),
      IsProbabilityMeasure (μ.map (f^[k])) := fun {μ} _ k ↦
    ⟨by rw [Measure.map_apply (hf.iterate k).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hint_ν : ∀ {n : ℕ}, 1 ≤ n → ∀ (g : X → ℝ), Continuous g →
      ∫ x, g x ∂(νProb n : Measure X) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ x, g (f^[k] x) ∂(σ n) := by
    intro n hn g hg
    rw [hν_def hn, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),
      smul_eq_mul, integral_finsetSum_measure fun k _ ↦ by
        have _ := @isProb_map (σ n) (hσ n) k
        exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦
      integral_map (hf.iterate k).measurable.aemeasurable hg.aestronglyMeasurable
  refine ⟨hf.measurable, ?_⟩
  have _ : IsProbabilityMeasure (ν.map f) := isProb_map 1
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun gb ↦ ?_
  rw [integral_map hf.aemeasurable gb.continuous.aestronglyMeasurable]
  change ∫ y, (gb ∘ f) y ∂νP = ∫ y, gb y ∂νP
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hcluster (g := gb) ?_
  refine squeeze_zero_norm (a := fun i ↦ 2 * ‖gb‖ / (ns i : ℝ)) (fun i ↦ ?_)
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_top)
  rw [Real.norm_eq_abs]
  change |(∫ y, (gb ∘ f) y ∂(νProb (ns i) : Measure X)) - ∫ y, gb y ∂(νProb (ns i) : Measure X)| ≤
    2 * ‖gb‖ / (ns i : ℝ)
  rw [hint_ν (hns_ge1 i) (gb ∘ f) (gb.continuous.comp hf), hint_ν (hns_ge1 i) gb gb.continuous,
    ← mul_sub, ← Finset.sum_sub_distrib]
  dsimp only [Function.comp_apply]
  have hstep_s : ∀ k, (∫ x, gb (f (f^[k] x)) ∂(σ (ns i))) =
      ∫ x, gb (f^[k + 1] x) ∂(σ (ns i)) := fun k ↦ by
    congr 1; ext x; rw [Function.iterate_succ_apply']
  simp_rw [hstep_s]
  rw [Finset.sum_range_sub (fun k ↦ ∫ x, gb (f^[k] x) ∂(σ (ns i))) (ns i),
    abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hbd : ∀ k : ℕ, |∫ x, gb (f^[k] x) ∂(σ (ns i))| ≤ ‖gb‖ := fun k ↦ by
    have _ := hσ (ns i)
    have hcont : Continuous (fun x ↦ gb (f^[k] x)) := gb.continuous.comp (hf.iterate k)
    calc |∫ x, gb (f^[k] x) ∂(σ (ns i))|
        ≤ ∫ x, |gb (f^[k] x)| ∂(σ (ns i)) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖gb‖ ∂(σ (ns i)) := integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).abs
          (integrable_const _) fun x ↦ (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _
      _ = ‖gb‖ := by simp
  linarith [abs_sub (∫ x, gb (f^[ns i] x) ∂(σ (ns i))) (∫ x, gb (f^[0] x) ∂(σ (ns i))),
    hbd (ns i), hbd 0]

private lemma metricSepMaxcard_finite_univ {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (f : X → X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset X, IsMetricSeparated f Set.univ n ε (E : Set X) ∧
      (E.card : ℕ∞) = metricSepMaxcard f Set.univ n ε := by
  have hhalf_mem : metricEntourage (X := X) (ε / 2) ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun {_ _} h ↦ h⟩
  have hlt_top : metricSepMaxcard f Set.univ n ε < ⊤ :=
    (metricSepMaxcard_le_netMaxcard_half f Set.univ n hε).trans_lt <|
      (netMaxcard_le_coverMincard f Set.univ n).trans_lt
        (coverMincard_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ f _) hhalf_mem n)
  lift metricSepMaxcard f Set.univ n ε to ℕ using hlt_top.ne with M hM
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases M.eq_zero_or_pos with rfl | hM_pos
  · exfalso
    have h1 : (1 : ℕ∞) ≤ metricSepMaxcard f Set.univ n ε := by
      rw [metricSepMaxcard_def]
      refine (le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated f Set.univ n ε s) ↦
        (s.card : ℕ∞)) {x₀} ⟨subset_univ _, ?_⟩).trans_eq' (by simp)
      intro x hx y hy hne
      exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne
    rw [← hM] at h1; norm_num at h1
  · have hlt_sup : ((M - 1 : ℕ) : ℕ∞) < metricSepMaxcard f Set.univ n ε := by
      rw [← hM]; exact_mod_cast Nat.sub_lt hM_pos zero_lt_one
    rw [metricSepMaxcard_def, lt_iSup_iff] at hlt_sup
    obtain ⟨E, hE_lt⟩ := hlt_sup
    rw [lt_iSup_iff] at hE_lt
    obtain ⟨hE_sep, hcard_gt⟩ := hE_lt
    have hcard_le : (E.card : ℕ∞) ≤ (M : ℕ∞) := by
      rw [hM, metricSepMaxcard_def]
      exact le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated f Set.univ n ε s) ↦
        (s.card : ℕ∞)) E hE_sep
    have hcard_eq : E.card = M := by
      have h1 : M - 1 < E.card := by exact_mod_cast hcard_gt
      have h2 : E.card ≤ M := by exact_mod_cast hcard_le
      omega
    exact ⟨E, hE_sep, by rw [hcard_eq]⟩

/-- **Misiurewicz Fixed-Scale Lower Bound** (for all continuous, not necessarily invertible
self-maps `f : X → X`): on a compact nonempty Borel metric space `X`, for any `ε > 0`, there exists
an `f`-invariant Borel probability measure `ν` simultaneously satisfying:
1. `scaleEntropySep f Set.univ ε ≤ smallDiamPartitionEntropy f ν ε`, and
2. for every `q ≥ 1` and every finite measurable partition `ξ` of `Set.univ` whose parts have
   `bowenDist f q`-diameter at most a uniform threshold `r < ε`,
   `scaleEntropySep f Set.univ ε ≤ ENNReal.ofReal (partitionEntropy ν ξ / (q : ℝ))`. -/
theorem exists_measurePreserving_smallDiamPartitionEntropy_ge_scaleEntropySep
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure X,
      MeasurePreserving f (ν : Measure X) (ν : Measure X) ∧
      scaleEntropySep f Set.univ ε ≤ smallDiamPartitionEntropy f (ν : Measure X) ε ∧
      (∀ {q : ℕ}, 1 ≤ q → ∀ {r : ℝ}, r < ε →
        ∀ {ξ : Finpartition (Set.univ : Set X)}, (∀ C ∈ ξ.parts, MeasurableSet C) →
          (∀ C ∈ ξ.parts, ∀ x ∈ C, ∀ y ∈ C, bowenDist f q x y ≤ r) →
          scaleEntropySep f Set.univ ε ≤
            ENNReal.ofReal (partitionEntropy (ν : Measure X) ξ / (q : ℝ))) := by
  classical
  have hhalf_mem : metricEntourage (X := X) (ε / 2) ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun {_ _} h ↦ h⟩
  have hsep_lt_top :
      expGrowthSup (fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞)) < ⊤ := by
    refine (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_).trans_lt
      (coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ f _)
        hhalf_mem)
    exact (metricSepMaxcard_le_netMaxcard_half f Set.univ n hε).trans
      (netMaxcard_le_coverMincard f Set.univ n)
  have hsep_ge_zero :
      (0 : EReal) ≤ expGrowthSup (fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞)) := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h0 : expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) ≤
        expGrowthSup (fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞)) :=
      expGrowthSup_monotone fun n ↦ by
        obtain ⟨E, _, hE_eq⟩ := metricSepMaxcard_finite_univ f n hε
        have h1 : (1 : ℕ∞) ≤ metricSepMaxcard f Set.univ n ε := by
          rw [metricSepMaxcard_def]
          refine (le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated f Set.univ n ε s) ↦
            (s.card : ℕ∞)) {x₀} ⟨subset_univ _, fun x hx y hy hne ↦ absurd
              ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne⟩).trans_eq'
            (by simp)
        simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono h1
    rwa [expGrowthSup_const one_ne_zero one_ne_top] at h0
  set β : ℝ := (scaleEntropySep f Set.univ ε).toReal
  have hsep_ne_top : scaleEntropySep f Set.univ ε ≠ ⊤ := by
    rw [scaleEntropySep_def]
    exact EReal.toENNReal_ne_top_iff.mpr hsep_lt_top.ne
  have hβ_enn : ENNReal.ofReal β = scaleEntropySep f Set.univ ε :=
    ENNReal.ofReal_toReal hsep_ne_top
  have hβ_coe : (β : EReal) = expGrowthSup (fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞)) := by
    have h1 : ((scaleEntropySep f Set.univ ε : ℝ≥0∞) : EReal) =
        expGrowthSup (fun n ↦ (metricSepMaxcard f Set.univ n ε : ℝ≥0∞)) := by
      rw [scaleEntropySep_def, EReal.coe_toENNReal hsep_ge_zero]
    rw [← h1, ← hβ_enn, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  let E : ℕ → Finset X := fun n ↦ (metricSepMaxcard_finite_univ f n hε).choose
  have hE_sep : ∀ n, IsMetricSeparated f Set.univ n ε (E n : Set X) :=
    fun n ↦ (metricSepMaxcard_finite_univ f n hε).choose_spec.1
  have hE_card : ∀ n, ((E n).card : ℕ∞) = metricSepMaxcard f Set.univ n ε :=
    fun n ↦ (metricSepMaxcard_finite_univ f n hε).choose_spec.2
  have hE_pos : ∀ n, 0 < ((E n).card : ℝ) := fun n ↦ Nat.cast_pos.mpr <| by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 : (1 : ℕ∞) ≤ ((E n).card : ℕ∞) := (hE_card n).symm ▸ by
      rw [metricSepMaxcard_def]
      refine (le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated f Set.univ n ε s) ↦
        (s.card : ℕ∞)) {x₀} ⟨subset_univ _, fun x hx y hy hne ↦ absurd
          ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne⟩).trans_eq'
        (by simp)
    exact_mod_cast h1
  have hcard_expGrowth : expGrowthSup (fun n ↦ ((E n).card : ℝ≥0∞)) = (β : EReal) := by
    rw [hβ_coe]; congr 1; ext n; rw [← hE_card n]; simp
  let σ : ℕ → Measure X := fun n ↦
    ENNReal.ofReal (((E n).card : ℝ)⁻¹) • ∑ x ∈ E n, Measure.dirac x
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦ ⟨by
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hE_pos n).le),
      inv_mul_cancel₀ (hE_pos n).ne', ENNReal.ofReal_one]⟩
  let νSeq : ℕ → Measure X := fun n ↦
    if n = 0 then σ 0
    else ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (σ n).map (f^[k])
  have hνSeq_prob : ∀ n, IsProbabilityMeasure (νSeq n) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [νSeq, hn, ↓reduceIte]; exact hσ_prob 0
    · refine ⟨?_⟩
      simp only [νSeq, hn, ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      have hmap1 : ∀ k ∈ Finset.range n, ((σ n).map (f^[k])) Set.univ = 1 := fun k _ ↦ by
        have _ := hσ_prob n
        rw [Measure.map_apply (hf.iterate k).measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Finset.sum_congr rfl hmap1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  let νProb : ℕ → ProbabilityMeasure X := fun n ↦ ⟨νSeq n, hνSeq_prob n⟩
  have hfreq_step : ∀ (N i : ℕ), ∃ n ≥ N, 1 ≤ n ∧
      β - 1 / ((i : ℝ) + 1) ≤ Real.log ((E n).card : ℝ) / (n : ℝ) := fun N i ↦ by
    have hlt : ((β - 1 / ((i : ℝ) + 1) : ℝ) : EReal) <
        expGrowthSup (fun n ↦ ((E n).card : ℝ≥0∞)) := by
      rw [hcard_expGrowth, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    obtain ⟨n, hn_ge, hn_exp⟩ := Filter.frequently_atTop.mp (frequently_exp_le hlt) (max N 1)
    have hn1 : 1 ≤ n := le_of_max_le_right hn_ge
    refine ⟨n, le_of_max_le_left hn_ge, hn1, ?_⟩
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_natCast] at hn_exp
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn1),
      ← Real.log_exp ((β - 1 / ((i : ℝ) + 1)) * (n : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) ((ENNReal.ofReal_le_ofReal_iff (hE_pos n).le).mp hn_exp)
  let nsAux : ℕ → {n : ℕ // 1 ≤ n} := fun i ↦
    Nat.rec ⟨(hfreq_step 1 0).choose, (hfreq_step 1 0).choose_spec.2.1⟩
      (fun k prev ↦ ⟨(hfreq_step (prev.val + 1) (k + 1)).choose,
        (hfreq_step (prev.val + 1) (k + 1)).choose_spec.2.1⟩) i
  let ns : ℕ → ℕ := fun i ↦ (nsAux i).val
  have hns_ge1 : ∀ i : ℕ, 1 ≤ ns i := fun i ↦ (nsAux i).property
  have hns_tendsto : Tendsto ns atTop atTop := (strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.1).tendsto_atTop
  have hns_lb : ∀ i : ℕ,
      β - 1 / ((i : ℝ) + 1) ≤ Real.log ((E (ns i)).card : ℝ) / (ns i : ℝ) := by
    intro i; cases i with
    | zero => exact (hfreq_step 1 0).choose_spec.2.2
    | succ k => exact (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.2.2
  obtain ⟨νP, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun i ↦ νProb (ns i)) (f := atTop) (by simp)
  obtain ⟨ℱ, hℱ_le, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let ν : Measure X := (νP : Measure X)
  have _ : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_inv : MeasurePreserving f ν ν :=
    measurePreserving_of_empAvg_mapClusterPt_local hf hσ_prob hns_ge1 hns_tendsto
      (fun {n} hn ↦ by
        have hn0 : n ≠ 0 := by omega
        change νSeq n = _; simp only [νSeq, hn0, ↓reduceIte]) hcluster
  obtain ⟨P₀, hP₀_meas, _, hP₀_diam_m⟩ := exists_null_frontier_partition_diam_lt ν hε
  have hP₀_diam : ∀ B ∈ P₀.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < ε := fun B hB x hx y hy ↦
    (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ B))
      hx hy).trans_lt (hP₀_diam_m B hB)
  have hcore_Q : ∀ {q : ℕ}, 1 ≤ q → ∀ {Q : Finpartition (Set.univ : Set X)},
      (∀ D ∈ Q.parts, MeasurableSet D) → (∀ D ∈ Q.parts, ν (frontier D) = 0) →
      (∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε) →
      β ≤ partitionEntropy ν Q / (q : ℝ) := by
    intro q hq Q hQ_meas hQ_fr hQ_diam
    have hH_tendsto : Tendsto (fun i ↦ partitionEntropy (νSeq (ns i)) Q)
        ℱ (𝓝 (partitionEntropy ν Q)) := by
      simp_rw [partitionEntropy_def]
      refine tendsto_finsetSum _ fun D hD ↦ ?_
      have hfrD : νP (frontier D) = 0 := NNReal.eq <| by
        change ((ν (frontier D)).toNNReal : ℝ) = 0
        rw [hQ_fr D hD]; simp
      have hreal_lim' : Tendsto (fun i ↦ ((νProb (ns i) D : ℝ≥0) : ℝ))
          ℱ (𝓝 ((νP D : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.tendsto _).comp
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hℱ_lim hfrD)
      exact (Real.continuous_negMulLog.tendsto _).comp hreal_lim'
    have hrhs_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) Q / (q : ℝ) +
          2 * (q : ℝ) * Real.log P₀.parts.card / (ns i : ℝ))
        ℱ (𝓝 (partitionEntropy ν Q / (q : ℝ))) := by
      simpa using (hH_tendsto.div_const (q : ℝ)).add
        (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_tendsto).mono_left
          hℱ_le)
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hev_lb : ∀ᶠ i in (ℱ : Filter ℕ),
        β - γ ≤ Real.log ((E (ns i)).card : ℝ) / (ns i : ℝ) := hℱ_le <| by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hγ)]
        with i hi; linarith [hns_lb i]
    have hle_lim : β - γ ≤ partitionEntropy ν Q / (q : ℝ) :=
      ge_of_tendsto hrhs_tendsto <| by
        filter_upwards [hev_lb, hℱ_le (hns_tendsto.eventually (eventually_ge_atTop q))]
          with i hlb hqi
        have hstep := partitionEntropy_uniformSep_block_le_empAvg hf.measurable hq hqi
          (hE_pos (ns i)) (hE_sep (ns i)) hP₀_meas hP₀_diam hQ_meas hQ_diam
        have hn0 : ns i ≠ 0 := by omega
        simpa only [νSeq, hn0, ↓reduceIte, σ] using hlb.trans hstep
    linarith
  have hpart2 : ∀ {q : ℕ}, 1 ≤ q → ∀ {r : ℝ}, r < ε →
      ∀ {ξ : Finpartition (Set.univ : Set X)}, (∀ C ∈ ξ.parts, MeasurableSet C) →
        (∀ C ∈ ξ.parts, ∀ x ∈ C, ∀ y ∈ C, bowenDist f q x y ≤ r) →
        scaleEntropySep f Set.univ ε ≤ ENNReal.ofReal (partitionEntropy ν ξ / (q : ℝ)) := by
    intro q hq r hr ξ hξ_meas hξ_diam
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [← hβ_enn]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη ↦ ?_)
    have hξ_diam_q : ∀ C ∈ ξ.parts,
        @Metric.diam X (bowenMetricSpace f hf hq).toPseudoMetricSpace C < ε := fun C hC ↦ by
      rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · let _ : MetricSpace X := bowenMetricSpace f hf hq; simpa using hε
      · have hr0 : 0 ≤ r := (bowenDist_nonneg f q x₀ x₀).trans (hξ_diam C hC x₀ hx₀ x₀ hx₀)
        have hbd : ∀ x ∈ C, ∀ y ∈ C,
            @dist X (bowenMetricSpace f hf hq).toDist x y ≤ r := hξ_diam C hC
        let _ : MetricSpace X := bowenMetricSpace f hf hq
        exact (Metric.diam_le_of_forall_dist_le hr0 hbd).trans_lt hr
    obtain ⟨Q, hQ_meas, hQ_fr, hQ_diam_q, hQ_cond⟩ :=
      @exists_null_frontier_approx_partition X (bowenMetricSpace f hf hq)
        inferInstance inferInstance _ inferInstance ν _
        ε hε ξ hξ_meas hξ_diam_q (q * η) (mul_pos hq_pos hη)
    have hQ_diam_pt : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε := by
      intro D hD x hx y hy
      change @dist X (bowenMetricSpace f hf hq).toDist x y < ε
      let _ : MetricSpace X := bowenMetricSpace f hf hq
      exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ D))
        hx hy).trans_lt (hQ_diam_q D hD)
    have hβ_le_Q : β ≤ partitionEntropy ν Q / (q : ℝ) :=
      hcore_Q hq hQ_meas hQ_fr hQ_diam_pt
    have hQ_le_ξ : partitionEntropy ν Q ≤ partitionEntropy ν ξ + q * η := by
      have h1 : partitionEntropy ν Q ≤ partitionEntropy ν (Q ⊓ ξ) :=
        partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQ_meas hξ_meas)
          inf_le_left
      have h2 : partitionEntropy ν (Q ⊓ ξ) = partitionEntropy ν ξ + condPartitionEntropy ν Q ξ := by
        rw [condPartitionEntropy_def]; ring
      linarith
    have hdiv_le : partitionEntropy ν Q / (q : ℝ) ≤ partitionEntropy ν ξ / (q : ℝ) + η := by
      calc partitionEntropy ν Q / (q : ℝ)
          ≤ (partitionEntropy ν ξ + q * η) / (q : ℝ) := div_le_div_of_nonneg_right hQ_le_ξ hq_pos.le
        _ = partitionEntropy ν ξ / (q : ℝ) + η := by
            rw [add_div, mul_div_cancel_left₀ _ hq_pos.ne']
    linarith
  refine ⟨νP, hν_inv, ?_, hpart2⟩
  rw [smallDiamPartitionEntropy_def, ← hβ_enn]
  refine le_iInf₂ fun ξ ⟨hξ_meas, hξ_diam⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨Q, hQ_meas, hQ_fr, hQ_diam_m, hQ_cond⟩ :=
    exists_null_frontier_approx_partition ν hε hξ_meas hξ_diam hη
  have hQ_diam_pt : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, dist x y < ε := fun D hD x hx y hy ↦
    (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ D))
      hx hy).trans_lt (hQ_diam_m D hD)
  have hQ_dyn_fr : ∀ q : ℕ, ∀ D ∈ (Q.dynamicalRefinement f q).parts, ν (frontier D) = 0 := by
    intro q
    induction q with
    | zero =>
      intro D hD
      rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD), frontier_univ,
        measure_empty]
    | succ q ih =>
      intro D hD
      rw [Finpartition.dynamicalRefinement_succ] at hD
      obtain ⟨_, B, C, ⟨hB, _, hC⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD
      have hfr_pre : ν (frontier (f ⁻¹' C)) = 0 := le_antisymm
        ((measure_mono (hf.frontier_preimage_subset C)).trans_eq <|
          (hν_inv.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans
            (ih C hC)) zero_le
      exact le_antisymm ((((measure_mono (frontier_inter_subset _ _)).trans
        (measure_union_le _ _)).trans (add_le_add (measure_mono Set.inter_subset_left)
          (measure_mono Set.inter_subset_right))).trans_eq (by rw [hQ_fr B hB, hfr_pre, add_zero]))
        zero_le
  have hβ_le_dynQ : β ≤ dynamicalPartitionEntropy f ν Q := by
    refine ge_of_tendsto (hν_inv.tendsto_partitionEntropy_div hQ_meas)
      ((eventually_ge_atTop 1).mono fun q hq ↦ hcore_Q hq
        (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ_meas hf.measurable q)
        (hQ_dyn_fr q) fun D hD x hx y hy ↦ ?_)
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [bowenDist_succ, Finset.sup'_lt_iff]
    intro k _
    obtain ⟨C, hC, hDC⟩ := exists_subset_preimage_of_mem_dynamicalRefinement k.isLt hD
    exact hQ_diam_pt C hC _ (hDC hx) _ (hDC hy)
  have hdyn_le : dynamicalPartitionEntropy f ν Q ≤ dynamicalPartitionEntropy f ν ξ + η :=
    (hν_inv.dynamicalPartitionEntropy_le_add hξ_meas hQ_meas).trans (by linarith)
  linarith

end MisiurewiczFixedScale

end Dynamics
