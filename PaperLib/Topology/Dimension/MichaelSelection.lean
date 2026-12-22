/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Topology.Separation.ZeroDimensional

/-!
# Michael's Zero-Dimensional Selection Theorem and Zero-Dimensional Extensors

This module establishes ultraparacompactness (precise pairwise disjoint clopen refinements of
open covers) for paracompact Hausdorff spaces of Lebesgue covering dimension at most $0$,
proves Ernest Michael's zero-dimensional continuous selection theorem (1956) and its closed-subset
selection extension corollary over Mathlib's `LowerHemicontinuous` under standard Lean axioms, and
develops absolute extensors for compact Hausdorff zero-dimensional spaces
(`TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`) and for spaces of covering dimension at
most $0$ (`TopologicalSpace.IsAbsoluteExtensorForZeroDim`), together with non-degenerate
Cantor-cube witnesses on $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `TopologicalSpace.lowerHemicontinuous_iff_forall`,
  `TopologicalSpace.lowerHemicontinuous_Icc_of_continuous`: pointwise open-neighborhood
  characterization and closed-interval examples for Mathlib's `LowerHemicontinuous`.
- `TopologicalSpace.exists_disjoint_clopen_refinement_of_coveringDim_zero`,
  `TopologicalSpace.exists_disjoint_clopen_refinement_of_compact_zeroDimensional`: precise
  pairwise disjoint clopen refinements of open covers.
- `TopologicalSpace.exists_continuous_selection_of_lowerHemicontinuous`,
  `TopologicalSpace.exists_continuous_selection_of_isCompletelyMetrizableSpace`,
  `TopologicalSpace.exists_continuous_selection_compact_zeroDimensional`,
  `TopologicalSpace.exists_continuous_selection_extend`: Michael's zero-dimensional continuous
  selection theorem and extension of partial continuous selections from closed subsets.
- `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_def`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_iff`,
  `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim.of_homeomorph`,
  `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim.prod`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_pi`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_bool`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_pi_bool`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_of_isCompletelyMetrizableSpace`,
  `TopologicalSpace.isAbsoluteExtensorForCompactZeroDim_of_complete_metric`: absolute extensors
  for compact Hausdorff zero-dimensional spaces.
- `TopologicalSpace.IsAbsoluteExtensorForZeroDim`,
  `TopologicalSpace.isAbsoluteExtensorForZeroDim_def`,
  `TopologicalSpace.isAbsoluteExtensorForZeroDim_iff`,
  `TopologicalSpace.IsAbsoluteExtensorForZeroDim.to_compact`,
  `TopologicalSpace.IsAbsoluteExtensorForZeroDim.of_homeomorph`,
  `TopologicalSpace.isAbsoluteExtensorForZeroDim_pi`,
  `TopologicalSpace.isAbsoluteExtensorForZeroDim_bool`,
  `TopologicalSpace.isAbsoluteExtensorForZeroDim_pi_bool`: absolute extensors for spaces of
  covering dimension at most $0$.
- `TopologicalSpace.exists_nontrivial_clopen_refinement_cantor`,
  `TopologicalSpace.exists_nontrivial_selection_cantor`: non-vacuity witnesses on
  $\mathbb{N} \to \mathrm{Bool}$.

## References

* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

section LowerHemicontinuous

/-- Pointwise open-neighborhood characterization of lower hemicontinuous set-valued maps. -/
theorem lowerHemicontinuous_iff_forall {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Φ : X → Set Y} :
    LowerHemicontinuous Φ ↔
      ∀ x : X, ∀ y ∈ Φ x, ∀ U : Set Y, IsOpen U → y ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ x' ∈ V, (Φ x' ∩ U).Nonempty := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  refine ⟨fun h x y hyΦ U hUo hyU ↦
    ⟨{x' : X | (Φ x' ∩ U).Nonempty}, h U hUo, ⟨y, hyΦ, hyU⟩, fun _ hx' ↦ hx'⟩, fun h U hUo ↦ ?_⟩
  refine isOpen_iff_forall_mem_open.mpr fun x ⟨y, hyΦ, hyU⟩ ↦ ?_
  obtain ⟨V, hVo, hxV, hVU⟩ := h x y hyΦ U hUo hyU
  exact ⟨V, hVU, hVo, hxV⟩

/-- A closed-interval set-valued map $x \mapsto [a(x), b(x)]$ with continuous endpoints satisfying
$a(x) < b(x)$ everywhere is lower hemicontinuous. -/
theorem lowerHemicontinuous_Icc_of_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hab : ∀ x : X, a x < b x) :
    LowerHemicontinuous (fun x ↦ Set.Icc (a x) (b x)) := by
  rw [lowerHemicontinuous_iff_forall]
  intro x y hy U hUo hyU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo y hyU
  let δ : ℝ := min ε ((b x - a x) / 2) / 2
  have hba : 0 < (b x - a x) / 2 := half_pos (sub_pos.mpr (hab x))
  have hδ_pos : 0 < δ := half_pos (lt_min hε hba)
  have hδ_lt_ε : δ < ε := (half_lt_self (lt_min hε hba)).trans_le (min_le_left _ _)
  have hδ_lt_ba : δ < (b x - a x) / 2 :=
    (half_lt_self (lt_min hε hba)).trans_le (min_le_right _ _)
  let z : ℝ := if y ≤ (a x + b x) / 2 then y + δ else y - δ
  have hz_mem : a x < z ∧ z < b x := by
    dsimp only [z]
    split_ifs with hym
    · exact ⟨hy.1.trans_lt (lt_add_of_pos_right y hδ_pos), by linarith⟩
    · have hym' : (a x + b x) / 2 < y := lt_of_not_ge hym
      exact ⟨by linarith, (sub_lt_self y hδ_pos).trans_le hy.2⟩
  have hzU : z ∈ U := hball <| Metric.mem_ball.mpr <| by
    dsimp only [z]
    split_ifs with hym
    · simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_ε
    · simpa [Real.dist_eq, abs_neg, abs_of_pos hδ_pos] using hδ_lt_ε
  refine ⟨a ⁻¹' Set.Iio z ∩ b ⁻¹' Set.Ioi z,
    (isOpen_Iio.preimage ha).inter (isOpen_Ioi.preimage hb), hz_mem, fun x' hx' ↦ ?_⟩
  exact ⟨z, ⟨hx'.1.le, hx'.2.le⟩, hzU⟩

end LowerHemicontinuous

section ClopenRefinements

/-- Every open cover of a paracompact Hausdorff space of Lebesgue covering dimension at most $0$
admits a precise pairwise disjoint clopen refinement covering the space. -/
theorem exists_disjoint_clopen_refinement_of_coveringDim_zero {X ι : Type*}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (hdim : HasCoveringDimLE X 0)
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ W : ι → Set X,
      (∀ i, IsClopen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ (⋃ i, W i) = univ ∧
        Pairwise (Disjoint on W) := by
  classical
  have hnorm : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  have hultra : UltranormalSpace X := hasCoveringDimLE_zero_iff_ultranormalSpace.mp hdim
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := precise_refinement U hUo hUcov
  choose ix hix using fun x : X ↦ mem_iUnion.mp (hVcov ▸ mem_univ x)
  choose G hGo hxG hGcl using fun x : X ↦
    normal_exists_closure_subset (isClosed_singleton (x := x)) (hVo (ix x))
      (singleton_subset_iff.mpr (hix x))
  have hGcov : (⋃ x : X, G x) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxG x (mem_singleton x)⟩
  obtain ⟨H, hHo, hHcov, hHlf, hHG⟩ := precise_refinement G hGo hGcov
  let F : ι → Set X := fun i ↦ ⋃ (x : X) (_ : ix x = i), closure (H x)
  have hFc (i : ι) : IsClosed (F i) := by
    have hF_eq : F i = ⋃ x : {x : X // ix x = i}, closure (H x.val) := by
      ext y; simp [F]
    rw [hF_eq]
    exact (hHlf.closure.comp_injective Subtype.val_injective).isClosed_iUnion
      fun _ ↦ isClosed_closure
  have hFV (i : ι) : F i ⊆ V i := by
    intro y hy
    simp only [F, mem_iUnion, exists_prop] at hy
    rcases hy with ⟨x, rfl, hyH⟩
    exact hGcl x ((closure_mono (hHG x)) hyH)
  have hFcov : (⋃ i, F i) = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨x, hxH⟩ := mem_iUnion.mp (hHcov ▸ mem_univ y)
    exact mem_iUnion.mpr ⟨ix x, mem_iUnion₂.mpr ⟨x, rfl, subset_closure hxH⟩⟩
  choose C hCc hFC hCdisj using fun i : ι ↦
    hultra.exists_isClopen_of_disjoint (hFc i) (hVo i).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hFV i))
  have hCV (i : ι) : C i ⊆ V i := Set.disjoint_compl_right_iff_subset.mp (hCdisj i)
  have hClf : LocallyFinite C := hVlf.subset hCV
  have hCcov : (⋃ i, C i) = univ :=
    eq_univ_of_subset (iUnion_mono hFC) hFcov
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let W : ι → Set X := fun i ↦ C i \ ⋃ (j : ι) (_ : j < i), C j
  have hW_clopen (i : ι) : IsClopen (W i) := by
    let S : Set X := ⋃ (j : ι) (_ : j < i), C j
    have hSo : IsOpen S := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hCc j).isOpen
    have hSc : IsClosed S := by
      have hS_eq : S = ⋃ j : {j : ι // j < i}, C j.val := by ext y; simp [S]
      rw [hS_eq]
      exact (hClf.comp_injective Subtype.val_injective).isClosed_iUnion fun j ↦ (hCc j.val).isClosed
    exact (hCc i).diff ⟨hSc, hSo⟩
  refine ⟨W, hW_clopen, fun i ↦ sdiff_subset.trans ((hCV i).trans (hVU i)), ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    have hne : {i : ι | x ∈ C i}.Nonempty := mem_iUnion.mp (hCcov ▸ mem_univ x)
    obtain ⟨i₀, hxi₀, hmin⟩ := wellFounded_lt.has_min {i : ι | x ∈ C i} hne
    refine mem_iUnion.mpr ⟨i₀, hxi₀, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj hxCj
    exact hmin j hxCj hj
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (mem_iUnion₂.mpr ⟨j, hlt, hxj.1⟩)

/-- Every open cover of a compact Hausdorff zero-dimensional space admits a precise pairwise
disjoint clopen refinement covering the space. -/
theorem exists_disjoint_clopen_refinement_of_compact_zeroDimensional {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ W : ι → Set X,
      (∀ i, IsClopen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ (⋃ i, W i) = univ ∧
        Pairwise (Disjoint on W) :=
  exists_disjoint_clopen_refinement_of_coveringDim_zero
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X) U hUo hUcov

end ClopenRefinements

section MichaelSelection

private lemma exists_continuous_of_isOpen_cover {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] (hdim : HasCoveringDimLE X 0) [TopologicalSpace Y]
    {U : Y → Set X} (hUo : ∀ y, IsOpen (U y)) (hUcov : (⋃ y, U y) = univ) :
    ∃ f : C(X, Y), ∀ x : X, x ∈ U (f x) := by
  obtain ⟨W, hWc, hWU, hWcov, hWdisj⟩ :=
    exists_disjoint_clopen_refinement_of_coveringDim_zero hdim U hUo hUcov
  let f₀ : X → Y := fun x ↦ Classical.choose (mem_iUnion.mp (hWcov ▸ mem_univ x))
  have hf₀_mem (x : X) : x ∈ W (f₀ x) :=
    Classical.choose_spec (mem_iUnion.mp (hWcov ▸ mem_univ x))
  have hf₀_unique (x : X) {y : Y} (hy : x ∈ W y) : f₀ x = y := by
    by_contra hne
    exact Set.disjoint_left.mp (hWdisj hne) (hf₀_mem x) hy
  have hf₀_cont : Continuous f₀ := by
    refine continuous_def.mpr fun s _ ↦ ?_
    have hpre : f₀ ⁻¹' s = ⋃ y ∈ s, W y := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun h ↦ ⟨f₀ x, h, hf₀_mem x⟩, fun ⟨y, hys, hxy⟩ ↦ (hf₀_unique x hxy).symm ▸ hys⟩
    rw [hpre]
    exact isOpen_biUnion fun y _ ↦ (hWc y).isOpen
  exact ⟨⟨f₀, hf₀_cont⟩, fun x ↦ hWU (f₀ x) (hf₀_mem x)⟩

/-- **Michael's zero-dimensional selection theorem** (complete metric codomain): every nonempty,
closed-valued, lower semicontinuous set-valued map from a paracompact Hausdorff space of Lebesgue
covering dimension at most $0$ into a complete metric space admits a continuous selection. -/
theorem exists_continuous_selection_of_lowerHemicontinuous
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hdim : HasCoveringDimLE X 0) [MetricSpace Y] [CompleteSpace Y]
    {Φ : X → Set Y} (hΦ_lsc : LowerHemicontinuous Φ)
    (hΦ_ne : ∀ x : X, (Φ x).Nonempty) (hΦ_closed : ∀ x : X, IsClosed (Φ x)) :
    ∃ φ : C(X, Y), ∀ x : X, φ x ∈ Φ x := by
  let P (n : ℕ) :=
    {f : C(X, Y) // ∀ x : X, (Φ x ∩ Metric.ball (f x) ((1 / 2 : ℝ) ^ n)).Nonempty}
  have hbase_ex : Nonempty (P 0) := by
    let U : Y → Set X := fun y ↦ {x : X | (Φ x ∩ Metric.ball y ((1 / 2 : ℝ) ^ 0)).Nonempty}
    have hUo : ∀ y, IsOpen (U y) := fun y ↦
      lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΦ_lsc _ Metric.isOpen_ball
    have hUcov : (⋃ y, U y) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hyΦ⟩ := hΦ_ne x
      exact mem_iUnion.mpr ⟨y, y, hyΦ, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨f, hf⟩ := exists_continuous_of_isOpen_cover hdim hUo hUcov
    exact ⟨⟨f, hf⟩⟩
  let base : P 0 := Classical.choice hbase_ex
  let stepFn (n : ℕ) (p : P n) :
      {q : P (n + 1) // ∀ x : X, dist (q.val x) (p.val x) < (1 / 2 : ℝ) ^ n} := by
    let U : Y → Set X := fun y ↦
      p.val ⁻¹' Metric.ball y ((1 / 2 : ℝ) ^ n) ∩
        {x : X | (Φ x ∩ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1))).Nonempty}
    have hUo : ∀ y, IsOpen (U y) := fun y ↦
      (Metric.isOpen_ball.preimage p.val.continuous).inter
        (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΦ_lsc _ Metric.isOpen_ball)
    have hUcov : (⋃ y, U y) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hyΦ, hyball⟩ := p.property x
      exact mem_iUnion.mpr ⟨y, Metric.mem_ball_comm.mp hyball, y, hyΦ,
        Metric.mem_ball_self (by positivity)⟩
    exact Classical.indefiniteDescription _ <| by
      obtain ⟨f', hf'⟩ := exists_continuous_of_isOpen_cover hdim hUo hUcov
      refine ⟨⟨f', fun x ↦ (hf' x).2⟩, fun x ↦ ?_⟩
      exact Metric.mem_ball_comm.mp (hf' x).1
  let seq : ∀ n : ℕ, P n := Nat.rec base fun n prev ↦ (stepFn n prev).val
  let g : ℕ → C(X, Y) := fun n ↦ (seq n).val
  have hg_step (n : ℕ) (x : X) : dist (g n x) (g (n + 1) x) ≤ (1 / 2 : ℝ) ^ n := by
    rw [dist_comm]
    exact ((stepFn n (seq n)).property x).le
  have hcauchy (x : X) : CauchySeq (fun n ↦ g n x) :=
    cauchySeq_of_dist_le_of_summable (fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ hg_step n x)
      summable_geometric_two
  choose φ₀ hφ₀_lim using fun x : X ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hdist_le (n : ℕ) (x : X) : dist (φ₀ x) (g n x) ≤ (1 / 2 : ℝ) ^ n * 2 := by
    rw [dist_comm]
    have hbound := dist_le_tsum_of_dist_le_of_tendsto (fun k ↦ (1 / 2 : ℝ) ^ k)
      (fun k ↦ hg_step k x) summable_geometric_two (hφ₀_lim x) n
    have htsum : (∑' m : ℕ, (1 / 2 : ℝ) ^ (n + m)) = (1 / 2 : ℝ) ^ n * 2 := by
      simp_rw [pow_add, summable_geometric_two.tsum_mul_left, tsum_geometric_two]
    exact htsum ▸ hbound
  have hunif : TendstoUniformly (fun n x ↦ g n x) φ₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * 2) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const 2
    filter_upwards [htend (Iio_mem_nhds hε)] with n hn x
    exact (hdist_le n x).trans_lt hn
  have hφ₀_cont : Continuous φ₀ :=
    hunif.continuous (Frequently.of_forall fun n ↦ (g n).continuous)
  refine ⟨⟨φ₀, hφ₀_cont⟩, fun x ↦ ?_⟩
  choose y hyΦ hyball using fun n : ℕ ↦ (seq n).property x
  have hy_lim : Tendsto y atTop (𝓝 (φ₀ x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hpow (Iio_mem_nhds (half_pos hε)),
      (Metric.tendsto_nhds.mp (hφ₀_lim x)) (ε / 2) (half_pos hε)] with n hn₁ hn₂
    calc dist (y n) (φ₀ x) ≤ dist (y n) (g n x) + dist (g n x) (φ₀ x) := dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ n + ε / 2 := add_lt_add (Metric.mem_ball.mp (hyball n)) hn₂
      _ < ε / 2 + ε / 2 := add_lt_add_left hn₁ (ε / 2)
      _ = ε := add_halves ε
  exact (hΦ_closed x).mem_of_tendsto hy_lim (Filter.Eventually.of_forall hyΦ)

/-- **Michael's zero-dimensional selection theorem** (completely metrizable codomain): every
nonempty, closed-valued, lower semicontinuous set-valued map from a paracompact Hausdorff space
of Lebesgue covering dimension at most $0$ into a completely metrizable space admits a continuous
selection. -/
theorem exists_continuous_selection_of_isCompletelyMetrizableSpace
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hdim : HasCoveringDimLE X 0) [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y]
    {Φ : X → Set Y} (hΦ_lsc : LowerHemicontinuous Φ)
    (hΦ_ne : ∀ x : X, (Φ x).Nonempty) (hΦ_closed : ∀ x : X, IsClosed (Φ x)) :
    ∃ φ : C(X, Y), ∀ x : X, φ x ∈ Φ x := by
  let := upgradeIsCompletelyMetrizable Y
  exact exists_continuous_selection_of_lowerHemicontinuous hdim hΦ_lsc hΦ_ne hΦ_closed

/-- **Michael's zero-dimensional selection theorem** (compact zero-dimensional domain): every
nonempty, closed-valued, lower semicontinuous set-valued map from a compact Hausdorff
zero-dimensional space into a completely metrizable space admits a continuous selection. -/
theorem exists_continuous_selection_compact_zeroDimensional
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y]
    {Φ : X → Set Y} (hΦ_lsc : LowerHemicontinuous Φ)
    (hΦ_ne : ∀ x : X, (Φ x).Nonempty) (hΦ_closed : ∀ x : X, IsClosed (Φ x)) :
    ∃ φ : C(X, Y), ∀ x : X, φ x ∈ Φ x :=
  exists_continuous_selection_of_isCompletelyMetrizableSpace
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X) hΦ_lsc hΦ_ne hΦ_closed

/-- **Closed-subset selection extension**: any continuous partial selection $f : C(s, Y)$ on a
closed subset $s \subseteq X$ of a paracompact Hausdorff space of covering dimension at most $0$
for a nonempty, closed-valued, lower semicontinuous map $\Phi : X \to \mathcal{P}(Y)$ into a
completely metrizable space extends to a global continuous selection $\varphi : C(X, Y)$. -/
theorem exists_continuous_selection_extend
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hdim : HasCoveringDimLE X 0) [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y]
    {Φ : X → Set Y} (hΦ_lsc : LowerHemicontinuous Φ)
    (hΦ_ne : ∀ x : X, (Φ x).Nonempty) (hΦ_closed : ∀ x : X, IsClosed (Φ x))
    {s : Set X} (hs : IsClosed s) {f : C(s, Y)} (hf : ∀ x : s, f x ∈ Φ x.val) :
    ∃ φ : C(X, Y), (∀ x : X, φ x ∈ Φ x) ∧ φ.restrict s = f := by
  classical
  let := upgradeIsCompletelyMetrizable Y
  let Ψ : X → Set Y := fun x ↦ if hx : x ∈ s then {f ⟨x, hx⟩} else Φ x
  have hΨ_ne (x : X) : (Ψ x).Nonempty := by
    dsimp only [Ψ]
    split_ifs with hx
    · exact ⟨f ⟨x, hx⟩, rfl⟩
    · exact hΦ_ne x
  have hΨ_closed (x : X) : IsClosed (Ψ x) := by
    dsimp only [Ψ]
    split_ifs with hx
    · exact isClosed_singleton
    · exact hΦ_closed x
  have hΨ_lsc : LowerHemicontinuous Ψ := by
    rw [lowerHemicontinuous_iff_forall]
    intro x y hy U hUo hyU
    by_cases hx : x ∈ s
    · have hy_eq : y = f ⟨x, hx⟩ := by
        rw [show Ψ x = {f ⟨x, hx⟩} from dite_eq_left hx] at hy
        exact mem_singleton_iff.mp hy
      obtain ⟨V₁, hV₁o, hV₁s⟩ := isOpen_induced_iff.mp (hUo.preimage f.continuous)
      have hxV₁ : x ∈ V₁ := by
        change (⟨x, hx⟩ : s) ∈ Subtype.val ⁻¹' V₁
        rw [hV₁s]
        change f ⟨x, hx⟩ ∈ U
        exact hy_eq ▸ hyU
      obtain ⟨V₂, hV₂o, hxV₂, hV₂U⟩ :=
        lowerHemicontinuous_iff_forall.mp hΦ_lsc x y (hy_eq ▸ hf ⟨x, hx⟩) U hUo hyU
      refine ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hxV₁, hxV₂⟩, fun x' ⟨hx'₁, hx'₂⟩ ↦ ?_⟩
      by_cases hx' : x' ∈ s
      · have hmem : (⟨x', hx'⟩ : s) ∈ f ⁻¹' U := by rw [← hV₁s]; exact hx'₁
        exact ⟨f ⟨x', hx'⟩, by rw [show Ψ x' = {f ⟨x', hx'⟩} from dite_eq_left hx']; rfl, hmem⟩
      · rw [show Ψ x' = Φ x' from dite_eq_right hx']
        exact hV₂U x' hx'₂
    · have hyΦ : y ∈ Φ x := by
        rwa [show Ψ x = Φ x from dite_eq_right hx] at hy
      obtain ⟨V, hVo, hxV, hVU⟩ :=
        lowerHemicontinuous_iff_forall.mp hΦ_lsc x y hyΦ U hUo hyU
      refine ⟨V ∩ sᶜ, hVo.inter hs.isOpen_compl, ⟨hxV, hx⟩, fun x' ⟨hx'V, hx's⟩ ↦ ?_⟩
      rw [show Ψ x' = Φ x' from dite_eq_right hx's]
      exact hVU x' hx'V
  obtain ⟨φ, hφ⟩ :=
    exists_continuous_selection_of_lowerHemicontinuous hdim hΨ_lsc hΨ_ne hΨ_closed
  refine ⟨φ, fun x ↦ ?_, ContinuousMap.ext fun x ↦ ?_⟩
  · have hx := hφ x
    by_cases hxs : x ∈ s
    · rw [show Ψ x = {f ⟨x, hxs⟩} from dite_eq_left hxs] at hx
      exact (mem_singleton_iff.mp hx).symm ▸ hf ⟨x, hxs⟩
    · rwa [show Ψ x = Φ x from dite_eq_right hxs] at hx
  · have hx := hφ x.val
    rw [show Ψ x.val = {f x} from dite_eq_left x.property] at hx
    exact mem_singleton_iff.mp hx

end MichaelSelection

section AbsoluteExtensorZeroDim

universe v w

/-- A topological space $Y$ in `Type v` is an *absolute extensor for compact Hausdorff
zero-dimensional spaces* if every continuous map $f : C(s, Y)$ defined on a closed subset $s$ of
a compact Hausdorff zero-dimensional space $Z$ in `Type w` extends to $F : C(Z, Y)$. -/
def IsAbsoluteExtensorForCompactZeroDim (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
    (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f

/-- Definitional unfolding of `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`. -/
theorem isAbsoluteExtensorForCompactZeroDim_def (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y =
      ∀ (Z : Type w) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
        (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f :=
  propext Iff.rfl

/-- Equivalence characterization of `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`. -/
@[simp]
theorem isAbsoluteExtensorForCompactZeroDim_iff (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y ↔
      ∀ (Z : Type w) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
        (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f :=
  iff_of_eq (isAbsoluteExtensorForCompactZeroDim_def Y)

/-- Homeomorphisms preserve `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`. -/
theorem IsAbsoluteExtensorForCompactZeroDim.of_homeomorph {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAbsoluteExtensorForCompactZeroDim.{v, w} X) (e : X ≃ₜ Y) :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y := by
  intro Z _ _ _ _ s hs f
  obtain ⟨F, hF⟩ := hX Z s hs (e.symm.toContinuousMap.comp f)
  refine ⟨e.toContinuousMap.comp F, ContinuousMap.ext fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hF x
  simpa [ContinuousMap.restrict_apply] using congrArg e hx

/-- Binary Cartesian products preserve `TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`. -/
theorem IsAbsoluteExtensorForCompactZeroDim.prod {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAbsoluteExtensorForCompactZeroDim.{v, w} X)
    (hY : IsAbsoluteExtensorForCompactZeroDim.{v, w} Y) :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} (X × Y) := by
  intro Z _ _ _ _ s hs f
  obtain ⟨F₁, hF₁⟩ := hX Z s hs ((ContinuousMap.fst : C(X × Y, X)).comp f)
  obtain ⟨F₂, hF₂⟩ := hY Z s hs ((ContinuousMap.snd : C(X × Y, Y)).comp f)
  refine ⟨F₁.prodMk F₂, ContinuousMap.ext fun x ↦ Prod.ext ?_ ?_⟩
  · simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun hF₁ x
  · simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun hF₂ x

/-- Arbitrary indexed Cartesian products preserve
`TopologicalSpace.IsAbsoluteExtensorForCompactZeroDim`. -/
theorem isAbsoluteExtensorForCompactZeroDim_pi {ι : Type*} {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsAbsoluteExtensorForCompactZeroDim.{v, w} (Y i)) :
    IsAbsoluteExtensorForCompactZeroDim.{_, w} (∀ i, Y i) := by
  intro Z _ _ _ _ s hs f
  choose F hF using fun i ↦ hY i Z s hs ⟨fun x ↦ f x i, (continuous_apply i).comp f.continuous⟩
  refine ⟨⟨fun z i ↦ F i z, continuous_pi fun i ↦ (F i).continuous⟩,
    ContinuousMap.ext fun x ↦ funext fun i ↦ ?_⟩
  simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun (hF i) x

/-- The discrete two-point space `Bool` is an absolute extensor for compact Hausdorff
zero-dimensional spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_bool :
    IsAbsoluteExtensorForCompactZeroDim.{0, w} Bool := by
  intro Z _ _ _ _ s hs f
  exact ContinuousMap.exists_restrict_eq_of_discrete hs.isCompact f

/-- Every Cantor cube `A → Bool` is an absolute extensor for compact Hausdorff zero-dimensional
spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_pi_bool (A : Type v) :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} (A → Bool) :=
  isAbsoluteExtensorForCompactZeroDim_pi fun _ ↦ isAbsoluteExtensorForCompactZeroDim_bool

/-- Every nonempty completely metrizable space is an absolute extensor for compact Hausdorff
zero-dimensional spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_of_isCompletelyMetrizableSpace
    (Y : Type v) [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y] [Nonempty Y] :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y := by
  intro Z _ _ _ _ s hs f
  have hdim : HasCoveringDimLE Z 0 :=
    hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace Z
  obtain ⟨F, -, hF⟩ := exists_continuous_selection_extend hdim
    (LowerHemicontinuous.const : LowerHemicontinuous (fun _ : Z ↦ (Set.univ : Set Y)))
    (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isClosed_univ) hs (f := f) (fun _ ↦ trivial)
  exact ⟨F, hF⟩

/-- Every nonempty complete metric space is an absolute extensor for compact Hausdorff
zero-dimensional spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_of_complete_metric
    (Y : Type v) [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y :=
  isAbsoluteExtensorForCompactZeroDim_of_isCompletelyMetrizableSpace Y

/-- A topological space $Y$ in `Type v` is an *absolute extensor for zero-dimensional spaces* if
every continuous map $f : C(s, Y)$ on a closed subset $s$ of a topological space $Z$ in `Type w`
of Lebesgue covering dimension at most $0$ extends to $F : C(Z, Y)$. -/
def IsAbsoluteExtensorForZeroDim (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] (_ : HasCoveringDimLE Z 0)
    (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f

/-- Definitional unfolding of `TopologicalSpace.IsAbsoluteExtensorForZeroDim`. -/
theorem isAbsoluteExtensorForZeroDim_def (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteExtensorForZeroDim.{v, w} Y =
      ∀ (Z : Type w) [TopologicalSpace Z] (_ : HasCoveringDimLE Z 0)
        (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f :=
  propext Iff.rfl

/-- Equivalence characterization of `TopologicalSpace.IsAbsoluteExtensorForZeroDim`. -/
@[simp]
theorem isAbsoluteExtensorForZeroDim_iff (Y : Type v) [TopologicalSpace Y] :
    IsAbsoluteExtensorForZeroDim.{v, w} Y ↔
      ∀ (Z : Type w) [TopologicalSpace Z] (_ : HasCoveringDimLE Z 0)
        (s : Set Z), IsClosed s → ∀ f : C(s, Y), ∃ F : C(Z, Y), F.restrict s = f :=
  iff_of_eq (isAbsoluteExtensorForZeroDim_def Y)

/-- Every absolute extensor for spaces of covering dimension at most $0$ is an absolute extensor
for compact Hausdorff zero-dimensional spaces. -/
theorem IsAbsoluteExtensorForZeroDim.to_compact {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteExtensorForZeroDim.{v, w} Y) :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y := fun Z _ _ _ _ s hs f ↦
  hY Z (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace Z) s hs f

/-- Homeomorphisms preserve `TopologicalSpace.IsAbsoluteExtensorForZeroDim`. -/
theorem IsAbsoluteExtensorForZeroDim.of_homeomorph {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAbsoluteExtensorForZeroDim.{v, w} X) (e : X ≃ₜ Y) :
    IsAbsoluteExtensorForZeroDim.{v, w} Y := by
  intro Z _ hdim s hs f
  obtain ⟨F, hF⟩ := hX Z hdim s hs (e.symm.toContinuousMap.comp f)
  refine ⟨e.toContinuousMap.comp F, ContinuousMap.ext fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hF x
  simpa [ContinuousMap.restrict_apply] using congrArg e hx

/-- Arbitrary indexed Cartesian products preserve
`TopologicalSpace.IsAbsoluteExtensorForZeroDim`. -/
theorem isAbsoluteExtensorForZeroDim_pi {ι : Type*} {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsAbsoluteExtensorForZeroDim.{v, w} (Y i)) :
    IsAbsoluteExtensorForZeroDim.{_, w} (∀ i, Y i) := by
  intro Z _ hdim s hs f
  choose F hF using fun i ↦
    hY i Z hdim s hs ⟨fun x ↦ f x i, (continuous_apply i).comp f.continuous⟩
  refine ⟨⟨fun z i ↦ F i z, continuous_pi fun i ↦ (F i).continuous⟩,
    ContinuousMap.ext fun x ↦ funext fun i ↦ ?_⟩
  simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun (hF i) x

/-- The discrete two-point space `Bool` is an absolute extensor for all spaces of Lebesgue
covering dimension at most $0$. -/
theorem isAbsoluteExtensorForZeroDim_bool :
    IsAbsoluteExtensorForZeroDim.{0, w} Bool := by
  classical
  intro Z _ hdim s hs f
  have hultra : UltranormalSpace Z := hasCoveringDimLE_zero_iff_ultranormalSpace.mp hdim
  let T : Set Z := Subtype.val '' {x : s | f x = true}
  let F : Set Z := Subtype.val '' {x : s | f x = false}
  have hTc : IsClosed T := hs.isClosedEmbedding_subtypeVal.isClosedMap _
    ((isClosed_discrete ({true} : Set Bool)).preimage f.continuous)
  have hFc : IsClosed F := hs.isClosedEmbedding_subtypeVal.isClosedMap _
    ((isClosed_discrete ({false} : Set Bool)).preimage f.continuous)
  have hdisj : Disjoint T F := Set.disjoint_left.mpr fun z ⟨x₁, hx₁, hzx₁⟩ ⟨x₂, hx₂, hzx₂⟩ ↦ by
    have hx_eq : x₁ = x₂ := Subtype.ext (hzx₁.trans hzx₂.symm)
    exact Bool.false_ne_true (hx₂.symm.trans (hx_eq ▸ hx₁))
  obtain ⟨U, hUc, hTU, hUF⟩ := hultra.exists_isClopen_of_disjoint hTc hFc hdisj
  have hcont : Continuous (fun z : Z ↦ decide (z ∈ U)) := by
    rw [continuous_iff_isClosed]
    intro S _
    have hpre : (fun z : Z ↦ decide (z ∈ U)) ⁻¹' S =
        (if true ∈ S then U else ∅) ∪ (if false ∈ S then Uᶜ else ∅) := by
      ext z
      by_cases hz : z ∈ U <;> simp [hz]
    rw [hpre]
    exact IsClosed.union (by split_ifs; exacts [hUc.isClosed, isClosed_empty])
      (by split_ifs; exacts [hUc.compl.isClosed, isClosed_empty])
  refine ⟨⟨fun z ↦ decide (z ∈ U), hcont⟩, ContinuousMap.ext fun x ↦ ?_⟩
  change decide (x.val ∈ U) = f x
  cases hfx : f x
  · exact decide_eq_false (fun hxU ↦ Set.disjoint_left.mp hUF hxU ⟨x, hfx, rfl⟩)
  · exact decide_eq_true (hTU ⟨x, hfx, rfl⟩)

/-- Every Cantor cube `A → Bool` is an absolute extensor for all spaces of Lebesgue covering
dimension at most $0$. -/
theorem isAbsoluteExtensorForZeroDim_pi_bool (A : Type v) :
    IsAbsoluteExtensorForZeroDim.{v, w} (A → Bool) :=
  isAbsoluteExtensorForZeroDim_pi fun _ ↦ isAbsoluteExtensorForZeroDim_bool

end AbsoluteExtensorZeroDim

section Witnesses

private noncomputable def cantorReal (x : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if x n then (1 / 3 : ℝ) ^ n else 0

private lemma cantorReal_apply (x : ℕ → Bool) :
    cantorReal x = ∑' n : ℕ, if x n then (1 / 3 : ℝ) ^ n else 0 :=
  rfl

private lemma continuous_cantorReal : Continuous cantorReal := by
  refine continuous_tsum (fun n ↦ ?_)
    (summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)) fun n x ↦ ?_
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 / 3 : ℝ) ^ n else 0)).comp (continuous_apply n)
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp only [norm_zero]; positivity

private lemma cantorReal_ne : cantorReal (fun _ ↦ false) ≠ cantorReal (fun _ ↦ true) := by
  have h0 : cantorReal (fun _ ↦ false) = 0 := by simp [cantorReal_apply]
  have h1 : 0 < cantorReal (fun _ ↦ true) := by
    have hsum : Summable fun n : ℕ ↦ (1 / 3 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hterm := hsum.le_tsum 0 fun n _ ↦ by positivity
    simpa [cantorReal_apply] using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 / 3 : ℝ) ^ 0) hterm
  exact (h0 ▸ h1).ne

/-- Non-vacuity witness for precise pairwise disjoint clopen refinements on the Cantor space
$\mathbb{N} \to \mathrm{Bool}$ for an overlapping open cover. -/
theorem exists_nontrivial_clopen_refinement_cantor :
    ∃ U : Bool → Set (ℕ → Bool),
      (∀ b, IsOpen (U b) ∧ (U b).Nonempty) ∧
      (U true ∩ U false).Nonempty ∧
      (⋃ b, U b) = univ ∧
      ∃ W : Bool → Set (ℕ → Bool),
        (∀ b, IsClopen (W b)) ∧ (∀ b, W b ⊆ U b) ∧ (⋃ b, W b) = univ ∧
          Pairwise (Disjoint on W) := by
  let U : Bool → Set (ℕ → Bool) := fun b ↦
    (fun x ↦ x 0) ⁻¹' ({b} : Set Bool) ∪ (fun x ↦ x 1) ⁻¹' ({b} : Set Bool)
  have hUo (b : Bool) : IsOpen (U b) :=
    ((isOpen_discrete {b}).preimage (continuous_apply 0)).union
      ((isOpen_discrete {b}).preimage (continuous_apply 1))
  have hUcov : (⋃ b, U b) = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨x 0, Or.inl rfl⟩
  have hW := exists_disjoint_clopen_refinement_of_compact_zeroDimensional U hUo hUcov
  refine ⟨U, fun b ↦ ⟨hUo b, ⟨fun _ ↦ b, Or.inl rfl⟩⟩,
    ⟨fun n ↦ n == 0, Or.inl rfl, Or.inr rfl⟩, hUcov, hW⟩

/-- Non-vacuity witness for Michael's zero-dimensional selection theorem on the Cantor space
$\mathbb{N} \to \mathrm{Bool}$ with non-singleton, non-constant closed interval fibers in
$\mathbb{R}$. -/
theorem exists_nontrivial_selection_cantor :
    ∃ Φ : (ℕ → Bool) → Set ℝ,
      (∀ x : ℕ → Bool, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧
        ∃ y₁ ∈ Φ x, ∃ y₂ ∈ Φ x, y₁ ≠ y₂) ∧
      (∃ x₁ x₂ : ℕ → Bool, Φ x₁ ≠ Φ x₂) ∧
      LowerHemicontinuous Φ ∧
      ∃ φ : C(ℕ → Bool, ℝ), ∀ x : ℕ → Bool, φ x ∈ Φ x := by
  let Φ : (ℕ → Bool) → Set ℝ := fun x ↦ Set.Icc (cantorReal x) (cantorReal x + 1)
  have hΦ_lsc : LowerHemicontinuous Φ :=
    lowerHemicontinuous_Icc_of_continuous continuous_cantorReal
      (continuous_cantorReal.add continuous_const) fun x ↦ lt_add_one (cantorReal x)
  have hΦ_ne (x : ℕ → Bool) : (Φ x).Nonempty := ⟨cantorReal x, le_rfl, (lt_add_one _).le⟩
  have hΦ_closed (x : ℕ → Bool) : IsClosed (Φ x) := isClosed_Icc
  obtain ⟨φ, hφ⟩ := exists_continuous_selection_compact_zeroDimensional hΦ_lsc hΦ_ne hΦ_closed
  refine ⟨Φ, fun x ↦ ⟨hΦ_ne x, hΦ_closed x, cantorReal x, ⟨le_rfl, (lt_add_one _).le⟩,
    cantorReal x + 1, ⟨(lt_add_one _).le, le_rfl⟩, (lt_add_one _).ne⟩,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩, hΦ_lsc, φ, hφ⟩
  have heq : cantorReal (fun _ ↦ false) = sInf (Φ (fun _ ↦ false)) :=
    (csInf_Icc (lt_add_one _).le).symm
  have heq' : cantorReal (fun _ ↦ true) = sInf (Φ (fun _ ↦ true)) :=
    (csInf_Icc (lt_add_one _).le).symm
  exact cantorReal_ne (heq.trans (congrArg sInf h) |>.trans heq'.symm)

end Witnesses

end TopologicalSpace
