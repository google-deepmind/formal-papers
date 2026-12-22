/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.FarthestPointClustering
public import PaperLib.Topology.MetricSpace.WeakMetric
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Minimax-Diameter Clustering and Multiplicative Log-Ratio Metrics

This module develops finite cluster diameters, Gonzalez's farthest-point-first (FPF)
`2`-approximation algorithm for minimax-diameter `K`-clustering on arbitrary pseudometric spaces
(factored onto `Optimization.pointSetDist`, `Optimization.coveringRadius`,
`Optimization.farthestPointStep`, `Optimization.farthestPointSeq`, and
`Optimization.farthestPointCenters` in
`PaperLib.Optimization.Combinatorial.FarthestPointClustering`),
and the logarithmic Chebyshev metric bridge for coordinatewise multiplicative ratio clustering on
positive vectors, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cluster diameters and partition objectives**: `PaperLib.Metric.finsetDiam`,
   `PaperLib.Metric.IsFinsetPartition`, and `PaperLib.Metric.maxClusterDiam`, together with
   nonnegativity, monotonicity, singleton and empty evaluation, and center-radius diameter bounds
   (`PaperLib.Metric.finsetDiam_le_two_mul_of_dist_le`).
2. **Gonzalez's Farthest-Point-First `2`-approximation**: `PaperLib.Metric.pointFinsetDist`,
   `PaperLib.Metric.farthestPointFrom`, `PaperLib.Metric.fpfCenter`,
   `PaperLib.Metric.fpfPrefixSet`, `PaperLib.Metric.fpfCoveringRadius`,
   `PaperLib.Metric.fpfAssign`, and `PaperLib.Metric.fpfPartition`, bridged to
   `PaperLib.Optimization.Combinatorial.FarthestPointClustering`, together with partition
   validity (`PaperLib.Metric.isFinsetPartition_fpfPartition`), covering-radius diameter upper
   bound (`PaperLib.Metric.maxClusterDiam_fpfPartition_le_two_mul_radius`), pigeonhole lower bound
   (`PaperLib.Metric.fpfCoveringRadius_le_maxClusterDiam`), and Gonzalez's `2`-approximation
   theorem (`PaperLib.Metric.maxClusterDiam_fpfPartition_le_two_mul`).
3. **Multiplicative ratio clustering, log-ratio bridge, and sharpness**:
   `PaperLib.Optimization.pairwiseMaxRatio`, `PaperLib.Optimization.clusterMaxRatio`,
   `PaperLib.Optimization.LogRatioPoint`, `PaperLib.Optimization.logRatioPseudoMetric`,
   `PaperLib.Optimization.logRatioMetric`, `PaperLib.Optimization.maxClusterRatio`,
   `PaperLib.Optimization.fpfRatioPartition`, logarithmic Chebyshev metric equivalence
   (`PaperLib.Optimization.pairwiseMaxRatio_eq_exp_symLogSupRatio`,
   `PaperLib.Optimization.pairwiseMaxRatio_mul_triangle`,
   `PaperLib.Optimization.clusterMaxRatio_eq_sup_div_inf`), FPF logarithmic and affine-log bounds
   (`PaperLib.Optimization.log_maxClusterRatio_fpf_le_two_mul`,
   `PaperLib.Optimization.maxClusterRatio_fpf_le_sq`,
   `PaperLib.Optimization.maxClusterOneAddLogRatio_fpf_le`), and sharpness counterexamples
   (`PaperLib.Optimization.exists_pairwiseMaxRatio_not_triangle`,
   `PaperLib.Optimization.exists_fpfRatioPartition_gt_two_mul`).

## Main definitions

* `PaperLib.Metric.finsetDiam`, `PaperLib.Metric.IsFinsetPartition`,
  `PaperLib.Metric.maxClusterDiam`: finite cluster diameter, `K`-partition predicate, and maximum
  cluster diameter objective.
* `PaperLib.Metric.pointFinsetDist`, `PaperLib.Metric.farthestPointFrom`,
  `PaperLib.Metric.fpfCenter`, `PaperLib.Metric.fpfPrefixSet`,
  `PaperLib.Metric.fpfCoveringRadius`, `PaperLib.Metric.fpfAssign`,
  `PaperLib.Metric.fpfPartition`: Gonzalez's farthest-point-first greedy `K`-clustering
  algorithm.
* `PaperLib.Optimization.pairwiseMaxRatio`, `PaperLib.Optimization.clusterMaxRatio`,
  `PaperLib.Optimization.LogRatioPoint`, `PaperLib.Optimization.logRatioPseudoMetric`,
  `PaperLib.Optimization.logRatioMetric`, `PaperLib.Optimization.maxClusterRatio`,
  `PaperLib.Optimization.fpfRatioPartition`: multiplicative coordinatewise ratio objectives and
  logarithmic Chebyshev pseudometric/metric wrappers.

## Main results

* `PaperLib.Metric.finsetDiam_le_two_mul_of_dist_le`: center-radius factor-`2` cluster diameter
  bound.
* `PaperLib.Metric.isFinsetPartition_fpfPartition`,
  `PaperLib.Metric.maxClusterDiam_fpfPartition_le_two_mul`: partition validity and Gonzalez's
  `2`-approximation theorem for minimax-diameter clustering.
* `PaperLib.Optimization.pairwiseMaxRatio_eq_exp_symLogSupRatio`,
  `PaperLib.Optimization.pairwiseMaxRatio_mul_triangle`,
  `PaperLib.Optimization.clusterMaxRatio_eq_sup_div_inf`,
  `PaperLib.Optimization.log_clusterMaxRatio_eq_finsetDiam`,
  `PaperLib.Optimization.log_maxClusterRatio_eq_maxClusterDiam`: exact logarithmic Chebyshev
  bridge.
* `PaperLib.Optimization.isFinsetPartition_fpfRatioPartition`,
  `PaperLib.Optimization.log_maxClusterRatio_fpf_le_two_mul`,
  `PaperLib.Optimization.maxClusterRatio_fpf_le_sq`,
  `PaperLib.Optimization.maxClusterOneAddLogRatio_fpf_le`: FPF partition validity and
  logarithmic/multiplicative performance guarantees.
* `PaperLib.Optimization.exists_pairwiseMaxRatio_not_triangle`,
  `PaperLib.Optimization.exists_fpfRatioPartition_gt_two_mul`: sharpness counterexamples for
  additive triangle failure and raw-ratio `2`-approximation failure.

## References

* T. F. Gonzalez, "Clustering to minimize the maximum intercluster distance", *Theoretical
  Computer Science* **38** (1985), 293–306, `doi:10.1016/0304-3975(85)90224-5`.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics **21**, Springer, Berlin, 2012,
  `doi:10.1007/3-540-29297-7`.
* G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  New York, 1988, `doi:10.1002/9781118627372`.
* Guillermo Gallego, Gerardo Berbeglia, *Bounds and Heuristics for Multi-Product Personalized
  Pricing*, arXiv:2102.03038 (2021) (source licensed under CC BY 4.0).

## Tags

clustering, minimax diameter, farthest-point-first, approximation algorithm, log-ratio metric
-/

public section

open Finset

namespace PaperLib

namespace Metric

/-! ### 1. Finite Cluster Diameters and Partition Objectives -/

section ClusterDiam

variable {α : Type*} [PseudoMetricSpace α]

/-- The diameter `max_{x, y ∈ C} dist x y` of a finite subset `C : Finset α` (equal to `0` when
`C` is empty). -/
@[expose] noncomputable def finsetDiam (C : Finset α) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ C, ∃ y ∈ C, r = dist x y }

/-- Definitional formula for `PaperLib.Metric.finsetDiam`. -/
theorem finsetDiam_def (C : Finset α) :
    finsetDiam C = sSup { r : ℝ | ∃ x ∈ C, ∃ y ∈ C, r = dist x y } := rfl

private lemma bddAbove_distSet (C : Finset α) :
    BddAbove { r : ℝ | ∃ x ∈ C, ∃ y ∈ C, r = dist x y } := by
  classical
  have hsub : { r : ℝ | ∃ x ∈ C, ∃ y ∈ C, r = dist x y } ⊆
      ((C ×ˢ C).image (fun xy : α × α ↦ dist xy.1 xy.2) : Set ℝ) := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  exact (Finset.bddAbove _).mono hsub

/-- Nonnegativity of `PaperLib.Metric.finsetDiam` for any finite subset `C : Finset α`. -/
theorem finsetDiam_nonneg (C : Finset α) : 0 ≤ finsetDiam C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [finsetDiam_def]
  · exact le_csSup (bddAbove_distSet C) ⟨x, hx, x, hx, (dist_self x).symm⟩

/-- Every pair of elements in `C` has distance at most `finsetDiam C`. -/
theorem dist_le_finsetDiam {C : Finset α} {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    dist x y ≤ finsetDiam C :=
  le_csSup (bddAbove_distSet C) ⟨x, hx, y, hy, rfl⟩

/-- Upper bound on `PaperLib.Metric.finsetDiam C` from a uniform pairwise distance bound on
nonempty `C`. -/
theorem finsetDiam_le {C : Finset α} (hC : C.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ M) : finsetDiam C ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hC
  exact csSup_le ⟨dist x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, y, hy, hEq⟩ ↦
    hEq ▸ hM x hx y hy

/-- Attainment of `PaperLib.Metric.finsetDiam C` by a pair `(x, y)` in `C` when `C` is
nonempty. -/
theorem exists_mem_finsetDiam_eq {C : Finset α} (hC : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, finsetDiam C = dist x y := by
  classical
  let img : Finset ℝ := (C ×ˢ C).image (fun xy : α × α ↦ dist xy.1 xy.2)
  have himg : img.Nonempty := (hC.product hC).image _
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image img id himg
  rcases Finset.mem_image.mp hr with ⟨⟨x, y⟩, hxy, rfl⟩
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  refine ⟨x, hx, y, hy, le_antisymm ?_ (dist_le_finsetDiam hx hy)⟩
  exact finsetDiam_le hC fun u hu v hv ↦
    hmax (dist u v) (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)

/-- The diameter of the empty finset is `0`. -/
@[simp]
theorem finsetDiam_empty : finsetDiam (∅ : Finset α) = 0 := by
  simp [finsetDiam_def]

/-- The diameter of a singleton `{x}` is `0`. -/
@[simp, grind =]
theorem finsetDiam_singleton (x : α) : finsetDiam ({x} : Finset α) = 0 := by
  refine le_antisymm (finsetDiam_le (Finset.singleton_nonempty x) fun u hu v hv ↦ ?_)
    (finsetDiam_nonneg {x})
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]

/-- Subset monotonicity of `PaperLib.Metric.finsetDiam`. -/
@[gcongr]
theorem finsetDiam_mono {C₁ C₂ : Finset α} (hsub : C₁ ⊆ C₂) :
    finsetDiam C₁ ≤ finsetDiam C₂ := by
  rcases C₁.eq_empty_or_nonempty with rfl | hC₁
  · simpa [finsetDiam_def] using finsetDiam_nonneg C₂
  · exact finsetDiam_le hC₁ fun x hx y hy ↦ dist_le_finsetDiam (hsub hx) (hsub hy)

/-- If every point of `C` lies within distance `R` of a center `c`, then `finsetDiam C ≤ 2 * R`. -/
theorem finsetDiam_le_two_mul_of_dist_le {C : Finset α} (c : α) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∀ x ∈ C, dist x c ≤ R) : finsetDiam C ≤ 2 * R := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa [finsetDiam_def] using mul_nonneg zero_le_two hR
  · refine finsetDiam_le hC fun x hx y hy ↦ ?_
    calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = dist x c + dist y c := by rw [dist_comm c y]
      _ ≤ R + R := add_le_add (hdist x hx) (hdist y hy)
      _ = 2 * R := by ring

end ClusterDiam

section PartitionObjective

variable {α : Type*}

/-- Predicate asserting that `P : Finset (Finset α)` is a partition of `S : Finset α` into at most
`K` nonempty pairwise-disjoint clusters. -/
@[expose] def IsFinsetPartition (S : Finset α) (K : ℕ) (P : Finset (Finset α)) : Prop :=
  P.card ≤ K ∧ (∀ C ∈ P, C.Nonempty) ∧ (∀ C ∈ P, C ⊆ S) ∧
    (∀ x ∈ S, ∃ C ∈ P, x ∈ C) ∧ (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂)

/-- Definitional expansion of `PaperLib.Metric.IsFinsetPartition`. -/
theorem isFinsetPartition_def (S : Finset α) (K : ℕ) (P : Finset (Finset α)) :
    IsFinsetPartition S K P ↔
      P.card ≤ K ∧ (∀ C ∈ P, C.Nonempty) ∧ (∀ C ∈ P, C ⊆ S) ∧
        (∀ x ∈ S, ∃ C ∈ P, x ∈ C) ∧ (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Metric.IsFinsetPartition`. -/
theorem isFinsetPartition_iff {S : Finset α} {K : ℕ} {P : Finset (Finset α)} :
    IsFinsetPartition S K P ↔
      P.card ≤ K ∧ (∀ C ∈ P, C.Nonempty) ∧ (∀ C ∈ P, C ⊆ S) ∧
        (∀ x ∈ S, ∃ C ∈ P, x ∈ C) ∧ (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) :=
  Iff.rfl

/-- The number of clusters of a valid `K`-partition is at most `K`. -/
theorem IsFinsetPartition.card_le {S : Finset α} {K : ℕ} {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) : P.card ≤ K :=
  hP.1

/-- Every cluster in a valid `K`-partition is nonempty. -/
theorem IsFinsetPartition.nonempty_of_mem {S : Finset α} {K : ℕ} {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) {C : Finset α} (hC : C ∈ P) : C.Nonempty :=
  hP.2.1 C hC

/-- Every cluster in a valid `K`-partition of `S` is a subset of `S`. -/
theorem IsFinsetPartition.subset_of_mem {S : Finset α} {K : ℕ} {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) {C : Finset α} (hC : C ∈ P) : C ⊆ S :=
  hP.2.2.1 C hC

/-- Every element of `S` belongs to some cluster in a valid `K`-partition of `S`. -/
theorem IsFinsetPartition.exists_mem {S : Finset α} {K : ℕ} {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) {x : α} (hx : x ∈ S) : ∃ C ∈ P, x ∈ C :=
  hP.2.2.2.1 x hx

/-- Distinct clusters in a valid `K`-partition are disjoint. -/
theorem IsFinsetPartition.disjoint {S : Finset α} {K : ℕ} {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) {C₁ C₂ : Finset α} (hC₁ : C₁ ∈ P) (hC₂ : C₂ ∈ P)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ :=
  hP.2.2.2.2 C₁ hC₁ C₂ hC₂ hne

/-- The maximum cluster diameter `max_{C ∈ P} finsetDiam C` of a cluster family `P` (equal to `0`
when `P` is empty). -/
@[expose] noncomputable def maxClusterDiam [PseudoMetricSpace α] (P : Finset (Finset α)) : ℝ :=
  sSup { r : ℝ | ∃ C ∈ P, r = finsetDiam C }

/-- Definitional formula for `PaperLib.Metric.maxClusterDiam`. -/
theorem maxClusterDiam_def [PseudoMetricSpace α] (P : Finset (Finset α)) :
    maxClusterDiam P = sSup { r : ℝ | ∃ C ∈ P, r = finsetDiam C } := rfl

private lemma bddAbove_clusterDiamSet [PseudoMetricSpace α] (P : Finset (Finset α)) :
    BddAbove { r : ℝ | ∃ C ∈ P, r = finsetDiam C } := by
  classical
  have hsub : { r : ℝ | ∃ C ∈ P, r = finsetDiam C } ⊆
      (P.image finsetDiam : Set ℝ) := by
    rintro r ⟨C, hC, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  exact (Finset.bddAbove _).mono hsub

/-- Nonnegativity of `PaperLib.Metric.maxClusterDiam`. -/
theorem maxClusterDiam_nonneg [PseudoMetricSpace α] (P : Finset (Finset α)) :
    0 ≤ maxClusterDiam P := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨C, hC⟩
  · simp [maxClusterDiam_def]
  · exact (finsetDiam_nonneg C).trans
      (le_csSup (bddAbove_clusterDiamSet P) ⟨C, hC, rfl⟩)

/-- The maximum cluster diameter of the empty family is `0`. -/
@[simp]
theorem maxClusterDiam_empty [PseudoMetricSpace α] :
    maxClusterDiam (∅ : Finset (Finset α)) = 0 := by
  simp [maxClusterDiam_def]

/-- Every cluster `C ∈ P` has diameter at most `maxClusterDiam P`. -/
theorem finsetDiam_le_maxClusterDiam [PseudoMetricSpace α] {P : Finset (Finset α)} {C : Finset α}
    (hC : C ∈ P) : finsetDiam C ≤ maxClusterDiam P :=
  le_csSup (bddAbove_clusterDiamSet P) ⟨C, hC, rfl⟩

/-- Upper bound on `PaperLib.Metric.maxClusterDiam P` from a uniform cluster diameter bound. -/
theorem maxClusterDiam_le [PseudoMetricSpace α] {P : Finset (Finset α)} {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ C ∈ P, finsetDiam C ≤ M) : maxClusterDiam P ≤ M := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
  · simpa [maxClusterDiam_def] using hM
  · exact csSup_le ⟨finsetDiam C₀, C₀, hC₀, rfl⟩ fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ hP C hC

end PartitionObjective

/-! ### 2. Gonzalez's Farthest-Point-First 2-Approximation -/

section GonzalezFPF

variable {α : Type*} [PseudoMetricSpace α]

/-- Distance `min_{c ∈ T} dist x c` from a point `x` to a nonempty finite center set `T`
(factored onto `Optimization.pointSetDist`). -/
@[expose] noncomputable def pointFinsetDist (x : α) (T : Finset α) (hT : T.Nonempty) : ℝ :=
  let _ := hT
  _root_.Optimization.pointSetDist dist x T

/-- Definitional formula for `PaperLib.Metric.pointFinsetDist`. -/
theorem pointFinsetDist_def (x : α) (T : Finset α) (hT : T.Nonempty) :
    pointFinsetDist x T hT = T.inf' hT (fun c ↦ dist x c) := by
  simpa [pointFinsetDist] using _root_.Optimization.pointSetDist_of_nonempty dist x hT

/-- Bridge identifying `PaperLib.Metric.pointFinsetDist` with `Optimization.pointSetDist`. -/
theorem pointFinsetDist_eq_pointSetDist (x : α) (T : Finset α) (hT : T.Nonempty) :
    pointFinsetDist x T hT = _root_.Optimization.pointSetDist dist x T := rfl

/-- `pointFinsetDist x T hT ≤ dist x c` for every center `c ∈ T`. -/
theorem pointFinsetDist_le {x : α} {T : Finset α} (_hT : T.Nonempty) {c : α} (hc : c ∈ T) :
    pointFinsetDist x T _hT ≤ dist x c :=
  _root_.Optimization.pointSetDist_le_of_mem hc

/-- Every nonempty finite center set `T` contains a nearest center realizing `pointFinsetDist`. -/
theorem exists_mem_pointFinsetDist_eq (x : α) (T : Finset α) (hT : T.Nonempty) :
    ∃ c ∈ T, pointFinsetDist x T hT = dist x c :=
  _root_.Optimization.exists_mem_pointSetDist_eq hT

/-- Nonnegativity of `PaperLib.Metric.pointFinsetDist`. -/
theorem pointFinsetDist_nonneg (x : α) (T : Finset α) (hT : T.Nonempty) :
    0 ≤ pointFinsetDist x T hT :=
  _root_.Optimization.pointSetDist_nonneg (fun _ _ ↦ dist_nonneg) x T

/-- Antitonicity of `pointFinsetDist x T` with respect to enlarging the center set `T`. -/
theorem pointFinsetDist_anti (x : α) {T₁ T₂ : Finset α} (hT₁ : T₁.Nonempty) (_hT₂ : T₂.Nonempty)
    (hsub : T₁ ⊆ T₂) : pointFinsetDist x T₂ _hT₂ ≤ pointFinsetDist x T₁ hT₁ :=
  _root_.Optimization.pointSetDist_antitone hsub hT₁

/-- A point in `S` maximizing `pointFinsetDist · T hT`
(factored onto `Optimization.farthestPointStep`). -/
@[expose] noncomputable def farthestPointFrom (S : Finset α) (hS : S.Nonempty) (T : Finset α)
    (hT : T.Nonempty) : α :=
  let _ := hT
  _root_.Optimization.farthestPointStep dist hS T

/-- Bridge identifying `PaperLib.Metric.farthestPointFrom` with
`Optimization.farthestPointStep`. -/
theorem farthestPointFrom_eq_farthestPointStep (S : Finset α) (hS : S.Nonempty) (T : Finset α)
    (hT : T.Nonempty) :
    farthestPointFrom S hS T hT = _root_.Optimization.farthestPointStep dist hS T := rfl

/-- `farthestPointFrom S hS T hT` belongs to `S`. -/
theorem farthestPointFrom_mem (S : Finset α) (hS : S.Nonempty) (T : Finset α) (_hT : T.Nonempty) :
    farthestPointFrom S hS T _hT ∈ S :=
  _root_.Optimization.farthestPointStep_mem hS T

/-- Maximality of `farthestPointFrom S hS T hT` over all points of `S`. -/
theorem le_pointFinsetDist_farthestPointFrom (S : Finset α) (hS : S.Nonempty) (T : Finset α)
    (hT : T.Nonempty) {x : α} (hx : x ∈ S) :
    pointFinsetDist x T hT ≤ pointFinsetDist (farthestPointFrom S hS T hT) T hT := by
  calc pointFinsetDist x T hT
      ≤ _root_.Optimization.coveringRadius dist S T :=
        _root_.Optimization.pointSetDist_le_coveringRadius hx
    _ = pointFinsetDist (farthestPointFrom S hS T hT) T hT :=
        (_root_.Optimization.pointSetDist_farthestPointStep_eq hS T).symm

/-- The `t`-th center selected by Gonzalez's Farthest-Point-First (FPF) procedure on `S` starting
at `c₀` (factored onto `Optimization.farthestPointSeq`). -/
@[expose] noncomputable def fpfCenter [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) : ℕ → α :=
  let _ := ‹DecidableEq α›
  _root_.Optimization.farthestPointSeq dist id hS c₀

/-- Initial FPF center equation `fpfCenter S hS c₀ 0 = c₀`. -/
@[simp, grind =]
theorem fpfCenter_zero [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α) :
    fpfCenter S hS c₀ 0 = c₀ :=
  _root_.Optimization.farthestPointSeq_zero dist id hS c₀

/-- Bridge identifying `PaperLib.Metric.fpfCenter` with `Optimization.farthestPointSeq`. -/
theorem fpfCenter_eq_farthestPointSeq [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) (t : ℕ) :
    fpfCenter S hS c₀ t = _root_.Optimization.farthestPointSeq dist id hS c₀ t := rfl

/-- The set `{fpfCenter S hS c₀ r | r < k}` of the first `k` FPF centers
(factored onto `Optimization.farthestPointCenters`). -/
@[expose] noncomputable def fpfPrefixSet [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (k : ℕ) : Finset α :=
  let _ := ‹DecidableEq α›
  _root_.Optimization.farthestPointCenters dist id hS c₀ k

/-- Definitional formula for `PaperLib.Metric.fpfPrefixSet`. -/
theorem fpfPrefixSet_def [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α) (k : ℕ) :
    fpfPrefixSet S hS c₀ k = (Finset.range k).image (fpfCenter S hS c₀) :=
  _root_.Optimization.farthestPointCenters_eq_image_range dist id hS c₀ k

/-- Bridge identifying `PaperLib.Metric.fpfPrefixSet` with
`Optimization.farthestPointCenters`. -/
theorem fpfPrefixSet_eq_farthestPointCenters [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) (k : ℕ) :
    fpfPrefixSet S hS c₀ k = _root_.Optimization.farthestPointCenters dist id hS c₀ k := rfl

/-- Nonemptiness of `fpfPrefixSet S hS c₀ (t + 1)`. -/
theorem fpfPrefixSet_nonempty [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (t : ℕ) : (fpfPrefixSet S hS c₀ (t + 1)).Nonempty :=
  _root_.Optimization.farthestPointCenters_nonempty dist id hS c₀
    (Nat.succ_le_succ (Nat.zero_le t))

/-- Nonemptiness of `fpfPrefixSet S hS c₀ K` for `1 ≤ K`. -/
theorem fpfPrefixSet_nonempty_of_one_le [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    {K : ℕ} (hK : 1 ≤ K) : (fpfPrefixSet S hS c₀ K).Nonempty :=
  _root_.Optimization.farthestPointCenters_nonempty dist id hS c₀ hK

/-- Recursive step equation for `PaperLib.Metric.fpfCenter` in terms of
`PaperLib.Metric.fpfPrefixSet`. -/
theorem fpfCenter_succ [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α) (t : ℕ) :
    fpfCenter S hS c₀ (t + 1) =
      farthestPointFrom S hS (fpfPrefixSet S hS c₀ (t + 1))
        (fpfPrefixSet_nonempty S hS c₀ t) :=
  _root_.Optimization.farthestPointSeq_succ dist id hS c₀ t

/-- Every FPF center belongs to `S` provided the initial center `c₀` belongs to `S`. -/
theorem fpfCenter_mem [DecidableEq α] {S : Finset α} (hS : S.Nonempty) {c₀ : α} (hc₀ : c₀ ∈ S) :
    ∀ t : ℕ, fpfCenter S hS c₀ t ∈ S :=
  _root_.Optimization.farthestPointSeq_mem hS hc₀

/-- Covering radius `max_{x ∈ S} min_{c ∈ T_K} dist x c` of the `K`-center FPF set `T_K` on `S`
(factored onto `Optimization.coveringRadius`). -/
@[expose] noncomputable def fpfCoveringRadius [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) (K : ℕ) (hK : 1 ≤ K) : ℝ :=
  let _ := ‹DecidableEq α›
  let _ := hK
  _root_.Optimization.coveringRadius dist S
    (_root_.Optimization.farthestPointCenters dist id hS c₀ K)

/-- Bridge identifying `PaperLib.Metric.fpfCoveringRadius` with `Optimization.coveringRadius`. -/
theorem fpfCoveringRadius_eq_coveringRadius [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) (K : ℕ) (hK : 1 ≤ K) :
    fpfCoveringRadius S hS c₀ K hK =
      _root_.Optimization.coveringRadius dist S
        (_root_.Optimization.farthestPointCenters dist id hS c₀ K) := rfl

/-- Nonnegativity of `PaperLib.Metric.fpfCoveringRadius`. -/
theorem fpfCoveringRadius_nonneg [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (K : ℕ) (hK : 1 ≤ K) : 0 ≤ fpfCoveringRadius S hS c₀ K hK :=
  _root_.Optimization.coveringRadius_nonneg (fun _ _ ↦ dist_nonneg) S _

/-- Every point `x ∈ S` lies within `fpfCoveringRadius S hS c₀ K hK` of the first `K` centers. -/
theorem pointFinsetDist_le_fpfCoveringRadius [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) {K : ℕ} (hK : 1 ≤ K) {x : α} (hx : x ∈ S) :
    pointFinsetDist x (fpfPrefixSet S hS c₀ K) (fpfPrefixSet_nonempty_of_one_le S hS c₀ hK) ≤
      fpfCoveringRadius S hS c₀ K hK :=
  _root_.Optimization.pointSetDist_le_coveringRadius hx

/-- Pairwise separation of the first `K + 1` FPF centers: for `a < b ≤ K`,
`fpfCoveringRadius S hS c₀ K hK ≤ dist (fpfCenter S hS c₀ b) (fpfCenter S hS c₀ a)`. -/
theorem fpfCoveringRadius_le_dist [DecidableEq α] (S : Finset α) (hS : S.Nonempty) {c₀ : α}
    (_hc₀ : c₀ ∈ S) {K : ℕ} (hK : 1 ≤ K) {a b : ℕ} (hab : a < b) (hbK : b ≤ K) :
    fpfCoveringRadius S hS c₀ K hK ≤ dist (fpfCenter S hS c₀ b) (fpfCenter S hS c₀ a) :=
  _root_.Optimization.coveringRadius_farthestPointCenters_le_dist hS hK hab hbK

/-- Nearest FPF center assignment `fpfAssign S hS c₀ K hK x ∈ fpfPrefixSet S hS c₀ K`. -/
@[expose] noncomputable def fpfAssign [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (K : ℕ) (hK : 1 ≤ K) (x : α) : α :=
  Classical.choose (exists_mem_pointFinsetDist_eq x (fpfPrefixSet S hS c₀ K)
    (fpfPrefixSet_nonempty_of_one_le S hS c₀ hK))

/-- `fpfAssign S hS c₀ K hK x` belongs to `fpfPrefixSet S hS c₀ K`. -/
theorem fpfAssign_mem [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α) (K : ℕ)
    (hK : 1 ≤ K) (x : α) :
    fpfAssign S hS c₀ K hK x ∈ fpfPrefixSet S hS c₀ K :=
  (Classical.choose_spec (exists_mem_pointFinsetDist_eq x (fpfPrefixSet S hS c₀ K)
    (fpfPrefixSet_nonempty_of_one_le S hS c₀ hK))).1

/-- Distance to the assigned FPF center equals `pointFinsetDist`. -/
theorem dist_fpfAssign_eq [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α) (K : ℕ)
    (hK : 1 ≤ K) (x : α) :
    dist x (fpfAssign S hS c₀ K hK x) =
      pointFinsetDist x (fpfPrefixSet S hS c₀ K) (fpfPrefixSet_nonempty_of_one_le S hS c₀ hK) :=
  (Classical.choose_spec (exists_mem_pointFinsetDist_eq x (fpfPrefixSet S hS c₀ K)
    (fpfPrefixSet_nonempty_of_one_le S hS c₀ hK))).2.symm

/-- Every point `x ∈ S` lies within `fpfCoveringRadius S hS c₀ K hK` of `fpfAssign`. -/
theorem dist_fpfAssign_le_fpfCoveringRadius [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (c₀ : α) {K : ℕ} (hK : 1 ≤ K) {x : α} (hx : x ∈ S) :
    dist x (fpfAssign S hS c₀ K hK x) ≤ fpfCoveringRadius S hS c₀ K hK := by
  rw [dist_fpfAssign_eq]
  exact pointFinsetDist_le_fpfCoveringRadius S hS c₀ hK hx

/-- Gonzalez's Farthest-Point-First (FPF) `K`-clustering partition of `S`. -/
@[expose] noncomputable def fpfPartition [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (K : ℕ) (hK : 1 ≤ K) : Finset (Finset α) :=
  (S.image (fpfAssign S hS c₀ K hK)).image fun c ↦
    S.filter fun x ↦ fpfAssign S hS c₀ K hK x = c

/-- `PaperLib.Metric.fpfPartition` is a valid `K`-partition of `S` (`IsFinsetPartition S K`). -/
theorem isFinsetPartition_fpfPartition [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (c₀ : α)
    (K : ℕ) (hK : 1 ≤ K) : IsFinsetPartition S K (fpfPartition S hS c₀ K hK) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have himg : S.image (fpfAssign S hS c₀ K hK) ⊆ fpfPrefixSet S hS c₀ K := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
      exact fpfAssign_mem S hS c₀ K hK x
    calc (fpfPartition S hS c₀ K hK).card
        ≤ (S.image (fpfAssign S hS c₀ K hK)).card := Finset.card_image_le
      _ ≤ (fpfPrefixSet S hS c₀ K).card := Finset.card_le_card himg
      _ ≤ (Finset.range K).card := by rw [fpfPrefixSet_def]; exact Finset.card_image_le
      _ = K := Finset.card_range K
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
    exact Finset.filter_subset _ S
  · intro x hx
    refine ⟨S.filter (fun y ↦ fpfAssign S hS c₀ K hK y = fpfAssign S hS c₀ K hK x), ?_,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨c₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    rw [← h1, ← h2]

/-- Every FPF cluster has diameter at most `2 * fpfCoveringRadius`, so
`maxClusterDiam (fpfPartition S hS c₀ K hK) ≤ 2 * fpfCoveringRadius S hS c₀ K hK`. -/
theorem maxClusterDiam_fpfPartition_le_two_mul_radius [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) (c₀ : α) (K : ℕ) (hK : 1 ≤ K) :
    maxClusterDiam (fpfPartition S hS c₀ K hK) ≤ 2 * fpfCoveringRadius S hS c₀ K hK := by
  refine maxClusterDiam_le (mul_nonneg (by norm_num) (fpfCoveringRadius_nonneg S hS c₀ K hK))
    fun C hC ↦ ?_
  rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
  refine finsetDiam_le_two_mul_of_dist_le c (fpfCoveringRadius_nonneg S hS c₀ K hK) fun x hx ↦ ?_
  rcases Finset.mem_filter.mp hx with ⟨hxS, hxc⟩
  rw [← hxc]
  exact dist_fpfAssign_le_fpfCoveringRadius S hS c₀ hK hxS

/-- Pigeonhole lower bound: for any cover `P` of `S` by at most `K` clusters,
`fpfCoveringRadius S hS c₀ K hK ≤ maxClusterDiam P`. -/
theorem fpfCoveringRadius_le_maxClusterDiam [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    {c₀ : α} (hc₀ : c₀ ∈ S) {K : ℕ} (hK : 1 ≤ K) {P : Finset (Finset α)} (hcard : P.card ≤ K)
    (hcov : ∀ x ∈ S, ∃ C ∈ P, x ∈ C) :
    fpfCoveringRadius S hS c₀ K hK ≤ maxClusterDiam P := by
  refine _root_.Optimization.coveringRadius_farthestPointCenters_le_of_cover
    hS hc₀ hK hcard hcov ?_
  intro C hC x hx y hy _ _
  exact (dist_le_finsetDiam hy hx).trans (finsetDiam_le_maxClusterDiam hC)

/-- **Gonzalez's `2`-Approximation Theorem for Minimax-Diameter Clustering**: for any `K ≥ 1`, any
`c₀ ∈ S`, and any `K`-partition `P` of `S`,
`maxClusterDiam (fpfPartition S hS c₀ K hK) ≤ 2 * maxClusterDiam P`. -/
theorem maxClusterDiam_fpfPartition_le_two_mul [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    {c₀ : α} (hc₀ : c₀ ∈ S) (K : ℕ) (hK : 1 ≤ K) {P : Finset (Finset α)}
    (hP : IsFinsetPartition S K P) :
    maxClusterDiam (fpfPartition S hS c₀ K hK) ≤ 2 * maxClusterDiam P := by
  refine (maxClusterDiam_fpfPartition_le_two_mul_radius S hS c₀ K hK).trans ?_
  exact mul_le_mul_of_nonneg_left
    (fpfCoveringRadius_le_maxClusterDiam S hS hc₀ hK hP.1 hP.2.2.2.1) (by norm_num)

end GonzalezFPF

end Metric

/-! ### 3. Multiplicative Ratio Clustering and Log-Ratio Metric Bridge -/

namespace Optimization

section RatioBridge

variable {M N : Type*} [Fintype N] [Nonempty N]

/-- Coordinatewise pairwise maximum ratio
`D(j, l) = max_{i ∈ N} max(p j i, p l i) / min(p j i, p l i)` between two vectors
`p j, p l : N → ℝ`. -/
@[expose] noncomputable def pairwiseMaxRatio (p : M → N → ℝ) (j l : M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (p j i) (p l i) / min (p j i) (p l i)

/-- Definitional formula for `PaperLib.Optimization.pairwiseMaxRatio`. -/
theorem pairwiseMaxRatio_def (p : M → N → ℝ) (j l : M) :
    pairwiseMaxRatio p j l =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (p j i) (p l i) / min (p j i) (p l i) :=
  rfl

/-- Coordinatewise upper bound `max (p j i) (p l i) / min (p j i) (p l i) ≤ pairwiseMaxRatio`. -/
theorem div_le_pairwiseMaxRatio (p : M → N → ℝ) (j l : M) (i : N) :
    max (p j i) (p l i) / min (p j i) (p l i) ≤ pairwiseMaxRatio p j l :=
  Finset.le_sup' (fun k ↦ max (p j k) (p l k) / min (p j k) (p l k)) (Finset.mem_univ i)

private lemma max_div_min_eq_exp_abs_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max x y / min x y = Real.exp |Real.log (x / y)| := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_left hxy]
    have hlog : Real.log (x / y) ≤ 0 := Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr hxy)
    rw [abs_of_nonpos hlog, Real.exp_neg, Real.exp_log (div_pos hx hy), inv_div]
  · rw [max_eq_left hyx, min_eq_right hyx]
    have hlog : 0 ≤ Real.log (x / y) := Real.log_nonneg ((one_le_div hy).mpr hyx)
    rw [abs_of_nonneg hlog, Real.exp_log (div_pos hx hy)]

/-- Exact exponential identity
`pairwiseMaxRatio p j l = Real.exp (Metric.symLogSupRatio (p j) (p l) Set.univ)` for positive
vectors `p j, p l`. -/
theorem pairwiseMaxRatio_eq_exp_symLogSupRatio {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i)
    (j l : M) :
    pairwiseMaxRatio p j l =
      Real.exp (_root_.Metric.symLogSupRatio (p j) (p l) Set.univ) := by
  have hbdd₁ : BddAbove (_root_.Metric.ratioSet (p j) (p l) Set.univ) :=
    (Finset.univ.image fun i ↦ p j i / p l i).bddAbove.mono
      fun r ⟨i, _, hi⟩ ↦ hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hbdd₂ : BddAbove (_root_.Metric.ratioSet (p l) (p j) Set.univ) :=
    (Finset.univ.image fun i ↦ p l i / p j i).bddAbove.mono
      fun r ⟨i, _, hi⟩ ↦ hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [_root_.Metric.symLogSupRatio_eq_sSup_abs_log Set.univ_nonempty
    (fun i _ ↦ hp j i) (fun i _ ↦ hp l i) hbdd₁ hbdd₂]
  have hsup_eq : sSup ((fun i : N ↦ |Real.log (p j i / p l i)|) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : N ↦ |Real.log (p j i / p l i)|) := by
    have hbdd_abs : BddAbove ((fun i : N ↦ |Real.log (p j i / p l i)|) '' Set.univ) :=
      (Finset.univ.image fun i ↦ |Real.log (p j i / p l i)|).bddAbove.mono
        fun r ⟨i, _, hi⟩ ↦ hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine le_antisymm
      (csSup_le (Set.univ_nonempty.image _) fun r ⟨i, _, hi⟩ ↦
        hi ▸ Finset.le_sup' (fun k : N ↦ |Real.log (p j k / p l k)|) (Finset.mem_univ i))
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ le_csSup hbdd_abs ⟨i, Set.mem_univ i, rfl⟩)
  rw [hsup_eq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : N ↦ |Real.log (p j i / p l i)|) Finset.univ_nonempty
  have hmax_abs : Finset.univ.sup' Finset.univ_nonempty (fun i : N ↦ |Real.log (p j i / p l i)|) =
      |Real.log (p j i₀ / p l i₀)| :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hi₀ i (Finset.mem_univ i))
      (Finset.le_sup' (fun i : N ↦ |Real.log (p j i / p l i)|) (Finset.mem_univ i₀))
  rw [hmax_abs]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · rw [max_div_min_eq_exp_abs_log (hp j i) (hp l i)]
    exact Real.exp_le_exp.mpr (hi₀ i (Finset.mem_univ i))
  · rw [← max_div_min_eq_exp_abs_log (hp j i₀) (hp l i₀)]
    exact div_le_pairwiseMaxRatio p j l i₀

/-- `1 ≤ pairwiseMaxRatio p j l` for positive vectors. -/
theorem one_le_pairwiseMaxRatio {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i) (j l : M) :
    1 ≤ pairwiseMaxRatio p j l := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have h1 : 1 ≤ max (p j i₀) (p l i₀) / min (p j i₀) (p l i₀) :=
    (one_le_div (lt_min (hp j i₀) (hp l i₀))).mpr min_le_max
  exact h1.trans (div_le_pairwiseMaxRatio p j l i₀)

/-- Symmetry `pairwiseMaxRatio p j l = pairwiseMaxRatio p l j`. -/
theorem pairwiseMaxRatio_comm (p : M → N → ℝ) (j l : M) :
    pairwiseMaxRatio p j l = pairwiseMaxRatio p l j := by
  simp only [pairwiseMaxRatio_def, max_comm, min_comm]

/-- Multiplicative triangle inequality
`pairwiseMaxRatio p j r ≤ pairwiseMaxRatio p j l * pairwiseMaxRatio p l r` for positive vectors. -/
theorem pairwiseMaxRatio_mul_triangle {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i) (j l r : M) :
    pairwiseMaxRatio p j r ≤ pairwiseMaxRatio p j l * pairwiseMaxRatio p l r := by
  have hbdd : ∀ u v : M, BddAbove (_root_.Metric.ratioSet (p u) (p v) Set.univ) := fun u v ↦
    (Finset.univ.image fun i ↦ p u i / p v i).bddAbove.mono
      fun x ⟨i, _, hi⟩ ↦ hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [pairwiseMaxRatio_eq_exp_symLogSupRatio hp j r,
    pairwiseMaxRatio_eq_exp_symLogSupRatio hp j l,
    pairwiseMaxRatio_eq_exp_symLogSupRatio hp l r, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (_root_.Metric.symLogSupRatio_triangle Set.univ_nonempty
    (fun i _ ↦ hp j i) (fun i _ ↦ hp l i) (fun i _ ↦ hp r i)
    (hbdd j l) (hbdd l j) (hbdd l r) (hbdd r l))

/-- Multiplicative cluster ratio `ρ*(C) = max_{j, l ∈ C} pairwiseMaxRatio p j l` (equal to `1`
when `C` is empty). -/
@[expose] noncomputable def clusterMaxRatio (p : M → N → ℝ) (C : Finset M) : ℝ :=
  if h : C.Nonempty then
    (C ×ˢ C).sup' (h.product h) (fun jl ↦ pairwiseMaxRatio p jl.1 jl.2)
  else 1

/-- Definitional formula for `PaperLib.Optimization.clusterMaxRatio` on nonempty clusters `C`. -/
theorem clusterMaxRatio_eq_sup' {p : M → N → ℝ} {C : Finset M} (hC : C.Nonempty) :
    clusterMaxRatio p C =
      (C ×ˢ C).sup' (hC.product hC) (fun jl ↦ pairwiseMaxRatio p jl.1 jl.2) := by
  simp only [clusterMaxRatio, hC, ↓reduceDIte]

/-- `pairwiseMaxRatio p j l ≤ clusterMaxRatio p C` for `j, l ∈ C`. -/
theorem pairwiseMaxRatio_le_clusterMaxRatio (p : M → N → ℝ) {C : Finset M} {j l : M}
    (hj : j ∈ C) (hl : l ∈ C) : pairwiseMaxRatio p j l ≤ clusterMaxRatio p C := by
  have hC : C.Nonempty := ⟨j, hj⟩
  rw [clusterMaxRatio_eq_sup' hC]
  exact Finset.le_sup' (fun xy : M × M ↦ pairwiseMaxRatio p xy.1 xy.2)
    (Finset.mem_product.mpr ⟨hj, hl⟩ : (j, l) ∈ C ×ˢ C)

/-- `1 ≤ clusterMaxRatio p C` for positive vectors. -/
theorem one_le_clusterMaxRatio {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i) (C : Finset M) :
    1 ≤ clusterMaxRatio p C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp [clusterMaxRatio]
  · exact (one_le_pairwiseMaxRatio hp j j).trans (pairwiseMaxRatio_le_clusterMaxRatio p hj hj)

/-- Exact equivalence between the pairwise-ratio cluster diameter `clusterMaxRatio p C` and the
coordinatewise max-over-min ratio `max_{i ∈ N} (max_{j ∈ C} p j i) / (min_{j ∈ C} p j i)` on a
nonempty cluster `C`. -/
theorem clusterMaxRatio_eq_sup_div_inf {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i)
    {C : Finset M} (hC : C.Nonempty) :
    clusterMaxRatio p C =
      Finset.univ.sup' Finset.univ_nonempty fun i : N ↦
        C.sup' hC (fun j ↦ p j i) / C.inf' hC (fun j ↦ p j i) := by
  refine le_antisymm ?_ ?_
  · rw [clusterMaxRatio_eq_sup' hC]
    refine Finset.sup'_le (hC.product hC) _ fun jl hjl ↦ ?_
    rcases Finset.mem_product.mp hjl with ⟨hj, hl⟩
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hmax : max (p jl.1 i) (p jl.2 i) ≤ C.sup' hC (fun j ↦ p j i) :=
      max_le (Finset.le_sup' (fun j ↦ p j i) hj) (Finset.le_sup' (fun j ↦ p j i) hl)
    have hmin_pos : 0 < C.inf' hC (fun j ↦ p j i) :=
      (Finset.lt_inf'_iff hC).mpr fun j _ ↦ hp j i
    have hmin : C.inf' hC (fun j ↦ p j i) ≤ min (p jl.1 i) (p jl.2 i) :=
      le_min (Finset.inf'_le (fun j ↦ p j i) hj) (Finset.inf'_le (fun j ↦ p j i) hl)
    have hdiv₁ : max (p jl.1 i) (p jl.2 i) / min (p jl.1 i) (p jl.2 i) ≤
        C.sup' hC (fun j ↦ p j i) / min (p jl.1 i) (p jl.2 i) :=
      div_le_div_of_nonneg_right hmax (le_min (hp jl.1 i).le (hp jl.2 i).le)
    have hdiv₂ : C.sup' hC (fun j ↦ p j i) / min (p jl.1 i) (p jl.2 i) ≤
        C.sup' hC (fun j ↦ p j i) / C.inf' hC (fun j ↦ p j i) :=
      div_le_div_of_nonneg_left ((hp jl.1 i).le.trans (Finset.le_sup' (fun j ↦ p j i) hj))
        hmin_pos hmin
    exact (hdiv₁.trans hdiv₂).trans
      (Finset.le_sup' (fun k : N ↦ C.sup' hC (fun j ↦ p j k) / C.inf' hC (fun j ↦ p j k))
        (Finset.mem_univ i))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨jH, hjH, hmax⟩ := Finset.exists_max_image C (fun j ↦ p j i) hC
    obtain ⟨jL, hjL, hmin⟩ := Finset.exists_min_image C (fun j ↦ p j i) hC
    have hsup_eq : C.sup' hC (fun j ↦ p j i) = p jH i :=
      le_antisymm (Finset.sup'_le hC _ hmax) (Finset.le_sup' (fun j ↦ p j i) hjH)
    have hinf_eq : C.inf' hC (fun j ↦ p j i) = p jL i :=
      le_antisymm (Finset.inf'_le (fun j ↦ p j i) hjL) (Finset.le_inf' hC _ hmin)
    have hHL : p jL i ≤ p jH i := hmin jH hjH
    rw [hsup_eq, hinf_eq]
    calc p jH i / p jL i
        = max (p jH i) (p jL i) / min (p jH i) (p jL i) := by
          rw [max_eq_left hHL, min_eq_right hHL]
      _ ≤ pairwiseMaxRatio p jH jL := div_le_pairwiseMaxRatio p jH jL i
      _ ≤ clusterMaxRatio p C := pairwiseMaxRatio_le_clusterMaxRatio p hjH hjL

/-- Canonical logarithmic Chebyshev pseudometric space wrapper `LogRatioPoint p` for positive
vectors `p : M → N → ℝ`, equipped with distance
`dist j l = Metric.symLogSupRatio (p j) (p l) Set.univ`. -/
@[ext]
structure LogRatioPoint {M N : Type*} (p : M → N → ℝ) where
  /-- Underlying vector index. -/
  val : M

/-- Decidable equality on `LogRatioPoint p` inherited from `M`. -/
instance instDecidableEqLogRatioPoint {M N : Type*} [DecidableEq M] {p : M → N → ℝ} :
    DecidableEq (LogRatioPoint p) :=
  fun ⟨a⟩ ⟨b⟩ ↦ decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, LogRatioPoint.mk.inj⟩

/-- Pseudometric space instance on `LogRatioPoint p` induced by `Metric.symLogSupRatio`. -/
@[expose, instance_reducible]
noncomputable def logRatioPseudoMetric
    (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i) : PseudoMetricSpace (LogRatioPoint p) where
  dist x y := _root_.Metric.symLogSupRatio (p x.val) (p y.val) Set.univ
  dist_self x := by
    rw [_root_.Metric.symLogSupRatio_eq_max_logSupRatio,
      _root_.Metric.logSupRatio_self Set.univ_nonempty fun i _ ↦ (hp x.val i).ne', max_self]
  dist_comm x y := _root_.Metric.symLogSupRatio_comm (p x.val) (p y.val) Set.univ
  dist_triangle x y z :=
    have hbdd : ∀ u v : M, BddAbove (_root_.Metric.ratioSet (p u) (p v) Set.univ) := fun u v ↦
      (Finset.univ.image fun i ↦ p u i / p v i).bddAbove.mono
        fun r ⟨i, _, hi⟩ ↦ hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    _root_.Metric.symLogSupRatio_triangle Set.univ_nonempty
      (fun i _ ↦ hp x.val i) (fun i _ ↦ hp y.val i) (fun i _ ↦ hp z.val i)
      (hbdd x.val y.val) (hbdd y.val x.val) (hbdd y.val z.val) (hbdd z.val y.val)

/-- Distance formula in `logRatioPseudoMetric p hp`. -/
@[simp]
theorem dist_logRatioPseudoMetric (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i)
    (x y : LogRatioPoint p) :
    @dist (LogRatioPoint p) (logRatioPseudoMetric p hp).toDist x y =
      _root_.Metric.symLogSupRatio (p x.val) (p y.val) Set.univ :=
  rfl

/-- Metric space instance on `LogRatioPoint p` when `p : M → N → ℝ` is injective. -/
@[expose, instance_reducible]
noncomputable def logRatioMetric
    (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i) (hinj : Function.Injective p) :
    MetricSpace (LogRatioPoint p) :=
  let _ := logRatioPseudoMetric p hp
  have _ : T0Space (LogRatioPoint p) :=
    ⟨fun x y hinsep ↦ by
      have hdist : dist x y = 0 := _root_.Metric.inseparable_iff.mp hinsep
      have h1 : Real.exp (_root_.Metric.symLogSupRatio (p x.val) (p y.val) Set.univ) = 1 := by
        change Real.exp (dist x y) = 1
        rw [hdist, Real.exp_zero]
      rw [← pairwiseMaxRatio_eq_exp_symLogSupRatio hp x.val y.val] at h1
      ext
      apply hinj
      funext i
      have hle : max (p x.val i) (p y.val i) / min (p x.val i) (p y.val i) ≤ 1 :=
        (div_le_pairwiseMaxRatio p x.val y.val i).trans_eq h1
      have hmin_pos : 0 < min (p x.val i) (p y.val i) := lt_min (hp x.val i) (hp y.val i)
      have hmax_le : max (p x.val i) (p y.val i) ≤ min (p x.val i) (p y.val i) :=
        (div_le_one hmin_pos).mp hle
      exact le_antisymm ((le_max_left _ _).trans (hmax_le.trans (min_le_right _ _)))
        ((le_max_right _ _).trans (hmax_le.trans (min_le_left _ _)))⟩
  MetricSpace.ofT0PseudoMetricSpace (LogRatioPoint p)

/-- Maximum multiplicative cluster ratio `max_{C ∈ P} clusterMaxRatio p C` over a cluster
collection `P : Finset (Finset M)`. -/
@[expose] noncomputable def maxClusterRatio (p : M → N → ℝ) (P : Finset (Finset M)) : ℝ :=
  if h : P.Nonempty then P.sup' h (clusterMaxRatio p) else 1

/-- Definitional formula for `PaperLib.Optimization.maxClusterRatio` on nonempty `P`. -/
theorem maxClusterRatio_eq_sup' {p : M → N → ℝ} {P : Finset (Finset M)} (hP : P.Nonempty) :
    maxClusterRatio p P = P.sup' hP (clusterMaxRatio p) := by
  simp only [maxClusterRatio, hP, ↓reduceDIte]

/-- `1 ≤ maxClusterRatio p P` for positive vectors. -/
theorem one_le_maxClusterRatio {p : M → N → ℝ} (hp : ∀ m i, 0 < p m i) (P : Finset (Finset M)) :
    1 ≤ maxClusterRatio p P := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨C, hC⟩
  · simp [maxClusterRatio]
  · rw [maxClusterRatio_eq_sup' ⟨C, hC⟩]
    exact (one_le_clusterMaxRatio hp C).trans (Finset.le_sup' (clusterMaxRatio p) hC)

/-- Exact bridge relating `Real.log (clusterMaxRatio p C)` to `PaperLib.Metric.finsetDiam` in
`logRatioPseudoMetric p hp`. -/
theorem log_clusterMaxRatio_eq_finsetDiam [DecidableEq M] {p : M → N → ℝ}
    (hp : ∀ m i, 0 < p m i) (C : Finset M) :
    let _ := logRatioPseudoMetric p hp
    Real.log (clusterMaxRatio p C) =
      Metric.finsetDiam (C.image (LogRatioPoint.mk (p := p))) := by
  let _ := logRatioPseudoMetric p hp
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [clusterMaxRatio, Metric.finsetDiam_def]
  · have hCimg : (C.image (LogRatioPoint.mk (p := p))).Nonempty := hC.image _
    refine le_antisymm ?_ ?_
    · rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (one_le_clusterMaxRatio hp C)),
        clusterMaxRatio_eq_sup' hC]
      refine Finset.sup'_le (hC.product hC) _ fun jl hjl ↦ ?_
      rcases Finset.mem_product.mp hjl with ⟨hj, hl⟩
      rw [pairwiseMaxRatio_eq_exp_symLogSupRatio hp jl.1 jl.2]
      exact Real.exp_le_exp.mpr (Metric.dist_le_finsetDiam
        (Finset.mem_image_of_mem (LogRatioPoint.mk (p := p)) hj)
        (Finset.mem_image_of_mem (LogRatioPoint.mk (p := p)) hl))
    · refine Metric.finsetDiam_le hCimg fun x hx y hy ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
      change _root_.Metric.symLogSupRatio (p j) (p l) Set.univ ≤ Real.log (clusterMaxRatio p C)
      rw [← Real.exp_le_exp, ← pairwiseMaxRatio_eq_exp_symLogSupRatio hp j l,
        Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_clusterMaxRatio hp C))]
      exact pairwiseMaxRatio_le_clusterMaxRatio p hj hl

/-- Exact bridge relating `Real.log (maxClusterRatio p P)` to `PaperLib.Metric.maxClusterDiam` in
`logRatioPseudoMetric p hp`. -/
theorem log_maxClusterRatio_eq_maxClusterDiam [DecidableEq M] {p : M → N → ℝ}
    (hp : ∀ m i, 0 < p m i) (P : Finset (Finset M)) :
    let _ := logRatioPseudoMetric p hp
    Real.log (maxClusterRatio p P) =
      Metric.maxClusterDiam (P.image fun C ↦ C.image (LogRatioPoint.mk (p := p))) := by
  let _ := logRatioPseudoMetric p hp
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [maxClusterRatio, Metric.maxClusterDiam_def]
  · refine le_antisymm ?_ ?_
    · rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (one_le_maxClusterRatio hp P)),
        maxClusterRatio_eq_sup' hP]
      refine Finset.sup'_le hP _ fun C hC ↦ ?_
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_clusterMaxRatio hp C)),
        log_clusterMaxRatio_eq_finsetDiam (p := p) hp C]
      exact Real.exp_le_exp.mpr (Metric.finsetDiam_le_maxClusterDiam
        (Finset.mem_image_of_mem (fun C ↦ C.image (LogRatioPoint.mk (p := p))) hC))
    · refine Metric.maxClusterDiam_le
        (Real.log_nonneg (one_le_maxClusterRatio hp P)) fun D hD ↦ ?_
      rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
      rw [← log_clusterMaxRatio_eq_finsetDiam (p := p) hp C]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_clusterMaxRatio hp C))
        ((maxClusterRatio_eq_sup' (p := p) hP) ▸ Finset.le_sup' (clusterMaxRatio p) hC)

/-- Farthest-Point-First `K`-clustering on `M` under the logarithmic Chebyshev pseudometric
`logRatioPseudoMetric p hp`, returning a `K`-partition `Finset (Finset M)` of `Finset.univ`. -/
@[expose] noncomputable def fpfRatioPartition [Fintype M] [Nonempty M] [DecidableEq M]
    (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K) :
    Finset (Finset M) :=
  let _ := logRatioPseudoMetric p hp
  let S : Finset (LogRatioPoint p) := Finset.univ.image (LogRatioPoint.mk (p := p))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  (Metric.fpfPartition S hS ⟨j₀⟩ K hK).image (Finset.image LogRatioPoint.val)

private lemma image_mk_image_val {M N : Type*} [DecidableEq M] {p : M → N → ℝ}
    (D : Finset (LogRatioPoint p)) :
    (D.image LogRatioPoint.val).image (LogRatioPoint.mk (p := p)) = D := by
  ext ⟨x⟩
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨⟨y⟩, hy, rfl⟩, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, ⟨⟨x⟩, hx, rfl⟩, rfl⟩⟩

/-- `PaperLib.Optimization.fpfRatioPartition` is a valid `K`-partition of
`Finset.univ : Finset M`. -/
theorem isFinsetPartition_fpfRatioPartition [Fintype M] [Nonempty M] [DecidableEq M]
    (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K) :
    Metric.IsFinsetPartition (Finset.univ : Finset M) K (fpfRatioPartition p hp j₀ K hK) := by
  let _ := logRatioPseudoMetric p hp
  let S : Finset (LogRatioPoint p) := Finset.univ.image (LogRatioPoint.mk (p := p))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hFPF := Metric.isFinsetPartition_fpfPartition S hS ⟨j₀⟩ K hK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans hFPF.1
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
    exact (hFPF.2.1 D hD).image _
  · intro C _
    exact Finset.subset_univ C
  · intro j _
    obtain ⟨D, hD, hjD⟩ := hFPF.2.2.2.1 ⟨j⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact ⟨D.image LogRatioPoint.val, Finset.mem_image_of_mem _ hD, Finset.mem_image_of_mem _ hjD⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨D₂, hD₂, rfl⟩
    have hDne : D₁ ≠ D₂ := fun h ↦ hne (congrArg (Finset.image LogRatioPoint.val) h)
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    rcases Finset.mem_image.mp hj₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨x₂, hx₂, hxEq⟩
    have hxEq' : x₁ = x₂ := LogRatioPoint.ext hxEq.symm
    exact Finset.disjoint_left.mp (hFPF.2.2.2.2 D₁ hD₁ D₂ hD₂ hDne) hx₁ (hxEq' ▸ hx₂)

/-- Logarithmic `2`-approximation guarantee for `PaperLib.Optimization.fpfRatioPartition`:
`Real.log (maxClusterRatio p (fpfRatioPartition p hp j₀ K hK)) ≤ 2 * Real.log (maxClusterRatio p P)`
for any `K`-partition `P` of `Finset.univ`. -/
theorem log_maxClusterRatio_fpf_le_two_mul [Fintype M] [Nonempty M] [DecidableEq M]
    (p : M → N → ℝ) (hp : ∀ m i, 0 < p m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K)
    {P : Finset (Finset M)} (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    Real.log (maxClusterRatio p (fpfRatioPartition p hp j₀ K hK)) ≤
      2 * Real.log (maxClusterRatio p P) := by
  let _ := logRatioPseudoMetric p hp
  let S : Finset (LogRatioPoint p) := Finset.univ.image (LogRatioPoint.mk (p := p))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hj₀ : (⟨j₀⟩ : LogRatioPoint p) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
  let P' : Finset (Finset (LogRatioPoint p)) :=
    P.image (Finset.image (LogRatioPoint.mk (p := p)))
  have hP' : Metric.IsFinsetPartition S K P' := by
    refine ⟨Finset.card_image_le.trans hP.1, ?_, ?_, ?_, ?_⟩
    · intro D hD
      rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
      exact (hP.2.1 C hC).image _
    · intro D hD
      rcases Finset.mem_image.mp hD with ⟨C, _, rfl⟩
      exact Finset.image_subset_image (Finset.subset_univ C)
    · intro ⟨j⟩ _
      obtain ⟨C, hC, hjC⟩ := hP.2.2.2.1 j (Finset.mem_univ j)
      exact ⟨C.image (LogRatioPoint.mk (p := p)),
        Finset.mem_image_of_mem _ hC, Finset.mem_image_of_mem _ hjC⟩
    · intro D₁ hD₁ D₂ hD₂ hne
      rcases Finset.mem_image.mp hD₁ with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.mp hD₂ with ⟨C₂, hC₂, rfl⟩
      have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg (Finset.image (LogRatioPoint.mk (p := p))) h)
      refine Finset.disjoint_left.mpr fun ⟨j⟩ hj₁ hj₂ ↦ ?_
      rcases Finset.mem_image.mp hj₁ with ⟨j₁, hjC₁, hjEq₁⟩
      rcases Finset.mem_image.mp hj₂ with ⟨j₂, hjC₂, hjEq₂⟩
      have hj12 : j₁ = j₂ := (LogRatioPoint.mk.inj hjEq₁).trans (LogRatioPoint.mk.inj hjEq₂).symm
      exact Finset.disjoint_left.mp (hP.2.2.2.2 C₁ hC₁ C₂ hC₂ hCne) hjC₁ (hj12 ▸ hjC₂)
  have hFPF_eq :
      ((fpfRatioPartition p hp j₀ K hK).image fun C ↦ C.image (LogRatioPoint.mk (p := p))) =
        Metric.fpfPartition S hS ⟨j₀⟩ K hK := by
    ext D
    simp only [fpfRatioPartition, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨D₀, hD₀, rfl⟩, rfl⟩
      rwa [image_mk_image_val]
    · intro hD
      exact ⟨D.image LogRatioPoint.val, ⟨D, hD, rfl⟩, image_mk_image_val D⟩
  rw [log_maxClusterRatio_eq_maxClusterDiam hp (fpfRatioPartition p hp j₀ K hK),
    log_maxClusterRatio_eq_maxClusterDiam hp P, hFPF_eq]
  exact Metric.maxClusterDiam_fpfPartition_le_two_mul S hS hj₀ K hK hP'

/-- Quadratic multiplicative bound
`maxClusterRatio p (fpfRatioPartition p hp j₀ K hK) ≤ (maxClusterRatio p P) ^ 2` for any
`K`-partition `P`. -/
theorem maxClusterRatio_fpf_le_sq [Fintype M] [Nonempty M] [DecidableEq M] (p : M → N → ℝ)
    (hp : ∀ m i, 0 < p m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K) {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    maxClusterRatio p (fpfRatioPartition p hp j₀ K hK) ≤ (maxClusterRatio p P) ^ 2 := by
  have hpos₁ : 0 < maxClusterRatio p (fpfRatioPartition p hp j₀ K hK) :=
    lt_of_lt_of_le zero_lt_one (one_le_maxClusterRatio hp _)
  have hpos₂ : 0 < maxClusterRatio p P :=
    lt_of_lt_of_le zero_lt_one (one_le_maxClusterRatio hp _)
  rw [← Real.log_le_log_iff hpos₁ (pow_pos hpos₂ 2), Real.log_pow]
  simpa using log_maxClusterRatio_fpf_le_two_mul p hp j₀ K hK hP

/-- Affine logarithmic bound for `1 + Real.log (maxClusterRatio p ·)`:
`1 + Real.log (maxClusterRatio p (fpfRatioPartition p hp j₀ K hK)) ≤`
`2 * (1 + Real.log (maxClusterRatio p P)) - 1`. -/
theorem maxClusterOneAddLogRatio_fpf_le [Fintype M] [Nonempty M] [DecidableEq M] (p : M → N → ℝ)
    (hp : ∀ m i, 0 < p m i) (j₀ : M) (K : ℕ) (hK : 1 ≤ K) {P : Finset (Finset M)}
    (hP : Metric.IsFinsetPartition (Finset.univ : Finset M) K P) :
    1 + Real.log (maxClusterRatio p (fpfRatioPartition p hp j₀ K hK)) ≤
      2 * (1 + Real.log (maxClusterRatio p P)) - 1 := by
  linarith [log_maxClusterRatio_fpf_le_two_mul p hp j₀ K hK hP]

/-- Every cluster `C ∈ P` has `clusterMaxRatio p C ≤ maxClusterRatio p P`. -/
theorem clusterMaxRatio_le_maxClusterRatio (p : M → N → ℝ) {P : Finset (Finset M)} {C : Finset M}
    (hC : C ∈ P) : clusterMaxRatio p C ≤ maxClusterRatio p P := by
  rw [maxClusterRatio_eq_sup' ⟨C, hC⟩]
  exact Finset.le_sup' (clusterMaxRatio p) hC

/-- Upper bound on `maxClusterRatio p P` from a uniform cluster ratio bound. -/
theorem maxClusterRatio_le {p : M → N → ℝ} {P : Finset (Finset M)} {r : ℝ} (hr : 1 ≤ r)
    (hP : ∀ C ∈ P, clusterMaxRatio p C ≤ r) : maxClusterRatio p P ≤ r := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simpa [maxClusterRatio] using hr
  · rw [maxClusterRatio_eq_sup' hne]
    exact Finset.sup'_le hne _ hP

/-- Sharpness counterexample showing `PaperLib.Optimization.pairwiseMaxRatio` fails the additive
triangle inequality: for `n = 1` and points `1, 3, 9`,
`D(0, 2) = 9 > 6 = D(0, 1) + D(1, 2)`. -/
theorem exists_pairwiseMaxRatio_not_triangle :
    ∃ (p : Fin 3 → Fin 1 → ℝ), (∀ m i, 0 < p m i) ∧
      pairwiseMaxRatio p 0 2 > pairwiseMaxRatio p 0 1 + pairwiseMaxRatio p 1 2 := by
  let p : Fin 3 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 else if m = 1 then 3 else 9
  refine ⟨p, fun m _ ↦ ?_, ?_⟩
  · fin_cases m <;> simp [p]
  · have h02 : pairwiseMaxRatio p 0 2 = 9 := by simp [pairwiseMaxRatio_def, p]
    have h01 : pairwiseMaxRatio p 0 1 = 3 := by simp [pairwiseMaxRatio_def, p]
    have h12 : pairwiseMaxRatio p 1 2 = 3 := by simp [pairwiseMaxRatio_def, p]; norm_num
    linarith

private def fpfCounterexamplePrice (m : Fin 4) (i : Fin 3) : ℝ :=
  match m, i with
  | 0, 0 => 4 | 0, 1 => 256 | 0, 2 => 4
  | 1, 0 => 32 | 1, 1 => 32 | 1, 2 => 32
  | 2, 0 => 128 | 2, 1 => 8 | 2, 2 => 8
  | 3, 0 => 64 | 3, 1 => 16 | 3, 2 => 1

private lemma fpfCounterexamplePrice_pos (m : Fin 4) (i : Fin 3) :
    0 < fpfCounterexamplePrice m i := by
  fin_cases m <;> fin_cases i <;> norm_num [fpfCounterexamplePrice]

private lemma pairwiseMaxRatio_fpfCounterexamplePrice (j l : Fin 4) :
    pairwiseMaxRatio fpfCounterexamplePrice j l =
      match j, l with
      | 0, 0 => 1 | 0, 1 => 8 | 0, 2 => 32 | 0, 3 => 16
      | 1, 0 => 8 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 32
      | 2, 0 => 32 | 2, 1 => 4 | 2, 2 => 1 | 2, 3 => 8
      | 3, 0 => 16 | 3, 1 => 32 | 3, 2 => 8 | 3, 3 => 1 := by
  let p := fpfCounterexamplePrice
  rw [pairwiseMaxRatio_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases j <;> fin_cases l <;> fin_cases i <;> norm_num [p, fpfCounterexamplePrice]
  · fin_cases j <;> fin_cases l
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (1 : ℝ) ≤ max (p 0 0) (p 0 0) / min (p 0 0) (p 0 0)).trans
        (div_le_pairwiseMaxRatio p 0 0 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (8 : ℝ) ≤ max (p 0 0) (p 1 0) / min (p 0 0) (p 1 0)).trans
        (div_le_pairwiseMaxRatio p 0 1 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (32 : ℝ) ≤ max (p 0 0) (p 2 0) / min (p 0 0) (p 2 0)).trans
        (div_le_pairwiseMaxRatio p 0 2 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (16 : ℝ) ≤ max (p 0 0) (p 3 0) / min (p 0 0) (p 3 0)).trans
        (div_le_pairwiseMaxRatio p 0 3 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (8 : ℝ) ≤ max (p 1 0) (p 0 0) / min (p 1 0) (p 0 0)).trans
        (div_le_pairwiseMaxRatio p 1 0 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (1 : ℝ) ≤ max (p 1 0) (p 1 0) / min (p 1 0) (p 1 0)).trans
        (div_le_pairwiseMaxRatio p 1 1 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (4 : ℝ) ≤ max (p 1 0) (p 2 0) / min (p 1 0) (p 2 0)).trans
        (div_le_pairwiseMaxRatio p 1 2 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (32 : ℝ) ≤ max (p 1 2) (p 3 2) / min (p 1 2) (p 3 2)).trans
        (div_le_pairwiseMaxRatio p 1 3 2)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (32 : ℝ) ≤ max (p 2 0) (p 0 0) / min (p 2 0) (p 0 0)).trans
        (div_le_pairwiseMaxRatio p 2 0 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (4 : ℝ) ≤ max (p 2 0) (p 1 0) / min (p 2 0) (p 1 0)).trans
        (div_le_pairwiseMaxRatio p 2 1 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (1 : ℝ) ≤ max (p 2 0) (p 2 0) / min (p 2 0) (p 2 0)).trans
        (div_le_pairwiseMaxRatio p 2 2 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (8 : ℝ) ≤ max (p 2 2) (p 3 2) / min (p 2 2) (p 3 2)).trans
        (div_le_pairwiseMaxRatio p 2 3 2)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (16 : ℝ) ≤ max (p 3 0) (p 0 0) / min (p 3 0) (p 0 0)).trans
        (div_le_pairwiseMaxRatio p 3 0 0)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (32 : ℝ) ≤ max (p 3 2) (p 1 2) / min (p 3 2) (p 1 2)).trans
        (div_le_pairwiseMaxRatio p 3 1 2)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (8 : ℝ) ≤ max (p 3 2) (p 2 2) / min (p 3 2) (p 2 2)).trans
        (div_le_pairwiseMaxRatio p 3 2 2)
    · exact (by norm_num [p, fpfCounterexamplePrice] :
        (1 : ℝ) ≤ max (p 3 0) (p 3 0) / min (p 3 0) (p 3 0)).trans
        (div_le_pairwiseMaxRatio p 3 3 0)

/-- Sharpness counterexample showing Farthest-Point-First fails a multiplicative `2`-approximation
on raw `maxClusterRatio`: for `n = 3, m = 4, K = 2`, there is a `2`-partition with ratio `8`, while
FPF starting at `0` attains ratio `32 > 2 * 8`. -/
theorem exists_fpfRatioPartition_gt_two_mul :
    ∃ (p : Fin 4 → Fin 3 → ℝ) (hp : ∀ m i, 0 < p m i) (Popt : Finset (Finset (Fin 4))),
      Metric.IsFinsetPartition (Finset.univ : Finset (Fin 4)) 2 Popt ∧
      maxClusterRatio p Popt = 8 ∧
      maxClusterRatio p (fpfRatioPartition p hp 0 2 (by decide)) = 32 ∧
      maxClusterRatio p (fpfRatioPartition p hp 0 2 (by decide)) >
        2 * maxClusterRatio p Popt := by
  let p := fpfCounterexamplePrice
  have hp : ∀ m i, 0 < p m i := fpfCounterexamplePrice_pos
  -- Step 1: verify the optimal `2`-partition `{{0, 1}, {2, 3}}` has maximum cluster ratio `8`.
  let Popt : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  have hPopt : Metric.IsFinsetPartition (Finset.univ : Finset (Fin 4)) 2 Popt := by
    rw [Metric.isFinsetPartition_iff]
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro C hC
      simp only [Popt, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> decide
    · intro C _ x _; exact Finset.mem_univ x
    · intro x _; fin_cases x
      · exact ⟨{0, 1}, by simp [Popt], by decide⟩
      · exact ⟨{0, 1}, by simp [Popt], by decide⟩
      · exact ⟨{2, 3}, by simp [Popt], by decide⟩
      · exact ⟨{2, 3}, by simp [Popt], by decide⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      simp only [Popt, Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
      rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
  have hD := pairwiseMaxRatio_fpfCounterexamplePrice
  have hPopt_val : maxClusterRatio p Popt = 8 := by
    have h01 : clusterMaxRatio p ({0, 1} : Finset (Fin 4)) = 8 := by
      rw [clusterMaxRatio_eq_sup' (by decide)]
      refine le_antisymm (Finset.sup'_le _ _ fun ⟨x, y⟩ hxy ↦ ?_) ?_
      · rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp only [p, hD] <;> norm_num
      · have h01_le : (8 : ℝ) ≤ pairwiseMaxRatio p 0 1 := by simp only [p, hD]; norm_num
        exact h01_le.trans
          (pairwiseMaxRatio_le_clusterMaxRatio p (C := ({0, 1} : Finset (Fin 4)))
            (by decide) (by decide))
    have h23 : clusterMaxRatio p ({2, 3} : Finset (Fin 4)) = 8 := by
      rw [clusterMaxRatio_eq_sup' (by decide)]
      refine le_antisymm (Finset.sup'_le _ _ fun ⟨x, y⟩ hxy ↦ ?_) ?_
      · rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp only [p, hD] <;> norm_num
      · have h23_le : (8 : ℝ) ≤ pairwiseMaxRatio p 2 3 := by simp only [p, hD]; norm_num
        exact h23_le.trans
          (pairwiseMaxRatio_le_clusterMaxRatio p (C := ({2, 3} : Finset (Fin 4)))
            (by decide) (by decide))
    rw [maxClusterRatio_eq_sup' (Finset.insert_nonempty _ _),
      Finset.sup'_insert (H := Finset.singleton_nonempty _), Finset.sup'_singleton,
      h01, h23, max_self]
  -- Step 2: compute the first two FPF centers under `logRatioPseudoMetric p hp`.
  obtain ⟨instPM, hpm_eq⟩ :
      ∃ m : PseudoMetricSpace (LogRatioPoint p), m = logRatioPseudoMetric p hp :=
    ⟨logRatioPseudoMetric p hp, rfl⟩
  let S : Finset (LogRatioPoint p) := Finset.univ.image (LogRatioPoint.mk (p := p))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hdist_eq : ∀ a b : Fin 4, dist (⟨a⟩ : LogRatioPoint p) ⟨b⟩ =
      Real.log (pairwiseMaxRatio p a b) := fun a b ↦ by
    rw [pairwiseMaxRatio_eq_exp_symLogSupRatio hp a b, Real.log_exp, hpm_eq]
    exact dist_logRatioPseudoMetric p hp ⟨a⟩ ⟨b⟩
  have hcenter0 : Metric.fpfCenter S hS ⟨0⟩ 0 = ⟨0⟩ := Metric.fpfCenter_zero S hS ⟨0⟩
  have hpref1 : Metric.fpfPrefixSet S hS ⟨0⟩ 1 = {⟨0⟩} := by
    rw [Metric.fpfPrefixSet_def, Finset.range_one, Finset.image_singleton, hcenter0]
  have hcenter1 : Metric.fpfCenter S hS ⟨0⟩ 1 = ⟨2⟩ := by
    simp only [Metric.fpfCenter_succ, hpref1]
    set c1 := Metric.farthestPointFrom S hS {⟨0⟩} (Finset.singleton_nonempty _)
    have hc1_mem : c1 ∈ S :=
      Metric.farthestPointFrom_mem S hS {⟨0⟩} (Finset.singleton_nonempty _)
    have h2_mem : (⟨2⟩ : LogRatioPoint p) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ 2)
    have hle := Metric.le_pointFinsetDist_farthestPointFrom S hS {⟨0⟩}
      (Finset.singleton_nonempty _) (x := (⟨2⟩ : LogRatioPoint p)) h2_mem
    change Metric.pointFinsetDist (⟨2⟩ : LogRatioPoint p) {⟨0⟩} _ ≤
      Metric.pointFinsetDist c1 {⟨0⟩} _ at hle
    simp only [Metric.pointFinsetDist_def, Finset.inf'_singleton] at hle
    rcases Finset.mem_image.mp hc1_mem with ⟨m, _, hm⟩
    rw [← hm] at hle ⊢
    rw [hdist_eq, hdist_eq] at hle
    fin_cases m
    · exfalso; simp only [p, hD, Real.log_one] at hle
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32)]
    · exfalso; simp only [p, hD] at hle
      exact (Real.log_lt_log (by norm_num) (by norm_num : (8 : ℝ) < 32)).not_ge hle
    · rfl
    · exfalso; simp only [p, hD] at hle
      exact (Real.log_lt_log (by norm_num) (by norm_num : (16 : ℝ) < 32)).not_ge hle
  -- Step 3: show points `1` and `3` are both assigned to center `2`.
  have hpref2 : Metric.fpfPrefixSet S hS ⟨0⟩ 2 = {⟨0⟩, ⟨2⟩} := by
    rw [Metric.fpfPrefixSet_def, show (2 : ℕ) = 1 + 1 from rfl, Finset.range_add_one,
      Finset.image_insert, hcenter1, Finset.range_one, Finset.image_singleton, hcenter0]
    ext x
    simp [or_comm]
  have hassign1 : Metric.fpfAssign S hS ⟨0⟩ 2 (by decide) ⟨1⟩ = ⟨2⟩ := by
    have hmem := Metric.fpfAssign_mem S hS ⟨0⟩ 2 (by decide) ⟨1⟩
    rw [hpref2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h2
    · exfalso
      have hdist := Metric.dist_fpfAssign_eq S hS ⟨0⟩ 2 (by decide) ⟨1⟩
      have hle := Metric.pointFinsetDist_le (x := (⟨1⟩ : LogRatioPoint p)) (c := ⟨2⟩)
        (T := Metric.fpfPrefixSet S hS ⟨0⟩ 2) (by
          rw [hpref2]; exact Finset.insert_nonempty _ _) (by rw [hpref2]; simp)
      rw [← hdist, h0, hdist_eq, hdist_eq] at hle
      simp only [p, hD] at hle
      exact (Real.log_lt_log (by norm_num) (by norm_num : (4 : ℝ) < 8)).not_ge hle
    · exact h2
  have hassign3 : Metric.fpfAssign S hS ⟨0⟩ 2 (by decide) ⟨3⟩ = ⟨2⟩ := by
    have hmem := Metric.fpfAssign_mem S hS ⟨0⟩ 2 (by decide) ⟨3⟩
    rw [hpref2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h2
    · exfalso
      have hdist := Metric.dist_fpfAssign_eq S hS ⟨0⟩ 2 (by decide) ⟨3⟩
      have hle := Metric.pointFinsetDist_le (x := (⟨3⟩ : LogRatioPoint p)) (c := ⟨2⟩)
        (T := Metric.fpfPrefixSet S hS ⟨0⟩ 2) (by
          rw [hpref2]; exact Finset.insert_nonempty _ _) (by rw [hpref2]; simp)
      rw [← hdist, h0, hdist_eq, hdist_eq] at hle
      simp only [p, hD] at hle
      exact (Real.log_lt_log (by norm_num) (by norm_num : (8 : ℝ) < 16)).not_ge hle
    · exact h2
  -- Step 4: conclude that `maxClusterRatio p (fpfRatioPartition p hp 0 2 _) = 32`.
  have hfpf_32 : maxClusterRatio p (fpfRatioPartition p hp 0 2 (by decide)) = 32 := by
    refine le_antisymm (maxClusterRatio_le (by norm_num) fun C hC ↦ ?_) ?_
    · rcases C.eq_empty_or_nonempty with rfl | hCne
      · simp [clusterMaxRatio]
      · rw [clusterMaxRatio_eq_sup' hCne]
        refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
        fin_cases x <;> fin_cases y <;> simp [p, hD] <;> norm_num
    · let C2 : Finset (LogRatioPoint p) :=
        S.filter fun x ↦ Metric.fpfAssign S hS ⟨0⟩ 2 (by decide) x = ⟨2⟩
      have h1S : (⟨1⟩ : LogRatioPoint p) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
      have hC2_mem : C2 ∈ Metric.fpfPartition S hS ⟨0⟩ 2 (by decide) :=
        Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨⟨1⟩, h1S, hassign1⟩)
      have hImg_mem : C2.image LogRatioPoint.val ∈ fpfRatioPartition p hp 0 2 (by decide) := by
        rw [fpfRatioPartition]
        exact Finset.mem_image_of_mem _ (by convert hC2_mem; exact hpm_eq.symm)
      have h1_in : (1 : Fin 4) ∈ C2.image LogRatioPoint.val :=
        Finset.mem_image.mpr ⟨⟨1⟩, Finset.mem_filter.mpr ⟨h1S, hassign1⟩, rfl⟩
      have h3S : (⟨3⟩ : LogRatioPoint p) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ 3)
      have h3_in : (3 : Fin 4) ∈ C2.image LogRatioPoint.val :=
        Finset.mem_image.mpr ⟨⟨3⟩, Finset.mem_filter.mpr ⟨h3S, hassign3⟩, rfl⟩
      have hle_c := pairwiseMaxRatio_le_clusterMaxRatio p h1_in h3_in
      have hle_m := clusterMaxRatio_le_maxClusterRatio p hImg_mem
      have h13 : pairwiseMaxRatio p 1 3 = 32 := by simp [p, hD]
      linarith
  exact ⟨p, hp, Popt, hPopt, hPopt_val, hfpf_32, by linarith⟩

end RatioBridge

end Optimization

end PaperLib
