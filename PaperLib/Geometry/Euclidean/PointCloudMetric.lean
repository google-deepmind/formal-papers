module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Finset.Max

/-!
# Point-Cloud Correspondence F-Scores and Cylindrical Local Surface Displacement

Reusable Euclidean and metric geometry infrastructure for finite point-cloud comparison:

1. **Point-cloud correspondence precision, recall, and F-score (`Metric`)**:
   Thresholded matched subsets `Metric.pointCloudMatched A B η` avoiding Mathlib's totalized
   `Metric.infDist x ∅ = 0` hazard, finite nearest-neighbor distance attainment
   (`Metric.exists_mem_dist_eq_infDist`, `Metric.mem_pointCloudMatched_iff_infDist_lt`), support
   ratios `Metric.pointCloudSupportRatio`, `Metric.pointCloudPrecision`, `Metric.pointCloudRecall`,
   and the harmonic-mean `Metric.pointCloudFScore` with `[0, 1]` bounds, HM--AM and minimax
   inequalities, threshold monotonicity, isometry invariance, and mutual $\eta$-cover unity.
2. **M3C2 oriented cylindrical local surface displacement (`EuclideanGeometry`)**:
   Oriented axial projection `EuclideanGeometry.axialProj`, orthogonal transverse offset
   `EuclideanGeometry.transverseOffset` with unit-axis Pythagorean decomposition
   `EuclideanGeometry.norm_sq_sub_eq_axialProj_sq_add_transverseOffset_sq`, finite cylindrical
   neighborhoods `EuclideanGeometry.cylinderNeighborhood`, mean axial coordinates
   `EuclideanGeometry.meanAxialProj`, and signed/unsigned M3C2 surface displacements
   `EuclideanGeometry.m3c2SignedDist` and `EuclideanGeometry.m3c2Dist` with symmetry,
   antisymmetry, triangle inequality, translation invariance, height bounds, and parallel-plane /
   transverse-perturbation evaluation.
3. **Concrete 3D witnesses (`EuclideanSpace ℝ (Fin 3)`)**:
   Exact evaluations of partial F-score ($4 / 7$), nontrivial mutual $\eta$-cover ($1$), disjoint
   vanishing ($0$), nonzero parallel-plane M3C2 separation with cylindrical outlier filtering, and
   zero M3C2 displacement under orthogonal transverse perturbations.

## Main declarations

* `Metric.pointCloudMatched`, `Metric.exists_mem_dist_eq_infDist`,
  `Metric.mem_pointCloudMatched_iff_infDist_lt`, `Metric.pointCloudSupportRatio`,
  `Metric.pointCloudSupportRatio_nonneg`, `Metric.pointCloudSupportRatio_le_one`,
  `Metric.pointCloudSupportRatio_eq_zero_of_empty`,
  `Metric.pointCloudSupportRatio_mono_threshold`, `Metric.pointCloudPrecision`,
  `Metric.pointCloudRecall`, `Metric.pointCloudPrecision_eq_recall_swap`,
  `Metric.pointCloudFScore`, `Metric.pointCloudFScore_nonneg`, `Metric.pointCloudFScore_le_one`,
  `Metric.pointCloudFScore_comm`, `Metric.pointCloudFScore_eq_zero_of_zero`,
  `Metric.pointCloudFScore_le_half_add`, `Metric.pointCloudFScore_le_two_mul_min`,
  `Metric.min_le_pointCloudFScore`, `Metric.pointCloudFScore_self_eq_one`,
  `Metric.pointCloudFScore_mono_threshold`, `Metric.pointCloudFScore_eq_one_of_dist_lt`,
  `Metric.pointCloudFScore_eq_one_iff`, `Metric.pointCloudFScore_image_isometry`.
* `EuclideanGeometry.axialProj`, `EuclideanGeometry.transverseOffset`,
  `EuclideanGeometry.norm_sq_sub_eq_axialProj_sq_add_transverseOffset_sq`,
  `EuclideanGeometry.cylinderNeighborhood`, `EuclideanGeometry.meanAxialProj`,
  `EuclideanGeometry.m3c2SignedDist`, `EuclideanGeometry.m3c2Dist`,
  `EuclideanGeometry.m3c2Dist_nonneg`, `EuclideanGeometry.m3c2Dist_self`,
  `EuclideanGeometry.m3c2Dist_comm`, `EuclideanGeometry.m3c2SignedDist_comm`,
  `EuclideanGeometry.m3c2Dist_vadd`, `EuclideanGeometry.m3c2Dist_triangle`,
  `EuclideanGeometry.m3c2Dist_le_add_height`.
* `Metric.exists_pointCloudFScore_partial_euclideanSpace_fin_three`,
  `Metric.exists_pointCloudFScore_eq_one_euclideanSpace_fin_three`,
  `Metric.exists_pointCloudFScore_disjoint_eq_zero_euclideanSpace_fin_three`,
  `EuclideanGeometry.exists_m3c2Dist_parallel_planes_pos_euclideanSpace_fin_three`,
  `EuclideanGeometry.exists_m3c2Dist_transverse_orth_eq_zero_euclideanSpace_fin_three`.

## References

* Muhammad Hanif, Reiji Terunuma, Takumi Sumino, Kelvin Cheng, Takeshi Hatanaka,
  *Coverage-Recon: Coordinated Multi-Drone Image Sampling with Online Map Feedback*,
  arXiv:2510.18347 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

namespace Metric

/-! ### Point-Cloud Correspondence Precision, Recall, and F-Score -/

section PointCloudCorrespondence

variable {X : Type*} [PseudoMetricSpace X]

/-- Points of `A` lying within strict distance threshold `< η` of at least one point of `B`.
Defined directly via `∃ y ∈ B, dist x y < η` so that `B = ∅` yields `∅` without encountering
Mathlib's `Metric.infDist x ∅ = 0` totalization default. -/
noncomputable def pointCloudMatched (A B : Finset X) (η : ℝ) : Finset X :=
  A.filter fun x ↦ ∃ y ∈ B, dist x y < η

/-- Definitional unfolding of `Metric.pointCloudMatched`. -/
theorem pointCloudMatched_def (A B : Finset X) (η : ℝ) :
    pointCloudMatched A B η = A.filter fun x ↦ ∃ y ∈ B, dist x y < η := rfl

/-- Membership characterization of `Metric.pointCloudMatched`. -/
@[simp, grind =]
theorem mem_pointCloudMatched_iff {A B : Finset X} {η : ℝ} {x : X} :
    x ∈ pointCloudMatched A B η ↔ x ∈ A ∧ ∃ y ∈ B, dist x y < η := by
  rw [pointCloudMatched_def, Finset.mem_filter]

/-- Matching from an empty point cloud yields the empty finset. -/
@[simp, grind =]
theorem pointCloudMatched_empty_left (B : Finset X) (η : ℝ) :
    pointCloudMatched (∅ : Finset X) B η = ∅ := by
  ext x
  simp

/-- Matching against an empty target point cloud yields the empty finset. -/
@[simp, grind =]
theorem pointCloudMatched_empty_right (A : Finset X) (η : ℝ) :
    pointCloudMatched A (∅ : Finset X) η = ∅ := by
  ext x
  simp

/-- Every matched subset is contained in the source finset `A`. -/
theorem pointCloudMatched_subset (A B : Finset X) (η : ℝ) :
    pointCloudMatched A B η ⊆ A := by
  intro x hx
  exact (mem_pointCloudMatched_iff.mp hx).1

/-- Cardinality of `pointCloudMatched A B η` is bounded above by `A.card`. -/
theorem card_pointCloudMatched_le (A B : Finset X) (η : ℝ) :
    (pointCloudMatched A B η).card ≤ A.card :=
  Finset.card_le_card (pointCloudMatched_subset A B η)

/-- For a nonpositive distance threshold `η ≤ 0`, no points are strictly matched. -/
theorem pointCloudMatched_eq_empty_of_nonpos (A B : Finset X) {η : ℝ} (hη : η ≤ 0) :
    pointCloudMatched A B η = ∅ := by
  ext x
  simp only [mem_pointCloudMatched_iff, Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨y, _, hlt⟩
  linarith [dist_nonneg (x := x) (y := y)]

/-- Monotonicity of `pointCloudMatched` in the distance threshold `η`. -/
theorem pointCloudMatched_mono_threshold (A B : Finset X) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    pointCloudMatched A B η₁ ⊆ pointCloudMatched A B η₂ := by
  intro x hx
  rcases mem_pointCloudMatched_iff.mp hx with ⟨hxA, y, hyB, hlt⟩
  exact mem_pointCloudMatched_iff.mpr ⟨hxA, y, hyB, lt_of_lt_of_le hlt hη⟩

/-- Monotonicity of `pointCloudMatched` with respect to inclusion in the target cloud `B`. -/
theorem pointCloudMatched_mono_right (A : Finset X) {B₁ B₂ : Finset X} (hB : B₁ ⊆ B₂) (η : ℝ) :
    pointCloudMatched A B₁ η ⊆ pointCloudMatched A B₂ η := by
  intro x hx
  rcases mem_pointCloudMatched_iff.mp hx with ⟨hxA, y, hyB, hlt⟩
  exact mem_pointCloudMatched_iff.mpr ⟨hxA, y, hB hyB, hlt⟩

/-- For a positive threshold `0 < η`, every point cloud matches all of itself. -/
theorem pointCloudMatched_self (A : Finset X) {η : ℝ} (hη : 0 < η) :
    pointCloudMatched A A η = A := by
  ext x
  simp only [mem_pointCloudMatched_iff, and_iff_left_iff_imp]
  intro hxA
  exact ⟨x, hxA, by simpa using hη⟩

/-- A nonempty finite target cloud `B` attains `Metric.infDist x (B : Set X)` at some `y ∈ B`. -/
theorem exists_mem_dist_eq_infDist {B : Finset X} (hB : B.Nonempty) (x : X) :
    ∃ y ∈ B, dist x y = Metric.infDist x (B : Set X) := by
  obtain ⟨y, hyB, hymin⟩ := Finset.exists_min_image B (fun z ↦ dist x z) hB
  refine ⟨y, hyB, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hyB)⟩
  exact (Metric.le_infDist (Finset.coe_nonempty.mpr hB)).mpr fun z hz ↦ hymin z hz

/-- Equivalence between finite matching in `pointCloudMatched` and strict `Metric.infDist`
comparison when the target cloud `B` is nonempty. -/
theorem mem_pointCloudMatched_iff_infDist_lt {A B : Finset X} (hB : B.Nonempty) {η : ℝ} {x : X} :
    x ∈ pointCloudMatched A B η ↔ x ∈ A ∧ Metric.infDist x (B : Set X) < η := by
  rw [mem_pointCloudMatched_iff, Metric.infDist_lt_iff (Finset.coe_nonempty.mpr hB)]
  rfl

/-- Fraction of points in `A` lying within strict distance `< η` of `B` (defaulting to `0` when
`A = ∅`). -/
noncomputable def pointCloudSupportRatio (A B : Finset X) (η : ℝ) : ℝ :=
  ((pointCloudMatched A B η).card : ℝ) / (A.card : ℝ)

/-- Definitional unfolding of `Metric.pointCloudSupportRatio`. -/
theorem pointCloudSupportRatio_def (A B : Finset X) (η : ℝ) :
    pointCloudSupportRatio A B η = ((pointCloudMatched A B η).card : ℝ) / (A.card : ℝ) := rfl

/-- Support ratio of an empty source point cloud is `0`. -/
@[simp, grind =]
theorem pointCloudSupportRatio_empty_left (B : Finset X) (η : ℝ) :
    pointCloudSupportRatio (∅ : Finset X) B η = 0 := by
  simp [pointCloudSupportRatio_def]

/-- Support ratio against an empty target point cloud is `0`. -/
@[simp, grind =]
theorem pointCloudSupportRatio_empty_right (A : Finset X) (η : ℝ) :
    pointCloudSupportRatio A (∅ : Finset X) η = 0 := by
  simp [pointCloudSupportRatio_def]

/-- Every support ratio is nonnegative. -/
theorem pointCloudSupportRatio_nonneg (A B : Finset X) (η : ℝ) :
    0 ≤ pointCloudSupportRatio A B η := by
  rw [pointCloudSupportRatio_def]
  positivity

/-- Every support ratio is at most `1`. -/
theorem pointCloudSupportRatio_le_one (A B : Finset X) (η : ℝ) :
    pointCloudSupportRatio A B η ≤ 1 := by
  rw [pointCloudSupportRatio_def]
  by_cases hA : A.card = 0
  · simp [hA]
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    have hcard : ((pointCloudMatched A B η).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (card_pointCloudMatched_le A B η)
    exact (div_le_one hpos).mpr hcard

/-- If either `A` or `B` is empty, the support ratio vanishes. -/
theorem pointCloudSupportRatio_eq_zero_of_empty {A B : Finset X} (h : A = ∅ ∨ B = ∅) (η : ℝ) :
    pointCloudSupportRatio A B η = 0 := by
  rcases h with rfl | rfl <;> simp

/-- For a nonpositive threshold `η ≤ 0`, the support ratio vanishes. -/
theorem pointCloudSupportRatio_eq_zero_of_nonpos (A B : Finset X) {η : ℝ} (hη : η ≤ 0) :
    pointCloudSupportRatio A B η = 0 := by
  rw [pointCloudSupportRatio_def, pointCloudMatched_eq_empty_of_nonpos A B hη]
  simp

/-- Monotonicity of `pointCloudSupportRatio` in the distance threshold `η`. -/
theorem pointCloudSupportRatio_mono_threshold (A B : Finset X) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    pointCloudSupportRatio A B η₁ ≤ pointCloudSupportRatio A B η₂ := by
  rw [pointCloudSupportRatio_def, pointCloudSupportRatio_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card (pointCloudMatched_mono_threshold A B hη))

/-- Exact characterization of when `pointCloudSupportRatio A B η = 1`. -/
theorem pointCloudSupportRatio_eq_one_iff {A B : Finset X} {η : ℝ} :
    pointCloudSupportRatio A B η = 1 ↔ A.Nonempty ∧ ∀ x ∈ A, ∃ y ∈ B, dist x y < η := by
  rw [pointCloudSupportRatio_def]
  by_cases hA : A.Nonempty
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rw [div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
    constructor
    · intro hcard
      have heq : pointCloudMatched A B η = A :=
        Finset.eq_of_subset_of_card_le (pointCloudMatched_subset A B η) hcard.ge
      refine ⟨hA, fun x hxA ↦ ?_⟩
      have hx : x ∈ pointCloudMatched A B η := by rwa [heq]
      exact (mem_pointCloudMatched_iff.mp hx).2
    · rintro ⟨_, hcov⟩
      have heq : pointCloudMatched A B η = A := by
        ext x
        simp only [mem_pointCloudMatched_iff, and_iff_left_iff_imp]
        exact hcov x
      rw [heq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp

/-- A nonempty point cloud has support ratio `1` against itself for every `0 < η`. -/
theorem pointCloudSupportRatio_self_eq_one {A : Finset X} (hA : A.Nonempty) {η : ℝ} (hη : 0 < η) :
    pointCloudSupportRatio A A η = 1 :=
  pointCloudSupportRatio_eq_one_iff.mpr ⟨hA, fun x hxA ↦ ⟨x, hxA, by simpa using hη⟩⟩

/-- Exact characterization of vanishing `pointCloudSupportRatio A B η = 0`. -/
theorem pointCloudSupportRatio_eq_zero_iff {A B : Finset X} {η : ℝ} :
    pointCloudSupportRatio A B η = 0 ↔ A = ∅ ∨ ∀ x ∈ A, ∀ y ∈ B, η ≤ dist x y := by
  rw [pointCloudSupportRatio_def, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.card_eq_zero]
  by_cases hA : A = ∅
  · simp [hA]
  · simp only [hA, or_false, false_or]
    constructor
    · intro hempty x hxA y hyB
      by_contra hlt
      push Not at hlt
      have hx : x ∈ pointCloudMatched A B η := mem_pointCloudMatched_iff.mpr ⟨hxA, y, hyB, hlt⟩
      rw [hempty] at hx
      exact Finset.notMem_empty x hx
    · intro hge
      ext x
      simp only [mem_pointCloudMatched_iff, Finset.notMem_empty, iff_false, not_and]
      rintro hxA ⟨y, hyB, hlt⟩
      exact (hge x hxA y hyB).not_gt hlt

/-- Point-cloud correspondence precision: fraction of predicted points `pred` within distance `< η`
of the ground-truth cloud `gt`. -/
noncomputable def pointCloudPrecision (pred gt : Finset X) (η : ℝ) : ℝ :=
  pointCloudSupportRatio pred gt η

/-- Definitional unfolding of `Metric.pointCloudPrecision`. -/
theorem pointCloudPrecision_def (pred gt : Finset X) (η : ℝ) :
    pointCloudPrecision pred gt η = pointCloudSupportRatio pred gt η := rfl

/-- Precision with empty predicted cloud is `0`. -/
@[simp, grind =]
theorem pointCloudPrecision_empty_left (gt : Finset X) (η : ℝ) :
    pointCloudPrecision (∅ : Finset X) gt η = 0 := by
  simp [pointCloudPrecision_def]

/-- Precision against empty ground-truth cloud is `0`. -/
@[simp, grind =]
theorem pointCloudPrecision_empty_right (pred : Finset X) (η : ℝ) :
    pointCloudPrecision pred (∅ : Finset X) η = 0 := by
  simp [pointCloudPrecision_def]

/-- Point-cloud correspondence recall: fraction of ground-truth points `gt` within distance `< η`
of the predicted cloud `pred`. -/
noncomputable def pointCloudRecall (pred gt : Finset X) (η : ℝ) : ℝ :=
  pointCloudSupportRatio gt pred η

/-- Definitional unfolding of `Metric.pointCloudRecall`. -/
theorem pointCloudRecall_def (pred gt : Finset X) (η : ℝ) :
    pointCloudRecall pred gt η = pointCloudSupportRatio gt pred η := rfl

/-- Recall with empty predicted cloud is `0`. -/
@[simp, grind =]
theorem pointCloudRecall_empty_left (gt : Finset X) (η : ℝ) :
    pointCloudRecall (∅ : Finset X) gt η = 0 := by
  simp [pointCloudRecall_def]

/-- Recall with empty ground-truth cloud is `0`. -/
@[simp, grind =]
theorem pointCloudRecall_empty_right (pred : Finset X) (η : ℝ) :
    pointCloudRecall pred (∅ : Finset X) η = 0 := by
  simp [pointCloudRecall_def]

/-- Swapping predicted and ground-truth clouds turns precision into recall. -/
theorem pointCloudPrecision_eq_recall_swap (pred gt : Finset X) (η : ℝ) :
    pointCloudPrecision pred gt η = pointCloudRecall gt pred η := rfl

/-- Swapping predicted and ground-truth clouds turns recall into precision. -/
theorem pointCloudRecall_eq_precision_swap (pred gt : Finset X) (η : ℝ) :
    pointCloudRecall pred gt η = pointCloudPrecision gt pred η := rfl

/-- Every precision value lies in `[0, 1]`. -/
theorem pointCloudPrecision_nonneg (pred gt : Finset X) (η : ℝ) :
    0 ≤ pointCloudPrecision pred gt η :=
  pointCloudSupportRatio_nonneg pred gt η

/-- Every precision value is at most `1`. -/
theorem pointCloudPrecision_le_one (pred gt : Finset X) (η : ℝ) :
    pointCloudPrecision pred gt η ≤ 1 :=
  pointCloudSupportRatio_le_one pred gt η

/-- Every recall value lies in `[0, 1]`. -/
theorem pointCloudRecall_nonneg (pred gt : Finset X) (η : ℝ) :
    0 ≤ pointCloudRecall pred gt η :=
  pointCloudSupportRatio_nonneg gt pred η

/-- Every recall value is at most `1`. -/
theorem pointCloudRecall_le_one (pred gt : Finset X) (η : ℝ) :
    pointCloudRecall pred gt η ≤ 1 :=
  pointCloudSupportRatio_le_one gt pred η

/-- Because `dist` is symmetric, precision vanishes if and only if recall vanishes. -/
theorem pointCloudPrecision_eq_zero_iff_recall_eq_zero (pred gt : Finset X) (η : ℝ) :
    pointCloudPrecision pred gt η = 0 ↔ pointCloudRecall pred gt η = 0 := by
  rw [pointCloudPrecision_def, pointCloudRecall_def, pointCloudSupportRatio_eq_zero_iff,
    pointCloudSupportRatio_eq_zero_iff]
  by_cases hp : pred = ∅
  · subst hp
    simp
  · by_cases hg : gt = ∅
    · subst hg
      simp
    · simp only [hp, hg, false_or]
      constructor
      · intro h y hy x hx
        rw [dist_comm]
        exact h x hx y hy
      · intro h x hx y hy
        rw [dist_comm]
        exact h y hy x hx

/-- Point-cloud correspondence F-score ($F_1$ harmonic mean of precision and recall at distance
threshold `η`), returning `0` when both precision and recall vanish. -/
noncomputable def pointCloudFScore (pred gt : Finset X) (η : ℝ) : ℝ :=
  2 * pointCloudPrecision pred gt η * pointCloudRecall pred gt η /
    (pointCloudPrecision pred gt η + pointCloudRecall pred gt η)

/-- Definitional unfolding of `Metric.pointCloudFScore`. -/
theorem pointCloudFScore_def (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η =
      2 * pointCloudPrecision pred gt η * pointCloudRecall pred gt η /
        (pointCloudPrecision pred gt η + pointCloudRecall pred gt η) := rfl

/-- F-score with empty predicted cloud is `0`. -/
@[simp, grind =]
theorem pointCloudFScore_empty_left (gt : Finset X) (η : ℝ) :
    pointCloudFScore (∅ : Finset X) gt η = 0 := by
  simp [pointCloudFScore_def]

/-- F-score with empty ground-truth cloud is `0`. -/
@[simp, grind =]
theorem pointCloudFScore_empty_right (pred : Finset X) (η : ℝ) :
    pointCloudFScore pred (∅ : Finset X) η = 0 := by
  simp [pointCloudFScore_def]

/-- Every point-cloud F-score is nonnegative. -/
theorem pointCloudFScore_nonneg (pred gt : Finset X) (η : ℝ) :
    0 ≤ pointCloudFScore pred gt η := by
  rw [pointCloudFScore_def]
  have hP := pointCloudPrecision_nonneg pred gt η
  have hR := pointCloudRecall_nonneg pred gt η
  positivity

/-- Symmetry of `Metric.pointCloudFScore` in the predicted and ground-truth clouds. -/
theorem pointCloudFScore_comm (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η = pointCloudFScore gt pred η := by
  rw [pointCloudFScore_def, pointCloudFScore_def, pointCloudPrecision_def, pointCloudRecall_def,
    pointCloudPrecision_def, pointCloudRecall_def]
  ring

private lemma harmonicMean_bounds {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    min p r ≤ 2 * p * r / (p + r) ∧
      2 * p * r / (p + r) ≤ 2 * min p r ∧
      2 * p * r / (p + r) ≤ (p + r) / 2 := by
  by_cases hsum : p + r = 0
  · have hp0 : p = 0 := by linarith
    have hr0 : r = 0 := by linarith
    simp [hp0, hr0]
  · have hpos : 0 < p + r := lt_of_le_of_ne (add_nonneg hp hr) (Ne.symm hsum)
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hpos]
      rcases le_total p r with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    · rcases le_total p r with hle | hle
      · rw [min_eq_left hle, div_le_iff₀ hpos]; nlinarith
      · rw [min_eq_right hle, div_le_iff₀ hpos]; nlinarith
    · rw [div_le_div_iff₀ hpos zero_lt_two]
      nlinarith [sq_nonneg (p - r)]

/-- Harmonic--arithmetic mean inequality: `pointCloudFScore` is bounded above by the arithmetic
mean `(P + R) / 2` of precision and recall. -/
theorem pointCloudFScore_le_half_add (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η ≤
      (pointCloudPrecision pred gt η + pointCloudRecall pred gt η) / 2 := by
  rw [pointCloudFScore_def]
  exact (harmonicMean_bounds (pointCloudPrecision_nonneg pred gt η)
    (pointCloudRecall_nonneg pred gt η)).2.2

/-- Every point-cloud F-score is at most `1`. -/
theorem pointCloudFScore_le_one (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η ≤ 1 := by
  have hP := pointCloudPrecision_le_one pred gt η
  have hR := pointCloudRecall_le_one pred gt η
  have hhm := pointCloudFScore_le_half_add pred gt η
  linarith

/-- Minimax upper bound: `pointCloudFScore` is at most twice the minimum of precision and
recall. -/
theorem pointCloudFScore_le_two_mul_min (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η ≤
      2 * min (pointCloudPrecision pred gt η) (pointCloudRecall pred gt η) := by
  rw [pointCloudFScore_def]
  exact (harmonicMean_bounds (pointCloudPrecision_nonneg pred gt η)
    (pointCloudRecall_nonneg pred gt η)).2.1

/-- Minimax lower bound: `pointCloudFScore` is at least the minimum of precision and recall. -/
theorem min_le_pointCloudFScore (pred gt : Finset X) (η : ℝ) :
    min (pointCloudPrecision pred gt η) (pointCloudRecall pred gt η) ≤
      pointCloudFScore pred gt η := by
  rw [pointCloudFScore_def]
  exact (harmonicMean_bounds (pointCloudPrecision_nonneg pred gt η)
    (pointCloudRecall_nonneg pred gt η)).1

/-- Characterization of when `pointCloudFScore` equals `0`. -/
theorem pointCloudFScore_eq_zero_iff (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore pred gt η = 0 ↔
      pointCloudPrecision pred gt η = 0 ∨ pointCloudRecall pred gt η = 0 := by
  rw [pointCloudFScore_def, div_eq_zero_iff]
  have hP := pointCloudPrecision_nonneg pred gt η
  have hR := pointCloudRecall_nonneg pred gt η
  constructor
  · rintro (hmul | hsum)
    · rcases mul_eq_zero.mp hmul with h2P | hR0
      · exact Or.inl ((mul_eq_zero.mp h2P).resolve_left two_ne_zero)
      · exact Or.inr hR0
    · exact Or.inl (by linarith)
  · rintro (hP0 | hR0)
    · exact Or.inl (by simp [hP0])
    · exact Or.inl (by simp [hR0])

/-- If either precision or recall vanishes, then `pointCloudFScore` vanishes. -/
theorem pointCloudFScore_eq_zero_of_zero {pred gt : Finset X} {η : ℝ}
    (h : pointCloudPrecision pred gt η = 0 ∨ pointCloudRecall pred gt η = 0) :
    pointCloudFScore pred gt η = 0 :=
  (pointCloudFScore_eq_zero_iff pred gt η).mpr h

/-- Monotonicity of `pointCloudFScore` in the distance threshold `η`. -/
theorem pointCloudFScore_mono_threshold (pred gt : Finset X) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    pointCloudFScore pred gt η₁ ≤ pointCloudFScore pred gt η₂ := by
  have hP₁ : 0 ≤ pointCloudPrecision pred gt η₁ := pointCloudPrecision_nonneg pred gt η₁
  have hR₁ : 0 ≤ pointCloudRecall pred gt η₁ := pointCloudRecall_nonneg pred gt η₁
  have hP₂ : 0 ≤ pointCloudPrecision pred gt η₂ := pointCloudPrecision_nonneg pred gt η₂
  have hR₂ : 0 ≤ pointCloudRecall pred gt η₂ := pointCloudRecall_nonneg pred gt η₂
  have hP_le : pointCloudPrecision pred gt η₁ ≤ pointCloudPrecision pred gt η₂ :=
    pointCloudSupportRatio_mono_threshold pred gt hη
  have hR_le : pointCloudRecall pred gt η₁ ≤ pointCloudRecall pred gt η₂ :=
    pointCloudSupportRatio_mono_threshold gt pred hη
  by_cases hsum₁ : pointCloudPrecision pred gt η₁ + pointCloudRecall pred gt η₁ = 0
  · have hP₁0 : pointCloudPrecision pred gt η₁ = 0 := by linarith
    have hF₁0 : pointCloudFScore pred gt η₁ = 0 := pointCloudFScore_eq_zero_of_zero (Or.inl hP₁0)
    rw [hF₁0]
    exact pointCloudFScore_nonneg pred gt η₂
  · have hpos₁ : 0 < pointCloudPrecision pred gt η₁ + pointCloudRecall pred gt η₁ :=
      lt_of_le_of_ne (add_nonneg hP₁ hR₁) (Ne.symm hsum₁)
    have hpos₂ : 0 < pointCloudPrecision pred gt η₂ + pointCloudRecall pred gt η₂ := by linarith
    rw [pointCloudFScore_def, pointCloudFScore_def, div_le_div_iff₀ hpos₁ hpos₂]
    have hdiff :
        0 ≤ 2 * (pointCloudPrecision pred gt η₁ * pointCloudPrecision pred gt η₂ *
              (pointCloudRecall pred gt η₂ - pointCloudRecall pred gt η₁) +
            pointCloudRecall pred gt η₁ * pointCloudRecall pred gt η₂ *
              (pointCloudPrecision pred gt η₂ - pointCloudPrecision pred gt η₁)) := by
      have ht₁ : 0 ≤ pointCloudPrecision pred gt η₁ * pointCloudPrecision pred gt η₂ *
          (pointCloudRecall pred gt η₂ - pointCloudRecall pred gt η₁) :=
        mul_nonneg (mul_nonneg hP₁ hP₂) (sub_nonneg.mpr hR_le)
      have ht₂ : 0 ≤ pointCloudRecall pred gt η₁ * pointCloudRecall pred gt η₂ *
          (pointCloudPrecision pred gt η₂ - pointCloudPrecision pred gt η₁) :=
        mul_nonneg (mul_nonneg hR₁ hR₂) (sub_nonneg.mpr hP_le)
      linarith
    linarith

/-- Self-F-score of any nonempty point cloud at any positive threshold `0 < η` equals `1`. -/
theorem pointCloudFScore_self_eq_one {A : Finset X} (hA : A.Nonempty) {η : ℝ} (hη : 0 < η) :
    pointCloudFScore A A η = 1 := by
  have hratio : pointCloudSupportRatio A A η = 1 := pointCloudSupportRatio_self_eq_one hA hη
  rw [pointCloudFScore_def, pointCloudPrecision_def, pointCloudRecall_def, hratio]
  norm_num

/-- A mutual `η`-cover between two nonempty point clouds yields `pointCloudFScore = 1`. -/
theorem pointCloudFScore_eq_one_of_dist_lt {pred gt : Finset X} {η : ℝ}
    (hpred : pred.Nonempty) (hgt : gt.Nonempty)
    (h₁ : ∀ x ∈ pred, ∃ y ∈ gt, dist x y < η)
    (h₂ : ∀ y ∈ gt, ∃ x ∈ pred, dist y x < η) :
    pointCloudFScore pred gt η = 1 := by
  have hP : pointCloudPrecision pred gt η = 1 :=
    pointCloudSupportRatio_eq_one_iff.mpr ⟨hpred, h₁⟩
  have hR : pointCloudRecall pred gt η = 1 :=
    pointCloudSupportRatio_eq_one_iff.mpr ⟨hgt, h₂⟩
  rw [pointCloudFScore_def, hP, hR]
  norm_num

/-- Mutual `Metric.infDist` `< η` coverage between nonempty clouds yields
`pointCloudFScore = 1`. -/
theorem pointCloudFScore_eq_one_of_infDist_lt {pred gt : Finset X} {η : ℝ}
    (hpred : pred.Nonempty) (hgt : gt.Nonempty)
    (h₁ : ∀ x ∈ pred, Metric.infDist x (gt : Set X) < η)
    (h₂ : ∀ y ∈ gt, Metric.infDist y (pred : Set X) < η) :
    pointCloudFScore pred gt η = 1 := by
  refine pointCloudFScore_eq_one_of_dist_lt hpred hgt ?_ ?_
  · intro x hx
    exact (Metric.infDist_lt_iff (Finset.coe_nonempty.mpr hgt)).mp (h₁ x hx)
  · intro y hy
    exact (Metric.infDist_lt_iff (Finset.coe_nonempty.mpr hpred)).mp (h₂ y hy)

/-- Exact characterization of when `pointCloudFScore pred gt η = 1`. -/
theorem pointCloudFScore_eq_one_iff {pred gt : Finset X} {η : ℝ} :
    pointCloudFScore pred gt η = 1 ↔
      pred.Nonempty ∧ gt.Nonempty ∧
        (∀ x ∈ pred, ∃ y ∈ gt, dist x y < η) ∧ (∀ y ∈ gt, ∃ x ∈ pred, dist y x < η) := by
  constructor
  · intro hF
    have hP_nonneg := pointCloudPrecision_nonneg pred gt η
    have hR_nonneg := pointCloudRecall_nonneg pred gt η
    have hP_le := pointCloudPrecision_le_one pred gt η
    have hR_le := pointCloudRecall_le_one pred gt η
    have hsum_ne : pointCloudPrecision pred gt η + pointCloudRecall pred gt η ≠ 0 := by
      intro hsum
      have hP0 : pointCloudPrecision pred gt η = 0 := by linarith
      have hF0 : pointCloudFScore pred gt η = 0 := pointCloudFScore_eq_zero_of_zero (Or.inl hP0)
      linarith
    rw [pointCloudFScore_def, div_eq_one_iff_eq hsum_ne] at hF
    have hPR :
        pointCloudPrecision pred gt η * (1 - pointCloudRecall pred gt η) +
          pointCloudRecall pred gt η * (1 - pointCloudPrecision pred gt η) = 0 := by linarith
    have ht₁ : 0 ≤ pointCloudPrecision pred gt η * (1 - pointCloudRecall pred gt η) :=
      mul_nonneg hP_nonneg (sub_nonneg.mpr hR_le)
    have ht₂ : 0 ≤ pointCloudRecall pred gt η * (1 - pointCloudPrecision pred gt η) :=
      mul_nonneg hR_nonneg (sub_nonneg.mpr hP_le)
    have ht₁0 : pointCloudPrecision pred gt η * (1 - pointCloudRecall pred gt η) = 0 := by linarith
    have ht₂0 : pointCloudRecall pred gt η * (1 - pointCloudPrecision pred gt η) = 0 := by linarith
    have hP_ne : pointCloudPrecision pred gt η ≠ 0 := by
      intro hP0
      rw [hP0, mul_zero, zero_mul, zero_add] at hF
      exact hsum_ne (by linarith)
    have hR_ne : pointCloudRecall pred gt η ≠ 0 := by
      intro hR0
      rw [hR0, mul_zero, add_zero] at hF
      exact hsum_ne (by linarith)
    have hR1 : pointCloudRecall pred gt η = 1 := by
      have : 1 - pointCloudRecall pred gt η = 0 := (mul_eq_zero.mp ht₁0).resolve_left hP_ne
      linarith
    have hP1 : pointCloudPrecision pred gt η = 1 := by
      have : 1 - pointCloudPrecision pred gt η = 0 := (mul_eq_zero.mp ht₂0).resolve_left hR_ne
      linarith
    obtain ⟨hpred, h₁⟩ := pointCloudSupportRatio_eq_one_iff.mp hP1
    obtain ⟨hgt, h₂⟩ := pointCloudSupportRatio_eq_one_iff.mp hR1
    exact ⟨hpred, hgt, h₁, h₂⟩
  · rintro ⟨hpred, hgt, h₁, h₂⟩
    exact pointCloudFScore_eq_one_of_dist_lt hpred hgt h₁ h₂

/-- Invariance of `pointCloudMatched` under isometric equivalences `e : X ≃ᵢ Y`. -/
theorem pointCloudMatched_image_isometry {Y : Type*} [PseudoMetricSpace Y]
    [DecidableEq Y] (e : X ≃ᵢ Y) (A B : Finset X) (η : ℝ) :
    pointCloudMatched (A.image e) (B.image e) η = (pointCloudMatched A B η).image e := by
  ext y
  simp only [mem_pointCloudMatched_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, z, ⟨w, hwB, rfl⟩, hdist⟩
    rw [e.dist_eq] at hdist
    exact ⟨x, ⟨hxA, w, hwB, hdist⟩, rfl⟩
  · rintro ⟨x, ⟨hxA, w, hwB, hdist⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, e w, ⟨w, hwB, rfl⟩, ?_⟩
    simpa [e.dist_eq] using hdist

/-- Isometry invariance of `Metric.pointCloudSupportRatio`. -/
theorem pointCloudSupportRatio_image_isometry {Y : Type*} [PseudoMetricSpace Y]
    [DecidableEq Y] (e : X ≃ᵢ Y) (A B : Finset X) (η : ℝ) :
    pointCloudSupportRatio (A.image e) (B.image e) η = pointCloudSupportRatio A B η := by
  rw [pointCloudSupportRatio_def, pointCloudSupportRatio_def,
    pointCloudMatched_image_isometry e A B η,
    Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]

/-- Isometry invariance of `Metric.pointCloudFScore`. -/
theorem pointCloudFScore_image_isometry {Y : Type*} [PseudoMetricSpace Y]
    [DecidableEq Y] (e : X ≃ᵢ Y) (pred gt : Finset X) (η : ℝ) :
    pointCloudFScore (pred.image e) (gt.image e) η = pointCloudFScore pred gt η := by
  rw [pointCloudFScore_def, pointCloudFScore_def, pointCloudPrecision_def,
    pointCloudRecall_def, pointCloudPrecision_def, pointCloudRecall_def,
    pointCloudSupportRatio_image_isometry, pointCloudSupportRatio_image_isometry]

end PointCloudCorrespondence

end Metric

namespace EuclideanGeometry

/-! ### M3C2 Oriented Cylindrical Local Surface Displacement -/

section M3C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Signed axial projection $\langle x - r, n \rangle$ of `x` relative to reference point `r`
along axis vector `n`. -/
def axialProj (r n x : E) : ℝ :=
  ⟪x - r, n⟫_ℝ

/-- Definitional unfolding of `EuclideanGeometry.axialProj`. -/
theorem axialProj_def (r n x : E) : axialProj r n x = ⟪x - r, n⟫_ℝ := rfl

/-- Axial projection at the reference point `r` vanishes. -/
@[simp, grind =]
theorem axialProj_self (r n : E) : axialProj r n r = 0 := by
  simp [axialProj_def]

/-- Axial projection along the zero axis vanishes. -/
@[simp, grind =]
theorem axialProj_zero_axis (r x : E) : axialProj r 0 x = 0 := by
  simp [axialProj_def]

/-- Reversing the axis negates `axialProj`. -/
@[simp, grind =]
theorem axialProj_neg_axis (r n x : E) : axialProj r (-n) x = -axialProj r n x := by
  simp [axialProj_def]

/-- Simultaneous left-translation invariance of `axialProj`. -/
@[simp, grind =]
theorem axialProj_add_left (a r n x : E) : axialProj (a + r) n (a + x) = axialProj r n x := by
  simp [axialProj_def, add_sub_add_left_eq_sub]

/-- Simultaneous right-translation invariance of `axialProj`. -/
@[simp, grind =]
theorem axialProj_add_right (r a n x : E) : axialProj (r + a) n (x + a) = axialProj r n x := by
  simp [axialProj_def, add_sub_add_right_eq_sub]

/-- Shifting a point by `t • n` shifts `axialProj` by `t * ‖n‖ ^ 2`. -/
theorem axialProj_add_smul (r n x : E) (t : ℝ) :
    axialProj r n (x + t • n) = axialProj r n x + t * ‖n‖ ^ 2 := by
  rw [axialProj_def, axialProj_def, add_sub_right_comm, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- Shifting a point by `t • n` along a unit axis (`‖n‖ = 1`) shifts `axialProj` by `t`. -/
theorem axialProj_add_smul_of_norm_eq_one (r : E) {n : E} (hn : ‖n‖ = 1) (x : E) (t : ℝ) :
    axialProj r n (x + t • n) = axialProj r n x + t := by
  rw [axialProj_add_smul, hn]
  ring

/-- Cauchy--Schwarz bound on `|axialProj r n x|`. -/
theorem abs_axialProj_le_dist_mul_norm (r n x : E) :
    |axialProj r n x| ≤ dist x r * ‖n‖ := by
  rw [axialProj_def, dist_eq_norm]
  exact abs_real_inner_le_norm (x - r) n

/-- Transverse vector component `(x - r) - axialProj r n x • n` orthogonal to a unit axis `n`. -/
def transverseOffset (r n x : E) : E :=
  (x - r) - axialProj r n x • n

/-- Definitional unfolding of `EuclideanGeometry.transverseOffset`. -/
theorem transverseOffset_def (r n x : E) :
    transverseOffset r n x = (x - r) - axialProj r n x • n := rfl

/-- Transverse offset at the reference point `r` vanishes. -/
@[simp, grind =]
theorem transverseOffset_self (r n : E) : transverseOffset r n r = 0 := by
  simp [transverseOffset_def]

/-- Transverse offset along the zero axis equals `x - r`. -/
@[simp, grind =]
theorem transverseOffset_zero_axis (r x : E) : transverseOffset r 0 x = x - r := by
  simp [transverseOffset_def]

/-- Reversing the axis leaves `transverseOffset` unchanged. -/
@[simp, grind =]
theorem transverseOffset_neg_axis (r n x : E) :
    transverseOffset r (-n) x = transverseOffset r n x := by
  simp [transverseOffset_def]

/-- Simultaneous left-translation invariance of `transverseOffset`. -/
@[simp, grind =]
theorem transverseOffset_add_left (a r n x : E) :
    transverseOffset (a + r) n (a + x) = transverseOffset r n x := by
  simp [transverseOffset_def, add_sub_add_left_eq_sub]

/-- Simultaneous right-translation invariance of `transverseOffset`. -/
@[simp, grind =]
theorem transverseOffset_add_right (r a n x : E) :
    transverseOffset (r + a) n (x + a) = transverseOffset r n x := by
  simp [transverseOffset_def, add_sub_add_right_eq_sub]

/-- Shifting a point by `t • n` along a unit axis (`‖n‖ = 1`) preserves `transverseOffset`. -/
theorem transverseOffset_add_smul_of_norm_eq_one (r : E) {n : E} (hn : ‖n‖ = 1) (x : E) (t : ℝ) :
    transverseOffset r n (x + t • n) = transverseOffset r n x := by
  rw [transverseOffset_def, transverseOffset_def, axialProj_add_smul_of_norm_eq_one r hn x t,
    add_smul, add_sub_right_comm]
  abel

/-- Reconstruction of `x - r` as axial plus transverse components. -/
theorem axialProj_smul_add_transverseOffset (r n x : E) :
    axialProj r n x • n + transverseOffset r n x = x - r := by
  rw [transverseOffset_def, add_sub_cancel]

/-- For a unit axis `‖n‖ = 1`, `transverseOffset r n x` is orthogonal to `n`. -/
theorem inner_transverseOffset_axis (r : E) {n : E} (hn : ‖n‖ = 1) (x : E) :
    ⟪transverseOffset r n x, n⟫_ℝ = 0 := by
  rw [transverseOffset_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    axialProj_def]
  ring

/-- Orthogonal Pythagorean identity for a unit axis `‖n‖ = 1`:
`‖x - r‖ ^ 2 = axialProj r n x ^ 2 + ‖transverseOffset r n x‖ ^ 2`. -/
theorem norm_sq_sub_eq_axialProj_sq_add_transverseOffset_sq (r : E) {n : E} (hn : ‖n‖ = 1)
    (x : E) :
    ‖x - r‖ ^ 2 = axialProj r n x ^ 2 + ‖transverseOffset r n x‖ ^ 2 := by
  have hrecon : x - r = axialProj r n x • n + transverseOffset r n x :=
    (axialProj_smul_add_transverseOffset r n x).symm
  have horth : ⟪axialProj r n x • n, transverseOffset r n x⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, inner_transverseOffset_axis r hn x, mul_zero]
  rw [hrecon, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hn,
    mul_one, sq_abs]

/-- Along a unit axis `‖n‖ = 1`, `|axialProj r n x| ≤ dist x r`. -/
theorem abs_axialProj_le_dist (r : E) {n : E} (hn : ‖n‖ = 1) (x : E) :
    |axialProj r n x| ≤ dist x r := by
  simpa [hn] using abs_axialProj_le_dist_mul_norm r n x

/-- Along a unit axis `‖n‖ = 1`, `‖transverseOffset r n x‖ ≤ dist x r`. -/
theorem norm_transverseOffset_le_dist (r : E) {n : E} (hn : ‖n‖ = 1) (x : E) :
    ‖transverseOffset r n x‖ ≤ dist x r := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_sub_eq_axialProj_sq_add_transverseOffset_sq r hn x]
  linarith [sq_nonneg (axialProj r n x)]

/-- Finite cylindrical neighborhood of radius `R` and half-height `H` centered at `r` with axis `n`
intersected with point cloud `P`. -/
noncomputable def cylinderNeighborhood (r n : E) (R H : ℝ) (P : Finset E) : Finset E :=
  P.filter fun x ↦ |axialProj r n x| ≤ H ∧ ‖transverseOffset r n x‖ ≤ R

/-- Definitional unfolding of `EuclideanGeometry.cylinderNeighborhood`. -/
theorem cylinderNeighborhood_def (r n : E) (R H : ℝ) (P : Finset E) :
    cylinderNeighborhood r n R H P =
      P.filter fun x ↦ |axialProj r n x| ≤ H ∧ ‖transverseOffset r n x‖ ≤ R := rfl

/-- Membership characterization of `EuclideanGeometry.cylinderNeighborhood`. -/
@[simp, grind =]
theorem mem_cylinderNeighborhood_iff {r n : E} {R H : ℝ} {P : Finset E} {x : E} :
    x ∈ cylinderNeighborhood r n R H P ↔
      x ∈ P ∧ |axialProj r n x| ≤ H ∧ ‖transverseOffset r n x‖ ≤ R := by
  rw [cylinderNeighborhood_def, Finset.mem_filter]

/-- Cylindrical neighborhood of the empty cloud is empty. -/
@[simp, grind =]
theorem cylinderNeighborhood_empty (r n : E) (R H : ℝ) :
    cylinderNeighborhood r n R H (∅ : Finset E) = ∅ := by
  ext x
  simp

/-- Reversing the cylinder axis leaves `cylinderNeighborhood` unchanged. -/
@[simp, grind =]
theorem cylinderNeighborhood_neg_axis (r n : E) (R H : ℝ) (P : Finset E) :
    cylinderNeighborhood r (-n) R H P = cylinderNeighborhood r n R H P := by
  ext x
  simp [abs_neg]

/-- Every cylindrical neighborhood is a subset of `P`. -/
theorem cylinderNeighborhood_subset (r n : E) (R H : ℝ) (P : Finset E) :
    cylinderNeighborhood r n R H P ⊆ P := by
  intro x hx
  exact (mem_cylinderNeighborhood_iff.mp hx).1

/-- Monotonicity of `cylinderNeighborhood` in radius `R` and half-height `H`. -/
theorem cylinderNeighborhood_mono (r n : E) {R₁ R₂ H₁ H₂ : ℝ} (hR : R₁ ≤ R₂) (hH : H₁ ≤ H₂)
    (P : Finset E) :
    cylinderNeighborhood r n R₁ H₁ P ⊆ cylinderNeighborhood r n R₂ H₂ P := by
  intro x hx
  rcases mem_cylinderNeighborhood_iff.mp hx with ⟨hxP, hxH, hxR⟩
  exact mem_cylinderNeighborhood_iff.mpr ⟨hxP, hxH.trans hH, hxR.trans hR⟩

/-- A negative radius or negative half-height yields an empty cylindrical neighborhood. -/
theorem cylinderNeighborhood_eq_empty_of_lt_zero (r n : E) {R H : ℝ} (h : R < 0 ∨ H < 0)
    (P : Finset E) :
    cylinderNeighborhood r n R H P = ∅ := by
  ext x
  simp only [mem_cylinderNeighborhood_iff, Finset.notMem_empty, iff_false, not_and]
  rintro _ hxH hxR
  rcases h with hR | hH
  · linarith [norm_nonneg (transverseOffset r n x)]
  · linarith [abs_nonneg (axialProj r n x)]

/-- Translation equivariance of `cylinderNeighborhood` under `a +ᵥ P`. -/
theorem cylinderNeighborhood_vadd [DecidableEq E] (a r n : E) (R H : ℝ) (P : Finset E) :
    cylinderNeighborhood (a + r) n R H (a +ᵥ P) = a +ᵥ cylinderNeighborhood r n R H P := by
  ext x
  simp only [mem_cylinderNeighborhood_iff, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨⟨y, hyP, rfl⟩, hyH, hyR⟩
    rw [axialProj_add_left] at hyH
    rw [transverseOffset_add_left] at hyR
    exact ⟨y, ⟨hyP, hyH, hyR⟩, rfl⟩
  · rintro ⟨y, ⟨hyP, hyH, hyR⟩, rfl⟩
    refine ⟨⟨y, hyP, rfl⟩, ?_, ?_⟩
    · simpa [axialProj_add_left] using hyH
    · simpa [transverseOffset_add_left] using hyR

/-- Every point in a unit-axis cylindrical neighborhood of radius `R` and half-height `H` lies
within Euclidean distance `√(H ^ 2 + R ^ 2)` of `r`. -/
theorem mem_closedBall_of_mem_cylinderNeighborhood {r n : E} (hn : ‖n‖ = 1) {R H : ℝ}
    {P : Finset E} {x : E} (hx : x ∈ cylinderNeighborhood r n R H P) :
    x ∈ Metric.closedBall r √(H ^ 2 + R ^ 2) := by
  rcases mem_cylinderNeighborhood_iff.mp hx with ⟨_, hxH, hxR⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - r‖ ^ 2 ≤ H ^ 2 + R ^ 2 := by
    rw [norm_sq_sub_eq_axialProj_sq_add_transverseOffset_sq r hn x, ← sq_abs (axialProj r n x)]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hxH 2)
      (pow_le_pow_left₀ (norm_nonneg _) hxR 2)
  exact Real.le_sqrt_of_sq_le hsq

/-- Mean axial projection of a finite point set `S` along axis `n` relative to `r` (defaulting
to `0` when `S = ∅`). -/
noncomputable def meanAxialProj (r n : E) (S : Finset E) : ℝ :=
  (∑ x ∈ S, axialProj r n x) / (S.card : ℝ)

/-- Definitional unfolding of `EuclideanGeometry.meanAxialProj`. -/
theorem meanAxialProj_def (r n : E) (S : Finset E) :
    meanAxialProj r n S = (∑ x ∈ S, axialProj r n x) / (S.card : ℝ) := rfl

/-- Mean axial projection of the empty finset is `0`. -/
@[simp, grind =]
theorem meanAxialProj_empty (r n : E) : meanAxialProj r n (∅ : Finset E) = 0 := by
  simp [meanAxialProj_def]

/-- Mean axial projection of a singleton `{x}` equals `axialProj r n x`. -/
@[simp, grind =]
theorem meanAxialProj_singleton (r n x : E) : meanAxialProj r n {x} = axialProj r n x := by
  simp [meanAxialProj_def]

/-- Mean axial projection along the zero axis is `0`. -/
@[simp, grind =]
theorem meanAxialProj_zero_axis (r : E) (S : Finset E) : meanAxialProj r 0 S = 0 := by
  simp [meanAxialProj_def]

/-- Reversing the axis negates `meanAxialProj`. -/
@[simp, grind =]
theorem meanAxialProj_neg_axis (r n : E) (S : Finset E) :
    meanAxialProj r (-n) S = -meanAxialProj r n S := by
  simp [meanAxialProj_def, Finset.sum_neg_distrib, neg_div]

/-- Translation invariance of `meanAxialProj` under `a +ᵥ S`. -/
theorem meanAxialProj_vadd [DecidableEq E] (a r n : E) (S : Finset E) :
    meanAxialProj (a + r) n (a +ᵥ S) = meanAxialProj r n S := by
  rw [meanAxialProj_def, meanAxialProj_def, ← Finset.image_vadd]
  have hinj : Function.Injective (fun y : E ↦ a +ᵥ y) := fun y₁ y₂ h ↦ by
    simpa [vadd_eq_add] using h
  rw [Finset.card_image_of_injective _ hinj, Finset.sum_image (fun y₁ _ y₂ _ h ↦ hinj h)]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [vadd_eq_add]

/-- If `S` is nonempty and every point of `S` has the same axial projection `c`, then
`meanAxialProj r n S = c`. -/
theorem meanAxialProj_eq_of_forall_eq (r n : E) {S : Finset E} (hS : S.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ S, axialProj r n x = c) :
    meanAxialProj r n S = c := by
  rw [meanAxialProj_def, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  field_simp [hne]

/-- Bound on `|meanAxialProj r n S|` from a uniform bound on `|axialProj r n x|` over nonempty
`S`. -/
theorem abs_meanAxialProj_le (r n : E) {S : Finset E} (hS : S.Nonempty) {H : ℝ}
    (hH : ∀ x ∈ S, |axialProj r n x| ≤ H) :
    |meanAxialProj r n S| ≤ H := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [meanAxialProj_def, abs_div, Nat.abs_cast, div_le_iff₀ hpos]
  calc
    |∑ x ∈ S, axialProj r n x| ≤ ∑ x ∈ S, |axialProj r n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, H := Finset.sum_le_sum hH
    _ = H * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Signed M3C2 local surface displacement from reference point cloud `P₁` to compared cloud `P₂`
inside the cylinder of radius `R` and half-height `H` centered at `r` along axis `n`. -/
noncomputable def m3c2SignedDist (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) : ℝ :=
  meanAxialProj r n (cylinderNeighborhood r n R H P₂) -
    meanAxialProj r n (cylinderNeighborhood r n R H P₁)

/-- Definitional unfolding of `EuclideanGeometry.m3c2SignedDist`. -/
theorem m3c2SignedDist_def (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2SignedDist r n R H P₁ P₂ =
      meanAxialProj r n (cylinderNeighborhood r n R H P₂) -
        meanAxialProj r n (cylinderNeighborhood r n R H P₁) := rfl

/-- Signed M3C2 displacement of a cloud to itself vanishes. -/
@[simp, grind =]
theorem m3c2SignedDist_self (r n : E) (R H : ℝ) (P : Finset E) :
    m3c2SignedDist r n R H P P = 0 := by
  simp [m3c2SignedDist_def]

/-- Signed M3C2 displacement along the zero axis vanishes. -/
@[simp, grind =]
theorem m3c2SignedDist_zero_axis (r : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2SignedDist r 0 R H P₁ P₂ = 0 := by
  simp [m3c2SignedDist_def]

/-- Reversing the cylinder axis negates `m3c2SignedDist`. -/
@[simp, grind =]
theorem m3c2SignedDist_neg_axis (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2SignedDist r (-n) R H P₁ P₂ = -m3c2SignedDist r n R H P₁ P₂ := by
  simp [m3c2SignedDist_def]
  ring

/-- Antisymmetry of signed M3C2 displacement under swapping `P₁` and `P₂`. -/
theorem m3c2SignedDist_comm (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2SignedDist r n R H P₁ P₂ = -m3c2SignedDist r n R H P₂ P₁ := by
  rw [m3c2SignedDist_def, m3c2SignedDist_def]
  ring

/-- Cocycle additivity of signed M3C2 displacement across three clouds at fixed `(r, n, R, H)`. -/
theorem m3c2SignedDist_add_trans (r n : E) (R H : ℝ) (P₁ P₂ P₃ : Finset E) :
    m3c2SignedDist r n R H P₁ P₂ + m3c2SignedDist r n R H P₂ P₃ =
      m3c2SignedDist r n R H P₁ P₃ := by
  rw [m3c2SignedDist_def, m3c2SignedDist_def, m3c2SignedDist_def]
  ring

/-- Translation invariance of signed M3C2 displacement under shifting `r`, `P₁`, and `P₂` by
`a`. -/
theorem m3c2SignedDist_vadd [DecidableEq E] (a r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2SignedDist (a + r) n R H (a +ᵥ P₁) (a +ᵥ P₂) = m3c2SignedDist r n R H P₁ P₂ := by
  rw [m3c2SignedDist_def, m3c2SignedDist_def, cylinderNeighborhood_vadd, cylinderNeighborhood_vadd,
    meanAxialProj_vadd, meanAxialProj_vadd]

/-- Signed M3C2 displacement between two nonempty cylindrical neighborhoods with constant axial
coordinates `c₁` and `c₂` equals `c₂ - c₁`. -/
theorem m3c2SignedDist_eq_sub_of_forall_axialProj (r n : E) (R H : ℝ) {P₁ P₂ : Finset E}
    (h₁ : (cylinderNeighborhood r n R H P₁).Nonempty)
    (h₂ : (cylinderNeighborhood r n R H P₂).Nonempty) {c₁ c₂ : ℝ}
    (hc₁ : ∀ x ∈ cylinderNeighborhood r n R H P₁, axialProj r n x = c₁)
    (hc₂ : ∀ y ∈ cylinderNeighborhood r n R H P₂, axialProj r n y = c₂) :
    m3c2SignedDist r n R H P₁ P₂ = c₂ - c₁ := by
  rw [m3c2SignedDist_def, meanAxialProj_eq_of_forall_eq r n h₂ hc₂,
    meanAxialProj_eq_of_forall_eq r n h₁ hc₁]

/-- Unsigned M3C2 local surface distance between `P₁` and `P₂` inside the cylinder of radius `R`
and half-height `H` centered at `r` along axis `n`. -/
noncomputable def m3c2Dist (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) : ℝ :=
  |m3c2SignedDist r n R H P₁ P₂|

/-- Definitional unfolding of `EuclideanGeometry.m3c2Dist`. -/
theorem m3c2Dist_def (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2Dist r n R H P₁ P₂ = |m3c2SignedDist r n R H P₁ P₂| := rfl

/-- Unsigned M3C2 distance is nonnegative. -/
theorem m3c2Dist_nonneg (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    0 ≤ m3c2Dist r n R H P₁ P₂ :=
  abs_nonneg _

/-- Unsigned M3C2 distance from a cloud to itself is `0`. -/
@[simp, grind =]
theorem m3c2Dist_self (r n : E) (R H : ℝ) (P : Finset E) :
    m3c2Dist r n R H P P = 0 := by
  simp [m3c2Dist_def]

/-- Unsigned M3C2 distance along the zero axis is `0`. -/
@[simp, grind =]
theorem m3c2Dist_zero_axis (r : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2Dist r 0 R H P₁ P₂ = 0 := by
  simp [m3c2Dist_def]

/-- Reversing the cylinder axis preserves `m3c2Dist`. -/
@[simp, grind =]
theorem m3c2Dist_neg_axis (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2Dist r (-n) R H P₁ P₂ = m3c2Dist r n R H P₁ P₂ := by
  simp [m3c2Dist_def]

/-- Symmetry of unsigned M3C2 distance in `P₁` and `P₂`. -/
theorem m3c2Dist_comm (r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2Dist r n R H P₁ P₂ = m3c2Dist r n R H P₂ P₁ := by
  rw [m3c2Dist_def, m3c2Dist_def, m3c2SignedDist_comm, abs_neg]

/-- Translation invariance of unsigned M3C2 distance under shifting `r`, `P₁`, and `P₂` by `a`. -/
theorem m3c2Dist_vadd [DecidableEq E] (a r n : E) (R H : ℝ) (P₁ P₂ : Finset E) :
    m3c2Dist (a + r) n R H (a +ᵥ P₁) (a +ᵥ P₂) = m3c2Dist r n R H P₁ P₂ := by
  rw [m3c2Dist_def, m3c2Dist_def, m3c2SignedDist_vadd]

/-- Triangle inequality for `m3c2Dist` at fixed cylinder parameters `(r, n, R, H)`. -/
theorem m3c2Dist_triangle (r n : E) (R H : ℝ) (P₁ P₂ P₃ : Finset E) :
    m3c2Dist r n R H P₁ P₃ ≤ m3c2Dist r n R H P₁ P₂ + m3c2Dist r n R H P₂ P₃ := by
  rw [m3c2Dist_def, m3c2Dist_def, m3c2Dist_def, ← m3c2SignedDist_add_trans r n R H P₁ P₂ P₃]
  exact abs_add_le _ _

/-- Height bound: when both cylindrical neighborhoods are nonempty, `m3c2Dist ≤ 2 * H`. -/
theorem m3c2Dist_le_add_height (r n : E) (R H : ℝ) {P₁ P₂ : Finset E}
    (h₁ : (cylinderNeighborhood r n R H P₁).Nonempty)
    (h₂ : (cylinderNeighborhood r n R H P₂).Nonempty) :
    m3c2Dist r n R H P₁ P₂ ≤ 2 * H := by
  have hm₁ : |meanAxialProj r n (cylinderNeighborhood r n R H P₁)| ≤ H :=
    abs_meanAxialProj_le r n h₁ fun x hx ↦ (mem_cylinderNeighborhood_iff.mp hx).2.1
  have hm₂ : |meanAxialProj r n (cylinderNeighborhood r n R H P₂)| ≤ H :=
    abs_meanAxialProj_le r n h₂ fun x hx ↦ (mem_cylinderNeighborhood_iff.mp hx).2.1
  rw [m3c2Dist_def, m3c2SignedDist_def]
  calc
    |meanAxialProj r n (cylinderNeighborhood r n R H P₂) -
        meanAxialProj r n (cylinderNeighborhood r n R H P₁)|
        ≤ |meanAxialProj r n (cylinderNeighborhood r n R H P₂)| +
            |meanAxialProj r n (cylinderNeighborhood r n R H P₁)| := abs_sub _ _
    _ ≤ H + H := add_le_add hm₂ hm₁
    _ = 2 * H := by ring

/-- Unsigned M3C2 distance between two nonempty cylindrical neighborhoods with constant axial
coordinates `c₁` and `c₂` equals `|c₂ - c₁|`. -/
theorem m3c2Dist_eq_abs_sub_of_forall_axialProj (r n : E) (R H : ℝ) {P₁ P₂ : Finset E}
    (h₁ : (cylinderNeighborhood r n R H P₁).Nonempty)
    (h₂ : (cylinderNeighborhood r n R H P₂).Nonempty) {c₁ c₂ : ℝ}
    (hc₁ : ∀ x ∈ cylinderNeighborhood r n R H P₁, axialProj r n x = c₁)
    (hc₂ : ∀ y ∈ cylinderNeighborhood r n R H P₂, axialProj r n y = c₂) :
    m3c2Dist r n R H P₁ P₂ = |c₂ - c₁| := by
  rw [m3c2Dist_def, m3c2SignedDist_eq_sub_of_forall_axialProj r n R H h₁ h₂ hc₁ hc₂]

/-- Two nonempty cylindrical neighborhoods sharing the same constant axial coordinate `c` (such as
purely transverse perturbations orthogonal to `n`) have zero M3C2 displacement. -/
theorem m3c2Dist_eq_zero_of_forall_axialProj_eq (r n : E) (R H : ℝ) {P₁ P₂ : Finset E}
    (h₁ : (cylinderNeighborhood r n R H P₁).Nonempty)
    (h₂ : (cylinderNeighborhood r n R H P₂).Nonempty) {c : ℝ}
    (hc₁ : ∀ x ∈ cylinderNeighborhood r n R H P₁, axialProj r n x = c)
    (hc₂ : ∀ y ∈ cylinderNeighborhood r n R H P₂, axialProj r n y = c) :
    m3c2Dist r n R H P₁ P₂ = 0 := by
  rw [m3c2Dist_eq_abs_sub_of_forall_axialProj r n R H h₁ h₂ hc₁ hc₂, sub_self, abs_zero]

end M3C2

end EuclideanGeometry

/-! ### Concrete `EuclideanSpace ℝ (Fin 3)` Positive and Negative Witnesses -/

section EuclideanFinThreeWitnesses

private lemma dist_euclideanFinThree (a b : EuclideanSpace ℝ (Fin 3)) :
    dist a b = √((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma norm_euclideanFinThree (a : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ = √(a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euclideanFinThree (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

namespace Metric

/-- Concrete 3D partial-match witness on `EuclideanSpace ℝ (Fin 3)`: precision `2 / 3`,
recall `1 / 2`, and F-score `4 / 7 ∈ (0, 1)`. -/
theorem exists_pointCloudFScore_partial_euclideanSpace_fin_three :
    ∃ pred gt : Finset (EuclideanSpace ℝ (Fin 3)),
      pred.card = 3 ∧ gt.card = 2 ∧
      pointCloudPrecision pred gt 1 = 2 / 3 ∧
      pointCloudRecall pred gt 1 = 1 / 2 ∧
      pointCloudFScore pred gt 1 = 4 / 7 := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[10, 0, 0]
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[5, 0, 0]
  have hp₀₁ : p₀ ≠ p₁ := by intro h; have h0 := congrArg (fun v ↦ v 0) h; norm_num [p₀, p₁] at h0
  have hp₀₂ : p₀ ≠ p₂ := by intro h; have h0 := congrArg (fun v ↦ v 0) h; norm_num [p₀, p₂] at h0
  have hp₁₂ : p₁ ≠ p₂ := by intro h; have h0 := congrArg (fun v ↦ v 0) h; norm_num [p₁, p₂] at h0
  have hq₀₁ : q₀ ≠ q₁ := by intro h; have h0 := congrArg (fun v ↦ v 0) h; norm_num [q₀, q₁] at h0
  let pred : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂}
  let gt : Finset (EuclideanSpace ℝ (Fin 3)) := {q₀, q₁}
  have hpred_card : pred.card = 3 := by
    simp [pred, hp₀₁, hp₀₂, hp₁₂]
  have hgt_card : gt.card = 2 := by
    simp [gt, hq₀₁]
  have hd_p₀_q₀ : dist p₀ q₀ = 1 / 2 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₀, q₀]
  have hd_p₁_q₀ : dist p₁ q₀ = 1 / 2 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₁, q₀]
  have hd_p₂_q₀ : dist p₂ q₀ = 19 / 2 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₂, q₀]
  have hd_p₂_q₁ : dist p₂ q₁ = 5 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₂, q₁]
  have hd_q₁_p₀ : dist q₁ p₀ = 5 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [q₁, p₀]
  have hd_q₁_p₁ : dist q₁ p₁ = 4 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [q₁, p₁]
  have hm_pg : pointCloudMatched pred gt 1 = {p₀, p₁} := by
    ext x
    simp only [mem_pointCloudMatched_iff, Finset.mem_insert, Finset.mem_singleton, pred, gt]
    constructor
    · rintro ⟨(rfl | rfl | rfl), y, (rfl | rfl), hlt⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · linarith [hd_p₂_q₀]
      · linarith [hd_p₂_q₁]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, q₀, Or.inl rfl, by linarith [hd_p₀_q₀]⟩
      · exact ⟨Or.inr (Or.inl rfl), q₀, Or.inl rfl, by linarith [hd_p₁_q₀]⟩
  have hm_gp : pointCloudMatched gt pred 1 = {q₀} := by
    ext y
    simp only [mem_pointCloudMatched_iff, Finset.mem_insert, Finset.mem_singleton, pred, gt]
    constructor
    · rintro ⟨(rfl | rfl), x, (rfl | rfl | rfl), hlt⟩
      · rfl
      · rfl
      · rfl
      · linarith [hd_q₁_p₀]
      · linarith [hd_q₁_p₁]
      · linarith [dist_comm p₂ q₁ ▸ hd_p₂_q₁]
    · rintro rfl
      exact ⟨Or.inl rfl, p₀, Or.inl rfl, by linarith [dist_comm p₀ q₀ ▸ hd_p₀_q₀]⟩
  have hP : pointCloudPrecision pred gt 1 = 2 / 3 := by
    rw [pointCloudPrecision_def, pointCloudSupportRatio_def, hm_pg, hpred_card]
    simp [hp₀₁]
  have hR : pointCloudRecall pred gt 1 = 1 / 2 := by
    rw [pointCloudRecall_def, pointCloudSupportRatio_def, hm_gp, hgt_card]
    simp
  have hF : pointCloudFScore pred gt 1 = 4 / 7 := by
    rw [pointCloudFScore_def, hP, hR]
    norm_num
  exact ⟨pred, gt, hpred_card, hgt_card, hP, hR, hF⟩

/-- Concrete 3D positive witness on `EuclideanSpace ℝ (Fin 3)`: distinct clouds forming a
mutual `1`-cover have `pointCloudFScore = 1`. -/
theorem exists_pointCloudFScore_eq_one_euclideanSpace_fin_three :
    ∃ pred gt : Finset (EuclideanSpace ℝ (Fin 3)),
      pred ≠ gt ∧ pointCloudFScore pred gt 1 = 1 := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 2, 0]
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2]
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 2, -1 / 2]
  let pred : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁}
  let gt : Finset (EuclideanSpace ℝ (Fin 3)) := {q₀, q₁}
  have hne : pred ≠ gt := by
    intro heq
    have hp : p₀ ∈ gt := heq ▸ Finset.mem_insert_self p₀ {p₁}
    simp only [gt, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h
    · have h2 := congrArg (fun v ↦ v 2) h; norm_num [p₀, q₀] at h2
    · have h1 := congrArg (fun v ↦ v 1) h; norm_num [p₀, q₁] at h1
  have hd₀ : dist p₀ q₀ = 1 / 2 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₀, q₀]
  have hd₁ : dist p₁ q₁ = 1 / 2 := by
    rw [dist_euclideanFinThree, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [p₁, q₁]
  refine ⟨pred, gt, hne, pointCloudFScore_eq_one_of_dist_lt ⟨p₀, by simp [pred]⟩
    ⟨q₀, by simp [gt]⟩ ?_ ?_⟩
  · intro x hx
    simp only [pred, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨q₀, by simp [gt], by linarith [hd₀]⟩
    · exact ⟨q₁, by simp [gt], by linarith [hd₁]⟩
  · intro y hy
    simp only [gt, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨p₀, by simp [pred], by linarith [dist_comm p₀ q₀ ▸ hd₀]⟩
    · exact ⟨p₁, by simp [pred], by linarith [dist_comm p₁ q₁ ▸ hd₁]⟩

/-- Concrete 3D negative witness on `EuclideanSpace ℝ (Fin 3)`: nonempty disjoint clouds
separated by distance `≥ 3` have `pointCloudFScore = 0` at threshold `η = 1`. -/
theorem exists_pointCloudFScore_disjoint_eq_zero_euclideanSpace_fin_three :
    ∃ pred gt : Finset (EuclideanSpace ℝ (Fin 3)),
      pred.Nonempty ∧ gt.Nonempty ∧ pointCloudFScore pred gt 1 = 0 := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 3]
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 3]
  let pred : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁}
  let gt : Finset (EuclideanSpace ℝ (Fin 3)) := {q₀, q₁}
  have hP0 : pointCloudPrecision pred gt 1 = 0 := by
    rw [pointCloudPrecision_def, pointCloudSupportRatio_eq_zero_iff]
    right
    intro x hx y hy
    simp only [pred, gt, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [dist_euclideanFinThree]; norm_num [p₀, q₀]
    · rw [dist_euclideanFinThree]; norm_num [p₀, q₁]
    · rw [dist_euclideanFinThree]; norm_num [p₁, q₀]
    · rw [dist_euclideanFinThree]; norm_num [p₁, q₁]
  exact ⟨pred, gt, ⟨p₀, by simp [pred]⟩, ⟨q₀, by simp [gt]⟩,
    pointCloudFScore_eq_zero_of_zero (Or.inl hP0)⟩

end Metric

namespace EuclideanGeometry

/-- Concrete 3D positive witness on `EuclideanSpace ℝ (Fin 3)`: parallel planes `z = 1` and
`z = 3` (with radial and axial outliers filtered out by the cylinder) have M3C2 signed
displacement `2` and unsigned M3C2 distance `2`. -/
theorem exists_m3c2Dist_parallel_planes_pos_euclideanSpace_fin_three :
    ∃ r n : EuclideanSpace ℝ (Fin 3), ∃ P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 3)),
      ‖n‖ = 1 ∧
      (cylinderNeighborhood r n 2 5 P₁).Nonempty ∧
      (cylinderNeighborhood r n 2 5 P₂).Nonempty ∧
      m3c2SignedDist r n 2 5 P₁ P₂ = 2 ∧
      m3c2Dist r n 2 5 P₁ P₂ = 2 := by
  classical
  let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let n : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let a₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let a₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  let aOut : EuclideanSpace ℝ (Fin 3) := !₂[10, 0, 1]
  let b₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 3]
  let b₁ : EuclideanSpace ℝ (Fin 3) := !₂[-1, 1, 3]
  let bOut : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 20]
  let P₁ : Finset (EuclideanSpace ℝ (Fin 3)) := {a₀, a₁, aOut}
  let P₂ : Finset (EuclideanSpace ℝ (Fin 3)) := {b₀, b₁, bOut}
  have hn : ‖n‖ = 1 := by
    rw [norm_euclideanFinThree]
    norm_num [n]
  have hax_a₀ : axialProj r n a₀ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, a₀]
  have hax_a₁ : axialProj r n a₁ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, a₁]
  have hax_aOut : axialProj r n aOut = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, aOut]
  have hax_b₀ : axialProj r n b₀ = 3 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, b₀]
  have hax_b₁ : axialProj r n b₁ = 3 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, b₁]
  have hax_bOut : axialProj r n bOut = 20 := by
    rw [axialProj_def, inner_euclideanFinThree]
    norm_num [r, n, bOut]
  have htr_a₀ : ‖transverseOffset r n a₀‖ = 0 := by
    rw [transverseOffset_def, hax_a₀, norm_euclideanFinThree]
    norm_num [r, n, a₀]
  have htr_aOut : ‖transverseOffset r n aOut‖ = 10 := by
    rw [transverseOffset_def, hax_aOut, norm_euclideanFinThree,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [r, n, aOut]
  have htr_b₀ : ‖transverseOffset r n b₀‖ = 0 := by
    rw [transverseOffset_def, hax_b₀, norm_euclideanFinThree]
    norm_num [r, n, b₀]
  have ha₀_mem : a₀ ∈ cylinderNeighborhood r n 2 5 P₁ := by
    rw [mem_cylinderNeighborhood_iff, hax_a₀, htr_a₀]
    exact ⟨by simp [P₁], by norm_num, by norm_num⟩
  have hb₀_mem : b₀ ∈ cylinderNeighborhood r n 2 5 P₂ := by
    rw [mem_cylinderNeighborhood_iff, hax_b₀, htr_b₀]
    exact ⟨by simp [P₂], by norm_num, by norm_num⟩
  have hc₁ : ∀ x ∈ cylinderNeighborhood r n 2 5 P₁, axialProj r n x = 1 := by
    intro x hx
    rcases mem_cylinderNeighborhood_iff.mp hx with ⟨hxP, _, hxR⟩
    simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl | rfl
    · exact hax_a₀
    · exact hax_a₁
    · exfalso; linarith [htr_aOut]
  have hc₂ : ∀ y ∈ cylinderNeighborhood r n 2 5 P₂, axialProj r n y = 3 := by
    intro y hy
    rcases mem_cylinderNeighborhood_iff.mp hy with ⟨hyP, hyH, _⟩
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hyP
    rcases hyP with rfl | rfl | rfl
    · exact hax_b₀
    · exact hax_b₁
    · exfalso; rw [hax_bOut] at hyH; norm_num at hyH
  refine ⟨r, n, P₁, P₂, hn, ⟨a₀, ha₀_mem⟩, ⟨b₀, hb₀_mem⟩, ?_, ?_⟩
  · rw [m3c2SignedDist_eq_sub_of_forall_axialProj r n 2 5 ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ hc₁ hc₂]
    norm_num
  · rw [m3c2Dist_eq_abs_sub_of_forall_axialProj r n 2 5 ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ hc₁ hc₂]
    norm_num

/-- Concrete 3D transverse-perturbation witness on `EuclideanSpace ℝ (Fin 3)`: distinct clouds
related by nonzero perturbations orthogonal to `n` inside the cylinder have zero M3C2
displacement. -/
theorem exists_m3c2Dist_transverse_orth_eq_zero_euclideanSpace_fin_three :
    ∃ r n : EuclideanSpace ℝ (Fin 3), ∃ P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 3)),
      ‖n‖ = 1 ∧ P₁ ≠ P₂ ∧
      (cylinderNeighborhood r n 2 5 P₁).Nonempty ∧
      (cylinderNeighborhood r n 2 5 P₂).Nonempty ∧
      m3c2SignedDist r n 2 5 P₁ P₂ = 0 ∧
      m3c2Dist r n 2 5 P₁ P₂ = 0 := by
  classical
  let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let n : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let a₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let a₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  let b₀ : EuclideanSpace ℝ (Fin 3) := !₂[-1, 1, 1]
  let b₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, -2, 1]
  let P₁ : Finset (EuclideanSpace ℝ (Fin 3)) := {a₀, a₁}
  let P₂ : Finset (EuclideanSpace ℝ (Fin 3)) := {b₀, b₁}
  have hn : ‖n‖ = 1 := by
    rw [norm_euclideanFinThree]
    norm_num [n]
  have hne : P₁ ≠ P₂ := by
    intro heq
    have ha : a₀ ∈ P₂ := heq ▸ Finset.mem_insert_self a₀ {a₁}
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h
    · have h0 := congrArg (fun v ↦ v 0) h; norm_num [a₀, b₀] at h0
    · have h1 := congrArg (fun v ↦ v 1) h; norm_num [a₀, b₁] at h1
  have hax_a₀ : axialProj r n a₀ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]; norm_num [r, n, a₀]
  have hax_a₁ : axialProj r n a₁ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]; norm_num [r, n, a₁]
  have hax_b₀ : axialProj r n b₀ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]; norm_num [r, n, b₀]
  have hax_b₁ : axialProj r n b₁ = 1 := by
    rw [axialProj_def, inner_euclideanFinThree]; norm_num [r, n, b₁]
  have htr_a₀ : ‖transverseOffset r n a₀‖ = 0 := by
    rw [transverseOffset_def, hax_a₀, norm_euclideanFinThree]; norm_num [r, n, a₀]
  have htr_b₀ : ‖transverseOffset r n b₀‖ ≤ 2 := by
    rw [transverseOffset_def, hax_b₀, norm_euclideanFinThree]
    norm_num [r, n, b₀]
  have ha₀_mem : a₀ ∈ cylinderNeighborhood r n 2 5 P₁ := by
    rw [mem_cylinderNeighborhood_iff, hax_a₀, htr_a₀]
    exact ⟨by simp [P₁], by norm_num, by norm_num⟩
  have hb₀_mem : b₀ ∈ cylinderNeighborhood r n 2 5 P₂ := by
    rw [mem_cylinderNeighborhood_iff, hax_b₀]
    exact ⟨by simp [P₂], by norm_num, htr_b₀⟩
  have hc₁ : ∀ x ∈ cylinderNeighborhood r n 2 5 P₁, axialProj r n x = 1 := by
    intro x hx
    rcases mem_cylinderNeighborhood_iff.mp hx with ⟨hxP, _, _⟩
    simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact hax_a₀
    · exact hax_a₁
  have hc₂ : ∀ y ∈ cylinderNeighborhood r n 2 5 P₂, axialProj r n y = 1 := by
    intro y hy
    rcases mem_cylinderNeighborhood_iff.mp hy with ⟨hyP, _, _⟩
    simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hyP
    rcases hyP with rfl | rfl
    · exact hax_b₀
    · exact hax_b₁
  refine ⟨r, n, P₁, P₂, hn, hne, ⟨a₀, ha₀_mem⟩, ⟨b₀, hb₀_mem⟩, ?_, ?_⟩
  · rw [m3c2SignedDist_eq_sub_of_forall_axialProj r n 2 5 ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ hc₁ hc₂,
      sub_self]
  · exact m3c2Dist_eq_zero_of_forall_axialProj_eq r n 2 5 ⟨a₀, ha₀_mem⟩ ⟨b₀, hb₀_mem⟩ hc₁ hc₂

end EuclideanGeometry

end EuclideanFinThreeWitnesses
