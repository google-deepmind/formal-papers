module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Planar Noncrossing Segments, Hamiltonian Paths and Tours, and Axis-Aligned Rectangles

This module develops planar segment noncrossing on `EuclideanSpace ℝ (Fin 2)`, noncrossing
Hamiltonian paths and closed tours, Borel measurability of the worst noncrossing tour length,
existence of noncrossing Hamiltonian paths via 2-opt uncrossing, and axis-aligned rectangles with
edge-distance and unique-nearest-point niceness predicates:

* **Planar segment noncrossing** (`EuclideanGeometry.SegmentsNoncrossing`): symmetry and endpoint
  swap lemmas, linear functional separation criteria, non-collinear shared-endpoint intersection
  characterization, interior intersection of non-collinear segments, and the 2-opt uncrossing and
  strict length-decrease theorem (`EuclideanGeometry.not_segmentsNoncrossing_swap_and_dist_lt`).
* **Noncrossing Hamiltonian paths and tours** (`EuclideanGeometry.pathLength`,
  `EuclideanGeometry.IsNoncrossingPath`, `EuclideanGeometry.IsNoncrossingTour`,
  `EuclideanGeometry.worstNoncrossingTourLength`): upper and lower bounds on `[0, 1]^2`, Borel
  measurability (`EuclideanGeometry.measurableSet_isNoncrossingTour`,
  `EuclideanGeometry.measurable_worstNoncrossingTourLength`), and existence of noncrossing
  Hamiltonian paths between arbitrary prescribed endpoints for planar point sets in general
  position (`EuclideanGeometry.exists_isNoncrossingPath`).
* **Axis-aligned rectangles and niceness** (`EuclideanGeometry.PlanarBox`,
  `EuclideanGeometry.RectEdge`, `EuclideanGeometry.PlanarBox.edgeSet`,
  `EuclideanGeometry.PlanarBox.infDist_edgeSet`,
  `EuclideanGeometry.PlanarBox.IsNice`): `SetLike` carrier, area, compactness, Borel
  measurability, exact orthogonal edge distances, and unique-closest-point niceness with
  concrete unit-square witnesses.

## Main declarations

* `EuclideanGeometry.SegmentsNoncrossing`, `EuclideanGeometry.segmentsNoncrossing_def`,
  `EuclideanGeometry.segmentsNoncrossing_iff`, `EuclideanGeometry.SegmentsNoncrossing.symm`,
  `EuclideanGeometry.SegmentsNoncrossing.swap_left`,
  `EuclideanGeometry.SegmentsNoncrossing.swap_right`.
* `EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt`,
  `EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt_shared`,
  `EuclideanGeometry.segmentsNoncrossing_of_not_collinear_shared`,
  `EuclideanGeometry.mem_openSegment_of_mem_segment_inter_of_not_collinear`,
  `EuclideanGeometry.not_segmentsNoncrossing_swap_and_dist_lt`.
* `EuclideanGeometry.pathLength`, `EuclideanGeometry.pathLength_def`,
  `EuclideanGeometry.pathLength_nonneg`, `EuclideanGeometry.IsNoncrossingPath`,
  `EuclideanGeometry.isNoncrossingPath_def`, `EuclideanGeometry.isNoncrossingPath_iff`,
  `EuclideanGeometry.IsNoncrossingTour`, `EuclideanGeometry.isNoncrossingTour_def`,
  `EuclideanGeometry.isNoncrossingTour_iff`.
* `EuclideanGeometry.worstNoncrossingTourLength`,
  `EuclideanGeometry.worstNoncrossingTourLength_def`,
  `EuclideanGeometry.cycleTourLength_le_worstNoncrossingTourLength`,
  `EuclideanGeometry.worstNoncrossingTourLength_nonneg`,
  `EuclideanGeometry.worstNoncrossingTourLength_le_mul_sqrt_two`,
  `EuclideanGeometry.measurableSet_isNoncrossingTour`,
  `EuclideanGeometry.measurable_worstNoncrossingTourLength`,
  `EuclideanGeometry.exists_isNoncrossingPath`.
* `EuclideanGeometry.PlanarBox`, `EuclideanGeometry.PlanarBox.toSet`,
  `EuclideanGeometry.instSetLikePlanarBox`, `EuclideanGeometry.PlanarBox.mem_iff`,
  `EuclideanGeometry.PlanarBox.unitSquareBox`, `EuclideanGeometry.PlanarBox.area`,
  `EuclideanGeometry.PlanarBox.area_pos`, `EuclideanGeometry.PlanarBox.isClosed`,
  `EuclideanGeometry.PlanarBox.measurableSet`,
  `EuclideanGeometry.PlanarBox.isCompact`.
* `EuclideanGeometry.RectEdge`, `EuclideanGeometry.instFintypeRectEdge`,
  `EuclideanGeometry.PlanarBox.edgeSet`, `EuclideanGeometry.PlanarBox.infDist_edgeSet`,
  `EuclideanGeometry.PlanarBox.IsNice`, `EuclideanGeometry.PlanarBox.isNice_def`,
  `EuclideanGeometry.PlanarBox.isNice_iff`,
  `EuclideanGeometry.PlanarBox.isNice_iff_existsUnique`,
  `EuclideanGeometry.exists_isNoncrossingTour_unitCube`,
  `EuclideanGeometry.exists_isNice_unitSquareBox`.

## References

* Bodo Manthey, Jesse van Rhijn, *Approximation Ineffectiveness of a Tour-Untangling Heuristic*,
  arXiv:2302.11264 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace EuclideanGeometry

/-! ### Private geometric and algebraic helpers -/

private lemma fin2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma set_triple_perm23 {α : Type*} (x y z : α) :
    ({x, y, z} : Set α) = {x, z, y} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set_triple_cyc {α : Type*} (x y z : α) :
    ({x, y, z} : Set α) = {z, x, y} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma collinear_of_mem_segment {x y z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ x y) :
    Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (Set.mem_insert x _)]
  rcases hz with ⟨a, b, _, _, hab, rfl⟩
  refine ⟨y - x, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨b, ?_⟩
    have ha : a = 1 - b := by linarith
    rw [ha, vadd_eq_add]; module

private lemma linearFunctional_mem_segment_bounds {u v p : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hp : p ∈ segment ℝ u v) :
    min (f u) (f v) ≤ f p ∧ f p ≤ max (f u) (f v) := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨Convex.min_le_combo (f u) (f v) ha hb hab,
    Convex.combo_le_max (f u) (f v) ha hb hab⟩

private noncomputable def planarCrossLinearLeft (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun z := planarCross w z
  map_add' z₁ z₂ := planarCross_add_right w z₁ z₂
  map_smul' c z := by simp [planarCross_smul_right]

private lemma dist_add_lt_of_planarCross_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : planarCross u v ≠ 0) : ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hlag := planarCross_sq_add_inner_sq u v
  have hpos : 0 < planarCross u v ^ 2 := sq_pos_of_ne_zero h
  have hinner_sq : inner ℝ u v ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by nlinarith
  have hinner : inner ℝ u v < ‖u‖ * ‖v‖ := by
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hnorm_sq : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_add_sq_real]; linarith
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

private def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private lemma cyclicNext_injective {n : ℕ} : Function.Injective (cyclicNext (n := n)) := by
  intro i j hij
  have hmod : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val hij
  ext
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod; omega
  · have hj' : j.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hmod; omega
  · have hi' : i.val + 1 = n := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod; omega
  · omega

private lemma continuous_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hfin : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hfin Finset.univ

/-! ### Section 1: Planar Segment Noncrossing and 2-Opt Uncrossing -/

section SegmentNoncrossing

/-- Two planar line segments `segment ℝ u₁ v₁` and `segment ℝ u₂ v₂` are *noncrossing* if every
point in their intersection is a common endpoint of both segments. -/
def SegmentsNoncrossing (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂}

/-- Definitional unfolding of `EuclideanGeometry.SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_def (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂} :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.SegmentsNoncrossing`. -/
@[simp, grind =]
theorem segmentsNoncrossing_iff {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ {u₁, v₁} ∩ {u₂, v₂} :=
  Iff.rfl

/-- Segment noncrossing is symmetric in the two segments. -/
theorem SegmentsNoncrossing.symm {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₂ v₂ u₁ v₁ := by
  rw [segmentsNoncrossing_def, Set.inter_comm, Set.inter_comm {u₂, v₂}]
  exact h

/-- Reversing the endpoints of the first segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_left {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing v₁ u₁ u₂ v₂ := by
  have hpair : ({v₁, u₁} : Set (EuclideanSpace ℝ (Fin 2))) = {u₁, v₁} := by
    ext x; simp [or_comm]
  rw [segmentsNoncrossing_def, segment_symm, hpair]
  exact h

/-- Reversing the endpoints of the second segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_right {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₁ v₁ v₂ u₂ :=
  h.symm.swap_left.symm

/-- Two segments strictly separated by a real linear functional are disjoint and noncrossing. -/
theorem segmentsNoncrossing_of_linearFunctional_lt
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (h : max (f u₁) (f v₁) < min (f u₂) (f v₂)) :
    segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ = ∅ ∧ SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  have hemp : segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp₁ hp₂
    have h1 := (linearFunctional_mem_segment_bounds f hp₁).2
    have h2 := (linearFunctional_mem_segment_bounds f hp₂).1
    linarith
  exact ⟨hemp, fun _ hp ↦ by rw [hemp] at hp; exact hp.elim⟩

/-- Two segments sharing an endpoint `u₁` on opposite sides of a linear functional level set
intersect only at `{u₁}` and are noncrossing. -/
theorem segmentsNoncrossing_of_linearFunctional_lt_shared
    {u₁ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hv₁ : f v₁ < f u₁) (hv₂ : f u₁ < f v₂) :
    segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} ∧ SegmentsNoncrossing u₁ v₁ u₁ v₂ := by
  have heq : segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
      have hf₁ : f (a₁ • u₁ + b₁ • v₁) = f u₁ - b₁ * (f u₁ - f v₁) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₁ = 1 - b₁ by linarith]; ring
      have hf₂ : f (a₂ • u₁ + b₂ • v₂) = f u₁ + b₂ * (f v₂ - f u₁) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₂ = 1 - b₂ by linarith]; ring
      have hfeq : f (a₁ • u₁ + b₁ • v₁) = f (a₂ • u₁ + b₂ • v₂) := congrArg f hp₂.symm
      have hb₁_zero : b₁ = 0 := by
        have hmul : b₁ * (f u₁ - f v₁) = 0 := by nlinarith [sub_pos.mpr hv₁, sub_pos.mpr hv₂]
        exact (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hv₁).ne'
      rw [show a₁ = 1 by linarith, hb₁_zero, one_smul, zero_smul, add_zero]
    · intro hp; rw [hp]
      exact ⟨left_mem_segment ℝ u₁ v₁, left_mem_segment ℝ u₁ v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  have hpu : p = u₁ := by simpa [heq] using hp
  simp [hpu]

/-- Two segments sharing an endpoint `u` whose endpoints `{u, v₁, v₂}` are not collinear
intersect only at `{u}` and are noncrossing. -/
theorem segmentsNoncrossing_of_not_collinear_shared
    {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({u, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} ∧ SegmentsNoncrossing u v₁ u v₂ := by
  have hcross : planarCross (v₁ - u) (v₂ - u) ≠ 0 :=
    (planarCross_ne_zero_iff_not_collinear u v₁ v₂).mpr h
  have heq : segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
      have hv : b₁ • (v₁ - u) = b₂ • (v₂ - u) := by
        rw [show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith] at hp₂
        have hdiff : ((1 - b₁) • u + b₁ • v₁) - u = ((1 - b₂) • u + b₂ • v₂) - u :=
          congrArg (· - u) hp₂.symm
        calc
          b₁ • (v₁ - u) = ((1 - b₁) • u + b₁ • v₁) - u := by module
          _ = ((1 - b₂) • u + b₂ • v₂) - u := hdiff
          _ = b₂ • (v₂ - u) := by module
      have hc := congrArg (fun z ↦ planarCross z (v₂ - u)) hv
      rw [planarCross_smul_left, planarCross_smul_left, planarCross_self, mul_zero] at hc
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp hc).resolve_right hcross
      rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]
    · intro hp; rw [hp]
      exact ⟨left_mem_segment ℝ u v₁, left_mem_segment ℝ u v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  have hpu : p = u := by simpa [heq] using hp
  simp [hpu]

/-- If `a, b, c, d` have no three points collinear, any common point of `segment ℝ a b` and
`segment ℝ c d` lies in both open segments. -/
theorem mem_openSegment_of_mem_segment_inter_of_not_collinear
    {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (habd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hbcd : ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p ∈ segment ℝ a b ∩ segment ℝ c d) :
    p ∈ openSegment ℝ a b ∧ p ∈ openSegment ℝ c d := by
  rcases hp with ⟨hp_ab, hp_cd⟩
  have hpa : a ≠ p := by
    rintro rfl; have hc := collinear_of_mem_segment hp_cd
    rw [set_triple_cyc c d a] at hc; exact hacd hc
  have hpb : b ≠ p := by
    rintro rfl; have hc := collinear_of_mem_segment hp_cd
    rw [set_triple_cyc c d b] at hc; exact hbcd hc
  have hpc : c ≠ p := by rintro rfl; exact habc (collinear_of_mem_segment hp_ab)
  have hpd : d ≠ p := by rintro rfl; exact habd (collinear_of_mem_segment hp_ab)
  exact ⟨mem_openSegment_of_ne_left_right hpa hpb hp_ab,
    mem_openSegment_of_ne_left_right hpc hpd hp_cd⟩

private lemma not_segmentsNoncrossing_swap_first_half
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (habd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hbcd : ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hinter : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    segment ℝ a d ∩ segment ℝ b c = ∅ ∧ SegmentsNoncrossing a d b c ∧
      dist a d + dist b c < dist a b + dist c d := by
  obtain ⟨p, hp⟩ := hinter
  obtain ⟨hp_ab, hp_cd⟩ :=
    mem_openSegment_of_mem_segment_inter_of_not_collinear habc habd hacd hbcd hp
  rw [openSegment_eq_image] at hp_ab hp_cd
  obtain ⟨α, ⟨hα0, hα1⟩, hpα⟩ := hp_ab
  obtain ⟨β, ⟨hβ0, hβ1⟩, hpβ⟩ := hp_cd
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hp_eq : α • (b - a) = (1 - β) • (c - a) + β • (d - a) := by
    have heq : (1 - α) • a + α • b = (1 - β) • c + β • d := hpα.trans hpβ.symm
    calc
      α • (b - a) = ((1 - α) • a + α • b) - a := by module
      _ = ((1 - β) • c + β • d) - a := by rw [heq]
      _ = (1 - β) • (c - a) + β • (d - a) := by module
  have hacd_cross : planarCross (c - a) (d - a) ≠ 0 :=
    (planarCross_ne_zero_iff_not_collinear a c d).mpr hacd
  have hcross_eq : planarCross (c - a) (d - c) = planarCross (c - a) (d - a) := by
    simp only [planarCross_def, PiLp.sub_apply]; ring
  have hbd_ac_cross : planarCross (b - a) (d - c) ≠ 0 := by
    intro hzero
    have hrel : α • (b - a) = (c - a) + β • (d - c) := by rw [hp_eq]; module
    have hc := congrArg (fun z ↦ planarCross z (d - c)) hrel
    rw [planarCross_smul_left, hzero, mul_zero, planarCross_add_left,
      planarCross_smul_left, planarCross_self, mul_zero, add_zero, hcross_eq] at hc
    exact hacd_cross hc.symm
  have hap : a - p = (-α) • (b - a) := by rw [← hpα]; module
  have hpb : b - p = (1 - α) • (b - a) := by rw [← hpα]; module
  have hpc : p - c = β • (d - c) := by rw [← hpβ]; module
  have hpd : p - d = (-(1 - β)) • (d - c) := by rw [← hpβ]; module
  have had_lt : dist a d < dist a p + dist p d := by
    have hcr : planarCross (a - p) (p - d) ≠ 0 := by
      rw [hap, hpd, planarCross_smul_left, planarCross_smul_right]
      exact mul_ne_zero (neg_ne_zero.mpr hα0.ne')
        (mul_ne_zero (neg_ne_zero.mpr h1β.ne') hbd_ac_cross)
    rw [show dist a d = ‖(a - p) + (p - d)‖ by rw [dist_eq_norm]; congr 1; abel,
      dist_eq_norm, dist_eq_norm]
    exact dist_add_lt_of_planarCross_ne_zero hcr
  have hbc_lt : dist b c < dist b p + dist p c := by
    have hcr : planarCross (b - p) (p - c) ≠ 0 := by
      rw [hpb, hpc, planarCross_smul_left, planarCross_smul_right]
      exact mul_ne_zero h1α.ne' (mul_ne_zero hβ0.ne' hbd_ac_cross)
    rw [show dist b c = ‖(b - p) + (p - c)‖ by rw [dist_eq_norm]; congr 1; abel,
      dist_eq_norm, dist_eq_norm]
    exact dist_add_lt_of_planarCross_ne_zero hcr
  have hab_sum : dist a p + dist b p = dist a b := by
    rw [dist_eq_norm, dist_eq_norm, dist_comm a b, dist_eq_norm, hap, hpb,
      norm_smul, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hα0.le),
      Real.norm_of_nonneg h1α.le]; ring
  have hcd_sum : dist p c + dist p d = dist c d := by
    rw [dist_eq_norm, dist_eq_norm, dist_comm c d, dist_eq_norm, hpc, hpd,
      norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonpos (neg_nonpos.mpr h1β.le)]; ring
  let g := planarCrossLinearLeft (d - a)
  have hga_eq_gd : g a = g d := by
    have hsub : g d - g a = 0 := by
      change planarCross (d - a) d - planarCross (d - a) a = 0
      rw [← planarCross_sub_right, planarCross_self]
    linarith
  have hside_rel : α * (g b - g a) = (1 - β) * (g c - g a) := by
    have hc := congrArg (planarCross (d - a)) hp_eq
    rw [planarCross_smul_right, planarCross_add_right, planarCross_smul_right,
      planarCross_smul_right, planarCross_self, mul_zero, add_zero] at hc
    simpa [g, planarCrossLinearLeft, planarCross_sub_right] using hc
  have hgc_ne : g c - g a ≠ 0 := by
    have hsub : g c - g a = -planarCross (c - a) (d - a) := by
      change planarCross (d - a) c - planarCross (d - a) a = -planarCross (c - a) (d - a)
      rw [← planarCross_sub_right, planarCross_antisymm]
    rw [hsub]; exact neg_ne_zero.mpr hacd_cross
  have hsep : segment ℝ a d ∩ segment ℝ b c = ∅ ∧ SegmentsNoncrossing a d b c := by
    rcases lt_or_gt_of_ne hgc_ne with hneg | hpos
    · have hgb : g b < g a := by nlinarith
      have hsep' := segmentsNoncrossing_of_linearFunctional_lt g
        (show max (g b) (g c) < min (g a) (g d) by
          rw [← hga_eq_gd, min_self]; exact max_lt hgb (by linarith))
      exact ⟨by rw [Set.inter_comm]; exact hsep'.1, hsep'.2.symm⟩
    · have hgb : g a < g b := by nlinarith
      exact segmentsNoncrossing_of_linearFunctional_lt g
        (show max (g a) (g d) < min (g b) (g c) by
          rw [← hga_eq_gd, max_self]; exact lt_min hgb (by linarith))
  exact ⟨hsep.1, hsep.2, by linarith⟩

/-- **2-opt uncrossing lemma**: if two segments `segment ℝ a b` and `segment ℝ c d` with no
three endpoints collinear intersect, then both uncrossed segment pairs `(a d, b c)` and
`(a c, b d)` are disjoint, noncrossing, and strictly shorter in total Euclidean length. -/
theorem not_segmentsNoncrossing_swap_and_dist_lt
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (habd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hbcd : ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hinter : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    (segment ℝ a d ∩ segment ℝ b c = ∅ ∧ SegmentsNoncrossing a d b c ∧
      dist a d + dist b c < dist a b + dist c d) ∧
    (segment ℝ a c ∩ segment ℝ b d = ∅ ∧ SegmentsNoncrossing a c b d ∧
      dist a c + dist b d < dist a b + dist c d) := by
  refine ⟨not_segmentsNoncrossing_swap_first_half habc habd hacd hbcd hinter, ?_⟩
  have hadc : ¬ Collinear ℝ ({a, d, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rwa [set_triple_perm23]
  have hbdc : ¬ Collinear ℝ ({b, d, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rwa [set_triple_perm23]
  have hinter' : (segment ℝ a b ∩ segment ℝ d c).Nonempty := by
    rw [segment_symm ℝ d c]; exact hinter
  have h2 := not_segmentsNoncrossing_swap_first_half habd habc hadc hbdc hinter'
  rw [dist_comm d c] at h2; exact h2

end SegmentNoncrossing

/-! ### Section 2: Noncrossing Hamiltonian Paths and Tours -/

section NoncrossingPathsAndTours

/-- The total Euclidean length of the open polygonal path visiting
`x (σ 0), x (σ 1), ..., x (σ n)` in order. -/
noncomputable def pathLength {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  ∑ e : Fin n, dist (x (σ e.castSucc)) (x (σ e.succ))

/-- Definitional unfolding of `EuclideanGeometry.pathLength`. -/
theorem pathLength_def {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    pathLength x σ = ∑ e : Fin n, dist (x (σ e.castSucc)) (x (σ e.succ)) := rfl

/-- Every open polygonal path has nonnegative Euclidean length. -/
theorem pathLength_nonneg {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 1))) : 0 ≤ pathLength x σ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Predicate stating that `σ` defines a noncrossing Hamiltonian path on `x`: `x` is injective
and all distinct path edges are noncrossing. -/
def IsNoncrossingPath {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  Function.Injective x ∧
    ∀ e₁ e₂ : Fin n, e₁ ≠ e₂ →
      SegmentsNoncrossing (x (σ e₁.castSucc)) (x (σ e₁.succ))
        (x (σ e₂.castSucc)) (x (σ e₂.succ))

/-- Definitional unfolding of `EuclideanGeometry.IsNoncrossingPath`. -/
theorem isNoncrossingPath_def {n : ℕ} (x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    IsNoncrossingPath x σ ↔
      Function.Injective x ∧
        ∀ e₁ e₂ : Fin n, e₁ ≠ e₂ →
          SegmentsNoncrossing (x (σ e₁.castSucc)) (x (σ e₁.succ))
            (x (σ e₂.castSucc)) (x (σ e₂.succ)) :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsNoncrossingPath`. -/
@[simp, grind =]
theorem isNoncrossingPath_iff {n : ℕ} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin (n + 1))} :
    IsNoncrossingPath x σ ↔
      Function.Injective x ∧
        ∀ e₁ e₂ : Fin n, e₁ ≠ e₂ →
          SegmentsNoncrossing (x (σ e₁.castSucc)) (x (σ e₁.succ))
            (x (σ e₂.castSucc)) (x (σ e₂.succ)) :=
  Iff.rfl

/-- Predicate stating that `σ` defines a noncrossing closed Hamiltonian tour on `x`: `x` is
injective and all distinct cyclic tour edges are noncrossing. -/
def IsNoncrossingTour {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective x ∧
    ∀ i j : Fin n, i ≠ j →
      SegmentsNoncrossing (x (σ i))
        (x (σ ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
        (x (σ j))
        (x (σ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))

/-- Definitional unfolding of `EuclideanGeometry.IsNoncrossingTour`. -/
theorem isNoncrossingTour_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin n)) :
    IsNoncrossingTour x σ ↔
      Function.Injective x ∧
        ∀ i j : Fin n, i ≠ j →
          SegmentsNoncrossing (x (σ i))
            (x (σ ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
            (x (σ j))
            (x (σ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)) :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsNoncrossingTour`. -/
@[simp, grind =]
theorem isNoncrossingTour_iff {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin n)} :
    IsNoncrossingTour x σ ↔
      Function.Injective x ∧
        ∀ i j : Fin n, i ≠ j →
          SegmentsNoncrossing (x (σ i))
            (x (σ ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))
            (x (σ j))
            (x (σ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)) :=
  Iff.rfl

/-- The supremum of Euclidean lengths over all noncrossing Hamiltonian tours on `x` (defaulting
to `0` when no noncrossing tour exists). -/
noncomputable def worstNoncrossingTourLength {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (ProbabilityTheory.cycleTourLength x '' {σ | IsNoncrossingTour x σ})

/-- Definitional unfolding of `EuclideanGeometry.worstNoncrossingTourLength`. -/
theorem worstNoncrossingTourLength_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    worstNoncrossingTourLength x =
      sSup (ProbabilityTheory.cycleTourLength x '' {σ | IsNoncrossingTour x σ}) := rfl

/-- Every noncrossing Hamiltonian tour has Euclidean length at most
`worstNoncrossingTourLength x`. -/
theorem cycleTourLength_le_worstNoncrossingTourLength {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {σ : Equiv.Perm (Fin n)}
    (hσ : IsNoncrossingTour x σ) :
    ProbabilityTheory.cycleTourLength x σ ≤ worstNoncrossingTourLength x := by
  rw [worstNoncrossingTourLength_def]
  exact le_csSup ((Set.toFinite _).image (ProbabilityTheory.cycleTourLength x)).bddAbove
    ⟨σ, hσ, rfl⟩

/-- `EuclideanGeometry.worstNoncrossingTourLength` is always nonnegative. -/
theorem worstNoncrossingTourLength_nonneg {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ worstNoncrossingTourLength x := by
  rw [worstNoncrossingTourLength_def]
  rcases Set.eq_empty_or_nonempty {σ | IsNoncrossingTour x σ} with hemp | ⟨σ, hσ⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · exact (ProbabilityTheory.cycleTourLength_nonneg x σ).trans
      (cycleTourLength_le_worstNoncrossingTourLength hσ)

/-- Any `n`-point configuration in `[0, 1]^2` has worst noncrossing tour length at most
`n * √2`. -/
theorem worstNoncrossingTourLength_le_mul_sqrt_two {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x i ∈ EuclideanSpace.unitCube 2) :
    worstNoncrossingTourLength x ≤ (n : ℝ) * Real.sqrt 2 := by
  rw [worstNoncrossingTourLength_def]
  rcases Set.eq_empty_or_nonempty {σ | IsNoncrossingTour x σ} with hemp | ⟨σ₀, hσ₀⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]; positivity
  · refine csSup_le (Set.Nonempty.image _ ⟨σ₀, hσ₀⟩) ?_
    rintro _ ⟨σ, _, rfl⟩
    rw [ProbabilityTheory.cycleTourLength_def]
    calc
      ∑ i : Fin n, dist (x (σ i)) (x (σ ⟨(i.val + 1) % n, _⟩))
          ≤ ∑ _i : Fin n, Real.sqrt 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa using EuclideanSpace.dist_le_sqrt_of_mem_unitCube (hx _) (hx _)
      _ = (n : ℝ) * Real.sqrt 2 := by simp

/-! #### Borel measurability of noncrossing tours -/

private def segImg (u v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ (1 - t) • u + t • v) '' Set.Icc a b

private lemma segImg_zero_one (u v : EuclideanSpace ℝ (Fin 2)) :
    segImg u v 0 1 = segment ℝ u v :=
  (segment_eq_image ℝ u v).symm

private lemma exists_rat_near_mem_Icc {a b s ε : ℝ} (hab : a < b)
    (hs : s ∈ Set.Icc a b) (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc a b ∧ |s - (q : ℝ)| < ε := by
  have hlt : max a (s - ε) < min b (s + ε) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hs.2, hε]⟩, ⟨by linarith [hs.1, hε], by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  simp only [max_lt_iff, lt_min_iff] at hq1 hq2
  exact ⟨q, ⟨hq1.1.le, hq2.1.le⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma segImg_disjoint_iff {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) :
    segImg u₁ v₁ a₁ b₁ ∩ segImg u₂ v₂ a₂ b₂ = ∅ ↔
      ∃ m : ℕ, ∀ q₁ : {q : ℚ // (q : ℝ) ∈ Set.Icc a₁ b₁},
        ∀ q₂ : {q : ℚ // (q : ℝ) ∈ Set.Icc a₂ b₂},
          1 / ((m : ℝ) + 1) <
            dist ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁)
              ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂) := by
  constructor
  · intro hemp
    let K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKne : K.Nonempty := ⟨(a₁, a₂), left_mem_Icc.mpr ha₁.le, left_mem_Icc.mpr ha₂.le⟩
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        dist ((1 - p.1) • u₁ + p.1 • v₁) ((1 - p.2) • u₂ + p.2 • v₂)) := by fun_prop
    obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
    have hne : (1 - s₀) • u₁ + s₀ • v₁ ≠ (1 - t₀) • u₂ + t₀ • v₂ := fun heq ↦ by
      have hmem : (1 - s₀) • u₁ + s₀ • v₁ ∈ segImg u₁ v₁ a₁ b₁ ∩ segImg u₂ v₂ a₂ b₂ :=
        ⟨⟨s₀, hs₀, rfl⟩, ⟨t₀, ht₀, heq.symm⟩⟩
      rw [hemp] at hmem; exact hmem
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    refine ⟨m, fun q₁ q₂ ↦ ?_⟩
    let q : ℝ × ℝ := ((q₁ : ℝ), (q₂ : ℝ))
    have hmin' : ∀ a ∈ K, dist ((1 - s₀) • u₁ + s₀ • v₁) ((1 - t₀) • u₂ + t₀ • v₂) ≤
        dist ((1 - a.1) • u₁ + a.1 • v₁) ((1 - a.2) • u₂ + a.2 • v₂) := hmin
    exact hm.trans_le (hmin' q ⟨q₁.property, q₂.property⟩)
  · rintro ⟨m, hm⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    dsimp only at hst
    let M : ℝ := ‖v₁ - u₁‖ + ‖v₂ - u₂‖ + 1
    have hM : 0 < M := by positivity
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    let ε : ℝ := (1 / ((m : ℝ) + 1)) / (2 * M)
    have hε : 0 < ε := by positivity
    obtain ⟨q₁, hq₁, hsq₁⟩ := exists_rat_near_mem_Icc ha₁ hs hε
    obtain ⟨q₂, hq₂, htq₂⟩ := exists_rat_near_mem_Icc ha₂ ht hε
    have hd₁ : dist ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁) ((1 - s) • u₁ + s • v₁) ≤
        ε * ‖v₁ - u₁‖ := by
      have hv : ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁) - ((1 - s) • u₁ + s • v₁) =
          ((q₁ : ℝ) - s) • (v₁ - u₁) := by module
      rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hsq₁.le (norm_nonneg _)
    have hd₂ : dist ((1 - s) • u₁ + s • v₁) ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂) ≤
        ε * ‖v₂ - u₂‖ := by
      rw [← hst]
      have hv : ((1 - t) • u₂ + t • v₂) - ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂) =
          (t - (q₂ : ℝ)) • (v₂ - u₂) := by module
      rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right htq₂.le (norm_nonneg _)
    have htri : dist ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁)
        ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂) ≤ ε * (‖v₁ - u₁‖ + ‖v₂ - u₂‖) :=
      (dist_triangle _ _ _).trans ((add_le_add hd₁ hd₂).trans_eq (mul_add _ _ _).symm)
    have hnorm : ‖v₁ - u₁‖ + ‖v₂ - u₂‖ < M :=
      lt_add_of_le_of_pos (le_refl (‖v₁ - u₁‖ + ‖v₂ - u₂‖)) zero_lt_one
    have hbound : dist ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁)
        ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂) < 1 / ((m : ℝ) + 1) := by
      calc
        dist ((1 - (q₁ : ℝ)) • u₁ + (q₁ : ℝ) • v₁)
            ((1 - (q₂ : ℝ)) • u₂ + (q₂ : ℝ) • v₂)
            ≤ ε * (‖v₁ - u₁‖ + ‖v₂ - u₂‖) := htri
        _ < ε * M := mul_lt_mul_of_pos_left hnorm hε
        _ = (1 / ((m : ℝ) + 1)) / 2 := by dsimp [ε]; field_simp [hM.ne']
        _ < 1 / ((m : ℝ) + 1) := half_lt_self hm_pos
    exact (hm ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩).not_ge hbound.le

private lemma measurableSet_segImg_disjoint {n : ℕ}
    {f₁ g₁ f₂ g₂ : (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁) (hf₂ : Continuous f₂) (hg₂ : Continuous g₂)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) :
    MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin 2) |
      segImg (f₁ x) (g₁ x) a₁ b₁ ∩ segImg (f₂ x) (g₂ x) a₂ b₂ = ∅} := by
  have heq : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        segImg (f₁ x) (g₁ x) a₁ b₁ ∩ segImg (f₂ x) (g₂ x) a₂ b₂ = ∅} =
      ⋃ m : ℕ, ⋂ q₁ : {q : ℚ // (q : ℝ) ∈ Set.Icc a₁ b₁},
        ⋂ q₂ : {q : ℚ // (q : ℝ) ∈ Set.Icc a₂ b₂},
          {x : Fin n → EuclideanSpace ℝ (Fin 2) |
            1 / ((m : ℝ) + 1) <
              dist ((1 - (q₁ : ℝ)) • f₁ x + (q₁ : ℝ) • g₁ x)
                ((1 - (q₂ : ℝ)) • f₂ x + (q₂ : ℝ) • g₂ x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, segImg_disjoint_iff ha₁ ha₂, Set.mem_iUnion, Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun q₁ ↦
    MeasurableSet.iInter fun q₂ ↦ (isOpen_lt continuous_const (by fun_prop)).measurableSet

private lemma segmentsNoncrossing_shared_iff_segImg_disjoint
    {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv₁ : u ≠ v₁) :
    SegmentsNoncrossing u v₁ u v₂ ↔
      ∀ k : ℕ, segImg u v₁ (1 / ((k : ℝ) + 2)) 1 ∩ segImg u v₂ 0 1 = ∅ := by
  constructor
  · intro hnc k
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨s, hs, rfl⟩ hp₂
    rw [segImg_zero_one] at hp₂
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hp₁ : (1 - s) • u + s • v₁ ∈ segment ℝ u v₁ := by
      rw [← segImg_zero_one]; exact ⟨s, ⟨hk_pos.le.trans hs.1, hs.2⟩, rfl⟩
    have hmem : (1 - s) • u + s • v₁ ∈ ({u, v₁} : Set _) ∩ {u, v₂} := hnc ⟨hp₁, hp₂⟩
    have hpu : (1 - s) • u + s • v₁ = u := by
      rcases hmem.1 with h1 | h1
      · exact h1
      · exfalso
        have h1s : (1 - s) • (u - v₁) = 0 := by
          calc
            (1 - s) • (u - v₁) = ((1 - s) • u + s • v₁) - v₁ := by module
            _ = 0 := sub_eq_zero.mpr h1
        rcases smul_eq_zero.mp h1s with h1s0 | huv
        · have hs1 : s = 1 := by linarith
          have hv12 : v₁ = v₂ := by
            rcases hmem.2 with h2 | h2
            · exfalso; rw [hs1, sub_self, zero_smul, one_smul, zero_add] at h2
              exact hv₁ h2.symm
            · rw [hs1, sub_self, zero_smul, one_smul, zero_add] at h2; exact h2
          rw [← hv12] at hnc
          have hmid := hnc ⟨midpoint_mem_segment u v₁, midpoint_mem_segment u v₁⟩
          rcases hmid.1 with hm | hm
          · exact hv₁ (by simpa [midpoint_eq_left_iff] using hm)
          · exact hv₁ (by simpa [midpoint_eq_right_iff] using hm)
        · exact hv₁ (sub_eq_zero.mp huv)
    have hsu : s • (v₁ - u) = 0 := by
      calc
        s • (v₁ - u) = ((1 - s) • u + s • v₁) - u := by module
        _ = 0 := sub_eq_zero.mpr hpu
    rcases smul_eq_zero.mp hsu with hs0 | huv
    · linarith [hs.1]
    · exact hv₁ (sub_eq_zero.mp huv).symm
  · intro hall p ⟨hp₁, hp₂⟩
    rw [← segImg_zero_one] at hp₁ hp₂
    rcases hp₁ with ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hs_pos
      have hk2 : 1 / ((k : ℝ) + 2) < s :=
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hk
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp (hall k) _
        ⟨⟨s, ⟨hk2.le, hs.2⟩, rfl⟩, hp₂⟩)

private lemma segmentsNoncrossing_disjoint_iff_segImg_disjoint
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁u₂ : u₁ ≠ u₂) (hu₁v₂ : u₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hv₁v₂ : v₁ ≠ v₂) :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segImg u₁ v₁ 0 1 ∩ segImg u₂ v₂ 0 1 = ∅ := by
  rw [segImg_zero_one, segImg_zero_one, segmentsNoncrossing_def]
  have hpair : ({u₁, v₁} : Set (EuclideanSpace ℝ (Fin 2))) ∩ {u₂, v₂} = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, rfl | rfl⟩ <;> contradiction
  rw [hpair, Set.subset_empty_iff]

/-- For every `n : ℕ` and `σ : Equiv.Perm (Fin n)`, the set of planar point configurations `x`
for which `σ` is a noncrossing Hamiltonian tour is Borel measurable. -/
theorem measurableSet_isNoncrossingTour (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin 2) | IsNoncrossingTour x σ} := by
  have hinj : MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin 2) | Function.Injective x} := by
    have heq : {x : Fin n → EuclideanSpace ℝ (Fin 2) | Function.Injective x} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
          {x : Fin n → EuclideanSpace ℝ (Fin 2) | x i ≠ x j} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij hxy ↦ hij (h hxy), fun h i j hxy ↦ by_contra fun hij ↦ h i j hij hxy⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet
  by_cases hn : n ≤ 2
  · interval_cases n
    · have heq : {x : Fin 0 → EuclideanSpace ℝ (Fin 2) | IsNoncrossingTour x σ} = Set.univ := by
        ext x; simp [Function.Injective]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {x : Fin 1 → EuclideanSpace ℝ (Fin 2) | IsNoncrossingTour x σ} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, isNoncrossingTour_iff, Set.mem_univ, iff_true]
        exact ⟨fun i j _ ↦ Subsingleton.elim i j, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
      rw [heq]; exact MeasurableSet.univ
    · have hemp : {x : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsNoncrossingTour x σ} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hnc⟩
        let i₀ : Fin 2 := ⟨0, by omega⟩; let i₁ : Fin 2 := ⟨1, by omega⟩
        have hnc01 := hnc i₀ i₁ (by decide)
        have hc0 : (⟨(i₀.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i₁ := by decide
        have hc1 : (⟨(i₁.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = i₀ := by decide
        rw [hc0, hc1] at hnc01
        have hmid : midpoint ℝ (x (σ i₀)) (x (σ i₁)) ∈
            segment ℝ (x (σ i₀)) (x (σ i₁)) ∩ segment ℝ (x (σ i₁)) (x (σ i₀)) :=
          ⟨midpoint_mem_segment _ _, by rw [segment_symm]; exact midpoint_mem_segment _ _⟩
        have hne : x (σ i₀) ≠ x (σ i₁) := hx.ne (σ.injective.ne (by decide))
        rcases (hnc01 hmid).1 with h1 | h1
        · exact hne (by simpa [midpoint_eq_left_iff] using h1)
        · exact hne (by simpa [midpoint_eq_right_iff] using h1)
      rw [hemp]; exact MeasurableSet.empty
  · push Not at hn
    let edgeSet (i j : Fin n) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      if cyclicNext i = j then
        ⋂ k : ℕ, {x | segImg (x (σ j)) (x (σ i)) (1 / ((k : ℝ) + 2)) 1 ∩
          segImg (x (σ j)) (x (σ (cyclicNext j))) 0 1 = ∅}
      else if cyclicNext j = i then
        ⋂ k : ℕ, {x | segImg (x (σ i)) (x (σ j)) (1 / ((k : ℝ) + 2)) 1 ∩
          segImg (x (σ i)) (x (σ (cyclicNext i))) 0 1 = ∅}
      else
        {x | segImg (x (σ i)) (x (σ (cyclicNext i))) 0 1 ∩
          segImg (x (σ j)) (x (σ (cyclicNext j))) 0 1 = ∅}
    have hedge_meas : ∀ i j : Fin n, MeasurableSet (edgeSet i j) := by
      intro i j; dsimp only [edgeSet]
      have hk_lt : ∀ k : ℕ, 1 / ((k : ℝ) + 2) < 1 := fun k ↦
        (div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr (by linarith)
      split_ifs with h1 h2
      · exact MeasurableSet.iInter fun k ↦ measurableSet_segImg_disjoint
          (continuous_apply _) (continuous_apply _) (continuous_apply _) (continuous_apply _)
          (hk_lt k) zero_lt_one
      · exact MeasurableSet.iInter fun k ↦ measurableSet_segImg_disjoint
          (continuous_apply _) (continuous_apply _) (continuous_apply _) (continuous_apply _)
          (hk_lt k) zero_lt_one
      · exact measurableSet_segImg_disjoint
          (continuous_apply _) (continuous_apply _) (continuous_apply _) (continuous_apply _)
          zero_lt_one zero_lt_one
    have heq : {x : Fin n → EuclideanSpace ℝ (Fin 2) | IsNoncrossingTour x σ} =
        {x | Function.Injective x} ∩
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), edgeSet i j := by
      ext x
      simp only [Set.mem_ofPred_eq, isNoncrossingTour_iff, Set.mem_inter_iff,
        Set.mem_iInter, and_congr_right_iff]
      intro hx
      refine forall₂_congr fun i j ↦ forall_congr' fun hij ↦ ?_
      change SegmentsNoncrossing (x (σ i)) (x (σ (cyclicNext i)))
        (x (σ j)) (x (σ (cyclicNext j))) ↔ x ∈ edgeSet i j
      dsimp only [edgeSet]
      split_ifs with h1 h2
      · have hsymm : SegmentsNoncrossing (x (σ i)) (x (σ j)) (x (σ j)) (x (σ (cyclicNext j))) ↔
            SegmentsNoncrossing (x (σ j)) (x (σ i)) (x (σ j)) (x (σ (cyclicNext j))) :=
          ⟨fun h ↦ h.swap_left, fun h ↦ h.swap_left⟩
        rw [h1, hsymm, segmentsNoncrossing_shared_iff_segImg_disjoint
          (hx.ne (σ.injective.ne (h1 ▸ hij.symm)))]
        simp [Set.mem_iInter]
      · have hsymm : SegmentsNoncrossing (x (σ i)) (x (σ (cyclicNext i))) (x (σ j)) (x (σ i)) ↔
            SegmentsNoncrossing (x (σ i)) (x (σ j)) (x (σ i)) (x (σ (cyclicNext i))) :=
          ⟨fun h ↦ h.swap_right.symm, fun h ↦ h.symm.swap_right⟩
        rw [h2, hsymm, segmentsNoncrossing_shared_iff_segImg_disjoint
          (hx.ne (σ.injective.ne hij))]
        simp [Set.mem_iInter]
      · exact segmentsNoncrossing_disjoint_iff_segImg_disjoint
          (hx.ne (σ.injective.ne hij)) (hx.ne (σ.injective.ne (Ne.symm h2)))
          (hx.ne (σ.injective.ne h1)) (hx.ne (σ.injective.ne (cyclicNext_injective.ne hij)))
    rw [heq]
    exact hinj.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ hedge_meas i j)

/-- `EuclideanGeometry.worstNoncrossingTourLength` is Borel measurable on
`Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_worstNoncrossingTourLength (n : ℕ) :
    Measurable (worstNoncrossingTourLength (n := n)) := by
  classical
  refine measurable_of_Ioi fun c ↦ ?_
  by_cases hc : c < 0
  · have heq : worstNoncrossingTourLength (n := n) ⁻¹' Set.Ioi c = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact hc.trans_le (worstNoncrossingTourLength_nonneg x)
    rw [heq]; exact MeasurableSet.univ
  · push Not at hc
    have heq : worstNoncrossingTourLength (n := n) ⁻¹' Set.Ioi c =
        ⋃ σ : Equiv.Perm (Fin n),
          ({x | IsNoncrossingTour x σ} ∩ {x | c < ProbabilityTheory.cycleTourLength x σ}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hlt
        let S : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter (fun σ ↦ IsNoncrossingTour x σ)
        have hSne : S.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hemp
          have himg_emp : {σ | IsNoncrossingTour x σ} = ∅ := by
            ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro h
            have hmem : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩
            rw [hemp] at hmem; exact Finset.notMem_empty σ hmem
          rw [worstNoncrossingTourLength_def, himg_emp, Set.image_empty, Real.sSup_empty] at hlt
          linarith
        obtain ⟨σ, hσS, hmax⟩ :=
          Finset.exists_max_image S (ProbabilityTheory.cycleTourLength x) hSne
        have hσ : IsNoncrossingTour x σ := (Finset.mem_filter.mp hσS).2
        refine ⟨σ, hσ, hlt.trans_le ?_⟩
        rw [worstNoncrossingTourLength_def]
        refine csSup_le (Set.Nonempty.image _ ⟨σ, hσ⟩) ?_
        rintro _ ⟨τ, hτ, rfl⟩
        exact hmax τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)
      · rintro ⟨σ, hσ, hlt⟩
        exact hlt.trans_le (cycleTourLength_le_worstNoncrossingTourLength hσ)
    rw [heq]
    refine MeasurableSet.iUnion fun σ ↦ (measurableSet_isNoncrossingTour n σ).inter ?_
    have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.cycleTourLength x σ) := by
      simp_rw [ProbabilityTheory.cycleTourLength_def]
      exact continuous_sum_univ fun i ↦
        Continuous.dist (continuous_apply (σ i)) (continuous_apply _)
    exact (isOpen_lt continuous_const hcont).measurableSet

/-! #### Existence of noncrossing Hamiltonian paths via 2-opt uncrossing -/

private def subsegRev {m : ℕ} (L R : ℕ) (hR : R < m) : Equiv.Perm (Fin m) where
  toFun k := if h : L ≤ k.val ∧ k.val ≤ R then ⟨L + R - k.val, by omega⟩ else k
  invFun k := if h : L ≤ k.val ∧ k.val ≤ R then ⟨L + R - k.val, by omega⟩ else k
  left_inv k := by
    dsimp only; split_ifs with h1 h2
    · ext; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl
  right_inv k := by
    dsimp only; split_ifs with h1 h2
    · ext; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl

private def edgeFlip {m : ℕ} (L R : ℕ) (hR : R ≤ m) : Equiv.Perm (Fin m) where
  toFun e := if h : L ≤ e.val ∧ e.val < R then ⟨L + R - 1 - e.val, by omega⟩ else e
  invFun e := if h : L ≤ e.val ∧ e.val < R then ⟨L + R - 1 - e.val, by omega⟩ else e
  left_inv e := by
    dsimp only; split_ifs with h1 h2
    · ext; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl
  right_inv e := by
    dsimp only; split_ifs with h1 h2
    · ext; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl

private lemma subsegRev_apply_of_not_mem {m L R : ℕ} {hR : R < m} {k : Fin m}
    (hk : ¬ (L ≤ k.val ∧ k.val ≤ R)) : subsegRev L R hR k = k := by
  simp only [subsegRev, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma subsegRev_apply_of_mem {m L R : ℕ} {hR : R < m} {k : Fin m}
    (hk : L ≤ k.val ∧ k.val ≤ R) : subsegRev L R hR k = ⟨L + R - k.val, by omega⟩ := by
  simp only [subsegRev, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma edgeFlip_apply_of_not_mem {m L R : ℕ} {hR : R ≤ m} {e : Fin m}
    (he : ¬ (L ≤ e.val ∧ e.val < R)) : edgeFlip L R hR e = e := by
  simp only [edgeFlip, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma edgeFlip_apply_of_mem {m L R : ℕ} {hR : R ≤ m} {e : Fin m}
    (he : L ≤ e.val ∧ e.val < R) : edgeFlip L R hR e = ⟨L + R - 1 - e.val, by omega⟩ := by
  simp only [edgeFlip, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma exists_perm_endpoints {n : ℕ} {s t : Fin (n + 2)} (hst : s ≠ t) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = s ∧ σ (Fin.last (n + 1)) = t := by
  let τ₁ := Equiv.swap (0 : Fin (n + 2)) s
  let u := τ₁⁻¹ t
  have hu0 : u ≠ 0 := fun h ↦ by
    have ht : t = τ₁ 0 := by rw [← h]; exact (τ₁.apply_symm_apply t).symm
    simp only [τ₁, Equiv.swap_apply_left] at ht; exact hst ht.symm
  have h0last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  refine ⟨τ₁ * Equiv.swap (Fin.last (n + 1)) u, ?_, ?_⟩
  · change τ₁ (Equiv.swap (Fin.last (n + 1)) u 0) = s
    rw [Equiv.swap_apply_of_ne_of_ne h0last hu0.symm]; simp [τ₁]
  · change τ₁ (Equiv.swap (Fin.last (n + 1)) u (Fin.last (n + 1))) = t
    rw [Equiv.swap_apply_left]; exact τ₁.apply_symm_apply t

private lemma pathLength_subsegRev_eq {n : ℕ}
    (x : Fin (n + 2) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (n + 2)))
    {e₁ e₂ : Fin (n + 1)} (hadj : e₁.val + 1 < e₂.val) :
    let rev := subsegRev (e₁.val + 1) e₂.val (Nat.lt_succ_of_lt e₂.isLt)
    let τ := σ * rev
    pathLength x τ +
        (dist (x (σ e₁.castSucc)) (x (σ e₁.succ)) +
          dist (x (σ e₂.castSucc)) (x (σ e₂.succ))) =
      pathLength x σ +
        (dist (x (σ e₁.castSucc)) (x (σ e₂.castSucc)) +
          dist (x (σ e₁.succ)) (x (σ e₂.succ))) := by
  intro rev τ
  have he12 : e₁ ≠ e₂ := fun h ↦ by omega
  let L := e₁.val + 1; let R := e₂.val
  let φ := edgeFlip L R e₂.isLt.le
  let f : Fin (n + 1) → ℝ := fun e ↦ dist (x (σ e.castSucc)) (x (σ e.succ))
  let g : Fin (n + 1) → ℝ := fun e ↦ dist (x (τ e.castSucc)) (x (τ e.succ))
  have hge₁ : g e₁ = dist (x (σ e₁.castSucc)) (x (σ e₂.castSucc)) := by
    have hc1 : rev e₁.castSucc = e₁.castSucc :=
      subsegRev_apply_of_not_mem (by dsimp [L, R]; omega)
    have hc2 : rev e₁.succ = e₂.castSucc := by
      rw [subsegRev_apply_of_mem (by dsimp [L, R]; omega)]; ext; dsimp [L, R]; omega
    dsimp only [g, τ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc1, hc2]
  have hge₂ : g e₂ = dist (x (σ e₁.succ)) (x (σ e₂.succ)) := by
    have hc1 : rev e₂.castSucc = e₁.succ := by
      rw [subsegRev_apply_of_mem (by dsimp [L, R]; omega)]; ext; dsimp [L, R]; omega
    have hc2 : rev e₂.succ = e₂.succ :=
      subsegRev_apply_of_not_mem (by dsimp [L, R]; omega)
    dsimp only [g, τ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc1, hc2]
  have hφe₁ : φ e₁ = e₁ := edgeFlip_apply_of_not_mem (by dsimp [L, R]; omega)
  have hφe₂ : φ e₂ = e₂ := edgeFlip_apply_of_not_mem (by dsimp [L, R]; omega)
  have hother : ∀ e ∈ (Finset.univ.erase e₁).erase e₂, g e = f (φ e) := by
    intro e he
    have he2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
    have he1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    have hval1 : e.val ≠ e₁.val := fun h ↦ he1 (Fin.ext h)
    have hval2 : e.val ≠ e₂.val := fun h ↦ he2 (Fin.ext h)
    by_cases hmid : L ≤ e.val ∧ e.val < R
    · have hφe : φ e = ⟨L + R - 1 - e.val, by omega⟩ := edgeFlip_apply_of_mem hmid
      have hc1 : rev e.castSucc = (φ e).succ := by
        rw [subsegRev_apply_of_mem (by dsimp [L, R]; omega), hφe]; ext; dsimp; omega
      have hc2 : rev e.succ = (φ e).castSucc := by
        rw [subsegRev_apply_of_mem (by dsimp [L, R]; omega), hφe]; ext; dsimp; omega
      dsimp only [g, f, τ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc1, hc2]
      exact dist_comm _ _
    · have hφe : φ e = e := edgeFlip_apply_of_not_mem hmid
      have hc1 : rev e.castSucc = e.castSucc :=
        subsegRev_apply_of_not_mem (by dsimp [L, R]; omega)
      have hc2 : rev e.succ = e.succ :=
        subsegRev_apply_of_not_mem (by dsimp [L, R]; omega)
      dsimp only [g, f, τ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc1, hc2, hφe]
  have hsum_g : pathLength x τ =
      g e₁ + g e₂ + ∑ e ∈ (Finset.univ.erase e₁).erase e₂, g e := by
    rw [pathLength_def]; change ∑ e : Fin (n + 1), g e = _
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ e₁),
      ← Finset.add_sum_erase (Finset.univ.erase e₁) g
        (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩)]; ring
  have hsum_f : pathLength x σ =
      f e₁ + f e₂ + ∑ e ∈ (Finset.univ.erase e₁).erase e₂, f (φ e) := by
    rw [pathLength_def]; change ∑ e : Fin (n + 1), f e = _
    rw [← Fintype.sum_equiv φ (fun e ↦ f (φ e)) f (fun _ ↦ rfl),
      ← Finset.add_sum_erase Finset.univ (fun e ↦ f (φ e)) (Finset.mem_univ e₁),
      ← Finset.add_sum_erase (Finset.univ.erase e₁) (fun e ↦ f (φ e))
        (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩), hφe₁, hφe₂]; ring
  have hsum_eq : ∑ e ∈ (Finset.univ.erase e₁).erase e₂, g e =
      ∑ e ∈ (Finset.univ.erase e₁).erase e₂, f (φ e) := Finset.sum_congr rfl hother
  dsimp only [f] at hsum_f; linarith

private lemma path_minimizer_edges_noncrossing_of_lt {n : ℕ}
    {x : Fin (n + 2) → EuclideanSpace ℝ (Fin 2)}
    (hcol : ∀ i j k : Fin (n + 2), i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))))
    {σ : Equiv.Perm (Fin (n + 2))}
    (hmin : ∀ τ : Equiv.Perm (Fin (n + 2)),
      τ 0 = σ 0 → τ (Fin.last (n + 1)) = σ (Fin.last (n + 1)) →
        pathLength x σ ≤ pathLength x τ)
    {e₁ e₂ : Fin (n + 1)} (hlt : e₁ < e₂) :
    SegmentsNoncrossing (x (σ e₁.castSucc)) (x (σ e₁.succ))
      (x (σ e₂.castSucc)) (x (σ e₂.succ)) := by
  by_cases hadj : e₁.val + 1 = e₂.val
  · have hsuc : e₁.succ = e₂.castSucc := by ext; simp [hadj]
    rw [← hsuc]
    have h12 : σ e₁.succ ≠ σ e₁.castSucc := σ.injective.ne (by simp [Fin.ext_iff])
    have h13 : σ e₁.succ ≠ σ e₂.succ := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    have h23 : σ e₁.castSucc ≠ σ e₂.succ := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    exact (segmentsNoncrossing_of_not_collinear_shared (hcol _ _ _ h12 h13 h23)).2.swap_left
  · have hadj' : e₁.val + 1 < e₂.val := by omega
    by_contra hcross
    let a := x (σ e₁.castSucc); let b := x (σ e₁.succ)
    let c := x (σ e₂.castSucc); let d := x (σ e₂.succ)
    have hi12 : σ e₁.castSucc ≠ σ e₁.succ := σ.injective.ne (by simp [Fin.ext_iff])
    have hi13 : σ e₁.castSucc ≠ σ e₂.castSucc := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    have hi14 : σ e₁.castSucc ≠ σ e₂.succ := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    have hi23 : σ e₁.succ ≠ σ e₂.castSucc := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    have hi24 : σ e₁.succ ≠ σ e₂.succ := σ.injective.ne (by simp [Fin.ext_iff]; omega)
    have hi34 : σ e₂.castSucc ≠ σ e₂.succ := σ.injective.ne (by simp [Fin.ext_iff])
    have hinter : (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
      rw [segmentsNoncrossing_def, Set.not_subset] at hcross
      obtain ⟨p, hp, _⟩ := hcross; exact ⟨p, hp⟩
    have h2opt := not_segmentsNoncrossing_swap_and_dist_lt
      (hcol _ _ _ hi12 hi13 hi23) (hcol _ _ _ hi12 hi14 hi24)
      (hcol _ _ _ hi13 hi14 hi34) (hcol _ _ _ hi23 hi24 hi34) hinter
    let rev := subsegRev (e₁.val + 1) e₂.val (Nat.lt_succ_of_lt e₂.isLt)
    let τ := σ * rev
    have hτ0 : τ 0 = σ 0 := by
      have hr0 : rev 0 = 0 := subsegRev_apply_of_not_mem (by dsimp; omega)
      simp [τ, hr0]
    have hτlast : τ (Fin.last (n + 1)) = σ (Fin.last (n + 1)) := by
      have hrlast : rev (Fin.last (n + 1)) = Fin.last (n + 1) :=
        subsegRev_apply_of_not_mem (by dsimp [Fin.val_last]; omega)
      simp [τ, hrlast]
    have hle := hmin τ hτ0 hτlast
    have hlen := pathLength_subsegRev_eq x σ hadj'
    have hlt_dist : dist a c + dist b d < dist a b + dist c d := h2opt.2.2.2
    dsimp only [a, b, c, d] at hlt_dist
    linarith

/-- Every planar point configuration in general position (injective with no three collinear
points) admits a noncrossing Hamiltonian path between any two prescribed distinct endpoints
`s` and `t`. -/
theorem exists_isNoncrossingPath {n : ℕ}
    {x : Fin (n + 2) → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (hcol : ∀ i j k : Fin (n + 2), i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))))
    {s t : Fin (n + 2)} (hst : s ≠ t) :
    ∃ σ : Equiv.Perm (Fin (n + 2)),
      σ 0 = s ∧ σ (Fin.last (n + 1)) = t ∧ IsNoncrossingPath x σ := by
  classical
  obtain ⟨σ₀, hσ₀_0, hσ₀_last⟩ := exists_perm_endpoints hst
  let S : Finset (Equiv.Perm (Fin (n + 2))) :=
    Finset.univ.filter (fun σ ↦ σ 0 = s ∧ σ (Fin.last (n + 1)) = t)
  have hSne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_0, hσ₀_last⟩⟩
  obtain ⟨σ, hσS, hmin⟩ := Finset.exists_min_image S (pathLength x) hSne
  obtain ⟨hσ0, hσlast⟩ := (Finset.mem_filter.mp hσS).2
  refine ⟨σ, hσ0, hσlast, hx, fun e₁ e₂ he ↦ ?_⟩
  have hmin' : ∀ τ : Equiv.Perm (Fin (n + 2)),
      τ 0 = σ 0 → τ (Fin.last (n + 1)) = σ (Fin.last (n + 1)) →
        pathLength x σ ≤ pathLength x τ := fun τ hτ0 hτlast ↦
    hmin τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0.trans hσ0, hτlast.trans hσlast⟩)
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact path_minimizer_edges_noncrossing_of_lt hcol hmin' hlt
  · exact absurd rfl he
  · exact (path_minimizer_edges_noncrossing_of_lt hcol hmin' hgt).symm

end NoncrossingPathsAndTours

/-! ### Section 3: Axis-Aligned Rectangles and Niceness -/

section PlanarBoxangles

/-- A non-degenerate closed axis-aligned rectangle `[xMin, xMax] × [yMin, yMax]` in `ℝ²`. -/
@[ext]
structure PlanarBox where
  /-- Left horizontal coordinate. -/
  xMin : ℝ
  /-- Right horizontal coordinate. -/
  xMax : ℝ
  /-- Bottom vertical coordinate. -/
  yMin : ℝ
  /-- Top vertical coordinate. -/
  yMax : ℝ
  /-- Strict horizontal width. -/
  hx : xMin < xMax
  /-- Strict vertical height. -/
  hy : yMin < yMax

/-- The underlying closed planar box `[R.xMin, R.xMax] × [R.yMin, R.yMax] ⊆ ℝ²`. -/
def PlanarBox.toSet (R : PlanarBox) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc R.xMin R.xMax ∧ p 1 ∈ Set.Icc R.yMin R.yMax}

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.toSet`. -/
theorem PlanarBox.toSet_def (R : PlanarBox) :
    R.toSet = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Icc R.xMin R.xMax ∧ p 1 ∈ Set.Icc R.yMin R.yMax} := rfl

/-- `PlanarBox` embeds into `Set (EuclideanSpace ℝ (Fin 2))` via `PlanarBox.toSet`. -/
instance instSetLikePlanarBox :
    SetLike PlanarBox (EuclideanSpace ℝ (Fin 2)) where
  coe := PlanarBox.toSet
  coe_injective R₁ R₂ h := by
    have hx_sub : ∀ {A B : PlanarBox}, A.toSet = B.toSet →
        B.xMin ≤ A.xMin ∧ A.xMax ≤ B.xMax := by
      intro A B hAB
      let ym := (A.yMin + A.yMax) / 2
      have hym : ym ∈ Set.Icc A.yMin A.yMax := by dsimp only [ym]; constructor <;> linarith [A.hy]
      have hpMin : WithLp.toLp 2 ![A.xMin, ym] ∈ B.toSet := by
        rw [← hAB]; exact ⟨⟨le_rfl, A.hx.le⟩, hym⟩
      have hpMax : WithLp.toLp 2 ![A.xMax, ym] ∈ B.toSet := by
        rw [← hAB]; exact ⟨⟨A.hx.le, le_rfl⟩, hym⟩
      exact ⟨by simpa using hpMin.1.1, by simpa using hpMax.1.2⟩
    have hy_sub : ∀ {A B : PlanarBox}, A.toSet = B.toSet →
        B.yMin ≤ A.yMin ∧ A.yMax ≤ B.yMax := by
      intro A B hAB
      let xm := (A.xMin + A.xMax) / 2
      have hxm : xm ∈ Set.Icc A.xMin A.xMax := by dsimp only [xm]; constructor <;> linarith [A.hx]
      have hpMin : WithLp.toLp 2 ![xm, A.yMin] ∈ B.toSet := by
        rw [← hAB]; exact ⟨hxm, ⟨le_rfl, A.hy.le⟩⟩
      have hpMax : WithLp.toLp 2 ![xm, A.yMax] ∈ B.toSet := by
        rw [← hAB]; exact ⟨hxm, ⟨A.hy.le, le_rfl⟩⟩
      exact ⟨by simpa using hpMin.2.1, by simpa using hpMax.2.2⟩
    have hx1 := hx_sub h; have hx2 := hx_sub h.symm
    have hy1 := hy_sub h; have hy2 := hy_sub h.symm
    exact PlanarBox.ext (le_antisymm hx2.1 hx1.1) (le_antisymm hx1.2 hx2.2)
      (le_antisymm hy2.1 hy1.1) (le_antisymm hy1.2 hy2.2)

/-- Membership characterization for `EuclideanGeometry.PlanarBox`. -/
@[simp, grind =]
theorem PlanarBox.mem_iff {R : PlanarBox} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ R ↔ p 0 ∈ Set.Icc R.xMin R.xMax ∧ p 1 ∈ Set.Icc R.yMin R.yMax :=
  Iff.rfl

/-- The unit square `[0, 1] × [0, 1]` as an `PlanarBox`. -/
def PlanarBox.unitSquareBox : PlanarBox :=
  ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩

/-- The underlying set of `PlanarBox.unitSquareBox` coincides with
`EuclideanSpace.unitCube 2`. -/
theorem PlanarBox.unitSquareBox_coe_eq_unitCube :
    (PlanarBox.unitSquareBox : Set (EuclideanSpace ℝ (Fin 2))) =
      EuclideanSpace.unitCube 2 := by
  ext p
  simp only [SetLike.mem_coe, PlanarBox.mem_iff, PlanarBox.unitSquareBox,
    EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]

/-- The Euclidean area `(R.xMax - R.xMin) * (R.yMax - R.yMin)` of an axis-aligned rectangle. -/
def PlanarBox.area (R : PlanarBox) : ℝ :=
  (R.xMax - R.xMin) * (R.yMax - R.yMin)

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.area`. -/
theorem PlanarBox.area_def (R : PlanarBox) :
    R.area = (R.xMax - R.xMin) * (R.yMax - R.yMin) := rfl

/-- Every `PlanarBox` has strictly positive area. -/
theorem PlanarBox.area_pos (R : PlanarBox) : 0 < R.area :=
  mul_pos (sub_pos.mpr R.hx) (sub_pos.mpr R.hy)

/-- Every `PlanarBox` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem PlanarBox.isClosed (R : PlanarBox) :
    IsClosed (R : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (R : Set (EuclideanSpace ℝ (Fin 2))) =
      ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Set.Icc R.xMin R.xMax) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Set.Icc R.yMin R.yMax) := by ext p; simp
  rw [heq]
  exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Every `PlanarBox` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem PlanarBox.measurableSet (R : PlanarBox) :
    MeasurableSet (R : Set (EuclideanSpace ℝ (Fin 2))) :=
  R.isClosed.measurableSet

/-- Every `PlanarBox` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem PlanarBox.isCompact (R : PlanarBox) :
    IsCompact (R : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Metric.isCompact_of_isClosed_isBounded R.isClosed ?_
  rw [Metric.isBounded_iff]
  refine ⟨(R.xMax - R.xMin) + (R.yMax - R.yMin), fun p hp q hq ↦ ?_⟩
  rw [SetLike.mem_coe, PlanarBox.mem_iff] at hp hq
  have h0 : |p 0 - q 0| ≤ R.xMax - R.xMin :=
    abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
  have h1 : |p 1 - q 1| ≤ R.yMax - R.yMin :=
    abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨add_nonneg (sub_nonneg.mpr R.hx.le) (sub_nonneg.mpr R.hy.le), ?_⟩
  simp only [Real.dist_eq]
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]

/-- The four boundary edges of an axis-aligned rectangle. -/
inductive RectEdge where
  /-- Left vertical edge `{xMin} × [yMin, yMax]`. -/
  | left
  /-- Right vertical edge `{xMax} × [yMin, yMax]`. -/
  | right
  /-- Bottom horizontal edge `[xMin, xMax] × {yMin}`. -/
  | bottom
  /-- Top horizontal edge `[xMin, xMax] × {yMax}`. -/
  | top
  deriving DecidableEq

/-- `RectEdge` has four elements and is therefore finite. -/
instance instFintypeRectEdge : Fintype RectEdge where
  elems := {.left, .right, .bottom, .top}
  complete := fun e ↦ by cases e <;> simp

/-- The closed planar line segment corresponding to edge `e` of rectangle `R`. -/
def PlanarBox.edgeSet (R : PlanarBox) (e : RectEdge) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  match e with
  | .left => {p | p 0 = R.xMin ∧ p 1 ∈ Set.Icc R.yMin R.yMax}
  | .right => {p | p 0 = R.xMax ∧ p 1 ∈ Set.Icc R.yMin R.yMax}
  | .bottom => {p | p 0 ∈ Set.Icc R.xMin R.xMax ∧ p 1 = R.yMin}
  | .top => {p | p 0 ∈ Set.Icc R.xMin R.xMax ∧ p 1 = R.yMax}

/-- Every edge of `R` is contained in `R`. -/
theorem PlanarBox.edgeSet_subset (R : PlanarBox) (e : RectEdge) :
    R.edgeSet e ⊆ (R : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro p hp
  cases e <;> simp only [PlanarBox.edgeSet, Set.mem_ofPred_eq, SetLike.mem_coe,
    PlanarBox.mem_iff] at hp ⊢
  · exact ⟨⟨hp.1.ge, hp.1.le.trans R.hx.le⟩, hp.2⟩
  · exact ⟨⟨R.hx.le.trans hp.1.ge, hp.1.le⟩, hp.2⟩
  · exact ⟨hp.1, ⟨hp.2.ge, hp.2.le.trans R.hy.le⟩⟩
  · exact ⟨hp.1, ⟨R.hy.le.trans hp.2.ge, hp.2.le⟩⟩

/-- Every edge of `R` is nonempty. -/
theorem PlanarBox.edgeSet_nonempty (R : PlanarBox) (e : RectEdge) :
    (R.edgeSet e).Nonempty := by
  cases e
  · exact ⟨WithLp.toLp 2 ![R.xMin, R.yMin], by simp [PlanarBox.edgeSet, R.hy.le]⟩
  · exact ⟨WithLp.toLp 2 ![R.xMax, R.yMin], by simp [PlanarBox.edgeSet, R.hy.le]⟩
  · exact ⟨WithLp.toLp 2 ![R.xMin, R.yMin], by simp [PlanarBox.edgeSet, R.hx.le]⟩
  · exact ⟨WithLp.toLp 2 ![R.xMin, R.yMax], by simp [PlanarBox.edgeSet, R.hx.le]⟩

private lemma infDist_vertical_segment {p : EuclideanSpace ℝ (Fin 2)} {x₀ y₁ y₂ : ℝ}
    (hy : p 1 ∈ Set.Icc y₁ y₂) :
    Metric.infDist p {q : EuclideanSpace ℝ (Fin 2) | q 0 = x₀ ∧ q 1 ∈ Set.Icc y₁ y₂} =
      |p 0 - x₀| := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, p 1]
  have hq : q ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 = x₀ ∧ q 1 ∈ Set.Icc y₁ y₂} :=
    ⟨by simp [q], by simpa [q] using hy⟩
  have hdist_q : dist p q = |p 0 - x₀| := by
    have hsq : dist p q ^ 2 = |p 0 - x₀| ^ 2 := by rw [fin2_dist_sq, sq_abs]; simp [q]
    nlinarith [dist_nonneg (x := p) (y := q), abs_nonneg (p 0 - x₀)]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hq).trans_eq hdist_q)
    ((Metric.le_infDist ⟨q, hq⟩).mpr fun r hr ↦ ?_)
  have hr0 : r 0 = x₀ := hr.1
  have hsq : |p 0 - x₀| ^ 2 ≤ dist p r ^ 2 := by
    rw [fin2_dist_sq, hr0, sq_abs]; nlinarith [sq_nonneg (p 1 - r 1)]
  nlinarith [dist_nonneg (x := p) (y := r), abs_nonneg (p 0 - x₀)]

private lemma infDist_horizontal_segment {p : EuclideanSpace ℝ (Fin 2)} {x₁ x₂ y₀ : ℝ}
    (hx : p 0 ∈ Set.Icc x₁ x₂) :
    Metric.infDist p {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Icc x₁ x₂ ∧ q 1 = y₀} =
      |p 1 - y₀| := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, y₀]
  have hq : q ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Icc x₁ x₂ ∧ q 1 = y₀} :=
    ⟨by simpa [q] using hx, by simp [q]⟩
  have hdist_q : dist p q = |p 1 - y₀| := by
    have hsq : dist p q ^ 2 = |p 1 - y₀| ^ 2 := by rw [fin2_dist_sq, sq_abs]; simp [q]
    nlinarith [dist_nonneg (x := p) (y := q), abs_nonneg (p 1 - y₀)]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hq).trans_eq hdist_q)
    ((Metric.le_infDist ⟨q, hq⟩).mpr fun r hr ↦ ?_)
  have hr1 : r 1 = y₀ := hr.2
  have hsq : |p 1 - y₀| ^ 2 ≤ dist p r ^ 2 := by
    rw [fin2_dist_sq, hr1, sq_abs]; nlinarith [sq_nonneg (p 0 - r 0)]
  nlinarith [dist_nonneg (x := p) (y := r), abs_nonneg (p 1 - y₀)]

/-- For any point `p ∈ R`, the Euclidean distance from `p` to each edge of `R` equals the
orthogonal coordinate distance to that edge. -/
theorem PlanarBox.infDist_edgeSet (R : PlanarBox)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ R) (e : RectEdge) :
    Metric.infDist p (R.edgeSet e) =
      match e with
      | .left => p 0 - R.xMin
      | .right => R.xMax - p 0
      | .bottom => p 1 - R.yMin
      | .top => R.yMax - p 1 := by
  rw [PlanarBox.mem_iff] at hp
  cases e <;> dsimp only [PlanarBox.edgeSet]
  · exact (infDist_vertical_segment hp.2).trans (abs_of_nonneg (sub_nonneg.mpr hp.1.1))
  · rw [infDist_vertical_segment hp.2, abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr hp.1.2)
  · exact (infDist_horizontal_segment hp.1).trans (abs_of_nonneg (sub_nonneg.mpr hp.2.1))
  · rw [infDist_horizontal_segment hp.1, abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr hp.2.2)

/-- A finite planar point configuration `x : Fin n → ℝ²` is *nice* for `R` if every edge
`e : RectEdge` has a unique closest point index `idx e : Fin n` in `x`, and distinct edges have
distinct closest point indices. -/
def PlanarBox.IsNice {n : ℕ} (R : PlanarBox)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ idx : RectEdge → Fin n,
    Function.Injective idx ∧
    ∀ e : RectEdge, ∀ j : Fin n, j ≠ idx e →
      Metric.infDist (x (idx e)) (R.edgeSet e) < Metric.infDist (x j) (R.edgeSet e)

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.IsNice`. -/
theorem PlanarBox.isNice_def {n : ℕ} (R : PlanarBox)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    R.IsNice x ↔
      ∃ idx : RectEdge → Fin n,
        Function.Injective idx ∧
        ∀ e : RectEdge, ∀ j : Fin n, j ≠ idx e →
          Metric.infDist (x (idx e)) (R.edgeSet e) < Metric.infDist (x j) (R.edgeSet e) :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.PlanarBox.IsNice`. -/
@[simp, grind =]
theorem PlanarBox.isNice_iff {n : ℕ} {R : PlanarBox}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} :
    R.IsNice x ↔
      ∃ idx : RectEdge → Fin n,
        Function.Injective idx ∧
        ∀ e : RectEdge, ∀ j : Fin n, j ≠ idx e →
          Metric.infDist (x (idx e)) (R.edgeSet e) < Metric.infDist (x j) (R.edgeSet e) :=
  Iff.rfl

/-- Equivalent `∃!` characterization of `EuclideanGeometry.PlanarBox.IsNice`: each edge
has a unique nearest point index in `x`, and distinct edges attain their unique minima at
distinct indices. -/
theorem PlanarBox.isNice_iff_existsUnique {n : ℕ} {R : PlanarBox}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} :
    R.IsNice x ↔
      (∀ e : RectEdge, ∃! i : Fin n, ∀ j : Fin n,
        Metric.infDist (x i) (R.edgeSet e) ≤ Metric.infDist (x j) (R.edgeSet e)) ∧
      (∀ e₁ e₂ : RectEdge, ∀ i₁ i₂ : Fin n,
        (∀ j : Fin n, Metric.infDist (x i₁) (R.edgeSet e₁) ≤ Metric.infDist (x j) (R.edgeSet e₁)) →
        (∀ j : Fin n, Metric.infDist (x i₂) (R.edgeSet e₂) ≤ Metric.infDist (x j) (R.edgeSet e₂)) →
        e₁ ≠ e₂ → i₁ ≠ i₂) := by
  classical
  constructor
  · rintro ⟨idx, hinj, hmin⟩
    refine ⟨fun e ↦ ⟨idx e, fun j ↦ ?_, fun i hi ↦ ?_⟩, fun e₁ e₂ i₁ i₂ h1 h2 he ↦ ?_⟩
    · by_cases hje : j = idx e
      · rw [hje]
      · exact (hmin e j hje).le
    · by_contra hne; linarith [hmin e i hne, hi (idx e)]
    · have hi1 : i₁ = idx e₁ := by by_contra hne; linarith [hmin e₁ i₁ hne, h1 (idx e₁)]
      have hi2 : i₂ = idx e₂ := by by_contra hne; linarith [hmin e₂ i₂ hne, h2 (idx e₂)]
      rw [hi1, hi2]; exact hinj.ne he
  · rintro ⟨huniq, hdisj⟩
    refine ⟨fun e ↦ Classical.choose (huniq e), fun e₁ e₂ heq ↦ ?_, fun e j hje ↦ ?_⟩
    · by_contra he
      exact hdisj e₁ e₂ _ _ (Classical.choose_spec (huniq e₁)).1
        (Classical.choose_spec (huniq e₂)).1 he heq
    · refine lt_of_le_of_ne ((Classical.choose_spec (huniq e)).1 j) fun heq ↦ hje ?_
      exact (Classical.choose_spec (huniq e)).2 j fun k ↦
        heq ▸ (Classical.choose_spec (huniq e)).1 k

/-! #### Non-vacuity witnesses -/

private lemma unitSquare_shared_noncrossing {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : planarCross (v₁ - u) (v₂ - u) ≠ 0) : SegmentsNoncrossing u v₁ u v₂ :=
  (segmentsNoncrossing_of_not_collinear_shared
    ((planarCross_ne_zero_iff_not_collinear u v₁ v₂).mp h)).2

/-- Non-vacuity witness: there exists a 4-point configuration in `[0, 1]^2` for which the
identity permutation is a noncrossing Hamiltonian tour. -/
theorem exists_isNoncrossingTour_unitCube :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ EuclideanSpace.unitCube 2) ∧ IsNoncrossingTour x 1 := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 1]
    | ⟨3, _⟩ => WithLp.toLp 2 ![0, 1]
  have hx_mem : ∀ i : Fin 4, x i ∈ EuclideanSpace.unitCube 2 := by
    intro i; rw [EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two]
    fin_cases i <;> simp [x]
  have hinj : Function.Injective x := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    interval_cases i <;> interval_cases j <;> simp [x] at h0 h1 ⊢
  let fx : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  let fy : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hlt : ∀ {i j : Fin 4}, i < j →
      SegmentsNoncrossing (x i) (x ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)
        (x j) (x ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.lt_def] at hij
    interval_cases i <;> interval_cases j <;> try omega
    · exact (unitSquare_shared_noncrossing (by simp [planarCross_def, x])).swap_left
    · exact (segmentsNoncrossing_of_linearFunctional_lt fy (by simp [fy, x])).2
    · have h3 : (⟨(↑(⟨3, hj⟩ : Fin 4) + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨0, hi⟩ := by
        ext; simp
      rw [h3]
      exact (unitSquare_shared_noncrossing (by simp [planarCross_def, x])).swap_right
    · exact (unitSquare_shared_noncrossing (by simp [planarCross_def, x])).swap_left
    · exact (segmentsNoncrossing_of_linearFunctional_lt fx (by simp [fx, x])).2.symm
    · exact (unitSquare_shared_noncrossing (by simp [planarCross_def, x])).swap_left
  refine ⟨x, hx_mem, hinj, fun i j hij ↦ ?_⟩
  simp only [Equiv.Perm.one_apply]
  rcases lt_trichotomy i j with h1 | rfl | h2
  · exact hlt h1
  · exact absurd rfl hij
  · exact (hlt h2).symm

/-- Non-vacuity witness: `PlanarBox.unitSquareBox` admits an injective 4-point
configuration satisfying `PlanarBox.IsNice`. -/
theorem exists_isNice_unitSquareBox :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ PlanarBox.unitSquareBox) ∧
      Function.Injective x ∧
      PlanarBox.unitSquareBox.IsNice x := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => WithLp.toLp 2 ![1 / 8, 1 / 2]
    | ⟨1, _⟩ => WithLp.toLp 2 ![7 / 8, 1 / 2]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2, 1 / 8]
    | ⟨3, _⟩ => WithLp.toLp 2 ![1 / 2, 7 / 8]
  have hx_mem : ∀ i : Fin 4, x i ∈ PlanarBox.unitSquareBox := by
    intro i; rw [PlanarBox.mem_iff]
    fin_cases i <;> simp [x, PlanarBox.unitSquareBox] <;> constructor <;> norm_num
  have hx_inj : Function.Injective x := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    interval_cases i <;> interval_cases j <;> simp [x] at h0 h1 ⊢ <;> linarith
  let idx : RectEdge → Fin 4
    | .left => 0 | .right => 1 | .bottom => 2 | .top => 3
  have hidx_inj : Function.Injective idx := by
    intro e₁ e₂ h; cases e₁ <;> cases e₂ <;> first | rfl | simp [idx] at h
  refine ⟨x, hx_mem, hx_inj, idx, hidx_inj, fun e j hje ↦ ?_⟩
  rw [PlanarBox.unitSquareBox.infDist_edgeSet (hx_mem (idx e)),
    PlanarBox.unitSquareBox.infDist_edgeSet (hx_mem j)]
  cases e <;> fin_cases j <;>
    first | exact absurd rfl hje | (simp [idx, x, PlanarBox.unitSquareBox]; norm_num)

end PlanarBoxangles

end EuclideanGeometry
