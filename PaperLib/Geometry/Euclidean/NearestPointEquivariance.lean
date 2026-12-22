module

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.PointCloudMetric
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Data.Finset.Max

/-!
# Isometry Equivariance of Metric Projections, Indexed Nearest Neighbors, and Farthest-Point
Sampling

Isometric and affine-isometric equivariance for nearest-point projections and indexed finite
point-cloud sampling operators in `Metric` and `EuclideanGeometry`:

1. **Metric projection equivariance (`Metric`)**: equivariance of `Metric.metricProjSet`,
   `Metric.HasUniqueNearestPoint`, `Metric.unpSet`, and `Metric.nearestPointProj` under
   `e : X ≃ᵢ Y` and `g : E ≃ᵃⁱ[ℝ] E`, plus displacement equivariance
   `g p - g x = g.linearIsometryEquiv (p - x)`.
2. **Indexed finite point-cloud nearest-neighbor selection (`EuclideanGeometry`)**: deterministic
   minimum-index tie-breaking `EuclideanGeometry.nearestIndexFinset`,
   `EuclideanGeometry.nearestIndexVal`, and `EuclideanGeometry.nearestPointVal` on `p : Fin n → E`,
   proving strict index invariance under `e : E ≃ᵢ F` and affine displacement equivariance under
   `g : E ≃ᵃⁱ[ℝ] E`.
3. **Indexed farthest-point sampling (`EuclideanGeometry`)**: `EuclideanGeometry.pointSubsetDist`,
   `EuclideanGeometry.fpsNextIndex`, and `EuclideanGeometry.fpsSubset`, proving monotonicity,
   nonemptiness, exact cardinality `min k n`, strict index invariance under `e : E ≃ᵢ F`, Gonzalez
   $2$-approximation optimality, and image cardinality `min k n` under injective embeddings.

## Main declarations

* `Metric.metricProjSet_isometryEquiv`, `Metric.metricProjSet_affineIsometryEquiv`,
  `Metric.hasUniqueNearestPoint_affineIsometryEquiv_iff`, `Metric.nearestPointProj_isometryEquiv`:
  metric-projection and unique-nearest-point equivariance.
* `EuclideanGeometry.nearestIndexFinset`, `EuclideanGeometry.nearestIndexVal`,
  `EuclideanGeometry.nearestPointVal`: deterministic indexed nearest-neighbor projection with
  isometry invariance and affine displacement equivariance.
* `EuclideanGeometry.pointSubsetDist`, `EuclideanGeometry.fpsNextIndex`,
  `EuclideanGeometry.fpsSubset`, `EuclideanGeometry.fillDistance_fpsSubset_le_two_mul`,
  `EuclideanGeometry.card_image_fpsSubset_eq_min`: indexed farthest-point sampling with
  isometry invariance and Gonzalez $2$-approximation optimality.

## References

* Julian Suk, Christoph Brune, Jelmer M. Wolterink, *SE(3) symmetry lets graph neural networks
  learn arterial velocity estimation from small datasets*, arXiv:2302.08780 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Pointwise

namespace Metric

/-! ### 1. Isometry and affine-isometry equivariance of metric projections -/

section IsometryEquiv

variable {X : Type*} {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The metric projection set commutes with metric isometry equivalences `e : X ≃ᵢ Y`. -/
theorem metricProjSet_image_isometryEquiv (e : X ≃ᵢ Y) (S : Set X) (x : X) :
    metricProjSet (e '' S) (e x) = e '' metricProjSet S x := by
  ext y
  simp only [mem_metricProjSet_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨p, hpS, rfl⟩, hle⟩
    refine ⟨p, ⟨hpS, fun q hqS ↦ ?_⟩, rfl⟩
    have hq := hle q hqS; rwa [e.dist_eq, e.dist_eq] at hq
  · rintro ⟨p, ⟨hpS, hle⟩, rfl⟩
    refine ⟨⟨p, hpS, rfl⟩, fun q hqS ↦ ?_⟩
    rw [e.dist_eq, e.dist_eq]; exact hle q hqS

/-- Existence of a unique nearest point is invariant under metric isometry equivalences. -/
theorem hasUniqueNearestPoint_image_isometryEquiv_iff (e : X ≃ᵢ Y) (S : Set X) (x : X) :
    HasUniqueNearestPoint (e '' S) (e x) ↔ HasUniqueNearestPoint S x := by
  rw [hasUniqueNearestPoint_iff, hasUniqueNearestPoint_iff, metricProjSet_image_isometryEquiv]
  constructor
  · rintro ⟨y, ⟨p, hp, rfl⟩, hy⟩; exact ⟨p, hp, fun q hq ↦ e.injective (hy (e q) ⟨q, hq, rfl⟩)⟩
  · rintro ⟨p, hp, hp_uniq⟩
    refine ⟨e p, ⟨p, hp, rfl⟩, ?_⟩; rintro y ⟨q, hq, rfl⟩; exact congrArg e (hp_uniq q hq)

/-- The unique-nearest-point locus commutes with metric isometry equivalences. -/
theorem unpSet_image_isometryEquiv (e : X ≃ᵢ Y) (S : Set X) : unpSet (e '' S) = e '' unpSet S := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_unpSet_iff, mem_image, e.injective.eq_iff, exists_eq_right]
  exact hasUniqueNearestPoint_image_isometryEquiv_iff e S x

/-- On points with a unique nearest point in `S`, `nearestPointProj` commutes with `e : X ≃ᵢ Y`. -/
theorem nearestPointProj_image_isometryEquiv_of_hasUniqueNearestPoint (e : X ≃ᵢ Y)
    {S : Set X} {x : X} (hx : HasUniqueNearestPoint S x) :
    nearestPointProj (e '' S) (e x) = e (nearestPointProj S x) := by
  have hx' : x ∈ unpSet S := mem_unpSet_iff.mpr hx
  have hex' : e x ∈ unpSet (e '' S) :=
    mem_unpSet_iff.mpr ((hasUniqueNearestPoint_image_isometryEquiv_iff e S x).mpr hx)
  have hmem : e (nearestPointProj S x) ∈ metricProjSet (e '' S) (e x) := by
    rw [metricProjSet_image_isometryEquiv]
    exact ⟨nearestPointProj S x, nearestPointProj_mem_metricProjSet_of_mem_unpSet hx', rfl⟩
  exact (eq_nearestPointProj_of_mem_unpSet hex' hmem).symm

end IsometryEquiv

section AffineIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric projection set commutes with affine isometry equivalences `g : E ≃ᵃⁱ[ℝ] E`. -/
theorem metricProjSet_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E) (S : Set E) (x : E) :
    metricProjSet (g '' S) (g x) = g '' metricProjSet S x := by
  simpa using metricProjSet_image_isometryEquiv g.toIsometryEquiv S x

/-- Existence of a unique nearest point is invariant under affine isometry equivalences. -/
theorem hasUniqueNearestPoint_affineIsometryEquiv_iff (g : E ≃ᵃⁱ[ℝ] E) (S : Set E) (x : E) :
    HasUniqueNearestPoint (g '' S) (g x) ↔ HasUniqueNearestPoint S x := by
  simpa using hasUniqueNearestPoint_image_isometryEquiv_iff g.toIsometryEquiv S x

/-- The unique-nearest-point locus commutes with affine isometry equivalences. -/
theorem unpSet_image_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E) (S : Set E) :
    unpSet (g '' S) = g '' unpSet S := by
  simpa using unpSet_image_isometryEquiv g.toIsometryEquiv S

/-- If `p ∈ metricProjSet S x`, then `g p ∈ metricProjSet (g '' S) (g x)` and
`g p - g x = g.linearIsometryEquiv (p - x)`. -/
theorem sub_mem_metricProjSet_affineIsometryEquiv (g : E ≃ᵃⁱ[ℝ] E) {S : Set E} {x p : E}
    (hp : p ∈ metricProjSet S x) :
    g p ∈ metricProjSet (g '' S) (g x) ∧ g p - g x = g.linearIsometryEquiv (p - x) := by
  refine ⟨?_, ?_⟩
  · rw [metricProjSet_affineIsometryEquiv]; exact ⟨p, hp, rfl⟩
  · simpa [vsub_eq_sub] using (g.map_vsub p x).symm

end AffineIsometryEquiv

end Metric

namespace EuclideanGeometry

/-! ### 2. Indexed finite point-cloud nearest-neighbor selection -/

section IndexedNearestNeighbor

variable {E : Type*} {F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- The finset of indices `j ∈ P` minimizing `dist x (p j)` over `j ∈ P`. -/
noncomputable def nearestIndexFinset {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (x : E) :
    Finset (Fin n) := P.filter (fun j ↦ ∀ k ∈ P, dist x (p j) ≤ dist x (p k))

/-- Definitional unfolding of `EuclideanGeometry.nearestIndexFinset`. -/
theorem nearestIndexFinset_def {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (x : E) :
    nearestIndexFinset p P x = P.filter (fun j ↦ ∀ k ∈ P, dist x (p j) ≤ dist x (p k)) := by
  rw [nearestIndexFinset]

/-- Membership characterization of `EuclideanGeometry.nearestIndexFinset`. -/
@[simp, grind =]
theorem mem_nearestIndexFinset_iff {n : ℕ} {p : Fin n → E} {P : Finset (Fin n)} {x : E}
    {j : Fin n} :
    j ∈ nearestIndexFinset p P x ↔ j ∈ P ∧ ∀ k ∈ P, dist x (p j) ≤ dist x (p k) := by
  rw [nearestIndexFinset_def, Finset.mem_filter]

/-- Every nonempty index subset `P` has a nonempty finset of nearest-neighbor indices. -/
theorem nearestIndexFinset_nonempty {n : ℕ} (p : Fin n → E) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : E) : (nearestIndexFinset p P x).Nonempty := by
  obtain ⟨j, hjP, hjmin⟩ := P.exists_min_image (fun k ↦ dist x (p k)) hP
  exact ⟨j, mem_nearestIndexFinset_iff.mpr ⟨hjP, hjmin⟩⟩

/-- Strict invariance of `nearestIndexFinset` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem nearestIndexFinset_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E)
    (P : Finset (Fin n)) (x : E) :
    nearestIndexFinset (fun i ↦ e (p i)) P (e x) = nearestIndexFinset p P x := by
  ext j; simp only [mem_nearestIndexFinset_iff, e.dist_eq]

/-- Deterministic nearest-neighbor index in `P : Finset (Fin n)` to `x : E`, breaking ties by
choosing the smallest index in `Fin n`. -/
noncomputable def nearestIndexVal {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) : Fin n := (nearestIndexFinset p P x).min' (nearestIndexFinset_nonempty p P hP x)

/-- Definitional formula for `EuclideanGeometry.nearestIndexVal`. -/
theorem nearestIndexVal_def {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty) (x : E) :
    nearestIndexVal p P hP x =
      (nearestIndexFinset p P x).min' (nearestIndexFinset_nonempty p P hP x) := by
  rw [nearestIndexVal]

/-- `nearestIndexVal p P hP x` belongs to `nearestIndexFinset p P x`. -/
theorem nearestIndexVal_mem_nearestIndexFinset {n : ℕ} (p : Fin n → E) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : E) : nearestIndexVal p P hP x ∈ nearestIndexFinset p P x :=
  Finset.min'_mem (nearestIndexFinset p P x) (nearestIndexFinset_nonempty p P hP x)

/-- `nearestIndexVal p P hP x` belongs to `P`. -/
theorem nearestIndexVal_mem {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) : nearestIndexVal p P hP x ∈ P :=
  (mem_nearestIndexFinset_iff.mp (nearestIndexVal_mem_nearestIndexFinset p P hP x)).1

/-- Distance minimality of `nearestIndexVal p P hP x` over all `k ∈ P`. -/
theorem nearestIndexVal_dist_le {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) {k : Fin n} (hk : k ∈ P) : dist x (p (nearestIndexVal p P hP x)) ≤ dist x (p k) :=
  (mem_nearestIndexFinset_iff.mp (nearestIndexVal_mem_nearestIndexFinset p P hP x)).2 k hk

/-- Strict invariance of `nearestIndexVal` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem nearestIndexVal_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : E) :
    nearestIndexVal (fun i ↦ e (p i)) P hP (e x) = nearestIndexVal p P hP x := by
  simp only [nearestIndexVal_def, nearestIndexFinset_map_isometryEquiv]

/-- When `p` is injective on `P`, querying at `p i` for `i ∈ P` returns index `i`. -/
theorem nearestIndexVal_self_of_injOn {X : Type*} [MetricSpace X] {n : ℕ} {p : Fin n → X}
    {P : Finset (Fin n)} (hP : P.Nonempty) (hinj : Set.InjOn p (P : Set (Fin n))) {i : Fin n}
    (hi : i ∈ P) : nearestIndexVal p P hP (p i) = i := by
  have hmem := nearestIndexVal_mem p P hP (p i)
  have hdist : dist (p i) (p (nearestIndexVal p P hP (p i))) ≤ dist (p i) (p i) :=
    nearestIndexVal_dist_le p P hP (p i) hi
  rw [dist_self] at hdist; exact hinj hmem hi (dist_le_zero.mp hdist).symm

/-- Nearest-neighbor point `p (nearestIndexVal p P hP x)` in `E`. -/
noncomputable def nearestPointVal {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) : E := p (nearestIndexVal p P hP x)

/-- Definitional formula for `EuclideanGeometry.nearestPointVal`. -/
theorem nearestPointVal_def {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) : nearestPointVal p P hP x = p (nearestIndexVal p P hP x) := by rw [nearestPointVal]

/-- `nearestPointVal p P hP x` belongs to `p '' (P : Set (Fin n))`. -/
theorem nearestPointVal_mem {n : ℕ} (p : Fin n → E) (P : Finset (Fin n)) (hP : P.Nonempty)
    (x : E) : nearestPointVal p P hP x ∈ p '' (P : Set (Fin n)) :=
  ⟨nearestIndexVal p P hP x, nearestIndexVal_mem p P hP x, rfl⟩

/-- `nearestPointVal p P hP x` belongs to `Metric.metricProjSet (p '' (P : Set (Fin n))) x`. -/
theorem nearestPointVal_mem_metricProjSet {n : ℕ} (p : Fin n → E) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : E) :
    nearestPointVal p P hP x ∈ Metric.metricProjSet (p '' (P : Set (Fin n))) x := by
  refine Metric.mem_metricProjSet_iff.mpr ⟨nearestPointVal_mem p P hP x, ?_⟩
  rintro q ⟨k, hk, rfl⟩; exact nearestIndexVal_dist_le p P hP x hk

/-- Equivariance of `nearestPointVal` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem nearestPointVal_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E) (P : Finset (Fin n))
    (hP : P.Nonempty) (x : E) :
    nearestPointVal (fun i ↦ e (p i)) P hP (e x) = e (nearestPointVal p P hP x) := by
  rw [nearestPointVal_def, nearestPointVal_def, nearestIndexVal_map_isometryEquiv]

end IndexedNearestNeighbor

section AffineNearestNeighbor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariance of the nearest-neighbor displacement under `g : E ≃ᵃⁱ[ℝ] E`. -/
theorem nearestPointVal_affineIsometryEquiv_sub (g : E ≃ᵃⁱ[ℝ] E) {n : ℕ} (p : Fin n → E)
    (P : Finset (Fin n)) (hP : P.Nonempty) (x : E) :
    nearestPointVal (g ∘ p) P hP (g x) - g x =
      g.linearIsometryEquiv (nearestPointVal p P hP x - x) := by
  have hpt : nearestPointVal (g ∘ p) P hP (g x) = g (nearestPointVal p P hP x) := by
    simpa [Function.comp_def] using nearestPointVal_map_isometryEquiv g.toIsometryEquiv p P hP x
  rw [hpt]; simpa [vsub_eq_sub] using (g.map_vsub (nearestPointVal p P hP x) x).symm

end AffineNearestNeighbor

/-! ### 3. Indexed Farthest-Point Sampling (FPS) and isometry invariance -/

section IndexedFPS

variable {E : Type*} {F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Point-to-subset distance `Metric.infDist (p i) (p '' (S : Set (Fin n)))`. -/
noncomputable def pointSubsetDist {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  Metric.infDist (p i) (p '' (S : Set (Fin n)))

/-- Definitional formula for `EuclideanGeometry.pointSubsetDist`. -/
theorem pointSubsetDist_def {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i : Fin n) :
    pointSubsetDist p S i = Metric.infDist (p i) (p '' (S : Set (Fin n))) := by
  rw [pointSubsetDist]

/-- `pointSubsetDist p S i` is nonnegative. -/
theorem pointSubsetDist_nonneg {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i : Fin n) :
    0 ≤ pointSubsetDist p S i := Metric.infDist_nonneg

/-- `pointSubsetDist p S i = 0` whenever `i ∈ S`. -/
theorem pointSubsetDist_eq_zero_of_mem {n : ℕ} (p : Fin n → E) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : pointSubsetDist p S i = 0 := Metric.infDist_zero_of_mem ⟨i, hi, rfl⟩

/-- Strict invariance of `pointSubsetDist` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem pointSubsetDist_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E) (S : Finset (Fin n))
    (i : Fin n) : pointSubsetDist (fun j ↦ e (p j)) S i = pointSubsetDist p S i := by
  rw [pointSubsetDist_def, pointSubsetDist_def]
  have himg : (fun j ↦ e (p j)) '' (S : Set (Fin n)) = e '' (p '' (S : Set (Fin n))) := by
    ext y; simp
  rw [himg]; exact Metric.infDist_image e.isometry

private lemma fpsMaximizer_nonempty {n : ℕ} (p : Fin n → E) (S : Finset (Fin n))
    (hrem : (Finset.univ \ S).Nonempty) :
    ((Finset.univ \ S).filter
      (fun i ↦ ∀ j ∈ Finset.univ \ S, pointSubsetDist p S j ≤ pointSubsetDist p S i)).Nonempty := by
  obtain ⟨i, hi_mem, hi_max⟩ := (Finset.univ \ S).exists_max_image (pointSubsetDist p S) hrem
  exact ⟨i, Finset.mem_filter.mpr ⟨hi_mem, hi_max⟩⟩

/-- Next index selected by deterministic indexed Farthest-Point Sampling given `S` and `i₀`. -/
noncomputable def fpsNextIndex {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i₀ : Fin n) : Fin n :=
  if _ : S.Nonempty then
    if hrem : (Finset.univ \ S).Nonempty then
      ((Finset.univ \ S).filter
        (fun i ↦ ∀ j ∈ Finset.univ \ S,
          pointSubsetDist p S j ≤ pointSubsetDist p S i)).min'
        (fpsMaximizer_nonempty p S hrem)
    else i₀
  else i₀

/-- Definitional formula for `EuclideanGeometry.fpsNextIndex`. -/
theorem fpsNextIndex_def {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i₀ : Fin n) :
    fpsNextIndex p S i₀ =
      if _ : S.Nonempty then
        if hrem : (Finset.univ \ S).Nonempty then
          ((Finset.univ \ S).filter
            (fun i ↦ ∀ j ∈ Finset.univ \ S,
              pointSubsetDist p S j ≤ pointSubsetDist p S i)).min'
            (let ⟨i, hi_mem, hi_max⟩ :=
              (Finset.univ \ S).exists_max_image (pointSubsetDist p S) hrem
            ⟨i, Finset.mem_filter.mpr ⟨hi_mem, hi_max⟩⟩)
        else i₀
      else i₀ := by
  rw [fpsNextIndex]

/-- When `(Finset.univ \ S).Nonempty`, `fpsNextIndex p S i₀` belongs to `Finset.univ \ S`. -/
theorem fpsNextIndex_mem_sdiff {n : ℕ} (p : Fin n → E) (S : Finset (Fin n)) (i₀ : Fin n)
    (hrem : (Finset.univ \ S).Nonempty) : fpsNextIndex p S i₀ ∈ Finset.univ \ S := by
  rw [fpsNextIndex_def]
  split_ifs with hS
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, Finset.notMem_empty i₀⟩

/-- Optimality of `fpsNextIndex p S i₀` over `j : Fin n`. -/
theorem fpsNextIndex_spec {n : ℕ} (p : Fin n → E) {S : Finset (Fin n)} (hS : S.Nonempty)
    (i₀ : Fin n) (hrem : (Finset.univ \ S).Nonempty) (j : Fin n) :
    pointSubsetDist p S j ≤ pointSubsetDist p S (fpsNextIndex p S i₀) := by
  by_cases hjS : j ∈ S
  · rw [pointSubsetDist_eq_zero_of_mem p hjS]; exact pointSubsetDist_nonneg p S _
  · have hj_rem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
    rw [fpsNextIndex_def]; split_ifs
    have hmem := Finset.min'_mem
      ((Finset.univ \ S).filter
        (fun i ↦ ∀ m ∈ Finset.univ \ S, pointSubsetDist p S m ≤ pointSubsetDist p S i))
      (fpsMaximizer_nonempty p S hrem)
    exact (Finset.mem_filter.mp hmem).2 j hj_rem

/-- Strict invariance of `fpsNextIndex` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem fpsNextIndex_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E) (S : Finset (Fin n))
    (i₀ : Fin n) : fpsNextIndex (fun j ↦ e (p j)) S i₀ = fpsNextIndex p S i₀ := by
  have hfilt :
      ((Finset.univ \ S).filter
        (fun i ↦ ∀ j ∈ Finset.univ \ S,
          pointSubsetDist (fun m ↦ e (p m)) S j ≤ pointSubsetDist (fun m ↦ e (p m)) S i)) =
      (Finset.univ \ S).filter
        (fun i ↦ ∀ j ∈ Finset.univ \ S, pointSubsetDist p S j ≤ pointSubsetDist p S i) := by
    ext i; simp only [Finset.mem_filter, pointSubsetDist_map_isometryEquiv]
  rw [fpsNextIndex_def, fpsNextIndex_def]
  split_ifs
  · simp only [hfilt]
  · rfl
  · rfl

/-- Deterministic indexed Farthest-Point Sampling sequence `fpsSubset p i₀ k : Finset (Fin n)`. -/
noncomputable def fpsSubset {n : ℕ} (p : Fin n → E) (i₀ : Fin n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 =>
      let S := fpsSubset p i₀ k
      if (Finset.univ \ S).Nonempty then insert (fpsNextIndex p S i₀) S else S

/-- Base case `fpsSubset p i₀ 0 = ∅`. -/
@[simp, grind =]
theorem fpsSubset_zero {n : ℕ} (p : Fin n → E) (i₀ : Fin n) : fpsSubset p i₀ 0 = ∅ := by
  rw [fpsSubset.eq_1]

/-- Recursive unfolding of `fpsSubset p i₀ (k + 1)`. -/
theorem fpsSubset_succ {n : ℕ} (p : Fin n → E) (i₀ : Fin n) (k : ℕ) :
    fpsSubset p i₀ (k + 1) =
      if (Finset.univ \ fpsSubset p i₀ k).Nonempty then
        insert (fpsNextIndex p (fpsSubset p i₀ k) i₀) (fpsSubset p i₀ k)
      else fpsSubset p i₀ k := by
  rw [fpsSubset.eq_2]

/-- Monotonicity of `EuclideanGeometry.fpsSubset` in `k`. -/
theorem fpsSubset_mono {n : ℕ} (p : Fin n → E) (i₀ : Fin n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fpsSubset p i₀ k₁ ⊆ fpsSubset p i₀ k₂ := by
  induction hk with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
      refine ih.trans ?_; rw [fpsSubset_succ]; split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl

/-- Exact cardinality formula `(fpsSubset p i₀ k).card = min k n`. -/
theorem fpsSubset_card_eq_min {n : ℕ} (p : Fin n → E) (i₀ : Fin n) (k : ℕ) :
    (fpsSubset p i₀ k).card = min k n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [fpsSubset_succ]
      split_ifs with hrem
      · have hnot : fpsNextIndex p (fpsSubset p i₀ k) i₀ ∉ fpsSubset p i₀ k :=
          (Finset.mem_sdiff.mp (fpsNextIndex_mem_sdiff p (fpsSubset p i₀ k) i₀ hrem)).2
        have hlt : (fpsSubset p i₀ k).card < n := by
          by_contra hge
          have hle : (Finset.univ : Finset (Fin n)).card ≤ (fpsSubset p i₀ k).card := by
            rw [Finset.card_univ, Fintype.card_fin]; exact Nat.le_of_not_lt hge
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ fpsSubset p i₀ k :=
            (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle).symm.subset
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub] at hrem
          exact Finset.not_nonempty_empty hrem
        rw [Finset.card_insert_of_notMem hnot, ih]; omega
      · have heq : fpsSubset p i₀ k = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _)
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hrem))
        rw [heq] at ih ⊢
        simp only [Finset.card_univ, Fintype.card_fin] at ih ⊢; omega

/-- For every `k ≥ 1`, `fpsSubset p i₀ k` is nonempty (since `i₀ : Fin n` implies `0 < n`). -/
theorem fpsSubset_nonempty {n : ℕ} (p : Fin n → E) (i₀ : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    (fpsSubset p i₀ k).Nonempty := by
  rw [← Finset.card_pos, fpsSubset_card_eq_min]
  exact lt_min hk i₀.pos

/-- Strict invariance of `fpsSubset` under metric isometry equivalences `e : E ≃ᵢ F`. -/
theorem fpsSubset_map_isometryEquiv (e : E ≃ᵢ F) {n : ℕ} (p : Fin n → E)
    (i₀ : Fin n) (k : ℕ) :
    fpsSubset (fun j ↦ e (p j)) i₀ k = fpsSubset p i₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [fpsSubset_succ, fpsSubset_succ, ih, fpsNextIndex_map_isometryEquiv]

private lemma pointSubsetDist_fpsNextIndex_ge_fillDistance {n : ℕ} (p : Fin n → E)
    (i₀ : Fin n) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hrem : (Finset.univ \ fpsSubset p i₀ j).Nonempty) :
    Metric.fillDistance (p '' (fpsSubset p i₀ k : Set (Fin n))) (Set.range p) ≤
      pointSubsetDist p (fpsSubset p i₀ j) (fpsNextIndex p (fpsSubset p i₀ j) i₀) := by
  rw [Metric.fillDistance_le_iff ⟨p i₀, Set.mem_range_self i₀⟩ (Set.finite_range p).isBounded]
  rintro _ ⟨m, rfl⟩
  exact (Metric.infDist_le_infDist_of_subset
    (Set.image_mono (Finset.coe_subset.mpr (fpsSubset_mono p i₀ hjk)))
    ((Finset.coe_nonempty.mpr (fpsSubset_nonempty p i₀ hj)).image p)).trans
    (fpsNextIndex_spec p (fpsSubset_nonempty p i₀ hj) i₀ hrem m)

private lemma exists_first_fpsSubset_step {n : ℕ} (p : Fin n → E) (i₀ : Fin n)
    {k : ℕ} {a : Fin n} (ha : a ∈ fpsSubset p i₀ k) :
    ∃ j < k, a ∉ fpsSubset p i₀ j ∧ a ∈ fpsSubset p i₀ (j + 1) := by
  classical
  let T := (Finset.range k).filter fun j ↦ a ∈ fpsSubset p i₀ (j + 1)
  have hTne : T.Nonempty := by
    cases k with
    | zero => simp at ha
    | succ k' => exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k'), ha⟩⟩
  obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := T.exists_min_image id hTne
  have hj₁_lt : j₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem).1
  refine ⟨j₁, hj₁_lt, ?_, (Finset.mem_filter.mp hj₁_mem).2⟩
  cases h : j₁ with
  | zero => simp
  | succ m =>
      subst h; intro hm
      have hle : id (m + 1) ≤ id m := hj₁_min m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self m) hj₁_lt), hm⟩)
      change m + 1 ≤ m at hle; omega

private lemma fpsSubset_step_inv {n : ℕ} {p : Fin n → E} {i₀ : Fin n} {j : ℕ} {a : Fin n}
    (ha_not : a ∉ fpsSubset p i₀ j) (ha_in : a ∈ fpsSubset p i₀ (j + 1)) :
    (Finset.univ \ fpsSubset p i₀ j).Nonempty ∧
      a = fpsNextIndex p (fpsSubset p i₀ j) i₀ := by
  rw [fpsSubset_succ] at ha_in
  split_ifs at ha_in with hrem
  · exact ⟨hrem, (Finset.mem_insert.mp ha_in).resolve_right ha_not⟩
  · exact absurd ha_in ha_not

private lemma fillDistance_fpsSubset_le_dist_of_ne {n : ℕ} (p : Fin n → E) (i₀ : Fin n)
    {k : ℕ} {a b : Fin n} (ha : a ∈ fpsSubset p i₀ k) (hb : b ∈ fpsSubset p i₀ k)
    (hab : a ≠ b) :
    Metric.fillDistance (p '' (fpsSubset p i₀ k : Set (Fin n))) (Set.range p) ≤
      dist (p a) (p b) := by
  obtain ⟨j₁, hj₁_lt, ha_not, ha_in⟩ := exists_first_fpsSubset_step p i₀ ha
  obtain ⟨j₂, hj₂_lt, hb_not, hb_in⟩ := exists_first_fpsSubset_step p i₀ hb
  obtain ⟨hrem₁, ha_eq⟩ := fpsSubset_step_inv ha_not ha_in
  obtain ⟨hrem₂, hb_eq⟩ := fpsSubset_step_inv hb_not hb_in
  have hj_ne : j₁ ≠ j₂ := by rintro rfl; exact hab (ha_eq.trans hb_eq.symm)
  rcases lt_or_gt_of_ne hj_ne with hlt | hlt
  · have hinf := pointSubsetDist_fpsNextIndex_ge_fillDistance p i₀
      (Nat.succ_le_of_lt (Nat.zero_le j₁ |>.trans_lt hlt)) hj₂_lt.le hrem₂
    rw [← hb_eq, pointSubsetDist_def] at hinf
    exact hinf.trans ((Metric.infDist_le_dist_of_mem
      (Set.mem_image_of_mem p (fpsSubset_mono p i₀ hlt ha_in))).trans (by rw [dist_comm]))
  · have hinf := pointSubsetDist_fpsNextIndex_ge_fillDistance p i₀
      (Nat.succ_le_of_lt (Nat.zero_le j₂ |>.trans_lt hlt)) hj₁_lt.le hrem₁
    rw [← ha_eq, pointSubsetDist_def] at hinf
    exact hinf.trans (Metric.infDist_le_dist_of_mem
      (Set.mem_image_of_mem p (fpsSubset_mono p i₀ hlt hb_in)))

/-- **Gonzalez $2$-approximation optimality for indexed Farthest-Point Sampling**: for `k ≥ 1`
and nonempty finite `T` with `T.card ≤ k`, `fillDistance (p '' fpsSubset p i₀ k) (range p) ≤
2 * fillDistance T (range p)`. -/
theorem fillDistance_fpsSubset_le_two_mul {n : ℕ} (p : Fin n → E) (i₀ : Fin n)
    {T : Finset E} {k : ℕ} (hk : 1 ≤ k) (hTne : T.Nonempty) (hTk : T.card ≤ k) :
    Metric.fillDistance (p '' (fpsSubset p i₀ k : Set (Fin n))) (Set.range p) ≤
      2 * Metric.fillDistance (T : Set E) (Set.range p) := by
  have hrange_bd : Bornology.IsBounded (Set.range p) := (Set.finite_range p).isBounded
  by_cases hkn : n ≤ k
  · have heq : fpsSubset p i₀ k = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [fpsSubset_card_eq_min, min_eq_right hkn, Finset.card_univ, Fintype.card_fin])
    rw [show p '' (fpsSubset p i₀ k : Set (Fin n)) = Set.range p by
      rw [heq, Finset.coe_univ, Set.image_univ]]
    have hfd0 : Metric.fillDistance (Set.range p) (Set.range p) = 0 :=
      le_antisymm ((Metric.fillDistance_le_iff ⟨p i₀, Set.mem_range_self i₀⟩ hrange_bd).mpr
        fun y hy ↦ (Metric.infDist_zero_of_mem hy).le) (Metric.fillDistance_nonneg _ _)
    rw [hfd0]; exact mul_nonneg two_pos.le (Metric.fillDistance_nonneg _ _)
  · have hlt : k < n := Nat.lt_of_not_le hkn
    have hrem : (Finset.univ \ fpsSubset p i₀ k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        fpsSubset_card_eq_min, min_eq_left hlt.le, Finset.card_univ, Fintype.card_fin]; omega
    let idxNext := fpsNextIndex p (fpsSubset p i₀ k) i₀
    have hidx_not : idxNext ∉ fpsSubset p i₀ k :=
      (Finset.mem_sdiff.mp (fpsNextIndex_mem_sdiff p (fpsSubset p i₀ k) i₀ hrem)).2
    let Splus := insert idxNext (fpsSubset p i₀ k)
    have hSplus_card : Splus.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hidx_not, fpsSubset_card_eq_min, min_eq_left hlt.le]
    have hnearest : ∀ s : Splus, ∃ t : T, dist (p s.val) t.val =
        Metric.infDist (p s.val) (T : Set E) :=
      fun s ↦ let ⟨t, ht, hdt⟩ := Metric.exists_mem_dist_eq_infDist hTne (p s.val); ⟨⟨t, ht⟩, hdt⟩
    let assign : Splus → T := fun s ↦ (hnearest s).choose
    obtain ⟨s₁, s₂, hs_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt assign
      (by simp only [Fintype.card_coe, hSplus_card]; omega)
    have hs₁₂ : s₁.val ≠ s₂.val := fun h ↦ hs_ne (Subtype.ext h)
    let t := assign s₁
    have hd1 : dist (p s₁.val) t.val ≤ Metric.fillDistance (T : Set E) (Set.range p) := by
      have hspec : dist (p s₁.val) t.val = Metric.infDist (p s₁.val) (T : Set E) :=
        (hnearest s₁).choose_spec
      rw [hspec]; exact Metric.le_fillDistance_of_mem hrange_bd (Set.mem_range_self s₁.val)
    have hd2 : dist (p s₂.val) t.val ≤ Metric.fillDistance (T : Set E) (Set.range p) := by
      have hspec : dist (p s₂.val) (assign s₂).val = Metric.infDist (p s₂.val) (T : Set E) :=
        (hnearest s₂).choose_spec
      rw [← heq] at hspec
      have hspec' : dist (p s₂.val) t.val = Metric.infDist (p s₂.val) (T : Set E) := hspec
      rw [hspec']; exact Metric.le_fillDistance_of_mem hrange_bd (Set.mem_range_self s₂.val)
    have htri : dist (p s₁.val) (p s₂.val) ≤ 2 * Metric.fillDistance (T : Set E) (Set.range p) := by
      linarith [dist_triangle (p s₁.val) t.val (p s₂.val), dist_comm t.val (p s₂.val)]
    have hcov :
        Metric.fillDistance (p '' (fpsSubset p i₀ k : Set (Fin n))) (Set.range p) ≤
          dist (p s₁.val) (p s₂.val) := by
      have hfd :
          Metric.fillDistance (p '' (fpsSubset p i₀ k : Set (Fin n))) (Set.range p) ≤
            pointSubsetDist p (fpsSubset p i₀ k) idxNext :=
        pointSubsetDist_fpsNextIndex_ge_fillDistance p i₀ hk le_rfl hrem
      rw [pointSubsetDist_def] at hfd
      rcases Finset.mem_insert.mp s₁.property with h1 | h1 <;>
        rcases Finset.mem_insert.mp s₂.property with h2 | h2
      · exact absurd (h1.trans h2.symm) hs₁₂
      · rw [h1]; exact hfd.trans (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem p h2))
      · rw [h2]; exact hfd.trans ((Metric.infDist_le_dist_of_mem
          (Set.mem_image_of_mem p h1)).trans (by rw [dist_comm]))
      · exact fillDistance_fpsSubset_le_dist_of_ne p i₀ h1 h2 hs₁₂
    exact hcov.trans htri

/-- On an injective cloud `p : Fin n → E`, `(fpsSubset p i₀ k).image p` has cardinality
`min k n`. -/
theorem card_image_fpsSubset_eq_min [DecidableEq E] {n : ℕ} {p : Fin n → E}
    (hp : Function.Injective p) (i₀ : Fin n) (k : ℕ) :
    ((fpsSubset p i₀ k).image p).card = min k n := by
  rw [Finset.card_image_of_injective _ hp, fpsSubset_card_eq_min]

end IndexedFPS

end EuclideanGeometry
