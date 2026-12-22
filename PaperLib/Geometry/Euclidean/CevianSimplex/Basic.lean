module

public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Geometry.Euclidean.SignedDist
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Vertex Replacement and Barycentric Volume Scaling for Simplices

This module develops barycentric coordinates for `ℝ`-simplices, single-vertex replacement,
radial scaling from a vertex, and the corresponding volume scaling formulas in Euclidean spaces.

## Main definitions

* `PaperLib.Affine.Simplex.barycentricCoord`: the barycentric coordinates of a point with respect
  to an `n`-simplex, defaulting to `0` outside the affine span of the vertices.
* `PaperLib.Affine.Simplex.replaceVertex`: replacing a single vertex of an `n`-simplex (`n ≥ 1`)
  with a point outside the affine span of the opposite face.
* `PaperLib.Affine.Simplex.radialScaleFromVertex`: scaling an `n`-simplex (`n ≥ 1`) radially from
  a chosen vertex along the incident edges by nonzero factors.

## Main results

* `PaperLib.Affine.Simplex.barycentricCoord_def`,
  `PaperLib.Affine.Simplex.barycentricCoord_of_mem_affineSpan`,
  `PaperLib.Affine.Simplex.barycentricCoord_of_notMem_affineSpan`,
  `PaperLib.Affine.Simplex.sum_barycentricCoord_eq_one`,
  `PaperLib.Affine.Simplex.affineCombination_barycentricCoord`,
  `PaperLib.Affine.Simplex.barycentricCoord_affineCombination`,
  `PaperLib.Affine.Simplex.barycentricCoord_points`: fundamental identities for barycentric
  coordinates.
* `PaperLib.Affine.Simplex.barycentricCoord_mem_Ioo_of_mem_interior`,
  `PaperLib.Affine.Simplex.barycentricCoord_pos_of_mem_interior`,
  `PaperLib.Affine.Simplex.barycentricCoord_lt_one_of_mem_interior`,
  `PaperLib.Affine.Simplex.barycentricCoord_mem_Icc_of_mem_closedInterior`,
  `PaperLib.Affine.Simplex.barycentricCoord_nonneg_of_mem_closedInterior`,
  `PaperLib.Affine.Simplex.barycentricCoord_le_one_of_mem_closedInterior`: range bounds for
  barycentric coordinates on the open and closed interiors of a simplex.
* `PaperLib.Affine.Simplex.affineIndependent_update`,
  `PaperLib.Affine.Simplex.affineIndependent_radialScale`,
  `PaperLib.Affine.Simplex.replaceVertex_def`,
  `PaperLib.Affine.Simplex.replaceVertex_points_self`,
  `PaperLib.Affine.Simplex.replaceVertex_points_of_ne`,
  `PaperLib.Affine.Simplex.replaceVertex_faceOpposite`,
  `PaperLib.Affine.Simplex.notMem_affineSpan_faceOpposite_of_barycentric`,
  `PaperLib.Affine.Simplex.notMem_affineSpan_faceOpposite_lineMap`: structural properties of
  vertex replacement and radial scaling.
* `PaperLib.Affine.Simplex.volume_replaceVertex`,
  `PaperLib.Affine.Simplex.volume_replaceVertex_of_pos`,
  `PaperLib.Affine.Simplex.volume_replaceVertex_lineMap`: volume scaling under single-vertex
  replacement.
* `PaperLib.Affine.Simplex.radialScaleFromVertex_def`,
  `PaperLib.Affine.Simplex.radialScaleFromVertex_points_self`,
  `PaperLib.Affine.Simplex.radialScaleFromVertex_points_of_ne`,
  `PaperLib.Affine.Simplex.volume_radialScaleFromVertex`: radial scaling from a vertex and its
  volume product formula.

## References

* Marcel Berger, *Geometry I*, Springer-Verlag, Berlin, 1987,
  `doi:10.1007/978-3-540-93815-6`.
* Miroslav Fiedler, *Matrices and Graphs in Geometry*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9780511973611`.
* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* Steven Landy, *A Generalization of Ceva's Theorem to Higher Dimensions*, The American
  Mathematical Monthly 95 (1988), 936–939, `doi:10.1080/00029890.1988.11972122`.
* Zamina Guliyeva, Yagub Aliyev, *The Maximum of the Volume of a Part of a Cevian Simplex*,
  arXiv:2601.00876 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine
open Affine (Simplex)
open Affine.Simplex

namespace PaperLib.Affine.Simplex

section Affine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- The barycentric coordinates of a point `p` with respect to an `n`-simplex `s`.
If `p` lies in the affine span of the vertices of `s`, these are the unique weights summing to `1`
whose affine combination equals `p`; otherwise they default to `0`. -/
noncomputable def barycentricCoord {n : ℕ} (s : Simplex ℝ P n) (p : P) : Fin (n + 1) → ℝ := by
  classical
  exact if hp : p ∈ affineSpan ℝ (Set.range s.points) then
    Classical.choose (eq_affineCombination_of_mem_affineSpan_of_fintype hp)
  else 0

/-- Definitional unfolding of `PaperLib.Affine.Simplex.barycentricCoord`. -/
theorem barycentricCoord_def {n : ℕ} (s : Simplex ℝ P n) (p : P) :
    barycentricCoord s p = by
      classical
      exact if hp : p ∈ affineSpan ℝ (Set.range s.points) then
        Classical.choose (eq_affineCombination_of_mem_affineSpan_of_fintype hp)
      else 0 := by
  rfl

/-- On the affine span of the vertices of `s`, `barycentricCoord s p` evaluates to the chosen
weights witnessing membership in the affine span. -/
theorem barycentricCoord_of_mem_affineSpan {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    barycentricCoord s p =
      Classical.choose (eq_affineCombination_of_mem_affineSpan_of_fintype hp) := by
  classical
  exact dite_eq_left hp

/-- Outside the affine span of the vertices of `s`, `barycentricCoord s p` evaluates to `0`. -/
theorem barycentricCoord_of_notMem_affineSpan {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∉ affineSpan ℝ (Set.range s.points)) :
    barycentricCoord s p = 0 := by
  classical
  exact dite_eq_right hp

/-- The barycentric coordinates of any point in the affine span of `s` sum to `1`. -/
theorem sum_barycentricCoord_eq_one {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    ∑ i, barycentricCoord s p i = 1 := by
  rw [barycentricCoord_of_mem_affineSpan s hp]
  exact (Classical.choose_spec (eq_affineCombination_of_mem_affineSpan_of_fintype hp)).1

/-- Any point in the affine span of `s` equals the affine combination of the vertices of `s`
weighted by `barycentricCoord s p`. -/
theorem affineCombination_barycentricCoord {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) :
    Finset.univ.affineCombination ℝ s.points (barycentricCoord s p) = p := by
  rw [barycentricCoord_of_mem_affineSpan s hp]
  exact (Classical.choose_spec (eq_affineCombination_of_mem_affineSpan_of_fintype hp)).2.symm

/-- The barycentric coordinates of an affine combination of the vertices of `s` with weights
summing to `1` recover those weights. -/
@[simp, grind =]
theorem barycentricCoord_affineCombination {n : ℕ} (s : Simplex ℝ P n)
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    barycentricCoord s (Finset.univ.affineCombination ℝ s.points w) = w := by
  have hp : Finset.univ.affineCombination ℝ s.points w ∈ affineSpan ℝ (Set.range s.points) :=
    affineCombination_mem_affineSpan hw s.points
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).1
    s.independent _ _ (sum_barycentricCoord_eq_one s hp) hw
    (affineCombination_barycentricCoord s hp)

/-- The barycentric coordinates of the `i`-th vertex of `s` are the `i`-th standard basis
weights `Pi.single i 1`. -/
@[simp, grind =]
theorem barycentricCoord_points {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1)) :
    barycentricCoord s (s.points i) = Pi.single i 1 := by
  have h : Finset.univ.affineCombination ℝ s.points (Pi.single i (1 : ℝ)) = s.points i :=
    Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i)
  rw [← h]
  exact barycentricCoord_affineCombination s (Fintype.sum_pi_single' i 1)

/-- Every barycentric coordinate of a point in the open interior of `s` lies in `(0, 1)`. -/
theorem barycentricCoord_mem_Ioo_of_mem_interior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.interior) (i : Fin (n + 1)) :
    barycentricCoord s p i ∈ Set.Ioo 0 1 := by
  have hp_span : p ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hp)
  rw [← affineCombination_barycentricCoord s hp_span,
    s.affineCombination_mem_interior_iff (sum_barycentricCoord_eq_one s hp_span)] at hp
  exact hp i

/-- Every barycentric coordinate of a point in the open interior of `s` is strictly positive. -/
theorem barycentricCoord_pos_of_mem_interior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.interior) (i : Fin (n + 1)) :
    0 < barycentricCoord s p i :=
  (barycentricCoord_mem_Ioo_of_mem_interior s hp i).1

/-- Every barycentric coordinate of a point in the open interior of `s` is strictly less than
`1`. -/
theorem barycentricCoord_lt_one_of_mem_interior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.interior) (i : Fin (n + 1)) :
    barycentricCoord s p i < 1 :=
  (barycentricCoord_mem_Ioo_of_mem_interior s hp i).2

/-- Every barycentric coordinate of a point in the closed interior of `s` lies in `[0, 1]`. -/
theorem barycentricCoord_mem_Icc_of_mem_closedInterior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.closedInterior) (i : Fin (n + 1)) :
    barycentricCoord s p i ∈ Set.Icc 0 1 := by
  have hp_span : p ∈ affineSpan ℝ (Set.range s.points) := s.closedInterior_subset_affineSpan hp
  rw [← affineCombination_barycentricCoord s hp_span,
    s.affineCombination_mem_closedInterior_iff (sum_barycentricCoord_eq_one s hp_span)] at hp
  exact hp i

/-- Every barycentric coordinate of a point in the closed interior of `s` is nonnegative. -/
theorem barycentricCoord_nonneg_of_mem_closedInterior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.closedInterior) (i : Fin (n + 1)) :
    0 ≤ barycentricCoord s p i :=
  (barycentricCoord_mem_Icc_of_mem_closedInterior s hp i).1

/-- Every barycentric coordinate of a point in the closed interior of `s` is at most `1`. -/
theorem barycentricCoord_le_one_of_mem_closedInterior {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ s.closedInterior) (i : Fin (n + 1)) :
    barycentricCoord s p i ≤ 1 :=
  (barycentricCoord_mem_Icc_of_mem_closedInterior s hp i).2

/-- Updating the `i`-th vertex of an `n`-simplex `s` (`n ≥ 1`) with a point `p` outside the
affine span of the opposite face preserves affine independence. -/
theorem affineIndependent_update {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) {p : P}
    (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    AffineIndependent ℝ (Function.update s.points i p) := by
  rw [range_faceOpposite_points, Set.compl_singleton_eq] at hp
  exact s.independent.affineIndependent_update_of_notMem_affineSpan hp

/-- Replace the `i`-th vertex of an `n`-simplex `s` (`n ≥ 1`) with a point `p` not lying in
the affine span of the opposite face. -/
def replaceVertex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) (p : P)
    (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points)) : Simplex ℝ P n :=
  ⟨Function.update s.points i p, affineIndependent_update s i hp⟩

/-- Definitional unfolding of `PaperLib.Affine.Simplex.replaceVertex`. -/
theorem replaceVertex_def {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1)) (p : P)
    (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    replaceVertex s i p hp = ⟨Function.update s.points i p, affineIndependent_update s i hp⟩ := by
  rfl

/-- Evaluating `replaceVertex` at the replaced vertex index `i` yields `p`. -/
@[simp, grind =]
theorem replaceVertex_points_self {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    (replaceVertex s i p hp).points i = p := by
  exact Function.update_self i p s.points

/-- Evaluating `replaceVertex` at any index `j ≠ i` yields `s.points j`. -/
@[simp, grind =]
theorem replaceVertex_points_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    {j : Fin (n + 1)} (hji : j ≠ i) :
    (replaceVertex s i p hp).points j = s.points j := by
  exact Function.update_of_ne hji p s.points

/-- Replacing vertex `i` preserves the opposite face `faceOpposite i`. -/
@[simp]
theorem replaceVertex_faceOpposite {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    (replaceVertex s i p hp).faceOpposite i = s.faceOpposite i := by
  ext j
  simp only [faceOpposite_point_eq_point_succAbove]
  exact replaceVertex_points_of_ne s i p hp (Fin.succAbove_ne i _)

/-- A point in the affine span of `s` whose `i`-th barycentric coordinate is nonzero does not
lie in the affine span of the `i`-th opposite face. -/
theorem notMem_affineSpan_faceOpposite_of_barycentric {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) {p : P} (hp : p ∈ affineSpan ℝ (Set.range s.points))
    (hi : barycentricCoord s p i ≠ 0) :
    p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
  rw [← affineCombination_barycentricCoord s hp,
    s.affineCombination_mem_affineSpan_faceOpposite_iff (sum_barycentricCoord_eq_one s hp)]
  exact hi

/-- For `j ≠ i` and `c ≠ 0`, `AffineMap.lineMap (s.points j) (s.points i) c` does not lie in
the affine span of `s.faceOpposite i`. -/
theorem notMem_affineSpan_faceOpposite_lineMap {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {i j : Fin (n + 1)} (hji : j ≠ i) {c : ℝ} (hc : c ≠ 0) :
    AffineMap.lineMap (s.points j) (s.points i) c ∉
      affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
  have hw : ∑ t, Finset.affineCombinationLineMapWeights j i c t = 1 :=
    Finset.univ.sum_affineCombinationLineMapWeights (Finset.mem_univ j) (Finset.mem_univ i) c
  have hcomb :
      Finset.univ.affineCombination ℝ s.points (Finset.affineCombinationLineMapWeights j i c) =
        AffineMap.lineMap (s.points j) (s.points i) c :=
    Finset.univ.affineCombination_affineCombinationLineMapWeights
      s.points (Finset.mem_univ j) (Finset.mem_univ i) c
  rw [← hcomb, s.affineCombination_mem_affineSpan_faceOpposite_iff hw,
    Finset.affineCombinationLineMapWeights_apply_right hji c]
  exact hc

/-- Scaling the vertices of an `n`-simplex radially from vertex `i` by nonzero edge factors
preserves affine independence. -/
theorem affineIndependent_radialScale {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0) :
    AffineIndependent ℝ (fun j ↦
      if j = i then s.points i else AffineMap.lineMap (s.points i) (s.points j) (c j)) := by
  classical
  let w : Fin (n + 1) → Units ℝ := fun j ↦
    if hj : j = i then 1 else Units.mk0 (c j) (hc j hj)
  have hfun :
      (fun j ↦ if j = i then s.points i else AffineMap.lineMap (s.points i) (s.points j) (c j)) =
        fun j ↦ AffineMap.lineMap (s.points i) (s.points j) (w j : ℝ) := by
    ext j
    split_ifs with hj
    · subst hj
      simp [w]
    · simp [w, hj]
  rw [hfun]
  exact s.independent.units_lineMap i w

/-- Scale an `n`-simplex `s` radially from vertex `i`, fixing `s.points i` and mapping
each `j ≠ i` to `AffineMap.lineMap (s.points i) (s.points j) (c j)`. -/
def radialScaleFromVertex {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0) : Simplex ℝ P n :=
  ⟨fun j ↦ if j = i then s.points i else AffineMap.lineMap (s.points i) (s.points j) (c j),
    affineIndependent_radialScale s i c hc⟩

/-- Definitional unfolding of `PaperLib.Affine.Simplex.radialScaleFromVertex`. -/
theorem radialScaleFromVertex_def {n : ℕ} (s : Simplex ℝ P n) (i : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0) :
    radialScaleFromVertex s i c hc =
      ⟨fun j ↦ if j = i then s.points i else AffineMap.lineMap (s.points i) (s.points j) (c j),
        affineIndependent_radialScale s i c hc⟩ := by
  rw [radialScaleFromVertex]

/-- Evaluating `radialScaleFromVertex` at the anchor vertex `i` returns `s.points i`. -/
@[simp, grind =]
theorem radialScaleFromVertex_points_self {n : ℕ} (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0) :
    (radialScaleFromVertex s i c hc).points i = s.points i := by
  simp [radialScaleFromVertex]

/-- Evaluating `radialScaleFromVertex` at any index `j ≠ i` returns
`AffineMap.lineMap (s.points i) (s.points j) (c j)`. -/
@[simp, grind =]
theorem radialScaleFromVertex_points_of_ne {n : ℕ} (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0)
    {j : Fin (n + 1)} (hji : j ≠ i) :
    (radialScaleFromVertex s i c hc).points j =
      AffineMap.lineMap (s.points i) (s.points j) (c j) := by
  simp [radialScaleFromVertex, hji]

end Affine

section Volume

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Replacing vertex `i` of an `n`-simplex `s` (`n ≥ 1`) with a point `p` in the affine span
of `s` multiplies the volume by `|barycentricCoord s p i|`. -/
theorem volume_replaceVertex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hp_span : p ∈ affineSpan ℝ (Set.range s.points)) :
    (replaceVertex s i p hp).volume = |barycentricCoord s p i| * s.volume := by
  let s' := replaceVertex s i p hp
  have hs'face : s'.faceOpposite i = s.faceOpposite i := replaceVertex_faceOpposite s i p hp
  have h_height : s'.height i = |barycentricCoord s p i| * s.height i := by
    rw [height, altitudeFoot]
    have hpt : s'.points i = p := replaceVertex_points_self s i p hp
    have hproj :
        ((s'.faceOpposite i).orthogonalProjectionSpan p : P) =
          (s.faceOpposite i).orthogonalProjectionSpan p :=
      orthogonalProjectionSpan_congr (by rw [hs'face]) rfl
    rw [hpt, hproj, ← s.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i hp_span]
    have hsd : s.signedInfDist i p = barycentricCoord s p i * s.height i := by
      have hcomb := s.signedInfDist_affineCombination i (sum_barycentricCoord_eq_one s hp_span)
      rw [affineCombination_barycentricCoord s hp_span] at hcomb
      simpa [height, altitudeFoot, dist_eq_norm_vsub V] using hcomb
    rw [hsd, abs_mul, abs_of_pos (s.height_pos i)]
  calc
    s'.volume
      = (↑n)⁻¹ * s'.height i * (s'.faceOpposite i).volume := volume_eq s' i
    _ = (↑n)⁻¹ * (|barycentricCoord s p i| * s.height i) * (s.faceOpposite i).volume := by
        rw [h_height, hs'face]
    _ = |barycentricCoord s p i| * ((↑n)⁻¹ * s.height i * (s.faceOpposite i).volume) := by
        ring
    _ = |barycentricCoord s p i| * s.volume := by
        rw [← volume_eq s i]

/-- Replacing vertex `i` of an `n`-simplex `s` (`n ≥ 1`) with a point `p` in the affine span
of `s` whose `i`-th barycentric coordinate is positive multiplies the volume by
`barycentricCoord s p i`. -/
theorem volume_replaceVertex_of_pos {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (i : Fin (n + 1))
    (p : P) (hp : p ∉ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hp_span : p ∈ affineSpan ℝ (Set.range s.points))
    (hpos : 0 < barycentricCoord s p i) :
    (replaceVertex s i p hp).volume = barycentricCoord s p i * s.volume := by
  rw [volume_replaceVertex s i p hp hp_span, abs_of_pos hpos]

/-- Replacing vertex `i` of an `n`-simplex `s` (`n ≥ 1`) with
`AffineMap.lineMap (s.points j) (s.points i) c` for `j ≠ i` and `c ≠ 0` multiplies the volume by
`|c|`. -/
theorem volume_replaceVertex_lineMap {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {i j : Fin (n + 1)} (hji : j ≠ i) {c : ℝ} (hc : c ≠ 0)
    (hp : AffineMap.lineMap (s.points j) (s.points i) c ∉
      affineSpan ℝ (Set.range (s.faceOpposite i).points) :=
      notMem_affineSpan_faceOpposite_lineMap s hji hc) :
    (replaceVertex s i (AffineMap.lineMap (s.points j) (s.points i) c) hp).volume =
      |c| * s.volume := by
  have hw : ∑ t, Finset.affineCombinationLineMapWeights j i c t = 1 :=
    Finset.univ.sum_affineCombinationLineMapWeights (Finset.mem_univ j) (Finset.mem_univ i) c
  have hcomb :
      Finset.univ.affineCombination ℝ s.points (Finset.affineCombinationLineMapWeights j i c) =
        AffineMap.lineMap (s.points j) (s.points i) c :=
    Finset.univ.affineCombination_affineCombinationLineMapWeights
      s.points (Finset.mem_univ j) (Finset.mem_univ i) c
  have hp_span :
      AffineMap.lineMap (s.points j) (s.points i) c ∈ affineSpan ℝ (Set.range s.points) := by
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw s.points
  have hcoord :
      barycentricCoord s (AffineMap.lineMap (s.points j) (s.points i) c) i = c := by
    rw [← hcomb, barycentricCoord_affineCombination s hw,
      Finset.affineCombinationLineMapWeights_apply_right hji c]
  rw [volume_replaceVertex s i _ hp hp_span, hcoord]

/-- Scaling an `n`-simplex `s` (`n ≥ 1`) radially from vertex `i` by nonzero edge factors `c j`
(`j ≠ i`) multiplies the volume by `∏ j ∈ Finset.univ.erase i, |c j|`. -/
theorem volume_radialScaleFromVertex {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (c : Fin (n + 1) → ℝ) (hc : ∀ j ≠ i, c j ≠ 0) :
    (radialScaleFromVertex s i c hc).volume =
      (∏ j ∈ Finset.univ.erase i, |c j|) * s.volume := by
  classical
  have h_subset :
      ∀ (F : Finset (Fin (n + 1))), i ∉ F →
        ∀ (cF : Fin (n + 1) → ℝ) (hcF : ∀ j ≠ i, cF j ≠ 0),
          (∀ j ∈ F, cF j = c j) → (∀ j ∉ F, j ≠ i → cF j = 1) →
            (radialScaleFromVertex s i cF hcF).volume = (∏ j ∈ F, |c j|) * s.volume := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ c0 hc0 _ hnot
      have h_eq : radialScaleFromVertex s i c0 hc0 = s := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj, hnot j (Finset.notMem_empty j) hj]
      simp [h_eq]
    | insert a F haF ih =>
      intro haIF c1 hc1 hmem1 hnot1
      have hai : a ≠ i := fun h ↦ haIF (h ▸ Finset.mem_insert_self a F)
      have hiF : i ∉ F := fun h ↦ haIF (Finset.mem_insert_of_mem h)
      let c0 : Fin (n + 1) → ℝ := fun j ↦ if j ∈ F then c j else 1
      have hc0 : ∀ j ≠ i, c0 j ≠ 0 := by
        intro j hji
        by_cases hj : j ∈ F
        · simp [c0, hj, hc j hji]
        · simp [c0, hj]
      have hmem0 : ∀ j ∈ F, c0 j = c j := fun j hj ↦ by simp [c0, hj]
      have hnot0 : ∀ j ∉ F, j ≠ i → c0 j = 1 := fun j hj _ ↦ by simp [c0, hj]
      have ih0 := ih hiF c0 hc0 hmem0 hnot0
      let s0 := radialScaleFromVertex s i c0 hc0
      have hs0i : s0.points i = s.points i := radialScaleFromVertex_points_self s i c0 hc0
      have hs0a : s0.points a = s.points a := by
        rw [radialScaleFromVertex_points_of_ne s i c0 hc0 hai, hnot0 a haF hai]
        simp
      have hca : c1 a = c a := hmem1 a (Finset.mem_insert_self a F)
      have h_rep :
          radialScaleFromVertex s i c1 hc1 =
            replaceVertex s0 a (AffineMap.lineMap (s0.points i) (s0.points a) (c a))
              (notMem_affineSpan_faceOpposite_lineMap s0 hai.symm (hc a hai)) := by
        ext k
        by_cases hka : k = a
        · subst hka
          rw [radialScaleFromVertex_points_of_ne s i c1 hc1 hai, hca,
            replaceVertex_points_self, hs0i, hs0a]
        · rw [replaceVertex_points_of_ne s0 a _ _ hka]
          by_cases hki : k = i
          · subst hki
            rw [radialScaleFromVertex_points_self, hs0i]
          · have hkF : k ∈ insert a F ↔ k ∈ F := by simp [hka]
            have hck : c1 k = c0 k := by
              by_cases hk : k ∈ F
              · rw [hmem1 k (hkF.mpr hk), hmem0 k hk]
              · rw [hnot1 k (hkF.not.mpr hk) hki, hnot0 k hk hki]
            rw [radialScaleFromVertex_points_of_ne s i c1 hc1 hki,
              radialScaleFromVertex_points_of_ne s i c0 hc0 hki, hck]
      rw [h_rep, volume_replaceVertex_lineMap s0 hai.symm (hc a hai), ih0,
        Finset.prod_insert haF, mul_assoc]
  exact h_subset (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ) c hc
    (fun j _ ↦ rfl)
    (fun j hj hji ↦ False.elim (hj (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)))

end Volume

end PaperLib.Affine.Simplex
