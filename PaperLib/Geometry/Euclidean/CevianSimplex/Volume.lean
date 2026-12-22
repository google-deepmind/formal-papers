module

public import PaperLib.Geometry.Euclidean.CevianSimplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Cevian Simplices and Cevian Sub-Simplex Volumes

This module defines cevian points, cevian sub-simplices, and the cevian simplex of an interior
point `M` of an `n`-simplex `s`, establishes the collinearity and segment-division ratio
identities for cevian points, and proves the exact closed-form volume formulas for all cevian
sub-simplices and the full cevian simplex.

## Main definitions

* `PaperLib.Affine.Simplex.cevianPoint`: the `i`-th cevian point of `M` with respect to an
  `n`-simplex `s`, lying in the affine span of the opposite face.
* `PaperLib.Affine.Simplex.insertZeroPerm`: the permutation of `Fin (n + 1)` mapping `0 ↦ i` and
  `j.succ ↦ i.succAbove j`.
* `PaperLib.Affine.Simplex.cevianSubSimplex`: the `i`-th cevian sub-simplex `(M, N_0, ...,
  N_{i-1}, N_{i+1}, ..., N_n)` (`n ≥ 1`), constructed via `replaceVertex`,
  `radialScaleFromVertex`, and `reindex`.
* `PaperLib.Affine.Simplex.cevianSimplex`: the cevian simplex `(N_0, ..., N_n)` (`n ≥ 2`).
* `PaperLib.Affine.Simplex.standardOrthogonalTetrahedron`,
  `PaperLib.Affine.Simplex.standardTetrahedronCentroid`: concrete `3`-simplex witness in
  `EuclideanSpace ℝ (Fin 3)` and its centroid.

## Main results

* `PaperLib.Affine.Simplex.sum_cevianWeights_eq_one`,
  `PaperLib.Affine.Simplex.barycentricCoord_cevianPoint`,
  `PaperLib.Affine.Simplex.cevianPoint_mem_affineSpan_faceOpposite`,
  `PaperLib.Affine.Simplex.lineMap_cevianPoint_self`,
  `PaperLib.Affine.Simplex.cevianPoint_eq_lineMap`,
  `PaperLib.Affine.Simplex.collinear_point_self_cevianPoint`,
  `PaperLib.Affine.Simplex.cevianPoint_unique`,
  `PaperLib.Affine.Simplex.dist_cevianPoint_div_dist_point`,
  `PaperLib.Affine.Simplex.barycentricCoord_eq_dist_div_add`: collinearity, uniqueness, and
  distance ratios of cevian points.
* `PaperLib.Affine.Simplex.cevianSubSimplex_points_zero`,
  `PaperLib.Affine.Simplex.cevianSubSimplex_points_succ`,
  `PaperLib.Affine.Simplex.volume_cevianSubSimplex`: vertex evaluations and volume formula for
  cevian sub-simplices.
* `PaperLib.Affine.Simplex.affineIndependent_cevianPoint`,
  `PaperLib.Affine.Simplex.cevianSimplex_points`,
  `PaperLib.Affine.Simplex.mem_interior_cevianSimplex`,
  `PaperLib.Affine.Simplex.barycentricCoord_cevianSimplex`,
  `PaperLib.Affine.Simplex.volume_cevianSimplex`,
  `PaperLib.Affine.Simplex.sum_volume_cevianSubSimplex`: affine independence, interior
  barycentric coordinates, volume formula, and volume partition identity for the cevian simplex.
* `PaperLib.Affine.Simplex.volume_standardOrthogonalTetrahedron`,
  `PaperLib.Affine.Simplex.volume_cevianSimplex_standardTetrahedronCentroid`: exact volume
  verification on the standard orthogonal tetrahedron.

## References

* Marcel Berger, *Geometry I*, Springer-Verlag, Berlin, 1987,
  `doi:10.1007/978-3-540-93815-6`.
* Miroslav Fiedler, *Matrices and Graphs in Geometry*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9780511973611`.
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

/-- The `i`-th cevian point of `M` with respect to an `n`-simplex `s`, defined as the affine
combination of the vertices of `s` with weight `0` at index `i` and normalized barycentric
weights `barycentricCoord s M j / (1 - barycentricCoord s M i)` at all indices `j ≠ i`. -/
noncomputable def cevianPoint {n : ℕ} (s : Simplex ℝ P n) (M : P) (i : Fin (n + 1)) : P :=
  Finset.univ.affineCombination ℝ s.points
    (fun j ↦ if j = i then 0 else barycentricCoord s M j / (1 - barycentricCoord s M i))

/-- Definitional unfolding of `PaperLib.Affine.Simplex.cevianPoint`. -/
theorem cevianPoint_def {n : ℕ} (s : Simplex ℝ P n) (M : P) (i : Fin (n + 1)) :
    cevianPoint s M i = Finset.univ.affineCombination ℝ s.points
      (fun j ↦ if j = i then 0 else barycentricCoord s M j / (1 - barycentricCoord s M i)) := by
  rfl

/-- For `M` in the open interior of an `n`-simplex `s`, the cevian weights relative to vertex `i`
sum to `1`. -/
theorem sum_cevianWeights_eq_one {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
      (if j = i then (0 : ℝ)
        else barycentricCoord s M j / (1 - barycentricCoord s M i)) = 1 := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hsum : ∑ j : Fin (n + 1), barycentricCoord s M j = 1 :=
    sum_barycentricCoord_eq_one s hM_span
  have hlt : barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM i
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have herase :
      ∑ j ∈ Finset.univ.erase i, barycentricCoord s M j = 1 - barycentricCoord s M i := by
    have hadd := Finset.add_sum_erase Finset.univ (barycentricCoord s M) (Finset.mem_univ i)
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  have hcongr :
      ∑ j ∈ Finset.univ.erase i,
        (if j = i then (0 : ℝ) else barycentricCoord s M j / (1 - barycentricCoord s M i)) =
      ∑ j ∈ Finset.univ.erase i, barycentricCoord s M j / (1 - barycentricCoord s M i) :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hcongr, ← Finset.sum_div, herase, div_self hne]

/-- The barycentric coordinates of the `i`-th cevian point `cevianPoint s M i` equal `0` at index
`i` and `barycentricCoord s M j / (1 - barycentricCoord s M i)` at all indices `j ≠ i`. -/
@[simp, grind =]
theorem barycentricCoord_cevianPoint {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    barycentricCoord s (cevianPoint s M i) =
      fun j ↦ if j = i then 0 else barycentricCoord s M j / (1 - barycentricCoord s M i) := by
  rw [cevianPoint_def s M i]
  exact barycentricCoord_affineCombination s (sum_cevianWeights_eq_one s hM i)

/-- The `i`-th cevian point of an interior point `M` lies in the affine span of the opposite face
`s.faceOpposite i`. -/
theorem cevianPoint_mem_affineSpan_faceOpposite {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    cevianPoint s M i ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
  rw [cevianPoint_def s M i,
    s.affineCombination_mem_affineSpan_faceOpposite_iff (sum_cevianWeights_eq_one s hM i)]
  simp

/-- The interior point `M` is the affine combination of the `i`-th cevian point and vertex `i`
with weight `barycentricCoord s M i` on vertex `i`. -/
theorem lineMap_cevianPoint_self {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    AffineMap.lineMap (cevianPoint s M i) (s.points i) (barycentricCoord s M i) = M := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hne : 1 - barycentricCoord s M i ≠ 0 :=
    sub_ne_zero.mpr (barycentricCoord_lt_one_of_mem_interior s hM i).ne'
  rw [cevianPoint_def s M i,
    ← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
    Finset.lineMap_affineCombination]
  conv_rhs => rw [← affineCombination_barycentricCoord s hM_span]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp [AffineMap.lineMap_apply_module]
  · simp [AffineMap.lineMap_apply_module, hj, mul_div_cancel₀ _ hne]

/-- Expressing the `i`-th cevian point `cevianPoint s M i` as a radial scaling of vertex `i`
centered at `M`. -/
theorem cevianPoint_eq_lineMap {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    cevianPoint s M i =
      AffineMap.lineMap M (s.points i)
        (-(barycentricCoord s M i / (1 - barycentricCoord s M i))) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hne : 1 - barycentricCoord s M i ≠ 0 :=
    sub_ne_zero.mpr (barycentricCoord_lt_one_of_mem_interior s hM i).ne'
  have hline :
      AffineMap.lineMap M (s.points i)
        (-(barycentricCoord s M i / (1 - barycentricCoord s M i))) =
        Finset.univ.affineCombination ℝ s.points
          (AffineMap.lineMap (barycentricCoord s M) (Pi.single i (1 : ℝ))
            (-(barycentricCoord s M i / (1 - barycentricCoord s M i)))) := by
    nth_rw 1 [← affineCombination_barycentricCoord s hM_span]
    rw [← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
      Finset.lineMap_affineCombination]
  rw [cevianPoint_def s M i, hline]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceIte, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    field_simp [hne]
    ring
  · simp only [hj, ↓reduceIte, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero, add_zero]
    field_simp [hne]
    ring

/-- Vertex `i`, the interior point `M`, and the `i`-th cevian point `cevianPoint s M i` are
collinear. -/
theorem collinear_point_self_cevianPoint {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    Collinear ℝ ({s.points i, M, cevianPoint s M i} : Set P) := by
  have hmem : cevianPoint s M i ∈ line[ℝ, M, s.points i] := by
    rw [cevianPoint_eq_lineMap s hM i]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hcol : Collinear ℝ ({cevianPoint s M i, M, s.points i} : Set P) :=
    collinear_insert_of_mem_affineSpan_pair hmem
  exact hcol.subset (by grind)

/-- The `i`-th cevian point `cevianPoint s M i` is the unique point in the affine span of the
opposite face `s.faceOpposite i` that is collinear with `s.points i` and `M`. -/
theorem cevianPoint_unique {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) {N : P}
    (hN_face : N ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hN_col : Collinear ℝ ({s.points i, M, N} : Set P)) :
    N = cevianPoint s M i := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hlt : barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM i
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hne_pt : s.points i ≠ M := by
    rintro h
    rw [← h, barycentricCoord_points s i, Pi.single_eq_same] at hlt
    exact lt_irrefl 1 hlt
  have hN_line : N ∈ line[ℝ, s.points i, M] :=
    hN_col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne_pt
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hN_line
  set w : Fin (n + 1) → ℝ :=
    AffineMap.lineMap (Pi.single i (1 : ℝ)) (barycentricCoord s M) t
  have hline_comb :
      AffineMap.lineMap (s.points i) M t = Finset.univ.affineCombination ℝ s.points w := by
    nth_rw 1 [← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
      ← affineCombination_barycentricCoord s hM_span, Finset.lineMap_affineCombination]
  have hw_sum : ∑ j : Fin (n + 1), w j = 1 := by
    simp only [w, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single' i (1 : ℝ) Finset.univ,
      Finset.mem_univ, ↓reduceIte, sum_barycentricCoord_eq_one s hM_span]
    ring
  rw [hline_comb, s.affineCombination_mem_affineSpan_faceOpposite_iff hw_sum] at hN_face
  have ht : t = 1 / (1 - barycentricCoord s M i) := by
    have hwi : (1 - t) * 1 + t * barycentricCoord s M i = 0 := by
      simpa [w, AffineMap.lineMap_apply_module] using hN_face
    have hmul : t * (1 - barycentricCoord s M i) = 1 := by linarith
    exact eq_div_of_mul_eq hne hmul
  rw [hline_comb, cevianPoint_def s M i]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simpa [ite_eq_left rfl] using hN_face
  · simp only [w, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero, zero_add, ht, ite_eq_right hj]
    ring

/-- Permutation of `Fin (n + 1)` mapping `0` to `i` and `j.succ` to `i.succAbove j`. -/
def insertZeroPerm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' i).symm

/-- Definitional unfolding of `PaperLib.Affine.Simplex.insertZeroPerm`. -/
theorem insertZeroPerm_def {n : ℕ} (i : Fin (n + 1)) :
    insertZeroPerm i = (finSuccEquiv' 0).trans (finSuccEquiv' i).symm := by
  rfl

/-- `insertZeroPerm i` maps `0` to `i`. -/
@[simp]
theorem insertZeroPerm_zero {n : ℕ} (i : Fin (n + 1)) : insertZeroPerm i 0 = i := by
  simp [insertZeroPerm]

/-- `insertZeroPerm i` maps `j.succ` to `i.succAbove j`. -/
@[simp]
theorem insertZeroPerm_succ {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    insertZeroPerm i j.succ = i.succAbove j := by
  simp [insertZeroPerm, finSuccEquiv'_above (Fin.zero_le _)]

/-- The `i`-th cevian sub-simplex of an interior point `M` with respect to an `n`-simplex `s`
(`n ≥ 1`), obtained by replacing vertex `i` with `M`, radially scaling from `M` by
`-(barycentricCoord s M j / (1 - barycentricCoord s M j))`, and reindexing so vertex `0` is `M`
and vertex `j.succ` is `cevianPoint s M (i.succAbove j)`. -/
noncomputable def cevianSubSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) : Simplex ℝ P n :=
  let s1 := replaceVertex s i M
    (notMem_affineSpan_faceOpposite_of_barycentric s i
      (s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM))
      (barycentricCoord_pos_of_mem_interior s hM i).ne')
  let s2 := radialScaleFromVertex s1 i
    (fun j ↦ -(barycentricCoord s M j / (1 - barycentricCoord s M j)))
    (fun j _ ↦ neg_ne_zero.mpr (div_pos
      (barycentricCoord_pos_of_mem_interior s hM j)
      (sub_pos.mpr (barycentricCoord_lt_one_of_mem_interior s hM j))).ne')
  s2.reindex (insertZeroPerm i).symm

/-- Definitional unfolding of `PaperLib.Affine.Simplex.cevianSubSimplex`. -/
theorem cevianSubSimplex_def {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    cevianSubSimplex s hM i =
      (radialScaleFromVertex (replaceVertex s i M
        (notMem_affineSpan_faceOpposite_of_barycentric s i
          (s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM))
          (barycentricCoord_pos_of_mem_interior s hM i).ne')) i
        (fun j ↦ -(barycentricCoord s M j / (1 - barycentricCoord s M j)))
        (fun j _ ↦ neg_ne_zero.mpr (div_pos
          (barycentricCoord_pos_of_mem_interior s hM j)
          (sub_pos.mpr (barycentricCoord_lt_one_of_mem_interior s hM j))).ne')).reindex
        (insertZeroPerm i).symm := by
  rfl

/-- The `0`-th vertex of `cevianSubSimplex s hM i` is `M`. -/
@[simp, grind =]
theorem cevianSubSimplex_points_zero {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    (cevianSubSimplex s hM i).points 0 = M := by
  rw [cevianSubSimplex_def s hM i, reindex_points, Function.comp_apply, Equiv.symm_symm,
    insertZeroPerm_zero, radialScaleFromVertex_points_self, replaceVertex_points_self]

/-- For each `j : Fin n`, the `j.succ`-th vertex of `cevianSubSimplex s hM i` is
`cevianPoint s M (i.succAbove j)`. -/
@[simp, grind =]
theorem cevianSubSimplex_points_succ {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) (j : Fin n) :
    (cevianSubSimplex s hM i).points j.succ = cevianPoint s M (i.succAbove j) := by
  have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
  rw [cevianSubSimplex_def s hM i, reindex_points, Function.comp_apply, Equiv.symm_symm,
    insertZeroPerm_succ, radialScaleFromVertex_points_of_ne _ _ _ _ hne,
    replaceVertex_points_self, replaceVertex_points_of_ne _ _ _ _ hne,
    ← cevianPoint_eq_lineMap s hM (i.succAbove j)]

section AtLeastTwo

variable {n : ℕ} [Nat.AtLeastTwo n]

/-- When `n ≥ 2` and `M` lies in the open interior of an `n`-simplex `s`, the `n + 1` cevian
points `cevianPoint s M i` (`i : Fin (n + 1)`) are affinely independent. -/
theorem affineIndependent_cevianPoint (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior) :
    AffineIndependent ℝ (fun i ↦ cevianPoint s M i) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hpos : ∀ i, 0 < barycentricCoord s M i := barycentricCoord_pos_of_mem_interior s hM
  have hlt : ∀ i, barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM
  have hne : ∀ i, 1 - barycentricCoord s M i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hlt i).ne'
  rw [affineIndependent_iff_of_fintype ℝ]
  intro w hw0 hwV
  rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
      w (fun i ↦ cevianPoint s M i) hw0 M,
    Finset.weightedVSubOfPoint_apply] at hwV
  set C : ℝ := ∑ i : Fin (n + 1), w i / (1 - barycentricCoord s M i)
  let u : Fin (n + 1) → ℝ :=
    fun i ↦ C * barycentricCoord s M i + w i - w i / (1 - barycentricCoord s M i)
  have hu0 : ∑ i : Fin (n + 1), u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_barycentricCoord_eq_one s hM_span, hw0]
    change C * 1 + 0 - C = 0
    ring
  have hM_vsub :
      ∑ i : Fin (n + 1), barycentricCoord s M i • (s.points i -ᵥ M) = (0 : V) := by
    have hcomb := affineCombination_barycentricCoord s hM_span
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      (barycentricCoord s M) s.points (sum_barycentricCoord_eq_one s hM_span) M] at hcomb
    rw [← Finset.weightedVSubOfPoint_apply]
    simpa [vadd_vsub, vsub_self] using congrArg (· -ᵥ M) hcomb
  have huV : Finset.univ.weightedVSub s.points u = 0 := by
    rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero u s.points hu0 M,
      Finset.weightedVSubOfPoint_apply]
    have hterm :
        ∀ i : Fin (n + 1), u i • (s.points i -ᵥ M) =
          C • (barycentricCoord s M i • (s.points i -ᵥ M)) +
            w i • (cevianPoint s M i -ᵥ M) := by
      intro i
      rw [cevianPoint_eq_lineMap s hM i, AffineMap.lineMap_vsub_left, smul_smul, smul_smul]
      have hcoef :
          u i = C * barycentricCoord s M i +
            w i * -(barycentricCoord s M i / (1 - barycentricCoord s M i)) := by
        dsimp only [u]
        field_simp [hne i]
        ring
      rw [hcoef, add_smul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hM_vsub, hwV, smul_zero,
      zero_add]
  have hu_zero : ∀ i, u i = 0 :=
    (affineIndependent_iff_of_fintype ℝ s.points).mp s.independent u hu0 huV
  have hw_eq : ∀ i, w i = C * (1 - barycentricCoord s M i) := by
    intro i
    have hui :
        barycentricCoord s M i * (C - w i / (1 - barycentricCoord s M i)) = 0 := by
      have h1 : u i = 0 := hu_zero i
      dsimp only [u] at h1
      field_simp [hne i] at h1 ⊢
      linarith
    rcases mul_eq_zero.mp hui with hlam | hdiff
    · exact False.elim ((hpos i).ne' hlam)
    · have hdiv : w i / (1 - barycentricCoord s M i) = C := sub_eq_zero.mp hdiff |>.symm
      exact (div_eq_iff (hne i)).mp hdiv
  have hCn : C * (n : ℝ) = 0 := by
    have hsum_w :
        ∑ i : Fin (n + 1), w i = C * ∑ i : Fin (n + 1), (1 - barycentricCoord s M i) := by
      simp_rw [hw_eq, Finset.mul_sum]
    have hsum_one_sub : ∑ i : Fin (n + 1), (1 - barycentricCoord s M i) = (n : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one,
        sum_barycentricCoord_eq_one s hM_span]
      ring
    rw [hw0, hsum_one_sub] at hsum_w
    exact hsum_w.symm
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : n ≠ 0)
  have hC : C = 0 := (mul_eq_zero.mp hCn).resolve_right hn_ne
  intro i
  rw [hw_eq i, hC, zero_mul]

/-- The cevian simplex of an interior point `M` with respect to an `n`-simplex `s` (`n ≥ 2`),
whose `i`-th vertex is `cevianPoint s M i`. -/
noncomputable def cevianSimplex (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior) :
    Simplex ℝ P n :=
  ⟨fun i ↦ cevianPoint s M i, affineIndependent_cevianPoint s hM⟩

/-- Definitional unfolding of `PaperLib.Affine.Simplex.cevianSimplex`. -/
theorem cevianSimplex_def (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior) :
    cevianSimplex s hM = ⟨fun i ↦ cevianPoint s M i, affineIndependent_cevianPoint s hM⟩ := by
  rfl

/-- The vertex family of `cevianSimplex s hM` is `fun i ↦ cevianPoint s M i`. -/
@[simp, grind =]
theorem cevianSimplex_points (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior) :
    (cevianSimplex s hM).points = fun i ↦ cevianPoint s M i := by
  rfl

private theorem sum_cevianSimplexWeights_eq_one (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) :
    ∑ i : Fin (n + 1), (1 - barycentricCoord s M i) / (n : ℝ) = 1 := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : n ≠ 0)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one,
    sum_barycentricCoord_eq_one s hM_span]
  field_simp [hn_ne]
  ring

private theorem affineCombination_cevianSimplex (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) :
    Finset.univ.affineCombination ℝ (cevianSimplex s hM).points
      (fun i ↦ (1 - barycentricCoord s M i) / (n : ℝ)) = M := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hlt : ∀ i, barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM
  have hne : ∀ i, 1 - barycentricCoord s M i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hlt i).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
    _ _ (sum_cevianSimplexWeights_eq_one s hM) M, Finset.weightedVSubOfPoint_apply]
  have hterm :
      ∀ i : Fin (n + 1),
        ((1 - barycentricCoord s M i) / (n : ℝ)) • ((cevianSimplex s hM).points i -ᵥ M) =
          (-(n : ℝ)⁻¹) • (barycentricCoord s M i • (s.points i -ᵥ M)) := by
    intro i
    simp only [cevianSimplex_points s hM]
    rw [cevianPoint_eq_lineMap s hM i, AffineMap.lineMap_vsub_left, smul_smul, smul_smul]
    congr 1
    field_simp [hne i, hn_ne]
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.weightedVSubOfPoint_apply]
  have hM_vsub :
      Finset.univ.weightedVSubOfPoint s.points M (barycentricCoord s M) = (0 : V) := by
    have hcomb := affineCombination_barycentricCoord s hM_span
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      (barycentricCoord s M) s.points (sum_barycentricCoord_eq_one s hM_span) M] at hcomb
    simpa [vadd_vsub, vsub_self] using congrArg (· -ᵥ M) hcomb
  rw [hM_vsub, smul_zero, zero_vadd]

/-- The `i`-th barycentric coordinate of `M` with respect to `cevianSimplex s hM` equals
`(1 - barycentricCoord s M i) / n`. -/
theorem barycentricCoord_cevianSimplex (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior)
    (i : Fin (n + 1)) :
    barycentricCoord (cevianSimplex s hM) M i = (1 - barycentricCoord s M i) / n := by
  have hM_eq := affineCombination_cevianSimplex s hM
  conv_lhs => arg 2; rw [← hM_eq]
  rw [barycentricCoord_affineCombination (cevianSimplex s hM)
    (sum_cevianSimplexWeights_eq_one s hM)]

/-- When `n ≥ 2` and `M` lies in the open interior of `s`, `M` also lies in the open interior of
`cevianSimplex s hM`. -/
theorem mem_interior_cevianSimplex (s : Simplex ℝ P n) {M : P} (hM : M ∈ s.interior) :
    M ∈ (cevianSimplex s hM).interior := by
  have hM_eq := affineCombination_cevianSimplex s hM
  conv => arg 2; rw [← hM_eq]
  rw [(cevianSimplex s hM).affineCombination_mem_interior_iff
    (sum_cevianSimplexWeights_eq_one s hM)]
  intro i
  have hpos : 0 < barycentricCoord s M i := barycentricCoord_pos_of_mem_interior s hM i
  have hlt : barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM i
  have hn_pos : (0 : ℝ) < n := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < n := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : 1 < n)
  refine ⟨div_pos (sub_pos.mpr hlt) hn_pos, ?_⟩
  rw [div_lt_one hn_pos]
  linarith

end AtLeastTwo

end Affine

section Volume

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For an interior point `M` of an `n`-simplex `s`, the ratio of distances
`dist M (cevianPoint s M i) / dist M (s.points i)` equals
`barycentricCoord s M i / (1 - barycentricCoord s M i)`. -/
theorem dist_cevianPoint_div_dist_point {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    dist M (cevianPoint s M i) / dist M (s.points i) =
      barycentricCoord s M i / (1 - barycentricCoord s M i) := by
  have hpos : 0 < barycentricCoord s M i := barycentricCoord_pos_of_mem_interior s hM i
  have hlt : barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM i
  have hdiv_pos : 0 < barycentricCoord s M i / (1 - barycentricCoord s M i) :=
    div_pos hpos (sub_pos.mpr hlt)
  have hne_pt : M ≠ s.points i := by
    rintro rfl
    rw [barycentricCoord_points s i, Pi.single_eq_same] at hlt
    exact lt_irrefl 1 hlt
  have hdist_ne : dist M (s.points i) ≠ 0 := dist_ne_zero.mpr hne_pt
  rw [cevianPoint_eq_lineMap s hM i, AffineMap.lineMap_apply, dist_eq_norm_vsub' V, vadd_vsub,
    norm_smul, Real.norm_eq_abs, ← dist_eq_norm_vsub' V, abs_neg, abs_of_pos hdiv_pos,
    mul_div_cancel_right₀ _ hdist_ne]

/-- The `i`-th barycentric coordinate of an interior point `M` equals the distance ratio
`dist M (cevianPoint s M i) / (dist M (s.points i) + dist M (cevianPoint s M i))`. -/
theorem barycentricCoord_eq_dist_div_add {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    barycentricCoord s M i =
      dist M (cevianPoint s M i) / (dist M (s.points i) + dist M (cevianPoint s M i)) := by
  have hlt : barycentricCoord s M i < 1 := barycentricCoord_lt_one_of_mem_interior s hM i
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hne_pt : M ≠ s.points i := by
    rintro rfl
    rw [barycentricCoord_points s i, Pi.single_eq_same] at hlt
    exact lt_irrefl 1 hlt
  have hdist_pos : 0 < dist M (s.points i) := dist_pos.mpr hne_pt
  have hratio :
      dist M (cevianPoint s M i) =
        (barycentricCoord s M i / (1 - barycentricCoord s M i)) * dist M (s.points i) :=
    (div_eq_iff hdist_pos.ne').mp (dist_cevianPoint_div_dist_point s hM i)
  rw [hratio]
  field_simp [hne, hdist_pos.ne']
  ring

/-- The volume of the `i`-th cevian sub-simplex `cevianSubSimplex s hM i` (`n ≥ 1`) equals
`s.volume * (1 - λ_i) * ∏ j, λ_j / (1 - λ_j)` where `λ = barycentricCoord s M`. -/
theorem volume_cevianSubSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) (i : Fin (n + 1)) :
    (cevianSubSimplex s hM i).volume =
      s.volume * (1 - barycentricCoord s M i) *
        ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hpos : ∀ j, 0 < barycentricCoord s M j := barycentricCoord_pos_of_mem_interior s hM
  have hlt : ∀ j, barycentricCoord s M j < 1 := barycentricCoord_lt_one_of_mem_interior s hM
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr (hlt i).ne'
  rw [cevianSubSimplex_def s hM i, volume_reindex, volume_radialScaleFromVertex,
    volume_replaceVertex_of_pos s i M _ hM_span (hpos i)]
  have habs :
      ∏ j ∈ Finset.univ.erase i, |-(barycentricCoord s M j / (1 - barycentricCoord s M j))| =
        ∏ j ∈ Finset.univ.erase i, barycentricCoord s M j / (1 - barycentricCoord s M j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [abs_neg, abs_of_pos (div_pos (hpos j) (sub_pos.mpr (hlt j)))]
  rw [habs]
  have hsplit :
      barycentricCoord s M i =
        (1 - barycentricCoord s M i) *
          (barycentricCoord s M i / (1 - barycentricCoord s M i)) := by
    field_simp [hne]
  conv_lhs => rhs; lhs; rw [hsplit]
  calc
    (∏ j ∈ Finset.univ.erase i, barycentricCoord s M j / (1 - barycentricCoord s M j)) *
        ((1 - barycentricCoord s M i) *
          (barycentricCoord s M i / (1 - barycentricCoord s M i)) * s.volume)
      = s.volume * (1 - barycentricCoord s M i) *
          ((barycentricCoord s M i / (1 - barycentricCoord s M i)) *
            ∏ j ∈ Finset.univ.erase i,
              barycentricCoord s M j / (1 - barycentricCoord s M j)) := by ring
    _ = s.volume * (1 - barycentricCoord s M i) *
          ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j) := by
        rw [Finset.mul_prod_erase Finset.univ
          (fun j ↦ barycentricCoord s M j / (1 - barycentricCoord s M j)) (Finset.mem_univ i)]

/-- For `n ≥ 2`, the volume of the cevian simplex `cevianSimplex s hM` equals
`s.volume * n * ∏ j, barycentricCoord s M j / (1 - barycentricCoord s M j)`. -/
theorem volume_cevianSimplex {n : ℕ} [Nat.AtLeastTwo n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) :
    (cevianSimplex s hM).volume =
      s.volume * n *
        ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j) := by
  let sc := cevianSimplex s hM
  have hM_int : M ∈ sc.interior := mem_interior_cevianSimplex s hM
  have hM_span : M ∈ affineSpan ℝ (Set.range sc.points) :=
    sc.closedInterior_subset_affineSpan (sc.interior_subset_closedInterior hM_int)
  have hM_notMem : M ∉ affineSpan ℝ (Set.range (sc.faceOpposite 0).points) :=
    notMem_affineSpan_faceOpposite_of_barycentric sc 0 hM_span
      (barycentricCoord_pos_of_mem_interior sc hM_int 0).ne'
  have hrep_eq : replaceVertex sc 0 M hM_notMem = cevianSubSimplex s hM 0 := by
    ext k
    cases k using Fin.cases with
    | zero =>
      rw [replaceVertex_points_self sc 0 M hM_notMem, cevianSubSimplex_points_zero s hM 0]
    | succ j =>
      rw [replaceVertex_points_of_ne sc 0 M hM_notMem (Fin.succ_ne_zero j),
        cevianSimplex_points s hM, cevianSubSimplex_points_succ s hM 0 j, Fin.succAbove_zero]
  have hvol_rep :
      (replaceVertex sc 0 M hM_notMem).volume =
        ((1 - barycentricCoord s M 0) / n) * sc.volume := by
    rw [volume_replaceVertex_of_pos sc 0 M hM_notMem hM_span
      (barycentricCoord_pos_of_mem_interior sc hM_int 0)]
    dsimp only [sc]
    rw [barycentricCoord_cevianSimplex s hM 0]
  have hvol_sub :
      ((1 - barycentricCoord s M 0) / n) * sc.volume =
        s.volume * (1 - barycentricCoord s M 0) *
          ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j) := by
    rw [← hvol_rep, hrep_eq, volume_cevianSubSimplex s hM 0]
  have hne0 : 1 - barycentricCoord s M 0 ≠ 0 :=
    sub_ne_zero.mpr (barycentricCoord_lt_one_of_mem_interior s hM 0).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn2 : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : n ≠ 0)
  calc
    sc.volume
      = (n / (1 - barycentricCoord s M 0)) *
          (((1 - barycentricCoord s M 0) / n) * sc.volume) := by
        field_simp [hne0, hn_ne]
    _ = (n / (1 - barycentricCoord s M 0)) *
          (s.volume * (1 - barycentricCoord s M 0) *
            ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j)) := by
        rw [hvol_sub]
    _ = s.volume * n *
          ∏ j : Fin (n + 1), barycentricCoord s M j / (1 - barycentricCoord s M j) := by
        field_simp [hne0]

/-- For `n ≥ 2`, the volumes of the `n + 1` cevian sub-simplices sum to the volume of the
cevian simplex `cevianSimplex s hM`. -/
theorem sum_volume_cevianSubSimplex {n : ℕ} [Nat.AtLeastTwo n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ s.interior) :
    ∑ i : Fin (n + 1), (cevianSubSimplex s hM i).volume = (cevianSimplex s hM).volume := by
  have hM_span : M ∈ affineSpan ℝ (Set.range s.points) :=
    s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hM)
  have hsum : ∑ i : Fin (n + 1), barycentricCoord s M i = 1 :=
    sum_barycentricCoord_eq_one s hM_span
  simp_rw [volume_cevianSubSimplex s hM]
  rw [← Finset.sum_mul, ← Finset.mul_sum, volume_cevianSimplex s hM]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, hsum]
  ring

end Volume

section Witness

private theorem altitudeFoot_eq_of_mem_of_inner_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) (i : Fin (n + 1)) {q : P}
    (hq_mem : q ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hq_ortho : ∀ p ∈ Set.range (s.faceOpposite i).points,
      inner ℝ (s.points i -ᵥ q) (p -ᵥ q) = 0) :
    s.altitudeFoot i = q := by
  rw [altitudeFoot, orthogonalProjectionSpan,
    EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  refine ⟨hq_mem, ?_⟩
  rw [direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal']
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    dsimp only
    rw [← vsub_sub_vsub_cancel_right p₁ p₂ q, inner_sub_right, hq_ortho p₁ hp₁,
      hq_ortho p₂ hp₂, sub_zero]
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

private theorem euclideanSpace_norm_eq_one {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simpa [Real.norm_eq_abs, sq_abs] using hv

/-- The four vertices of the standard orthogonal tetrahedron in $\mathbb{R}^3$:
$(0, 0, 0)$, $(1, 0, 0)$, $(0, 1, 0)$, and $(0, 0, 1)$. -/
noncomputable def standardOrthogonalTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- Definitional unfolding of `PaperLib.Affine.Simplex.standardOrthogonalTetrahedronVertices`. -/
theorem standardOrthogonalTetrahedronVertices_def :
    standardOrthogonalTetrahedronVertices = ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] := by
  rfl

/-- Evaluation of `standardOrthogonalTetrahedronVertices` at index `0`. -/
@[simp, grind =]
theorem standardOrthogonalTetrahedronVertices_zero :
    standardOrthogonalTetrahedronVertices 0 = 0 := by
  rfl

/-- Evaluation of `standardOrthogonalTetrahedronVertices` at index `1`. -/
@[simp, grind =]
theorem standardOrthogonalTetrahedronVertices_one :
    standardOrthogonalTetrahedronVertices 1 = !₂[1, 0, 0] := by
  rfl

/-- Evaluation of `standardOrthogonalTetrahedronVertices` at index `2`. -/
@[simp, grind =]
theorem standardOrthogonalTetrahedronVertices_two :
    standardOrthogonalTetrahedronVertices 2 = !₂[0, 1, 0] := by
  rfl

/-- Evaluation of `standardOrthogonalTetrahedronVertices` at index `3`. -/
@[simp, grind =]
theorem standardOrthogonalTetrahedronVertices_three :
    standardOrthogonalTetrahedronVertices 3 = !₂[0, 0, 1] := by
  rfl

/-- The four vertices of `standardOrthogonalTetrahedronVertices` are affinely independent over
$\mathbb{R}$. -/
theorem affineIndependent_standardOrthogonalTetrahedronVertices :
    AffineIndependent ℝ standardOrthogonalTetrahedronVertices := by
  rw [affineIndependent_iff_of_fintype ℝ]
  intro w hw0 hwV
  rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w _ hw0 0,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_four] at hwV
  have hw1 : w 1 = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hwV
  have hw2 : w 2 = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hwV
  have hw3 : w 3 = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hwV
  have hw0' : w 0 = 0 := by
    rw [Fin.sum_univ_four] at hw0
    linarith
  intro i
  fin_cases i <;> assumption

/-- The standard orthogonal tetrahedron in $\mathbb{R}^3$ with vertices
$(0, 0, 0)$, $(1, 0, 0)$, $(0, 1, 0)$, and $(0, 0, 1)$. -/
noncomputable def standardOrthogonalTetrahedron :
    Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨standardOrthogonalTetrahedronVertices,
    affineIndependent_standardOrthogonalTetrahedronVertices⟩

/-- Definitional unfolding of `PaperLib.Affine.Simplex.standardOrthogonalTetrahedron`. -/
theorem standardOrthogonalTetrahedron_def :
    standardOrthogonalTetrahedron =
      ⟨standardOrthogonalTetrahedronVertices,
        affineIndependent_standardOrthogonalTetrahedronVertices⟩ := by
  rfl

/-- The vertex family of `standardOrthogonalTetrahedron` is
`standardOrthogonalTetrahedronVertices`. -/
@[simp, grind =]
theorem standardOrthogonalTetrahedron_points :
    standardOrthogonalTetrahedron.points = standardOrthogonalTetrahedronVertices := by
  rfl

/-- The volume of `standardOrthogonalTetrahedron` is $1 / 6$. -/
theorem volume_standardOrthogonalTetrahedron :
    standardOrthogonalTetrahedron.volume = 1 / 6 := by
  let s3 := standardOrthogonalTetrahedron
  let s2 := s3.faceOpposite 3
  let s1 := s2.faceOpposite 2
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have hs2 : s2.points = ![0, !₂[1, 0, 0], !₂[0, 1, 0]] := by
    ext j
    fin_cases j <;> simp [s2, s3, faceOpposite_point_eq_point_succAbove, h31, h32]
  have hs1 : s1.points = ![0, !₂[1, 0, 0]] := by
    ext j
    fin_cases j <;> simp [s1, s2, s3, faceOpposite_point_eq_point_succAbove, h21, h31]
  have hfoot3 : s3.altitudeFoot 3 = 0 := by
    refine altitudeFoot_eq_of_mem_of_inner_eq_zero s3 3 ?_ ?_
    · exact mem_affineSpan ℝ ⟨0, by simp [show s3.faceOpposite 3 = s2 from rfl, hs2]⟩
    · rintro p ⟨j, rfl⟩
      rw [show s3.faceOpposite 3 = s2 from rfl, hs2, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases j <;> simp [s3]
  have hh3 : s3.height 3 = 1 := by
    rw [height, hfoot3, dist_zero_right]
    exact euclideanSpace_norm_eq_one (by simp [s3])
  have hfoot2 : s2.altitudeFoot 2 = 0 := by
    refine altitudeFoot_eq_of_mem_of_inner_eq_zero s2 2 ?_ ?_
    · exact mem_affineSpan ℝ ⟨0, by simp [show s2.faceOpposite 2 = s1 from rfl, hs1]⟩
    · rintro p ⟨j, rfl⟩
      rw [show s2.faceOpposite 2 = s1 from rfl, hs1, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases j <;> simp [hs2]
  have hh2 : s2.height 2 = 1 := by
    rw [height, hfoot2, dist_zero_right]
    exact euclideanSpace_norm_eq_one (by simp [hs2])
  have hvol1 : s1.volume = 1 := by
    rw [volume_eq_dist, hs1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, dist_zero_left]
    exact euclideanSpace_norm_eq_one (by simp)
  rw [volume_eq s3 3, hh3, show s3.faceOpposite 3 = s2 from rfl,
    volume_eq s2 2, hh2, show s2.faceOpposite 2 = s1 from rfl, hvol1]
  norm_num

/-- The centroid $(1/4, 1/4, 1/4)$ of `standardOrthogonalTetrahedron` in $\mathbb{R}^3$. -/
noncomputable def standardTetrahedronCentroid : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 4, 1 / 4, 1 / 4]

/-- Definitional unfolding of `PaperLib.Affine.Simplex.standardTetrahedronCentroid`. -/
theorem standardTetrahedronCentroid_def :
    standardTetrahedronCentroid = !₂[1 / 4, 1 / 4, 1 / 4] := by
  rfl

private theorem affineCombination_standardTetrahedronCentroid :
    Finset.univ.affineCombination ℝ standardOrthogonalTetrahedron.points
      (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) = standardTetrahedronCentroid := by
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
    _ _ (by norm_num) 0, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_four]
  ext k
  fin_cases k <;> simp [standardTetrahedronCentroid, vsub_eq_sub]

/-- The barycentric coordinates of `standardTetrahedronCentroid` with respect to
`standardOrthogonalTetrahedron` are all equal to $1 / 4$. -/
@[simp, grind =]
theorem barycentricCoord_standardTetrahedronCentroid :
    barycentricCoord standardOrthogonalTetrahedron standardTetrahedronCentroid =
      fun _ ↦ 1 / 4 := by
  rw [← affineCombination_standardTetrahedronCentroid]
  exact barycentricCoord_affineCombination standardOrthogonalTetrahedron (by norm_num)

/-- `standardTetrahedronCentroid` lies in the open interior of `standardOrthogonalTetrahedron`. -/
theorem mem_interior_standardTetrahedronCentroid :
    standardTetrahedronCentroid ∈ standardOrthogonalTetrahedron.interior := by
  rw [← affineCombination_standardTetrahedronCentroid,
    standardOrthogonalTetrahedron.affineCombination_mem_interior_iff (by norm_num)]
  intro _
  norm_num

/-- Each cevian sub-simplex of `standardTetrahedronCentroid` in `standardOrthogonalTetrahedron`
has volume $1 / 648$. -/
theorem volume_cevianSubSimplex_standardTetrahedronCentroid (i : Fin 4) :
    (cevianSubSimplex standardOrthogonalTetrahedron
      mem_interior_standardTetrahedronCentroid i).volume = 1 / 648 := by
  rw [volume_cevianSubSimplex standardOrthogonalTetrahedron
    mem_interior_standardTetrahedronCentroid i,
    volume_standardOrthogonalTetrahedron, barycentricCoord_standardTetrahedronCentroid]
  norm_num

/-- The medial tetrahedron (cevian simplex of `standardTetrahedronCentroid`) of
`standardOrthogonalTetrahedron` has volume $1 / 162$. -/
theorem volume_cevianSimplex_standardTetrahedronCentroid :
    (cevianSimplex standardOrthogonalTetrahedron
      mem_interior_standardTetrahedronCentroid).volume = 1 / 162 := by
  rw [volume_cevianSimplex standardOrthogonalTetrahedron
    mem_interior_standardTetrahedronCentroid,
    volume_standardOrthogonalTetrahedron, barycentricCoord_standardTetrahedronCentroid]
  norm_num

end Witness

end PaperLib.Affine.Simplex
