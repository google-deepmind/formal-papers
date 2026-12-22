module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tetrahedral Edge Dihedral Angles, Spherical Vertex Trigonometry, and Wolstenholme Identities

Edge-indexed dihedral angles `Affine.Simplex.edgeDihedralAngle`, face perimeters
`Affine.Simplex.facePerimeter`, vertex edge sums `Affine.Simplex.vertexEdgeSum`, vertex dihedral
sums `Affine.Simplex.vertexDihedralSum`, solid angles `Affine.Simplex.solidAngle`, face-angle
cosines `Affine.Simplex.edgeCos`, vertex Gram-determinant and spherical cosine/sine formulas,
spherical triangle inequalities, and Wolstenholme's scaling and shift identities for tetrahedra.

## Main declarations

- `Affine.Simplex.edgeDihedralAngle`, `Affine.Simplex.facePerimeter`,
  `Affine.Simplex.vertexEdgeSum`, `Affine.Simplex.vertexDihedralSum`, `Affine.Simplex.solidAngle`,
  `Affine.Simplex.vertexEdgeSum_sub_vertexEdgeSum_eq`.
- `Affine.Simplex.edgeCos`, `Affine.Simplex.edgeCos_gramDet_eq`,
  `Affine.Simplex.cos_edgeDihedralAngle_eq_edgeCos`,
  `Affine.Simplex.sin_edgeDihedralAngle_eq_edgeCos`, `Affine.Simplex.solidAngle_pos`,
  `Affine.Simplex.edgeDihedralAngle_add_sub_lt_pi`, `Affine.Simplex.solidAngle_lt_two_pi`.
- `Affine.Simplex.faceOpposite_volume_reindex`, `Affine.Simplex.cayleyMengerFaceMinor_reindex`,
  `Affine.Simplex.cayleyMengerCofactor_reindex`,
  `Affine.Simplex.cayleyMengerCofactor_mul_add_det_eq`, `Affine.Simplex.wolstenholmeScale`,
  `Affine.Simplex.wolstenholmeShift`, `Affine.Simplex.wolstenholmeShift_eq_zero_iff`,
  `Affine.Simplex.cos_edgeDihedralAngle_add_eq`, `Affine.Simplex.cos_edgeDihedralAngle_sub_eq`,
  `Affine.Simplex.sq_edge_add_wolstenholmeShift_eq`,
  `Affine.Simplex.sq_edge_sub_wolstenholmeShift_eq`.

## References

* Daniil Rudenko, *Joseph Wolstenholme and the Trigonometry of Tetrahedra*, arXiv:2401.13188
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-! ### Private `Fin 4` combinatorics helpers -/

private noncomputable def permOfDistinct {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective ![i, j, k, l] (Finite.injective_iff_bijective.mp fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [hij, hik, hil, hjk, hjl, hkl, hij.symm, hik.symm,
      hil.symm, hjk.symm, hjl.symm, hkl.symm] at hab ⊢)

private lemma eq_or_of_distinct {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (m : Fin 4) :
    m = i ∨ m = j ∨ m = k ∨ m = l := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  have hm := (e.apply_symm_apply m).symm
  generalize e.symm m = a at hm; fin_cases a <;> simp [e, permOfDistinct] at hm <;> simp [hm]

private lemma compl_pair_eq_pair {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : ({i, j}ᶜ : Finset (Fin 4)) = {k, l} := by
  ext m; rcases eq_or_of_distinct hij hik hil hjk hjl hkl m with rfl | rfl | rfl | rfl <;>
    simp [*, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm]

private lemma compl_singleton_eq_triple {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ({i}ᶜ : Finset (Fin 4)) = {j, k, l} := by
  ext m; rcases eq_or_of_distinct hij hik hil hjk hjl hkl m with rfl | rfl | rfl | rfl <;>
    simp [*, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm]

private lemma sum_univ_of_distinct {M : Type*} [AddCommMonoid M] {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (f : Fin 4 → M) : ∑ m : Fin 4, f m = f i + f j + f k + f l := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fin.sum_univ_four]; rfl

private lemma prod_univ_of_distinct {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (f : Fin 4 → ℝ) :
    ∏ m : Fin 4, f m = f i * f j * f k * f l := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  rw [← Fintype.prod_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fin.prod_univ_four]; rfl

private lemma exists_compl_pair {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩
    | exact ⟨0, 3, by decide⟩ | exact ⟨1, 2, by decide⟩ | exact ⟨1, 3, by decide⟩
    | exact ⟨2, 3, by decide⟩

private lemma exists_compl_triple (i : Fin 4) :
    ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  fin_cases i <;> first
    | exact ⟨1, 2, 3, by decide⟩ | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩ | exact ⟨0, 1, 2, by decide⟩

private lemma dist_pos_ne (T : Affine.Simplex ℝ P 3) {a b : Fin 4} (hab : a ≠ b) :
    0 < dist (T.points a) (T.points b) := dist_pos.mpr (T.independent.injective.ne hab)

/-! ### 1. Edge dihedral angles, face perimeters, vertex sums, and solid angles -/

section EdgeAnglesAndSums

/-- The interior dihedral angle along the edge joining vertices `i` and `j` of a tetrahedron `T`,
set to `0` when `i = j` and equal to `T.dihedralAngle k l` for `{i, j, k, l} = {0, 1, 2, 3}`. -/
noncomputable def edgeDihedralAngle (T : Affine.Simplex ℝ P 3) (i j : Fin 4) : ℝ :=
  if i = j then 0 else (1 / 2 : ℝ) * ∑ k ∈ ({i, j}ᶜ : Finset (Fin 4)),
    ∑ l ∈ ({i, j}ᶜ : Finset (Fin 4)), if k = l then 0 else T.dihedralAngle k l

/-- Definitional unfolding of `Affine.Simplex.edgeDihedralAngle`. -/
theorem edgeDihedralAngle_def (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    T.edgeDihedralAngle i j = if i = j then 0 else (1 / 2 : ℝ) * ∑ k ∈ ({i, j}ᶜ : Finset (Fin 4)),
      ∑ l ∈ ({i, j}ᶜ : Finset (Fin 4)), if k = l then 0 else T.dihedralAngle k l := by
  rw [edgeDihedralAngle]

@[simp]
theorem edgeDihedralAngle_self (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.edgeDihedralAngle i i = 0 := by simp [edgeDihedralAngle_def]

/-- The edge dihedral angle is symmetric in the two endpoint vertex indices. -/
theorem edgeDihedralAngle_comm (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    T.edgeDihedralAngle i j = T.edgeDihedralAngle j i := by
  by_cases hij : i = j; · subst hij; rfl
  · simp [edgeDihedralAngle_def, hij, Ne.symm hij, Finset.pair_comm]

/-- For pairwise distinct `i, j, k, l`, `T.edgeDihedralAngle i j = T.dihedralAngle k l`. -/
theorem edgeDihedralAngle_eq_dihedralAngle (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.edgeDihedralAngle i j = T.dihedralAngle k l := by
  rw [edgeDihedralAngle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
    compl_pair_eq_pair hij hik hil hjk hjl hkl]
  simp [Finset.sum_pair hkl, hkl, hkl.symm, dihedralAngle_comm T l k]; ring

/-- Every edge dihedral angle of a tetrahedron is nonnegative. -/
theorem edgeDihedralAngle_nonneg (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    0 ≤ T.edgeDihedralAngle i j := by
  by_cases hij : i = j; · subst hij; simp
  · obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_compl_pair hij
    rw [T.edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl]
    exact T.dihedralAngle_nonneg k l

/-- Every edge dihedral angle along a distinct vertex pair `i ≠ j` is strictly positive. -/
theorem edgeDihedralAngle_pos (T : Affine.Simplex ℝ P 3) {i j : Fin 4} (hij : i ≠ j) :
    0 < T.edgeDihedralAngle i j := by
  obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_compl_pair hij
  rw [T.edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl]
  exact T.dihedralAngle_pos (by decide : 2 ≤ 3) hkl

/-- Every edge dihedral angle of a tetrahedron is strictly less than `π`. -/
theorem edgeDihedralAngle_lt_pi (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    T.edgeDihedralAngle i j < Real.pi := by
  by_cases hij : i = j; · subst hij; simp [Real.pi_pos]
  · obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_compl_pair hij
    rw [T.edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl]
    exact T.dihedralAngle_lt_pi (by decide : 2 ≤ 3) hkl

/-- For distinct vertices `i ≠ j`, `0 < Real.sin (T.edgeDihedralAngle i j)`. -/
theorem sin_edgeDihedralAngle_pos (T : Affine.Simplex ℝ P 3) {i j : Fin 4} (hij : i ≠ j) :
    0 < Real.sin (T.edgeDihedralAngle i j) :=
  Real.sin_pos_of_pos_of_lt_pi (T.edgeDihedralAngle_pos hij) (T.edgeDihedralAngle_lt_pi i j)

@[simp]
theorem edgeDihedralAngle_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i j : Fin 4) :
    (T.map f.toAffineMap f.injective).edgeDihedralAngle i j = T.edgeDihedralAngle i j := by
  simp [edgeDihedralAngle_def]

@[simp]
theorem edgeDihedralAngle_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i j : Fin 4) :
    (T.reindex e).edgeDihedralAngle i j = T.edgeDihedralAngle (e.symm i) (e.symm j) := by
  by_cases hij : i = j; · subst hij; simp
  · obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_compl_pair hij; have h := e.symm.injective
    rw [(T.reindex e).edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl,
      dihedralAngle_reindex, T.edgeDihedralAngle_eq_dihedralAngle (h.ne hij) (h.ne hik)
        (h.ne hil) (h.ne hjk) (h.ne hjl) (h.ne hkl)]

/-- The perimeter of the triangular face opposite vertex `i` of a tetrahedron `T`. -/
noncomputable def facePerimeter (T : Affine.Simplex ℝ P 3) (i : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ ({i}ᶜ : Finset (Fin 4)),
    ∑ k ∈ ({i}ᶜ : Finset (Fin 4)), dist (T.points j) (T.points k)

/-- Definitional unfolding of `Affine.Simplex.facePerimeter`. -/
theorem facePerimeter_def (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.facePerimeter i = (1 / 2 : ℝ) * ∑ j ∈ ({i}ᶜ : Finset (Fin 4)),
      ∑ k ∈ ({i}ᶜ : Finset (Fin 4)), dist (T.points j) (T.points k) := by rw [facePerimeter]

/-- Expansion of `T.facePerimeter i` as the sum of the three edge lengths of face `i`. -/
theorem facePerimeter_eq_add (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.facePerimeter i = dist (T.points j) (T.points k) + dist (T.points j) (T.points l) +
      dist (T.points k) (T.points l) := by
  rw [facePerimeter_def, compl_singleton_eq_triple hij hik hil hjk hjl hkl]
  have hmem : j ∉ ({k, l} : Finset (Fin 4)) := by simp [hjk, hjl]
  simp only [Finset.sum_insert hmem, Finset.sum_pair hkl, dist_self, dist_comm]; ring

/-- Every triangular face perimeter of a nondegenerate tetrahedron is strictly positive. -/
theorem facePerimeter_pos (T : Affine.Simplex ℝ P 3) (i : Fin 4) : 0 < T.facePerimeter i := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  rw [T.facePerimeter_eq_add hij hik hil hjk hjl hkl]
  exact add_pos (add_pos (T.dist_pos_ne hjk) (T.dist_pos_ne hjl)) (T.dist_pos_ne hkl)

@[simp]
theorem facePerimeter_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin 4) :
    (T.map f.toAffineMap f.injective).facePerimeter i = T.facePerimeter i := by
  simp [facePerimeter_def, f.dist_map]

@[simp]
theorem facePerimeter_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (T.reindex e).facePerimeter i = T.facePerimeter (e.symm i) := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  have h := e.symm.injective
  rw [(T.reindex e).facePerimeter_eq_add hij hik hil hjk hjl hkl, T.facePerimeter_eq_add
    (h.ne hij) (h.ne hik) (h.ne hil) (h.ne hjk) (h.ne hjl) (h.ne hkl)]; simp

/-- The sum of the lengths of the three edges incident to vertex `i` of a tetrahedron `T`. -/
noncomputable def vertexEdgeSum (T : Affine.Simplex ℝ P 3) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, dist (T.points i) (T.points j)

/-- Definitional unfolding of `Affine.Simplex.vertexEdgeSum`. -/
theorem vertexEdgeSum_def (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.vertexEdgeSum i = ∑ j : Fin 4, dist (T.points i) (T.points j) := by rw [vertexEdgeSum]

/-- Explicit expansion of `T.vertexEdgeSum i` as the sum of the three incident edge lengths. -/
theorem vertexEdgeSum_eq_add (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.vertexEdgeSum i = dist (T.points i) (T.points j) + dist (T.points i) (T.points k) +
      dist (T.points i) (T.points l) := by
  rw [vertexEdgeSum_def, sum_univ_of_distinct hij hik hil hjk hjl hkl, dist_self, zero_add]

/-- Every vertex edge sum of a nondegenerate tetrahedron is strictly positive. -/
theorem vertexEdgeSum_pos (T : Affine.Simplex ℝ P 3) (i : Fin 4) : 0 < T.vertexEdgeSum i := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  rw [T.vertexEdgeSum_eq_add hij hik hil hjk hjl hkl]
  exact add_pos (add_pos (T.dist_pos_ne hij) (T.dist_pos_ne hik)) (T.dist_pos_ne hil)

@[simp]
theorem vertexEdgeSum_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin 4) :
    (T.map f.toAffineMap f.injective).vertexEdgeSum i = T.vertexEdgeSum i := by
  simp [vertexEdgeSum_def, f.dist_map]

@[simp]
theorem vertexEdgeSum_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (T.reindex e).vertexEdgeSum i = T.vertexEdgeSum (e.symm i) := by
  rw [vertexEdgeSum_def, vertexEdgeSum_def]; exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp

/-- The sum of `T.vertexEdgeSum i` and `T.facePerimeter i` is the total edge-length sum of `T`. -/
theorem vertexEdgeSum_add_facePerimeter_eq (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.vertexEdgeSum i + T.facePerimeter i =
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, dist (T.points a) (T.points b) := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  rw [T.vertexEdgeSum_eq_add hij hik hil hjk hjl hkl,
    T.facePerimeter_eq_add hij hik hil hjk hjl hkl, sum_univ_of_distinct hij hik hil hjk hjl hkl]
  simp_rw [sum_univ_of_distinct hij hik hil hjk hjl hkl, dist_self, dist_comm]; ring

/-- `s_i - s_j = P_j - P_i`: vertex edge-sum differences reverse opposite face-perimeter ones. -/
theorem vertexEdgeSum_sub_vertexEdgeSum_eq (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    T.vertexEdgeSum i - T.vertexEdgeSum j = T.facePerimeter j - T.facePerimeter i := by
  linarith [T.vertexEdgeSum_add_facePerimeter_eq i, T.vertexEdgeSum_add_facePerimeter_eq j]

/-- The sum of the three edge dihedral angles incident to vertex `i` of a tetrahedron `T`. -/
noncomputable def vertexDihedralSum (T : Affine.Simplex ℝ P 3) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, T.edgeDihedralAngle i j

/-- Definitional unfolding of `Affine.Simplex.vertexDihedralSum`. -/
theorem vertexDihedralSum_def (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.vertexDihedralSum i = ∑ j : Fin 4, T.edgeDihedralAngle i j := by rw [vertexDihedralSum]

/-- Explicit expansion of `T.vertexDihedralSum i` as the sum of the three incident edge angles. -/
theorem vertexDihedralSum_eq_add (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.vertexDihedralSum i =
      T.edgeDihedralAngle i j + T.edgeDihedralAngle i k + T.edgeDihedralAngle i l := by
  rw [vertexDihedralSum_def, sum_univ_of_distinct hij hik hil hjk hjl hkl]; simp

@[simp]
theorem vertexDihedralSum_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin 4) :
    (T.map f.toAffineMap f.injective).vertexDihedralSum i = T.vertexDihedralSum i := by
  simp [vertexDihedralSum_def]

@[simp]
theorem vertexDihedralSum_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (T.reindex e).vertexDihedralSum i = T.vertexDihedralSum (e.symm i) := by
  rw [vertexDihedralSum_def, vertexDihedralSum_def]
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp

/-- The solid angle (spherical excess) `Ω_i = ∑_j α_{ij} - π` at vertex `i` of `T`. -/
noncomputable def solidAngle (T : Affine.Simplex ℝ P 3) (i : Fin 4) : ℝ :=
  T.vertexDihedralSum i - Real.pi

/-- Definitional unfolding of `Affine.Simplex.solidAngle`. -/
theorem solidAngle_def (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.solidAngle i = T.vertexDihedralSum i - Real.pi := by rw [solidAngle]

@[simp]
theorem solidAngle_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin 4) :
    (T.map f.toAffineMap f.injective).solidAngle i = T.solidAngle i := by simp [solidAngle_def]

@[simp]
theorem solidAngle_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (T.reindex e).solidAngle i = T.solidAngle (e.symm i) := by simp [solidAngle_def]

/-- Girard's excess relation: `T.vertexDihedralSum i = T.solidAngle i + π`. -/
theorem vertexDihedralSum_eq_solidAngle_add_pi (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.vertexDihedralSum i = T.solidAngle i + Real.pi := by rw [solidAngle_def]; ring

end EdgeAnglesAndSums

/-! ### 2. Vertex Gram-cosine formulas and spherical triangle inequalities -/

section VertexGramAndSpherical

/-- The cosine of the planar face angle at vertex `i` between edges `(i, j)` and `(i, k)`. -/
noncomputable def edgeCos (T : Affine.Simplex ℝ P 3) (i j k : Fin 4) : ℝ :=
  ⟪T.points j -ᵥ T.points i, T.points k -ᵥ T.points i⟫ /
    (dist (T.points i) (T.points j) * dist (T.points i) (T.points k))

/-- Definitional unfolding of `Affine.Simplex.edgeCos`. -/
theorem edgeCos_def (T : Affine.Simplex ℝ P 3) (i j k : Fin 4) :
    T.edgeCos i j k = ⟪T.points j -ᵥ T.points i, T.points k -ᵥ T.points i⟫ /
      (dist (T.points i) (T.points j) * dist (T.points i) (T.points k)) := by rw [edgeCos]

/-- Symmetry of `T.edgeCos i j k` in the two neighbor vertices `j` and `k`. -/
theorem edgeCos_comm (T : Affine.Simplex ℝ P 3) (i j k : Fin 4) :
    T.edgeCos i j k = T.edgeCos i k j := by
  rw [edgeCos_def, edgeCos_def, real_inner_comm, mul_comm]

/-- For `i ≠ j`, `T.edgeCos i j j = 1`. -/
theorem edgeCos_self (T : Affine.Simplex ℝ P 3) {i j : Fin 4} (hij : i ≠ j) :
    T.edgeCos i j j = 1 := by
  rw [edgeCos_def, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, dist_comm]
  have hd := (T.dist_pos_ne hij).ne'; field_simp

@[simp]
theorem edgeCos_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (i j k : Fin 4) :
    (T.map f.toAffineMap f.injective).edgeCos i j k = T.edgeCos i j k := by
  simp only [edgeCos_def, Simplex.map_points, Function.comp_apply,
    AffineIsometry.coe_toAffineMap, f.dist_map]
  rw [← f.map_vsub, ← f.map_vsub, f.linearIsometry.inner_map_map]

@[simp]
theorem edgeCos_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (i j k : Fin 4) :
    (T.reindex e).edgeCos i j k = T.edgeCos (e.symm i) (e.symm j) (e.symm k) := by
  simp [edgeCos_def]

/-- For pairwise distinct `i, j, k : Fin 4`, `|T.edgeCos i j k| < 1`. -/
theorem abs_edgeCos_lt_one (T : Affine.Simplex ℝ P 3) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : |T.edgeCos i j k| < 1 := by
  let u : V := T.points j -ᵥ T.points i; let v : V := T.points k -ᵥ T.points i
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ T.points i).mp T.independent
  let f : Fin 2 → {a : Fin 4 // a ≠ i} := ![⟨j, hij.symm⟩, ⟨k, hik.symm⟩]
  have hli : LinearIndependent ℝ ![u, v] := (show ((fun a : {a : Fin 4 // a ≠ i} ↦
      T.points a -ᵥ T.points i) ∘ f) = ![u, v] from funext fun a ↦ by fin_cases a <;> rfl) ▸
    hlin.comp f fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [f, hjk, hjk.symm] at hab ⊢
  have hdet := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  rw [Matrix.det_fin_two] at hdet
  have hgram : ⟪u, v⟫ ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
    rw [real_inner_comm u v] at hdet; nlinarith
  have hdj := T.dist_pos_ne hij; have hdk := T.dist_pos_ne hik
  refine (sq_lt_one_iff_abs_lt_one _).mp ?_
  rw [edgeCos_def, div_pow, div_lt_one (by positivity), mul_pow, dist_comm (T.points i),
    dist_comm (T.points i), dist_eq_norm_vsub V, dist_eq_norm_vsub V]; exact hgram

/-- For pairwise distinct `i, j, k : Fin 4`, `0 < 1 - T.edgeCos i j k ^ 2`. -/
theorem one_sub_edgeCos_sq_pos (T : Affine.Simplex ℝ P 3) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 0 < 1 - T.edgeCos i j k ^ 2 := by
  have h := abs_lt.mp (T.abs_edgeCos_lt_one hij hik hjk); nlinarith

private lemma det_gram_zero (T : Affine.Simplex ℝ P 3) :
    (Matrix.gram ℝ (fun a : Fin 3 ↦ T.points a.succ -ᵥ T.points 0)).det = (6 * T.volume) ^ 2 := by
  have hg := det_gram_eq_factorial_mul_volume_sq T; norm_num [Nat.factorial] at hg; exact hg

private lemma edgeCos_gramDet_zero (T : Affine.Simplex ℝ P 3) :
    1 - T.edgeCos 0 1 2 ^ 2 - T.edgeCos 0 1 3 ^ 2 - T.edgeCos 0 2 3 ^ 2 +
        2 * T.edgeCos 0 1 2 * T.edgeCos 0 1 3 * T.edgeCos 0 2 3 =
      (6 * T.volume / (dist (T.points 0) (T.points 1) * dist (T.points 0) (T.points 2) *
        dist (T.points 0) (T.points 3))) ^ 2 := by
  let l : Fin 3 → ℝ := fun a ↦ dist (T.points 0) (T.points a.succ)
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ T.edgeCos 0 a.succ b.succ
  have hl (a : Fin 3) : l a ≠ 0 := (T.dist_pos_ne (Fin.succ_ne_zero a).symm).ne'
  have hMC : Matrix.gram ℝ (fun a : Fin 3 ↦ T.points a.succ -ᵥ T.points 0) =
      Matrix.diagonal l * C * Matrix.diagonal l := by
    ext a b; simp only [C, Matrix.gram_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, edgeCos_def]
    have ha := hl a; have hb := hl b; dsimp [l] at ha hb ⊢; field_simp
  have hC_diag (a : Fin 3) : C a a = 1 := T.edgeCos_self (Fin.succ_ne_zero a).symm
  have hC_symm (a b : Fin 3) : C a b = C b a := T.edgeCos_comm 0 a.succ b.succ
  have hC_det : C.det = 1 - T.edgeCos 0 1 2 ^ 2 - T.edgeCos 0 1 3 ^ 2 - T.edgeCos 0 2 3 ^ 2 +
      2 * T.edgeCos 0 1 2 * T.edgeCos 0 1 3 * T.edgeCos 0 2 3 := by
    rw [Matrix.det_fin_three, hC_diag 0, hC_diag 1, hC_diag 2, hC_symm 1 0, hC_symm 2 0,
      hC_symm 2 1]; dsimp [C]; ring
  have hprod : (l 0 * l 1 * l 2) ^ 2 * C.det = (6 * T.volume) ^ 2 := by
    rw [← det_gram_zero T, hMC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_three]; ring
  rw [← hC_det]; change _ = (6 * T.volume / (l 0 * l 1 * l 2)) ^ 2
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (hl 0) (hl 1)) (hl 2)))]
  linarith

private lemma cos_edgeDihedralAngle_zero_one (T : Affine.Simplex ℝ P 3) :
    Real.cos (T.edgeDihedralAngle 0 1) = (T.edgeCos 0 2 3 - T.edgeCos 0 1 2 * T.edgeCos 0 1 3) /
      Real.sqrt ((1 - T.edgeCos 0 1 2 ^ 2) * (1 - T.edgeCos 0 1 3 ^ 2)) := by
  let u : Fin 3 → V := fun a ↦ T.points a.succ -ᵥ T.points 0
  let l : Fin 3 → ℝ := fun a ↦ dist (T.points 0) (T.points a.succ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.gram ℝ u
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ T.edgeCos 0 a.succ b.succ
  have hl_ne (a : Fin 3) : l a ≠ 0 := (T.dist_pos_ne (Fin.succ_ne_zero a).symm).ne'
  have hM_entry (a b : Fin 3) : M a b = l a * l b * C a b := by
    simp only [M, C, Matrix.gram_apply, Matrix.of_apply, edgeCos_def]
    have ha := hl_ne a; have hb := hl_ne b; dsimp [u, l] at ha hb ⊢; field_simp
  have hexpand (a : Fin 3) : ∃ c : Fin 3 → ℝ, ∑ b : Fin 3, c b • u b = T.barycentricGrad a.succ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (by rw [span_edgeVecs_eq_vectorSpan]; exact T.barycentricGrad_mem_vectorSpan a.succ)
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun a b ↦ Classical.choose (hexpand a) b
  have hA_sum (a : Fin 3) : ∑ b : Fin 3, A a b • u b = T.barycentricGrad a.succ :=
    Classical.choose_spec (hexpand a)
  have hdual (a b : Fin 3) : ⟪T.barycentricGrad a.succ, u b⟫ = if a = b then 1 else 0 := by
    change ⟪T.barycentricGrad a.succ, T.points b.succ -ᵥ T.points 0⟫ = _
    rw [inner_barycentricGrad_vsub_points]
    simp [Fin.succ_inj, (Fin.succ_ne_zero a).symm, eq_comm]
  have hAM : A * M = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.one_apply, M, Matrix.gram_apply]
    simp_rw [← real_inner_smul_left, ← sum_inner, hA_sum, hdual]
  have hMA : M.det • A = M.adjugate := by
    symm; rw [← Matrix.one_mul M.adjugate, ← hAM, Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one]
  have hdet_inner (a b : Fin 3) :
      M.det * ⟪T.barycentricGrad a.succ, T.barycentricGrad b.succ⟫ = M.adjugate b a := by
    rw [show ⟪T.barycentricGrad a.succ, T.barycentricGrad b.succ⟫ = A b a by
      rw [← hA_sum b, inner_sum]; simp [real_inner_smul_right, hdual],
      ← smul_eq_mul, ← Matrix.smul_apply, hMA]
  have hM_det_pos : 0 < M.det := by rw [det_gram_zero T]; positivity
  have hC_diag (a : Fin 3) : C a a = 1 := T.edgeCos_self (Fin.succ_ne_zero a).symm
  have hC_symm (a b : Fin 3) : C a b = C b a := T.edgeCos_comm 0 a.succ b.succ
  have hadj (a b : Fin 3) : M.adjugate b a = (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
      (M (a.succAbove 0) (b.succAbove 0) * M (a.succAbove 1) (b.succAbove 1) -
        M (a.succAbove 0) (b.succAbove 1) * M (a.succAbove 1) (b.succAbove 0)) := by
    rw [← Matrix.cofactor_apply, Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_two]; rfl
  have hs10 : (1 : Fin 3).succAbove 0 = 0 := rfl; have hs11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have hs20 : (2 : Fin 3).succAbove 0 = 0 := rfl; have hs21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have h12 : M.det * ⟪T.barycentricGrad 2, T.barycentricGrad 3⟫ =
      -(l 0 ^ 2 * l 1 * l 2 * (C 1 2 - C 0 1 * C 0 2)) := by
    have ha := hdet_inner 1 2; rw [hadj 1 2, hs10, hs11, hs20, hs21] at ha
    simp only [hM_entry, hC_diag 0, hC_symm 2 0, hC_symm 2 1] at ha; norm_num at ha; linarith
  have hnorm2 : M.det * ‖T.barycentricGrad 2‖ ^ 2 = l 0 ^ 2 * l 2 ^ 2 * (1 - C 0 2 ^ 2) := by
    have ha := hdet_inner 1 1; rw [real_inner_self_eq_norm_sq, hadj 1 1, hs10, hs11] at ha
    simp only [hM_entry, hC_diag 0, hC_diag 2, hC_symm 2 0] at ha; norm_num at ha; linarith
  have hnorm3 : M.det * ‖T.barycentricGrad 3‖ ^ 2 = l 0 ^ 2 * l 1 ^ 2 * (1 - C 0 1 ^ 2) := by
    have ha := hdet_inner 2 2; rw [real_inner_self_eq_norm_sq, hadj 2 2, hs20, hs21] at ha
    simp only [hM_entry, hC_diag 0, hC_diag 1, hC_symm 1 0] at ha; norm_num at ha; linarith
  have hpos1 : 0 < 1 - C 0 1 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have hpos2 : 0 < 1 - C 0 2 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have hden_eq : M.det * (‖T.barycentricGrad 2‖ * ‖T.barycentricGrad 3‖) =
      l 0 ^ 2 * l 1 * l 2 * Real.sqrt ((1 - C 0 1 ^ 2) * (1 - C 0 2 ^ 2)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [show (M.det * (‖T.barycentricGrad 2‖ * ‖T.barycentricGrad 3‖)) ^ 2 =
          (M.det * ‖T.barycentricGrad 2‖ ^ 2) * (M.det * ‖T.barycentricGrad 3‖ ^ 2) by ring,
      hnorm2, hnorm3, mul_pow, Real.sq_sqrt (mul_nonneg hpos1.le hpos2.le)]; ring
  change Real.cos (T.edgeDihedralAngle 0 1) =
    (C 1 2 - C 0 1 * C 0 2) / Real.sqrt ((1 - C 0 1 ^ 2) * (1 - C 0 2 ^ 2))
  rw [T.edgeDihedralAngle_eq_dihedralAngle (k := 2) (l := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), cos_dihedralAngle,
    div_eq_div_iff (mul_ne_zero (norm_ne_zero_iff.mpr (T.barycentricGrad_ne_zero 2))
      (norm_ne_zero_iff.mpr (T.barycentricGrad_ne_zero 3)))
      (Real.sqrt_pos.mpr (mul_pos hpos1 hpos2)).ne']
  refine (mul_left_inj' hM_det_pos.ne').mp ?_
  linear_combination -(Real.sqrt ((1 - C 0 1 ^ 2) * (1 - C 0 2 ^ 2))) * h12 -
    (C 1 2 - C 0 1 * C 0 2) * hden_eq

private lemma sin_edgeDihedralAngle_zero_one (T : Affine.Simplex ℝ P 3) :
    Real.sin (T.edgeDihedralAngle 0 1) = (6 * T.volume / (dist (T.points 0) (T.points 1) *
      dist (T.points 0) (T.points 2) * dist (T.points 0) (T.points 3))) /
        Real.sqrt ((1 - T.edgeCos 0 1 2 ^ 2) * (1 - T.edgeCos 0 1 3 ^ 2)) := by
  let c12 := T.edgeCos 0 1 2; let c13 := T.edgeCos 0 1 3; let c23 := T.edgeCos 0 2 3
  let W := 6 * T.volume / (dist (T.points 0) (T.points 1) * dist (T.points 0) (T.points 2) *
    dist (T.points 0) (T.points 3))
  have hc12 : 0 < 1 - c12 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have hc13 : 0 < 1 - c13 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have hW : 0 < W := div_pos (mul_pos (by norm_num) T.volume_pos)
    (mul_pos (mul_pos (T.dist_pos_ne (by decide)) (T.dist_pos_ne (by decide)))
      (T.dist_pos_ne (by decide)))
  refine (sq_eq_sq₀ (T.sin_edgeDihedralAngle_pos (by decide)).le
    (div_pos hW (Real.sqrt_pos.mpr (mul_pos hc12 hc13))).le).mp ?_
  rw [Real.sin_sq, T.cos_edgeDihedralAngle_zero_one, div_pow, Real.sq_sqrt (mul_pos hc12 hc13).le,
    one_sub_div (mul_pos hc12 hc13).ne', div_pow, Real.sq_sqrt (mul_pos hc12 hc13).le]
  congr 1; change (1 - c12 ^ 2) * (1 - c13 ^ 2) - (c23 - c12 * c13) ^ 2 = W ^ 2
  rw [← T.edgeCos_gramDet_zero]; ring

/-- **Vertex Gram-determinant formula.** For pairwise distinct vertices `i, j, k, l`, the `3 × 3`
cosine Gram determinant at `i` equals `(6 * T.volume / (l_{ij} * l_{ik} * l_{il}))^2`. -/
theorem edgeCos_gramDet_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    1 - T.edgeCos i j k ^ 2 - T.edgeCos i j l ^ 2 - T.edgeCos i k l ^ 2 +
        2 * T.edgeCos i j k * T.edgeCos i j l * T.edgeCos i k l =
      (6 * T.volume / (dist (T.points i) (T.points j) * dist (T.points i) (T.points k) *
        dist (T.points i) (T.points l))) ^ 2 := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  simpa [show e 0 = i from rfl, show e 1 = j from rfl, show e 2 = k from rfl,
    show e 3 = l from rfl] using (T.reindex e.symm).edgeCos_gramDet_zero

/-- **Spherical cosine law at a tetrahedral vertex.** For pairwise distinct `i, j, k, l`,
`cos α_{ij} = (c_{i;kl} - c_{i;jk} c_{i;jl}) / √((1 - c_{i;jk}^2)(1 - c_{i;jl}^2))`. -/
theorem cos_edgeDihedralAngle_eq_edgeCos (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.cos (T.edgeDihedralAngle i j) =
      (T.edgeCos i k l - T.edgeCos i j k * T.edgeCos i j l) /
        Real.sqrt ((1 - T.edgeCos i j k ^ 2) * (1 - T.edgeCos i j l ^ 2)) := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  simpa [show e 0 = i from rfl, show e 1 = j from rfl, show e 2 = k from rfl,
    show e 3 = l from rfl] using (T.reindex e.symm).cos_edgeDihedralAngle_zero_one

/-- **Spherical sine formula at a tetrahedral vertex.** For pairwise distinct `i, j, k, l`,
`sin α_{ij} = W_i / √((1 - c_{i;jk}^2)(1 - c_{i;jl}^2))`. -/
theorem sin_edgeDihedralAngle_eq_edgeCos (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.sin (T.edgeDihedralAngle i j) =
      (6 * T.volume / (dist (T.points i) (T.points j) * dist (T.points i) (T.points k) *
        dist (T.points i) (T.points l))) /
        Real.sqrt ((1 - T.edgeCos i j k ^ 2) * (1 - T.edgeCos i j l ^ 2)) := by
  let e := permOfDistinct hij hik hil hjk hjl hkl
  simpa [show e 0 = i from rfl, show e 1 = j from rfl, show e 2 = k from rfl,
    show e 3 = l from rfl] using (T.reindex e.symm).sin_edgeDihedralAngle_zero_one

/-- Key trigonometric inequality at vertex `i`: `cos (α_{ij} + α_{ik}) + cos α_{il} < 0`. -/
theorem cos_edgeDihedralAngle_add_add_cos_lt_zero (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.cos (T.edgeDihedralAngle i j + T.edgeDihedralAngle i k) +
      Real.cos (T.edgeDihedralAngle i l) < 0 := by
  let x := T.edgeCos i k l; let y := T.edgeCos i j l; let z := T.edgeCos i j k
  let W := 6 * T.volume / (dist (T.points i) (T.points j) * dist (T.points i) (T.points k) *
    dist (T.points i) (T.points l))
  have hx := T.one_sub_edgeCos_sq_pos hik hil hkl; have hy := T.one_sub_edgeCos_sq_pos hij hil hjl
  have hz := T.one_sub_edgeCos_sq_pos hij hik hjk
  have hz1 : 0 < 1 + z := by linarith [(abs_lt.mp (T.abs_edgeCos_lt_one hij hik hjk)).1]
  have hW : 0 < W := div_pos (mul_pos (by norm_num) T.volume_pos)
    (mul_pos (mul_pos (T.dist_pos_ne hij) (T.dist_pos_ne hik)) (T.dist_pos_ne hil))
  have hcosA := T.cos_edgeDihedralAngle_eq_edgeCos hij hik hil hjk hjl hkl
  have hsinA := T.sin_edgeDihedralAngle_eq_edgeCos hij hik hil hjk hjl hkl
  have hcosB := T.cos_edgeDihedralAngle_eq_edgeCos hik hij hil hjk.symm hkl hjl
  have hsinB := T.sin_edgeDihedralAngle_eq_edgeCos hik hij hil hjk.symm hkl hjl
  have hcosC := T.cos_edgeDihedralAngle_eq_edgeCos hil hij hik hjl.symm hkl.symm hjk
  rw [T.edgeCos_comm i k j] at hcosB
  rw [T.edgeCos_comm i k j, mul_comm (dist (T.points i) (T.points k))] at hsinB
  rw [T.edgeCos_comm i l j, T.edgeCos_comm i l k] at hcosC
  have hgram := T.edgeCos_gramDet_eq hij hik hil hjk hjl hkl
  change 1 - z ^ 2 - y ^ 2 - x ^ 2 + 2 * z * y * x = W ^ 2 at hgram
  have hprod_sqrt : Real.sqrt ((1 - z ^ 2) * (1 - y ^ 2)) *
      Real.sqrt ((1 - z ^ 2) * (1 - x ^ 2)) =
      (1 - z ^ 2) * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [← Real.sqrt_mul (mul_nonneg hz.le hy.le), show (1 - z ^ 2) * (1 - y ^ 2) *
        ((1 - z ^ 2) * (1 - x ^ 2)) = (1 - z ^ 2) ^ 2 * ((1 - x ^ 2) * (1 - y ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le]
  rw [show Real.cos (T.edgeDihedralAngle i j + T.edgeDihedralAngle i k) +
      Real.cos (T.edgeDihedralAngle i l) =
      -(W ^ 2) / ((1 + z) * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2))) from ?_]
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hW))
      (mul_pos hz1 (Real.sqrt_pos.mpr (mul_pos hx hy)))
  rw [Real.cos_add, hcosA, hsinA, hcosB, hsinB, hcosC, mul_comm (1 - y ^ 2) (1 - x ^ 2),
    div_mul_div_comm, div_mul_div_comm, hprod_sqrt, ← sub_div,
    eq_div_iff (mul_ne_zero hz1.ne' (Real.sqrt_pos.mpr (mul_pos hx hy)).ne')]
  have hnum : (x - z * y) * (y - z * x) - W ^ 2 + (1 - z ^ 2) * (z - y * x) =
      -(1 - z) * W ^ 2 := by rw [← hgram]; ring
  dsimp only [x, y, z, W] at *; field_simp; linear_combination (1 + z) * hnum

/-- **Spherical triangle excess positivity.** At every vertex `i`, `0 < T.solidAngle i`. -/
theorem solidAngle_pos (T : Affine.Simplex ℝ P 3) (i : Fin 4) : 0 < T.solidAngle i := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  rw [solidAngle_def, T.vertexDihedralSum_eq_add hij hik hil hjk hjl hkl]
  have hA := T.edgeDihedralAngle_pos hij; have hB := T.edgeDihedralAngle_pos hik
  have hC := T.edgeDihedralAngle_pos hil; have hClt := T.edgeDihedralAngle_lt_pi i l
  have hlt := T.cos_edgeDihedralAngle_add_add_cos_lt_zero hij hik hil hjk hjl hkl
  rw [Real.cos_add_cos] at hlt; by_contra hle; push Not at hle
  let s := T.edgeDihedralAngle i j + T.edgeDihedralAngle i k; let c := T.edgeDihedralAngle i l
  have h1 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := (s + c) / 2)
    (by linarith [Real.pi_pos]) (by linarith)
  have h2 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := (s - c) / 2)
    (by linarith) (by linarith)
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2]

/-- **Spherical triangle inequality.** For pairwise distinct `i, j, k, l`,
`T.edgeDihedralAngle i j + T.edgeDihedralAngle i k - T.edgeDihedralAngle i l < π`. -/
theorem edgeDihedralAngle_add_sub_lt_pi (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.edgeDihedralAngle i j + T.edgeDihedralAngle i k - T.edgeDihedralAngle i l < Real.pi := by
  have hAlt := T.edgeDihedralAngle_lt_pi i j; have hBlt := T.edgeDihedralAngle_lt_pi i k
  have hC := T.edgeDihedralAngle_pos hil; have hClt := T.edgeDihedralAngle_lt_pi i l
  have hlt := T.cos_edgeDihedralAngle_add_add_cos_lt_zero hij hik hil hjk hjl hkl
  rw [Real.cos_add_cos] at hlt; by_contra hge; push Not at hge
  let s := T.edgeDihedralAngle i j + T.edgeDihedralAngle i k; let c := T.edgeDihedralAngle i l
  have h1 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := (s + c) / 2) (by linarith) (by linarith)
  have h2 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := (s - c) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  linarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]

/-- The solid angle at every vertex of a nondegenerate tetrahedron is strictly less than `2π`. -/
theorem solidAngle_lt_two_pi (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    T.solidAngle i < 2 * Real.pi := by
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ := exists_compl_triple i
  rw [solidAngle_def, T.vertexDihedralSum_eq_add hij hik hil hjk hjl hkl]
  linarith [T.edgeDihedralAngle_lt_pi i j, T.edgeDihedralAngle_lt_pi i k,
    T.edgeDihedralAngle_lt_pi i l]

end VertexGramAndSpherical

/-! ### 3. Cayley–Menger–Wolstenholme cofactor identity and cosine/sine sum-difference formulas -/

section WolstenholmeIdentities

/-- Reindexing a simplex permutes opposite-face volumes by `e.symm`. -/
theorem faceOpposite_volume_reindex {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (n + 1)) (i : Fin (n + 1)) :
    ((s.reindex e).faceOpposite i).volume = (s.faceOpposite (e.symm i)).volume := by
  have h1 := norm_barycentricGrad_eq_faceOpposite_volume_div (s.reindex e) i
  have h2 := norm_barycentricGrad_eq_faceOpposite_volume_div s (e.symm i)
  rw [barycentricGrad_reindex, volume_reindex] at h1
  exact (div_left_inj₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
    s.volume_pos.ne')).mp (h1.symm.trans h2)

/-- Reindexing vertices permutes tetrahedral Cayley–Menger cofactors by `e.symm`. -/
@[simp]
theorem cayleyMengerCofactor_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4)
    (k l : Fin 4) : (T.reindex e).cayleyMengerCofactor k l =
      T.cayleyMengerCofactor (e.symm k) (e.symm l) := by
  rw [cayleyMengerCofactor_eq_cofactor, cayleyMengerCofactor_eq_cofactor,
    cayleyMengerMatrix_reindex, Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply,
    cayleyMengerReindexEquiv_castSucc, cayleyMengerReindexEquiv_castSucc]

/-- Reindexing vertices permutes tetrahedral Cayley–Menger face minors by `e.symm`. -/
@[simp]
theorem cayleyMengerFaceMinor_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (l : Fin 4) :
    (T.reindex e).cayleyMengerFaceMinor l = T.cayleyMengerFaceMinor (e.symm l) := by
  rw [← cayleyMengerCofactor_self, ← cayleyMengerCofactor_self, cayleyMengerCofactor_reindex]

/-- **Cayley–Menger–Wolstenholme cofactor identity.** For pairwise distinct `i, j, k, l`,
`8 * (D_{kl} * D_{ij} + D * (l_{ij}^2 + l_{kl}^2)) = (∑_m D_m)^2 - 2 * ∑_m D_m^2`. -/
theorem cayleyMengerCofactor_mul_add_det_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    8 * (T.cayleyMengerCofactor k l * T.cayleyMengerCofactor i j + T.cayleyMengerDet *
        (dist (T.points i) (T.points j) ^ 2 + dist (T.points k) (T.points l) ^ 2)) =
      (∑ m : Fin 4, T.cayleyMengerFaceMinor m) ^ 2 -
        2 * ∑ m : Fin 4, T.cayleyMengerFaceMinor m ^ 2 := by
  have hsum_g : T.barycentricGrad i + T.barycentricGrad j =
      -(T.barycentricGrad k + T.barycentricGrad l) := by
    have h0 := T.sum_barycentricGrad; rw [sum_univ_of_distinct hij hik hil hjk hjl hkl] at h0
    exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h0)
  have hnorm_sq := congrArg (‖·‖ ^ 2) hsum_g
  rw [norm_neg, norm_add_pow_two_real, norm_add_pow_two_real] at hnorm_sq
  have hlin : T.cayleyMengerFaceMinor i + 2 * T.cayleyMengerCofactor i j +
        T.cayleyMengerFaceMinor j = T.cayleyMengerFaceMinor k +
      2 * T.cayleyMengerCofactor k l + T.cayleyMengerFaceMinor l := by
    simp only [← cayleyMengerCofactor_self, cayleyMengerCofactor_eq_cofactor,
      cayleyMengerMatrix_cofactor_eq_neg_half_det_mul_inner, real_inner_self_eq_norm_sq]
    linarith [congrArg (fun t ↦ -(1 / 2 : ℝ) * T.cayleyMengerDet * t) hnorm_sq]
  have hj1 := T.cayleyMengerFaceMinor_mul_eq_cofactor_sq_add hij hik hil hjk hjl hkl
  have hj2 :=
    T.cayleyMengerFaceMinor_mul_eq_cofactor_sq_add hkl hik.symm hjk.symm hil.symm hjl.symm hij
  rw [sum_univ_of_distinct hij hik hil hjk hjl hkl T.cayleyMengerFaceMinor,
    sum_univ_of_distinct hij hik hil hjk hjl hkl (fun m ↦ T.cayleyMengerFaceMinor m ^ 2)]
  have hsq := congrArg (· ^ 2) (show T.cayleyMengerFaceMinor i + T.cayleyMengerFaceMinor j -
    T.cayleyMengerFaceMinor k - T.cayleyMengerFaceMinor l =
    2 * (T.cayleyMengerCofactor k l - T.cayleyMengerCofactor i j) by linarith)
  linear_combination -4 * hj1 - 4 * hj2 + hsq

/-- The Wolstenholme scale factor `16 * (∏_m Δ_m) / (9 * V^2)` of a tetrahedron `T`. -/
noncomputable def wolstenholmeScale (T : Affine.Simplex ℝ P 3) : ℝ :=
  16 * (∏ m : Fin 4, (T.faceOpposite m).volume) / (9 * T.volume ^ 2)

/-- Definitional unfolding of `Affine.Simplex.wolstenholmeScale`. -/
theorem wolstenholmeScale_def (T : Affine.Simplex ℝ P 3) :
    T.wolstenholmeScale = 16 * (∏ m : Fin 4, (T.faceOpposite m).volume) / (9 * T.volume ^ 2) := by
  rw [wolstenholmeScale]

/-- The Wolstenholme scale factor of a nondegenerate tetrahedron is strictly positive. -/
theorem wolstenholmeScale_pos (T : Affine.Simplex ℝ P 3) : 0 < T.wolstenholmeScale := by
  have hp (m : Fin 4) := (T.faceOpposite m).volume_pos; have hv := T.volume_pos
  rw [wolstenholmeScale_def]; positivity

@[simp]
theorem wolstenholmeScale_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) :
    (T.map f.toAffineMap f.injective).wolstenholmeScale = T.wolstenholmeScale := by
  simp [wolstenholmeScale_def]

@[simp]
theorem wolstenholmeScale_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).wolstenholmeScale = T.wolstenholmeScale := by
  rw [wolstenholmeScale_def, wolstenholmeScale_def, volume_reindex]
  simp_rw [faceOpposite_volume_reindex]
  rw [Fintype.prod_equiv e.symm _ (fun m ↦ (T.faceOpposite m).volume) fun _ ↦ rfl]

/-- The Wolstenholme shift invariant
`(Δ₀ + Δ₁ + Δ₂ + Δ₃)(Δ₀ + Δ₁ - Δ₂ - Δ₃)(Δ₀ + Δ₂ - Δ₁ - Δ₃)(Δ₀ + Δ₃ - Δ₁ - Δ₂) / (9 V^2)`. -/
noncomputable def wolstenholmeShift (T : Affine.Simplex ℝ P 3) : ℝ :=
  let Δ : Fin 4 → ℝ := fun m ↦ (T.faceOpposite m).volume
  (Δ 0 + Δ 1 + Δ 2 + Δ 3) * (Δ 0 + Δ 1 - Δ 2 - Δ 3) *
    (Δ 0 + Δ 2 - Δ 1 - Δ 3) * (Δ 0 + Δ 3 - Δ 1 - Δ 2) / (9 * T.volume ^ 2)

/-- Definitional unfolding of `Affine.Simplex.wolstenholmeShift`. -/
theorem wolstenholmeShift_def (T : Affine.Simplex ℝ P 3) :
    T.wolstenholmeShift =
      let Δ : Fin 4 → ℝ := fun m ↦ (T.faceOpposite m).volume
      (Δ 0 + Δ 1 + Δ 2 + Δ 3) * (Δ 0 + Δ 1 - Δ 2 - Δ 3) *
        (Δ 0 + Δ 2 - Δ 1 - Δ 3) * (Δ 0 + Δ 3 - Δ 1 - Δ 2) / (9 * T.volume ^ 2) := by
  rw [wolstenholmeShift]

private lemma wolstenholmeShift_eq_symm (T : Affine.Simplex ℝ P 3) :
    T.wolstenholmeShift = (8 * (∏ m : Fin 4, (T.faceOpposite m).volume) +
      2 * (∑ m : Fin 4, (T.faceOpposite m).volume ^ 4) -
      (∑ m : Fin 4, (T.faceOpposite m).volume ^ 2) ^ 2) / (9 * T.volume ^ 2) := by
  rw [wolstenholmeShift_def, Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring

@[simp]
theorem wolstenholmeShift_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) :
    (T.map f.toAffineMap f.injective).wolstenholmeShift = T.wolstenholmeShift := by
  simp [wolstenholmeShift_def]

@[simp]
theorem wolstenholmeShift_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).wolstenholmeShift = T.wolstenholmeShift := by
  rw [wolstenholmeShift_eq_symm, wolstenholmeShift_eq_symm, volume_reindex]
  simp_rw [faceOpposite_volume_reindex]
  rw [Fintype.prod_equiv e.symm _ (fun m ↦ (T.faceOpposite m).volume) (fun _ ↦ rfl),
    Fintype.sum_equiv e.symm _ (fun m ↦ (T.faceOpposite m).volume ^ 4) (fun _ ↦ rfl),
    Fintype.sum_equiv e.symm _ (fun m ↦ (T.faceOpposite m).volume ^ 2) (fun _ ↦ rfl)]

/-- The Wolstenholme shift vanishes iff the four face areas split into two pairs of equal sum. -/
theorem wolstenholmeShift_eq_zero_iff (T : Affine.Simplex ℝ P 3) :
    T.wolstenholmeShift = 0 ↔
      (T.faceOpposite 0).volume + (T.faceOpposite 1).volume =
          (T.faceOpposite 2).volume + (T.faceOpposite 3).volume ∨
        (T.faceOpposite 0).volume + (T.faceOpposite 2).volume =
          (T.faceOpposite 1).volume + (T.faceOpposite 3).volume ∨
        (T.faceOpposite 0).volume + (T.faceOpposite 3).volume =
          (T.faceOpposite 1).volume + (T.faceOpposite 2).volume := by
  rw [wolstenholmeShift_def]
  have hv : 9 * T.volume ^ 2 ≠ 0 := by have := T.volume_pos; positivity
  have hp (m : Fin 4) := (T.faceOpposite m).volume_pos
  have hsum : 0 < (T.faceOpposite 0).volume + (T.faceOpposite 1).volume +
      (T.faceOpposite 2).volume + (T.faceOpposite 3).volume := by positivity
  rw [div_eq_zero_iff, or_iff_left hv, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hsum.ne', or_assoc]
  simp only [sub_sub, sub_eq_zero]

private lemma cos_edgeDihedralAngle_eq_cofactor_div (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.cos (T.edgeDihedralAngle i j) = T.cayleyMengerCofactor k l /
      (16 * (T.faceOpposite k).volume * (T.faceOpposite l).volume) := by
  have hk := (T.faceOpposite k).volume_pos; have hl := (T.faceOpposite l).volume_pos
  rw [T.edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl,
    cos_dihedralAngle_eq_cayleyMengerCofactor_div,
    cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq,
    cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq,
    show (-16 * (T.faceOpposite k).volume ^ 2) * (-16 * (T.faceOpposite l).volume ^ 2) =
      (16 * (T.faceOpposite k).volume * (T.faceOpposite l).volume) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private lemma sin_edgeDihedralAngle_eq_volume_div (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.sin (T.edgeDihedralAngle i j) = 3 * dist (T.points i) (T.points j) * T.volume /
      (2 * (T.faceOpposite k).volume * (T.faceOpposite l).volume) := by
  have hv := T.tetrahedron_volume_eq_mul_sin_dihedralAngle hij hik hil hjk hjl hkl
  rw [← T.edgeDihedralAngle_eq_dihedralAngle hij hik hil hjk hjl hkl] at hv
  have ha := (T.dist_pos_ne hij).ne'
  have hk := (T.faceOpposite k).volume_pos; have hl := (T.faceOpposite l).volume_pos
  rw [eq_div_iff (by positivity), hv]; field_simp

private lemma wolstenholme_cos_identity (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (dist (T.points i) (T.points j) + s * dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift = (T.wolstenholmeScale / 2) *
      (1 - (Real.cos (T.edgeDihedralAngle i j) * Real.cos (T.edgeDihedralAngle k l) -
        s * (Real.sin (T.edgeDihedralAngle i j) * Real.sin (T.edgeDihedralAngle k l)))) := by
  let Δ : Fin 4 → ℝ := fun m ↦ (T.faceOpposite m).volume
  let a := dist (T.points i) (T.points j); let b := dist (T.points k) (T.points l)
  have hjac := T.cayleyMengerCofactor_mul_add_det_eq hij hik hil hjk hjl hkl
  rw [sum_univ_of_distinct hij hik hil hjk hjl hkl T.cayleyMengerFaceMinor,
    sum_univ_of_distinct hij hik hil hjk hjl hkl (fun m ↦ T.cayleyMengerFaceMinor m ^ 2),
    cayleyMengerDet_three] at hjac
  simp only [cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq] at hjac
  have hjac_simpl : T.cayleyMengerCofactor k l * T.cayleyMengerCofactor i j +
      288 * T.volume ^ 2 * (a ^ 2 + b ^ 2) = 32 * (Δ i ^ 2 + Δ j ^ 2 + Δ k ^ 2 + Δ l ^ 2) ^ 2 -
        64 * (Δ i ^ 4 + Δ j ^ 4 + Δ k ^ 4 + Δ l ^ 4) := by dsimp [a, b, Δ] at *; linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have hp (m : Fin 4) := (T.faceOpposite m).volume_pos; have hv := T.volume_pos
  rw [wolstenholmeScale_def, wolstenholmeShift_eq_symm,
    prod_univ_of_distinct hij hik hil hjk hjl hkl (fun m ↦ (T.faceOpposite m).volume),
    sum_univ_of_distinct hij hik hil hjk hjl hkl (fun m ↦ (T.faceOpposite m).volume ^ 4),
    sum_univ_of_distinct hij hik hil hjk hjl hkl (fun m ↦ (T.faceOpposite m).volume ^ 2),
    T.cos_edgeDihedralAngle_eq_cofactor_div hij hik hil hjk hjl hkl,
    T.cos_edgeDihedralAngle_eq_cofactor_div hkl hik.symm hjk.symm hil.symm hjl.symm hij,
    T.sin_edgeDihedralAngle_eq_volume_div hij hik hil hjk hjl hkl,
    T.sin_edgeDihedralAngle_eq_volume_div hkl hik.symm hjk.symm hil.symm hjl.symm hij]
  dsimp [a, b, Δ] at *; field_simp
  linear_combination 4 * hjac_simpl + 1152 * b ^ 2 * T.volume ^ 2 * hs2

/-- **Wolstenholme's cosine sum identity.** -/
theorem cos_edgeDihedralAngle_add_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) + dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift = (T.wolstenholmeScale / 2) *
      (1 - Real.cos (T.edgeDihedralAngle i j + T.edgeDihedralAngle k l)) := by
  simpa [Real.cos_add] using T.wolstenholme_cos_identity hij hik hil hjk hjl hkl 1 (Or.inl rfl)

/-- **Wolstenholme's cosine difference identity.** -/
theorem cos_edgeDihedralAngle_sub_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift = (T.wolstenholmeScale / 2) *
      (1 - Real.cos (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l)) := by
  have h := T.wolstenholme_cos_identity hij hik hil hjk hjl hkl (-1) (Or.inr rfl)
  rw [Real.cos_sub]; convert h using 2 <;> ring

/-- **Wolstenholme's half-angle sine sum formula.** -/
theorem sq_edge_add_wolstenholmeShift_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) + dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift = T.wolstenholmeScale *
      Real.sin ((T.edgeDihedralAngle i j + T.edgeDihedralAngle k l) / 2) ^ 2 := by
  rw [T.cos_edgeDihedralAngle_add_eq hij hik hil hjk hjl hkl, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ two_ne_zero]; ring

/-- **Wolstenholme's half-angle sine difference formula.** -/
theorem sq_edge_sub_wolstenholmeShift_eq (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 +
        T.wolstenholmeShift = T.wolstenholmeScale *
      Real.sin ((T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) / 2) ^ 2 := by
  rw [T.cos_edgeDihedralAngle_sub_eq hij hik hil hjk hjl hkl, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ two_ne_zero]; ring

end WolstenholmeIdentities

end Affine.Simplex
