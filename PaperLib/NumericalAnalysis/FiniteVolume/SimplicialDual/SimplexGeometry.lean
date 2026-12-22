module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Directed-Area Vectors, Signed Volumes, and Median-Dual Faces of 2D/3D Simplices

Reusable Euclidean simplex geometry on canonical `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` carriers for node-centered finite-volume and edge-based discretizations:

* **2D triangles (`Simplex2D`)**: quarter-turn directed-area edge vectors (`edgeNormal2D`),
  outward directed-area vectors of faces opposite each vertex (`faceNormal2D`), signed area
  (`signedArea2D`), element centroid (`centroid2D`), edge midpoint (`midpoint2D`), median-dual face
  directed-area vector (`dualFaceNormal2D`), face-vector closure, the local directed-area
  decomposition $n_{jk}^E = \frac{1}{3}(n_j^E + \frac{1}{2} n_r^E)$, edge-reversal antisymmetry,
  the exact $\frac{1}{3} V_E$ median-dual sub-volume identity, and the divergence-theorem flux
  identity on a single triangle.
* **3D tetrahedra (`Simplex3D`)**: cross-product face directed-area vectors (`triNormal3D`),
  outward directed-area vectors of triangular faces opposite each vertex (`faceNormal3D`) and their
  explicit cross-product representations (`two_smul_faceNormal3D_fst`,
  `two_smul_faceNormal3D_snd`), signed volume (`signedVolume3D`), element centroid (`centroid3D`),
  face centroid (`faceCentroid3D`), edge midpoint (`midpoint3D`), the two triangular median-dual
  faces per edge (`dualFaceNormal3DL`, `dualFaceNormal3DR`, `dualFaceNormal3D`), Minkowski
  face-vector closure, the sub-tetrahedron face-normal identity
  `triNormal3D_midpoint_eq_six_smul_neg_dualFaceNormal3D`, the local directed-area decomposition
  $n_{jk}^{E,L} + n_{jk}^{E,R} = \frac{1}{6}(n_j^E + \frac{1}{2}(n_\ell^E + n_r^E))$,
  edge-reversal antisymmetry, coplanarity of the dual quadrilateral $(m, R, E, L)$, the exact
  $\frac{1}{4} V_E$ median-dual sub-volume identity, and the divergence-theorem flux identity on a
  single tetrahedron.
* **Concrete witnesses**: standard unit right triangle and unit right tetrahedron verifying strict
  positivity of signed volumes, nonzero directed-area vectors, and orientation-reversal sharpness.

## Main declarations

* `NumericalAnalysis.SimplicialDual.edgeNormal2D`, `NumericalAnalysis.SimplicialDual.signedArea2D`,
  `NumericalAnalysis.SimplicialDual.faceNormal2D`, `NumericalAnalysis.SimplicialDual.centroid2D`,
  `NumericalAnalysis.SimplicialDual.midpoint2D`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal2D`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal2D_eq_faceNormal2D`,
  `NumericalAnalysis.SimplicialDual.sum_faceNormal2D_eq_zero`,
  `NumericalAnalysis.SimplicialDual.dualVolume2D_eq_one_third_signedArea2D`.
* `NumericalAnalysis.SimplicialDual.triNormal3D`,
  `NumericalAnalysis.SimplicialDual.signedVolume3D`,
  `NumericalAnalysis.SimplicialDual.faceNormal3D`, `NumericalAnalysis.SimplicialDual.centroid3D`,
  `NumericalAnalysis.SimplicialDual.faceCentroid3D`,
  `NumericalAnalysis.SimplicialDual.midpoint3D`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal3DL`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal3DR`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal3D`,
  `NumericalAnalysis.SimplicialDual.two_smul_faceNormal3D_fst`,
  `NumericalAnalysis.SimplicialDual.two_smul_faceNormal3D_snd`,
  `NumericalAnalysis.SimplicialDual.triNormal3D_midpoint_eq_six_smul_neg_dualFaceNormal3D`,
  `NumericalAnalysis.SimplicialDual.triNormal3D_midpoint_eq_six_smul_dualFaceNormal3D`,
  `NumericalAnalysis.SimplicialDual.dualFaceNormal3D_eq_faceNormal3D`,
  `NumericalAnalysis.SimplicialDual.sum_faceNormal3D_eq_zero`,
  `NumericalAnalysis.SimplicialDual.dualQuad3D_coplanar`,
  `NumericalAnalysis.SimplicialDual.dualVolume3D_eq_one_fourth_signedVolume3D`.
* `NumericalAnalysis.SimplicialDual.unitTriangle2D`,
  `NumericalAnalysis.SimplicialDual.unitTetrahedron3D`.

## References

* Hiroaki Nishikawa, *An Efficient Implementation of Edge-Based Discretization without Forming
  Dual Control Volumes*, arXiv:2502.00778 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace Matrix

namespace NumericalAnalysis.SimplicialDual

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext c; fin_cases c
  · exact h0
  · exact h1

private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext c; fin_cases c
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Two-Dimensional Triangle Directed-Area Vectors and Median Duals -/

section Triangle2D

/-- Directed-area (length-weighted right-hand normal) vector of the oriented segment from `a` to
`b` in $\mathbb{R}^2$, given by $(b_1 - a_1, -(b_0 - a_0)) = (y_b - y_a, x_a - x_b)$.
For a counterclockwise triangle $(x_0, x_1, x_2)$, `edgeNormal2D x_0 x_1` points outward across the
edge $0 \to 1$. -/
noncomputable def edgeNormal2D (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b 1 - a 1, a 0 - b 0]

/-- Definitional unfolding of `edgeNormal2D`. -/
theorem edgeNormal2D_def (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeNormal2D a b = WithLp.toLp 2 ![b 1 - a 1, a 0 - b 0] := by rfl

@[simp, grind =] theorem edgeNormal2D_apply_zero (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeNormal2D a b 0 = b 1 - a 1 := by rfl

@[simp, grind =] theorem edgeNormal2D_apply_one (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeNormal2D a b 1 = a 0 - b 0 := by rfl

/-- Reversing an oriented 2D edge negates its directed-area vector. -/
theorem edgeNormal2D_swap (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeNormal2D b a = -edgeNormal2D a b := by
  apply ext_fin2 <;> simp

/-- An edge normal is orthogonal to the edge displacement vector `b - a`. -/
@[simp] theorem inner_sub_edgeNormal2D (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪b - a, edgeNormal2D a b⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, edgeNormal2D_apply_zero, edgeNormal2D_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Translation invariance of `edgeNormal2D`. -/
@[simp] theorem edgeNormal2D_add_right (a b v : EuclideanSpace ℝ (Fin 2)) :
    edgeNormal2D (a + v) (b + v) = edgeNormal2D a b := by
  apply ext_fin2
  · simp only [edgeNormal2D_apply_zero, PiLp.add_apply]; ring
  · simp only [edgeNormal2D_apply_one, PiLp.add_apply]; ring

/-- Midpoint of two points in $\mathbb{R}^2$. -/
noncomputable def midpoint2D (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((2 : ℝ)⁻¹) • (a + b)

/-- Definitional unfolding of `midpoint2D`. -/
theorem midpoint2D_def (a b : EuclideanSpace ℝ (Fin 2)) :
    midpoint2D a b = ((2 : ℝ)⁻¹) • (a + b) := by rfl

@[simp, grind =] theorem midpoint2D_apply (a b : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    midpoint2D a b i = (a i + b i) / 2 := by
  rw [midpoint2D_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, div_eq_inv_mul]

/-- Symmetry of `midpoint2D`. -/
theorem midpoint2D_comm (a b : EuclideanSpace ℝ (Fin 2)) : midpoint2D a b = midpoint2D b a := by
  ext i; simp only [midpoint2D_apply, add_comm]

/-- Geometric centroid of a 2D triangle given by vertices `(p 0, p 1, p 2)`. -/
noncomputable def centroid2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((3 : ℝ)⁻¹) • (p 0 + p 1 + p 2)

/-- Definitional unfolding of `centroid2D`. -/
theorem centroid2D_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    centroid2D p = ((3 : ℝ)⁻¹) • (p 0 + p 1 + p 2) := by rfl

@[simp, grind =] theorem centroid2D_apply (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    centroid2D p i = (p 0 i + p 1 i + p 2 i) / 3 := by
  rw [centroid2D_def, PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply, smul_eq_mul, div_eq_inv_mul]

/-- Signed area of an oriented triangle `(p 0, p 1, p 2)` in $\mathbb{R}^2$: positive for
counterclockwise orientation, negative for clockwise orientation. -/
noncomputable def signedArea2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) / 2

/-- Definitional unfolding of `signedArea2D`. -/
theorem signedArea2D_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    signedArea2D p =
      ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) / 2 := by rfl

/-- Outward directed-area vector of the face opposite vertex `i` in a positively oriented
(counterclockwise) triangle `p : Fin 3 → EuclideanSpace ℝ (Fin 2)`:
- opposite vertex `0` is the oriented edge `p 1 → p 2`;
- opposite vertex `1` is the oriented edge `p 2 → p 0`;
- opposite vertex `2` is the oriented edge `p 0 → p 1`. -/
noncomputable def faceNormal2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | ⟨0, _⟩ => edgeNormal2D (p 1) (p 2)
  | ⟨1, _⟩ => edgeNormal2D (p 2) (p 0)
  | ⟨2, _⟩ => edgeNormal2D (p 0) (p 1)

/-- Definitional unfolding of `faceNormal2D`. -/
theorem faceNormal2D_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    faceNormal2D p i =
      match i with
      | ⟨0, _⟩ => edgeNormal2D (p 1) (p 2)
      | ⟨1, _⟩ => edgeNormal2D (p 2) (p 0)
      | ⟨2, _⟩ => edgeNormal2D (p 0) (p 1) := by rfl

@[simp, grind =] theorem faceNormal2D_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    faceNormal2D p 0 = edgeNormal2D (p 1) (p 2) := by rfl

@[simp, grind =] theorem faceNormal2D_one (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    faceNormal2D p 1 = edgeNormal2D (p 2) (p 0) := by rfl

@[simp, grind =] theorem faceNormal2D_two (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    faceNormal2D p 2 = edgeNormal2D (p 0) (p 1) := by rfl

/-- **2D Minkowski / Gauss–Green face-vector closure**: the sum of the three outward directed-area
vectors of any triangle in $\mathbb{R}^2$ vanishes identically. -/
theorem sum_faceNormal2D_eq_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, faceNormal2D p i = 0 := by
  apply ext_fin2
  · rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.zero_apply, faceNormal2D_zero, faceNormal2D_one,
      faceNormal2D_two, edgeNormal2D_apply_zero]; ring
  · rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.zero_apply, faceNormal2D_zero, faceNormal2D_one,
      faceNormal2D_two, edgeNormal2D_apply_one]; ring

/-- Signed area expressed via any vertex and the outward normal of its opposite face:
for distinct `i ≠ j`, $\frac{1}{2} (p_j - p_i) \cdot n_i^E = V_E$. -/
theorem half_inner_sub_faceNormal2D_eq_signedArea2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {i j : Fin 3} (hij : i ≠ j) :
    ((2 : ℝ)⁻¹) * ⟪p j - p i, faceNormal2D p i⟫ = signedArea2D p := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (rw [PiLp.inner_apply, Fin.sum_univ_two, signedArea2D_def]
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two,
         PiLp.sub_apply, edgeNormal2D_apply_zero, edgeNormal2D_apply_one,
         RCLike.inner_apply, conj_trivial]
       ring)

/-- The face normal opposite vertex `i` is orthogonal to the edge connecting the other two
vertices `j` and `k`. -/
theorem inner_sub_faceNormal2D_eq_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) :
    ⟪p j - p k, faceNormal2D p i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hji
    | exact absurd rfl hki
    | (rw [PiLp.inner_apply, Fin.sum_univ_two]
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two,
         PiLp.sub_apply, edgeNormal2D_apply_zero, edgeNormal2D_apply_one,
         RCLike.inner_apply, conj_trivial]
       ring)

/-- The local median-dual face directed-area vector $n_{jk}^E$ inside a counterclockwise triangle
`p` associated with the oriented edge from local vertex `j` to local vertex `k` ($j \ne k$).
For a cyclic (counterclockwise) edge `(j, k)` (so the element centroid $x_E$ lies to the left of
$j \to k$), the dual face normal pointing from $j$ toward $k$ is
$\mathrm{edgeNormal2D}(x_m, x_E) = (y_E - y_m, x_m - x_E)$; for a clockwise edge `(k, j)` (so $x_E$
lies to the right of $k \to j$), it is
$\mathrm{edgeNormal2D}(x_E, x_m) = (y_m - y_E, x_E - x_m)$. -/
noncomputable def dualFaceNormal2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  match j, k with
  | ⟨0, _⟩, ⟨1, _⟩ => edgeNormal2D (midpoint2D (p 0) (p 1)) (centroid2D p)
  | ⟨1, _⟩, ⟨2, _⟩ => edgeNormal2D (midpoint2D (p 1) (p 2)) (centroid2D p)
  | ⟨2, _⟩, ⟨0, _⟩ => edgeNormal2D (midpoint2D (p 2) (p 0)) (centroid2D p)
  | ⟨1, _⟩, ⟨0, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 1) (p 0))
  | ⟨2, _⟩, ⟨1, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 2) (p 1))
  | ⟨0, _⟩, ⟨2, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 0) (p 2))
  | _, _ => 0

/-- Definitional unfolding of `dualFaceNormal2D`. -/
theorem dualFaceNormal2D_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j k : Fin 3) :
    dualFaceNormal2D p j k =
      match j, k with
      | ⟨0, _⟩, ⟨1, _⟩ => edgeNormal2D (midpoint2D (p 0) (p 1)) (centroid2D p)
      | ⟨1, _⟩, ⟨2, _⟩ => edgeNormal2D (midpoint2D (p 1) (p 2)) (centroid2D p)
      | ⟨2, _⟩, ⟨0, _⟩ => edgeNormal2D (midpoint2D (p 2) (p 0)) (centroid2D p)
      | ⟨1, _⟩, ⟨0, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 1) (p 0))
      | ⟨2, _⟩, ⟨1, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 2) (p 1))
      | ⟨0, _⟩, ⟨2, _⟩ => edgeNormal2D (centroid2D p) (midpoint2D (p 0) (p 2))
      | _, _ => 0 := by rfl

@[simp] theorem dualFaceNormal2D_self (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    dualFaceNormal2D p j j = 0 := by
  fin_cases j <;> rfl

/-- Explicit coordinate formula for `dualFaceNormal2D` on the clockwise edge `1 → 0` (where the
third vertex `2` lies to the right of `1 → 0`): $n_{10}^E = (y_m - y_E, x_E - x_m)$. -/
theorem dualFaceNormal2D_one_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    dualFaceNormal2D p 1 0 = edgeNormal2D (centroid2D p) (midpoint2D (p 1) (p 0)) := by rfl

/-- Explicit coordinate formula for `dualFaceNormal2D` on the cyclic edge `0 → 1`:
$n_{01}^E = (y_E - y_m, x_m - x_E)$. -/
theorem dualFaceNormal2D_zero_one (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    dualFaceNormal2D p 0 1 = edgeNormal2D (midpoint2D (p 0) (p 1)) (centroid2D p) := by rfl

/-- **Antisymmetry of 2D median-dual face vectors**: reversing the edge orientation negates
`dualFaceNormal2D`. -/
theorem dualFaceNormal2D_rev (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (j k : Fin 3) :
    dualFaceNormal2D p k j = -dualFaceNormal2D p j k := by
  fin_cases j <;> fin_cases k
  · simp [dualFaceNormal2D_self]
  · change edgeNormal2D (centroid2D p) (midpoint2D (p 1) (p 0)) =
      -edgeNormal2D (midpoint2D (p 0) (p 1)) (centroid2D p)
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · change edgeNormal2D (midpoint2D (p 2) (p 0)) (centroid2D p) =
      -edgeNormal2D (centroid2D p) (midpoint2D (p 0) (p 2))
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · change edgeNormal2D (midpoint2D (p 0) (p 1)) (centroid2D p) =
      -edgeNormal2D (centroid2D p) (midpoint2D (p 1) (p 0))
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · simp [dualFaceNormal2D_self]
  · change edgeNormal2D (centroid2D p) (midpoint2D (p 2) (p 1)) =
      -edgeNormal2D (midpoint2D (p 1) (p 2)) (centroid2D p)
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · change edgeNormal2D (centroid2D p) (midpoint2D (p 0) (p 2)) =
      -edgeNormal2D (midpoint2D (p 2) (p 0)) (centroid2D p)
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · change edgeNormal2D (midpoint2D (p 1) (p 2)) (centroid2D p) =
      -edgeNormal2D (centroid2D p) (midpoint2D (p 2) (p 1))
    rw [midpoint2D_comm, edgeNormal2D_swap]
  · simp [dualFaceNormal2D_self]

/-- **Triangle closure for the half-subtriangle $\{m, r, k\}$**:
$3(-n_{jk}^E) + n_j^E + \frac{1}{2} n_r^E = 0$, where `r` is the third vertex of the triangle
distinct from `j` and `k`. -/
theorem three_mul_neg_dualFaceNormal2D_add_faceNormal2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    (3 : ℝ) • (-dualFaceNormal2D p j k) + faceNormal2D p j +
      ((2 : ℝ)⁻¹) • faceNormal2D p r = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases r <;> first
    | exact absurd rfl hjk
    | exact absurd rfl hjr
    | exact absurd rfl hkr
    | (simp only [dualFaceNormal2D]
       apply ext_fin2 <;>
         (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            faceNormal2D_zero, faceNormal2D_one, faceNormal2D_two,
            PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul,
            edgeNormal2D_apply_zero, edgeNormal2D_apply_one, midpoint2D_apply, centroid2D_apply]
          ring))

/-- **Local 2D median-dual face-normal decomposition**: for every ordered pair of distinct vertices
`(j, k)` with third vertex `r` in a triangle `p`,
$$n_{jk}^E = \frac{1}{3} \left(n_j^E + \frac{1}{2} n_r^E\right).$$
This identity holds for both positively and negatively oriented edge traversals `(j, k)` without
changing the sign of the opposite-face term $\frac{1}{2} n_r^E$, so boundary corrections are
independent of edge orientation. -/
theorem dualFaceNormal2D_eq_faceNormal2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    dualFaceNormal2D p j k =
      ((3 : ℝ)⁻¹) • (faceNormal2D p j + ((2 : ℝ)⁻¹) • faceNormal2D p r) := by
  have h := three_mul_neg_dualFaceNormal2D_add_faceNormal2D p hjk hjr hkr
  ext c
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul] at hc ⊢
  linarith

/-- **Local node-wise closure in a 2D triangle**: at any vertex `j` with other two vertices `k, r`,
the sum of the two incident median-dual face vectors plus the two half-edge exterior boundary
normals vanishes: $n_{jk}^E + n_{jr}^E + \frac{1}{2} n_r^E + \frac{1}{2} n_k^E = 0$. -/
theorem dualFaceNormal2D_node_closure
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    dualFaceNormal2D p j k + dualFaceNormal2D p j r +
      ((2 : ℝ)⁻¹) • faceNormal2D p r + ((2 : ℝ)⁻¹) • faceNormal2D p k = 0 := by
  rw [dualFaceNormal2D_eq_faceNormal2D p hjk hjr hkr,
    dualFaceNormal2D_eq_faceNormal2D p hjr hjk hkr.symm]
  have hs := sum_faceNormal2D_eq_zero p
  have hsum : faceNormal2D p j + faceNormal2D p k + faceNormal2D p r = 0 := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {j, k, r} := by
      clear hs p
      revert j k r hjk hjr hkr
      decide
    rw [huniv] at hs
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hjk, hjr, hkr, or_self, not_false_eq_true] at hs
    simpa [add_assoc] using hs
  ext c
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢
  linarith

/-- **Local 2D median-dual volume identity via the edge-based divergence theorem**:
at any vertex `j` with other vertices `k, r`, the discrete divergence flux
$\frac{1}{4}\bigl((p_k - p_j) \cdot n_{jk}^E + (p_r - p_j) \cdot n_{jr}^E\bigr)$
equals $\frac{1}{3} V_E$ (one third of the signed area of the triangle). -/
theorem dualVolume2D_eq_one_third_signedArea2D
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {j k r : Fin 3}
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r) :
    ((4 : ℝ)⁻¹) * (⟪p k - p j, dualFaceNormal2D p j k⟫ + ⟪p r - p j, dualFaceNormal2D p j r⟫) =
      ((3 : ℝ)⁻¹) * signedArea2D p := by
  rw [dualFaceNormal2D_eq_faceNormal2D p hjk hjr hkr,
    dualFaceNormal2D_eq_faceNormal2D p hjr hjk hkr.symm]
  simp only [inner_smul_right, inner_add_right]
  have h1 : ⟪p k - p j, faceNormal2D p r⟫ = 0 :=
    inner_sub_faceNormal2D_eq_zero p hkr hjr
  have h2 : ⟪p r - p j, faceNormal2D p k⟫ = 0 :=
    inner_sub_faceNormal2D_eq_zero p hkr.symm hjk
  have ha1 : ⟪p k - p j, faceNormal2D p j⟫ = 2 * signedArea2D p := by
    have h := half_inner_sub_faceNormal2D_eq_signedArea2D p hjk
    linarith
  have ha2 : ⟪p r - p j, faceNormal2D p j⟫ = 2 * signedArea2D p := by
    have h := half_inner_sub_faceNormal2D_eq_signedArea2D p hjr
    linarith
  rw [h1, h2, ha1, ha2]
  ring

/-- The sum of the three vertex median-dual sub-volumes in a triangle equals the triangle area
`signedArea2D p`. -/
theorem sum_dualVolume2D_eq_signedArea2D (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, ((4 : ℝ)⁻¹) *
        ∑ k : Fin 3, ⟪p k - p j, dualFaceNormal2D p j k⟫ =
      signedArea2D p := by
  rw [Fin.sum_univ_three]
  have s0 : ∑ k : Fin 3, ⟪p k - p 0, dualFaceNormal2D p 0 k⟫ =
      ⟪p 1 - p 0, dualFaceNormal2D p 0 1⟫ + ⟪p 2 - p 0, dualFaceNormal2D p 0 2⟫ := by
    rw [Fin.sum_univ_three]; simp
  have s1 : ∑ k : Fin 3, ⟪p k - p 1, dualFaceNormal2D p 1 k⟫ =
      ⟪p 0 - p 1, dualFaceNormal2D p 1 0⟫ + ⟪p 2 - p 1, dualFaceNormal2D p 1 2⟫ := by
    rw [Fin.sum_univ_three]; simp
  have s2 : ∑ k : Fin 3, ⟪p k - p 2, dualFaceNormal2D p 2 k⟫ =
      ⟪p 0 - p 2, dualFaceNormal2D p 2 0⟫ + ⟪p 1 - p 2, dualFaceNormal2D p 2 1⟫ := by
    rw [Fin.sum_univ_three]; simp
  rw [s0, s1, s2,
    dualVolume2D_eq_one_third_signedArea2D p (by decide) (by decide) (by decide),
    dualVolume2D_eq_one_third_signedArea2D p (by decide) (by decide) (by decide),
    dualVolume2D_eq_one_third_signedArea2D p (by decide) (by decide) (by decide)]
  ring

end Triangle2D

/-! ### 2. Three-Dimensional Tetrahedron Directed-Area Vectors and Median Duals -/

section Tetrahedron3D

/-- Cross product lifted to `EuclideanSpace ℝ (Fin 3)` via Mathlib's `crossProduct`. -/
noncomputable def cross3D (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

/-- Definitional unfolding of `cross3D`. -/
theorem cross3D_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by rfl

@[simp, grind =] theorem cross3D_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =] theorem cross3D_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =] theorem cross3D_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3D u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Directed-area vector of the oriented triangle `(a, b, c)` in $\mathbb{R}^3$:
$\frac{1}{2} (b - a) \times (c - a)$, with norm equal to the triangle area and direction given by
the right-hand rule from `b - a` to `c - a`. -/
noncomputable def triNormal3D (a b c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((2 : ℝ)⁻¹) • cross3D (b - a) (c - a)

/-- Definitional unfolding of `triNormal3D`. -/
theorem triNormal3D_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D a b c = ((2 : ℝ)⁻¹) • cross3D (b - a) (c - a) := by rfl

@[simp, grind =] theorem triNormal3D_apply_zero (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D a b c 0 = ((b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1)) / 2 := by
  rw [triNormal3D_def, PiLp.smul_apply, cross3D_apply_zero, smul_eq_mul, div_eq_inv_mul]
  rfl

@[simp, grind =] theorem triNormal3D_apply_one (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D a b c 1 = ((b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2)) / 2 := by
  rw [triNormal3D_def, PiLp.smul_apply, cross3D_apply_one, smul_eq_mul, div_eq_inv_mul]
  rfl

@[simp, grind =] theorem triNormal3D_apply_two (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D a b c 2 = ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) / 2 := by
  rw [triNormal3D_def, PiLp.smul_apply, cross3D_apply_two, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Cyclic invariance of `triNormal3D`. -/
theorem triNormal3D_cyclic (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D b c a = triNormal3D a b c := by
  apply ext_fin3
  · simp only [triNormal3D_apply_zero]; ring
  · simp only [triNormal3D_apply_one]; ring
  · simp only [triNormal3D_apply_two]; ring

/-- Swapping the last two vertices negates `triNormal3D`. -/
theorem triNormal3D_swap_snd (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D a c b = -triNormal3D a b c := by
  apply ext_fin3
  · simp only [PiLp.neg_apply, triNormal3D_apply_zero]; ring
  · simp only [PiLp.neg_apply, triNormal3D_apply_one]; ring
  · simp only [PiLp.neg_apply, triNormal3D_apply_two]; ring

/-- Swapping the first two vertices negates `triNormal3D`. -/
theorem triNormal3D_swap_fst (a b c : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D b a c = -triNormal3D a b c := by
  apply ext_fin3
  · simp only [PiLp.neg_apply, triNormal3D_apply_zero]; ring
  · simp only [PiLp.neg_apply, triNormal3D_apply_one]; ring
  · simp only [PiLp.neg_apply, triNormal3D_apply_two]; ring

/-- `triNormal3D a b c` is orthogonal to `b - a`. -/
@[simp] theorem inner_sub_fst_triNormal3D (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪b - a, triNormal3D a b c⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, triNormal3D_apply_zero, triNormal3D_apply_one,
    triNormal3D_apply_two, RCLike.inner_apply, conj_trivial]
  ring

/-- `triNormal3D a b c` is orthogonal to `c - a`. -/
@[simp] theorem inner_sub_snd_triNormal3D (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪c - a, triNormal3D a b c⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, triNormal3D_apply_zero, triNormal3D_apply_one,
    triNormal3D_apply_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Translation invariance of `triNormal3D`. -/
@[simp] theorem triNormal3D_add_right (a b c v : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D (a + v) (b + v) (c + v) = triNormal3D a b c := by
  apply ext_fin3
  · simp only [triNormal3D_apply_zero, PiLp.add_apply]; ring
  · simp only [triNormal3D_apply_one, PiLp.add_apply]; ring
  · simp only [triNormal3D_apply_two, PiLp.add_apply]; ring

/-- Midpoint of two points in $\mathbb{R}^3$. -/
noncomputable def midpoint3D (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((2 : ℝ)⁻¹) • (a + b)

/-- Definitional unfolding of `midpoint3D`. -/
theorem midpoint3D_def (a b : EuclideanSpace ℝ (Fin 3)) :
    midpoint3D a b = ((2 : ℝ)⁻¹) • (a + b) := by rfl

@[simp, grind =] theorem midpoint3D_apply (a b : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    midpoint3D a b i = (a i + b i) / 2 := by
  rw [midpoint3D_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, div_eq_inv_mul]

/-- Symmetry of `midpoint3D`. -/
theorem midpoint3D_comm (a b : EuclideanSpace ℝ (Fin 3)) : midpoint3D a b = midpoint3D b a := by
  ext i; simp only [midpoint3D_apply, add_comm]

/-- Geometric centroid of a triangular face `(a, b, c)` in $\mathbb{R}^3$. -/
noncomputable def faceCentroid3D (a b c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((3 : ℝ)⁻¹) • (a + b + c)

/-- Definitional unfolding of `faceCentroid3D`. -/
theorem faceCentroid3D_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    faceCentroid3D a b c = ((3 : ℝ)⁻¹) • (a + b + c) := by rfl

@[simp, grind =] theorem faceCentroid3D_apply (a b c : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    faceCentroid3D a b c i = (a i + b i + c i) / 3 := by
  rw [faceCentroid3D_def, PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Geometric centroid of a tetrahedron `p : Fin 4 → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def centroid3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((4 : ℝ)⁻¹) • (p 0 + p 1 + p 2 + p 3)

/-- Definitional unfolding of `centroid3D`. -/
theorem centroid3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    centroid3D p = ((4 : ℝ)⁻¹) • (p 0 + p 1 + p 2 + p 3) := by rfl

@[simp, grind =] theorem centroid3D_apply (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    centroid3D p i = (p 0 i + p 1 i + p 2 i + p 3 i) / 4 := by
  rw [centroid3D_def, PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- Signed volume of an oriented tetrahedron `p : Fin 4 → EuclideanSpace ℝ (Fin 3)`:
$V_E = \frac{1}{6} (p_1 - p_0) \cdot \bigl((p_2 - p_0) \times (p_3 - p_0)\bigr)$, which is
positive when `(p 1 - p 0, p 2 - p 0, p 3 - p 0)` is right-handed. -/
noncomputable def signedVolume3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((3 : ℝ)⁻¹) * ⟪p 1 - p 0, triNormal3D (p 0) (p 2) (p 3)⟫

/-- Definitional unfolding of `signedVolume3D`. -/
theorem signedVolume3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    signedVolume3D p = ((3 : ℝ)⁻¹) * ⟪p 1 - p 0, triNormal3D (p 0) (p 2) (p 3)⟫ := by rfl

/-- Explicit determinant formula for `signedVolume3D`:
$\frac{1}{6}\det[p_1 - p_0,\; p_2 - p_0,\; p_3 - p_0]$. -/
theorem signedVolume3D_eq_sixth_triple (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    signedVolume3D p =
      ((p 1 0 - p 0 0) * ((p 2 1 - p 0 1) * (p 3 2 - p 0 2) - (p 2 2 - p 0 2) * (p 3 1 - p 0 1)) +
       (p 1 1 - p 0 1) * ((p 2 2 - p 0 2) * (p 3 0 - p 0 0) - (p 2 0 - p 0 0) * (p 3 2 - p 0 2)) +
       (p 1 2 - p 0 2) * ((p 2 0 - p 0 0) * (p 3 1 - p 0 1) - (p 2 1 - p 0 1) * (p 3 0 - p 0 0))) /
        6 := by
  rw [signedVolume3D_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, triNormal3D_apply_zero, triNormal3D_apply_one,
    triNormal3D_apply_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Outward directed-area vector of the triangular face opposite vertex `i` in a positively
oriented (right-handed) tetrahedron `p : Fin 4 → EuclideanSpace ℝ (Fin 3)`:
- opposite vertex `0`: `triNormal3D (p 1) (p 2) (p 3)` (points away from `p 0`);
- opposite vertex `1`: `triNormal3D (p 0) (p 3) (p 2)` (points away from `p 1`);
- opposite vertex `2`: `triNormal3D (p 0) (p 1) (p 3)` (points away from `p 2`);
- opposite vertex `3`: `triNormal3D (p 0) (p 2) (p 1)` (points away from `p 3`). -/
noncomputable def faceNormal3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    EuclideanSpace ℝ (Fin 3) :=
  match i with
  | ⟨0, _⟩ => triNormal3D (p 1) (p 2) (p 3)
  | ⟨1, _⟩ => triNormal3D (p 0) (p 3) (p 2)
  | ⟨2, _⟩ => triNormal3D (p 0) (p 1) (p 3)
  | ⟨3, _⟩ => triNormal3D (p 0) (p 2) (p 1)

/-- Definitional unfolding of `faceNormal3D`. -/
theorem faceNormal3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    faceNormal3D p i =
      match i with
      | ⟨0, _⟩ => triNormal3D (p 1) (p 2) (p 3)
      | ⟨1, _⟩ => triNormal3D (p 0) (p 3) (p 2)
      | ⟨2, _⟩ => triNormal3D (p 0) (p 1) (p 3)
      | ⟨3, _⟩ => triNormal3D (p 0) (p 2) (p 1) := by rfl

@[simp, grind =] theorem faceNormal3D_zero (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    faceNormal3D p 0 = triNormal3D (p 1) (p 2) (p 3) := by rfl

@[simp, grind =] theorem faceNormal3D_one (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    faceNormal3D p 1 = triNormal3D (p 0) (p 3) (p 2) := by rfl

@[simp, grind =] theorem faceNormal3D_two (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    faceNormal3D p 2 = triNormal3D (p 0) (p 1) (p 3) := by rfl

@[simp, grind =] theorem faceNormal3D_three (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    faceNormal3D p 3 = triNormal3D (p 0) (p 2) (p 1) := by rfl

/-- **3D Minkowski / Gauss–Green face-vector closure**: the sum of the four outward directed-area
vectors of any tetrahedron in $\mathbb{R}^3$ vanishes identically. -/
theorem sum_faceNormal3D_eq_zero (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 4, faceNormal3D p i = 0 := by
  apply ext_fin3
  · rw [Fin.sum_univ_four]
    simp only [PiLp.add_apply, PiLp.zero_apply, faceNormal3D_zero, faceNormal3D_one,
      faceNormal3D_two, faceNormal3D_three, triNormal3D_apply_zero]; ring
  · rw [Fin.sum_univ_four]
    simp only [PiLp.add_apply, PiLp.zero_apply, faceNormal3D_zero, faceNormal3D_one,
      faceNormal3D_two, faceNormal3D_three, triNormal3D_apply_one]; ring
  · rw [Fin.sum_univ_four]
    simp only [PiLp.add_apply, PiLp.zero_apply, faceNormal3D_zero, faceNormal3D_one,
      faceNormal3D_two, faceNormal3D_three, triNormal3D_apply_two]; ring

/-- Signed volume expressed via any vertex and the outward normal of its opposite face:
for distinct `i ≠ j`, $\frac{1}{3} (p_j - p_i) \cdot n_i^E = V_E$. -/
theorem third_inner_sub_faceNormal3D_eq_signedVolume3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {i j : Fin 4} (hij : i ≠ j) :
    ((3 : ℝ)⁻¹) * ⟪p j - p i, faceNormal3D p i⟫ = signedVolume3D p := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (rw [PiLp.inner_apply, Fin.sum_univ_three, signedVolume3D_eq_sixth_triple]
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
         PiLp.sub_apply, triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
         RCLike.inner_apply, conj_trivial]
       ring)

/-- The face normal opposite vertex `i` is orthogonal to every edge `p j - p k` lying in that
opposite face (`j ≠ i`, `k ≠ i`). -/
theorem inner_sub_faceNormal3D_eq_zero (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {i j k : Fin 4} (hji : j ≠ i) (hki : k ≠ i) :
    ⟪p j - p k, faceNormal3D p i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hji
    | exact absurd rfl hki
    | (rw [PiLp.inner_apply, Fin.sum_univ_three]
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
         PiLp.sub_apply, triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
         RCLike.inner_apply, conj_trivial]
       ring)

/-- Given distinct local vertices `j ≠ k` of a positively oriented tetrahedron, returns the ordered
pair `(ℓ, r)` of the remaining two vertices such that `(j, k, r, ℓ)` is an even permutation of
`(0, 1, 2, 3)`. Thus `(p j, p k, p r, p ℓ)` has the same positive orientation as `(p 0, p 1, p 2,
p 3)`, the face opposite `j` has outward normal $\frac{1}{2}(p_r - p_k) \times (p_\ell - p_k)$,
and the two triangular dual faces $(x_m, x_E, x_L)$ and $(x_m, x_R, x_E)$ have outward normals
pointing from `j` toward `k`. -/
@[expose] def oppositeEdgePair (j k : Fin 4) : Fin 4 × Fin 4 :=
  match j, k with
  | ⟨0, _⟩, ⟨1, _⟩ => (3, 2)
  | ⟨0, _⟩, ⟨2, _⟩ => (1, 3)
  | ⟨0, _⟩, ⟨3, _⟩ => (2, 1)
  | ⟨1, _⟩, ⟨0, _⟩ => (2, 3)
  | ⟨1, _⟩, ⟨2, _⟩ => (3, 0)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 2)
  | ⟨2, _⟩, ⟨0, _⟩ => (3, 1)
  | ⟨2, _⟩, ⟨1, _⟩ => (0, 3)
  | ⟨2, _⟩, ⟨3, _⟩ => (1, 0)
  | ⟨3, _⟩, ⟨0, _⟩ => (1, 2)
  | ⟨3, _⟩, ⟨1, _⟩ => (2, 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (0, 1)
  | _, _ => (0, 0)

/-- Reversing `(j, k)` swaps the left and right opposite vertices in `oppositeEdgePair`. -/
theorem oppositeEdgePair_swap {j k : Fin 4} (hjk : j ≠ k) :
    oppositeEdgePair k j = ((oppositeEdgePair j k).2, (oppositeEdgePair j k).1) := by
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | rfl

/-- Explicit cross-product formula for twice the outward face normal opposite `j` along any
oriented edge `(j, k)` ($j \ne k$):
$2 n_j^E = (p_r - p_k) \times (p_\ell - p_k)$, where $(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$.
-/
theorem two_smul_faceNormal3D_fst
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    (2 : ℝ) • faceNormal3D p j =
      cross3D (p (oppositeEdgePair j k).2 - p k) (p (oppositeEdgePair j k).1 - p k) := by
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | (simp only [oppositeEdgePair]
       apply ext_fin3 <;>
         (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
            cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
          ring))

/-- Explicit cross-product formula for twice the outward face normal opposite `k` along any
oriented edge `(j, k)` ($j \ne k$):
$2 n_k^E = (p_\ell - p_j) \times (p_r - p_j)$, where $(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$.
-/
theorem two_smul_faceNormal3D_snd
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    (2 : ℝ) • faceNormal3D p k =
      cross3D (p (oppositeEdgePair j k).1 - p j) (p (oppositeEdgePair j k).2 - p j) := by
  rw [two_smul_faceNormal3D_fst p hjk.symm, oppositeEdgePair_swap hjk]

/-- First triangular median-dual face directed-area vector $n_{jk}^{E,L}$ associated with the
oriented edge `j → k` in tetrahedron `p`, spanned by the edge midpoint $x_m$, the element centroid
$x_E$, and the left face centroid $x_L = \mathrm{faceCentroid3D}(p_j, p_\ell, p_k)$:
$n_{jk}^{E,L} = \frac{1}{2} (x_E - x_m) \times (x_L - x_m) =
\mathrm{triNormal3D}(x_m, x_E, x_L)$. -/
noncomputable def dualFaceNormal3DL (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    EuclideanSpace ℝ (Fin 3) :=
  if j = k then 0
  else
    let ℓ := (oppositeEdgePair j k).1
    triNormal3D (midpoint3D (p j) (p k)) (centroid3D p) (faceCentroid3D (p j) (p ℓ) (p k))

/-- Definitional unfolding of `dualFaceNormal3DL`. -/
theorem dualFaceNormal3DL_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    dualFaceNormal3DL p j k =
      if j = k then 0
      else
        let ℓ := (oppositeEdgePair j k).1
        triNormal3D (midpoint3D (p j) (p k)) (centroid3D p)
          (faceCentroid3D (p j) (p ℓ) (p k)) := by rfl

/-- Second triangular median-dual face directed-area vector $n_{jk}^{E,R}$ associated with the
oriented edge `j → k` in tetrahedron `p`, spanned by the edge midpoint $x_m$, the right face
centroid $x_R = \mathrm{faceCentroid3D}(p_j, p_r, p_k)$, and the element centroid $x_E$:
$n_{jk}^{E,R} = \frac{1}{2} (x_R - x_m) \times (x_E - x_m) =
\mathrm{triNormal3D}(x_m, x_R, x_E)$. -/
noncomputable def dualFaceNormal3DR (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    EuclideanSpace ℝ (Fin 3) :=
  if j = k then 0
  else
    let r := (oppositeEdgePair j k).2
    triNormal3D (midpoint3D (p j) (p k)) (faceCentroid3D (p j) (p r) (p k)) (centroid3D p)

/-- Definitional unfolding of `dualFaceNormal3DR`. -/
theorem dualFaceNormal3DR_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    dualFaceNormal3DR p j k =
      if j = k then 0
      else
        let r := (oppositeEdgePair j k).2
        triNormal3D (midpoint3D (p j) (p k))
          (faceCentroid3D (p j) (p r) (p k)) (centroid3D p) := by rfl

/-- Total local median-dual face directed-area vector
$n_{jk}^E = n_{jk}^{E,L} + n_{jk}^{E,R}$ for the oriented edge `j → k` in tetrahedron `p`. -/
noncomputable def dualFaceNormal3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    EuclideanSpace ℝ (Fin 3) :=
  dualFaceNormal3DL p j k + dualFaceNormal3DR p j k

/-- Definitional unfolding of `dualFaceNormal3D`. -/
theorem dualFaceNormal3D_def (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    dualFaceNormal3D p j k = dualFaceNormal3DL p j k + dualFaceNormal3DR p j k := by rfl

@[simp] theorem dualFaceNormal3DL_self (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    dualFaceNormal3DL p j j = 0 := by
  simp [dualFaceNormal3DL]

@[simp] theorem dualFaceNormal3DR_self (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    dualFaceNormal3DR p j j = 0 := by
  simp [dualFaceNormal3DR]

@[simp] theorem dualFaceNormal3D_self (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    dualFaceNormal3D p j j = 0 := by
  simp [dualFaceNormal3D]

/-- **Planarity of the 3D median-dual face**: the two triangular dual sub-faces
$(x_m, x_E, x_L)$ and $(x_m, x_R, x_E)$ are coplanar—specifically,
$x_E - x_m = \frac{3}{4}\bigl((x_L - x_m) + (x_R - x_m)\bigr)$. -/
theorem dualQuad3D_coplanar (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    let ℓ := (oppositeEdgePair j k).1
    let r := (oppositeEdgePair j k).2
    let xm := midpoint3D (p j) (p k)
    let xE := centroid3D p
    let xL := faceCentroid3D (p j) (p ℓ) (p k)
    let xR := faceCentroid3D (p j) (p r) (p k)
    xE - xm = ((3 : ℝ) / 4) • ((xL - xm) + (xR - xm)) := by
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | (simp only [oppositeEdgePair]
       ext c
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
         smul_eq_mul, centroid3D_apply, midpoint3D_apply, faceCentroid3D_apply]
       ring)

/-- The element centroid `x_E` lies exactly halfway between the edge midpoint `m(p_j, p_k)` and the
opposite edge midpoint `m(p_ℓ, p_r)`. -/
theorem centroid3D_eq_midpoint_of_midpoints (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {j k : Fin 4} (hjk : j ≠ k) :
    centroid3D p =
      midpoint3D (midpoint3D (p j) (p k))
        (midpoint3D (p (oppositeEdgePair j k).1) (p (oppositeEdgePair j k).2)) := by
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | (simp only [oppositeEdgePair]
       ext c
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         centroid3D_apply, midpoint3D_apply]
       ring)

/-- **Antisymmetry of 3D median-dual face vectors**: reversing the edge orientation swaps the left
and right dual triangles with opposite orientation, negating `dualFaceNormal3D`. -/
theorem dualFaceNormal3D_rev (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    dualFaceNormal3D p k j = -dualFaceNormal3D p j k := by
  by_cases hjk : j = k
  · subst hjk; simp
  · have hswap := oppositeEdgePair_swap hjk
    have hkj : k ≠ j := Ne.symm hjk
    rw [dualFaceNormal3D_def, dualFaceNormal3D_def, dualFaceNormal3DL_def, dualFaceNormal3DR_def,
      dualFaceNormal3DL_def, dualFaceNormal3DR_def]
    simp only [hkj, hjk, ↓reduceIte]
    rw [hswap]
    have hmid : midpoint3D (p k) (p j) = midpoint3D (p j) (p k) := midpoint3D_comm _ _
    have hfc1 : faceCentroid3D (p k) (p (oppositeEdgePair j k).2) (p j) =
        faceCentroid3D (p j) (p (oppositeEdgePair j k).2) (p k) := by
      ext c; simp only [faceCentroid3D_apply]; ring
    have hfc2 : faceCentroid3D (p k) (p (oppositeEdgePair j k).1) (p j) =
        faceCentroid3D (p j) (p (oppositeEdgePair j k).1) (p k) := by
      ext c; simp only [faceCentroid3D_apply]; ring
    rw [hmid, hfc1, hfc2, neg_add, add_comm]
    congr 1
    · rw [← triNormal3D_swap_snd]
    · rw [← triNormal3D_swap_snd]

private lemma sum_oppositeEdgePair (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    {j k : Fin 4} (hjk : j ≠ k) :
    p j + p k + p (oppositeEdgePair j k).2 + p (oppositeEdgePair j k).1 =
      p 0 + p 1 + p 2 + p 3 := by
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | (simp only [oppositeEdgePair]
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       first | done | abel)

private lemma triNormal3D_midpoint_eq_six_smul_neg_dual_aux
    (a b c d : EuclideanSpace ℝ (Fin 3)) :
    triNormal3D (midpoint3D a b) d c =
      (6 : ℝ) • (-(triNormal3D (midpoint3D a b) (((4 : ℝ)⁻¹) • (a + b + c + d))
          (faceCentroid3D a d b) +
        triNormal3D (midpoint3D a b) (faceCentroid3D a c b)
          (((4 : ℝ)⁻¹) • (a + b + c + d)))) := by
  apply ext_fin3 <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
       triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
       midpoint3D_apply, faceCentroid3D_apply]
     ring)

/-- **Sub-tetrahedron outward face-normal identity**: in the positively oriented sub-tetrahedron
$(x_m, p_r, p_\ell, p_k)$ with $(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$ ($j \ne k$), the
outward directed-area vector $\mathbf{n}(x_m, p_\ell, p_r)$ of the face $\{x_m, p_r, p_\ell\}$
opposite vertex $p_k$ equals $6(-n_{jk}^E)$. -/
theorem triNormal3D_midpoint_eq_six_smul_neg_dualFaceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    triNormal3D (midpoint3D (p j) (p k))
        (p (oppositeEdgePair j k).1) (p (oppositeEdgePair j k).2) =
      (6 : ℝ) • (-dualFaceNormal3D p j k) := by
  rw [dualFaceNormal3D_def, dualFaceNormal3DL_def, dualFaceNormal3DR_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
    centroid3D_def, ← sum_oppositeEdgePair p hjk]
  exact triNormal3D_midpoint_eq_six_smul_neg_dual_aux _ _ _ _

/-- **Oriented midpoint-triangle scaling of the 3D median-dual face vector**: for distinct vertices
`j ≠ k` with $(\ell, r) = \mathrm{oppositeEdgePair}(j, k)$, the directed-area vector
$\mathbf{n}(x_m, p_r, p_\ell)$ pointing from `j` toward `k` equals $6 n_{jk}^E$. -/
theorem triNormal3D_midpoint_eq_six_smul_dualFaceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k : Fin 4} (hjk : j ≠ k) :
    triNormal3D (midpoint3D (p j) (p k))
        (p (oppositeEdgePair j k).2) (p (oppositeEdgePair j k).1) =
      (6 : ℝ) • dualFaceNormal3D p j k := by
  rw [triNormal3D_swap_snd, triNormal3D_midpoint_eq_six_smul_neg_dualFaceNormal3D p hjk,
    smul_neg, neg_neg]

/-- **Tetrahedron closure for the sub-tetrahedron $\{m, r, \ell, k\}$**:
$6(-(n_{jk}^{E,L} + n_{jk}^{E,R})) + n_j^E + \frac{1}{2} n_\ell^E + \frac{1}{2} n_r^E = 0$,
where `ℓ` and `r` are the two vertices distinct from `j` and `k`. -/
theorem six_mul_neg_dualFaceNormal3D_add_faceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    (6 : ℝ) • (-dualFaceNormal3D p j k) + faceNormal3D p j +
      ((2 : ℝ)⁻¹) • faceNormal3D p ℓ + ((2 : ℝ)⁻¹) • faceNormal3D p r = 0 := by
  have hcanon :
      (6 : ℝ) • (-dualFaceNormal3D p j k) + faceNormal3D p j +
        ((2 : ℝ)⁻¹) • faceNormal3D p (oppositeEdgePair j k).1 +
        ((2 : ℝ)⁻¹) • faceNormal3D p (oppositeEdgePair j k).2 = 0 := by
    rw [← triNormal3D_midpoint_eq_six_smul_neg_dualFaceNormal3D p hjk]
    clear hjℓ hjr hkℓ hkr hℓr ℓ r
    fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hjk
      | (simp only [oppositeEdgePair]
         apply ext_fin3 <;>
           (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              faceNormal3D_zero, faceNormal3D_one, faceNormal3D_two, faceNormal3D_three,
              PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
              triNormal3D_apply_zero, triNormal3D_apply_one, triNormal3D_apply_two,
              midpoint3D_apply]
            ring))
  have hpair :
      (ℓ = (oppositeEdgePair j k).1 ∧ r = (oppositeEdgePair j k).2) ∨
      (ℓ = (oppositeEdgePair j k).2 ∧ r = (oppositeEdgePair j k).1) := by
    clear hcanon p
    revert j k ℓ r hjk hjℓ hjr hkℓ hkr hℓr
    decide
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcanon
  · rw [add_right_comm ((6 : ℝ) • (-dualFaceNormal3D p j k) + faceNormal3D p j)]
    exact hcanon

/-- **Local 3D median-dual face-normal decomposition**: for every ordered pair of distinct vertices
`(j, k)` with remaining two vertices `ℓ, r` in a tetrahedron `p`,
$$n_{jk}^{E,L} + n_{jk}^{E,R} = \frac{1}{6}\left(n_j^E + \frac{1}{2}(n_\ell^E + n_r^E)\right).$$
This identity holds for both orientations of the edge `(j, k)` with the same sign on the side-face
term $\frac{1}{12}(n_\ell^E + n_r^E)$, so boundary face corrections are independent of edge
orientation. -/
theorem dualFaceNormal3D_eq_faceNormal3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    dualFaceNormal3D p j k =
      ((6 : ℝ)⁻¹) • (faceNormal3D p j +
        ((2 : ℝ)⁻¹) • (faceNormal3D p ℓ + faceNormal3D p r)) := by
  have h := six_mul_neg_dualFaceNormal3D_add_faceNormal3D p hjk hjℓ hjr hkℓ hkr hℓr
  ext c
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v c) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul] at hc ⊢
  linarith

/-- **Local node-wise closure in a 3D tetrahedron**: at any vertex `j` with other three vertices
`k, ℓ, r`, the sum of the three incident median-dual face vectors plus one-third of each of the
three incident exterior face normals vanishes:
$n_{jk}^E + n_{j\ell}^E + n_{jr}^E + \frac{1}{3}(n_k^E + n_\ell^E + n_r^E) = 0$. -/
theorem dualFaceNormal3D_node_closure
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    dualFaceNormal3D p j k + dualFaceNormal3D p j ℓ + dualFaceNormal3D p j r +
      ((3 : ℝ)⁻¹) • (faceNormal3D p k + faceNormal3D p ℓ + faceNormal3D p r) = 0 := by
  rw [dualFaceNormal3D_eq_faceNormal3D p hjk hjℓ hjr hkℓ hkr hℓr,
    dualFaceNormal3D_eq_faceNormal3D p hjℓ hjk hjr hkℓ.symm hℓr hkr,
    dualFaceNormal3D_eq_faceNormal3D p hjr hjk hjℓ hkr.symm hℓr.symm hkℓ]
  have hs := sum_faceNormal3D_eq_zero p
  have hsum : faceNormal3D p j + faceNormal3D p k + faceNormal3D p ℓ + faceNormal3D p r = 0 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {j, k, ℓ, r} := by
      clear hs p
      revert j k ℓ r hjk hjℓ hjr hkℓ hkr hℓr
      decide
    rw [huniv] at hs
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hjk, hjℓ, hjr, hkℓ, hkr, hℓr, or_self, not_false_eq_true] at hs
    simpa [add_assoc] using hs
  ext c
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v c) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢
  linarith

/-- **Local 3D median-dual volume identity via the edge-based divergence theorem**:
at any vertex `j` with other three vertices `k, ℓ, r`, the discrete divergence flux
$\frac{1}{6}\bigl((p_k - p_j) \cdot n_{jk}^E + (p_\ell - p_j) \cdot n_{j\ell}^E +
  (p_r - p_j) \cdot n_{jr}^E\bigr)$
equals $\frac{1}{4} V_E$ (one quarter of the signed volume of the tetrahedron). -/
theorem dualVolume3D_eq_one_fourth_signedVolume3D
    (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j k ℓ r : Fin 4}
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hjr : j ≠ r)
    (hkℓ : k ≠ ℓ) (hkr : k ≠ r) (hℓr : ℓ ≠ r) :
    ((6 : ℝ)⁻¹) * (⟪p k - p j, dualFaceNormal3D p j k⟫ +
      ⟪p ℓ - p j, dualFaceNormal3D p j ℓ⟫ +
      ⟪p r - p j, dualFaceNormal3D p j r⟫) =
      ((4 : ℝ)⁻¹) * signedVolume3D p := by
  rw [dualFaceNormal3D_eq_faceNormal3D p hjk hjℓ hjr hkℓ hkr hℓr,
    dualFaceNormal3D_eq_faceNormal3D p hjℓ hjk hjr hkℓ.symm hℓr hkr,
    dualFaceNormal3D_eq_faceNormal3D p hjr hjk hjℓ hkr.symm hℓr.symm hkℓ]
  simp only [inner_smul_right, inner_add_right]
  have hk_ℓ : ⟪p k - p j, faceNormal3D p ℓ⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hkℓ hjℓ
  have hk_r : ⟪p k - p j, faceNormal3D p r⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hkr hjr
  have hℓ_k : ⟪p ℓ - p j, faceNormal3D p k⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hkℓ.symm hjk
  have hℓ_r : ⟪p ℓ - p j, faceNormal3D p r⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hℓr hjr
  have hr_k : ⟪p r - p j, faceNormal3D p k⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hkr.symm hjk
  have hr_ℓ : ⟪p r - p j, faceNormal3D p ℓ⟫ = 0 := inner_sub_faceNormal3D_eq_zero p hℓr.symm hjℓ
  have hv_k : ⟪p k - p j, faceNormal3D p j⟫ = 3 * signedVolume3D p := by
    have h := third_inner_sub_faceNormal3D_eq_signedVolume3D p hjk
    linarith
  have hv_ℓ : ⟪p ℓ - p j, faceNormal3D p j⟫ = 3 * signedVolume3D p := by
    have h := third_inner_sub_faceNormal3D_eq_signedVolume3D p hjℓ
    linarith
  have hv_r : ⟪p r - p j, faceNormal3D p j⟫ = 3 * signedVolume3D p := by
    have h := third_inner_sub_faceNormal3D_eq_signedVolume3D p hjr
    linarith
  rw [hk_ℓ, hk_r, hℓ_k, hℓ_r, hr_k, hr_ℓ, hv_k, hv_ℓ, hv_r]
  ring

/-- The sum of the four vertex median-dual sub-volumes in a tetrahedron equals the tetrahedron
volume `signedVolume3D p`. -/
theorem sum_dualVolume3D_eq_signedVolume3D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin 4, ((6 : ℝ)⁻¹) *
        ∑ k : Fin 4, ⟪p k - p j, dualFaceNormal3D p j k⟫ =
      signedVolume3D p := by
  rw [Fin.sum_univ_four]
  have s0 : ∑ k : Fin 4, ⟪p k - p 0, dualFaceNormal3D p 0 k⟫ =
      ⟪p 1 - p 0, dualFaceNormal3D p 0 1⟫ + ⟪p 2 - p 0, dualFaceNormal3D p 0 2⟫ +
        ⟪p 3 - p 0, dualFaceNormal3D p 0 3⟫ := by
    rw [Fin.sum_univ_four]; simp [add_assoc]
  have s1 : ∑ k : Fin 4, ⟪p k - p 1, dualFaceNormal3D p 1 k⟫ =
      ⟪p 0 - p 1, dualFaceNormal3D p 1 0⟫ + ⟪p 2 - p 1, dualFaceNormal3D p 1 2⟫ +
        ⟪p 3 - p 1, dualFaceNormal3D p 1 3⟫ := by
    rw [Fin.sum_univ_four]; simp [add_assoc]
  have s2 : ∑ k : Fin 4, ⟪p k - p 2, dualFaceNormal3D p 2 k⟫ =
      ⟪p 0 - p 2, dualFaceNormal3D p 2 0⟫ + ⟪p 1 - p 2, dualFaceNormal3D p 2 1⟫ +
        ⟪p 3 - p 2, dualFaceNormal3D p 2 3⟫ := by
    rw [Fin.sum_univ_four]; simp [add_assoc]
  have s3 : ∑ k : Fin 4, ⟪p k - p 3, dualFaceNormal3D p 3 k⟫ =
      ⟪p 0 - p 3, dualFaceNormal3D p 3 0⟫ + ⟪p 1 - p 3, dualFaceNormal3D p 3 1⟫ +
        ⟪p 2 - p 3, dualFaceNormal3D p 3 2⟫ := by
    rw [Fin.sum_univ_four]; simp [add_assoc]
  rw [s0, s1, s2, s3,
    dualVolume3D_eq_one_fourth_signedVolume3D p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    dualVolume3D_eq_one_fourth_signedVolume3D p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    dualVolume3D_eq_one_fourth_signedVolume3D p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    dualVolume3D_eq_one_fourth_signedVolume3D p (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  ring

end Tetrahedron3D

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Standard unit right triangle in $\mathbb{R}^2$ with vertices $(0,0), (1,0), (0,1)$. -/
noncomputable def unitTriangle2D : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `unitTriangle2D`. -/
theorem unitTriangle2D_def :
    unitTriangle2D =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by rfl

/-- The standard unit right triangle has signed area $\frac{1}{2} > 0$. -/
theorem signedArea2D_unitTriangle2D : signedArea2D unitTriangle2D = 1 / 2 := by
  rw [signedArea2D_def, unitTriangle2D_def]
  norm_num

/-- Standard unit right tetrahedron in $\mathbb{R}^3$ with vertices
$(0,0,0), (1,0,0), (0,1,0), (0,0,1)$. -/
noncomputable def unitTetrahedron3D : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

/-- Definitional unfolding of `unitTetrahedron3D`. -/
theorem unitTetrahedron3D_def :
    unitTetrahedron3D =
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]] := by rfl

/-- The standard unit right tetrahedron has signed volume $\frac{1}{6} > 0$. -/
theorem signedVolume3D_unitTetrahedron3D : signedVolume3D unitTetrahedron3D = 1 / 6 := by
  rw [signedVolume3D_eq_sixth_triple, unitTetrahedron3D_def]
  norm_num

/-- Reversing the orientation of `unitTriangle2D` negates its signed area to $-\frac{1}{2}$. -/
theorem signedArea2D_unitTriangle2D_reversed :
    signedArea2D ![unitTriangle2D 0, unitTriangle2D 2, unitTriangle2D 1] = -(1 / 2) := by
  rw [signedArea2D_def, unitTriangle2D_def]
  norm_num

/-- Reversing the orientation of `unitTetrahedron3D` negates its signed volume to $-\frac{1}{6}$. -/
theorem signedVolume3D_unitTetrahedron3D_reversed :
    signedVolume3D
      ![unitTetrahedron3D 0, unitTetrahedron3D 1, unitTetrahedron3D 3, unitTetrahedron3D 2] =
      -(1 / 6) := by
  rw [signedVolume3D_eq_sixth_triple, unitTetrahedron3D_def]
  norm_num

end Witnesses

end NumericalAnalysis.SimplicialDual
