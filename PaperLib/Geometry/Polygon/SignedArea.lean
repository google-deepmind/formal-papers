module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import TauCeti.Geometry.Polygon.Basic

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Bilinear Shoelace Sums and Oriented Planar Area of Polygons

Characteristic-free alternating bilinear shoelace sums for polygons in affine torsors over
commutative rings, together with oriented planar signed area in two-dimensional real inner product
spaces and `EuclideanSpace ℝ (Fin 2)`:

* **Alternating bilinear shoelace sums** (`Polygon.shoelaceAt`, `Polygon.shoelace`): for a
  commutative ring $R$, $R$-modules $V, M$, a $V$-torsor $P$, and $\omega : V \to_R V \to_R M$,
  `poly.shoelaceAt ω p₀` is independent of $p_0$ whenever $\forall v,\, \omega(v, v) = 0$ without
  assuming $2$ is invertible in $R$ (`Polygon.shoelaceAt_eq_shoelaceAt`), yielding `poly.shoelace ω`
  with its cyclic/reversal symmetries, vertex-insertion and edge-subdivision laws, closed forms for
  $n \le 4$, fan triangulation sums, and affine intertwining transport.
* **Oriented planar signed area** (`Polygon.signedArea`, `Orientation.areaForm_comp_linearMap`):
  pulling back `o.areaForm` along $L : E \to_{\mathbb{R}} E$ scales by $\det L$, so mapping a
  polygon by $f : P \to^{\mathrm{a}}_{\mathbb{R}} P$ scales signed area by $\det f_{\mathrm{lin}}$,
  translations preserve signed area, homotheties scale by $r^2$, and affine isometries preserve
  `|poly.signedArea o|`.
* **Coordinate Gauss--Green formulas, triangle volume, and witnesses**
  (`EuclideanGeometry.stdPlaneOrientation`, `Affine.Triangle.abs_signedArea_toPolygon_eq_volume`,
  `Polygon.unitSquarePolygon`, `Polygon.bowtiePolygon`): determinant and trapezoid shoelace sums on
  `EuclideanSpace ℝ (Fin 2)`, compatibility `|t.toPolygon.signedArea o| = t.volume`, and unit-square
  ($\pm 1$) and figure-eight ($0$) witnesses.

## Main declarations

* `Polygon.shoelaceAt`, `Polygon.shoelace`, `Polygon.shoelaceAt_eq_shoelaceAt`,
  `Polygon.shoelace_eq_shoelaceAt`, `Polygon.shoelace_eq_sum_vertex`,
  `Polygon.shoelace_eq_sum_vertex_filter`, `Polygon.shoelace_eq_sum_vsub_edge`,
  `Polygon.shoelaceAt_of_le_two`, `Polygon.shoelace_of_le_two`, `Polygon.shoelace_rotate`,
  `Polygon.shoelace_reverse`, `Polygon.shoelace_insertVertex`,
  `Polygon.shoelace_insertVertex_edgePath`, `Polygon.shoelace_three`,
  `Polygon.shoelace_four_eq_diag`, `Polygon.shoelace_four_eq_adj`,
  `Polygon.shoelace_eq_sum_fan_three`, `Polygon.shoelace_map_affineMap`,
  `Polygon.shoelace_map_vadd`, `Polygon.shoelace_map_homothety`.
* `Orientation.areaForm_comp_linearMap`, `Orientation.abs_areaForm_comp_linearIsometry`,
  `Orientation.abs_areaForm_comp_linearIsometryEquiv`,
  `Orientation.abs_areaForm_eq_norm_mul_norm_mul_sin_angle`,
  `Orientation.areaForm_ne_zero_iff_linearIndependent`,
  `Orientation.areaForm_ne_zero_iff_affineIndependent`.
* `Polygon.signedArea`, `Polygon.signedArea_rotate`, `Polygon.signedArea_reverse`,
  `Polygon.signedArea_neg_orientation`, `Polygon.signedArea_insertVertex`,
  `Polygon.signedArea_insertVertex_edgePath`, `Polygon.signedArea_map_affineMap`,
  `Polygon.signedArea_map_vadd`, `Polygon.signedArea_map_homothety`,
  `Polygon.abs_signedArea_map_affineIsometry`, `Polygon.abs_signedArea_map_affineIsometryEquiv`.
* `EuclideanGeometry.stdPlaneOrientation`, `EuclideanGeometry.stdPlaneOrientation_areaForm_apply`,
  `Polygon.signedArea_stdPlaneOrientation_eq_sum_det`,
  `Polygon.signedArea_stdPlaneOrientation_eq_trapezoid`,
  `Polygon.signedArea_stdPlaneOrientation_eq_sum_neg_y_dx`,
  `Affine.Triangle.abs_signedArea_toPolygon_eq_volume`,
  `Affine.Triangle.signedArea_toPolygon_ne_zero`, `Polygon.volume_toTriangle_eq_abs_signedArea`,
  `Polygon.signedArea_three_ne_zero_iff_hasNondegenerateVertices`,
  `Polygon.unitSquarePolygon`, `Polygon.signedArea_unitSquarePolygon`,
  `Polygon.signedArea_reverse_unitSquarePolygon`, `Polygon.bowtiePolygon`,
  `Polygon.hasNondegenerateVertices_bowtiePolygon`, `Polygon.hasNondegenerateEdges_bowtiePolygon`,
  `Polygon.signedArea_bowtiePolygon`.

## References

* Alexander Skutin, *Cosmology of Plane Geometry*, arXiv:1908.05084 (2019) (source licensed
  under CC BY 4.0).
-/

public section

open Module
open scoped RealInnerProductSpace

/-! ### Section 1: Characteristic-Free Alternating Bilinear Shoelace Sums -/

namespace Polygon

section Shoelace

variable {R V M P : Type*} {n : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]

/-- Anchored bilinear shoelace sum $\sum_{i \in \mathrm{Fin}\,n}
\omega(p_i -_{\mathrm{v}} p_0, p_{i+1} -_{\mathrm{v}} p_0)$ of `poly : Polygon P n` at `p₀ : P`. -/
def shoelaceAt (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) : M :=
  ∑ i : Fin n, ω (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ p₀)

/-- Definitional expansion of `Polygon.shoelaceAt`. -/
theorem shoelaceAt_def (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt ω p₀ = ∑ i : Fin n, ω (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ p₀) := by rfl

/-- The anchored shoelace sum of the zero bilinear form vanishes. -/
@[simp, grind =] theorem shoelaceAt_zero_left (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt (0 : V →ₗ[R] V →ₗ[R] M) p₀ = 0 := by simp [shoelaceAt]

/-- `Polygon.shoelaceAt` is additive in the bilinear form `ω`. -/
@[simp, grind =] theorem shoelaceAt_add (ω₁ ω₂ : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt (ω₁ + ω₂) p₀ = poly.shoelaceAt ω₁ p₀ + poly.shoelaceAt ω₂ p₀ := by
  simp [shoelaceAt, Finset.sum_add_distrib]

/-- Negating the bilinear form `ω` negates `Polygon.shoelaceAt`. -/
@[simp, grind =] theorem shoelaceAt_neg (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt (-ω) p₀ = -poly.shoelaceAt ω p₀ := by simp [shoelaceAt, Finset.sum_neg_distrib]

/-- `Polygon.shoelaceAt` respects subtraction in the bilinear form `ω`. -/
@[simp, grind =] theorem shoelaceAt_sub (ω₁ ω₂ : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt (ω₁ - ω₂) p₀ = poly.shoelaceAt ω₁ p₀ - poly.shoelaceAt ω₂ p₀ := by
  simp [shoelaceAt, Finset.sum_sub_distrib]

/-- `Polygon.shoelaceAt` is homogeneous in the bilinear form `ω`. -/
@[simp, grind =]
theorem shoelaceAt_smul (c : R) (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.shoelaceAt (c • ω) p₀ = c • poly.shoelaceAt ω p₀ := by simp [shoelaceAt, Finset.smul_sum]

/-- A $0$-vertex polygon has anchored shoelace sum $0$. -/
@[simp, grind =]
theorem shoelaceAt_zero_vertices (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P 0) :
    poly.shoelaceAt ω p₀ = 0 := by simp [shoelaceAt]

/-- A constant polygon anchored at its own constant point has anchored shoelace sum $0$. -/
@[simp, grind =] theorem shoelaceAt_const_self (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) :
    (⟨fun _ ↦ p₀⟩ : Polygon P n).shoelaceAt ω p₀ = 0 := by simp [shoelaceAt]

/-- For an alternating bilinear map `ω`, any $1$-vertex polygon has anchored shoelace sum $0$. -/
theorem shoelaceAt_one_vertex {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ : P)
    (poly : Polygon P 1) : poly.shoelaceAt ω p₀ = 0 := by
  rw [shoelaceAt_def, Fin.sum_univ_one, Subsingleton.elim (finRotate 1 0) 0, hω]

/-- Cyclic vertex relabelling `Polygon.rotate` preserves `Polygon.shoelaceAt` for every bilinear
map `ω`. -/
@[simp, grind =] theorem shoelaceAt_rotate (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.rotate.shoelaceAt ω p₀ = poly.shoelaceAt ω p₀ := by
  simp only [shoelaceAt_def, rotate_apply]
  exact Equiv.sum_comp (finRotate n) (fun j ↦ ω (poly j -ᵥ p₀) (poly (finRotate n j) -ᵥ p₀))

/-- Discrete Stokes edge-displacement form of `Polygon.shoelaceAt` for an alternating bilinear map:
$\sum_i \omega(p_i -_{\mathrm{v}} p_0, p_{i+1} -_{\mathrm{v}} p_i)$. -/
theorem shoelaceAt_eq_sum_vsub_edge {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ : P)
    (poly : Polygon P n) :
    poly.shoelaceAt ω p₀ = ∑ i : Fin n, ω (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ poly i) := by
  rw [shoelaceAt_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← vsub_add_vsub_cancel (poly (finRotate n i)) (poly i) p₀, map_add, hω, add_zero]

/-- **Characteristic-free basepoint independence**: if `∀ v, ω v v = 0`, then `poly.shoelaceAt ω p₀`
is independent of `p₀ : P` over any commutative ring `R`. -/
theorem shoelaceAt_eq_shoelaceAt {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ q₀ : P)
    (poly : Polygon P n) : poly.shoelaceAt ω p₀ = poly.shoelaceAt ω q₀ := by
  set d : V := q₀ -ᵥ p₀
  have hshift : ∀ x : P, x -ᵥ p₀ = (x -ᵥ q₀) + d := fun x ↦ (vsub_add_vsub_cancel x q₀ p₀).symm
  have hterm : ∀ i : Fin n,
      ω (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ p₀) =
        ω (poly i -ᵥ q₀) (poly (finRotate n i) -ᵥ q₀) +
          (ω (poly i -ᵥ q₀) d - ω (poly (finRotate n i) -ᵥ q₀) d) := by
    intro i
    rw [hshift (poly i), hshift (poly (finRotate n i))]
    simp only [map_add, LinearMap.add_apply, hω d, add_zero]
    rw [← LinearMap.IsAlt.neg hω (poly (finRotate n i) -ᵥ q₀) d, sub_eq_add_neg, add_assoc]
    exact congrArg _ (add_comm _ _)
  simp_rw [shoelaceAt_def, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n) (fun j ↦ ω (poly j -ᵥ q₀) d), sub_self, add_zero]

/-- Basepoint-free bilinear shoelace sum of `poly : Polygon P n` in a $V$-torsor `P`. -/
noncomputable def shoelace (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) : M :=
  poly.shoelaceAt ω (Classical.arbitrary P)

/-- Definitional expansion of `Polygon.shoelace`. -/
theorem shoelace_def (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.shoelace ω = poly.shoelaceAt ω (Classical.arbitrary P) := by rfl

/-- For an alternating bilinear map `ω`, `poly.shoelace ω` agrees with `poly.shoelaceAt ω p₀` at
every basepoint `p₀ : P`. -/
theorem shoelace_eq_shoelaceAt {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ : P)
    (poly : Polygon P n) : poly.shoelace ω = poly.shoelaceAt ω p₀ :=
  shoelaceAt_eq_shoelaceAt hω (Classical.arbitrary P) p₀ poly

/-- Vertex-anchored fan formula for `Polygon.shoelace` at any vertex `poly k` (`k : Fin n`). -/
theorem shoelace_eq_sum_vertex {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P n)
    (k : Fin n) :
    poly.shoelace ω = ∑ i : Fin n, ω (poly i -ᵥ poly k) (poly (finRotate n i) -ᵥ poly k) :=
  poly.shoelace_eq_shoelaceAt hω (poly k)

/-- Filtered vertex-anchored fan formula omitting the two incident edges `i = k` and
`finRotate n i = k` where an argument of `ω` vanishes. -/
theorem shoelace_eq_sum_vertex_filter {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (poly : Polygon P n) (k : Fin n) :
    poly.shoelace ω =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ k ∧ finRotate n i ≠ k),
        ω (poly i -ᵥ poly k) (poly (finRotate n i) -ᵥ poly k) := by
  rw [poly.shoelace_eq_sum_vertex hω k]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
  by_cases hik : i = k
  · simp [hik]
  · have hrot : finRotate n i = k := by simpa [hik] using hi
    simp [hrot]

/-- Edge-displacement formula for `Polygon.shoelace` relative to any basepoint `p₀ : P`. -/
theorem shoelace_eq_sum_vsub_edge {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ : P)
    (poly : Polygon P n) :
    poly.shoelace ω = ∑ i : Fin n, ω (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ poly i) :=
  (poly.shoelace_eq_shoelaceAt hω p₀).trans (poly.shoelaceAt_eq_sum_vsub_edge hω p₀)

/-- The shoelace sum of the zero bilinear form vanishes. -/
@[simp, grind =] theorem shoelace_zero_left (poly : Polygon P n) :
    poly.shoelace (0 : V →ₗ[R] V →ₗ[R] M) = 0 := poly.shoelaceAt_zero_left _

/-- `Polygon.shoelace` is additive in the bilinear form `ω`. -/
@[simp, grind =] theorem shoelace_add (ω₁ ω₂ : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.shoelace (ω₁ + ω₂) = poly.shoelace ω₁ + poly.shoelace ω₂ := poly.shoelaceAt_add ω₁ ω₂ _

/-- Negating the bilinear form `ω` negates `Polygon.shoelace`. -/
@[simp, grind =] theorem shoelace_neg (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.shoelace (-ω) = -poly.shoelace ω := poly.shoelaceAt_neg ω _

/-- `Polygon.shoelace` respects subtraction in the bilinear form `ω`. -/
@[simp, grind =] theorem shoelace_sub (ω₁ ω₂ : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.shoelace (ω₁ - ω₂) = poly.shoelace ω₁ - poly.shoelace ω₂ := poly.shoelaceAt_sub ω₁ ω₂ _

/-- `Polygon.shoelace` is homogeneous in the bilinear form `ω`. -/
@[simp, grind =] theorem shoelace_smul (c : R) (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.shoelace (c • ω) = c • poly.shoelace ω := poly.shoelaceAt_smul c ω _

/-- A $0$-vertex polygon has `shoelace` equal to $0$ for every bilinear map `ω`. -/
@[simp, grind =] theorem shoelace_zero_vertices (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P 0) :
    poly.shoelace ω = 0 := poly.shoelaceAt_zero_vertices ω _

/-- A constant polygon has `shoelace` equal to $0$ for every alternating bilinear map `ω`. -/
theorem shoelace_const {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (c : P) :
    (⟨fun _ ↦ c⟩ : Polygon P n).shoelace ω = 0 := by
  rw [shoelace_eq_shoelaceAt hω c, shoelaceAt_const_self]

/-- For an alternating bilinear map `ω`, any $1$-vertex polygon has `shoelace` equal to $0$. -/
theorem shoelace_one_vertex {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P 1) :
    poly.shoelace ω = 0 := poly.shoelaceAt_one_vertex hω _

/-- For an alternating bilinear map `ω`, any $2$-vertex polygon has `shoelace` equal to $0$. -/
theorem shoelace_two_vertices {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P 2) :
    poly.shoelace ω = 0 := by
  rw [poly.shoelace_eq_sum_vertex hω 0, Fin.sum_univ_two]
  have h1 : finRotate 2 1 = 0 := by decide
  rw [h1]; simp

/-- For an alternating bilinear map `ω`, any $2$-vertex polygon has anchored shoelace sum $0$. -/
theorem shoelaceAt_two_vertices {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (p₀ : P) (poly : Polygon P 2) : poly.shoelaceAt ω p₀ = 0 :=
  (poly.shoelace_eq_shoelaceAt hω p₀).symm.trans (poly.shoelace_two_vertices hω)

/-- Any polygon with at most two vertices has anchored shoelace sum $0$ for alternating `ω`. -/
theorem shoelaceAt_of_le_two {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (hn : n ≤ 2) (p₀ : P) (poly : Polygon P n) : poly.shoelaceAt ω p₀ = 0 := by
  interval_cases n
  exacts [poly.shoelaceAt_zero_vertices ω p₀, poly.shoelaceAt_one_vertex hω p₀,
    poly.shoelaceAt_two_vertices hω p₀]

/-- Any polygon with at most two vertices has `shoelace` equal to $0$ for alternating `ω`. -/
theorem shoelace_of_le_two {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (hn : n ≤ 2)
    (poly : Polygon P n) : poly.shoelace ω = 0 := by
  interval_cases n
  exacts [poly.shoelace_zero_vertices ω, poly.shoelace_one_vertex hω,
    poly.shoelace_two_vertices hω]

/-- Cyclic relabelling `Polygon.rotate` preserves `Polygon.shoelace` for every bilinear map `ω`. -/
@[simp, grind =] theorem shoelace_rotate (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.rotate.shoelace ω = poly.shoelace ω := poly.shoelaceAt_rotate ω _

/-- Iterated cyclic relabelling `Polygon.rotate^[k]` preserves `Polygon.shoelace`. -/
@[simp, grind =]
theorem shoelace_iterate_rotate (ω : V →ₗ[R] V →ₗ[R] M) (k : ℕ) (poly : Polygon P n) :
    (Polygon.rotate^[k] poly).shoelace ω = poly.shoelace ω := by
  induction k generalizing poly <;> simp [Function.iterate_succ_apply, *]

/-- Reversing the cyclic order of vertices negates `Polygon.shoelaceAt` for alternating `ω`. -/
theorem shoelaceAt_reverse {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ : P)
    (poly : Polygon P n) : poly.reverse.shoelaceAt ω p₀ = -poly.shoelaceAt ω p₀ := by
  rw [shoelaceAt_def, shoelaceAt_def, ← Finset.sum_neg_distrib]
  let e : Fin n ≃ Fin n := (finRotate n).trans (Equiv.neg (Fin n))
  rw [← e.sum_comp (fun j ↦ -ω (poly j -ᵥ p₀) (poly (finRotate n j) -ᵥ p₀))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [e, Equiv.trans_apply, Equiv.neg_apply, reverse_apply, Fin.finRotate_neg_finRotate]
  exact (LinearMap.IsAlt.neg hω _ _).symm

/-- Reversing the cyclic order of vertices negates `Polygon.shoelace` for alternating `ω`. -/
theorem shoelace_reverse {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P n) :
    poly.reverse.shoelace ω = -poly.shoelace ω := poly.shoelaceAt_reverse hω _

/-- **Triangle-addition formula under vertex insertion**: inserting `c` after vertex `i` adds
$\omega(c -_{\mathrm{v}} p_i, p_{i+1} -_{\mathrm{v}} p_i)$ to `poly.shoelace ω`. -/
theorem shoelace_insertVertex {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P n)
    (i : Fin n) (c : P) :
    (poly.insertVertex i c).shoelace ω =
      poly.shoelace ω + ω (c -ᵥ poly i) (poly (finRotate n i) -ᵥ poly i) := by
  rw [(poly.insertVertex i c).shoelace_eq_shoelaceAt hω (poly i),
    poly.shoelace_eq_shoelaceAt hω (poly i), shoelaceAt_def, shoelaceAt_def,
    Fin.sum_univ_succAbove _ i.succ, insertVertex_apply_succ_self,
    insertVertex_apply_finRotate_succ_self, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk
    rw [Fin.succAbove_succ_self, insertVertex_apply_castSucc_self]
    simp
  · rw [Fin.finRotate_succ_succAbove_of_ne hk, insertVertex_apply_succAbove,
      insertVertex_apply_succAbove]

/-- **Subdivision invariance**: inserting any point `poly.edgePath R i s` ($s \in R$) on the affine
line of edge `i` leaves `poly.shoelace ω` unchanged. -/
theorem shoelace_insertVertex_edgePath {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (poly : Polygon P n) (i : Fin n) (s : R) :
    (poly.insertVertex i (poly.edgePath R i s)).shoelace ω = poly.shoelace ω := by
  rw [shoelace_insertVertex hω, edgePath, AffineMap.lineMap_apply, vadd_vsub, map_smul,
    LinearMap.smul_apply, hω, smul_zero, add_zero]

/-- Closed form of `Polygon.shoelace` for a $3$-gon:
`poly.shoelace ω = ω (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0)`. -/
theorem shoelace_three {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P 3) :
    poly.shoelace ω = ω (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) := by
  rw [poly.shoelace_eq_sum_vertex hω 0, Fin.sum_univ_three]
  have hrot : finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
  rw [hrot.1, hrot.2]; simp

/-- **Varignon diagonal formula for quadrilaterals**: for any $4$-gon `poly : Polygon P 4` and
alternating `ω`, `poly.shoelace ω = ω (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1)`. -/
theorem shoelace_four_eq_diag {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P 4) :
    poly.shoelace ω = ω (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1) := by
  rw [poly.shoelace_eq_sum_vertex hω 0, Fin.sum_univ_four]
  simp only [finRotate_apply, Fin.reduceAdd, vsub_self, map_zero, LinearMap.zero_apply,
    zero_add, add_zero]
  rw [← LinearMap.IsAlt.neg hω (poly 2 -ᵥ poly 0) (poly 1 -ᵥ poly 0), ← map_neg,
    ← map_add, add_comm, ← sub_eq_add_neg, vsub_sub_vsub_cancel_right]

/-- **Adjacent-edge decomposition for quadrilaterals** `poly : Polygon P 4` and alternating `ω`. -/
theorem shoelace_four_eq_adj {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (poly : Polygon P 4) :
    poly.shoelace ω =
      ω (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 1) +
        ω (poly 3 -ᵥ poly 2) (poly 0 -ᵥ poly 3) := by
  rw [poly.shoelace_eq_sum_vertex hω 0, Fin.sum_univ_four]
  simp only [finRotate_apply, Fin.reduceAdd, vsub_self, map_zero, LinearMap.zero_apply,
    zero_add, add_zero]
  have hv1 : poly 2 -ᵥ poly 0 = (poly 2 -ᵥ poly 1) + (poly 1 -ᵥ poly 0) :=
    (vsub_add_vsub_cancel _ _ _).symm
  have hv2 : poly 2 -ᵥ poly 0 = -((poly 0 -ᵥ poly 3) + (poly 3 -ᵥ poly 2)) := by
    rw [vsub_add_vsub_cancel, neg_vsub_eq_vsub_rev]
  have hv3 : poly 3 -ᵥ poly 0 = -(poly 0 -ᵥ poly 3) := (neg_vsub_eq_vsub_rev _ _).symm
  congr 1
  · rw [hv1, map_add, hω, add_zero]
  · rw [hv2, hv3, map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_add, LinearMap.add_apply,
      hω, zero_add]

/-- **Fan triangulation decomposition**: relative to any vertex `poly k`, `poly.shoelace ω` equals
the sum of the $3$-gon shoelace values of the fan triangles `(poly k, poly i, poly (finRotate n i))`
over $i \in \mathrm{Fin}\,n$. -/
theorem shoelace_eq_sum_fan_three {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (poly : Polygon P n) (k : Fin n) :
    poly.shoelace ω =
      ∑ i : Fin n, (⟨![poly k, poly i, poly (finRotate n i)]⟩ : Polygon P 3).shoelace ω := by
  rw [poly.shoelace_eq_sum_vertex hω k]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [shoelace_three hω]; rfl

end Shoelace

section ShoelaceMap

variable {R V M P V' M' P' : Type*} {n : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
variable [AddCommGroup V'] [Module R V'] [AddCommGroup M'] [Module R M'] [AddTorsor V' P']

/-- Intertwining transport of `Polygon.shoelaceAt` under an affine map `f : P →ᵃ[R] P'` at
basepoint `f p₀`, holding unconditionally without alternation assumptions. -/
theorem shoelaceAt_map_affineMap (f : P →ᵃ[R] P') {ω : V →ₗ[R] V →ₗ[R] M}
    {ω' : V' →ₗ[R] V' →ₗ[R] M'} (g : M →ₗ[R] M')
    (hinter : ∀ u v : V, ω' (f.linear u) (f.linear v) = g (ω u v))
    (p₀ : P) (poly : Polygon P n) :
    (poly.map f).shoelaceAt ω' (f p₀) = g (poly.shoelaceAt ω p₀) := by
  rw [shoelaceAt_def, shoelaceAt_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_apply, ← AffineMap.linear_apply_vsub, hinter]

/-- **Bilinear transport of `Polygon.shoelace` along an affine map**: if `ω'` is alternating on
`V'` and `g : M →ₗ[R] M'` intertwines `ω' ∘ (f.linear × f.linear)` with `ω`, then
`(poly.map f).shoelace ω' = g (poly.shoelace ω)`. -/
theorem shoelace_map_affineMap (f : P →ᵃ[R] P') {ω : V →ₗ[R] V →ₗ[R] M}
    {ω' : V' →ₗ[R] V' →ₗ[R] M'} (hω' : ∀ v', ω' v' v' = 0) (g : M →ₗ[R] M')
    (hinter : ∀ u v : V, ω' (f.linear u) (f.linear v) = g (ω u v))
    (poly : Polygon P n) :
    (poly.map f).shoelace ω' = g (poly.shoelace ω) := by
  rw [(poly.map f).shoelace_eq_shoelaceAt hω' (f (Classical.arbitrary P)),
    shoelaceAt_map_affineMap f g hinter, shoelace_def]

end ShoelaceMap

section ShoelaceEndo

variable {R V M P : Type*} {n : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]

/-- Translation by any vector `v : V` preserves `Polygon.shoelace` for alternating `ω`. -/
theorem shoelace_map_vadd {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (v : V)
    (poly : Polygon P n) :
    (poly.map (fun x ↦ v +ᵥ x)).shoelace ω = poly.shoelace ω := by
  let p₀ : P := Classical.arbitrary P
  rw [(poly.map (fun x ↦ v +ᵥ x)).shoelace_eq_shoelaceAt hω (v +ᵥ p₀),
    poly.shoelace_eq_shoelaceAt hω p₀, shoelaceAt_def, shoelaceAt_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [vadd_vsub_vadd_cancel_left]

/-- Homothety of center `c : P` and ratio `r : R` scales `Polygon.shoelace` by `r ^ 2`. -/
theorem shoelace_map_homothety {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (c : P) (r : R)
    (poly : Polygon P n) :
    (poly.map (AffineMap.homothety c r)).shoelace ω = (r ^ 2) • poly.shoelace ω := by
  refine shoelace_map_affineMap (AffineMap.homothety c r) hω (LinearMap.lsmul R M (r ^ 2))
    (fun u v ↦ ?_) poly
  simp [AffineMap.homothety_linear, sq, mul_smul]

end ShoelaceEndo

end Polygon

/-! ### Section 2: Linear Scaling of `Orientation.areaForm` and Oriented Planar Signed Area -/

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Pulling back `o.areaForm` along any `L : E →ₗ[ℝ] E` scales by `LinearMap.det L`. -/
theorem areaForm_comp_linearMap (o : Orientation ℝ E (Fin 2)) (L : E →ₗ[ℝ] E) (x y : E) :
    o.areaForm (L x) (L y) = LinearMap.det L * o.areaForm x y := by
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : o.volumeForm = b.toBasis.det :=
    o.volumeForm_robust b (o.finOrthonormalBasis_orientation Nat.two_pos Fact.out)
  have hcomp : ![L x, L y] = L ∘ ![x, y] := by ext i; fin_cases i <;> rfl
  rw [o.areaForm_to_volumeForm, o.areaForm_to_volumeForm, hb, hcomp, b.toBasis.det_comp]

/-- Every linear isometry `φ : E →ₗᵢ[ℝ] E` of `(E, o)` preserves `|o.areaForm x y|`. -/
@[simp, grind =]
theorem abs_areaForm_comp_linearIsometry (o : Orientation ℝ E (Fin 2)) (φ : E →ₗᵢ[ℝ] E)
    (x y : E) : |o.areaForm (φ x) (φ y)| = |o.areaForm x y| := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  change |o.areaForm (φ.toLinearMap x) (φ.toLinearMap y)| = |o.areaForm x y|
  rw [o.areaForm_comp_linearMap, abs_mul, ← LinearMap.normDet_eq_abs_det, φ.normDet_eq_one,
    one_mul]

/-- Every linear isometric automorphism of `(E, o)` preserves `|o.areaForm x y|`. -/
@[simp, grind =]
theorem abs_areaForm_comp_linearIsometryEquiv (o : Orientation ℝ E (Fin 2))
    (φ : E ≃ₗᵢ[ℝ] E) (x y : E) : |o.areaForm (φ x) (φ y)| = |o.areaForm x y| :=
  o.abs_areaForm_comp_linearIsometry φ.toLinearIsometry x y

/-- Magnitude identity `|o.areaForm x y| = ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y)`
holding for all `x y : E`. -/
theorem abs_areaForm_eq_norm_mul_norm_mul_sin_angle (o : Orientation ℝ E (Fin 2)) (x y : E) :
    |o.areaForm x y| = ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y) := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm x y
  have hpyth := o.inner_sq_add_areaForm_sq x y
  have hsq : ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ = o.areaForm x y ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
  rw [hsq, Real.sqrt_sq_eq_abs] at hsin
  linarith

/-- Two vectors `x y : E` satisfy `o.areaForm x y ≠ 0` iff `![x, y]` is linearly independent. -/
theorem areaForm_ne_zero_iff_linearIndependent (o : Orientation ℝ E (Fin 2)) {x y : E} :
    o.areaForm x y ≠ 0 ↔ LinearIndependent ℝ ![x, y] := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  let b := o.finOrthonormalBasis Nat.two_pos Fact.out
  have hb : o.volumeForm = b.toBasis.det :=
    o.volumeForm_robust b (o.finOrthonormalBasis_orientation Nat.two_pos Fact.out)
  rw [o.areaForm_to_volumeForm, hb, ← isUnit_iff_ne_zero, ← b.toBasis.is_basis_iff_det]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card h, Fintype.card_fin, (Fact.out : finrank ℝ E = 2)])

private lemma affineIndependent_fin_three_iff_linearIndependent_vsub
    {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P] {a b c : P} :
    AffineIndependent R ![a, b, c] ↔ LinearIndependent R ![b -ᵥ a, c -ᵥ a] := by
  rw [affineIndependent_iff_linearIndependent_vsub R ![a, b, c] 0]
  let e : {k : Fin 3 // k ≠ 0} ≃ Fin 2 := ⟨fun ⟨k, hk⟩ ↦ k.pred hk,
    fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.succ_pred k hk),
    fun j ↦ Fin.pred_succ j⟩
  rw [← linearIndependent_equiv e.symm]
  have hfam : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![a, b, c] k -ᵥ ![a, b, c] 0) ∘ e.symm) =
      ![b -ᵥ a, c -ᵥ a] := by ext j; fin_cases j <;> rfl
  rw [hfam]

/-- Three points `a b c : P` satisfy `o.areaForm (b -ᵥ a) (c -ᵥ a) ≠ 0` iff `![a, b, c]` is
affinely independent over `ℝ`. -/
theorem areaForm_ne_zero_iff_affineIndependent {P : Type*} [AddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (a b c : P) :
    o.areaForm (b -ᵥ a) (c -ᵥ a) ≠ 0 ↔ AffineIndependent ℝ ![a, b, c] :=
  o.areaForm_ne_zero_iff_linearIndependent.trans
    affineIndependent_fin_three_iff_linearIndependent_vsub.symm

end Orientation

namespace Polygon

section SignedAreaAffine

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]

/-- Oriented planar signed area $\frac{1}{2}\, \mathrm{shoelace}_{\omega_o}(\mathrm{poly})$ of a
polygon `poly : Polygon P n` over an oriented two-dimensional real inner product space `(E, o)`. -/
noncomputable def signedArea (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : ℝ :=
  2⁻¹ * poly.shoelace o.areaForm

/-- Definitional expansion of `Polygon.signedArea`. -/
theorem signedArea_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.signedArea o = 2⁻¹ * poly.shoelace o.areaForm := by rfl

/-- Evaluation of `Polygon.signedArea` via `Polygon.shoelaceAt` at any basepoint `p₀ : P`. -/
theorem signedArea_eq_shoelaceAt (o : Orientation ℝ E (Fin 2)) (p₀ : P) (poly : Polygon P n) :
    poly.signedArea o = 2⁻¹ * poly.shoelaceAt o.areaForm p₀ := by
  rw [signedArea_def, poly.shoelace_eq_shoelaceAt o.areaForm_apply_self p₀]

/-- Vertex-anchored fan formula for `Polygon.signedArea` relative to any vertex `poly k`. -/
theorem signedArea_eq_sum_vertex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (k : Fin n) :
    poly.signedArea o =
      2⁻¹ * ∑ i : Fin n, o.areaForm (poly i -ᵥ poly k) (poly (finRotate n i) -ᵥ poly k) := by
  rw [signedArea_def, poly.shoelace_eq_sum_vertex o.areaForm_apply_self k]

/-- Edge-displacement formula for `Polygon.signedArea` relative to any basepoint `p₀ : P`. -/
theorem signedArea_eq_sum_vsub_edge (o : Orientation ℝ E (Fin 2)) (p₀ : P) (poly : Polygon P n) :
    poly.signedArea o =
      2⁻¹ * ∑ i : Fin n, o.areaForm (poly i -ᵥ p₀) (poly (finRotate n i) -ᵥ poly i) := by
  rw [signedArea_def, poly.shoelace_eq_sum_vsub_edge o.areaForm_apply_self p₀]

/-- A $0$-vertex polygon has signed area $0$. -/
@[simp, grind =]
theorem signedArea_zero_vertices (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 0) :
    poly.signedArea o = 0 := by simp [signedArea]

/-- A constant polygon has signed area $0$. -/
theorem signedArea_const (o : Orientation ℝ E (Fin 2)) (c : P) :
    (⟨fun _ ↦ c⟩ : Polygon P n).signedArea o = 0 := by
  rw [signedArea_def, shoelace_const o.areaForm_apply_self, mul_zero]

/-- Any $1$-vertex polygon has signed area $0$. -/
theorem signedArea_one_vertex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 1) :
    poly.signedArea o = 0 := by
  rw [signedArea_def, poly.shoelace_one_vertex o.areaForm_apply_self, mul_zero]

/-- Any $2$-vertex polygon has signed area $0$. -/
theorem signedArea_two_vertices (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 2) :
    poly.signedArea o = 0 := by
  rw [signedArea_def, poly.shoelace_two_vertices o.areaForm_apply_self, mul_zero]

/-- Any polygon with at most two vertices has signed area $0$. -/
theorem signedArea_of_le_two (o : Orientation ℝ E (Fin 2)) (hn : n ≤ 2) (poly : Polygon P n) :
    poly.signedArea o = 0 := by
  rw [signedArea_def, poly.shoelace_of_le_two o.areaForm_apply_self hn, mul_zero]

/-- Cyclic relabelling `Polygon.rotate` preserves `Polygon.signedArea`. -/
@[simp, grind =] theorem signedArea_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.rotate.signedArea o = poly.signedArea o := by simp [signedArea]

/-- Iterated cyclic relabelling `Polygon.rotate^[k]` preserves `Polygon.signedArea`. -/
@[simp, grind =]
theorem signedArea_iterate_rotate (o : Orientation ℝ E (Fin 2)) (k : ℕ) (poly : Polygon P n) :
    (Polygon.rotate^[k] poly).signedArea o = poly.signedArea o := by simp [signedArea]

/-- Reversing vertex cyclic order negates `Polygon.signedArea`. -/
@[simp, grind =] theorem signedArea_reverse (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.reverse.signedArea o = -poly.signedArea o := by
  rw [signedArea_def, signedArea_def, poly.shoelace_reverse o.areaForm_apply_self, mul_neg]

/-- Reversing the ambient plane orientation negates `Polygon.signedArea`. -/
@[simp, grind =]
theorem signedArea_neg_orientation (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.signedArea (-o) = -poly.signedArea o := by simp [signedArea]

/-- **Triangle-addition formula for `Polygon.signedArea` under vertex insertion**: inserting `c`
after vertex `i` adds $\frac{1}{2}\, \omega_o(c -_{\mathrm{v}} p_i, p_{i+1} -_{\mathrm{v}} p_i)$. -/
theorem signedArea_insertVertex (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (i : Fin n)
    (c : P) :
    (poly.insertVertex i c).signedArea o =
      poly.signedArea o + 2⁻¹ * o.areaForm (c -ᵥ poly i) (poly (finRotate n i) -ᵥ poly i) := by
  rw [signedArea_def, signedArea_def, poly.shoelace_insertVertex o.areaForm_apply_self, mul_add]

/-- **Subdivision invariance of `Polygon.signedArea`**: inserting a vertex on `poly.edgePath ℝ i s`
leaves `poly.signedArea o` unchanged. -/
@[simp, grind =]
theorem signedArea_insertVertex_edgePath (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n)
    (i : Fin n) (s : ℝ) :
    (poly.insertVertex i (poly.edgePath ℝ i s)).signedArea o = poly.signedArea o := by
  rw [signedArea_def, signedArea_def, poly.shoelace_insertVertex_edgePath o.areaForm_apply_self]

/-- Closed form of `Polygon.signedArea` for a $3$-gon. -/
theorem signedArea_three (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    poly.signedArea o = 2⁻¹ * o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) := by
  rw [signedArea_def, poly.shoelace_three o.areaForm_apply_self]

/-- A $3$-gon in an oriented Euclidean plane has nonzero signed area iff
`poly.HasNondegenerateVertices ℝ`. -/
theorem signedArea_three_ne_zero_iff_hasNondegenerateVertices (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 3) :
    poly.signedArea o ≠ 0 ↔ poly.HasNondegenerateVertices ℝ := by
  rw [signedArea_three, mul_ne_zero_iff_left (by norm_num : (2⁻¹ : ℝ) ≠ 0),
    o.areaForm_ne_zero_iff_affineIndependent]
  refine ⟨fun h i ↦ ?_, fun h ↦ h 0⟩
  fin_cases i <;> dsimp
  exacts [h, h.comm_left.comm_right, h.comm_right.comm_left]

/-- **Varignon diagonal formula for planar quadrilateral signed area**. -/
theorem signedArea_four_eq_diag (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    poly.signedArea o = 2⁻¹ * o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1) := by
  rw [signedArea_def, poly.shoelace_four_eq_diag o.areaForm_apply_self]

/-- **Adjacent-edge formula for planar quadrilateral signed area**. -/
theorem signedArea_four_eq_adj (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    poly.signedArea o =
      2⁻¹ * (o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 1) +
        o.areaForm (poly 3 -ᵥ poly 2) (poly 0 -ᵥ poly 3)) := by
  rw [signedArea_def, poly.shoelace_four_eq_adj o.areaForm_apply_self]

/-- Fan triangulation sum for `Polygon.signedArea` relative to any vertex `poly k`. -/
theorem signedArea_eq_sum_fan_three (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (k : Fin n) :
    poly.signedArea o =
      ∑ i : Fin n, (⟨![poly k, poly i, poly (finRotate n i)]⟩ : Polygon P 3).signedArea o := by
  rw [signedArea_def, poly.shoelace_eq_sum_fan_three o.areaForm_apply_self k, Finset.mul_sum]
  rfl

/-- **Affine Jacobian scaling**: mapping `poly` by `f : P →ᵃ[ℝ] P` multiplies `poly.signedArea o`
by `LinearMap.det f.linear`. -/
theorem signedArea_map_affineMap (o : Orientation ℝ E (Fin 2)) (f : P →ᵃ[ℝ] P)
    (poly : Polygon P n) :
    (poly.map f).signedArea o = LinearMap.det f.linear * poly.signedArea o := by
  rw [signedArea_def, signedArea_def,
    shoelace_map_affineMap f o.areaForm_apply_self (LinearMap.lsmul ℝ ℝ (LinearMap.det f.linear))
      (fun u v ↦ o.areaForm_comp_linearMap f.linear u v) poly]
  simp only [LinearMap.lsmul_apply, smul_eq_mul]; ring

/-- Translation of a planar polygon by any vector `v : E` preserves `Polygon.signedArea`. -/
@[simp, grind =]
theorem signedArea_map_vadd (o : Orientation ℝ E (Fin 2)) (v : E) (poly : Polygon P n) :
    (poly.map (fun x ↦ v +ᵥ x)).signedArea o = poly.signedArea o := by
  rw [signedArea_def, signedArea_def, poly.shoelace_map_vadd o.areaForm_apply_self v]

/-- Homothety of center `c : P` and ratio `r : ℝ` scales `Polygon.signedArea` by `r ^ 2`. -/
theorem signedArea_map_homothety (o : Orientation ℝ E (Fin 2)) (c : P) (r : ℝ)
    (poly : Polygon P n) :
    (poly.map (AffineMap.homothety c r)).signedArea o = r ^ 2 * poly.signedArea o := by
  rw [signedArea_def, signedArea_def, poly.shoelace_map_homothety o.areaForm_apply_self c r,
    smul_eq_mul]
  ring

end SignedAreaAffine

section SignedAreaMetric

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Every affine isometry `f : P →ᵃⁱ[ℝ] P` preserves `|poly.signedArea o|`. -/
@[simp, grind =]
theorem abs_signedArea_map_affineIsometry (o : Orientation ℝ E (Fin 2)) (f : P →ᵃⁱ[ℝ] P)
    (poly : Polygon P n) :
    |(poly.map f).signedArea o| = |poly.signedArea o| := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  change |(poly.map f.toAffineMap).signedArea o| = |poly.signedArea o|
  rw [signedArea_map_affineMap, abs_mul, f.linear_eq_linearIsometry,
    ← LinearMap.normDet_eq_abs_det, f.linearIsometry.normDet_eq_one, one_mul]

/-- Every affine isometric equivalence `f : P ≃ᵃⁱ[ℝ] P` of a Euclidean plane preserves
`|poly.signedArea o|`. -/
@[simp, grind =]
theorem abs_signedArea_map_affineIsometryEquiv (o : Orientation ℝ E (Fin 2)) (f : P ≃ᵃⁱ[ℝ] P)
    (poly : Polygon P n) :
    |(poly.map f).signedArea o| = |poly.signedArea o| :=
  abs_signedArea_map_affineIsometry o f.toAffineIsometry poly

end SignedAreaMetric

end Polygon

/-! ### Section 3: Coordinate Gauss--Green Formulas, Triangle Volume, and Planar Witnesses -/

namespace EuclideanGeometry

/-- Dimension fact `finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2` enabling `Orientation.areaForm` and
`Polygon.signedArea` directly on `EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instFactFinrankEuclideanSpaceFinTwo :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- Canonical right-handed orientation on `EuclideanSpace ℝ (Fin 2)` induced by
`EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def stdPlaneOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Definitional expansion of `EuclideanGeometry.stdPlaneOrientation`. -/
theorem stdPlaneOrientation_def :
    stdPlaneOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by rfl

/-- Explicit $2 \times 2$ determinant formula
`stdPlaneOrientation.areaForm u v = u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem stdPlaneOrientation_areaForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = u 0 * v 1 - u 1 * v 0 := by
  rw [stdPlaneOrientation_def, Orientation.areaForm_to_volumeForm,
    Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end EuclideanGeometry

namespace Polygon

open EuclideanGeometry
open scoped EuclideanGeometry

variable {n : ℕ}

/-- Coordinate $2 \times 2$ determinant formula for `poly.shoelace stdPlaneOrientation.areaForm`. -/
theorem shoelace_stdPlaneOrientation_eq_sum_det (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.shoelace stdPlaneOrientation.areaForm =
      ∑ i : Fin n, (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) := by
  rw [poly.shoelace_eq_shoelaceAt stdPlaneOrientation.areaForm_apply_self 0, shoelaceAt_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Coordinate determinant shoelace formula** on `EuclideanSpace ℝ (Fin 2)`:
$\mathrm{signedArea}(P) = \frac{1}{2} \sum_{i \in \mathrm{Fin}\,n} (x_i y_{i+1} - y_i x_{i+1})$. -/
theorem signedArea_stdPlaneOrientation_eq_sum_det (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.signedArea stdPlaneOrientation =
      2⁻¹ * ∑ i : Fin n,
        (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) := by
  rw [signedArea_def, poly.shoelace_stdPlaneOrientation_eq_sum_det]

/-- **Discrete Green / trapezoid formula** ($\frac{1}{2} \oint x\,dy$) in coordinates:
$\mathrm{signedArea}(P) = \frac{1}{2} \sum_{i} (x_i + x_{i+1})(y_{i+1} - y_i)$. -/
theorem signedArea_stdPlaneOrientation_eq_trapezoid (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.signedArea stdPlaneOrientation =
      2⁻¹ * ∑ i : Fin n,
        (poly i 0 + poly (finRotate n i) 0) * (poly (finRotate n i) 1 - poly i 1) := by
  rw [poly.signedArea_stdPlaneOrientation_eq_sum_det]
  congr 1
  have htel := Equiv.sum_comp (finRotate n) (fun j ↦ poly j 0 * poly j 1)
  have hsplit : ∀ i : Fin n,
      (poly i 0 + poly (finRotate n i) 0) * (poly (finRotate n i) 1 - poly i 1) =
        (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) +
          (poly (finRotate n i) 0 * poly (finRotate n i) 1 - poly i 0 * poly i 1) :=
    fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, htel, sub_self, add_zero]

/-- Dual horizontal discrete Green formula ($-\frac{1}{2} \oint y\,dx$) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem signedArea_stdPlaneOrientation_eq_sum_neg_y_dx
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    poly.signedArea stdPlaneOrientation =
      2⁻¹ * ∑ i : Fin n,
        (poly i 1 + poly (finRotate n i) 1) * (poly i 0 - poly (finRotate n i) 0) := by
  rw [poly.signedArea_stdPlaneOrientation_eq_sum_det]
  congr 1
  have htel := Equiv.sum_comp (finRotate n) (fun j ↦ poly j 0 * poly j 1)
  have hsplit : ∀ i : Fin n,
      (poly i 1 + poly (finRotate n i) 1) * (poly i 0 - poly (finRotate n i) 0) =
        (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) +
          (poly i 0 * poly i 1 - poly (finRotate n i) 0 * poly (finRotate n i) 1) :=
    fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, htel, sub_self, add_zero]

end Polygon

/-! ### Compatibility with `Affine.Triangle.volume` -/

namespace Affine.Triangle

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- **Compatibility of `Polygon.signedArea` with `Affine.Simplex.volume`**: for every Euclidean
triangle `t : Affine.Triangle ℝ P` in an oriented Euclidean plane, `|t.toPolygon.signedArea o|`
equals `t.volume`. -/
@[simp, grind =] theorem abs_signedArea_toPolygon_eq_volume (o : Orientation ℝ E (Fin 2))
    (t : Affine.Triangle ℝ P) :
    |t.toPolygon.signedArea o| = t.volume := by
  rw [Polygon.signedArea_three]
  have hpts : t.toPolygon 0 = t.points 0 ∧ t.toPolygon 1 = t.points 1 ∧
      t.toPolygon 2 = t.points 2 := ⟨rfl, rfl, rfl⟩
  have hang : InnerProductGeometry.angle (t.points 1 -ᵥ t.points 0)
      (t.points 2 -ᵥ t.points 0) = EuclideanGeometry.angle (t.points 1) (t.points 0) (t.points 2) :=
    rfl
  rw [hpts.1, hpts.2.1, hpts.2.2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
    o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle, hang,
    ← dist_eq_norm_vsub E (t.points 1) (t.points 0),
    ← dist_eq_norm_vsub E (t.points 2) (t.points 0), dist_comm (t.points 2) (t.points 0),
    t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
  ring

/-- Every nondegenerate triangle `t : Affine.Triangle ℝ P` in an oriented Euclidean plane has
strictly nonzero signed area `t.toPolygon.signedArea o ≠ 0`. -/
theorem signedArea_toPolygon_ne_zero (o : Orientation ℝ E (Fin 2)) (t : Affine.Triangle ℝ P) :
    t.toPolygon.signedArea o ≠ 0 :=
  (Polygon.signedArea_three_ne_zero_iff_hasNondegenerateVertices o t.toPolygon).mpr
    t.toPolygon_hasNondegenerateVertices

end Affine.Triangle

namespace Polygon

section ToTriangleVolume

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- For any $3$-gon `poly : Polygon P 3` with nondegenerate vertices,
`(poly.toTriangle ℝ h).volume = |poly.signedArea o|`. -/
theorem volume_toTriangle_eq_abs_signedArea (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3)
    (h : poly.HasNondegenerateVertices ℝ) :
    (poly.toTriangle ℝ h).volume = |poly.signedArea o| := by
  rw [← (poly.toTriangle ℝ h).abs_signedArea_toPolygon_eq_volume o, poly.toTriangle_toPolygon]

end ToTriangleVolume

/-! ### Non-Vacuity and Cancellation Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open EuclideanGeometry
open scoped EuclideanGeometry

/-- Counterclockwise unit square $((0, 0), (1, 0), (1, 1), (0, 1))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitSquarePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]⟩

/-- Definitional expansion of `Polygon.unitSquarePolygon`. -/
theorem unitSquarePolygon_def :
    unitSquarePolygon = ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]⟩ := by rfl

/-- Vertex `0` of `Polygon.unitSquarePolygon` is `(0, 0)`. -/
@[simp, grind =] theorem unitSquarePolygon_zero : unitSquarePolygon 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `Polygon.unitSquarePolygon` is `(1, 0)`. -/
@[simp, grind =] theorem unitSquarePolygon_one : unitSquarePolygon 1 = !₂[1, 0] := by rfl

/-- Vertex `2` of `Polygon.unitSquarePolygon` is `(1, 1)`. -/
@[simp, grind =] theorem unitSquarePolygon_two : unitSquarePolygon 2 = !₂[1, 1] := by rfl

/-- Vertex `3` of `Polygon.unitSquarePolygon` is `(0, 1)`. -/
@[simp, grind =] theorem unitSquarePolygon_three : unitSquarePolygon 3 = !₂[0, 1] := by rfl

/-- Every consecutive triple of vertices of `Polygon.unitSquarePolygon` is affinely independent. -/
theorem hasNondegenerateVertices_unitSquarePolygon :
    unitSquarePolygon.HasNondegenerateVertices ℝ := by
  intro i; fin_cases i <;>
    exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by simp [Fin.add_def])

/-- Every edge of `Polygon.unitSquarePolygon` is nondegenerate. -/
theorem hasNondegenerateEdges_unitSquarePolygon : unitSquarePolygon.HasNondegenerateEdges :=
  hasNondegenerateVertices_unitSquarePolygon.hasNondegenerateEdges

/-- The counterclockwise unit square has oriented signed area $1$. -/
@[simp, grind =] theorem signedArea_unitSquarePolygon :
    unitSquarePolygon.signedArea stdPlaneOrientation = 1 := by
  rw [signedArea_four_eq_diag]; simp; norm_num

/-- The reversed (clockwise) unit square has oriented signed area $-1$. -/
@[grind =] theorem signedArea_reverse_unitSquarePolygon :
    unitSquarePolygon.reverse.signedArea stdPlaneOrientation = -1 := by
  rw [signedArea_reverse, signedArea_unitSquarePolygon]

/-- Self-crossing figure-eight ("bowtie") quadrilateral $((0, 0), (1, 1), (1, 0), (0, 1))$ in
`EuclideanSpace ℝ (Fin 2)`, whose two triangular lobes wind in opposite orientations. -/
noncomputable def bowtiePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[1, 1], !₂[1, 0], !₂[0, 1]]⟩

/-- Definitional expansion of `Polygon.bowtiePolygon`. -/
theorem bowtiePolygon_def : bowtiePolygon = ⟨![!₂[0, 0], !₂[1, 1], !₂[1, 0], !₂[0, 1]]⟩ := by rfl

/-- Vertex `0` of `Polygon.bowtiePolygon` is `(0, 0)`. -/
@[simp, grind =] theorem bowtiePolygon_zero : bowtiePolygon 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `Polygon.bowtiePolygon` is `(1, 1)`. -/
@[simp, grind =] theorem bowtiePolygon_one : bowtiePolygon 1 = !₂[1, 1] := by rfl

/-- Vertex `2` of `Polygon.bowtiePolygon` is `(1, 0)`. -/
@[simp, grind =] theorem bowtiePolygon_two : bowtiePolygon 2 = !₂[1, 0] := by rfl

/-- Vertex `3` of `Polygon.bowtiePolygon` is `(0, 1)`. -/
@[simp, grind =] theorem bowtiePolygon_three : bowtiePolygon 3 = !₂[0, 1] := by rfl

/-- Every consecutive triple of vertices of `Polygon.bowtiePolygon` is affinely independent. -/
theorem hasNondegenerateVertices_bowtiePolygon : bowtiePolygon.HasNondegenerateVertices ℝ := by
  intro i; fin_cases i <;>
    exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by simp [Fin.add_def])

/-- Every edge of `Polygon.bowtiePolygon` has distinct endpoints (`HasNondegenerateEdges`). -/
theorem hasNondegenerateEdges_bowtiePolygon : bowtiePolygon.HasNondegenerateEdges :=
  hasNondegenerateVertices_bowtiePolygon.hasNondegenerateEdges

/-- The self-crossing `Polygon.bowtiePolygon` has signed area $0$, witnessing exact cancellation
between oppositely oriented lobes despite nondegenerate vertices and edges. -/
@[simp, grind =] theorem signedArea_bowtiePolygon :
    bowtiePolygon.signedArea stdPlaneOrientation = 0 := by rw [signedArea_four_eq_diag]; simp

end Witnesses

end Polygon
