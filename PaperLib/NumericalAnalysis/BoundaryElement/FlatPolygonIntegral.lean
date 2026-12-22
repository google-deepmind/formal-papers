module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Green.Jordan
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.PolygonalApproximation
public import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Surface Measure and Divergence Theorem on Flat 3D Polygonal Patches

This module develops the 3D Euclidean geometry, surface Hausdorff measure pullback, and 2D
Gauss surface divergence theorem for flat polygonal boundary elements embedded in `ℝ³`.

## Main definitions

* `BoundaryElement.RightHandedFrame3D`: an orthonormal right-handed frame `(e₁, e₂, normal)` in
  `EuclideanSpace ℝ (Fin 3)` with `e₁ × e₂ = normal`.
* `BoundaryElement.polygonalLoop`: a piecewise-linear closed planar polygonal loop on `[0, n]`
  visiting `n` complex vertices at integer times.
* `BoundaryElement.FlatPolygonPatch`: an oriented simple flat polygonal patch in
  `EuclideanSpace ℝ (Fin 3)` parameterized by a `RightHandedFrame3D`, an origin, and a
  positively oriented simple `n`-gon in `ℂ`.

## Main results

* `BoundaryElement.absolutelyContinuousOnInterval_polygonalLoop`: `polygonalLoop` is absolutely
  continuous on `[0, n]`.
* `BoundaryElement.euclideanHausdorffMeasure_complex_eq_volume`: two-dimensional Euclidean
  Hausdorff measure on `ℂ` coincides with Lebesgue volume.
* `BoundaryElement.setIntegral_flatPolygonPatch_surface3D`: surface integrals over `P.surface3D`
  against two-dimensional Euclidean Hausdorff measure pull back to Lebesgue integrals over
  `P.interior2D`.
* `BoundaryElement.integral_surfaceDiv_flatPolygonPatch` and
  `BoundaryElement.integral_surfaceDiv_complex_flatPolygonPatch`: real and complex 2D Gauss surface
  divergence theorems on `FlatPolygonPatch`.
* `BoundaryElement.exists_flatPolygonPatch_unitSquare`: non-degeneracy witness realizing the unit
  square in the `xy`-plane as a `FlatPolygonPatch 4`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Nail A. Gumerov, Ramani Duraiswami, *Analytical computation of boundary integrals for the
  Helmholtz equation in three dimensions*, arXiv:2103.17196 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace BoundaryElement

/-! ### Right-handed orthonormal 3D frames -/

/-- A right-handed orthonormal frame `(e₁, e₂, normal)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[ext]
structure RightHandedFrame3D where
  /-- First tangent unit vector. -/
  e₁ : EuclideanSpace ℝ (Fin 3)
  /-- Second tangent unit vector. -/
  e₂ : EuclideanSpace ℝ (Fin 3)
  /-- Unit normal vector `e₁ × e₂`. -/
  normal : EuclideanSpace ℝ (Fin 3)
  /-- Unit length of `e₁`. -/
  norm_e₁ : ‖e₁‖ = 1
  /-- Unit length of `e₂`. -/
  norm_e₂ : ‖e₂‖ = 1
  /-- Unit length of `normal`. -/
  norm_normal : ‖normal‖ = 1
  /-- Orthogonality of `e₁` and `e₂`. -/
  inner_e₁_e₂ : inner ℝ e₁ e₂ = 0
  /-- Orthogonality of `e₁` and `normal`. -/
  inner_e₁_normal : inner ℝ e₁ normal = 0
  /-- Orthogonality of `e₂` and `normal`. -/
  inner_e₂_normal : inner ℝ e₂ normal = 0
  /-- Right-handed cross product relation `e₁ × e₂ = normal`. -/
  cross_e₁_e₂ : WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂)) = normal

attribute [simp] RightHandedFrame3D.norm_e₁ RightHandedFrame3D.norm_e₂
  RightHandedFrame3D.norm_normal RightHandedFrame3D.inner_e₁_e₂
  RightHandedFrame3D.inner_e₁_normal RightHandedFrame3D.inner_e₂_normal
  RightHandedFrame3D.cross_e₁_e₂

namespace RightHandedFrame3D

private theorem inner_eq_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private theorem cross_cross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2
        (crossProduct (WithLp.ofLp u) (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))) =
      (inner ℝ u v) • u - (inner ℝ u u) • v := by
  ext i
  fin_cases i <;>
    simp only [crossProduct, inner_eq_coords, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LinearMap.mk₂_apply] <;>
    dsimp <;>
    ring

private theorem cross_cross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2
        (crossProduct (WithLp.ofLp v) (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))) =
      (inner ℝ v v) • u - (inner ℝ u v) • v := by
  ext i
  fin_cases i <;>
    simp only [crossProduct, inner_eq_coords, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LinearMap.mk₂_apply] <;>
    dsimp <;>
    ring

/-- Symmetry of orthogonality for `e₂` and `e₁`. -/
@[simp]
theorem inner_e₂_e₁ (F : RightHandedFrame3D) : inner ℝ F.e₂ F.e₁ = 0 := by
  rw [real_inner_comm, F.inner_e₁_e₂]

/-- Symmetry of orthogonality for `normal` and `e₁`. -/
@[simp]
theorem inner_normal_e₁ (F : RightHandedFrame3D) : inner ℝ F.normal F.e₁ = 0 := by
  rw [real_inner_comm, F.inner_e₁_normal]

/-- Symmetry of orthogonality for `normal` and `e₂`. -/
@[simp]
theorem inner_normal_e₂ (F : RightHandedFrame3D) : inner ℝ F.normal F.e₂ = 0 := by
  rw [real_inner_comm, F.inner_e₂_normal]

/-- In a right-handed orthonormal frame, `e₁ × normal = -e₂`. -/
@[simp]
theorem cross_e₁_normal (F : RightHandedFrame3D) :
    WithLp.toLp 2 (crossProduct (WithLp.ofLp F.e₁) (WithLp.ofLp F.normal)) = -F.e₂ := by
  rw [← F.cross_e₁_e₂, cross_cross_left, F.inner_e₁_e₂, real_inner_self_eq_norm_sq, F.norm_e₁]
  simp

/-- In a right-handed orthonormal frame, `e₂ × normal = e₁`. -/
@[simp]
theorem cross_e₂_normal (F : RightHandedFrame3D) :
    WithLp.toLp 2 (crossProduct (WithLp.ofLp F.e₂) (WithLp.ofLp F.normal)) = F.e₁ := by
  rw [← F.cross_e₁_e₂, cross_cross_right, F.inner_e₁_e₂, real_inner_self_eq_norm_sq, F.norm_e₂]
  simp

end RightHandedFrame3D

/-! ### Piecewise-linear closed polygonal loops -/

/-- Piecewise-linear closed polygonal loop on `[0, n]` visiting `vertices 0, ..., vertices (n - 1),
vertices 0` at integer times `0, 1, ..., n`. -/
@[expose]
def polygonalLoop (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ) (t : ℝ) : ℂ :=
  let m : ℤ := Int.floor t
  let i : ℕ := (m % (n : ℤ)).toNat
  let j : ℕ := (i + 1) % n
  have hn0 : 0 < n := by omega
  have hi : i < n := by
    have h1 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn0)
    have h2 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn0.ne')
    omega
  vertices ⟨i, hi⟩ +
    ((t - (m : ℝ) : ℝ) : ℂ) * (vertices ⟨j, Nat.mod_lt _ hn0⟩ - vertices ⟨i, hi⟩)

/-- At `t = 0`, `polygonalLoop` equals `vertices ⟨0, _⟩`. -/
@[simp]
theorem polygonalLoop_zero (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ) :
    polygonalLoop n hn vertices 0 = vertices ⟨0, by omega⟩ := by
  simp [polygonalLoop]

/-- At any integer time `k : ℕ`, `polygonalLoop` visits `vertices ⟨k % n, _⟩`. -/
@[simp]
theorem polygonalLoop_nat (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ) (k : ℕ) :
    polygonalLoop n hn vertices k = vertices ⟨k % n, Nat.mod_lt k (by omega)⟩ := by
  have hk : Int.floor (k : ℝ) = (k : ℤ) := Int.floor_natCast k
  have hmod : (((k : ℤ) % (n : ℤ)).toNat) = k % n := by omega
  simp only [polygonalLoop, hk, Int.cast_natCast, sub_self, Complex.ofReal_zero, zero_mul,
    add_zero]
  exact congrArg vertices (Fin.ext hmod)

/-- At `i : Fin n`, `polygonalLoop` visits `vertices i`. -/
theorem polygonalLoop_fin (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ) (i : Fin n) :
    polygonalLoop n hn vertices i.val = vertices i := by
  rw [polygonalLoop_nat]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- At the terminal time `n`, `polygonalLoop` returns to `vertices ⟨0, _⟩`. -/
theorem polygonalLoop_end (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ) :
    polygonalLoop n hn vertices n = vertices ⟨0, by omega⟩ := by
  rw [polygonalLoop_nat]
  congr 1
  ext
  exact Nat.mod_self n

private theorem fin_val_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1 : Fin n).val = (i.val + 1) % n := by
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
  rw [h1, Nat.add_mod_mod]

/-- On each segment `[i, i + 1]` (`i : Fin n`), `polygonalLoop` linearly interpolates between
`vertices i` and `vertices (i + 1)`. -/
theorem polygonalLoop_eq_on_segment (n : ℕ) [NeZero n] (hn : 3 ≤ n) (vertices : Fin n → ℂ)
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :
    polygonalLoop n hn vertices t =
      vertices i + ((t - (i.val : ℝ) : ℝ) : ℂ) * (vertices (i + 1) - vertices i) := by
  have hsucc : (i + 1 : Fin n).val = (i.val + 1) % n := fin_val_add_one i
  rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
  · have hcast : (i.val : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [ht_eq, hcast, polygonalLoop_nat]
    have hidx : (⟨(i.val + 1) % n, Nat.mod_lt (i.val + 1) (by omega)⟩ : Fin n) = i + 1 :=
      Fin.ext hsucc.symm
    rw [hidx]
    simp [← hcast]
  · have hfl : Int.floor t = (i.val : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1, by exact_mod_cast hlt⟩
    have heq : (i.val : ℤ) % (n : ℤ) = (i.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)
    have hmod : (((i.val : ℤ) % (n : ℤ)).toNat) = i.val := by
      rw [heq, Int.toNat_natCast]
    have h1 : (⟨((i.val : ℤ) % (n : ℤ)).toNat, by omega⟩ : Fin n) = i := Fin.ext hmod
    have hj : (((i.val : ℤ) % (n : ℤ)).toNat + 1) % n = (i + 1).val := by
      rw [hmod, hsucc]
    have h2 : (⟨(((i.val : ℤ) % (n : ℤ)).toNat + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        i + 1 :=
      Fin.ext hj
    simp only [polygonalLoop, hfl, Int.cast_natCast]
    rw [h1, h2]

/-- Natural-number indexed version of `polygonalLoop_eq_on_segment` for
`t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)`. -/
theorem polygonalLoop_eq_on_segment_nat (n : ℕ) (hn : 3 ≤ n) (vertices : Fin n → ℂ)
    {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1)) :
    polygonalLoop n hn vertices t =
      vertices ⟨i, hi⟩ +
        ((t - (i : ℝ) : ℝ) : ℂ) *
          (vertices ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ - vertices ⟨i, hi⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [polygonalLoop_eq_on_segment n hn vertices ⟨i, hi⟩ ht]
  congr 2
  congr 1
  congr 1
  ext
  exact fin_val_add_one ⟨i, hi⟩

/-- A closed polygonal loop is absolutely continuous on `[0, n]`. -/
theorem absolutelyContinuousOnInterval_polygonalLoop (n : ℕ) (hn : 3 ≤ n)
    (vertices : Fin n → ℂ) :
    AbsolutelyContinuousOnInterval (polygonalLoop n hn vertices) 0 (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  let s : Fin (n + 1) → ℝ := fun k ↦ (k.val : ℝ)
  have hs : StrictMono s := fun a b hab ↦ Nat.cast_lt.mpr hab
  have ha : s 0 = 0 := by simp [s]
  have hb : s (Fin.last n) = (n : ℝ) := by simp [s]
  refine AbsolutelyContinuousOnInterval.of_affine_subdivision hs ha hb fun i t ht ↦ ?_
  have ht' : t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
    simpa [s, Fin.val_castSucc, Fin.val_succ] using ht
  rw [polygonalLoop_eq_on_segment n hn vertices i ht']
  have hcs : polygonalLoop n hn vertices (s i.castSucc) = vertices i := by
    simpa [s] using polygonalLoop_fin n hn vertices i
  have hsc : polygonalLoop n hn vertices (s i.succ) = vertices (i + 1) := by
    have hval : (s i.succ) = ((i.val + 1 : ℕ) : ℝ) := by simp [s]
    rw [hval, polygonalLoop_nat]
    congr 1
    ext
    exact (fin_val_add_one i).symm
  rw [hcs, hsc]
  have hdenom : s i.succ - s i.castSucc = 1 := by
    simp [s]
  have hcast : s i.castSucc = (i.val : ℝ) := rfl
  rw [hdenom, div_one, hcast, Complex.real_smul]

/-! ### Flat 3D polygonal patches and surface geometry -/

/-- A flat oriented simple polygonal patch in `EuclideanSpace ℝ (Fin 3)`. -/
structure FlatPolygonPatch (n : ℕ) where
  /-- At least 3 vertices. -/
  hn : 3 ≤ n
  /-- Orthonormal right-handed frame `(e₁, e₂, normal)` of the supporting plane. -/
  frame : RightHandedFrame3D
  /-- Reference origin in `ℝ³`. -/
  origin : EuclideanSpace ℝ (Fin 3)
  /-- Planar vertices in `ℂ` ordered around the boundary. -/
  vertices2D : Fin n → ℂ
  /-- The boundary loop is injective on `[0, n)`. -/
  simple : Set.InjOn (polygonalLoop n hn vertices2D) (Set.Ico 0 (n : ℝ))
  /-- The boundary loop is positively oriented (`jordanSign = 1`). -/
  positivelyOriented : TauCeti.Contour.jordanSign (polygonalLoop n hn vertices2D) 0 (n : ℝ) = 1

namespace FlatPolygonPatch

variable {n : ℕ}

/-- Affine isometric embedding of `ℂ` into `EuclideanSpace ℝ (Fin 3)` associated to `P`. -/
@[expose]
def embed (P : FlatPolygonPatch n) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  P.origin + w.re • P.frame.e₁ + w.im • P.frame.e₂

/-- Defining formula for `FlatPolygonPatch.embed`. -/
theorem embed_def (P : FlatPolygonPatch n) (w : ℂ) :
    P.embed w = P.origin + w.re • P.frame.e₁ + w.im • P.frame.e₂ :=
  rfl

/-- Evaluation of `FlatPolygonPatch.embed`. -/
@[simp]
theorem embed_apply (P : FlatPolygonPatch n) (w : ℂ) :
    P.embed w = P.origin + w.re • P.frame.e₁ + w.im • P.frame.e₂ :=
  rfl

/-- `P.embed` is an isometry from `ℂ` to `EuclideanSpace ℝ (Fin 3)`. -/
theorem isometry_embed (P : FlatPolygonPatch n) : Isometry P.embed := by
  refine Isometry.of_dist_eq fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : P.embed w₁ - P.embed w₂ =
      (w₁.re - w₂.re) • P.frame.e₁ + (w₁.im - w₂.im) • P.frame.e₂ := by
    simp only [embed_apply, sub_smul]
    abel
  have hsq : ‖P.embed w₁ - P.embed w₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, P.frame.norm_e₁, P.frame.norm_e₂,
      real_inner_smul_left, real_inner_smul_right, P.frame.inner_e₁_e₂,
      Complex.sq_norm, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (P.embed w₁ - P.embed w₂), norm_nonneg (w₁ - w₂)]

/-- The bounded open 2D interior of `P` in `ℂ`. -/
@[expose]
def interior2D (P : FlatPolygonPatch n) : Set ℂ :=
  TauCeti.filledHull (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) \
    (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))

/-- Defining formula for `FlatPolygonPatch.interior2D`. -/
theorem interior2D_def (P : FlatPolygonPatch n) :
    P.interior2D =
      TauCeti.filledHull (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) \
        (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) :=
  rfl

/-- The embedded 3D open polygonal surface patch in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def surface3D (P : FlatPolygonPatch n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  P.embed '' P.interior2D

/-- Defining formula for `FlatPolygonPatch.surface3D`. -/
theorem surface3D_def (P : FlatPolygonPatch n) :
    P.surface3D = P.embed '' P.interior2D :=
  rfl

/-- The `j`-th 3D vertex `P.embed (P.vertices2D j)` of `P`. -/
@[expose]
def vertex3D (P : FlatPolygonPatch n) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  P.embed (P.vertices2D j)

/-- Defining formula for `FlatPolygonPatch.vertex3D`. -/
theorem vertex3D_def (P : FlatPolygonPatch n) (j : Fin n) :
    P.vertex3D j = P.embed (P.vertices2D j) :=
  rfl

/-- Evaluation of `FlatPolygonPatch.vertex3D`. -/
@[simp]
theorem vertex3D_apply (P : FlatPolygonPatch n) (j : Fin n) :
    P.vertex3D j = P.embed (P.vertices2D j) :=
  rfl

/-- The length of the `j`-th edge of `P`. -/
@[expose]
def edgeLength (P : FlatPolygonPatch n) (j : Fin n) : ℝ :=
  have : NeZero n := ⟨by have := P.hn; omega⟩
  ‖P.vertex3D (j + 1) - P.vertex3D j‖

/-- Defining formula for `FlatPolygonPatch.edgeLength`. -/
theorem edgeLength_def [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeLength j = ‖P.vertex3D (j + 1) - P.vertex3D j‖ :=
  rfl

/-- `P.edgeLength j` equals the 2D Euclidean distance `‖P.vertices2D (j + 1) - P.vertices2D j‖`. -/
theorem edgeLength_eq_norm_sub [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeLength j = ‖P.vertices2D (j + 1) - P.vertices2D j‖ := by
  rw [edgeLength_def, vertex3D_apply, vertex3D_apply, ← dist_eq_norm, ← dist_eq_norm,
    P.isometry_embed.dist_eq]

/-- Successive 2D vertices of a simple `FlatPolygonPatch` are distinct. -/
theorem vertices2D_ne_succ [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.vertices2D j ≠ P.vertices2D (j + 1) := by
  intro heq
  have hj_mem : (j.val : ℝ) ∈ Set.Ico 0 (n : ℝ) :=
    ⟨Nat.cast_nonneg j.val, Nat.cast_lt.mpr j.isLt⟩
  have hmid_mem : (j.val : ℝ) + 1 / 2 ∈ Set.Ico 0 (n : ℝ) := by
    refine ⟨by positivity, ?_⟩
    have hj1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hmid_seg : (j.val : ℝ) + 1 / 2 ∈ Set.Icc (j.val : ℝ) ((j.val : ℝ) + 1) :=
    ⟨by linarith, by linarith⟩
  have hγ_j : polygonalLoop n P.hn P.vertices2D (j.val : ℝ) = P.vertices2D j :=
    polygonalLoop_fin n P.hn P.vertices2D j
  have hγ_mid : polygonalLoop n P.hn P.vertices2D ((j.val : ℝ) + 1 / 2) = P.vertices2D j := by
    rw [polygonalLoop_eq_on_segment n P.hn P.vertices2D j hmid_seg, ← heq, sub_self, mul_zero,
      add_zero]
  have hinj := P.simple hmid_mem hj_mem (hγ_mid.trans hγ_j.symm)
  linarith

/-- Successive 3D vertices of a simple `FlatPolygonPatch` are distinct. -/
theorem vertex3D_ne_succ [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.vertex3D j ≠ P.vertex3D (j + 1) := by
  intro h
  exact P.vertices2D_ne_succ j (P.isometry_embed.injective h)

/-- Every edge of a `FlatPolygonPatch` has strictly positive length. -/
theorem edgeLength_pos (P : FlatPolygonPatch n) (j : Fin n) :
    0 < P.edgeLength j := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  rw [edgeLength_def, norm_pos_iff, sub_ne_zero]
  exact (P.vertex3D_ne_succ j).symm

/-- Every edge of a `FlatPolygonPatch` has nonzero length. -/
theorem edgeLength_ne_zero (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeLength j ≠ 0 :=
  (P.edgeLength_pos j).ne'

/-- Unit tangent vector along the `j`-th edge of `P`. -/
@[expose]
def edgeUnitTangent (P : FlatPolygonPatch n) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  have : NeZero n := ⟨by have := P.hn; omega⟩
  (1 / P.edgeLength j) • (P.vertex3D (j + 1) - P.vertex3D j)

/-- Defining formula for `FlatPolygonPatch.edgeUnitTangent`. -/
theorem edgeUnitTangent_def [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeUnitTangent j = (1 / P.edgeLength j) • (P.vertex3D (j + 1) - P.vertex3D j) :=
  rfl

/-- Expansion of `P.edgeUnitTangent j` in the tangent basis `(P.frame.e₁, P.frame.e₂)`. -/
theorem edgeUnitTangent_eq_frame_comb [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeUnitTangent j =
      (((P.vertices2D (j + 1) - P.vertices2D j).re / P.edgeLength j) • P.frame.e₁) +
        (((P.vertices2D (j + 1) - P.vertices2D j).im / P.edgeLength j) • P.frame.e₂) := by
  rw [edgeUnitTangent_def, vertex3D_apply, vertex3D_apply]
  have hsub : P.embed (P.vertices2D (j + 1)) - P.embed (P.vertices2D j) =
      (P.vertices2D (j + 1) - P.vertices2D j).re • P.frame.e₁ +
        (P.vertices2D (j + 1) - P.vertices2D j).im • P.frame.e₂ := by
    simp only [embed_apply, Complex.sub_re, Complex.sub_im, sub_smul]
    abel
  rw [hsub, smul_add, smul_smul, smul_smul]
  simp only [one_div_mul_eq_div]

/-- In-plane outward unit normal `edgeUnitTangent j × normal` along the `j`-th edge of `P`. -/
@[expose]
def edgeOutNormal (P : FlatPolygonPatch n) (j : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (P.edgeUnitTangent j)) (WithLp.ofLp P.frame.normal))

/-- Defining formula for `FlatPolygonPatch.edgeOutNormal`. -/
theorem edgeOutNormal_def (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeOutNormal j =
      WithLp.toLp 2
        (crossProduct (WithLp.ofLp (P.edgeUnitTangent j)) (WithLp.ofLp P.frame.normal)) :=
  rfl

private theorem crossProduct_add_left (u v w : Fin 3 → ℝ) :
    crossProduct (u + v) w = crossProduct u w + crossProduct v w := by
  ext i
  fin_cases i <;> simp [crossProduct]

private theorem crossProduct_smul_left (c : ℝ) (u w : Fin 3 → ℝ) :
    crossProduct (c • u) w = c • crossProduct u w := by
  ext i
  fin_cases i <;> simp [crossProduct]

/-- Coordinate expansion of `P.edgeOutNormal j` in the tangent basis `(P.frame.e₁, P.frame.e₂)`. -/
theorem edgeOutNormal_eq_frame_comb [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    P.edgeOutNormal j =
      (((P.vertices2D (j + 1) - P.vertices2D j).im / P.edgeLength j) • P.frame.e₁) -
        (((P.vertices2D (j + 1) - P.vertices2D j).re / P.edgeLength j) • P.frame.e₂) := by
  rw [edgeOutNormal_def, edgeUnitTangent_eq_frame_comb]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, crossProduct_add_left, crossProduct_smul_left,
    WithLp.toLp_add, WithLp.toLp_smul, P.frame.cross_e₁_normal, P.frame.cross_e₂_normal, smul_neg]
  abel

/-- Every edge unit tangent has Euclidean norm `1`. -/
@[simp]
theorem norm_edgeUnitTangent (P : FlatPolygonPatch n) (j : Fin n) :
    ‖P.edgeUnitTangent j‖ = 1 := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  have hpos : 0 < P.edgeLength j := P.edgeLength_pos j
  rw [edgeUnitTangent_def, norm_smul, ← edgeLength_def, Real.norm_of_nonneg (by positivity),
    one_div_mul_cancel hpos.ne']

/-- Every edge outward normal has Euclidean norm `1`. -/
@[simp]
theorem norm_edgeOutNormal (P : FlatPolygonPatch n) (j : Fin n) :
    ‖P.edgeOutNormal j‖ = 1 := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  have hpos : 0 < P.edgeLength j := P.edgeLength_pos j
  have hsq : ‖P.edgeOutNormal j‖ ^ 2 = 1 := by
    rw [edgeOutNormal_eq_frame_comb, norm_sub_sq_real, norm_smul, norm_smul,
      P.frame.norm_e₁, P.frame.norm_e₂, real_inner_smul_left, real_inner_smul_right,
      P.frame.inner_e₁_e₂]
    have hL : (P.vertices2D (j + 1) - P.vertices2D j).re ^ 2 +
        (P.vertices2D (j + 1) - P.vertices2D j).im ^ 2 = P.edgeLength j ^ 2 := by
      rw [P.edgeLength_eq_norm_sub j, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, mul_zero, mul_zero, mul_zero,
      sub_zero, sq_abs, sq_abs, div_pow, div_pow, ← add_div, add_comm, hL,
      div_self (pow_ne_zero 2 hpos.ne')]
  nlinarith [norm_nonneg (P.edgeOutNormal j)]

/-- The surface normal is orthogonal to each edge unit tangent. -/
@[simp]
theorem inner_normal_edgeUnitTangent (P : FlatPolygonPatch n) (j : Fin n) :
    inner ℝ P.frame.normal (P.edgeUnitTangent j) = 0 := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  rw [edgeUnitTangent_eq_frame_comb, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, P.frame.inner_normal_e₁, P.frame.inner_normal_e₂]
  simp

/-- Each edge outward normal is orthogonal to the surface normal. -/
@[simp]
theorem inner_edgeOutNormal_normal (P : FlatPolygonPatch n) (j : Fin n) :
    inner ℝ (P.edgeOutNormal j) P.frame.normal = 0 := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  rw [edgeOutNormal_eq_frame_comb, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, P.frame.inner_e₁_normal, P.frame.inner_e₂_normal]
  simp

/-- Each edge outward normal is orthogonal to the corresponding edge unit tangent. -/
@[simp]
theorem inner_edgeOutNormal_edgeUnitTangent (P : FlatPolygonPatch n) (j : Fin n) :
    inner ℝ (P.edgeOutNormal j) (P.edgeUnitTangent j) = 0 := by
  have : NeZero n := ⟨by have := P.hn; omega⟩
  rw [edgeOutNormal_eq_frame_comb, edgeUnitTangent_eq_frame_comb,
    inner_sub_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    P.frame.norm_e₁, P.frame.norm_e₂, P.frame.inner_e₁_e₂, P.frame.inner_e₂_e₁]
  ring

/-- Inner product of `P.edgeOutNormal j` with `P.frame.e₁`. -/
theorem inner_edgeOutNormal_e₁ [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    inner ℝ (P.edgeOutNormal j) P.frame.e₁ =
      (P.vertices2D (j + 1) - P.vertices2D j).im / P.edgeLength j := by
  rw [edgeOutNormal_eq_frame_comb, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, P.frame.norm_e₁, P.frame.inner_e₂_e₁]
  simp

/-- Inner product of `P.edgeOutNormal j` with `P.frame.e₂`. -/
theorem inner_edgeOutNormal_e₂ [NeZero n] (P : FlatPolygonPatch n) (j : Fin n) :
    inner ℝ (P.edgeOutNormal j) P.frame.e₂ =
      -((P.vertices2D (j + 1) - P.vertices2D j).re / P.edgeLength j) := by
  rw [edgeOutNormal_eq_frame_comb, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, P.frame.norm_e₂, P.frame.inner_e₁_e₂]
  simp

end FlatPolygonPatch

/-! ### Surface measure pullback -/

private def complexEquivEuclideanTwo : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun w := WithLp.toLp 2 ![w.re, w.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv w := by
    apply Complex.ext <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![w₁.re, w₁.im] - WithLp.toLp 2 ![w₂.re, w₂.im]‖ ^ 2 =
        ‖w₁ - w₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![w₁.re, w₁.im] - WithLp.toLp 2 ![w₂.re, w₂.im]),
      norm_nonneg (w₁ - w₂)]

private theorem measurePreserving_complexEquivEuclideanTwo :
    MeasurePreserving complexEquivEuclideanTwo
      (volume : Measure ℂ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : MeasurePreserving Complex.measurableEquivPi
      (volume : Measure ℂ) (volume : Measure (Fin 2 → ℝ)) :=
    Complex.volume_preserving_equiv_pi
  have h2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hcomp := h2.comp h1
  have heq : (complexEquivEuclideanTwo : ℂ → EuclideanSpace ℝ (Fin 2)) =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ Complex.measurableEquivPi := by
    ext w i
    fin_cases i <;> rfl
  rwa [← heq] at hcomp

/-- Two-dimensional Euclidean Hausdorff measure on `ℂ` coincides with Lebesgue volume. -/
theorem euclideanHausdorffMeasure_complex_eq_volume :
    (MeasureTheory.Measure.euclideanHausdorffMeasure 2 : MeasureTheory.Measure ℂ) =
      MeasureTheory.volume := by
  have hmap : Measure.map complexEquivEuclideanTwo
      (MeasureTheory.Measure.euclideanHausdorffMeasure 2 : Measure ℂ) =
      Measure.map complexEquivEuclideanTwo (volume : Measure ℂ) := by
    rw [measurePreserving_complexEquivEuclideanTwo.map_eq,
      EuclideanSpace.volume_eq_smul_hausdorffMeasure 2,
      TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (X := ℂ) 2,
      Measure.map_smul _ complexEquivEuclideanTwo.continuous.aemeasurable,
      complexEquivEuclideanTwo.isometry.map_hausdorffMeasure (by simp),
      complexEquivEuclideanTwo.surjective.range_eq, Measure.restrict_univ]
  have he : MeasurableEmbedding complexEquivEuclideanTwo :=
    complexEquivEuclideanTwo.toHomeomorph.measurableEmbedding
  ext s hs
  have himg : MeasurableSet (complexEquivEuclideanTwo '' s) := he.measurableSet_image.mpr hs
  have h1 := Measure.map_apply
    (μ := (MeasureTheory.Measure.euclideanHausdorffMeasure 2 : Measure ℂ)) he.measurable himg
  have h2 := Measure.map_apply (μ := (volume : Measure ℂ)) he.measurable himg
  rw [Set.preimage_image_eq s he.injective] at h1 h2
  rw [← h1, hmap, h2]

/-- The 2-dimensional Euclidean Hausdorff measure restricted to `P.surface3D` is the pushforward
of Lebesgue measure restricted to `P.interior2D` under `P.embed`. -/
theorem euclideanHausdorffMeasure_restrict_surface3D {n : ℕ} (P : FlatPolygonPatch n) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure 2 :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).restrict P.surface3D =
      ((MeasureTheory.volume : MeasureTheory.Measure ℂ).restrict P.interior2D).map P.embed := by
  have he : MeasurableEmbedding P.embed := P.isometry_embed.isClosedEmbedding.measurableEmbedding
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply he.measurable ht,
    Measure.restrict_apply (he.measurable ht), ← euclideanHausdorffMeasure_complex_eq_volume,
    ← P.isometry_embed.euclideanHausdorffMeasure_image, FlatPolygonPatch.surface3D,
    Set.image_preimage_inter]

/-- Surface integral of `g` over `P.surface3D` against 2-dimensional Euclidean Hausdorff measure
equals the planar Lebesgue integral of `g ∘ P.embed` over `P.interior2D`. -/
theorem setIntegral_flatPolygonPatch_surface3D {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : FlatPolygonPatch n) (g : EuclideanSpace ℝ (Fin 3) → E) :
    (∫ x in P.surface3D, g x ∂MeasureTheory.Measure.euclideanHausdorffMeasure 2) =
      ∫ w in P.interior2D, g (P.embed w) := by
  have he : MeasurableEmbedding P.embed := P.isometry_embed.isClosedEmbedding.measurableEmbedding
  rw [euclideanHausdorffMeasure_restrict_surface3D P, he.integral_map]

/-- Integrability of `g` on `P.surface3D` against 2-dimensional Euclidean Hausdorff measure is
equivalent to Lebesgue integrability of `g ∘ P.embed` on `P.interior2D`. -/
theorem integrableOn_flatPolygonPatch_surface3D_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (P : FlatPolygonPatch n) (g : EuclideanSpace ℝ (Fin 3) → E) :
    IntegrableOn g P.surface3D (MeasureTheory.Measure.euclideanHausdorffMeasure 2) ↔
      IntegrableOn (fun w ↦ g (P.embed w)) P.interior2D MeasureTheory.volume := by
  have he : MeasurableEmbedding P.embed := P.isometry_embed.isClosedEmbedding.measurableEmbedding
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_surface3D P, he.integrable_map_iff,
    IntegrableOn]
  rfl

/-! ### 2D Gauss surface divergence theorem on flat polygonal patches -/

private theorem hasDerivAt_segment_complex (w₀ Δw : ℂ) (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ w₀ + ((x - c : ℝ) : ℂ) * Δw) Δw t := by
  have h2 : HasDerivAt (fun x : ℝ ↦ ((x - c : ℝ) : ℂ)) (1 : ℂ) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun h : ℝ ↦ h⁻¹ • (((t + h - c : ℝ) : ℂ) - ((t - c : ℝ) : ℂ))) =ᶠ[
        nhdsWithin 0 {0}ᶜ] fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [eventually_mem_nhdsWithin] with h hh
      have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
      rw [Complex.real_smul]
      push_cast
      field_simp
      ring
    exact tendsto_const_nhds.congr' hev.symm
  simpa using (h2.mul_const Δw).const_add w₀

/-- **2D Gauss Surface Divergence Theorem on `FlatPolygonPatch`** (real-valued fields):
for `C¹` functions `F₁, F₂ : ℂ → ℝ` on an open neighborhood `U` of the filled polygonal region,
the surface divergence `∂₁ F₁ + ∂₂ F₂` is integrable over `P.interior2D` and its integral equals
the sum of outward normal boundary flux integrals along the `n` edges of `P`. -/
theorem integral_surfaceDiv_flatPolygonPatch {n : ℕ} [NeZero n] (P : FlatPolygonPatch n)
    {U : Set ℂ} (hU : IsOpen U)
    (hregion : TauCeti.filledHull (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ⊆ U)
    {F₁ F₂ : ℂ → ℝ} (hF₁ : ContDiffOn ℝ 1 F₁ U) (hF₂ : ContDiffOn ℝ 1 F₂ U) :
    IntegrableOn (fun w ↦ fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) P.interior2D ∧
      (∫ w in P.interior2D, fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) =
        ∑ j : Fin n, ∫ s in (0 : ℝ)..P.edgeLength j,
          F₁ (P.vertices2D j +
              ((s / P.edgeLength j : ℝ) : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j)) *
            inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
          F₂ (P.vertices2D j +
              ((s / P.edgeLength j : ℝ) : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j)) *
            inner ℝ (P.edgeOutNormal j) P.frame.e₂ := by
  let γ := polygonalLoop n P.hn P.vertices2D
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := P.hn; omega)
  have huIcc : Set.uIcc (0 : ℝ) (n : ℝ) = Set.Icc (0 : ℝ) (n : ℝ) := Set.uIcc_of_le hn_pos.le
  have hγ : AbsolutelyContinuousOnInterval γ 0 (n : ℝ) :=
    absolutelyContinuousOnInterval_polygonalLoop n P.hn P.vertices2D
  have hclosed : γ 0 = γ (n : ℝ) :=
    (polygonalLoop_zero n P.hn P.vertices2D).trans (polygonalLoop_end n P.hn P.vertices2D).symm
  obtain ⟨hint_int, hint_on, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hn_pos hγ hclosed P.simple hU
      (huIcc ▸ hregion) hF₁ hF₂
  have hD_eq : TauCeti.filledHull (γ '' Set.uIcc 0 (n : ℝ)) \ (γ '' Set.uIcc 0 (n : ℝ)) =
      P.interior2D := by
    rw [huIcc]
    rfl
  rw [hD_eq] at hint_on hgreen
  rw [P.positivelyOriented, Int.cast_one, one_mul] at hgreen
  refine ⟨hint_on, ?_⟩
  rw [← hgreen]
  let φ : ℝ → ℝ := fun t ↦ F₁ (γ t) * (deriv γ t).im - F₂ (γ t) * (deriv γ t).re
  have hadj : ∀ k < n, IntervalIntegrable φ volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    refine hint_int.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [huIcc]
      exact ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk.le⟩
    · rw [huIcc]
      exact ⟨by positivity, Nat.cast_le.mpr hk⟩
  have hsum : (∫ t in (0 : ℝ)..(n : ℝ), φ t) =
      ∑ j : Fin n, ∫ t in (j.val : ℝ)..((j.val + 1 : ℕ) : ℝ), φ t := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals hadj
    simp only [Nat.cast_zero] at hs
    rw [← hs, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), φ t) n]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Δw := P.vertices2D (j + 1) - P.vertices2D j
  let L := P.edgeLength j
  have hL : L ≠ 0 := P.edgeLength_ne_zero j
  let seg : ℝ → ℂ := fun t ↦ P.vertices2D j + ((t - (j.val : ℝ) : ℝ) : ℂ) * Δw
  have hEqOn : Set.EqOn γ seg (Set.Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) := by
    intro t ht
    exact polygonalLoop_eq_on_segment n P.hn P.vertices2D j (Set.Ioo_subset_Icc_self ht)
  have hcongr : (∫ t in (j.val : ℝ)..((j.val + 1 : ℕ) : ℝ), φ t) =
      ∫ t in (j.val : ℝ)..((j.val : ℝ) + 1), (F₁ (seg t) * Δw.im - F₂ (seg t) * Δw.re) := by
    have hcast : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by linarith)]
    filter_upwards [volume.ae_ne ((j.val : ℝ) + 1)] with t ht_ne ht_mem
    have ht_ioo : t ∈ Set.Ioo (j.val : ℝ) ((j.val : ℝ) + 1) :=
      ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    have hev : γ =ᶠ[𝓝 t] seg := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ioo) hEqOn
    have hγt : γ t = seg t := hEqOn ht_ioo
    have hd : deriv γ t = Δw :=
      hev.deriv_eq.trans (hasDerivAt_segment_complex (P.vertices2D j) Δw (j.val : ℝ) t).deriv
    simp [φ, hγt, hd]
  rw [hcongr]
  have hshift : (∫ t in (j.val : ℝ)..((j.val : ℝ) + 1), (F₁ (seg t) * Δw.im - F₂ (seg t) * Δw.re)) =
      ∫ u in (0 : ℝ)..1,
        (F₁ (P.vertices2D j + (u : ℂ) * Δw) * Δw.im -
          F₂ (P.vertices2D j + (u : ℂ) * Δw) * Δw.re) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun x : ℝ ↦ F₁ (seg x) * Δw.im - F₂ (seg x) * Δw.re) (j.val : ℝ) (a := 0) (b := 1)
    simp only [seg, add_sub_cancel_left, add_zero] at h
    exact h.symm
  rw [hshift]
  have hrhs : (∫ s in (0 : ℝ)..L,
        F₁ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
        F₂ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * inner ℝ (P.edgeOutNormal j) P.frame.e₂) =
      L⁻¹ * ∫ s in (0 : ℝ)..L,
        (F₁ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * Δw.im -
          F₂ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * Δw.re) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [P.inner_edgeOutNormal_e₁ j, P.inner_edgeOutNormal_e₂ j]
    change F₁ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * (Δw.im / L) +
        F₂ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * (-(Δw.re / L)) =
      L⁻¹ * (F₁ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * Δw.im -
        F₂ (P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw) * Δw.re)
    ring
  rw [hrhs, intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ F₁ (P.vertices2D j + (u : ℂ) * Δw) * Δw.im -
      F₂ (P.vertices2D j + (u : ℂ) * Δw) * Δw.re) hL]
  rw [zero_div, div_self hL, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]

private theorem re_fderiv_apply {F : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℝ F w) (v : ℂ) :
    (fderiv ℝ F w v).re = fderiv ℝ (fun z ↦ (F z).re) w v := by
  have hc : HasFDerivAt (Complex.reCLM ∘ F) (Complex.reCLM.comp (fderiv ℝ F w)) w :=
    Complex.reCLM.hasFDerivAt.comp w hd.hasFDerivAt
  change Complex.reCLM (fderiv ℝ F w v) = fderiv ℝ (Complex.reCLM ∘ F) w v
  rw [hc.fderiv]
  rfl

private theorem im_fderiv_apply {F : ℂ → ℂ} {w : ℂ} (hd : DifferentiableAt ℝ F w) (v : ℂ) :
    (fderiv ℝ F w v).im = fderiv ℝ (fun z ↦ (F z).im) w v := by
  have hc : HasFDerivAt (Complex.imCLM ∘ F) (Complex.imCLM.comp (fderiv ℝ F w)) w :=
    Complex.imCLM.hasFDerivAt.comp w hd.hasFDerivAt
  change Complex.imCLM (fderiv ℝ F w v) = fderiv ℝ (Complex.imCLM ∘ F) w v
  rw [hc.fderiv]
  rfl

/-- **2D Gauss Surface Divergence Theorem on `FlatPolygonPatch`** (complex-valued fields):
for `C¹` functions `F₁, F₂ : ℂ → ℂ` on an open neighborhood `U` of the filled polygonal region,
the complex surface divergence `∂₁ F₁ + ∂₂ F₂` is integrable over `P.interior2D` and its integral
equals the sum of outward normal boundary flux integrals along the `n` edges of `P`. -/
theorem integral_surfaceDiv_complex_flatPolygonPatch {n : ℕ} [NeZero n] (P : FlatPolygonPatch n)
    {U : Set ℂ} (hU : IsOpen U)
    (hregion : TauCeti.filledHull (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ⊆ U)
    {F₁ F₂ : ℂ → ℂ} (hF₁ : ContDiffOn ℝ 1 F₁ U) (hF₂ : ContDiffOn ℝ 1 F₂ U) :
    IntegrableOn (fun w ↦ fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) P.interior2D ∧
      (∫ w in P.interior2D, fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) =
        ∑ j : Fin n, ∫ s in (0 : ℝ)..P.edgeLength j,
          F₁ (P.vertices2D j +
              ((s / P.edgeLength j : ℝ) : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j)) *
            (inner ℝ (P.edgeOutNormal j) P.frame.e₁ : ℂ) +
          F₂ (P.vertices2D j +
              ((s / P.edgeLength j : ℝ) : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j)) *
            (inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℂ) := by
  let F₁_re : ℂ → ℝ := fun w ↦ (F₁ w).re
  let F₁_im : ℂ → ℝ := fun w ↦ (F₁ w).im
  let F₂_re : ℂ → ℝ := fun w ↦ (F₂ w).re
  let F₂_im : ℂ → ℝ := fun w ↦ (F₂ w).im
  have hF₁_re : ContDiffOn ℝ 1 F₁_re U := Complex.reCLM.contDiff.comp_contDiffOn hF₁
  have hF₁_im : ContDiffOn ℝ 1 F₁_im U := Complex.imCLM.contDiff.comp_contDiffOn hF₁
  have hF₂_re : ContDiffOn ℝ 1 F₂_re U := Complex.reCLM.contDiff.comp_contDiffOn hF₂
  have hF₂_im : ContDiffOn ℝ 1 F₂_im U := Complex.imCLM.contDiff.comp_contDiffOn hF₂
  obtain ⟨hint_re, heq_re⟩ :=
    integral_surfaceDiv_flatPolygonPatch P hU hregion hF₁_re hF₂_re
  obtain ⟨hint_im, heq_im⟩ :=
    integral_surfaceDiv_flatPolygonPatch P hU hregion hF₁_im hF₂_im
  let divRe : ℂ → ℝ := fun w ↦ fderiv ℝ F₁_re w 1 + fderiv ℝ F₂_re w Complex.I
  let divIm : ℂ → ℝ := fun w ↦ fderiv ℝ F₁_im w 1 + fderiv ℝ F₂_im w Complex.I
  have hEqOn : Set.EqOn (fun w ↦ fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I)
      (fun w ↦ ((divRe w : ℝ) : ℂ) + ((divIm w : ℝ) : ℂ) * Complex.I) P.interior2D := by
    intro w hw
    have hwU : w ∈ U := hregion hw.1
    have hd1 : DifferentiableAt ℝ F₁ w :=
      (hF₁.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ F₂ w :=
      (hF₂.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, re_fderiv_apply hd1 1, re_fderiv_apply hd2 Complex.I]
      dsimp only [divRe]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re, im_fderiv_apply hd1 1, im_fderiv_apply hd2 Complex.I]
      dsimp only [divIm]
      ring
  have hclosedC : IsClosed (polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) := by
    have hc := (isCompact_uIcc.image_of_continuousOn
      (absolutelyContinuousOnInterval_polygonalLoop n P.hn P.vertices2D).continuousOn).isClosed
    rwa [Set.uIcc_of_le (Nat.cast_nonneg n)] at hc
  have hmeasD : MeasurableSet P.interior2D := hclosedC.isOpen_filledHull_sdiff.measurableSet
  have hint_reC : IntegrableOn (fun w ↦ ((divRe w : ℝ) : ℂ)) P.interior2D :=
    Complex.ofRealCLM.integrable_comp hint_re
  have hint_imC : IntegrableOn (fun w ↦ ((divIm w : ℝ) : ℂ) * Complex.I) P.interior2D := by
    have hL : IntegrableOn (fun w ↦ divIm w • Complex.I) P.interior2D :=
      hint_im.smul_const Complex.I
    simpa only [Complex.real_smul] using hL
  have hint_sum : IntegrableOn (fun w ↦ fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) P.interior2D :=
    (hint_reC.add hint_imC).congr_fun (fun w hw ↦ (hEqOn hw).symm) hmeasD
  refine ⟨hint_sum, ?_⟩
  have hint_eq : (∫ w in P.interior2D, fderiv ℝ F₁ w 1 + fderiv ℝ F₂ w Complex.I) =
      ((∫ w in P.interior2D, divRe w : ℝ) : ℂ) +
        ((∫ w in P.interior2D, divIm w : ℝ) : ℂ) * Complex.I := by
    rw [setIntegral_congr_fun hmeasD hEqOn, integral_add hint_reC hint_imC]
    have h1 : (∫ w in P.interior2D, ((divRe w : ℝ) : ℂ)) =
        ((∫ w in P.interior2D, divRe w : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_re
    have h2 : (∫ w in P.interior2D, ((divIm w : ℝ) : ℂ) * Complex.I) =
        ((∫ w in P.interior2D, divIm w : ℝ) : ℂ) * Complex.I := by
      have hL : (∫ w in P.interior2D, divIm w • Complex.I) =
          (∫ w in P.interior2D, divIm w) • Complex.I :=
        integral_smul_const divIm Complex.I
      simpa only [Complex.real_smul] using hL
    rw [h1, h2]
  rw [hint_eq, heq_re, heq_im]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let L := P.edgeLength j
  let Δw := P.vertices2D (j + 1) - P.vertices2D j
  let segS : ℝ → ℂ := fun s ↦ P.vertices2D j + ((s / L : ℝ) : ℂ) * Δw
  have hseg_cont : Continuous segS := by fun_prop
  have hseg_mem : ∀ s ∈ Set.uIcc 0 L, segS s ∈ U := by
    intro s hs
    have hLpos : 0 < L := P.edgeLength_pos j
    rw [Set.uIcc_of_le hLpos.le] at hs
    have hdiv_nonneg : 0 ≤ s / L := div_nonneg hs.1 hLpos.le
    have ht_seg : (j.val : ℝ) + s / L ∈ Set.Icc (j.val : ℝ) ((j.val : ℝ) + 1) := by
      refine ⟨le_add_of_nonneg_right hdiv_nonneg, ?_⟩
      have hdiv : s / L ≤ 1 := (div_le_one hLpos).mpr hs.2
      linarith
    have ht_icc : (j.val : ℝ) + s / L ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
      refine ⟨add_nonneg (Nat.cast_nonneg j.val) hdiv_nonneg, ?_⟩
      have hj1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      linarith [ht_seg.2]
    have hγeq : polygonalLoop n P.hn P.vertices2D ((j.val : ℝ) + s / L) = segS s := by
      rw [polygonalLoop_eq_on_segment n P.hn P.vertices2D j ht_seg]
      simp [segS, L, Δw]
    exact hregion (TauCeti.subset_filledHull ⟨(j.val : ℝ) + s / L, ht_icc, hγeq⟩)
  have hint_seg_reC : IntervalIntegrable
      (fun s ↦ ((F₁_re (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
        F₂_re (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℝ) : ℂ)) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      (((hF₁_re.continuousOn.comp hseg_cont.continuousOn hseg_mem).mul continuousOn_const).add
        ((hF₂_re.continuousOn.comp hseg_cont.continuousOn hseg_mem).mul continuousOn_const))
  have hint_seg_imC : IntervalIntegrable
      (fun s ↦ ((F₁_im (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
        F₂_im (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℝ) : ℂ) * Complex.I)
      volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (Complex.continuous_ofReal.comp_continuousOn
      (((hF₁_im.continuousOn.comp hseg_cont.continuousOn hseg_mem).mul continuousOn_const).add
        ((hF₂_im.continuousOn.comp hseg_cont.continuousOn hseg_mem).mul continuousOn_const))).mul
      continuousOn_const
  let gRe : ℝ → ℝ := fun s ↦ F₁_re (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
    F₂_re (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₂
  let gIm : ℝ → ℝ := fun s ↦ F₁_im (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₁ +
    F₂_im (segS s) * inner ℝ (P.edgeOutNormal j) P.frame.e₂
  change ((∫ s in (0 : ℝ)..L, gRe s : ℝ) : ℂ) +
      ((∫ s in (0 : ℝ)..L, gIm s : ℝ) : ℂ) * Complex.I =
    ∫ s in (0 : ℝ)..L,
      F₁ (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₁ : ℂ) +
        F₂ (segS s) * (inner ℝ (P.edgeOutNormal j) P.frame.e₂ : ℂ)
  rw [← intervalIntegral.integral_ofReal (f := gRe),
    ← intervalIntegral.integral_ofReal (f := gIm),
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add hint_seg_reC hint_seg_imC]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  apply Complex.ext
  · simp [F₁_re, F₂_re]
  · simp [F₁_im, F₂_im]

/-! ### Non-degenerate witness: unit square in the xy-plane -/

/-- Non-degenerate witness: the unit square `[0, 1] × [0, 1]` embedded in the `xy`-plane
with upward unit normal `(0, 0, 1)` forms a `FlatPolygonPatch 4`. -/
theorem exists_flatPolygonPatch_unitSquare :
    ∃ P : FlatPolygonPatch 4,
      P.origin = 0 ∧
        P.frame.normal = WithLp.toLp 2 ![0, 0, 1] ∧
        P.vertices2D 0 = 0 ∧
        P.vertices2D 1 = 1 ∧
        P.vertices2D 2 = 1 + Complex.I ∧
        P.vertices2D 3 = Complex.I := by
  let F : RightHandedFrame3D :=
    { e₁ := WithLp.toLp 2 ![1, 0, 0]
      e₂ := WithLp.toLp 2 ![0, 1, 0]
      normal := WithLp.toLp 2 ![0, 0, 1]
      norm_e₁ := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
      norm_e₂ := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
      norm_normal := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
      inner_e₁_e₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]
      inner_e₁_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]
      inner_e₂_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]
      cross_e₁_e₂ := by
        ext i
        fin_cases i <;> simp [crossProduct] }
  let verts : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]
  have hn : 3 ≤ 4 := by decide
  let γ := polygonalLoop 4 hn verts
  have hseg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (t : ℂ) := by
    intro t ht
    have h := polygonalLoop_eq_on_segment 4 hn verts 0 (by simpa using ht)
    simpa [γ, verts] using h
  have hseg1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, γ t = 1 + ((t - 1 : ℝ) : ℂ) * Complex.I := by
    intro t ht
    have ht' : t ∈ Set.Icc ((1 : Fin 4).val : ℝ) (((1 : Fin 4).val : ℝ) + 1) := by
      simpa using (show t ∈ Set.Icc (1 : ℝ) (1 + 1) by norm_num; exact ht)
    have h := polygonalLoop_eq_on_segment 4 hn verts 1 ht'
    simpa [γ, verts] using h
  have hseg2 : ∀ t ∈ Set.Icc (2 : ℝ) 3, γ t = (1 + Complex.I) - ((t - 2 : ℝ) : ℂ) := by
    intro t ht
    have ht' : t ∈ Set.Icc ((2 : Fin 4).val : ℝ) (((2 : Fin 4).val : ℝ) + 1) := by
      simpa using (show t ∈ Set.Icc (2 : ℝ) (2 + 1) by norm_num; exact ht)
    have h := polygonalLoop_eq_on_segment 4 hn verts 2 ht'
    have hv2 : verts 2 = 1 + Complex.I := rfl
    have hv3 : verts (2 + 1 : Fin 4) = Complex.I := rfl
    have h2val : ((2 : Fin 4).val : ℝ) = 2 := rfl
    dsimp only [γ]
    rw [h, hv2, hv3, h2val]
    simp [sub_eq_add_neg]
  have hseg3 : ∀ t ∈ Set.Icc (3 : ℝ) 4, γ t = Complex.I - ((t - 3 : ℝ) : ℂ) * Complex.I := by
    intro t ht
    have ht' : t ∈ Set.Icc ((3 : Fin 4).val : ℝ) (((3 : Fin 4).val : ℝ) + 1) := by
      simpa using (show t ∈ Set.Icc (3 : ℝ) (3 + 1) by norm_num; exact ht)
    have h := polygonalLoop_eq_on_segment 4 hn verts 3 ht'
    have hv3 : verts 3 = Complex.I := rfl
    have hv0 : verts (3 + 1 : Fin 4) = 0 := rfl
    have h3val : ((3 : Fin 4).val : ℝ) = 3 := rfl
    dsimp only [γ]
    rw [h, hv3, hv0, h3val]
    simp [sub_eq_add_neg]
  have hsimple : Set.InjOn γ (Set.Ico (0 : ℝ) (4 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h14 : t₁ < 4 := ht₁.2
    have h24 : t₂ < 4 := ht₂.2
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rcases lt_or_ge t₁ 1 with h1₁ | h1₁ <;>
    rcases lt_or_ge t₂ 1 with h2₁ | h2₁
    · rw [hseg0 t₁ ⟨ht₁.1, h1₁.le⟩, hseg0 t₂ ⟨ht₂.1, h2₁.le⟩] at hre
      simpa using hre
    · rcases lt_or_ge t₂ 2 with h2₂ | h2₂
      · rw [hseg0 t₁ ⟨ht₁.1, h1₁.le⟩, hseg1 t₂ ⟨h2₁, h2₂.le⟩] at hre
        simp at hre
        linarith
      · rcases lt_or_ge t₂ 3 with h2₃ | h2₃
        · rw [hseg0 t₁ ⟨ht₁.1, h1₁.le⟩, hseg2 t₂ ⟨h2₂, h2₃.le⟩] at him
          simp at him
        · rw [hseg0 t₁ ⟨ht₁.1, h1₁.le⟩, hseg3 t₂ ⟨h2₃, h24.le⟩] at him
          simp at him
          linarith
    · rcases lt_or_ge t₁ 2 with h1₂ | h1₂
      · rw [hseg1 t₁ ⟨h1₁, h1₂.le⟩, hseg0 t₂ ⟨ht₂.1, h2₁.le⟩] at hre
        simp at hre
        linarith
      · rcases lt_or_ge t₁ 3 with h1₃ | h1₃
        · rw [hseg2 t₁ ⟨h1₂, h1₃.le⟩, hseg0 t₂ ⟨ht₂.1, h2₁.le⟩] at him
          simp at him
        · rw [hseg3 t₁ ⟨h1₃, h14.le⟩, hseg0 t₂ ⟨ht₂.1, h2₁.le⟩] at him
          simp at him
          linarith
    · rcases lt_or_ge t₁ 2 with h1₂ | h1₂ <;>
      rcases lt_or_ge t₂ 2 with h2₂ | h2₂
      · rw [hseg1 t₁ ⟨h1₁, h1₂.le⟩, hseg1 t₂ ⟨h2₁, h2₂.le⟩] at him
        simp at him
        linarith
      · rcases lt_or_ge t₂ 3 with h2₃ | h2₃
        · rw [hseg1 t₁ ⟨h1₁, h1₂.le⟩, hseg2 t₂ ⟨h2₂, h2₃.le⟩] at him
          simp at him
          linarith
        · rw [hseg1 t₁ ⟨h1₁, h1₂.le⟩, hseg3 t₂ ⟨h2₃, h24.le⟩] at hre
          simp at hre
      · rcases lt_or_ge t₁ 3 with h1₃ | h1₃
        · rw [hseg2 t₁ ⟨h1₂, h1₃.le⟩, hseg1 t₂ ⟨h2₁, h2₂.le⟩] at him
          simp at him
          linarith
        · rw [hseg3 t₁ ⟨h1₃, h14.le⟩, hseg1 t₂ ⟨h2₁, h2₂.le⟩] at hre
          simp at hre
      · rcases lt_or_ge t₁ 3 with h1₃ | h1₃ <;>
        rcases lt_or_ge t₂ 3 with h2₃ | h2₃
        · rw [hseg2 t₁ ⟨h1₂, h1₃.le⟩, hseg2 t₂ ⟨h2₂, h2₃.le⟩] at hre
          simp at hre
          linarith
        · rw [hseg2 t₁ ⟨h1₂, h1₃.le⟩, hseg3 t₂ ⟨h2₃, h24.le⟩] at hre
          simp at hre
          linarith
        · rw [hseg3 t₁ ⟨h1₃, h14.le⟩, hseg2 t₂ ⟨h2₂, h2₃.le⟩] at hre
          simp at hre
          linarith
        · rw [hseg3 t₁ ⟨h1₃, h14.le⟩, hseg3 t₂ ⟨h2₃, h24.le⟩] at him
          simp at him
          linarith
  have hposOrient : TauCeti.Contour.jordanSign γ 0 (4 : ℝ) = 1 := by
    have hγ := absolutelyContinuousOnInterval_polygonalLoop 4 hn verts
    have hclosed : γ 0 = γ (4 : ℝ) := by
      have h0 : γ 0 = verts 0 := polygonalLoop_zero 4 hn verts
      have h4 : γ (4 : ℝ) = verts 0 := by
        simpa [γ] using polygonalLoop_end 4 hn verts
      exact h0.trans h4.symm
    let X : ℂ → ℝ := fun z ↦ z.re
    let Y : ℂ → ℝ := fun z ↦ z.im
    have hX : ContDiffOn ℝ 1 X Set.univ := Complex.reCLM.contDiff.contDiffOn
    have hY : ContDiffOn ℝ 1 Y Set.univ := Complex.imCLM.contDiff.contDiffOn
    obtain ⟨hint, _, hgreen⟩ :=
      TauCeti.Green.green_ac_flux_jordan (by norm_num : (0 : ℝ) < 4) hγ hclosed hsimple
        isOpen_univ (Set.subset_univ _) hX hY
    have hdiv : ∀ z : ℂ, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I = 2 := by
      intro z
      have hx : fderiv ℝ X z = Complex.reCLM := Complex.reCLM.fderiv
      have hy : fderiv ℝ Y z = Complex.imCLM := Complex.imCLM.fderiv
      rw [hx, hy]
      norm_num
    have hD_nonneg : 0 ≤ ∫ z in TauCeti.filledHull (γ '' Set.uIcc 0 (4 : ℝ)) \
        (γ '' Set.uIcc 0 (4 : ℝ)), fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by
      refine setIntegral_nonneg ?_ fun z _ ↦ by rw [hdiv z]; norm_num
      have hclosedC : IsClosed (γ '' Set.uIcc 0 (4 : ℝ)) :=
        (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed
      exact hclosedC.isOpen_filledHull_sdiff.measurableSet
    let φ : ℝ → ℝ := fun t ↦ X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re
    have hi01 : (∫ t in (0 : ℝ)..1, φ t) = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..1, φ t) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        filter_upwards [volume.ae_ne (1 : ℝ)] with t ht1 ht
        have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
        have hev : γ =ᶠ[𝓝 t] (fun x : ℝ ↦ (x : ℂ)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ioo)
            fun x hx ↦ hseg0 x (Set.Ioo_subset_Icc_self hx)
        have hγt : γ t = (t : ℂ) := hseg0 t (Set.Ioo_subset_Icc_self ht_ioo)
        have hd : deriv γ t = 1 := by
          have hd0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t := by
            simpa using hasDerivAt_segment_complex 0 1 0 t
          exact hev.deriv_eq.trans hd0.deriv
        simp [φ, X, Y, hγt, hd]
      rw [hcongr, intervalIntegral.integral_zero]
    have hi12 : (∫ t in (1 : ℝ)..2, φ t) = 1 := by
      have hcongr : (∫ t in (1 : ℝ)..2, φ t) = ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        filter_upwards [volume.ae_ne (2 : ℝ)] with t ht2 ht
        have ht_ioo : t ∈ Set.Ioo (1 : ℝ) 2 := ⟨ht.1, lt_of_le_of_ne ht.2 ht2⟩
        have hev : γ =ᶠ[𝓝 t] (fun x : ℝ ↦ 1 + ((x - 1 : ℝ) : ℂ) * Complex.I) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ioo)
            fun x hx ↦ hseg1 x (Set.Ioo_subset_Icc_self hx)
        have hγt : γ t = 1 + ((t - 1 : ℝ) : ℂ) * Complex.I :=
          hseg1 t (Set.Ioo_subset_Icc_self ht_ioo)
        have hd : deriv γ t = Complex.I :=
          hev.deriv_eq.trans (hasDerivAt_segment_complex 1 Complex.I 1 t).deriv
        simp [φ, X, Y, hγt, hd]
      rw [hcongr, intervalIntegral.integral_const]
      norm_num
    have hi23 : (∫ t in (2 : ℝ)..3, φ t) = 1 := by
      have hcongr : (∫ t in (2 : ℝ)..3, φ t) = ∫ _ in (2 : ℝ)..3, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        filter_upwards [volume.ae_ne (3 : ℝ)] with t ht3 ht
        have ht_ioo : t ∈ Set.Ioo (2 : ℝ) 3 := ⟨ht.1, lt_of_le_of_ne ht.2 ht3⟩
        have hev : γ =ᶠ[𝓝 t] (fun x : ℝ ↦ (1 + Complex.I) + ((x - 2 : ℝ) : ℂ) * (-1)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ioo)
            fun x hx ↦ by rw [hseg2 x (Set.Ioo_subset_Icc_self hx)]; ring
        have hγt : γ t = (1 + Complex.I) - ((t - 2 : ℝ) : ℂ) :=
          hseg2 t (Set.Ioo_subset_Icc_self ht_ioo)
        have hd : deriv γ t = -1 :=
          hev.deriv_eq.trans (hasDerivAt_segment_complex (1 + Complex.I) (-1) 2 t).deriv
        simp [φ, X, Y, hγt, hd]
      rw [hcongr, intervalIntegral.integral_const]
      norm_num
    have hi34 : (∫ t in (3 : ℝ)..4, φ t) = 0 := by
      have hcongr : (∫ t in (3 : ℝ)..4, φ t) = ∫ _ in (3 : ℝ)..4, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (by norm_num)]
        filter_upwards [volume.ae_ne (4 : ℝ)] with t ht4 ht
        have ht_ioo : t ∈ Set.Ioo (3 : ℝ) 4 := ⟨ht.1, lt_of_le_of_ne ht.2 ht4⟩
        have hev : γ =ᶠ[𝓝 t] (fun x : ℝ ↦ Complex.I + ((x - 3 : ℝ) : ℂ) * (-Complex.I)) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_ioo)
            fun x hx ↦ by rw [hseg3 x (Set.Ioo_subset_Icc_self hx)]; ring
        have hγt : γ t = Complex.I - ((t - 3 : ℝ) : ℂ) * Complex.I :=
          hseg3 t (Set.Ioo_subset_Icc_self ht_ioo)
        have hd : deriv γ t = -Complex.I :=
          hev.deriv_eq.trans (hasDerivAt_segment_complex Complex.I (-Complex.I) 3 t).deriv
        simp [φ, X, Y, hγt, hd]
      rw [hcongr, intervalIntegral.integral_zero]
    have hsplit : (∫ t in (0 : ℝ)..(4 : ℝ), φ t) = 2 := by
      have hu : Set.uIcc (0 : ℝ) (4 : ℝ) = Set.Icc 0 4 := Set.uIcc_of_le (by norm_num)
      have h01 : IntervalIntegrable φ volume 0 1 :=
        hint.mono_set (Set.uIcc_subset_uIcc (by rw [hu]; norm_num) (by rw [hu]; norm_num))
      have h12 : IntervalIntegrable φ volume 1 2 :=
        hint.mono_set (Set.uIcc_subset_uIcc (by rw [hu]; norm_num) (by rw [hu]; norm_num))
      have h23 : IntervalIntegrable φ volume 2 3 :=
        hint.mono_set (Set.uIcc_subset_uIcc (by rw [hu]; norm_num) (by rw [hu]; norm_num))
      have h34 : IntervalIntegrable φ volume 3 4 :=
        hint.mono_set (Set.uIcc_subset_uIcc (by rw [hu]; norm_num) (by rw [hu]; norm_num))
      have h02 : IntervalIntegrable φ volume 0 2 := h01.trans h12
      have h03 : IntervalIntegrable φ volume 0 3 := h02.trans h23
      rw [← intervalIntegral.integral_add_adjacent_intervals h03 h34,
        ← intervalIntegral.integral_add_adjacent_intervals h02 h23,
        ← intervalIntegral.integral_add_adjacent_intervals h01 h12,
        hi01, hi12, hi23, hi34]
      norm_num
    change (∫ t in (0 : ℝ)..(4 : ℝ), φ t) = _ at hgreen
    rw [hsplit] at hgreen
    rcases hγ.jordanSign_eq_one_or_neg_one (by norm_num : (0 : ℝ) < 4) hclosed hsimple with
      h1 | hn1
    · exact h1
    · exfalso
      rw [hn1, Int.cast_neg, Int.cast_one, neg_one_mul] at hgreen
      linarith
  exact ⟨⟨hn, F, 0, verts, hsimple, hposOrient⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BoundaryElement
