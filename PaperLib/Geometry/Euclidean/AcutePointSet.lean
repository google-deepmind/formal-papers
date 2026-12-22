module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Acute Point Sets and the Danzer--Grünbaum Bound

This module develops acute-angle predicates for triples and point sets in Euclidean spaces
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), together with the Danzer--Grünbaum theorem (1962)
bounding the cardinality of any acute point set in $\mathbb{R}^n$ by $2^n$:

* **Euclidean acute-angle predicates**: `HasAcuteAngleAt u v w` ($\langle u - v, u - w \rangle >
  0$), `IsAcuteTriangle u v w` (all three angles acute), and `IsAcutePointSet S` (every triple of
  distinct points in $S$ forms an acute triangle), together with squared-distance and
  `EuclideanGeometry.angle` characterizations, symmetry, pairwise distinctness, translation and
  linear-isometry invariance, and subset heredity.
* **Danzer--Grünbaum cardinality bound and finiteness**: every finite acute point set
  $S \subset \mathbb{R}^n$ satisfies $|S| \le 2^n$, proved by reducing to the affine span
  $\mathrm{aff}(S) \cong \mathbb{R}^k$ ($k \le n$) and packing $|S|$ homothetic copies
  $\frac{1}{2}(x + K)$ of the convex hull $K = \mathrm{conv}(S)$ inside $K$ with pairwise
  hyperplane-separated intersections of measure zero. Consequently every acute subset of
  $\mathbb{R}^n$ is finite of cardinality at most $2^n$.
* **Planar witnesses**: explicit positive (`{(0, 0), (2, 0), (1, 2)}`, an acute triangle of
  cardinality $3$) and negative (`{(0, 0), (1, 0), (0, 1)}`, a right triangle) witnesses in
  $\mathbb{R}^2$.

## Main declarations

* `EuclideanSpace.HasAcuteAngleAt`, `EuclideanSpace.IsAcuteTriangle`,
  `EuclideanSpace.IsAcutePointSet`: acute-angle predicates on $\mathbb{R}^n$ with `_def` and
  `@[simp, grind =] _iff` APIs.
* `EuclideanSpace.norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner`,
  `EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos`,
  `EuclideanSpace.angle_lt_pi_div_two_iff_hasAcuteAngleAt`,
  `EuclideanSpace.angle_lt_pi_div_two_iff_norm_sq_pos`: polarization and Euclidean-angle
  equivalences for acute angles.
* `EuclideanSpace.hasAcuteAngleAt_comm`, `EuclideanSpace.IsAcuteTriangle.symm_right`,
  `EuclideanSpace.IsAcuteTriangle.symm_left`, `EuclideanSpace.HasAcuteAngleAt.ne_left`,
  `EuclideanSpace.HasAcuteAngleAt.ne_right`, `EuclideanSpace.IsAcuteTriangle.pairwise_ne`,
  `EuclideanSpace.hasAcuteAngleAt_add_right`, `EuclideanSpace.isAcutePointSet_image_add_right`,
  `EuclideanSpace.hasAcuteAngleAt_linearIsometry`,
  `EuclideanSpace.isAcutePointSet_image_linearIsometry`,
  `EuclideanSpace.IsAcutePointSet.subset`, `EuclideanSpace.isAcutePointSet_iff_hasAcuteAngleAt`:
  symmetry, non-degeneracy, rigid-motion invariance, and heredity.
* `EuclideanSpace.IsAcutePointSet.card_le_two_pow`, `EuclideanSpace.IsAcutePointSet.finite`,
  `EuclideanSpace.IsAcutePointSet.ncard_le_two_pow`: the Danzer--Grünbaum theorem $|S| \le 2^n$
  for finite and arbitrary acute subsets of $\mathbb{R}^n$.
* `EuclideanSpace.acuteWitnessSet`, `EuclideanSpace.isAcutePointSet_acuteWitnessSet`,
  `EuclideanSpace.ncard_acuteWitnessSet`, `EuclideanSpace.rightWitnessSet`,
  `EuclideanSpace.not_isAcutePointSet_rightWitnessSet`,
  `EuclideanSpace.exists_isAcutePointSet_and_not_isAcutePointSet`: nontrivial planar witnesses.
-/

@[expose] public section

open MeasureTheory Set
open scoped Finset RealInnerProductSpace

namespace EuclideanSpace

/-! ### Acute-Angle Predicates and Basic API -/

section AcutePredicates

variable {n : ℕ}

/-- Three points $u, v, w \in \mathbb{R}^n$ form an acute angle at vertex $u$ if
$\langle u - v, u - w \rangle > 0$. -/
def HasAcuteAngleAt (u v w : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < inner ℝ (u - v) (u - w)

/-- Definitional unfolding of `EuclideanSpace.HasAcuteAngleAt`. -/
theorem hasAcuteAngleAt_def (u v w : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt u v w = (0 < inner ℝ (u - v) (u - w)) :=
  rfl

/-- Equivalence unfolding of `EuclideanSpace.HasAcuteAngleAt`. -/
@[simp, grind =]
theorem hasAcuteAngleAt_iff {u v w : EuclideanSpace ℝ (Fin n)} :
    HasAcuteAngleAt u v w ↔ 0 < inner ℝ (u - v) (u - w) :=
  Iff.rfl

/-- Three points $u, v, w \in \mathbb{R}^n$ form an acute triangle if all three vertex angles at
$u$, $v$, and $w$ are strictly acute. -/
def IsAcuteTriangle (u v w : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasAcuteAngleAt u v w ∧ HasAcuteAngleAt v u w ∧ HasAcuteAngleAt w u v

/-- Definitional unfolding of `EuclideanSpace.IsAcuteTriangle`. -/
theorem isAcuteTriangle_def (u v w : EuclideanSpace ℝ (Fin n)) :
    IsAcuteTriangle u v w =
      (HasAcuteAngleAt u v w ∧ HasAcuteAngleAt v u w ∧ HasAcuteAngleAt w u v) :=
  rfl

/-- Equivalence unfolding of `EuclideanSpace.IsAcuteTriangle`. -/
@[simp, grind =]
theorem isAcuteTriangle_iff {u v w : EuclideanSpace ℝ (Fin n)} :
    IsAcuteTriangle u v w ↔
      HasAcuteAngleAt u v w ∧ HasAcuteAngleAt v u w ∧ HasAcuteAngleAt w u v :=
  Iff.rfl

/-- A subset $S \subseteq \mathbb{R}^n$ is an acute point set if every triple of pairwise distinct
points in $S$ forms an acute triangle. -/
def IsAcutePointSet (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
    u ≠ v → u ≠ w → v ≠ w → IsAcuteTriangle u v w

/-- Definitional unfolding of `EuclideanSpace.IsAcutePointSet`. -/
theorem isAcutePointSet_def (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsAcutePointSet S =
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → IsAcuteTriangle u v w :=
  rfl

/-- Equivalence unfolding of `EuclideanSpace.IsAcutePointSet`. -/
@[simp, grind =]
theorem isAcutePointSet_iff {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsAcutePointSet S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → IsAcuteTriangle u v w :=
  Iff.rfl

/-- Polarization identity relating squared edge lengths of a triangle $(u, v, w)$ in $\mathbb{R}^n$
to the inner product at vertex $u$:
$\|u - v\|^2 + \|u - w\|^2 - \|v - w\|^2 = 2 \langle u - v, u - w \rangle$. -/
theorem norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner (u v w : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ ^ 2 + ‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 = 2 * inner ℝ (u - v) (u - w) := by
  have hsub : v - w = (u - w) - (u - v) := by abel
  rw [hsub, norm_sub_sq_real (u - w) (u - v), real_inner_comm]
  ring

/-- The angle at $u$ in $(u, v, w)$ is acute if and only if
$\|u - v\|^2 + \|u - w\|^2 - \|v - w\|^2 > 0$. -/
theorem hasAcuteAngleAt_iff_norm_sq_pos (u v w : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt u v w ↔ 0 < ‖u - v‖ ^ 2 + ‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 := by
  rw [hasAcuteAngleAt_iff, norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner]
  constructor <;> intro h <;> linarith

/-- The unoriented Euclidean angle $\angle v u w$ is strictly less than $\pi / 2$ if and only if
`HasAcuteAngleAt u v w` holds (including degenerate cases where $v = u$ or $w = u$). -/
theorem angle_lt_pi_div_two_iff_hasAcuteAngleAt (u v w : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.angle v u w < Real.pi / 2 ↔ HasAcuteAngleAt u v w := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← neg_sub u v, ← neg_sub u w,
    InnerProductGeometry.angle_neg_neg, hasAcuteAngleAt_iff, ← not_le, ← not_le,
    InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]

/-- The unoriented Euclidean angle $\angle v u w$ is strictly less than $\pi / 2$ if and only if
$\|u - v\|^2 + \|u - w\|^2 - \|v - w\|^2 > 0$. -/
theorem angle_lt_pi_div_two_iff_norm_sq_pos (u v w : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.angle v u w < Real.pi / 2 ↔
      0 < ‖u - v‖ ^ 2 + ‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 := by
  rw [angle_lt_pi_div_two_iff_hasAcuteAngleAt, hasAcuteAngleAt_iff_norm_sq_pos]

/-- Symmetry of `HasAcuteAngleAt` in its two ray endpoints. -/
theorem hasAcuteAngleAt_comm (u v w : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt u v w ↔ HasAcuteAngleAt u w v := by
  simp only [hasAcuteAngleAt_iff, real_inner_comm]

/-- Swapping the two ray endpoints preserves `HasAcuteAngleAt`. -/
theorem HasAcuteAngleAt.symm {u v w : EuclideanSpace ℝ (Fin n)} (h : HasAcuteAngleAt u v w) :
    HasAcuteAngleAt u w v :=
  (hasAcuteAngleAt_comm u v w).mp h

/-- Swapping the second and third vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.symm_right {u v w : EuclideanSpace ℝ (Fin n)}
    (h : IsAcuteTriangle u v w) : IsAcuteTriangle u w v :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Swapping the first and second vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.symm_left {u v w : EuclideanSpace ℝ (Fin n)}
    (h : IsAcuteTriangle u v w) : IsAcuteTriangle v u w :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Cyclic rotation of vertices preserves `IsAcuteTriangle`. -/
theorem IsAcuteTriangle.rotate {u v w : EuclideanSpace ℝ (Fin n)}
    (h : IsAcuteTriangle u v w) : IsAcuteTriangle v w u :=
  h.symm_left.symm_right

/-- If the angle at $u$ between $v$ and $w$ is acute, then $u \ne v$. -/
theorem HasAcuteAngleAt.ne_left {u v w : EuclideanSpace ℝ (Fin n)}
    (h : HasAcuteAngleAt u v w) : u ≠ v := by
  rintro rfl
  simp at h

/-- If the angle at $u$ between $v$ and $w$ is acute, then $u \ne w$. -/
theorem HasAcuteAngleAt.ne_right {u v w : EuclideanSpace ℝ (Fin n)}
    (h : HasAcuteAngleAt u v w) : u ≠ w :=
  h.symm.ne_left

/-- The three vertices of an acute triangle are pairwise distinct. -/
theorem IsAcuteTriangle.pairwise_ne {u v w : EuclideanSpace ℝ (Fin n)}
    (h : IsAcuteTriangle u v w) : u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  ⟨h.1.ne_left, h.1.ne_right, h.2.1.ne_right⟩

/-- Right translation preserves `HasAcuteAngleAt`. -/
theorem hasAcuteAngleAt_add_right (u v w t : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt (u + t) (v + t) (w + t) ↔ HasAcuteAngleAt u v w := by
  simp only [hasAcuteAngleAt_iff, add_sub_add_right_eq_sub]

/-- Left translation preserves `HasAcuteAngleAt`. -/
theorem hasAcuteAngleAt_add_left (t u v w : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt (t + u) (t + v) (t + w) ↔ HasAcuteAngleAt u v w := by
  simp only [hasAcuteAngleAt_iff, add_sub_add_left_eq_sub]

/-- Right translation preserves `IsAcuteTriangle`. -/
theorem isAcuteTriangle_add_right (u v w t : EuclideanSpace ℝ (Fin n)) :
    IsAcuteTriangle (u + t) (v + t) (w + t) ↔ IsAcuteTriangle u v w := by
  simp only [isAcuteTriangle_iff, hasAcuteAngleAt_add_right]

/-- Left translation preserves `IsAcuteTriangle`. -/
theorem isAcuteTriangle_add_left (t u v w : EuclideanSpace ℝ (Fin n)) :
    IsAcuteTriangle (t + u) (t + v) (t + w) ↔ IsAcuteTriangle u v w := by
  simp only [isAcuteTriangle_iff, hasAcuteAngleAt_add_left]

/-- Right translation preserves `IsAcutePointSet`. -/
theorem isAcutePointSet_image_add_right (S : Set (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) :
    IsAcutePointSet ((· + t) '' S) ↔ IsAcutePointSet S := by
  constructor
  · intro hS u hu v hv w hw huv huw hvw
    have h := hS (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (mem_image_of_mem _ hw)
      (by simpa using huv) (by simpa using huw) (by simpa using hvw)
    exact (isAcuteTriangle_add_right u v w t).mp h
  · rintro hS _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ huv huw hvw
    exact (isAcuteTriangle_add_right u v w t).mpr
      (hS hu hv hw (by simpa using huv) (by simpa using huw) (by simpa using hvw))

/-- Left translation preserves `IsAcutePointSet`. -/
theorem isAcutePointSet_image_add_left (t : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsAcutePointSet ((t + ·) '' S) ↔ IsAcutePointSet S := by
  simpa only [add_comm t] using isAcutePointSet_image_add_right S t

/-- Every linear isometry $\mathbb{R}^n \to \mathbb{R}^m$ preserves `HasAcuteAngleAt`. -/
theorem hasAcuteAngleAt_linearIsometry {m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (u v w : EuclideanSpace ℝ (Fin n)) :
    HasAcuteAngleAt (f u) (f v) (f w) ↔ HasAcuteAngleAt u v w := by
  simp only [hasAcuteAngleAt_iff, ← map_sub, f.inner_map_map]

/-- Every linear isometry $\mathbb{R}^n \to \mathbb{R}^m$ preserves `IsAcuteTriangle`. -/
theorem isAcuteTriangle_linearIsometry {m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (u v w : EuclideanSpace ℝ (Fin n)) :
    IsAcuteTriangle (f u) (f v) (f w) ↔ IsAcuteTriangle u v w := by
  simp only [isAcuteTriangle_iff, hasAcuteAngleAt_linearIsometry]

/-- Every linear isometry $\mathbb{R}^n \to \mathbb{R}^m$ preserves `IsAcutePointSet`. -/
theorem isAcutePointSet_image_linearIsometry {m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsAcutePointSet (f '' S) ↔ IsAcutePointSet S := by
  constructor
  · intro hS u hu v hv w hw huv huw hvw
    have h := hS (mem_image_of_mem f hu) (mem_image_of_mem f hv) (mem_image_of_mem f hw)
      (f.injective.ne huv) (f.injective.ne huw) (f.injective.ne hvw)
    exact (isAcuteTriangle_linearIsometry f u v w).mp h
  · rintro hS _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ huv huw hvw
    exact (isAcuteTriangle_linearIsometry f u v w).mpr
      (hS hu hv hw (fun h ↦ huv (congrArg f h))
        (fun h ↦ huw (congrArg f h)) (fun h ↦ hvw (congrArg f h)))

/-- Every subset of an acute point set is acute. -/
theorem IsAcutePointSet.subset {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : IsAcutePointSet T) (hST : S ⊆ T) : IsAcutePointSet S :=
  fun _ hu _ hv _ hw huv huw hvw ↦ hT (hST hu) (hST hv) (hST hw) huv huw hvw

/-- A point set is acute if and only if every ordered triple of pairwise distinct points forms an
acute angle at its first vertex. -/
theorem isAcutePointSet_iff_hasAcuteAngleAt (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsAcutePointSet S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → HasAcuteAngleAt u v w := by
  constructor
  · intro hS u hu v hv w hw huv huw hvw
    exact (hS hu hv hw huv huw hvw).1
  · intro hS u hu v hv w hw huv huw hvw
    exact ⟨hS hu hv hw huv huw hvw, hS hv hu hw huv.symm hvw huw,
      hS hw hu hv huw.symm hvw.symm huv⟩

/-- The empty set in $\mathbb{R}^n$ is vacuously an acute point set. -/
theorem isAcutePointSet_empty :
    IsAcutePointSet (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hu ↦ hu.elim

/-- Every singleton in $\mathbb{R}^n$ is vacuously an acute point set. -/
theorem isAcutePointSet_singleton (x : EuclideanSpace ℝ (Fin n)) :
    IsAcutePointSet ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
  intro u hu v hv _ _ huv _ _
  rw [mem_singleton_iff] at hu hv
  exact (huv (hu.trans hv.symm)).elim

/-- Every two-point set in $\mathbb{R}^n$ is vacuously an acute point set. -/
theorem isAcutePointSet_pair (x y : EuclideanSpace ℝ (Fin n)) :
    IsAcutePointSet ({x, y} : Set (EuclideanSpace ℝ (Fin n))) := by
  intro u hu v hv w hw huv huw hvw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp_all

/-- A set of three pairwise distinct points $\{u, v, w\} \subset \mathbb{R}^n$ is an acute point
set if and only if $(u, v, w)$ is an acute triangle. -/
theorem isAcutePointSet_triple_iff {u v w : EuclideanSpace ℝ (Fin n)}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    IsAcutePointSet ({u, v, w} : Set (EuclideanSpace ℝ (Fin n))) ↔ IsAcuteTriangle u v w := by
  constructor
  · intro hS
    exact hS (by simp) (by simp) (by simp) huv huw hvw
  · intro hT a ha b hb c hc hab hac hbc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim
      | exact (hac rfl).elim
      | exact (hbc rfl).elim
      | exact hT
      | exact hT.symm_right
      | exact hT.symm_left
      | exact hT.rotate
      | exact hT.rotate.rotate
      | exact hT.rotate.symm_left

end AcutePredicates

/-! ### Danzer--Grünbaum Theorem ($|S| \le 2^n$) -/

section DanzerGrunbaum

/-- Every point of an acute set $S$ lies in the closed slab bounded by the hyperplanes orthogonal
to $y - x$ passing through $x$ and $y$, for any distinct $x, y \in S$. -/
private lemma inner_slab_of_isAcutePointSet {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : IsAcutePointSet S) {x y w : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S) (hxy : x ≠ y) :
    inner ℝ x (y - x) ≤ inner ℝ w (y - x) ∧ inner ℝ w (y - x) ≤ inner ℝ y (y - x) := by
  have hxy_le : inner ℝ x (y - x) ≤ inner ℝ y (y - x) := by
    have hnn : 0 ≤ inner ℝ (y - x) (y - x) := real_inner_self_nonneg
    rw [inner_sub_left] at hnn
    linarith
  by_cases hwx : w = x
  · subst hwx
    exact ⟨le_rfl, hxy_le⟩
  by_cases hwy : w = y
  · subst hwy
    exact ⟨hxy_le, le_rfl⟩
  have htri : IsAcuteTriangle x y w := hS hx hy hw hxy (Ne.symm hwx) (Ne.symm hwy)
  have h1 : 0 < inner ℝ (x - y) (x - w) := htri.1
  have h2 : 0 < inner ℝ (y - x) (y - w) := htri.2.1
  have h1' : inner ℝ (x - y) (x - w) = inner ℝ w (y - x) - inner ℝ x (y - x) := by
    rw [← neg_sub y x, ← neg_sub w x, inner_neg_neg, real_inner_comm, inner_sub_left]
  have h2' : inner ℝ (y - x) (y - w) = inner ℝ y (y - x) - inner ℝ w (y - x) := by
    rw [real_inner_comm, inner_sub_left]
  constructor <;> linarith

/-- The closed orthogonal slab $\{z \mid \langle x, y - x \rangle \le \langle z, y - x \rangle \le
\langle y, y - x \rangle\}$ is convex. -/
private lemma convex_slab {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin k) |
      inner ℝ x (y - x) ≤ inner ℝ z (y - x) ∧ inner ℝ z (y - x) ≤ inner ℝ y (y - x)} := by
  intro a ha b hb t s ht hs hts
  simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
  constructor
  · calc
      inner ℝ x (y - x) = (t + s) * inner ℝ x (y - x) := by rw [hts, one_mul]
      _ = t * inner ℝ x (y - x) + s * inner ℝ x (y - x) := add_mul _ _ _
      _ ≤ t * inner ℝ a (y - x) + s * inner ℝ b (y - x) :=
          add_le_add (mul_le_mul_of_nonneg_left ha.1 ht) (mul_le_mul_of_nonneg_left hb.1 hs)
  · calc
      t * inner ℝ a (y - x) + s * inner ℝ b (y - x)
          ≤ t * inner ℝ y (y - x) + s * inner ℝ y (y - x) :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2 ht) (mul_le_mul_of_nonneg_left hb.2 hs)
      _ = (t + s) * inner ℝ y (y - x) := (add_mul _ _ _).symm
      _ = inner ℝ y (y - x) := by rw [hts, one_mul]

/-- Explicit midpoint formula for the half-homothety centered at `x`. -/
private lemma homothety_half_apply {k : ℕ} (x z : EuclideanSpace ℝ (Fin k)) :
    AffineMap.homothety x (1 / 2 : ℝ) z = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- Full-dimensional case of the Danzer--Grünbaum bound: if a finite acute point set
$S \subset \mathbb{R}^k$ has affine span equal to $\mathbb{R}^k$, then $|S| \le 2^k$. -/
private lemma card_le_two_pow_of_affineSpan_eq_top {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : IsAcutePointSet (S : Set (EuclideanSpace ℝ (Fin k))))
    (hspan : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin k))) = ⊤) :
    #S ≤ 2 ^ k := by
  set K : Set (EuclideanSpace ℝ (Fin k)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin k)))
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_span : affineSpan ℝ K = ⊤ :=
    top_unique (hspan.symm.le.trans (affineSpan_mono ℝ (subset_convexHull ℝ _)))
  have hK_int : (interior K).Nonempty :=
    hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hK_span
  have hK_pos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK_int).trans_le (measure_mono interior_subset)
  have hK_lt_top : volume K < ⊤ := hK_comp.measure_lt_top
  let f : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin k)) :=
    fun x ↦ AffineMap.homothety x (1 / 2 : ℝ) '' K
  have hf_sub : ∀ x ∈ S, f x ⊆ K := by
    rintro x hx _ ⟨z, hz, rfl⟩
    have hxK : x ∈ K :=
      subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin k))) (Finset.mem_coe.mpr hx)
    rw [homothety_half_apply]
    exact hK_conv hxK hz (by norm_num) (by norm_num) (by norm_num)
  have hf_meas : ∀ x ∈ S, NullMeasurableSet (f x) volume := by
    intro x _
    have hcont : Continuous (AffineMap.homothety x (1 / 2 : ℝ)) := by
      change Continuous (fun z ↦ (1 / 2 : ℝ) • (z - x) + x)
      fun_prop
    exact (hK_comp.image hcont).isClosed.measurableSet.nullMeasurableSet
  have hf_vol : ∀ x, volume (f x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K := by
    intro x
    rw [Measure.addHaar_image_homothety volume x (1 / 2 : ℝ) K, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  have hf_disj : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin k)))
      (Function.onFun (AEDisjoint volume) f) := by
    intro x hx y hy hxy
    have hK_slab : K ⊆ {z | inner ℝ x (y - x) ≤ inner ℝ z (y - x) ∧
        inner ℝ z (y - x) ≤ inner ℝ y (y - x)} :=
      convexHull_min (fun w hw ↦ inner_slab_of_isAcutePointSet hS hx hy hw hxy) (convex_slab x y)
    let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • (x + y)
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin k)) :=
      AffineSubspace.mk' m (LinearMap.ker (innerSL ℝ (y - x)).toLinearMap)
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hyH : y ∈ H := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply] at hyH
      have hym : y -ᵥ m = (1 / 2 : ℝ) • (y - x) := by
        simp only [vsub_eq_sub, m]; module
      rw [hym, inner_smul_right] at hyH
      have hpos : 0 < inner ℝ (y - x) (y - x) :=
        real_inner_self_pos.mpr (sub_ne_zero.mpr hxy.symm)
      linarith
    refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume H hH_ne_top)
    rintro p ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hp⟩⟩
    have hle : inner ℝ (AffineMap.homothety x (1 / 2 : ℝ) z₁) (y - x) ≤
        (1 / 2 : ℝ) * (inner ℝ x (y - x) + inner ℝ y (y - x)) := by
      have hz₁_le := (hK_slab hz₁).2
      rw [homothety_half_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith
    have hge : (1 / 2 : ℝ) * (inner ℝ x (y - x) + inner ℝ y (y - x)) ≤
        inner ℝ (AffineMap.homothety x (1 / 2 : ℝ) z₁) (y - x) := by
      have hz₂_ge := (hK_slab hz₂).1
      rw [← hp, homothety_half_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith
    change AffineMap.homothety x (1 / 2 : ℝ) z₁ ∈ H
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, vsub_eq_sub, real_inner_comm, inner_sub_left, le_antisymm hle hge]
    simp only [m, real_inner_smul_left, inner_add_left]
    ring
  have hsum_le : (#S : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K ≤ volume K := by
    calc
      (#S : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K
          = ∑ _x ∈ S, (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume K) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ S, volume (f x) := Finset.sum_congr rfl fun x _ ↦ (hf_vol x).symm
      _ = volume (⋃ x ∈ S, f x) := (measure_biUnion_finset₀ hf_disj hf_meas).symm
      _ ≤ volume K := measure_mono (iUnion₂_subset hf_sub)
  have hmul_le : (#S : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ 1 := by
    have h1 : volume K * ((#S : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ≤ volume K * 1 := by
      rwa [mul_comm, mul_one]
    exact (ENNReal.mul_le_mul_iff_right hK_pos.ne' hK_lt_top.ne).mp h1
  have hreal_le : (#S : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one] at hmul_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmul_le
  have hcast : (#S : ℝ) ≤ (2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow] at hreal_le
    calc
      (#S : ℝ) = (#S : ℝ) * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by
        rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      _ ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hreal_le hpos.le
      _ = (2 : ℝ) ^ k := one_mul _
  exact_mod_cast hcast

/-- **Danzer--Grünbaum Theorem (1962)** for finite sets: every finite acute point set
$S \subset \mathbb{R}^n$ has cardinality at most $2^n$. -/
theorem IsAcutePointSet.card_le_two_pow {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hS : IsAcutePointSet (S : Set (EuclideanSpace ℝ (Fin n)))) :
    #S ≤ 2 ^ n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := A.direction
  let k : ℕ := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := (stdOrthonormalBasis ℝ V).repr
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    e.toLinearMap.comp V.orthogonalProjectionOnto.toLinearMap
  let Ψ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    AffineMap.mk' (fun x ↦ L (x - p₀)) L p₀ (fun x ↦ by simp [vsub_eq_sub, vadd_eq_add])
  have hΨ_sub_apply : ∀ {x y : EuclideanSpace ℝ (Fin n)} (hxy : x - y ∈ V),
      Ψ x - Ψ y = e ⟨x - y, hxy⟩ := by
    intro x y hxy
    change L (x - p₀) - L (y - p₀) = e ⟨x - y, hxy⟩
    rw [← map_sub, sub_sub_sub_cancel_right]
    change e (V.orthogonalProjectionOnto (x - y)) = e ⟨x - y, hxy⟩
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hxy⟩]
  have hΨ_inner : ∀ {u v w : EuclideanSpace ℝ (Fin n)}, u ∈ S → v ∈ S → w ∈ S →
      inner ℝ (Ψ u - Ψ v) (Ψ u - Ψ w) = inner ℝ (u - v) (u - w) := by
    intro u v w hu hv hw
    have huv : u - v ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hu) (subset_affineSpan ℝ _ hv)
    have huw : u - w ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hu) (subset_affineSpan ℝ _ hw)
    rw [hΨ_sub_apply huv, hΨ_sub_apply huw, e.inner_map_map]
    rfl
  have hΨ_inj : Set.InjOn Ψ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx y hy hxy
    have h0 : inner ℝ (x - y) (x - y) = 0 := by
      rw [← hΨ_inner hx hy hy, hxy, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  let S' : Finset (EuclideanSpace ℝ (Fin k)) := S.image Ψ
  have hS'_card : #S' = #S := Finset.card_image_of_injOn hΨ_inj
  have hS'_acute : IsAcutePointSet (S' : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [isAcutePointSet_iff_hasAcuteAngleAt]
    intro a ha b hb c hc hab hac hbc
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
    rw [hasAcuteAngleAt_iff, hΨ_inner hu hv hw]
    exact (hS hu hv hw (fun h ↦ hab (congrArg Ψ h))
      (fun h ↦ hac (congrArg Ψ h)) (fun h ↦ hbc (congrArg Ψ h))).1
  have hS'_span : affineSpan ℝ (S' : Set (EuclideanSpace ℝ (Fin k))) = ⊤ := by
    have himg : (S' : Set (EuclideanSpace ℝ (Fin k))) = Ψ '' (S : Set _) := by simp [S']
    rw [himg, ← AffineSubspace.map_span]
    refine eq_top_iff.mpr fun z _ ↦ ?_
    let v : V := e.symm z
    have hpv : (v : EuclideanSpace ℝ (Fin n)) +ᵥ p₀ ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction v.property (subset_affineSpan ℝ _ hp₀)
    refine ⟨(v : EuclideanSpace ℝ (Fin n)) +ᵥ p₀, hpv, ?_⟩
    change L ((v : EuclideanSpace ℝ (Fin n)) + p₀ - p₀) = z
    rw [add_sub_cancel_right]
    change e (V.orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin n))) = z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v,
      LinearIsometryEquiv.apply_symm_apply]
  have hk_le : k ≤ n := by
    simpa only [k, finrank_euclideanSpace_fin] using Submodule.finrank_le V
  calc
    #S = #S' := hS'_card.symm
    _ ≤ 2 ^ k := card_le_two_pow_of_affineSpan_eq_top hS'_acute hS'_span
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hk_le

/-- Every acute point set in $\mathbb{R}^n$ is finite. -/
theorem IsAcutePointSet.finite {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsAcutePointSet S) : S.Finite := by
  by_contra hinf
  obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ n + 1)
  have hle : #T ≤ 2 ^ n := (hS.subset hTS).card_le_two_pow
  omega

/-- **Danzer--Grünbaum Theorem (1962)** for arbitrary sets: every acute point set
$S \subseteq \mathbb{R}^n$ has cardinality `S.ncard ≤ 2 ^ n`. -/
theorem IsAcutePointSet.ncard_le_two_pow {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsAcutePointSet S) : S.ncard ≤ 2 ^ n := by
  have hfin : S.Finite := hS.finite
  rw [Set.ncard_eq_toFinset_card S hfin]
  have hT : IsAcutePointSet (hfin.toFinset : Set (EuclideanSpace ℝ (Fin n))) := by
    simpa only [Set.Finite.coe_toFinset] using hS
  exact hT.card_le_two_pow

end DanzerGrunbaum

/-! ### Planar Positive and Negative Witnesses -/

section Witnesses

/-- Concrete planar acute triangle $\{(0, 0), (2, 0), (1, 2)\} \subset \mathbb{R}^2$. -/
noncomputable def acuteWitnessSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 0], !₂[(1 : ℝ), 2]}

/-- Definitional unfolding of `EuclideanSpace.acuteWitnessSet`. -/
theorem acuteWitnessSet_def :
    acuteWitnessSet = {!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 0], !₂[(1 : ℝ), 2]} :=
  rfl

/-- Concrete planar right triangle $\{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$. -/
noncomputable def rightWitnessSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]}

/-- Definitional unfolding of `EuclideanSpace.rightWitnessSet`. -/
theorem rightWitnessSet_def :
    rightWitnessSet = {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} :=
  rfl

/-- Helper computing inner products in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

/-- Helper proving distinctness of two points in `EuclideanSpace ℝ (Fin 2)` from a coordinate. -/
private lemma fin_two_ne_of_coord {x y : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (h : x i ≠ y i) : x ≠ y :=
  fun hxy ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy)

/-- The triple $((0, 0), (2, 0), (1, 2))$ in $\mathbb{R}^2$ is an acute triangle. -/
theorem isAcuteTriangle_acuteWitness :
    IsAcuteTriangle (!₂[(0 : ℝ), 0]) (!₂[(2 : ℝ), 0]) (!₂[(1 : ℝ), 2]) := by
  simp only [isAcuteTriangle_iff, hasAcuteAngleAt_iff, inner_fin_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The planar set `acuteWitnessSet = {(0, 0), (2, 0), (1, 2)}` is an acute point set. -/
theorem isAcutePointSet_acuteWitnessSet : IsAcutePointSet acuteWitnessSet := by
  rw [acuteWitnessSet_def,
    isAcutePointSet_triple_iff (fin_two_ne_of_coord 0 (by norm_num))
      (fin_two_ne_of_coord 0 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))]
  exact isAcuteTriangle_acuteWitness

/-- The planar witness `acuteWitnessSet` has cardinality $3$. -/
theorem ncard_acuteWitnessSet : acuteWitnessSet.ncard = 3 := by
  have h01 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(2 : ℝ), 0] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h02 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 2] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h12 : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 : ℝ), 2] :=
    fin_two_ne_of_coord 0 (by norm_num)
  rw [acuteWitnessSet_def, Set.ncard_insert_of_notMem (by simp [h01, h02]),
    Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]

/-- The right-triangle triple $((0, 0), (1, 0), (0, 1))$ in $\mathbb{R}^2$ is not an acute
triangle. -/
theorem not_isAcuteTriangle_rightWitness :
    ¬ IsAcuteTriangle (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) (!₂[(0 : ℝ), 1]) := by
  simp only [isAcuteTriangle_iff, hasAcuteAngleAt_iff, inner_fin_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The planar right-triangle set `rightWitnessSet = {(0, 0), (1, 0), (0, 1)}` is not an acute
point set. -/
theorem not_isAcutePointSet_rightWitnessSet : ¬ IsAcutePointSet rightWitnessSet := by
  rw [rightWitnessSet_def,
    isAcutePointSet_triple_iff (fin_two_ne_of_coord 0 (by norm_num))
      (fin_two_ne_of_coord 1 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num))]
  exact not_isAcuteTriangle_rightWitness

/-- Nontriviality witnesses for `EuclideanSpace.IsAcutePointSet` on `EuclideanSpace ℝ (Fin 2)`:
there exist both an acute point set (of cardinality $3$) and a non-acute point set. -/
theorem exists_isAcutePointSet_and_not_isAcutePointSet :
    (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsAcutePointSet S ∧ S.ncard = 3) ∧
      (∃ S : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsAcutePointSet S) :=
  ⟨⟨acuteWitnessSet, isAcutePointSet_acuteWitnessSet, ncard_acuteWitnessSet⟩,
   ⟨rightWitnessSet, not_isAcutePointSet_rightWitnessSet⟩⟩

end Witnesses

end EuclideanSpace
