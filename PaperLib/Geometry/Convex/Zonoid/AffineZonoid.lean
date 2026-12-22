module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.Zonoid.Basic
public import PaperLib.Geometry.Convex.Zonotope

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Bundled Affine Segments, General Zonotopes, and Affine Zonoids

This module develops the convex-body theory of closed line segments, origin-anchored bundled
zonotopes, general affine zonotopes (finite Minkowski sums of line segments), and affine zonoids
(Hausdorff limits of sequences of general zonotopes) in real topological and normed vector spaces,
bridging to the origin-symmetric zonoid theory in `PaperLib.Geometry.Convex.Zonoid.Basic`:

- **Bundled segments and zonotopes** (`ConvexBody.segment`, `ConvexBody.zonotope`): algebraic,
  translation, dilation, negation, continuous-linear-map, and support-function calculus in real
  topological vector spaces, bridging `Convex.zonotope` with finite Minkowski sums of origin
  segments `∑ i ∈ s, segment 0 (v i)`.
- **Zonotope predicates** (`ConvexBody.IsZonotope`, `Convex.IsZonotope`): equivalence between
  set-level and body-level Minkowski sums of segments, characterization as translates
  `t +ᵥ zonotope Finset.univ a`, polytope property (`Convex.IsPolytope`), permanence under
  Minkowski sums, arbitrary real scalar multiplication, negation, translation, and continuous
  linear maps, central symmetry, and inclusion of `ConvexBody.originSegment` and
  `ConvexBody.symmZonotope`.
- **Affine zonoid predicates** (`ConvexBody.IsAffineZonoid`, `Convex.IsAffineZonoid`):
  equivalence with Hausdorff topological closure of zonotopes, closedness of the affine zonoid
  cone, inclusion of origin-symmetric zonoids (`ConvexBody.IsZonoid.isAffineZonoid`), Hausdorff
  continuity of continuous linear maps (`ConvexBody.continuous_map`, using
  `ConvexBody.dist_map_le`), permanence under Minkowski operations and continuous linear maps, and
  central symmetry in finite-dimensional real normed spaces.
- **Low-dimensional classification and separation witnesses**: every convex body in
  `EuclideanSpace ℝ (Fin 1)` is a segment and hence a zonotope (`ConvexBody.isZonotope_of_fin_one`);
  in `EuclideanSpace ℝ (Fin 2)`, the standard right triangle `ConvexBody.stdTriangleFinTwo` is a
  convex polytope that is neither an affine zonoid nor a zonotope, whereas the closed Euclidean
  unit disk `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))` is an affine zonoid
  (`ConvexBody.isAffineZonoid_unitBall_two`) that is neither a convex polytope nor a zonotope
  (`ConvexBody.not_isZonotope_unitBall_two`).

## Main declarations

- `ConvexBody.segment`, `ConvexBody.zonotope`: bundled line-segment and origin-anchored zonotope
  convex bodies, with `ConvexBody.supportFun_segment`, `ConvexBody.zonotope_eq_sum_segment`, and
  `ConvexBody.supportFun_zonotope`.
- `ConvexBody.IsZonotope`, `Convex.IsZonotope`, `ConvexBody.isZonotope_coe_iff`,
  `ConvexBody.isZonotope_iff_exists_vadd_zonotope`: zonotope predicates, carrier bridge, and
  translate-of-origin-zonotope decomposition.
- `ConvexBody.originSegment_eq_segment`, `ConvexBody.isZonotope_originSegment`,
  `ConvexBody.isZonotope_symmZonotope`, `ConvexBody.IsZonoid.isAffineZonoid`: bridges from
  origin-symmetric segments, centrally symmetric zonotopes, and origin-symmetric zonoids.
- `ConvexBody.IsZonotope.isPolytope`, `ConvexBody.IsZonotope.exists_center_symmetric`: polytope
  structure and central symmetry of zonotopes.
- `ConvexBody.IsAffineZonoid`, `Convex.IsAffineZonoid`,
  `ConvexBody.isAffineZonoid_iff_mem_closure`, `ConvexBody.isClosed_setOf_isAffineZonoid`: affine
  zonoid predicates and Hausdorff-closure characterization.
- `ConvexBody.continuous_map`, `ConvexBody.IsAffineZonoid.map`,
  `ConvexBody.IsAffineZonoid.exists_center_symmetric`: Hausdorff continuity of linear maps and
  finite-dimensional central symmetry of affine zonoids.
- `ConvexBody.isZonotope_of_fin_one`, `ConvexBody.stdTriangleFinTwo`,
  `ConvexBody.not_isAffineZonoid_stdTriangleFinTwo`, `ConvexBody.isAffineZonoid_unitBall_two`,
  `ConvexBody.not_isZonotope_unitBall_two`: one-dimensional characterization and planar separation
  witnesses.

## References

* Gennadiy Averkov, Ivan Soprunov, *An Algebraic-Combinatorial Proof of a Bézout-Type Inequality
  for Mixed Volumes of Three-Dimensional Zonoids*, arXiv:2409.18928 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped BigOperators Pointwise Topology RealInnerProductSpace

namespace Convex

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `S` of a real vector space `E` is a **zonotope** if it is a finite Minkowski sum of
closed line segments `∑ i : Fin m, segment ℝ (p i) (q i)`. -/
def IsZonotope (S : Set E) : Prop :=
  ∃ (m : ℕ) (p q : Fin m → E), S = ∑ i : Fin m, _root_.segment ℝ (p i) (q i)

/-- Definitional unfolding of `Convex.IsZonotope`. -/
theorem isZonotope_def (S : Set E) :
    IsZonotope S = ∃ (m : ℕ) (p q : Fin m → E), S = ∑ i : Fin m, _root_.segment ℝ (p i) (q i) :=
  (rfl)

/-- Characterization of `Convex.IsZonotope`. -/
@[simp, grind =]
theorem isZonotope_iff {S : Set E} :
    IsZonotope S ↔ ∃ (m : ℕ) (p q : Fin m → E), S = ∑ i : Fin m, _root_.segment ℝ (p i) (q i) :=
  Iff.rfl

end Module

end Convex

namespace ConvexBody

/-! ### Bundled segments and origin-anchored zonotopes -/

private lemma image_linearMap_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F) (p q : E) :
    g '' _root_.segment ℝ p q = _root_.segment ℝ (g p) (g q) := by
  rw [← convexHull_pair, ← convexHull_pair, g.image_convexHull, Set.image_pair]

section AddGroupHelpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private lemma vadd_eq_singleton_add (v : E) (K : ConvexBody E) : v +ᵥ K = singleton v + K := by
  ext x; rw [coe_vadd, coe_add, coe_singleton, Set.singleton_add]; rfl

private lemma singleton_add_singleton (u v : E) :
    singleton (u + v) = (singleton u + singleton v : ConvexBody E) := by
  ext x; simp [coe_singleton]

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (A : ι → ConvexBody E) :
    ((∑ i ∈ s, A i : ConvexBody E) : Set E) = ∑ i ∈ s, (A i : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih]

private lemma supportFun_finset_sum {ι : Type*} (s : Finset ι) (A : ι → ConvexBody E)
    (φ : StrongDual ℝ E) :
    (∑ i ∈ s, A i).supportFun φ = ∑ i ∈ s, (A i).supportFun φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, supportFun_add, ih]

private lemma finset_sum_vadd {ι : Type*} (s : Finset ι) (f : ι → E) (A : ι → ConvexBody E) :
    ∑ i ∈ s, (f i +ᵥ A i) = (∑ i ∈ s, f i) +ᵥ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
      vadd_eq_singleton_add, vadd_eq_singleton_add, vadd_eq_singleton_add,
      singleton_add_singleton, add_add_add_comm]

private lemma map_finset_sum {F ι : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] (f : E →L[ℝ] F) (s : Finset ι) (A : ι → ConvexBody E) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => ext y; simp [coe_map]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    ext y; rw [coe_map, coe_add, Set.image_add, ← coe_map, ← coe_map, ih, coe_add]

end AddGroupHelpers

section TVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The closed line segment $[p, q] = \{(1 - t) p + t q \mid t \in [0, 1]\}$ in a real topological
vector space `E`, bundled as a convex body. -/
def segment (p q : E) : ConvexBody E where
  carrier := _root_.segment ℝ p q
  convex' := convex_segment p q
  isCompact' := (Convex.isPolytope_segment p q).isCompact
  nonempty' := ⟨p, left_mem_segment ℝ p q⟩

/-- Definitional unfolding of `ConvexBody.segment`. -/
theorem segment_def (p q : E) :
    segment p q = ⟨_root_.segment ℝ p q, convex_segment p q,
      (Convex.isPolytope_segment p q).isCompact, ⟨p, left_mem_segment ℝ p q⟩⟩ := (rfl)

/-- The underlying set of `ConvexBody.segment p q` is `_root_.segment ℝ p q`. -/
@[simp, norm_cast, grind =]
theorem coe_segment (p q : E) : ((segment p q : ConvexBody E) : Set E) = _root_.segment ℝ p q :=
  (rfl)

/-- Membership in `ConvexBody.segment p q` coincides with membership in `_root_.segment ℝ p q`. -/
@[simp, grind =]
theorem mem_segment {p q x : E} : x ∈ segment p q ↔ x ∈ _root_.segment ℝ p q := Iff.rfl

/-- A degenerate segment `[p, p]` equals `ConvexBody.singleton p`. -/
@[simp]
theorem segment_self (p : E) : segment p p = singleton p := by ext x; simp [segment_same]

/-- Symmetry of bundled line segments: `[p, q] = [q, p]`. -/
theorem segment_comm (p q : E) : segment p q = segment q p :=
  ConvexBody.ext (segment_symm ℝ p q)

/-- Translation of a bundled line segment: `a +ᵥ [p, q] = [a + p, a + q]`. -/
theorem segment_vadd (a p q : E) : a +ᵥ segment p q = segment (a + p) (a + q) := by
  ext x; rw [coe_vadd, coe_segment, coe_segment]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, rfl⟩
    refine ⟨u, v, hu, hv, huv, ?_⟩
    dsimp only
    rw [vadd_eq_add, smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨u • p + v • q, ⟨u, v, hu, hv, huv, rfl⟩, ?_⟩
    dsimp only
    rw [vadd_eq_add, smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]

/-- Every bundled line segment `[p, q]` is the translate `p +ᵥ [0, q - p]` of an origin-anchored
segment. -/
theorem segment_eq_vadd_origin (p q : E) : segment p q = p +ᵥ segment 0 (q - p) := by
  rw [segment_vadd, add_zero, add_sub_cancel]

/-- Real scalar dilation of a bundled line segment: `c • [p, q] = [c • p, c • q]`. -/
theorem segment_smul (c : ℝ) (p q : E) : c • segment p q = segment (c • p) (c • q) := by
  apply ConvexBody.ext
  rw [coe_smul, coe_segment, coe_segment, ← Set.image_smul]
  exact image_linearMap_segment (LinearMap.lsmul ℝ E c) p q

/-- Central negation of a bundled line segment: `-[p, q] = [-p, -q]`. -/
theorem segment_neg (p q : E) : -segment p q = segment (-p) (-q) := by
  rw [neg_eq_neg_one_smul, segment_smul, neg_one_smul, neg_one_smul]

/-- Image of a bundled line segment under a continuous linear map `f : E →L[ℝ] F`. -/
@[simp, grind =]
theorem map_segment {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (f : E →L[ℝ] F) (p q : E) :
    (segment p q).map f = segment (f p) (f q) := by
  apply ConvexBody.ext
  rw [coe_map, coe_segment, coe_segment]
  exact image_linearMap_segment f.toLinearMap p q

/-- Support function of a bundled line segment:
$h_{[p, q]}(\varphi) = \max\{\varphi(p), \varphi(q)\}$. -/
@[simp, grind =]
theorem supportFun_segment (p q : E) (φ : StrongDual ℝ E) :
    (segment p q).supportFun φ = max (φ p) (φ q) := by
  refine le_antisymm ((segment p q).supportFun_le_iff.mpr ?_)
    (max_le ((segment p q).apply_le_supportFun φ (left_mem_segment ℝ p q))
      ((segment p q).apply_le_supportFun φ (right_mem_segment ℝ p q)))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  calc φ (a • p + b • q) = a * φ p + b * φ q := by simp
    _ ≤ a * max (φ p) (φ q) + b * max (φ p) (φ q) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max (φ p) (φ q) := by linear_combination max (φ p) (φ q) * hab

/-- The origin-anchored **zonotope** `zonotope s v = {∑ i ∈ s, c i • v i | ∀ i ∈ s, 0 ≤ c i ≤ 1}`
generated by `v : ι → E` over a finite index set `s`, bundled as a convex body. -/
def zonotope {ι : Type*} (s : Finset ι) (v : ι → E) : ConvexBody E where
  carrier := Convex.zonotope s v
  convex' := Convex.convex_zonotope s v
  isCompact' := (Convex.isPolytope_zonotope s v).isCompact
  nonempty' := ⟨0, Convex.zero_mem_zonotope s v⟩

/-- Definitional unfolding of `ConvexBody.zonotope`. -/
theorem zonotope_def {ι : Type*} (s : Finset ι) (v : ι → E) :
    zonotope s v = ⟨Convex.zonotope s v, Convex.convex_zonotope s v,
      (Convex.isPolytope_zonotope s v).isCompact, ⟨0, Convex.zero_mem_zonotope s v⟩⟩ := (rfl)

/-- The underlying set of `ConvexBody.zonotope s v` is `Convex.zonotope s v`. -/
@[simp, norm_cast, grind =]
theorem coe_zonotope {ι : Type*} (s : Finset ι) (v : ι → E) :
    ((zonotope s v : ConvexBody E) : Set E) = Convex.zonotope s v := (rfl)

/-- Membership in `ConvexBody.zonotope s v` coincides with membership in `Convex.zonotope s v`. -/
@[simp, grind =]
theorem mem_zonotope {ι : Type*} {s : Finset ι} {v : ι → E} {x : E} :
    x ∈ zonotope s v ↔ x ∈ Convex.zonotope s v := Iff.rfl

/-- The bundled zonotope over the empty index set is `0 : ConvexBody E`. -/
@[simp]
theorem zonotope_empty {ι : Type*} (v : ι → E) : zonotope (∅ : Finset ι) v = 0 :=
  ConvexBody.ext (Convex.zonotope_empty v)

/-- The bundled zonotope over a singleton `{i}` is `segment 0 (v i)`. -/
theorem zonotope_singleton {ι : Type*} (i : ι) (v : ι → E) :
    zonotope {i} v = segment 0 (v i) :=
  ConvexBody.ext (Convex.zonotope_singleton i v)

/-- Minkowski-sum decomposition of a bundled zonotope over a disjoint union of index sets. -/
theorem zonotope_union {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} {v : ι → E}
    (h : Disjoint s₁ s₂) : zonotope (s₁ ∪ s₂) v = zonotope s₁ v + zonotope s₂ v :=
  ConvexBody.ext (Convex.zonotope_union h)

/-- Every bundled zonotope `zonotope s v` equals the finite Minkowski sum
`∑ i ∈ s, segment 0 (v i)`. -/
theorem zonotope_eq_sum_segment {ι : Type*} (s : Finset ι) (v : ι → E) :
    zonotope s v = ∑ i ∈ s, segment 0 (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [← Finset.singleton_union, zonotope_union (Finset.disjoint_singleton_left.mpr ha),
      zonotope_singleton, Finset.singleton_union, Finset.sum_insert ha, ih]

/-- Real scalar dilation of a bundled zonotope: `c • zonotope s v = zonotope s (c • v)`. -/
theorem zonotope_smul {ι : Type*} (c : ℝ) (s : Finset ι) (v : ι → E) :
    c • zonotope s v = zonotope s (c • v) := by
  rw [zonotope_eq_sum_segment, zonotope_eq_sum_segment, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [segment_smul, smul_zero, Pi.smul_apply]

/-- Image of a bundled zonotope under a continuous linear map `f : E →L[ℝ] F`. -/
@[simp, grind =]
theorem map_zonotope {F ι : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (f : E →L[ℝ] F) (s : Finset ι) (v : ι → E) :
    (zonotope s v).map f = zonotope s (f ∘ v) := by
  apply ConvexBody.ext
  rw [coe_map, coe_zonotope, coe_zonotope]
  exact Convex.image_linearMap_zonotope f.toLinearMap s v

/-- Support function of an origin-anchored zonotope:
$h_{Z(s, v)}(\varphi) = \sum_{i \in s} \max\{0, \varphi(v_i)\}$. -/
@[simp, grind =]
theorem supportFun_zonotope {ι : Type*} (s : Finset ι) (v : ι → E) (φ : StrongDual ℝ E) :
    (zonotope s v).supportFun φ = ∑ i ∈ s, max 0 (φ (v i)) := by
  rw [zonotope_eq_sum_segment, supportFun_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [supportFun_segment, map_zero]

/-- Nonnegative homogeneity of the support function of a scaled generator family: for $c \ge 0$,
$h_{Z(s, c v)}(\varphi) = c \, h_{Z(s, v)}(\varphi)$. -/
theorem supportFun_zonotope_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (s : Finset ι)
    (v : ι → E) (φ : StrongDual ℝ E) :
    (zonotope s (c • v)).supportFun φ = c * (zonotope s v).supportFun φ := by
  rw [← zonotope_smul, supportFun_smul_eq_mul_of_nonneg hc]

/-! ### Convex-body zonotope predicate -/

/-- A convex body `K : ConvexBody E` is a **zonotope** if it is a finite Minkowski sum of bundled
line segments `∑ i : Fin m, segment (p i) (q i)`. -/
def IsZonotope (K : ConvexBody E) : Prop :=
  ∃ (m : ℕ) (p q : Fin m → E), K = ∑ i : Fin m, segment (p i) (q i)

/-- Definitional unfolding of `ConvexBody.IsZonotope`. -/
theorem isZonotope_def (K : ConvexBody E) :
    K.IsZonotope = ∃ (m : ℕ) (p q : Fin m → E), K = ∑ i : Fin m, segment (p i) (q i) := (rfl)

/-- Characterization of `ConvexBody.IsZonotope`. -/
@[simp, grind =]
theorem isZonotope_iff {K : ConvexBody E} :
    K.IsZonotope ↔ ∃ (m : ℕ) (p q : Fin m → E), K = ∑ i : Fin m, segment (p i) (q i) := Iff.rfl

/-- Carrier bridge between `Convex.IsZonotope` and `ConvexBody.IsZonotope`. -/
theorem isZonotope_coe_iff {K : ConvexBody E} : Convex.IsZonotope (K : Set E) ↔ K.IsZonotope := by
  rw [Convex.isZonotope_iff, isZonotope_iff]
  refine exists_congr fun m ↦ exists_congr fun p ↦ exists_congr fun q ↦ ?_
  conv_rhs => rw [← SetLike.coe_set_eq, coe_finset_sum]
  rfl

/-- A convex body `K` is a zonotope if and only if `K = t +ᵥ zonotope Finset.univ a` for some
translation vector `t : E` and finite generator family `a : Fin m → E`. -/
theorem isZonotope_iff_exists_vadd_zonotope {K : ConvexBody E} :
    K.IsZonotope ↔ ∃ (t : E) (m : ℕ) (a : Fin m → E), K = t +ᵥ zonotope Finset.univ a := by
  rw [isZonotope_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, p, q, rfl⟩
    refine ⟨∑ i : Fin m, p i, m, fun i ↦ q i - p i, ?_⟩
    rw [zonotope_eq_sum_segment, ← finset_sum_vadd]
    exact Finset.sum_congr rfl fun i _ ↦ segment_eq_vadd_origin (p i) (q i)
  · rintro ⟨t, m, a, rfl⟩
    refine ⟨m + 1, Fin.cons t 0, Fin.cons t a, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, segment_self, ← zonotope_eq_sum_segment,
      vadd_eq_singleton_add]

/-- The zero convex body `0 : ConvexBody E` is a zonotope. -/
theorem isZonotope_zero : (0 : ConvexBody E).IsZonotope := ⟨0, Fin.elim0, Fin.elim0, by simp⟩

/-- Every singleton convex body `ConvexBody.singleton v` is a zonotope. -/
theorem isZonotope_singleton (v : E) : (singleton v).IsZonotope :=
  ⟨1, fun _ ↦ v, fun _ ↦ v, by simp⟩

/-- Every bundled line segment `ConvexBody.segment p q` is a zonotope. -/
theorem isZonotope_segment (p q : E) : (segment p q).IsZonotope :=
  ⟨1, fun _ ↦ p, fun _ ↦ q, by simp⟩

/-- Every bundled origin-anchored zonotope `ConvexBody.zonotope s v` is a zonotope. -/
theorem isZonotope_zonotope {ι : Type*} (s : Finset ι) (v : ι → E) :
    (zonotope s v).IsZonotope := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, 0, fun i ↦ v (e i), ?_⟩
  rw [zonotope_eq_sum_segment, ← Finset.sum_coe_sort s (fun x ↦ segment 0 (v x))]
  exact (Equiv.sum_comp e fun x : s ↦ segment 0 (v x.val)).symm

/-- Every zonotope convex body is a convex polytope (`Convex.IsPolytope`). -/
theorem IsZonotope.isPolytope {K : ConvexBody E} (hK : K.IsZonotope) :
    Convex.IsPolytope (K : Set E) := by
  obtain ⟨t, m, a, rfl⟩ := isZonotope_iff_exists_vadd_zonotope.mp hK
  rw [coe_vadd, coe_zonotope]
  have htr : t +ᵥ Convex.zonotope Finset.univ a =
      (fun x ↦ x + t) '' Convex.zonotope Finset.univ a := by
    ext x; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm t]
  rw [htr]
  exact (Convex.isPolytope_zonotope Finset.univ a).translate t

/-- The Minkowski sum of two zonotopes is a zonotope. -/
theorem IsZonotope.add {K L : ConvexBody E} (hK : K.IsZonotope) (hL : L.IsZonotope) :
    (K + L).IsZonotope := by
  obtain ⟨m₁, p₁, q₁, rfl⟩ := hK; obtain ⟨m₂, p₂, q₂, rfl⟩ := hL
  refine ⟨m₁ + m₂, Fin.append p₁ p₂, Fin.append q₁ q₂, ?_⟩
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

/-- Any finite Minkowski sum of zonotopes is a zonotope. -/
theorem IsZonotope.finset_sum {ι : Type*} {s : Finset ι} {K : ι → ConvexBody E}
    (hK : ∀ i ∈ s, (K i).IsZonotope) : (∑ i ∈ s, K i).IsZonotope := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isZonotope_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Any real scalar multiple `c • K` of a zonotope `K` is a zonotope. -/
theorem IsZonotope.smul {K : ConvexBody E} (hK : K.IsZonotope) (c : ℝ) : (c • K).IsZonotope := by
  obtain ⟨m, p, q, rfl⟩ := hK
  refine ⟨m, fun i ↦ c • p i, fun i ↦ c • q i, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ segment_smul c (p i) (q i)

/-- The central negation `-K` of a zonotope `K` is a zonotope. -/
theorem IsZonotope.neg {K : ConvexBody E} (hK : K.IsZonotope) : (-K).IsZonotope :=
  neg_eq_neg_one_smul K ▸ hK.smul (-1)

/-- Any translate `v +ᵥ K` of a zonotope `K` is a zonotope. -/
theorem IsZonotope.vadd {K : ConvexBody E} (hK : K.IsZonotope) (v : E) : (v +ᵥ K).IsZonotope :=
  vadd_eq_singleton_add v K ▸ (isZonotope_singleton v).add hK

/-- The image `K.map f` of a zonotope `K` under a continuous linear map `f : E →L[ℝ] F` is a
zonotope. -/
theorem IsZonotope.map {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {K : ConvexBody E} (hK : K.IsZonotope)
    (f : E →L[ℝ] F) : (K.map f).IsZonotope := by
  obtain ⟨m, p, q, rfl⟩ := hK
  refine ⟨m, fun i ↦ f (p i), fun i ↦ f (q i), ?_⟩
  rw [map_finset_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_segment f (p i) (q i)

/-- Every zonotope is centrally symmetric: there exists `c : E` such that
`c - x ∈ K ↔ x ∈ K` for all `x : E`. -/
theorem IsZonotope.exists_center_symmetric {K : ConvexBody E} (hK : K.IsZonotope) :
    ∃ c : E, ∀ x : E, c - x ∈ K ↔ x ∈ K := by
  obtain ⟨t, m, a, rfl⟩ := isZonotope_iff_exists_vadd_zonotope.mp hK
  refine ⟨t + (t + ∑ i : Fin m, a i), fun x ↦ ?_⟩
  rw [mem_vadd, mem_vadd, mem_zonotope, mem_zonotope,
    show -t + (t + (t + ∑ i : Fin m, a i) - x) = (∑ i : Fin m, a i) - (-t + x) by abel,
    Convex.sub_mem_zonotope_iff]

end TVS

/-! ### Affine zonoid predicate, Hausdorff continuity of `map`, and central symmetry -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every origin-symmetric segment `ConvexBody.originSegment v` coincides with
`ConvexBody.segment (-v) v`. -/
theorem originSegment_eq_segment (v : E) : originSegment v = segment (-v) v :=
  ConvexBody.ext (coe_originSegment v)

/-- Every origin-symmetric segment `ConvexBody.originSegment v` is a zonotope. -/
theorem isZonotope_originSegment (v : E) : (originSegment v).IsZonotope :=
  originSegment_eq_segment v ▸ isZonotope_segment (-v) v

/-- Every centrally symmetric zonotope `ConvexBody.symmZonotope s v` is a zonotope. -/
theorem isZonotope_symmZonotope {ι : Type*} (s : Finset ι) (v : ι → E) :
    (symmZonotope s v).IsZonotope := by
  rw [symmZonotope_def]
  exact IsZonotope.finset_sum fun i _ ↦ isZonotope_originSegment (v i)

/-- A convex body `K : ConvexBody E` in a real normed space is an **affine zonoid** if it is the
Hausdorff limit of a sequence of zonotopes in `ConvexBody E`. -/
def IsAffineZonoid (K : ConvexBody E) : Prop :=
  ∃ Z : ℕ → ConvexBody E, (∀ k, (Z k).IsZonotope) ∧ Tendsto Z atTop (𝓝 K)

/-- Definitional unfolding of `ConvexBody.IsAffineZonoid`. -/
theorem isAffineZonoid_def (K : ConvexBody E) :
    K.IsAffineZonoid =
      ∃ Z : ℕ → ConvexBody E, (∀ k, (Z k).IsZonotope) ∧ Tendsto Z atTop (𝓝 K) := (rfl)

/-- Characterization of `ConvexBody.IsAffineZonoid`. -/
@[simp, grind =]
theorem isAffineZonoid_iff {K : ConvexBody E} :
    K.IsAffineZonoid ↔
      ∃ Z : ℕ → ConvexBody E, (∀ k, (Z k).IsZonotope) ∧ Tendsto Z atTop (𝓝 K) := Iff.rfl

/-- `K` is an affine zonoid if and only if `K` belongs to the Hausdorff topological closure of the
set of zonotopes in `ConvexBody E`. -/
theorem isAffineZonoid_iff_mem_closure {K : ConvexBody E} :
    K.IsAffineZonoid ↔ K ∈ closure {Z : ConvexBody E | Z.IsZonotope} :=
  (mem_closure_iff_seq_limit (s := {Z : ConvexBody E | Z.IsZonotope}) (a := K)).symm

/-- The set of affine zonoids in `ConvexBody E` is closed in the Hausdorff metric topology. -/
theorem isClosed_setOf_isAffineZonoid : IsClosed {K : ConvexBody E | K.IsAffineZonoid} := by
  rw [show {K : ConvexBody E | K.IsAffineZonoid} = closure {Z : ConvexBody E | Z.IsZonotope} from
    Set.ext fun _ ↦ isAffineZonoid_iff_mem_closure]
  exact isClosed_closure

/-- Every zonotope in a real normed space is an affine zonoid. -/
theorem IsZonotope.isAffineZonoid {K : ConvexBody E} (hK : K.IsZonotope) : K.IsAffineZonoid :=
  ⟨fun _ ↦ K, fun _ ↦ hK, tendsto_const_nhds⟩

/-- Every origin-symmetric zonoid `ConvexBody.IsZonoid` is an affine zonoid. -/
theorem IsZonoid.isAffineZonoid {K : ConvexBody E} (hK : K.IsZonoid) : K.IsAffineZonoid := by
  obtain ⟨Z, hZ, hlim⟩ := mem_closure_iff_seq_limit.mp (isZonoid_iff.mp hK)
  refine ⟨Z, fun k ↦ ?_, hlim⟩
  obtain ⟨N, v, hZk⟩ := hZ k
  exact hZk ▸ isZonotope_symmZonotope Finset.univ v

/-- The zero convex body `0 : ConvexBody E` is an affine zonoid. -/
theorem isAffineZonoid_zero : (0 : ConvexBody E).IsAffineZonoid :=
  isZonotope_zero.isAffineZonoid

/-- Every singleton convex body `ConvexBody.singleton v` is an affine zonoid. -/
theorem isAffineZonoid_singleton (v : E) : (singleton v).IsAffineZonoid :=
  (isZonotope_singleton v).isAffineZonoid

/-- Every bundled line segment `ConvexBody.segment p q` is an affine zonoid. -/
theorem isAffineZonoid_segment (p q : E) : (segment p q).IsAffineZonoid :=
  (isZonotope_segment p q).isAffineZonoid

/-- Every bundled origin-anchored zonotope `ConvexBody.zonotope s v` is an affine zonoid. -/
theorem isAffineZonoid_zonotope {ι : Type*} (s : Finset ι) (v : ι → E) :
    (zonotope s v).IsAffineZonoid :=
  (isZonotope_zonotope s v).isAffineZonoid

/-- The Minkowski sum of two affine zonoids is an affine zonoid. -/
theorem IsAffineZonoid.add {K L : ConvexBody E} (hK : K.IsAffineZonoid) (hL : L.IsAffineZonoid) :
    (K + L).IsAffineZonoid := by
  obtain ⟨Z₁, hZ₁, hlim₁⟩ := hK; obtain ⟨Z₂, hZ₂, hlim₂⟩ := hL
  exact ⟨fun k ↦ Z₁ k + Z₂ k, fun k ↦ (hZ₁ k).add (hZ₂ k), hlim₁.add hlim₂⟩

/-- Any finite Minkowski sum of affine zonoids is an affine zonoid. -/
theorem IsAffineZonoid.finset_sum {ι : Type*} {s : Finset ι} {K : ι → ConvexBody E}
    (hK : ∀ i ∈ s, (K i).IsAffineZonoid) : (∑ i ∈ s, K i).IsAffineZonoid := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isAffineZonoid_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Any real scalar multiple `c • K` of an affine zonoid `K` is an affine zonoid. -/
theorem IsAffineZonoid.smul {K : ConvexBody E} (hK : K.IsAffineZonoid) (c : ℝ) :
    (c • K).IsAffineZonoid := by
  obtain ⟨Z, hZ, hlim⟩ := hK
  exact ⟨fun k ↦ c • Z k, fun k ↦ (hZ k).smul c, hlim.const_smul c⟩

/-- The central negation `-K` of an affine zonoid `K` is an affine zonoid. -/
theorem IsAffineZonoid.neg {K : ConvexBody E} (hK : K.IsAffineZonoid) : (-K).IsAffineZonoid :=
  neg_eq_neg_one_smul K ▸ hK.smul (-1)

/-- Any translate `v +ᵥ K` of an affine zonoid `K` is an affine zonoid. -/
theorem IsAffineZonoid.vadd {K : ConvexBody E} (hK : K.IsAffineZonoid) (v : E) :
    (v +ᵥ K).IsAffineZonoid :=
  vadd_eq_singleton_add v K ▸ (isAffineZonoid_singleton v).add hK

/-- Pushing convex bodies forward along a continuous linear map `f : E →L[ℝ] F` is continuous with
respect to the Hausdorff metric. -/
theorem continuous_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    Continuous (ConvexBody.map f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨‖f‖, norm_nonneg f⟩) fun K L ↦ dist_map_le f K L).continuous

/-- The image `K.map f` of an affine zonoid `K` under a continuous linear map `f : E →L[ℝ] F` is
an affine zonoid. -/
theorem IsAffineZonoid.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexBody E}
    (hK : K.IsAffineZonoid) (f : E →L[ℝ] F) : (K.map f).IsAffineZonoid := by
  obtain ⟨Z, hZ, hlim⟩ := hK
  exact ⟨fun k ↦ (Z k).map f, fun k ↦ (hZ k).map f, ((continuous_map f).tendsto K).comp hlim⟩

private lemma center_symmetric_iff_singleton_add_neg_eq (v : E) (A : ConvexBody E) :
    (∀ x : E, v - x ∈ A ↔ x ∈ A) ↔ singleton v + (-A) = A := by
  rw [← vadd_eq_singleton_add, ← SetLike.coe_set_eq, Set.ext_iff]
  exact forall_congr' fun x ↦ by
    simp only [coe_vadd, coe_neg, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg,
      SetLike.mem_coe, show -(-v + x) = v - x by abel]

/-- In a finite-dimensional real normed space `E`, every affine zonoid `K : ConvexBody E` is
centrally symmetric: there exists `c : E` such that `c - x ∈ K ↔ x ∈ K` for all `x : E`. -/
theorem IsAffineZonoid.exists_center_symmetric [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : K.IsAffineZonoid) : ∃ c : E, ∀ x : E, c - x ∈ K ↔ x ∈ K := by
  obtain ⟨Z, hZ, hlim⟩ := hK
  choose c hc using fun k ↦ (hZ k).exists_center_symmetric
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := dist K 0 + 1 + ∑ j ∈ Finset.range N, dist (Z j) 0
  have hdist_le : ∀ k : ℕ, dist (Z k) 0 ≤ M := fun k ↦ by
    by_cases hk : k < N
    · linarith [Finset.single_le_sum (fun j _ ↦ @dist_nonneg _ _ (Z j) 0)
        (Finset.mem_range.mpr hk), @dist_nonneg _ _ K 0]
    · linarith [hN k (le_of_not_gt hk), dist_triangle (Z k) K 0,
        Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) ↦ @dist_nonneg _ _ (Z j) 0]
  have hnorm_mem : ∀ (k : ℕ) {y : E}, y ∈ Z k → ‖y‖ ≤ M := fun k {y} hy ↦ by
    have hinf := Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_ne_top (L := 0))
    have hy0 : Metric.infDist y ((0 : ConvexBody E) : Set E) = ‖y‖ := by
      change Metric.infDist y ({(0 : E)} : Set E) = ‖y‖
      rw [Metric.infDist_singleton, dist_zero_right]
    rw [hausdorffDist_coe, hy0] at hinf
    exact hinf.trans (hdist_le k)
  have hc_ball : ∀ k : ℕ, c k ∈ Metric.closedBall (0 : E) (2 * M) := fun k ↦ by
    obtain ⟨xk, hxk⟩ := (Z k).nonempty
    rw [mem_closedBall_zero_iff, show c k = (c k - xk) + xk by abel]
    linarith [norm_add_le (c k - xk) xk, hnorm_mem k ((hc k xk).mpr hxk), hnorm_mem k hxk]
  obtain ⟨c₀, _, σ, hσ, hc_lim⟩ :=
    (isCompact_closedBall (0 : E) (2 * M)).tendsto_subseq hc_ball
  have hZσ : Tendsto (fun k ↦ Z (σ k)) atTop (𝓝 K) := hlim.comp hσ.tendsto_atTop
  have hnegZσ : Tendsto (fun k ↦ -(Z (σ k))) atTop (𝓝 (-K)) := by
    simp_rw [neg_eq_neg_one_smul]; exact hZσ.const_smul (-1)
  have hlhs : Tendsto (fun k ↦ singleton (c (σ k)) + -(Z (σ k))) atTop (𝓝 (singleton c₀ + -K)) :=
    ((isometry_singleton.continuous.tendsto c₀).comp hc_lim).add hnegZσ
  rw [show (fun k ↦ singleton (c (σ k)) + -(Z (σ k))) = fun k ↦ Z (σ k) from
    funext fun k ↦ (center_symmetric_iff_singleton_add_neg_eq _ _).mp (hc (σ k))] at hlhs
  exact ⟨c₀, (center_symmetric_iff_singleton_add_neg_eq c₀ K).mpr (tendsto_nhds_unique hlhs hZσ)⟩

end Normed

end ConvexBody

namespace Convex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S` of a real normed space `E` is an **affine zonoid** if it is the underlying set of
an affine zonoid convex body `K : ConvexBody E`. -/
def IsAffineZonoid (S : Set E) : Prop :=
  ∃ K : ConvexBody E, (K : Set E) = S ∧ K.IsAffineZonoid

/-- Definitional unfolding of `Convex.IsAffineZonoid`. -/
theorem isAffineZonoid_def (S : Set E) :
    IsAffineZonoid S = ∃ K : ConvexBody E, (K : Set E) = S ∧ K.IsAffineZonoid :=
  (rfl)

/-- Characterization of `Convex.IsAffineZonoid`. -/
@[simp, grind =]
theorem isAffineZonoid_iff {S : Set E} :
    IsAffineZonoid S ↔ ∃ K : ConvexBody E, (K : Set E) = S ∧ K.IsAffineZonoid :=
  Iff.rfl

end Normed

end Convex

namespace ConvexBody

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Carrier bridge between `Convex.IsAffineZonoid` and `ConvexBody.IsAffineZonoid`. -/
@[grind =]
theorem isAffineZonoid_coe_iff {K : ConvexBody E} :
    Convex.IsAffineZonoid (K : Set E) ↔ K.IsAffineZonoid := by
  rw [Convex.isAffineZonoid_iff]
  exact ⟨fun ⟨L, hL, hZ⟩ ↦ SetLike.coe_set_eq.mp hL ▸ hZ, fun hK ↦ ⟨K, rfl, hK⟩⟩

end NormedBridge

/-! ### One-dimensional characterization and planar separation witnesses -/

section DimensionOne

/-- Every convex body in one-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)` equals a single
bundled line segment. -/
theorem exists_eq_segment_of_fin_one (K : ConvexBody (EuclideanSpace ℝ (Fin 1))) :
    ∃ p q : EuclideanSpace ℝ (Fin 1), K = segment p q := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let S : Set ℝ := e '' (K : Set (EuclideanSpace ℝ (Fin 1)))
  have hS_ne : S.Nonempty := K.nonempty.image e
  have hS_cpt : IsCompact S := K.isCompact.image e.continuous
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have hab : a ≤ b := csInf_le hS_cpt.bddBelow (hS_cpt.sSup_mem hS_ne)
  have hS_eq : S = _root_.segment ℝ a b := by
    refine Subset.antisymm (fun y hy ↦ ?_) ((K.convex.linear_image e.toLinearMap).segment_subset
      (hS_cpt.sInf_mem hS_ne) (hS_cpt.sSup_mem hS_ne))
    rw [segment_eq_Icc hab]; exact ⟨csInf_le hS_cpt.bddBelow hy, le_csSup hS_cpt.bddAbove hy⟩
  refine ⟨e.symm a, e.symm b, ConvexBody.ext ?_⟩
  have himg : e.symm '' S = (K : Set (EuclideanSpace ℝ (Fin 1))) := by ext x; simp [S]
  have hseg := image_linearMap_segment e.symm.toLinearMap a b
  rw [coe_segment]
  exact himg.symm.trans (hS_eq ▸ hseg)

/-- Every convex body in `EuclideanSpace ℝ (Fin 1)` is a zonotope. -/
theorem isZonotope_of_fin_one (K : ConvexBody (EuclideanSpace ℝ (Fin 1))) : K.IsZonotope := by
  obtain ⟨p, q, rfl⟩ := exists_eq_segment_of_fin_one K; exact isZonotope_segment p q

/-- Every convex body in `EuclideanSpace ℝ (Fin 1)` is an affine zonoid. -/
theorem isAffineZonoid_of_fin_one (K : ConvexBody (EuclideanSpace ℝ (Fin 1))) : K.IsAffineZonoid :=
  (isZonotope_of_fin_one K).isAffineZonoid

end DimensionOne

section PlanarTriangleWitness

/-- The standard right triangle $\mathrm{conv}\{0, e_0, e_1\}$ in `EuclideanSpace ℝ (Fin 2)`,
bundled as a convex body. -/
noncomputable def stdTriangleFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))
  convex' := convex_convexHull ℝ _
  isCompact' := (((finite_singleton _).insert _).insert _).isCompact_convexHull ℝ
  nonempty' := (insert_nonempty _ _).convexHull

/-- Definitional unfolding of `ConvexBody.stdTriangleFinTwo`. -/
theorem stdTriangleFinTwo_def :
    stdTriangleFinTwo = ⟨convexHull ℝ ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))),
      convex_convexHull ℝ _, (((finite_singleton _).insert _).insert _).isCompact_convexHull ℝ,
      (insert_nonempty _ _).convexHull⟩ := (rfl)

/-- Underlying set of `ConvexBody.stdTriangleFinTwo`. -/
@[simp, grind =]
theorem coe_stdTriangleFinTwo :
    (stdTriangleFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ
      ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := (rfl)

/-- Membership characterization for `ConvexBody.stdTriangleFinTwo`. -/
@[simp, grind =]
theorem mem_stdTriangleFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdTriangleFinTwo ↔ x ∈ convexHull ℝ ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- The standard right triangle `ConvexBody.stdTriangleFinTwo` is a convex polytope. -/
theorem isPolytope_stdTriangleFinTwo :
    Convex.IsPolytope (stdTriangleFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ⟨{0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}, by simp⟩

private lemma coord_bounds_of_mem_stdTriangleFinTwo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangleFinTwo) : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}
  have hT_conv : Convex ℝ T := by
    rintro y ⟨hy0, hy1, hys⟩ z ⟨hz0, hz1, hzs⟩ a b ha hb hab
    simp only [T, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by positivity, by nlinarith⟩
  have hverts : ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T := by
    rintro y (rfl | rfl | hy); · simp [T]
    · simp [T]
    · rw [Set.mem_singleton_iff.mp hy]; simp [T]
  exact convexHull_min hverts hT_conv hx

/-- The standard right triangle `ConvexBody.stdTriangleFinTwo` in `EuclideanSpace ℝ (Fin 2)` is
not an affine zonoid. -/
theorem not_isAffineZonoid_stdTriangleFinTwo : ¬ stdTriangleFinTwo.IsAffineZonoid := by
  intro hZ
  obtain ⟨c, hc⟩ := hZ.exists_center_symmetric
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdTriangleFinTwo :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ stdTriangleFinTwo :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ stdTriangleFinTwo :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hb_c := coord_bounds_of_mem_stdTriangleFinTwo (by simpa using (hc 0).mpr h0)
  have hb_e0 := coord_bounds_of_mem_stdTriangleFinTwo ((hc _).mpr he0)
  have hb_e1 := coord_bounds_of_mem_stdTriangleFinTwo ((hc _).mpr he1)
  simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte] at hb_e0 hb_e1
  linarith [hb_c.2.2, hb_e0.1, hb_e1.2.1]

/-- The standard right triangle `ConvexBody.stdTriangleFinTwo` in `EuclideanSpace ℝ (Fin 2)` is not
a zonotope. -/
theorem not_isZonotope_stdTriangleFinTwo : ¬ stdTriangleFinTwo.IsZonotope :=
  fun h ↦ not_isAffineZonoid_stdTriangleFinTwo h.isAffineZonoid

end PlanarTriangleWitness

section PlanarUnitDiskWitness

private noncomputable def diskAngle (N k : ℕ) : ℝ := (k : ℝ) * Real.pi / (N : ℝ)

private noncomputable def diskUnitDir (N : ℕ) (k : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (diskAngle N k.val), Real.sin
      (diskAngle N k.val)]

private noncomputable def diskGen (N : ℕ) (k : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  (Real.pi / (2 * (N : ℝ))) • diskUnitDir N k

private noncomputable def diskApproxZonotope (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ∑ k : Fin (n + 1), segment (-diskGen (n + 1) k) (diskGen (n + 1) k)

private lemma exists_polar_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ, v 0 = ‖v‖ * Real.cos α ∧ v 1 = ‖v‖ * Real.sin α := by
  by_cases hv : ‖v‖ = 0
  · exact ⟨0, by simp [norm_eq_zero.mp hv]⟩
  · have hr_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1; simpa [pow_two] using h1
    have hdiv_sq : (v 0 / ‖v‖) ^ 2 + (v 1 / ‖v‖) ^ 2 = 1 := by field_simp [hr_pos.ne']; exact hsq
    have hv0_bounds : -1 ≤ v 0 / ‖v‖ ∧ v 0 / ‖v‖ ≤ 1 :=
      abs_le_of_sq_le_sq' (by linarith [sq_nonneg (v 1 / ‖v‖)]) zero_le_one
    let α₀ : ℝ := Real.arccos (v 0 / ‖v‖)
    have hcos₀ : Real.cos α₀ = v 0 / ‖v‖ := Real.cos_arccos hv0_bounds.1 hv0_bounds.2
    have hsin₀ : Real.sin α₀ = |v 1| / ‖v‖ := by
      rw [Real.sin_arccos, show 1 - (v 0 / ‖v‖) ^ 2 = (v 1 / ‖v‖) ^ 2 by linarith,
        Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    by_cases hv1 : 0 ≤ v 1
    · exact ⟨α₀, by rw [hcos₀, mul_div_cancel₀ _ hr_pos.ne'],
        by rw [hsin₀, abs_of_nonneg hv1, mul_div_cancel₀ _ hr_pos.ne']⟩
    · push Not at hv1
      exact ⟨-α₀, by rw [Real.cos_neg, hcos₀, mul_div_cancel₀ _ hr_pos.ne'],
        by rw [Real.sin_neg, hsin₀, abs_of_neg hv1, neg_div, neg_neg, mul_div_cancel₀ _ hr_pos.ne']⟩

private lemma integral_abs_cos_sub_eq_two (α : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, |Real.cos (t - α)|) = 2 := by
  let p : ℝ → ℝ := fun t ↦ |Real.cos t|
  have hp_per : Function.Periodic p Real.pi := fun t ↦ by simp [p, Real.cos_add_pi]
  have hint : ∀ a b : ℝ, IntervalIntegrable p MeasureTheory.volume a b :=
    fun a b ↦ (continuous_abs.comp Real.continuous_cos).intervalIntegrable a b
  rw [intervalIntegral.integral_comp_sub_right p α, show (0 : ℝ) - α = -α by ring,
    show Real.pi - α = -α + Real.pi by ring, hp_per.intervalIntegral_add_eq (-α) 0, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
      (hint (Real.pi / 2) Real.pi)]
  have h1 : (∫ t in (0 : ℝ)..(Real.pi / 2), p t) = 1 := by
    have heq : EqOn p Real.cos (uIcc 0 (Real.pi / 2)) := fun t ht ↦ by
      rw [uIcc_of_le (by positivity)] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h2 : (∫ t in (Real.pi / 2)..Real.pi, p t) = 1 := by
    have heq : EqOn p (fun t ↦ -Real.cos t) (uIcc (Real.pi / 2) Real.pi) := fun t ht ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hc : 0 ≤ Real.cos (Real.pi - t) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1]⟩
      rw [Real.cos_pi_sub] at hc; exact abs_of_nonpos (by linarith)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos,
      Real.sin_pi, Real.sin_pi_div_two]; ring
  linarith

private lemma riemann_sum_abs_cos_bound {N : ℕ} (hN : 0 < N) (α : ℝ) :
    |(Real.pi / (2 * (N : ℝ))) * (∑ k : Fin N, |Real.cos (diskAngle N k.val - α)|) - 1| ≤
      Real.pi ^ 2 / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := Real.pi / (N : ℝ)
  let g : ℝ → ℝ := fun t ↦ |Real.cos (t - α)|
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b ↦
    (continuous_abs.comp (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hstep : ∀ k : ℕ,
      |h * g (diskAngle N k) - ∫ t in diskAngle N k..diskAngle N (k + 1), g t| ≤ h ^ 2 := fun k ↦ by
    have hlen : diskAngle N (k + 1) - diskAngle N k = h := by
      simp only [diskAngle, h, Nat.cast_add, Nat.cast_one]; ring
    have hab : diskAngle N k ≤ diskAngle N (k + 1) := by linarith [div_pos Real.pi_pos hN_pos]
    have hlip : ∀ t ∈ Icc (diskAngle N k) (diskAngle N (k + 1)),
        g (diskAngle N k) - h ≤ g t ∧ g t ≤ g (diskAngle N k) + h := fun t ht ↦ by
      have hd : |g t - g (diskAngle N k)| ≤ h :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans ((Real.abs_cos_sub_cos_le _ _).trans (by
          rw [show (t - α) - (diskAngle N k - α) = t - diskAngle N k by ring,
            abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]))
      rw [abs_sub_le_iff] at hd; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have hlow := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hg_int _ _)
      fun t ht ↦ (hlip t ht).1
    have hhigh := intervalIntegral.integral_mono_on hab (hg_int _ _) intervalIntegrable_const
      fun t ht ↦ (hlip t ht).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hlow hhigh
    rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
  have hsum_int : (∑ k ∈ Finset.range N, ∫ t in diskAngle N k..diskAngle N (k + 1), g t) = 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hg_int _ _,
      show diskAngle N 0 = 0 by simp [diskAngle],
      show diskAngle N N = Real.pi by simp [diskAngle, hN_pos.ne']]
    exact integral_abs_cos_sub_eq_two α
  have hsum_err : |h * (∑ k : Fin N, g (diskAngle N k.val)) - 2| ≤ (N : ℝ) * h ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (diskAngle N k)), Finset.mul_sum, ← hsum_int,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (by simp))
  have hident1 : (Real.pi / (2 * (N : ℝ))) * (∑ k : Fin N, g (diskAngle N k.val)) - 1 =
      (h * (∑ k : Fin N, g (diskAngle N k.val)) - 2) / 2 := by simp only [h]; ring
  have hident2 : ((N : ℝ) * h ^ 2) / 2 = Real.pi ^ 2 / (2 * (N : ℝ)) := by
    simp only [h]; field_simp [hN_pos.ne']
  rw [hident1, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two, ← hident2]
  exact div_le_div_of_nonneg_right hsum_err zero_le_two

/-- The closed Euclidean unit disk `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))` is an
affine zonoid. -/
theorem isAffineZonoid_unitBall_two :
    (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsAffineZonoid := by
  refine ⟨diskApproxZonotope, fun n ↦ ⟨n + 1, fun k ↦ -diskGen (n + 1) k,
    fun k ↦ diskGen (n + 1) k, rfl⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop zero_lt_two
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  filter_upwards [Metric.tendsto_nhds.mp hlim0 ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨φ, hφ_mem, rfl⟩; dsimp only
  let v : EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm φ
  have hφ_eq : φ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply φ).symm
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.mp hφ_mem
  have hball_sup : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).supportFun φ = ‖v‖ := by
    rw [hφ_eq, ← innerSupportFun_eq_supportFun_toDual, innerSupportFun_closedUnitBall]
  obtain ⟨α, hv0, hv1⟩ := exists_polar_fin_two v
  have hZ_sup : (diskApproxZonotope n).supportFun φ =
      ‖v‖ * ((Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) *
        ∑ k : Fin (n + 1), |Real.cos (diskAngle (n + 1) k.val - α)|) := by
    change (∑ k : Fin (n + 1), segment (-diskGen (n + 1) k) (diskGen (n + 1) k)).supportFun φ = _
    rw [supportFun_finset_sum]
    have hterm : ∀ k : Fin (n + 1),
        (segment (-diskGen (n + 1) k) (diskGen (n + 1) k)).supportFun φ =
          ‖v‖ * ((Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) *
            |Real.cos (diskAngle (n + 1) k.val - α)|) := fun k ↦ by
      rw [supportFun_segment, map_neg, max_comm, ← abs_eq_max_neg]
      have hinner : φ (diskUnitDir (n + 1) k) = ‖v‖ * Real.cos (diskAngle (n + 1) k.val - α) := by
        rw [hφ_eq, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [diskUnitDir, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        rw [hv0, hv1, Real.cos_sub]; ring
      have hc_pos : 0 < Real.pi / (2 * ((n + 1 : ℕ) : ℝ)) := div_pos Real.pi_pos (by positivity)
      dsimp only [diskGen]
      rw [map_smul, smul_eq_mul, hinner, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_nonneg (norm_nonneg v)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hZ_sup, hball_sup, show ‖v‖ * ((Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) *
      ∑ k : Fin (n + 1), |Real.cos (diskAngle (n + 1) k.val - α)|) - ‖v‖ =
    ‖v‖ * ((Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) *
      (∑ k : Fin (n + 1), |Real.cos (diskAngle (n + 1) k.val - α)|) - 1) by ring,
    abs_mul, abs_of_nonneg (norm_nonneg v), Nat.cast_add, Nat.cast_one]
  simpa only [one_mul] using mul_le_mul hv_norm
    (by simpa [Nat.cast_add, Nat.cast_one] using riemann_sum_abs_cos_bound (Nat.succ_pos n) α)
    (abs_nonneg _) zero_le_one

/-- The closed Euclidean unit disk `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))` is not a
convex polytope (`Convex.IsPolytope`). -/
theorem not_isPolytope_unitBall_two :
    ¬ Convex.IsPolytope
      (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨S, hS⟩
  have hext_fin :
      (Set.extremePoints ℝ
        (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))).Finite :=
    hS ▸ S.finite_toSet.subset extremePoints_convexHull_subset
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t]
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ by
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [γ, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (γ t)]
  have hγ_ext : ∀ t : ℝ,
      γ t ∈ Set.extremePoints ℝ
        (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) := fun t ↦ by
    rw [mem_extremePoints_iff_left]
    refine ⟨by simp [hγ_norm t], fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hin1 : ⟪x₁, γ t⟫ ≤ 1 := (real_inner_le_norm x₁ (γ t)).trans
      (by rw [hγ_norm t, mul_one]; exact mem_closedUnitBall.mp hx₁)
    have hin2 : ⟪x₂, γ t⟫ ≤ 1 := (real_inner_le_norm x₂ (γ t)).trans
      (by rw [hγ_norm t, mul_one]; exact mem_closedUnitBall.mp hx₂)
    have hcomb_in : a * ⟪x₁, γ t⟫ + b * ⟪x₂, γ t⟫ = 1 := by
      calc a * ⟪x₁, γ t⟫ + b * ⟪x₂, γ t⟫ = ⟪a • x₁ + b • x₂, γ t⟫ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
        _ = 1 := by rw [hcomb, real_inner_self_eq_norm_sq, hγ_norm t, one_pow]
    have hx₁_in_eq : ⟪x₁, γ t⟫ = 1 := by
      by_contra hne
      linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne hin1 hne) ha)
        (mul_le_mul_of_nonneg_left hin2 hb.le)]
    have hsym_in : ⟪γ t, x₁⟫ = 1 := by rw [real_inner_comm, hx₁_in_eq]
    have hdiff : ‖x₁ - γ t‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hγ_norm t, hx₁_in_eq, hsym_in]
      nlinarith [mem_closedUnitBall.mp hx₁, norm_nonneg x₁]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x₁ - γ t)]))
  have hγ_inj : Set.InjOn γ (Icc 0 Real.pi) := fun s hs t ht hst ↦ by
    have h0 : (γ s) 0 = (γ t) 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hst
    simp only [γ, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
      Matrix.cons_val_zero] at h0
    exact Real.strictAntiOn_cos.injOn hs ht h0
  exact ((Icc_infinite Real.pi_pos).image hγ_inj)
    (hext_fin.subset (image_subset_iff.mpr fun t _ ↦ hγ_ext t))

/-- The closed Euclidean unit disk `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))` is not a
zonotope. -/
theorem not_isZonotope_unitBall_two :
    ¬ (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsZonotope :=
  fun h ↦ not_isPolytope_unitBall_two h.isPolytope

end PlanarUnitDiskWitness

end ConvexBody

end
