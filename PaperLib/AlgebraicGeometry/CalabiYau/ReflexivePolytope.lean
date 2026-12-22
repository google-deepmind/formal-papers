module

public import PaperLib.Geometry.Convex.Polar

/-!
# Reflexive Lattice Polytopes and Batyrev's Polar Duality

This module develops the convex-geometric and arithmetic theory of integral lattice polytopes,
Batyrev's one-sided lower polar duality, interior lattice point uniqueness, involutive reflexive
duality, and canonical mirror-symmetric reflexive polytope families in `n`-dimensional Euclidean
space `EuclideanSpace ℝ (Fin n)` on top of `Mathlib` and `PaperLib.Geometry.Convex.Polar`:

1. **Batyrev One-Sided Lower Polarity** (`batyrevPolar`): bridges to
   `InnerProductSpace.oneSidedPolar`, origin membership, convexity, closedness, antitonicity,
   boundedness/interior duality, and complete-space bipolarity.
2. **Lattice Polytopes and Reflexive Duality** (`intToEuclidean`, `latticePolytope`,
   `IsLatticePolytope`, `IsReflexivePolytope`): compactness, vertex reduction of Batyrev polars,
   involutivity of reflexivity, and uniqueness of `0` as the sole interior lattice point.
3. **Canonical Mirror Families and Non-Reflexive Witness**: `n`-dimensional hypercube/cross-polytope
   and projective Fermat/mirror simplex reflexive pairs (with `n = 4` quintic specializations) and
   the dimension-`1` non-reflexive interval `asymmetricIntervalPolytope = [-1, 2]`.

## Main declarations

- `AlgebraicGeometry.batyrevPolar`, `batyrevPolar_eq_neg_oneSidedPolar`,
  `batyrevPolar_eq_oneSidedPolar_neg`, `zero_mem_interior_batyrevPolar_of_isBounded`,
  `batyrevPolar_batyrevPolar_of_isClosed_of_convex`.
- `AlgebraicGeometry.intToEuclidean`, `inner_intToEuclidean`, `latticePolytope`,
  `IsLatticePolytope`, `batyrevPolar_latticePolytope`, `IsReflexivePolytope`.
- `IsReflexivePolytope.batyrevPolar_batyrevPolar`, `IsReflexivePolytope.batyrevPolar`,
  `IsReflexivePolytope.intToEuclidean_mem_interior_iff`,
  `IsReflexivePolytope.interior_inter_range_intToEuclidean`.
- `hypercubeVertices`, `hypercubePolytope`, `crossPolytopeIntVertices`, `crossPolytope`,
  `batyrevPolar_crossPolytope`, `batyrevPolar_hypercubePolytope`,
  `isReflexivePolytope_hypercubePolytope`, `isReflexivePolytope_crossPolytope`.
- `fermatSimplexVertices`, `fermatSimplexPolytope`, `mirrorSimplexVertices`,
  `mirrorSimplexPolytope`, `batyrevPolar_fermatSimplexPolytope`,
  `batyrevPolar_mirrorSimplexPolytope`, `isReflexivePolytope_fermatSimplexPolytope`,
  `isReflexivePolytope_mirrorSimplexPolytope`, `quinticNewtonPolytope`, `quinticMirrorPolytope`.
- `asymmetricIntervalVertices`, `asymmetricIntervalPolytope`,
  `batyrevPolar_asymmetricIntervalPolytope`, `not_isReflexivePolytope_asymmetricIntervalPolytope`.
-/

public section

open Set
open scoped Pointwise Topology

namespace AlgebraicGeometry

/-! ### Batyrev one-sided lower polar on real inner product spaces -/

section BatyrevPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Batyrev one-sided lower polar
`P^\circ = {y ∈ E | ∀ x ∈ P, -1 ≤ ⟪x, y⟫_ℝ}` of a subset `P` of a real inner product space `E`. -/
@[expose] def batyrevPolar (P : Set E) : Set E := {y : E | ∀ x ∈ P, -1 ≤ inner ℝ x y}

/-- Definitional unfolding of `batyrevPolar P`. -/
theorem batyrevPolar_def (P : Set E) : batyrevPolar P = {y : E | ∀ x ∈ P, -1 ≤ inner ℝ x y} := rfl

/-- Membership in `batyrevPolar P`: `y ∈ P^\circ` iff `-1 ≤ ⟪x, y⟫_ℝ` for all `x ∈ P`. -/
@[simp, grind =] theorem mem_batyrevPolar_iff {P : Set E} {y : E} :
    y ∈ batyrevPolar P ↔ ∀ x ∈ P, -1 ≤ inner ℝ x y := Iff.rfl

/-- Comparison of `batyrevPolar` with `InnerProductSpace.oneSidedPolar` via output negation:
`P^\circ = -(P^{\circ, ≤ 1})`. -/
theorem batyrevPolar_eq_neg_oneSidedPolar (P : Set E) :
    batyrevPolar P = -(InnerProductSpace.oneSidedPolar P) := by
  ext y; rw [mem_batyrevPolar_iff, Set.mem_neg, InnerProductSpace.mem_oneSidedPolar]
  exact forall₂_congr fun x _ ↦ by rw [inner_neg_right]; constructor <;> intro h <;> linarith

/-- Comparison of `batyrevPolar` with `InnerProductSpace.oneSidedPolar` via input negation:
`P^\circ = (-P)^{\circ, ≤ 1}`. -/
theorem batyrevPolar_eq_oneSidedPolar_neg (P : Set E) :
    batyrevPolar P = InnerProductSpace.oneSidedPolar (-P) := by
  ext y; rw [mem_batyrevPolar_iff, InnerProductSpace.mem_oneSidedPolar]
  refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
  · have h := hy (-x) (Set.mem_neg.mp hx); rw [inner_neg_left] at h; linarith
  · have h := hy (-x) (Set.mem_neg.mpr (by simpa using hx)); rw [inner_neg_left] at h; linarith

/-- The origin `0` belongs to every Batyrev polar `batyrevPolar P`. -/
theorem zero_mem_batyrevPolar (P : Set E) : (0 : E) ∈ batyrevPolar P := by
  rw [batyrevPolar_eq_oneSidedPolar_neg]; exact InnerProductSpace.zero_mem_oneSidedPolar (-P)

/-- The Batyrev polar `batyrevPolar P` is convex for every subset `P ⊆ E`. -/
theorem convex_batyrevPolar (P : Set E) : Convex ℝ (batyrevPolar P) := by
  rw [batyrevPolar_eq_oneSidedPolar_neg]; exact InnerProductSpace.convex_oneSidedPolar (-P)

/-- The Batyrev polar `batyrevPolar P` is closed in the norm topology of `E`. -/
theorem isClosed_batyrevPolar (P : Set E) : IsClosed (batyrevPolar P) := by
  rw [batyrevPolar_eq_oneSidedPolar_neg]; exact InnerProductSpace.isClosed_oneSidedPolar (-P)

/-- Batyrev polarity reverses subset inclusion: `P ⊆ Q → batyrevPolar Q ⊆ batyrevPolar P`. -/
theorem batyrevPolar_antitone : Antitone (batyrevPolar (E := E)) :=
  fun _ _ hPQ _ hy x hx ↦ hy x (hPQ hx)

/-- The Batyrev polar of the empty set is `Set.univ`. -/
@[simp, grind =] theorem batyrevPolar_empty : batyrevPolar (∅ : Set E) = univ := by ext y; simp

/-- The Batyrev polar of `{0}` is `Set.univ`. -/
@[simp, grind =]
theorem batyrevPolar_singleton_zero : batyrevPolar ({0} : Set E) = univ := by ext y; simp

/-- The Batyrev polar converts unions into intersections. -/
@[simp, grind =] theorem batyrevPolar_union (P Q : Set E) :
    batyrevPolar (P ∪ Q) = batyrevPolar P ∩ batyrevPolar Q := by
  ext y; simp only [mem_batyrevPolar_iff, mem_union, or_imp, forall_and, mem_inter_iff]

/-- Adjoining `0` to a set does not change its Batyrev polar. -/
@[simp, grind =] theorem batyrevPolar_insert_zero (P : Set E) :
    batyrevPolar (insert (0 : E) P) = batyrevPolar P := by
  rw [← singleton_union, batyrevPolar_union, batyrevPolar_singleton_zero, univ_inter]

/-- Taking the convex hull does not change the Batyrev polar. -/
@[simp, grind =] theorem batyrevPolar_convexHull (P : Set E) :
    batyrevPolar (convexHull ℝ P) = batyrevPolar P := by
  rw [batyrevPolar_eq_neg_oneSidedPolar, batyrevPolar_eq_neg_oneSidedPolar,
    InnerProductSpace.oneSidedPolar_convexHull]

/-- Positive scalar dilation inverts Batyrev polars: for `0 < c`,
`batyrevPolar (c • P) = c⁻¹ • batyrevPolar P`. -/
theorem batyrevPolar_smul {c : ℝ} (hc : 0 < c) (P : Set E) :
    batyrevPolar (c • P) = c⁻¹ • batyrevPolar P := by
  ext y; rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, mem_batyrevPolar_iff,
    mem_batyrevPolar_iff]
  refine ⟨fun hy x hx ↦ ?_, ?_⟩
  · simpa [real_inner_smul_left, real_inner_smul_right] using hy (c • x) (smul_mem_smul_set hx)
  · rintro hy _ ⟨x, hx, rfl⟩
    simpa [real_inner_smul_left, real_inner_smul_right] using hy x hx

/-- For `0 < R`, the Batyrev polar of `closedBall 0 R` is `closedBall 0 R⁻¹`. -/
@[simp, grind =] theorem batyrevPolar_closedBall {R : ℝ} (hR : 0 < R) :
    batyrevPolar (Metric.closedBall (0 : E) R) = Metric.closedBall (0 : E) R⁻¹ := by
  rw [batyrevPolar_eq_neg_oneSidedPolar, InnerProductSpace.oneSidedPolar_closedBall hR]
  ext y; simp

/-- If `P ⊆ E` is bounded in norm, then `0` lies in the interior of `batyrevPolar P`. -/
theorem zero_mem_interior_batyrevPolar_of_isBounded {P : Set E} (hP : Bornology.IsBounded P) :
    (0 : E) ∈ interior (batyrevPolar P) := by
  obtain ⟨R, hR_pos, hP_sub⟩ := hP.exists_pos_norm_le
  have hP_ball : P ⊆ Metric.closedBall (0 : E) R :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hP_sub x hx)
  have hball_polar : Metric.closedBall (0 : E) R⁻¹ ⊆ batyrevPolar P := by
    rw [← batyrevPolar_closedBall hR_pos]; exact batyrevPolar_antitone hP_ball
  exact interior_mono hball_polar
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))

/-- **Batyrev Hilbert Bipolar Theorem**: on a complete real inner product space `E`,
`batyrevPolar (batyrevPolar P) = closure (convexHull ℝ (insert 0 P))` for every `P ⊆ E`. -/
theorem batyrevPolar_batyrevPolar [CompleteSpace E] (P : Set E) :
    batyrevPolar (batyrevPolar P) = closure (convexHull ℝ (insert (0 : E) P)) := by
  rw [batyrevPolar_eq_neg_oneSidedPolar (batyrevPolar P), batyrevPolar_eq_neg_oneSidedPolar P]
  have hneg : InnerProductSpace.oneSidedPolar (-(InnerProductSpace.oneSidedPolar P)) =
      -(InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P)) := by
    rw [← batyrevPolar_eq_oneSidedPolar_neg, batyrevPolar_eq_neg_oneSidedPolar]
  rw [hneg, neg_neg, InnerProductSpace.oneSidedPolar_oneSidedPolar]

/-- On a complete real inner product space, any closed convex subset `P ⊆ E` containing `0`
satisfies `batyrevPolar (batyrevPolar P) = P`. -/
theorem batyrevPolar_batyrevPolar_of_isClosed_of_convex [CompleteSpace E] {P : Set E}
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (h0 : (0 : E) ∈ P) :
    batyrevPolar (batyrevPolar P) = P := by
  rw [batyrevPolar_batyrevPolar, insert_eq_of_mem h0, hconv.convexHull_eq, hclosed.closure_eq]

end BatyrevPolar

/-! ### Integral lattice embedding, lattice polytopes, and reflexive polytopes -/

section LatticePolytope

/-- Coordinatewise additive embedding of `Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def intToEuclidean (n : ℕ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i : Fin n ↦ (z i : ℝ))
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

/-- Definitional unfolding of `intToEuclidean n z`. -/
theorem intToEuclidean_def (n : ℕ) (z : Fin n → ℤ) :
    intToEuclidean n z = WithLp.toLp 2 (fun i : Fin n ↦ (z i : ℝ)) := rfl

/-- Coordinate evaluation of the integral lattice embedding `intToEuclidean n`. -/
@[simp, grind =] theorem intToEuclidean_apply (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    (intToEuclidean n z) i = (z i : ℝ) := rfl

/-- Coordinatewise injectivity of the integral lattice embedding `intToEuclidean n`. -/
theorem intToEuclidean_injective (n : ℕ) : Function.Injective (intToEuclidean n) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrArg (fun x ↦ x i) h)

/-- Equality of embedded lattice points holds iff the underlying integer vectors agree. -/
@[simp, grind =] theorem intToEuclidean_eq_iff {n : ℕ} {z w : Fin n → ℤ} :
    intToEuclidean n z = intToEuclidean n w ↔ z = w := (intToEuclidean_injective n).eq_iff

/-- An embedded lattice point vanishes iff the underlying integer vector is zero. -/
@[simp, grind =] theorem intToEuclidean_eq_zero_iff {n : ℕ} {z : Fin n → ℤ} :
    intToEuclidean n z = 0 ↔ z = 0 := by rw [← map_zero (intToEuclidean n), intToEuclidean_eq_iff]

/-- The inner product of two embedded lattice points is the cast of their integer dot product. -/
@[simp, grind =] theorem inner_intToEuclidean {n : ℕ} (z w : Fin n → ℤ) :
    inner ℝ (intToEuclidean n z) (intToEuclidean n w) = ((∑ i : Fin n, z i * w i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma finset_sum_smul_apply {α : Type*} {n : ℕ} (s : Finset α) (w : α → ℝ)
    (z : α → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ a ∈ s, w a • z a) i = ∑ a ∈ s, w a * z a i := by
  classical
  induction s using Finset.induction_on <;> simp_all

/-- The lattice polytope `Δ(S) = conv(ι_n(S))` in `EuclideanSpace ℝ (Fin n)` spanned by a finite
set `S` of integral lattice points in `Fin n → ℤ`. -/
@[expose] noncomputable def latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (intToEuclidean n '' (S : Set (Fin n → ℤ)))

/-- Definitional unfolding of `latticePolytope S`. -/
theorem latticePolytope_def {n : ℕ} (S : Finset (Fin n → ℤ)) :
    latticePolytope S = convexHull ℝ (intToEuclidean n '' (S : Set (Fin n → ℤ))) := rfl

/-- The lattice polytope generated by the empty finset is empty. -/
@[simp, grind =] theorem latticePolytope_empty {n : ℕ} :
    latticePolytope (∅ : Finset (Fin n → ℤ)) = ∅ := by simp [latticePolytope_def]

/-- The lattice polytope generated by a singleton `{z}` is `{intToEuclidean n z}`. -/
@[simp, grind =] theorem latticePolytope_singleton {n : ℕ} (z : Fin n → ℤ) :
    latticePolytope ({z} : Finset (Fin n → ℤ)) = {intToEuclidean n z} := by
  simp [latticePolytope_def]

/-- Every generator `v ∈ S` embeds into `latticePolytope S`. -/
theorem intToEuclidean_mem_latticePolytope {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ S) : intToEuclidean n v ∈ latticePolytope S := subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- Every `latticePolytope S` is convex over `ℝ`. -/
theorem convex_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Convex ℝ (latticePolytope S) := convex_convexHull ℝ _

/-- Every `latticePolytope S` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    IsCompact (latticePolytope S) :=
  (S.finite_toSet.image (intToEuclidean n)).isCompact_convexHull ℝ

/-- Every `latticePolytope S` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    IsClosed (latticePolytope S) := (isCompact_latticePolytope S).isClosed

/-- Every `latticePolytope S` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Bornology.IsBounded (latticePolytope S) := (isCompact_latticePolytope S).isBounded

/-- Vertex reduction for the Batyrev polar of a lattice polytope: `y ∈ Δ(S)^\circ` if and only if
`-1 ≤ ⟪ι_n(v), y⟫_ℝ` for every generator `v ∈ S`. -/
theorem batyrevPolar_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    batyrevPolar (latticePolytope S) =
      {y : EuclideanSpace ℝ (Fin n) | ∀ v ∈ S, -1 ≤ inner ℝ (intToEuclidean n v) y} := by
  rw [latticePolytope_def, batyrevPolar_convexHull]; ext y; simp [mem_batyrevPolar_iff]

/-- Membership in the Batyrev polar of `latticePolytope S` via `S`. -/
@[grind =] theorem mem_batyrevPolar_latticePolytope_iff {n : ℕ} {S : Finset (Fin n → ℤ)}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ batyrevPolar (latticePolytope S) ↔
      ∀ v ∈ S, -1 ≤ inner ℝ (intToEuclidean n v) y := by rw [batyrevPolar_latticePolytope]; rfl

/-- Predicate stating that `P ⊆ EuclideanSpace ℝ (Fin n)` is the convex hull of the image of a
finite subset of `Fin n → ℤ`. -/
@[expose] def IsLatticePolytope {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : Finset (Fin n → ℤ), P = latticePolytope S

/-- Definitional unfolding of `IsLatticePolytope P`. -/
theorem isLatticePolytope_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsLatticePolytope P ↔ ∃ S : Finset (Fin n → ℤ), P = latticePolytope S := Iff.rfl

/-- Characterization of `IsLatticePolytope P` as `P = latticePolytope S` for some finite `S`. -/
@[grind =] theorem isLatticePolytope_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsLatticePolytope P ↔ ∃ S : Finset (Fin n → ℤ), P = latticePolytope S := Iff.rfl

/-- Every `latticePolytope S` satisfies `IsLatticePolytope`. -/
theorem isLatticePolytope_latticePolytope {n : ℕ} (S : Finset (Fin n → ℤ)) :
    IsLatticePolytope (latticePolytope S) := ⟨S, rfl⟩

/-- Every lattice polytope is convex over `ℝ`. -/
theorem IsLatticePolytope.convex {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP; exact convex_latticePolytope S

/-- Every lattice polytope is compact. -/
theorem IsLatticePolytope.isCompact {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP; exact isCompact_latticePolytope S

/-- Every lattice polytope is closed. -/
theorem IsLatticePolytope.isClosed {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : IsClosed P := hP.isCompact.isClosed

/-- Every lattice polytope is bounded. -/
theorem IsLatticePolytope.isBounded {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : Bornology.IsBounded P := hP.isCompact.isBounded

/-- Batyrev's reflexivity predicate: `P` is a lattice polytope with `0 ∈ interior P` whose Batyrev
polar `batyrevPolar P` is also a lattice polytope. -/
@[expose] def IsReflexivePolytope {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLatticePolytope P ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P ∧
    IsLatticePolytope (batyrevPolar P)

/-- Definitional unfolding of `IsReflexivePolytope P`. -/
theorem isReflexivePolytope_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsReflexivePolytope P ↔ IsLatticePolytope P ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P ∧ IsLatticePolytope (batyrevPolar P) := Iff.rfl

/-- Characterization of `IsReflexivePolytope P` in terms of `P`, `0 ∈ interior P`, and `P^\circ`. -/
@[grind =] theorem isReflexivePolytope_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsReflexivePolytope P ↔ IsLatticePolytope P ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P ∧ IsLatticePolytope (batyrevPolar P) := Iff.rfl

/-- Every reflexive polytope is a lattice polytope. -/
theorem IsReflexivePolytope.isLatticePolytope {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : IsLatticePolytope P := hP.1

/-- Every reflexive polytope contains `0` in its interior. -/
theorem IsReflexivePolytope.zero_mem_interior {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P := hP.2.1

/-- Every reflexive polytope contains `0`. -/
theorem IsReflexivePolytope.zero_mem {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : (0 : EuclideanSpace ℝ (Fin n)) ∈ P :=
  interior_subset hP.zero_mem_interior

/-- The Batyrev polar of a reflexive polytope is a lattice polytope. -/
theorem IsReflexivePolytope.isLatticePolytope_batyrevPolar {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsReflexivePolytope P) :
    IsLatticePolytope (batyrevPolar P) := hP.2.2

/-- Every reflexive polytope is compact. -/
theorem IsReflexivePolytope.isCompact {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : IsCompact P := hP.isLatticePolytope.isCompact

/-- Every reflexive polytope is closed. -/
theorem IsReflexivePolytope.isClosed {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : IsClosed P := hP.isCompact.isClosed

/-- Every reflexive polytope is bounded. -/
theorem IsReflexivePolytope.isBounded {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : Bornology.IsBounded P := hP.isCompact.isBounded

/-- Every reflexive polytope is convex. -/
theorem IsReflexivePolytope.convex {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) : Convex ℝ P := hP.isLatticePolytope.convex

/-- For any reflexive polytope `P`, `0` lies in the interior of `batyrevPolar P`. -/
theorem IsReflexivePolytope.zero_mem_interior_batyrevPolar {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsReflexivePolytope P) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (batyrevPolar P) :=
  zero_mem_interior_batyrevPolar_of_isBounded hP.isBounded

/-- Involutivity `(P^\circ)^\circ = P` for every reflexive polytope `P`. -/
theorem IsReflexivePolytope.batyrevPolar_batyrevPolar {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsReflexivePolytope P) :
    AlgebraicGeometry.batyrevPolar (AlgebraicGeometry.batyrevPolar P) = P :=
  batyrevPolar_batyrevPolar_of_isClosed_of_convex hP.isClosed hP.convex hP.zero_mem

/-- **Involutivity of Reflexivity**: if `P` is a reflexive polytope, then its Batyrev polar
`batyrevPolar P` is also a reflexive polytope. -/
theorem IsReflexivePolytope.batyrevPolar {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) :
    IsReflexivePolytope (AlgebraicGeometry.batyrevPolar P) := by
  refine ⟨hP.isLatticePolytope_batyrevPolar, hP.zero_mem_interior_batyrevPolar, ?_⟩
  rw [hP.batyrevPolar_batyrevPolar]; exact hP.isLatticePolytope

/-- **Uniqueness of the Interior Lattice Point**: for any reflexive polytope `P` and integral
vector `z : Fin n → ℤ`, `intToEuclidean n z ∈ interior P` if and only if `z = 0`. -/
theorem IsReflexivePolytope.intToEuclidean_mem_interior_iff {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsReflexivePolytope P) {z : Fin n → ℤ} :
    intToEuclidean n z ∈ interior P ↔ z = 0 := by
  refine ⟨fun hz_int ↦ ?_,
    fun hz0 ↦ hz0 ▸ (map_zero (intToEuclidean n)).symm ▸ hP.zero_mem_interior⟩
  by_contra hz_ne
  obtain ⟨T, hT⟩ := hP.isLatticePolytope_batyrevPolar
  have hznorm : 0 < ‖intToEuclidean n z‖ :=
    norm_pos_iff.mpr (intToEuclidean_eq_zero_iff.not.mpr hz_ne)
  have hex_neg : ∃ w ∈ T, (∑ i : Fin n, z i * w i : ℤ) < 0 := by
    by_contra hnone
    push Not at hnone
    have hall_polar : ∀ t : ℝ, 0 ≤ t → t • intToEuclidean n z ∈
        AlgebraicGeometry.batyrevPolar (AlgebraicGeometry.batyrevPolar P) := by
      intro t ht
      rw [hT, mem_batyrevPolar_latticePolytope_iff]
      intro w hw
      rw [real_inner_smul_right, real_inner_comm, inner_intToEuclidean]
      have hzw_nonneg : (0 : ℝ) ≤ ((∑ i : Fin n, z i * w i : ℤ) : ℝ) := by
        exact_mod_cast hnone w hw
      linarith [mul_nonneg ht hzw_nonneg]
    rw [hP.batyrevPolar_batyrevPolar] at hall_polar
    obtain ⟨M, hM_pos, hP_le⟩ := hP.isBounded.exists_pos_norm_le
    let t₀ : ℝ := (M + 1) / ‖intToEuclidean n z‖
    have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (by positivity) hznorm.le
    have hle := hP_le (t₀ • intToEuclidean n z) (hall_polar t₀ ht₀_nonneg)
    rw [norm_smul, Real.norm_of_nonneg ht₀_nonneg, div_mul_cancel₀ _ hznorm.ne'] at hle
    linarith
  obtain ⟨w, hwT, hzw_lt⟩ := hex_neg
  have hzw_le : inner ℝ (intToEuclidean n z) (intToEuclidean n w) ≤ -1 := by
    rw [inner_intToEuclidean]; exact_mod_cast Int.le_sub_one_of_lt hzw_lt
  have hw_polar : intToEuclidean n w ∈ AlgebraicGeometry.batyrevPolar P :=
    hT ▸ intToEuclidean_mem_latticePolytope hwT
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  let ε : ℝ := r / (2 * ‖intToEuclidean n z‖)
  have hε_pos : 0 < ε := div_pos hr_pos (mul_pos zero_lt_two hznorm)
  have hscaled_mem : (1 + ε) • intToEuclidean n z ∈ P := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    have hcalc : ε * ‖intToEuclidean n z‖ = r / 2 := by dsimp [ε]; field_simp [hznorm.ne']
    exact hcalc ▸ half_lt_self hr_pos
  have hpair := mem_batyrevPolar_iff.mp hw_polar ((1 + ε) • intToEuclidean n z) hscaled_mem
  rw [real_inner_smul_left] at hpair
  linarith [mul_le_mul_of_nonneg_left hzw_le (by linarith : 0 ≤ 1 + ε)]

/-- Set-theoretic uniqueness of `0` as the sole integral lattice point in the interior of any
reflexive polytope `P`: `interior P ∩ range (intToEuclidean n) = {0}`. -/
theorem IsReflexivePolytope.interior_inter_range_intToEuclidean {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsReflexivePolytope P) :
    interior P ∩ Set.range (intToEuclidean n) = {0} := by
  ext x; simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  refine ⟨?_, fun hx ↦ hx ▸ ⟨hP.zero_mem_interior, 0, map_zero _⟩⟩
  rintro ⟨hx, z, rfl⟩; rw [hP.intToEuclidean_mem_interior_iff.mp hx, map_zero]

end LatticePolytope

/-! ### Canonical `n`-dimensional reflexive mirror families and non-reflexive witness -/

section CanonicalFamilies

/-- The standard `n`-dimensional hypercube vertex set `H_n = {-1, 1}^n ⊆ Fin n → ℤ`. -/
@[expose] def hypercubeVertices (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ)

/-- Definitional unfolding of `hypercubeVertices n`. -/
theorem hypercubeVertices_def (n : ℕ) :
    hypercubeVertices n = Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ) := rfl

/-- Membership in `hypercubeVertices n`: all coordinates lie in `{-1, 1}`. -/
@[grind =] theorem mem_hypercubeVertices_iff {n : ℕ} {σ : Fin n → ℤ} :
    σ ∈ hypercubeVertices n ↔ ∀ i : Fin n, σ i = -1 ∨ σ i = 1 := by simp [hypercubeVertices_def]

/-- The standard `n`-dimensional hypercube polytope `□_n = Δ(H_n) ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def hypercubePolytope (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  latticePolytope (hypercubeVertices n)

/-- Definitional unfolding of `hypercubePolytope n`. -/
theorem hypercubePolytope_def (n : ℕ) :
    hypercubePolytope n = latticePolytope (hypercubeVertices n) := rfl

/-- The `n`-dimensional cross-polytope (orthoplex) vertex set
`O_n = {± e_i | i : Fin n} ⊆ Fin n → ℤ`. -/
@[expose] def crossPolytopeIntVertices (n : ℕ) : Finset (Fin n → ℤ) :=
  Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ℤ)) ∪
    Finset.univ.image (fun i : Fin n ↦ Pi.single i (-1 : ℤ))

/-- Definitional unfolding of `crossPolytopeIntVertices n`. -/
theorem crossPolytopeIntVertices_def (n : ℕ) : crossPolytopeIntVertices n =
    Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ℤ)) ∪
      Finset.univ.image (fun i : Fin n ↦ Pi.single i (-1 : ℤ)) := rfl

/-- Membership in `crossPolytopeIntVertices n`: `v` is a signed standard basis vector `± e_i`. -/
@[grind =] theorem mem_crossPolytopeIntVertices_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ crossPolytopeIntVertices n ↔
      (∃ i : Fin n, Pi.single i (1 : ℤ) = v) ∨ (∃ i : Fin n, Pi.single i (-1 : ℤ) = v) := by
  simp [crossPolytopeIntVertices_def]

/-- The `n`-dimensional cross-polytope `♢_n = Δ(O_n) ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def crossPolytope (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  latticePolytope (crossPolytopeIntVertices n)

/-- Definitional unfolding of `crossPolytope n`. -/
theorem crossPolytope_def (n : ℕ) :
    crossPolytope n = latticePolytope (crossPolytopeIntVertices n) := rfl

private lemma inner_intToEuclidean_single_one {n : ℕ} (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (intToEuclidean n (Pi.single i (1 : ℤ))) y = y i := by
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin n, inner ℝ ((intToEuclidean n (Pi.single i 1)) j) (y j) =
      if j = i then y i else 0 := fun j ↦ by
    rw [intToEuclidean_apply]; split_ifs with hji
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  simp_rw [hterm]; simp [Finset.sum_ite_eq']

private lemma inner_intToEuclidean_single_neg_one {n : ℕ} (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (intToEuclidean n (Pi.single i (-1 : ℤ))) y = -y i := by
  have hneg : intToEuclidean n (Pi.single i (-1 : ℤ)) =
      -intToEuclidean n (Pi.single i (1 : ℤ)) := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hneg, inner_neg_left, inner_intToEuclidean_single_one]

/-- Membership in `batyrevPolar (crossPolytope n)`: every coordinate lies in `[-1, 1]`. -/
theorem mem_batyrevPolar_crossPolytope_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ batyrevPolar (crossPolytope n) ↔ ∀ i : Fin n, y i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [crossPolytope_def, mem_batyrevPolar_latticePolytope_iff]
  refine ⟨fun hy i ↦ ?_, fun hy v hv ↦ ?_⟩
  · have hpos := hy (Pi.single i (1 : ℤ)) (mem_crossPolytopeIntVertices_iff.mpr (Or.inl ⟨i, rfl⟩))
    have hneg := hy (Pi.single i (-1 : ℤ)) (mem_crossPolytopeIntVertices_iff.mpr (Or.inr ⟨i, rfl⟩))
    rw [inner_intToEuclidean_single_one] at hpos
    rw [inner_intToEuclidean_single_neg_one] at hneg
    exact ⟨hpos, by linarith⟩
  · rcases mem_crossPolytopeIntVertices_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [inner_intToEuclidean_single_one]; exact (hy i).1
    · rw [inner_intToEuclidean_single_neg_one]; linarith [(hy i).2]

private lemma hypercube_weight_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∑ σ ∈ hypercubeVertices n, (∏ i : Fin n, (1 + (σ i : ℝ) * y i) / 2) = 1 := by
  let S : Finset ℤ := {-1, 1}
  let g : Fin n → ℤ → ℝ := fun i c ↦ (1 + (c : ℝ) * y i) / 2
  have hne : (-1 : ℤ) ≠ 1 := by decide
  change ∑ σ ∈ Fintype.piFinset (fun _ : Fin n ↦ S), ∏ i : Fin n, g i (σ i) = 1
  rw [Finset.sum_prod_piFinset S g]
  have hfac : ∀ i : Fin n, (∑ c ∈ S, g i c) = 1 := fun i ↦ by
    simp only [S, g, Finset.sum_pair hne]; push_cast; ring
  simp_rw [hfac]; simp

private lemma hypercube_coord_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∑ σ ∈ hypercubeVertices n, (∏ i : Fin n, (1 + (σ i : ℝ) * y i) / 2) * (σ j : ℝ) = y j := by
  let S : Finset ℤ := {-1, 1}
  let g : Fin n → ℤ → ℝ := fun i c ↦ ((1 + (c : ℝ) * y i) / 2) * if i = j then (c : ℝ) else 1
  have hne : (-1 : ℤ) ≠ 1 := by decide
  have hterm : ∀ σ : Fin n → ℤ,
      (∏ i : Fin n, (1 + (σ i : ℝ) * y i) / 2) * (σ j : ℝ) = ∏ i : Fin n, g i (σ i) := fun σ ↦ by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hterm]; change ∑ σ ∈ Fintype.piFinset (fun _ : Fin n ↦ S), ∏ i, g i (σ i) = y j
  rw [Finset.sum_prod_piFinset S g]
  have hfac : ∀ i : Fin n, (∑ c ∈ S, g i c) = if i = j then y j else 1 := fun i ↦ by
    simp only [S, g, Finset.sum_pair hne]; split_ifs with hij <;> (try subst hij) <;> push_cast <;>
      ring
  simp_rw [hfac]; simp [Finset.prod_ite_eq']

/-- Coordinate characterization of `hypercubePolytope n`: `y ∈ □_n` iff `∀ i, y i ∈ [-1, 1]`. -/
theorem mem_hypercubePolytope_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ hypercubePolytope n ↔ ∀ i : Fin n, y i ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hsub : intToEuclidean n '' (hypercubeVertices n : Set (Fin n → ℤ)) ⊆
        {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z i ∈ Set.Icc (-1 : ℝ) 1} := by
      rintro _ ⟨σ, hσ, rfl⟩ i
      rcases mem_hypercubeVertices_iff.mp (Finset.mem_coe.mp hσ) i with h | h <;> simp [h]
    have hconv : Convex ℝ
        {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z i ∈ Set.Icc (-1 : ℝ) 1} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith [(hz₁ i).1, (hz₂ i).1], by nlinarith [(hz₁ i).2, (hz₂ i).2]⟩
    exact convexHull_min hsub hconv hy
  · let w : (Fin n → ℤ) → ℝ := fun σ ↦ ∏ i : Fin n, (1 + (σ i : ℝ) * y i) / 2
    have hw_nonneg : ∀ σ ∈ hypercubeVertices n, 0 ≤ w σ := fun σ hσ ↦
      Finset.prod_nonneg fun i _ ↦ by
        rcases mem_hypercubeVertices_iff.mp hσ i with h | h
        · simp only [h, Int.cast_neg, Int.cast_one]; linarith [(hy i).2]
        · simp only [h, Int.cast_one]; linarith [(hy i).1]
    have hmem : ∑ σ ∈ hypercubeVertices n, w σ • intToEuclidean n σ ∈ hypercubePolytope n :=
      (convex_latticePolytope (hypercubeVertices n)).sum_mem hw_nonneg (hypercube_weight_sum y)
        fun σ hσ ↦ intToEuclidean_mem_latticePolytope hσ
    have heq : ∑ σ ∈ hypercubeVertices n, w σ • intToEuclidean n σ = y := by
      ext j; rw [finset_sum_smul_apply]; exact hypercube_coord_sum y j
    rwa [heq] at hmem

/-- **Cross-Polytope to Hypercube Batyrev Polarity**: `batyrevPolar (crossPolytope n) =
hypercubePolytope n` for every `n : ℕ`. -/
@[simp, grind =] theorem batyrevPolar_crossPolytope (n : ℕ) :
    batyrevPolar (crossPolytope n) = hypercubePolytope n := by
  ext y; rw [mem_batyrevPolar_crossPolytope_iff, mem_hypercubePolytope_iff]

/-- The origin `0` lies in the interior of `hypercubePolytope n`. -/
theorem zero_mem_interior_hypercubePolytope (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (hypercubePolytope n) := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hy
  refine mem_hypercubePolytope_iff.mpr fun i ↦ ?_
  have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  exact abs_le.mp (hi.trans_lt hy).le

/-- For `1 ≤ n`, the origin `0` belongs to `crossPolytope n`. -/
theorem zero_mem_crossPolytope {n : ℕ} (hn : 1 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ crossPolytope n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hp :=
    intToEuclidean_mem_latticePolytope (mem_crossPolytopeIntVertices_iff.mpr (Or.inl ⟨i₀, rfl⟩))
  have hm :=
    intToEuclidean_mem_latticePolytope (mem_crossPolytopeIntVertices_iff.mpr (Or.inr ⟨i₀, rfl⟩))
  have hmid := (convex_latticePolytope (crossPolytopeIntVertices n)) hp hm
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • intToEuclidean n (Pi.single i₀ (1 : ℤ)) +
      (1 / 2 : ℝ) • intToEuclidean n (Pi.single i₀ (-1 : ℤ)) = 0 := by
    ext j; by_cases hji : j = i₀
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rwa [hzero] at hmid

/-- **Hypercube to Cross-Polytope Batyrev Polarity**: for `1 ≤ n`,
`batyrevPolar (hypercubePolytope n) = crossPolytope n`. -/
@[simp, grind =] theorem batyrevPolar_hypercubePolytope {n : ℕ} (hn : 1 ≤ n) :
    batyrevPolar (hypercubePolytope n) = crossPolytope n := by
  rw [← batyrevPolar_crossPolytope]
  exact batyrevPolar_batyrevPolar_of_isClosed_of_convex
    (isClosed_latticePolytope _) (convex_latticePolytope _) (zero_mem_crossPolytope hn)

/-- For `1 ≤ n`, the standard hypercube `hypercubePolytope n` is a reflexive lattice polytope. -/
theorem isReflexivePolytope_hypercubePolytope {n : ℕ} (hn : 1 ≤ n) :
    IsReflexivePolytope (hypercubePolytope n) := by
  refine ⟨isLatticePolytope_latticePolytope _, zero_mem_interior_hypercubePolytope n, ?_⟩
  rw [batyrevPolar_hypercubePolytope hn]; exact isLatticePolytope_latticePolytope _

/-- For `1 ≤ n`, the standard cross-polytope `crossPolytope n` is a reflexive lattice polytope. -/
theorem isReflexivePolytope_crossPolytope {n : ℕ} (hn : 1 ≤ n) :
    IsReflexivePolytope (crossPolytope n) := by
  rw [← batyrevPolar_hypercubePolytope hn]
  exact (isReflexivePolytope_hypercubePolytope hn).batyrevPolar

/-! ### Projective Fermat simplex, mirror Fermat simplex, and quintic specializations -/

/-- The `n`-dimensional projective Fermat simplex vertex set `V_{ℙ^n} = {e_0, e_1, …, e_n}` in
`Fin n → ℤ`, where `e_0 = (-1, …, -1)` and `e_i` are standard basis vectors. -/
@[expose] def fermatSimplexVertices (n : ℕ) : Finset (Fin n → ℤ) :=
  insert (fun _ : Fin n ↦ (-1 : ℤ)) (Finset.univ.image fun i : Fin n ↦ Pi.single i (1 : ℤ))

/-- Definitional unfolding of `fermatSimplexVertices n`. -/
theorem fermatSimplexVertices_def (n : ℕ) : fermatSimplexVertices n =
    insert (fun _ ↦ -1) (Finset.univ.image fun i : Fin n ↦ Pi.single i 1) := rfl

/-- Membership in `fermatSimplexVertices n`: `v` is `(-1, …, -1)` or a standard basis vector. -/
@[grind =] theorem mem_fermatSimplexVertices_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ fermatSimplexVertices n ↔
      v = (fun _ : Fin n ↦ (-1 : ℤ)) ∨ ∃ i : Fin n, Pi.single i (1 : ℤ) = v := by
  simp [fermatSimplexVertices_def]

/-- The `n`-dimensional projective Fermat simplex polytope
`Δ_{ℙ^n} = Δ(V_{ℙ^n}) ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def fermatSimplexPolytope (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  latticePolytope (fermatSimplexVertices n)

/-- Definitional unfolding of `fermatSimplexPolytope n`. -/
theorem fermatSimplexPolytope_def (n : ℕ) :
    fermatSimplexPolytope n = latticePolytope (fermatSimplexVertices n) := rfl

/-- The `j`-th positive vertex `w_j = (n + 1) e_j + (-1, …, -1)` of the mirror Fermat simplex in
`Fin n → ℤ`, taking value `n` at coordinate `j` and `-1` elsewhere. -/
@[expose] def mirrorSimplexVertex {n : ℕ} (j : Fin n) : Fin n → ℤ :=
  Pi.single j (n + 1 : ℤ) + fun _ : Fin n ↦ (-1 : ℤ)

/-- Definitional unfolding of `mirrorSimplexVertex j`. -/
theorem mirrorSimplexVertex_def {n : ℕ} (j : Fin n) :
    mirrorSimplexVertex j = Pi.single j (n + 1 : ℤ) + fun _ : Fin n ↦ (-1 : ℤ) := rfl

/-- The `j`-th coordinate of `mirrorSimplexVertex j` equals `n`. -/
@[simp, grind =] theorem mirrorSimplexVertex_apply_same {n : ℕ} (j : Fin n) :
    mirrorSimplexVertex j j = (n : ℤ) := by simp [mirrorSimplexVertex_def]

/-- Every off-diagonal coordinate `i ≠ j` of `mirrorSimplexVertex j` equals `-1`. -/
theorem mirrorSimplexVertex_apply_of_ne {n : ℕ} {j i : Fin n} (hij : i ≠ j) :
    mirrorSimplexVertex j i = -1 := by simp [mirrorSimplexVertex_def, Pi.single_eq_of_ne hij]

/-- The `n`-dimensional mirror Fermat simplex vertex set `W_{ℙ^n} = {w_0, w_1, …, w_n}` in
`Fin n → ℤ`, with `w_0 = (-1, …, -1)` and `w_j = mirrorSimplexVertex j`. -/
@[expose] def mirrorSimplexVertices (n : ℕ) : Finset (Fin n → ℤ) :=
  insert (fun _ : Fin n ↦ (-1 : ℤ)) (Finset.univ.image mirrorSimplexVertex)

/-- Definitional unfolding of `mirrorSimplexVertices n`. -/
theorem mirrorSimplexVertices_def (n : ℕ) : mirrorSimplexVertices n =
    insert (fun _ ↦ -1) (Finset.univ.image mirrorSimplexVertex) := rfl

/-- Membership in `mirrorSimplexVertices n`: `w` is `(-1, …, -1)` or `mirrorSimplexVertex j`. -/
@[grind =] theorem mem_mirrorSimplexVertices_iff {n : ℕ} {w : Fin n → ℤ} :
    w ∈ mirrorSimplexVertices n ↔
      w = (fun _ : Fin n ↦ (-1 : ℤ)) ∨ ∃ j : Fin n, mirrorSimplexVertex j = w := by
  simp [mirrorSimplexVertices_def]

/-- The `n`-dimensional mirror Fermat simplex polytope
`Δ_{ℙ^n}^∨ = Δ(W_{ℙ^n}) ⊆ EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def mirrorSimplexPolytope (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  latticePolytope (mirrorSimplexVertices n)

/-- Definitional unfolding of `mirrorSimplexPolytope n`. -/
theorem mirrorSimplexPolytope_def (n : ℕ) :
    mirrorSimplexPolytope n = latticePolytope (mirrorSimplexVertices n) := rfl

private lemma inner_intToEuclidean_const_neg_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (intToEuclidean n (fun _ : Fin n ↦ (-1 : ℤ))) y = -∑ i : Fin n, y i := by
  rw [PiLp.inner_apply]; simp [Finset.sum_neg_distrib]

/-- Explicit half-space description of `batyrevPolar (fermatSimplexPolytope n)`:
`y ∈ Δ_{ℙ^n}^\circ ↔ (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1`. -/
theorem mem_batyrevPolar_fermatSimplexPolytope_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ batyrevPolar (fermatSimplexPolytope n) ↔
      (∀ i : Fin n, -1 ≤ y i) ∧ ∑ i : Fin n, y i ≤ 1 := by
  rw [fermatSimplexPolytope_def, mem_batyrevPolar_latticePolytope_iff]
  refine ⟨fun hy ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hy_ge, hy_sum⟩ v hv ↦ ?_⟩
  · have hi := hy (Pi.single i (1 : ℤ)) (mem_fermatSimplexVertices_iff.mpr (Or.inr ⟨i, rfl⟩))
    rwa [inner_intToEuclidean_single_one] at hi
  · have h0 := hy (fun _ ↦ (-1 : ℤ)) (mem_fermatSimplexVertices_iff.mpr (Or.inl rfl))
    rw [inner_intToEuclidean_const_neg_one] at h0; linarith
  · rcases mem_fermatSimplexVertices_iff.mp hv with rfl | ⟨i, rfl⟩
    · rw [inner_intToEuclidean_const_neg_one]; linarith
    · rw [inner_intToEuclidean_single_one]; exact hy_ge i

/-- **Fermat Simplex to Mirror Simplex Batyrev Polarity**: for `1 ≤ n`,
`batyrevPolar (fermatSimplexPolytope n) = mirrorSimplexPolytope n`. -/
@[simp, grind =] theorem batyrevPolar_fermatSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    batyrevPolar (fermatSimplexPolytope n) = mirrorSimplexPolytope n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨hy_ge, hy_sum⟩ := mem_batyrevPolar_fermatSimplexPolytope_iff.mp hy
    let μ : Option (Fin n) → ℝ :=
      Option.elim' (1 - ∑ j : Fin n, (y j + 1) / ((n : ℝ) + 1)) fun j ↦ (y j + 1) / ((n : ℝ) + 1)
    let z : Option (Fin n) → EuclideanSpace ℝ (Fin n) :=
      Option.elim' (intToEuclidean n fun _ ↦ -1) fun j ↦ intToEuclidean n (mirrorSimplexVertex j)
    have hμ_nonneg : ∀ k ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ μ k := by
      rintro (_ | j) _
      · dsimp [μ]; rw [← Finset.sum_div, Finset.sum_add_distrib, sub_nonneg, div_le_one hn1_pos]
        simp; linarith
      · dsimp [μ]; exact div_nonneg (by linarith [hy_ge j]) hn1_pos.le
    have hμ_sum : ∑ k : Option (Fin n), μ k = 1 := by rw [Fintype.sum_option]; dsimp [μ]; ring
    have hz_mem : ∀ k ∈ (Finset.univ : Finset (Option (Fin n))), z k ∈ mirrorSimplexPolytope n := by
      rintro (_ | j) _
      · exact intToEuclidean_mem_latticePolytope (mem_mirrorSimplexVertices_iff.mpr (Or.inl rfl))
      · exact intToEuclidean_mem_latticePolytope
          (mem_mirrorSimplexVertices_iff.mpr (Or.inr ⟨j, rfl⟩))
    have hcomb : ∑ k : Option (Fin n), μ k • z k ∈ mirrorSimplexPolytope n :=
      (convex_latticePolytope (mirrorSimplexVertices n)).sum_mem hμ_nonneg hμ_sum hz_mem
    have heq : ∑ k : Option (Fin n), μ k • z k = y := by
      ext i
      rw [Fintype.sum_option, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, finset_sum_smul_apply]
      dsimp [z, μ]
      have hcoord : (∑ j : Fin n, ((y j + 1) / ((n : ℝ) + 1)) * (mirrorSimplexVertex j i : ℝ)) =
          (y i + 1) - ∑ j : Fin n, (y j + 1) / ((n : ℝ) + 1) := by
        have hsplit : ∀ j : Fin n,
            (mirrorSimplexVertex j i : ℝ) = (if j = i then ((n : ℝ) + 1) else 0) - 1 := fun j ↦ by
          split_ifs with hji
          · subst hji; simp [mirrorSimplexVertex_apply_same]
          · simp [mirrorSimplexVertex_apply_of_ne (Ne.symm hji)]
        simp_rw [hsplit, mul_sub, mul_one, Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin n,
            ((y j + 1) / ((n : ℝ) + 1)) * (if j = i then ((n : ℝ) + 1) else 0) =
              if j = i then y i + 1 else 0 := fun j ↦ by
          split_ifs with hji
          · subst hji; exact div_mul_cancel₀ (y j + 1) hn1_pos.ne'
          · ring
        simp_rw [hterm]; simp [Finset.sum_ite_eq']
      rw [hcoord]; push_cast; ring
    rwa [heq] at hcomb
  · rw [mirrorSimplexPolytope_def, latticePolytope_def]
    refine convexHull_min ?_ (convex_batyrevPolar _)
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_batyrevPolar_fermatSimplexPolytope_iff]
    rcases mem_mirrorSimplexVertices_iff.mp (Finset.mem_coe.mp hw) with rfl | ⟨j, rfl⟩
    · refine ⟨fun _ ↦ by simp, ?_⟩
      have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp; linarith
    · refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij; rw [intToEuclidean_apply, mirrorSimplexVertex_apply_same, Int.cast_natCast]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        · simp [mirrorSimplexVertex_apply_of_ne hij]
      · have hsplit : ∀ i : Fin n, (intToEuclidean n (mirrorSimplexVertex j) i) =
            (if i = j then ((n : ℝ) + 1) else 0) - 1 := fun i ↦ by
          split_ifs with hij
          · subst hij; simp [mirrorSimplexVertex_apply_same]
          · simp [mirrorSimplexVertex_apply_of_ne hij]
        simp_rw [hsplit, Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq']

/-- For `1 ≤ n`, `y ∈ mirrorSimplexPolytope n` iff `∀ i, -1 ≤ y i` and `∑ i, y i ≤ 1`. -/
theorem mem_mirrorSimplexPolytope_iff {n : ℕ} (hn : 1 ≤ n) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ mirrorSimplexPolytope n ↔ (∀ i : Fin n, -1 ≤ y i) ∧ ∑ i : Fin n, y i ≤ 1 := by
  rw [← batyrevPolar_fermatSimplexPolytope hn, mem_batyrevPolar_fermatSimplexPolytope_iff]

/-- The origin `0` belongs to `fermatSimplexPolytope n` as the equal-weight barycenter of
`e_0, e_1, …, e_n`. -/
theorem zero_mem_fermatSimplexPolytope (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ fermatSimplexPolytope n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let μ : Option (Fin n) → ℝ := fun _ ↦ 1 / ((n : ℝ) + 1)
  let z : Option (Fin n) → EuclideanSpace ℝ (Fin n) :=
    Option.elim' (intToEuclidean n fun _ ↦ -1) fun i ↦ intToEuclidean n (Pi.single i 1)
  have hμ_nonneg : ∀ k ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ μ k :=
    fun _ _ ↦ div_nonneg zero_le_one hn1_pos.le
  have hμ_sum : ∑ k : Option (Fin n), μ k = 1 := by
    rw [Fintype.sum_option]
    simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1_pos.ne']; ring
  have hz_mem : ∀ k ∈ (Finset.univ : Finset (Option (Fin n))), z k ∈ fermatSimplexPolytope n := by
    rintro (_ | i) _
    · exact intToEuclidean_mem_latticePolytope (mem_fermatSimplexVertices_iff.mpr (Or.inl rfl))
    · exact intToEuclidean_mem_latticePolytope
        (mem_fermatSimplexVertices_iff.mpr (Or.inr ⟨i, rfl⟩))
  have hcomb : ∑ k : Option (Fin n), μ k • z k ∈ fermatSimplexPolytope n :=
    (convex_latticePolytope (fermatSimplexVertices n)).sum_mem hμ_nonneg hμ_sum hz_mem
  have heq : ∑ k : Option (Fin n), μ k • z k = 0 := by
    ext j
    rw [Fintype.sum_option, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      finset_sum_smul_apply]
    dsimp [z, μ]
    have hterm : ∀ i : Fin n,
        (1 / ((n : ℝ) + 1)) * ((Pi.single i (1 : ℤ) : Fin n → ℤ) j : ℝ) =
          if i = j then 1 / ((n : ℝ) + 1) else 0 := fun i ↦ by
      split_ifs with hij
      · subst hij; simp
      · simp [Pi.single_eq_of_ne (Ne.symm hij)]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast; ring
  rwa [heq] at hcomb

/-- **Mirror Simplex to Fermat Simplex Batyrev Polarity**: for `1 ≤ n`,
`batyrevPolar (mirrorSimplexPolytope n) = fermatSimplexPolytope n`. -/
@[simp, grind =] theorem batyrevPolar_mirrorSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    batyrevPolar (mirrorSimplexPolytope n) = fermatSimplexPolytope n := by
  rw [← batyrevPolar_fermatSimplexPolytope hn]
  exact batyrevPolar_batyrevPolar_of_isClosed_of_convex
    (isClosed_latticePolytope _) (convex_latticePolytope _) (zero_mem_fermatSimplexPolytope n)

/-- For `1 ≤ n`, the origin `0` lies in the interior of `mirrorSimplexPolytope n`. -/
theorem zero_mem_interior_mirrorSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (mirrorSimplexPolytope n) := by
  rw [← batyrevPolar_fermatSimplexPolytope hn]
  exact zero_mem_interior_batyrevPolar_of_isBounded (isBounded_latticePolytope _)

/-- For `1 ≤ n`, the origin `0` lies in the interior of `fermatSimplexPolytope n`. -/
theorem zero_mem_interior_fermatSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (fermatSimplexPolytope n) := by
  rw [← batyrevPolar_mirrorSimplexPolytope hn]
  exact zero_mem_interior_batyrevPolar_of_isBounded (isBounded_latticePolytope _)

/-- For `1 ≤ n`, the projective Fermat simplex `fermatSimplexPolytope n` is a reflexive lattice
polytope. -/
theorem isReflexivePolytope_fermatSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    IsReflexivePolytope (fermatSimplexPolytope n) := by
  refine ⟨isLatticePolytope_latticePolytope _, zero_mem_interior_fermatSimplexPolytope hn, ?_⟩
  rw [batyrevPolar_fermatSimplexPolytope hn]; exact isLatticePolytope_latticePolytope _

/-- For `1 ≤ n`, the mirror Fermat simplex `mirrorSimplexPolytope n` is a reflexive lattice
polytope. -/
theorem isReflexivePolytope_mirrorSimplexPolytope {n : ℕ} (hn : 1 ≤ n) :
    IsReflexivePolytope (mirrorSimplexPolytope n) := by
  rw [← batyrevPolar_fermatSimplexPolytope hn]
  exact (isReflexivePolytope_fermatSimplexPolytope hn).batyrevPolar

/-- Four-dimensional mirror Fermat simplex `Δ_{ℙ^4}^∨ ⊆ EuclideanSpace ℝ (Fin 4)` governing the
anticanonical quintic Calabi–Yau threefold Newton polytope in `ℙ^4`. -/
@[expose] noncomputable def quinticNewtonPolytope : Set (EuclideanSpace ℝ (Fin 4)) :=
  mirrorSimplexPolytope 4

/-- Definitional unfolding of `quinticNewtonPolytope`. -/
theorem quinticNewtonPolytope_def : quinticNewtonPolytope = mirrorSimplexPolytope 4 := rfl

/-- Four-dimensional projective Fermat simplex `Δ_{ℙ^4} ⊆ EuclideanSpace ℝ (Fin 4)` paired by
Batyrev polarity with `quinticNewtonPolytope` (modeling the Dwork orbifold mirror). -/
@[expose] noncomputable def quinticMirrorPolytope : Set (EuclideanSpace ℝ (Fin 4)) :=
  fermatSimplexPolytope 4

/-- Definitional unfolding of `quinticMirrorPolytope`. -/
theorem quinticMirrorPolytope_def : quinticMirrorPolytope = fermatSimplexPolytope 4 := rfl

/-- The Batyrev polar of `quinticNewtonPolytope` is `quinticMirrorPolytope`. -/
@[simp, grind =] theorem batyrevPolar_quinticNewtonPolytope :
    batyrevPolar quinticNewtonPolytope = quinticMirrorPolytope :=
  batyrevPolar_mirrorSimplexPolytope (by decide)

/-- The Batyrev polar of `quinticMirrorPolytope` is `quinticNewtonPolytope`. -/
@[simp, grind =] theorem batyrevPolar_quinticMirrorPolytope :
    batyrevPolar quinticMirrorPolytope = quinticNewtonPolytope :=
  batyrevPolar_fermatSimplexPolytope (by decide)

/-- The four-dimensional quintic anticanonical Newton polytope is reflexive. -/
theorem isReflexivePolytope_quinticNewtonPolytope : IsReflexivePolytope quinticNewtonPolytope :=
  isReflexivePolytope_mirrorSimplexPolytope (by decide)

/-- The four-dimensional quintic mirror simplex is reflexive. -/
theorem isReflexivePolytope_quinticMirrorPolytope : IsReflexivePolytope quinticMirrorPolytope :=
  isReflexivePolytope_fermatSimplexPolytope (by decide)

/-! ### Non-reflexive asymmetric lattice polytope witness in dimension `1` -/

/-- Vertex set `{-1, 2} ⊆ Fin 1 → ℤ` of the asymmetric lattice interval `[-1, 2]`. -/
@[expose] def asymmetricIntervalVertices : Finset (Fin 1 → ℤ) := {fun _ ↦ -1, fun _ ↦ 2}

/-- Definitional unfolding of `asymmetricIntervalVertices`. -/
theorem asymmetricIntervalVertices_def :
    asymmetricIntervalVertices = ({fun _ ↦ -1, fun _ ↦ 2} : Finset (Fin 1 → ℤ)) := rfl

/-- The asymmetric one-dimensional lattice interval
`Δ({-1, 2}) = [-1, 2] ⊆ EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def asymmetricIntervalPolytope : Set (EuclideanSpace ℝ (Fin 1)) :=
  latticePolytope asymmetricIntervalVertices

/-- Definitional unfolding of `asymmetricIntervalPolytope`. -/
theorem asymmetricIntervalPolytope_def :
    asymmetricIntervalPolytope = latticePolytope asymmetricIntervalVertices := rfl

/-- Coordinate characterization: `x ∈ asymmetricIntervalPolytope` iff `x 0 ∈ [-1, 2]`. -/
theorem mem_asymmetricIntervalPolytope_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ asymmetricIntervalPolytope ↔ x 0 ∈ Set.Icc (-1 : ℝ) 2 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hsub : intToEuclidean 1 '' (asymmetricIntervalVertices : Set (Fin 1 → ℤ)) ⊆
        {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 2} := by
      rintro _ ⟨v, hv, rfl⟩
      simp only [asymmetricIntervalVertices_def, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp <;> norm_num
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 2} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at *
      exact ⟨by nlinarith, by nlinarith⟩
    exact convexHull_min hsub hconv hx
  · let a : ℝ := (2 - x 0) / 3
    let b : ℝ := (x 0 + 1) / 3
    have ha : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
    have hab : a + b = 1 := by simp only [a, b]; ring
    have hv₁ : intToEuclidean 1 (fun _ ↦ -1) ∈ asymmetricIntervalPolytope :=
      intToEuclidean_mem_latticePolytope (by simp [asymmetricIntervalVertices_def])
    have hv₂ : intToEuclidean 1 (fun _ ↦ 2) ∈ asymmetricIntervalPolytope :=
      intToEuclidean_mem_latticePolytope (by simp [asymmetricIntervalVertices_def])
    have hmem := (convex_latticePolytope asymmetricIntervalVertices) hv₁ hv₂ ha hb hab
    have heq : a • intToEuclidean 1 (fun _ ↦ -1) + b • intToEuclidean 1 (fun _ ↦ 2) = x := by
      ext i; fin_cases i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply, a, b]
      push_cast; ring
    rwa [heq] at hmem

/-- The origin `0` lies in the interior of `asymmetricIntervalPolytope`. -/
theorem zero_mem_interior_asymmetricIntervalPolytope :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior asymmetricIntervalPolytope := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
  obtain ⟨h1, h2⟩ := abs_lt.mp (hy0.trans_lt hy)
  exact mem_asymmetricIntervalPolytope_iff.mpr ⟨by linarith, by linarith⟩

/-- The nonzero lattice point `ι_1(1)` also lies in the interior of `asymmetricIntervalPolytope`. -/
theorem one_mem_interior_asymmetricIntervalPolytope :
    intToEuclidean 1 (fun _ ↦ 1) ∈ interior asymmetricIntervalPolytope := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy0 : |(y - intToEuclidean 1 (fun _ ↦ 1)) 0| ≤ ‖y - intToEuclidean 1 (fun _ ↦ 1)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - intToEuclidean 1 (fun _ ↦ 1)) 0
  have hlt : |y 0 - 1| < 1 / 2 := by simpa using hy0.trans_lt hy
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  exact mem_asymmetricIntervalPolytope_iff.mpr ⟨by linarith, by linarith⟩

/-- Explicit Batyrev polar of `asymmetricIntervalPolytope`: `batyrevPolar ([-1, 2]) = [-1/2, 1]`. -/
theorem batyrevPolar_asymmetricIntervalPolytope :
    batyrevPolar asymmetricIntervalPolytope =
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (-1 / 2 : ℝ) 1} := by
  rw [asymmetricIntervalPolytope_def]; ext y; rw [mem_batyrevPolar_latticePolytope_iff]
  simp only [asymmetricIntervalVertices_def, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, PiLp.inner_apply, Fin.sum_univ_one, intToEuclidean_apply,
    RCLike.inner_apply, conj_trivial, mem_ofPred_eq, Set.mem_Icc]
  push_cast
  exact ⟨fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
    fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩

/-- **Non-Reflexivity of `Δ({-1, 2})`**: the lattice interval `[-1, 2]` contains `0` in its
interior yet fails to be reflexive. -/
theorem not_isReflexivePolytope_asymmetricIntervalPolytope :
    ¬ IsReflexivePolytope asymmetricIntervalPolytope := fun hrefl ↦ by
  have h0 := hrefl.intToEuclidean_mem_interior_iff.mp one_mem_interior_asymmetricIntervalPolytope
  have h10 : (1 : ℤ) = 0 := congrArg (fun f ↦ f 0) h0
  omega

/-- Positive `[Nontrivial]` witness: a reflexive polytope in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isReflexivePolytope_fin_two :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)), IsReflexivePolytope P :=
  ⟨hypercubePolytope 2, isReflexivePolytope_hypercubePolytope (by decide)⟩

/-- Negative `[Nontrivial]` witness: an origin-interior lattice polytope in dimension `1` that is
not reflexive. -/
theorem exists_isLatticePolytope_zero_mem_interior_not_isReflexivePolytope :
    ∃ P : Set (EuclideanSpace ℝ (Fin 1)),
      IsLatticePolytope P ∧ 0 ∈ interior P ∧ ¬ IsReflexivePolytope P :=
  ⟨asymmetricIntervalPolytope, isLatticePolytope_latticePolytope _,
    zero_mem_interior_asymmetricIntervalPolytope,
    not_isReflexivePolytope_asymmetricIntervalPolytope⟩

end CanonicalFamilies

end AlgebraicGeometry
