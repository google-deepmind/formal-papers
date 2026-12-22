/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spatial Hypercubes, Abstract Cluster Trees, and Dyadic Bisection Trees

Foundational geometric and combinatorial infrastructure for hierarchical
($\mathcal{H}$-matrix and multipole) cluster trees on point clouds in `EuclideanSpace ℝ (Fin d)`:

1. **Hypercubes, admissibility, and spatial bisection (`ClusterTree.Box`,
   `ClusterTree.gridCoord`)**:
   - Axis-aligned closed hyperboxes `Box d` with lower/upper corners `lo hi : Fin d → ℝ`, set
     realization `Box.toSet`, Euclidean diameter `Box.diam`, inter-box distance `Box.dist`, uniform
     hypercubes `Box.cube`, and $\eta$-admissibility `Box.IsAdmissible`.
   - Exact metric bridges (`norm_sub_le_diam_of_mem`, `dist_le_norm_sub_of_mem`,
     `exists_mem_dist_eq`, `exists_mem_norm_sub_eq_diam`), symmetry/self-non-admissibility lemmas,
     and recursive $2^d$-ary spatial bisection (`Box.bisectChild`, `Box.bisectMem`,
     `Box.iterBisect`, `Box.iterBisectMem`) with exact partition uniqueness, diameter halving,
     explicit dyadic grid coordinates `gridCoord`, and injectivity.
2. **Abstract cluster trees (`ClusterTree.Tree`)**:
   - Finite rooted tree structure `ClusterTree.Tree ι Node` with parent/children relations, levels,
     disjoint child index sets, and hierarchical index-set union axioms, together with
     `ClusterTree.Tree.leaves`, `ClusterTree.Tree.disjoint_indexSet_of_same_level`, and
     `ClusterTree.Tree.sum_card_indexSet_at_level`.
3. **Concrete spatial bisection cluster tree (`ClusterTree.DyadicNode`,
   `ClusterTree.bisectClusterTree`)**:
   - Bounded-depth dyadic tree nodes `DyadicNode d lmax` with `Fintype`, `DecidableEq`, and
     `ancestor` API, realizing `bisectClusterTree lmax X B` as a `ClusterTree.Tree` with exact
     level and leaf counts, full-level cardinality conservation, and point-in-box containment
     `mem_boxOf_of_mem_indexSet`.
4. **Nontrivial 2D witnesses**:
   - Positive and negative witnesses on `d = 2, n = 4, lmax = 1` in `[0, 1]^2` verifying exact
     quadrant partitioning, leaf counts, admissibility separation, touching-box non-admissibility,
     and boundary-point sharpness.

## Main declarations

* `ClusterTree.Box`, `ClusterTree.Box.toSet`, `ClusterTree.Box.diam`, `ClusterTree.Box.dist`,
  `ClusterTree.Box.cube`, `ClusterTree.Box.IsAdmissible`,
  `ClusterTree.Box.norm_sub_le_diam_of_mem`, `ClusterTree.Box.dist_le_norm_sub_of_mem`,
  `ClusterTree.Box.exists_mem_dist_eq`, `ClusterTree.Box.exists_mem_norm_sub_eq_diam`,
  `ClusterTree.Box.isAdmissible_comm`, `ClusterTree.Box.not_isAdmissible_self_of_diam_pos`.
* `ClusterTree.Box.bisectChild`, `ClusterTree.Box.bisectMem`, `ClusterTree.Box.iterBisect`,
  `ClusterTree.Box.iterBisectMem`, `ClusterTree.Box.existsUnique_iterBisectMem`,
  `ClusterTree.Box.iterBisectMem_implies_mem_toSet`, `ClusterTree.Box.diam_iterBisect`,
  `ClusterTree.gridCoord`, `ClusterTree.gridCoord_lt`, `ClusterTree.gridCoord_injective`,
  `ClusterTree.Box.iterBisect_cube_lo`, `ClusterTree.Box.iterBisect_cube_hi`.
* `ClusterTree.Tree`, `ClusterTree.Tree.leaves`, `ClusterTree.Tree.mem_leaves_iff`,
  `ClusterTree.Tree.disjoint_indexSet_of_same_level`,
  `ClusterTree.Tree.sum_card_indexSet_at_level`.
* `ClusterTree.DyadicNode`, `ClusterTree.DyadicNode.ancestor`, `ClusterTree.DyadicNode.boxOf`,
  `ClusterTree.bisectParent`, `ClusterTree.bisectChildren`, `ClusterTree.bisectIndexSet`,
  `ClusterTree.bisectClusterTree`, `ClusterTree.card_dyadicNode_at_level`,
  `ClusterTree.card_dyadicNode`, `ClusterTree.leaves_bisectClusterTree`,
  `ClusterTree.card_leaves_bisectClusterTree`,
  `ClusterTree.sum_card_indexSet_at_level_bisectClusterTree`,
  `ClusterTree.mem_boxOf_of_mem_indexSet`.

## References

* Abraham Khan, Chao Chen, Vishwas Rao, Arvind K. Saibaba, *Parametric Hierarchical Matrix
  Approximations to Kernel Matrices*, arXiv:2511.03109 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ClusterTree

/-! ### 1. Hypercubes, Metric Bridges, Admissibility, and Spatial Bisection -/

/-- Axis-aligned closed hyperbox $\prod_{i=0}^{d-1} [\mathrm{lo}_i, \mathrm{hi}_i]$ in
$\mathbb{R}^d$. -/
@[ext]
structure Box (d : ℕ) where
  /-- Lower coordinate endpoint in each dimension. -/
  lo : Fin d → ℝ
  /-- Upper coordinate endpoint in each dimension. -/
  hi : Fin d → ℝ
  /-- Coordinatewise ordering `lo i ≤ hi i`. -/
  le : ∀ i, lo i ≤ hi i

namespace Box

section BasicGeometry

/-- Closed Euclidean subset of `EuclideanSpace ℝ (Fin d)` enclosed by `B`. -/
def toSet {d : ℕ} (B : Box d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i}

/-- Definitional expansion of `Box.toSet`. -/
theorem toSet_def {d : ℕ} (B : Box d) :
    B.toSet = {x : EuclideanSpace ℝ (Fin d) | ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i} := rfl

@[simp, grind =]
theorem mem_toSet {d : ℕ} {B : Box d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i := Iff.rfl

/-- Euclidean diameter
$\mathrm{diam}(B) = \sqrt{\sum_{i=0}^{d-1} (\mathrm{hi}_i - \mathrm{lo}_i)^2}$. -/
def diam {d : ℕ} (B : Box d) : ℝ := Real.sqrt (∑ i : Fin d, (B.hi i - B.lo i) ^ 2)

/-- Definitional expansion of `Box.diam`. -/
theorem diam_def {d : ℕ} (B : Box d) :
    B.diam = Real.sqrt (∑ i : Fin d, (B.hi i - B.lo i) ^ 2) := rfl

@[simp]
theorem diam_nonneg {d : ℕ} (B : Box d) : 0 ≤ B.diam := Real.sqrt_nonneg _

/-- Euclidean distance between two axis-aligned boxes `B₁` and `B₂`:
$\sqrt{\sum_i (\max(0, \mathrm{lo}_{1,i} - \mathrm{hi}_{2,i})^2
  + \max(0, \mathrm{lo}_{2,i} - \mathrm{hi}_{1,i})^2)}$. -/
def dist {d : ℕ} (B₁ B₂ : Box d) : ℝ :=
  Real.sqrt (∑ i : Fin d,
    ((max 0 (B₁.lo i - B₂.hi i)) ^ 2 + (max 0 (B₂.lo i - B₁.hi i)) ^ 2))

/-- Definitional expansion of `Box.dist`. -/
theorem dist_def {d : ℕ} (B₁ B₂ : Box d) :
    B₁.dist B₂ = Real.sqrt (∑ i : Fin d,
      ((max 0 (B₁.lo i - B₂.hi i)) ^ 2 + (max 0 (B₂.lo i - B₁.hi i)) ^ 2)) := rfl

@[simp]
theorem dist_nonneg {d : ℕ} (B₁ B₂ : Box d) : 0 ≤ B₁.dist B₂ := Real.sqrt_nonneg _

/-- Symmetry of inter-box Euclidean distance. -/
theorem dist_comm {d : ℕ} (B₁ B₂ : Box d) : B₁.dist B₂ = B₂.dist B₁ := by
  simp only [dist_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _

@[simp, grind =]
theorem dist_self {d : ℕ} (B : Box d) : B.dist B = 0 := by
  rw [dist_def]
  have hsum : ∑ i : Fin d,
      ((max 0 (B.lo i - B.hi i)) ^ 2 + (max 0 (B.lo i - B.hi i)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hle : B.lo i - B.hi i ≤ 0 := sub_nonpos.mpr (B.le i)
      simp [max_eq_left hle]
  simp [hsum]

/-- Uniform $d$-dimensional hypercube $[\alpha, \beta]^d$. -/
def cube (α β : ℝ) (h : α ≤ β) (d : ℕ) : Box d where
  lo := fun _ ↦ α
  hi := fun _ ↦ β
  le := fun _ ↦ h

@[simp, grind =]
theorem cube_lo (α β : ℝ) (h : α ≤ β) (d : ℕ) (i : Fin d) :
    (Box.cube α β h d).lo i = α := rfl

@[simp, grind =]
theorem cube_hi (α β : ℝ) (h : α ≤ β) (d : ℕ) (i : Fin d) :
    (Box.cube α β h d).hi i = β := rfl

/-- Diameter of the uniform hypercube $[\alpha, \beta]^d$ is $\sqrt{d}(\beta - \alpha)$. -/
theorem diam_cube (α β : ℝ) (h : α ≤ β) (d : ℕ) :
    (Box.cube α β h d).diam = Real.sqrt d * (β - α) := by
  rw [diam_def]
  simp only [cube_hi, cube_lo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (sub_nonneg.mpr h)]

/-- Standard $\eta$-admissibility condition
$\max(\mathrm{diam}(B_1), \mathrm{diam}(B_2)) \le \eta\,\mathrm{dist}(B_1, B_2)$. -/
def IsAdmissible {d : ℕ} (η : ℝ) (B₁ B₂ : Box d) : Prop :=
  max B₁.diam B₂.diam ≤ η * B₁.dist B₂

/-- Definitional expansion of `Box.IsAdmissible`. -/
theorem isAdmissible_def {d : ℕ} (η : ℝ) (B₁ B₂ : Box d) :
    Box.IsAdmissible η B₁ B₂ = (max B₁.diam B₂.diam ≤ η * B₁.dist B₂) := rfl

@[simp, grind =]
theorem isAdmissible_iff {d : ℕ} (η : ℝ) (B₁ B₂ : Box d) :
    Box.IsAdmissible η B₁ B₂ ↔ max B₁.diam B₂.diam ≤ η * B₁.dist B₂ := Iff.rfl

/-- Symmetry of box $\eta$-admissibility. -/
theorem isAdmissible_comm {d : ℕ} (η : ℝ) (B₁ B₂ : Box d) :
    Box.IsAdmissible η B₁ B₂ ↔ Box.IsAdmissible η B₂ B₁ := by
  rw [isAdmissible_iff, isAdmissible_iff, max_comm, dist_comm]

/-- A box of strictly positive diameter is never $\eta$-admissible with itself. -/
theorem not_isAdmissible_self_of_diam_pos {d : ℕ} (η : ℝ) {B : Box d} (h : 0 < B.diam) :
    ¬ Box.IsAdmissible η B B := by
  rw [isAdmissible_iff, max_self, dist_self, mul_zero]
  exact not_le_of_gt h

/-- Monotonicity of box admissibility with respect to the admissibility parameter `η`. -/
theorem isAdmissible_mono_eta {d : ℕ} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {B₁ B₂ : Box d}
    (hadm : Box.IsAdmissible η₁ B₁ B₂) : Box.IsAdmissible η₂ B₁ B₂ := by
  rw [isAdmissible_iff] at hadm ⊢
  exact hadm.trans (mul_le_mul_of_nonneg_right hη (dist_nonneg B₁ B₂))

end BasicGeometry

section MetricBridges

private lemma euclideanSpace_norm_sub_eq_sqrt_sum {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ = Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.dist_eq, sq_abs]

/-- Any two points inside `B.toSet` have Euclidean distance at most `B.diam`. -/
theorem norm_sub_le_diam_of_mem {d : ℕ} {B : Box d} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B.toSet) (hy : y ∈ B.toSet) : ‖x - y‖ ≤ B.diam := by
  rw [euclideanSpace_norm_sub_eq_sqrt_sum, diam_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := hx i
  have hyi := hy i
  have habs : |x i - y i| ≤ B.hi i - B.lo i := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsq : |x i - y i| ^ 2 ≤ (B.hi i - B.lo i) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs] using hsq

/-- The Euclidean distance between any two points `x ∈ B₁.toSet` and `y ∈ B₂.toSet` is bounded
below by `B₁.dist B₂`. -/
theorem dist_le_norm_sub_of_mem {d : ℕ} {B₁ B₂ : Box d} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B₁.toSet) (hy : y ∈ B₂.toSet) : B₁.dist B₂ ≤ ‖x - y‖ := by
  rw [dist_def, euclideanSpace_norm_sub_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := hx i
  have hyi := hy i
  rcases le_or_gt (B₁.lo i - B₂.hi i) 0 with h1 | h1
  · rw [max_eq_left h1, sq, mul_zero, zero_add]
    rcases le_or_gt (B₂.lo i - B₁.hi i) 0 with h2 | h2
    · rw [max_eq_left h2, sq, mul_zero]
      exact sq_nonneg _
    · rw [max_eq_right h2.le]
      have hsq : (B₂.lo i - B₁.hi i) ^ 2 ≤ (y i - x i) ^ 2 :=
        pow_le_pow_left₀ h2.le (by linarith) 2
      simpa [sub_sq] using by linarith
  · have h2 : B₂.lo i - B₁.hi i ≤ 0 := by linarith [B₁.le i, B₂.le i]
    rw [max_eq_right h1.le, max_eq_left h2, zero_pow two_ne_zero, add_zero]
    exact pow_le_pow_left₀ h1.le (by linarith) 2

/-- The inter-box distance `B₁.dist B₂` is attained by a pair of points `(x, y)` in `B₁ × B₂`. -/
theorem exists_mem_dist_eq {d : ℕ} (B₁ B₂ : Box d) :
    ∃ x ∈ B₁.toSet, ∃ y ∈ B₂.toSet, ‖x - y‖ = B₁.dist B₂ := by
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ min (B₁.hi i) (max (B₁.lo i) (B₂.lo i))
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ min (B₂.hi i) (max (B₂.lo i) (B₁.lo i))
  refine ⟨x, fun i ↦ ⟨le_min (B₁.le i) (le_max_left _ _), min_le_left _ _⟩,
    y, fun i ↦ ⟨le_min (B₂.le i) (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  rw [euclideanSpace_norm_sub_eq_sqrt_sum, dist_def]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (min (B₁.hi i) (max (B₁.lo i) (B₂.lo i)) -
      min (B₂.hi i) (max (B₂.lo i) (B₁.lo i))) ^ 2 =
    (max 0 (B₁.lo i - B₂.hi i)) ^ 2 + (max 0 (B₂.lo i - B₁.hi i)) ^ 2
  have h1 := B₁.le i
  have h2 := B₂.le i
  rcases le_total (B₂.hi i) (B₁.lo i) with hA | hA
  · rw [max_eq_left (h2.trans hA), min_eq_right h1, max_eq_right (h2.trans hA), min_eq_left hA,
      max_eq_right (sub_nonneg.mpr hA), max_eq_left (sub_nonpos.mpr (h2.trans (hA.trans h1)))]
    ring
  · rcases le_total (B₁.hi i) (B₂.lo i) with hB | hB
    · rw [max_eq_right (h1.trans hB), min_eq_left hB, max_eq_left (h1.trans hB), min_eq_right h2,
        max_eq_left (sub_nonpos.mpr hA), max_eq_right (sub_nonneg.mpr hB)]
      ring
    · rw [min_eq_right (max_le h1 hB), min_eq_right (max_le h2 hA), max_comm (B₂.lo i),
        max_eq_left (sub_nonpos.mpr hA), max_eq_left (sub_nonpos.mpr hB)]
      ring

/-- The diameter `B.diam` is attained by the opposite corners `B.lo` and `B.hi` of `B`. -/
theorem exists_mem_norm_sub_eq_diam {d : ℕ} (B : Box d) :
    ∃ x ∈ B.toSet, ∃ y ∈ B.toSet, ‖x - y‖ = B.diam := by
  refine ⟨WithLp.toLp 2 B.lo, fun i ↦ ⟨le_rfl, B.le i⟩,
    WithLp.toLp 2 B.hi, fun i ↦ ⟨B.le i, le_rfl⟩, ?_⟩
  rw [euclideanSpace_norm_sub_eq_sqrt_sum, diam_def]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (B.lo i - B.hi i) ^ 2 = (B.hi i - B.lo i) ^ 2
  ring

/-- Boxes at strictly positive distance are disjoint. -/
theorem disjoint_toSet_of_dist_pos {d : ℕ} {B₁ B₂ : Box d} (h : 0 < B₁.dist B₂) :
    Disjoint B₁.toSet B₂.toSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hle := dist_le_norm_sub_of_mem hx₁ hx₂
  rw [sub_self, norm_zero] at hle
  linarith

end MetricBridges

section SpatialBisection

/-- Bisects `B` along all `d` coordinates according to the binary choice `c : Fin d → Fin 2`
(`0` chooses the lower half `[lo, (lo + hi) / 2]`, `1` chooses the upper half
`[(lo + hi) / 2, hi]`). -/
def bisectChild {d : ℕ} (B : Box d) (c : Fin d → Fin 2) : Box d where
  lo i := if c i = 0 then B.lo i else (B.lo i + B.hi i) / 2
  hi i := if c i = 0 then (B.lo i + B.hi i) / 2 else B.hi i
  le i := by split_ifs <;> linarith [B.le i]

@[simp, grind =]
theorem bisectChild_lo {d : ℕ} (B : Box d) (c : Fin d → Fin 2) (i : Fin d) :
    (B.bisectChild c).lo i = if c i = 0 then B.lo i else (B.lo i + B.hi i) / 2 :=
  rfl

@[simp, grind =]
theorem bisectChild_hi {d : ℕ} (B : Box d) (c : Fin d → Fin 2) (i : Fin d) :
    (B.bisectChild c).hi i = if c i = 0 then (B.lo i + B.hi i) / 2 else B.hi i :=
  rfl

/-- Every child box is contained in its parent box. -/
theorem bisectChild_toSet_subset {d : ℕ} (B : Box d) (c : Fin d → Fin 2) :
    (B.bisectChild c).toSet ⊆ B.toSet := by
  intro x hx i
  have hxi := hx i
  simp only [bisectChild_lo, bisectChild_hi] at hxi
  split_ifs at hxi <;> exact ⟨by linarith [B.le i], by linarith [B.le i]⟩

/-- Bisecting a box halves its Euclidean diameter. -/
theorem diam_bisectChild {d : ℕ} (B : Box d) (c : Fin d → Fin 2) :
    (B.bisectChild c).diam = B.diam / 2 := by
  rw [diam_def, diam_def]
  have hsum : ∑ i : Fin d, ((B.bisectChild c).hi i - (B.bisectChild c).lo i) ^ 2 =
      (∑ i : Fin d, (B.hi i - B.lo i) ^ 2) / 2 ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [bisectChild_hi, bisectChild_lo]
    split_ifs <;> ring
  rw [hsum, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq zero_le_two]

/-- Half-open partition membership predicate for the child `c` of `B`:
`[lo, (lo + hi)/2)` when `c i = 0`, and `[(lo + hi)/2, hi]` when `c i = 1`. -/
def bisectMem {d : ℕ} (B : Box d) (c : Fin d → Fin 2) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d,
    if c i = 0 then B.lo i ≤ x i ∧ x i < (B.lo i + B.hi i) / 2
    else (B.lo i + B.hi i) / 2 ≤ x i ∧ x i ≤ B.hi i

/-- Definitional expansion of `Box.bisectMem`. -/
theorem bisectMem_def {d : ℕ} (B : Box d) (c : Fin d → Fin 2) (x : EuclideanSpace ℝ (Fin d)) :
    B.bisectMem c x = (∀ i : Fin d,
      if c i = 0 then B.lo i ≤ x i ∧ x i < (B.lo i + B.hi i) / 2
      else (B.lo i + B.hi i) / 2 ≤ x i ∧ x i ≤ B.hi i) :=
  rfl

/-- Partition membership in a child implies membership in the parent box `B.toSet`. -/
theorem bisectMem_implies_mem_toSet {d : ℕ} {B : Box d} {c : Fin d → Fin 2}
    {x : EuclideanSpace ℝ (Fin d)} (h : B.bisectMem c x) : x ∈ B.toSet := by
  intro i
  have hi := h i
  split_ifs at hi
  · exact ⟨hi.1, hi.2.le.trans (by linarith [B.le i])⟩
  · exact ⟨(by linarith [B.le i] : B.lo i ≤ (B.lo i + B.hi i) / 2).trans hi.1, hi.2⟩

/-- Partition membership in a child implies membership in the closed child box. -/
theorem bisectMem_implies_mem_bisectChild {d : ℕ} {B : Box d} {c : Fin d → Fin 2}
    {x : EuclideanSpace ℝ (Fin d)} (h : B.bisectMem c x) : x ∈ (B.bisectChild c).toSet := by
  intro i
  have hi := h i
  simp only [bisectChild_lo, bisectChild_hi]
  split_ifs at hi ⊢
  · exact ⟨hi.1, hi.2.le⟩
  · exact hi

/-- Every point `x ∈ B.toSet` lies in `B.bisectMem c x` for a unique child choice `c`. -/
theorem existsUnique_bisectMem {d : ℕ} {B : Box d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B.toSet) : ∃! c : Fin d → Fin 2, B.bisectMem c x := by
  classical
  refine ⟨fun i ↦ if x i < (B.lo i + B.hi i) / 2 then 0 else 1, fun i ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hlt : x i < (B.lo i + B.hi i) / 2
    · have hc : (if x i < (B.lo i + B.hi i) / 2 then (0 : Fin 2) else 1) = 0 := by simp [hlt]
      dsimp only; simp only [hc, ↓reduceIte]; exact ⟨(hx i).1, hlt⟩
    · have hc : (if x i < (B.lo i + B.hi i) / 2 then (0 : Fin 2) else 1) = 1 := by simp [hlt]
      dsimp only; simp only [hc, ↓reduceIte, one_ne_zero]; exact ⟨not_lt.mp hlt, (hx i).2⟩
  · funext i
    have hci := hc i
    by_cases hlt : x i < (B.lo i + B.hi i) / 2
    · simp only [hlt, ↓reduceIte]
      by_contra hne
      have hne_val : (c i).val ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hlt2 := (c i).isLt
      have h1 : c i = 1 := Fin.ext (by omega)
      simp only [h1, one_ne_zero, ↓reduceIte] at hci
      linarith [hci.1]
    · simp only [hlt, ↓reduceIte]
      by_contra hne
      have hne_val : (c i).val ≠ 1 := fun h ↦ hne (Fin.ext h)
      have hlt2 := (c i).isLt
      have h0 : c i = 0 := Fin.ext (by omega)
      simp only [h0, ↓reduceIte] at hci
      exact hlt hci.2

/-- Iterated dyadic bisection of `B` along a path `p : Fin l → (Fin d → Fin 2)` of depth `l`. -/
def iterBisect {d : ℕ} (B : Box d) : {l : ℕ} → (Fin l → (Fin d → Fin 2)) → Box d
  | 0, _ => B
  | _ + 1, p => (B.bisectChild (p 0)).iterBisect (fun j ↦ p j.succ)

@[simp, grind =]
theorem iterBisect_zero {d : ℕ} (B : Box d) (p : Fin 0 → (Fin d → Fin 2)) :
    B.iterBisect p = B := rfl

/-- Unfolding `Box.iterBisect` at a successor depth. -/
theorem iterBisect_succ {d : ℕ} (B : Box d) {l : ℕ} (p : Fin (l + 1) → (Fin d → Fin 2)) :
    B.iterBisect p = (B.bisectChild (p 0)).iterBisect (fun j ↦ p j.succ) := rfl

private lemma tail_snoc {α : Type*} {l : ℕ} (p : Fin (l + 1) → α) (c : α) :
    (fun j : Fin (l + 1) ↦ (Fin.snoc (α := fun _ ↦ α) p c) j.succ) =
      Fin.snoc (α := fun _ ↦ α) (fun j : Fin l ↦ p j.succ) c := by
  funext j
  by_cases hj : j.val < l
  · let j' : Fin l := ⟨j.val, hj⟩
    have h1 : (Fin.snoc (α := fun _ ↦ α) p c) j.succ = p j'.succ := by
      rw [show j.succ = j'.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    have h2 : (Fin.snoc (α := fun _ ↦ α) (fun k : Fin l ↦ p k.succ) c) j = p j'.succ := by
      rw [show j = j'.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    exact h1.trans h2.symm
  · have hjl : j.val = l := by omega
    have h1 : (Fin.snoc (α := fun _ ↦ α) p c) j.succ = c := by
      rw [show j.succ = Fin.last (l + 1) from Fin.ext (by simp [hjl]), Fin.snoc_last]
    have h2 : (Fin.snoc (α := fun _ ↦ α) (fun k : Fin l ↦ p k.succ) c) j = c := by
      rw [show j = Fin.last l from Fin.ext hjl, Fin.snoc_last]
    exact h1.trans h2.symm

@[simp, grind =]
theorem iterBisect_snoc {d : ℕ} (B : Box d) {l : ℕ} (p : Fin l → (Fin d → Fin 2))
    (c : Fin d → Fin 2) :
    B.iterBisect (Fin.snoc p c) = (B.iterBisect p).bisectChild c := by
  induction l generalizing B with
  | zero =>
    rw [iterBisect_succ, iterBisect_zero, iterBisect_zero,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ l ih =>
    have h0 : (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) p c) 0 = p 0 := by simp
    rw [iterBisect_succ, h0, tail_snoc, ih (B.bisectChild (p 0))]
    rfl

/-- Every iterated bisection box `B.iterBisect p` is contained in `B.toSet`. -/
theorem iterBisect_toSet_subset {d : ℕ} (B : Box d) {l : ℕ} (p : Fin l → (Fin d → Fin 2)) :
    (B.iterBisect p).toSet ⊆ B.toSet := by
  induction l generalizing B with
  | zero => exact Set.Subset.rfl
  | succ l ih =>
    rw [iterBisect_succ]
    exact (ih (B.bisectChild (p 0)) _).trans (B.bisectChild_toSet_subset (p 0))

/-- Iterated bisection of depth `l` divides diameter by `2 ^ l`. -/
theorem diam_iterBisect {d : ℕ} (B : Box d) {l : ℕ} (p : Fin l → (Fin d → Fin 2)) :
    (B.iterBisect p).diam = B.diam / 2 ^ l := by
  induction l generalizing B with
  | zero => simp
  | succ l ih =>
    rw [iterBisect_succ, ih (B.bisectChild (p 0)), diam_bisectChild, div_div, pow_succ']

/-- Exact half-open partition membership predicate along a bisection path `p` of depth `l`. -/
def iterBisectMem {d : ℕ} (B : Box d) :
    {l : ℕ} → (Fin l → (Fin d → Fin 2)) → EuclideanSpace ℝ (Fin d) → Prop
  | 0, _, x => x ∈ B.toSet
  | _ + 1, p, x =>
    B.bisectMem (p 0) x ∧ (B.bisectChild (p 0)).iterBisectMem (fun j ↦ p j.succ) x

@[simp, grind =]
theorem iterBisectMem_zero {d : ℕ} (B : Box d) (p : Fin 0 → (Fin d → Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) : B.iterBisectMem p x ↔ x ∈ B.toSet :=
  Iff.rfl

/-- Unfolding `Box.iterBisectMem` at a successor depth. -/
theorem iterBisectMem_succ {d : ℕ} (B : Box d) {l : ℕ} (p : Fin (l + 1) → (Fin d → Fin 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    B.iterBisectMem p x ↔
      B.bisectMem (p 0) x ∧ (B.bisectChild (p 0)).iterBisectMem (fun j ↦ p j.succ) x :=
  Iff.rfl

@[simp, grind =]
theorem iterBisectMem_snoc {d : ℕ} (B : Box d) {l : ℕ} (p : Fin l → (Fin d → Fin 2))
    (c : Fin d → Fin 2) (x : EuclideanSpace ℝ (Fin d)) :
    B.iterBisectMem (Fin.snoc p c) x ↔
      B.iterBisectMem p x ∧ (B.iterBisect p).bisectMem c x := by
  induction l generalizing B with
  | zero =>
    rw [iterBisectMem_succ, iterBisectMem_zero, iterBisectMem_zero, iterBisect_zero,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    exact ⟨fun h ↦ ⟨bisectMem_implies_mem_toSet h.1, h.1⟩,
      fun h ↦ ⟨h.2, bisectMem_implies_mem_bisectChild h.2⟩⟩
  | succ l ih =>
    have h0 : (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) p c) 0 = p 0 := by simp
    conv_lhs => rw [iterBisectMem_succ, h0, tail_snoc, ih (B.bisectChild (p 0))]
    rw [iterBisectMem_succ, iterBisect_succ, and_assoc]

/-- Partition membership at any depth `l` implies membership in the root box `B.toSet`. -/
theorem iterBisectMem_implies_mem_toSet {d : ℕ} {B : Box d} {l : ℕ}
    {p : Fin l → (Fin d → Fin 2)} {x : EuclideanSpace ℝ (Fin d)}
    (h : B.iterBisectMem p x) : x ∈ B.toSet := by
  cases l with
  | zero => exact h
  | succ _ => exact bisectMem_implies_mem_toSet h.1

/-- Partition membership along `p` implies membership in the closed sub-box `B.iterBisect p`. -/
theorem iterBisectMem_implies_mem_iterBisect {d : ℕ} {B : Box d} {l : ℕ}
    {p : Fin l → (Fin d → Fin 2)} {x : EuclideanSpace ℝ (Fin d)}
    (h : B.iterBisectMem p x) : x ∈ (B.iterBisect p).toSet := by
  induction l generalizing B with
  | zero => exact h
  | succ _ ih => exact ih h.2

/-- Partition membership is inherited by every prefix of a bisection path. -/
theorem iterBisectMem_prefix {d : ℕ} {B : Box d} {k l : ℕ} (hk : k ≤ l)
    {p : Fin l → (Fin d → Fin 2)} {x : EuclideanSpace ℝ (Fin d)}
    (h : B.iterBisectMem p x) :
    B.iterBisectMem (fun j : Fin k ↦ p (Fin.castLE hk j)) x := by
  induction k generalizing l B with
  | zero => exact iterBisectMem_implies_mem_toSet h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [iterBisectMem_succ] at h ⊢
      exact ⟨h.1, ih (Nat.le_of_succ_le_succ hk) h.2⟩

/-- Sub-box nesting under path prefix truncation. -/
theorem iterBisect_toSet_subset_prefix {d : ℕ} (B : Box d) {k l : ℕ} (hk : k ≤ l)
    (p : Fin l → (Fin d → Fin 2)) :
    (B.iterBisect p).toSet ⊆ (B.iterBisect (fun j : Fin k ↦ p (Fin.castLE hk j))).toSet := by
  induction k generalizing l B with
  | zero => exact B.iterBisect_toSet_subset p
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [iterBisect_succ, iterBisect_succ]
      exact ih (B.bisectChild (p 0)) (Nat.le_of_succ_le_succ hk) (fun j ↦ p j.succ)

/-- Every point `x ∈ B.toSet` belongs to the half-open cell `B.iterBisectMem p x` for a unique
length-`l` bisection path `p`. -/
theorem existsUnique_iterBisectMem {d : ℕ} {B : Box d} (l : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B.toSet) : ∃! p : Fin l → (Fin d → Fin 2), B.iterBisectMem p x := by
  induction l generalizing B with
  | zero => exact ⟨Fin.elim0, hx, fun q _ ↦ funext fun j ↦ Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨c₀, hc₀, hc₀_uniq⟩ := existsUnique_bisectMem hx
    obtain ⟨p', hp', hp'_uniq⟩ := ih (B := B.bisectChild c₀) (bisectMem_implies_mem_bisectChild hc₀)
    refine ⟨Fin.cons c₀ p', ?_, fun q hq ↦ ?_⟩
    · dsimp only
      rw [iterBisectMem_succ]
      simpa using ⟨hc₀, hp'⟩
    · dsimp only at hq
      rw [iterBisectMem_succ] at hq
      have hq0 : q 0 = c₀ := hc₀_uniq (q 0) hq.1
      have htail : (fun j ↦ q j.succ) = p' := hp'_uniq _ (by simpa [hq0] using hq.2)
      funext j
      cases j using Fin.cases with
      | zero => exact hq0
      | succ j => exact congrFun htail j

/-- Uniqueness of the depth-`l` bisection path containing a point `x`. -/
theorem iterBisectMem_unique {d l : ℕ} {B : Box d} {p q : Fin l → (Fin d → Fin 2)}
    {x : EuclideanSpace ℝ (Fin d)} (hp : B.iterBisectMem p x) (hq : B.iterBisectMem q x) :
    p = q := by
  obtain ⟨r, _, hr_uniq⟩ := existsUnique_iterBisectMem l (iterBisectMem_implies_mem_toSet hp)
  exact (hr_uniq p hp).trans (hr_uniq q hq).symm

end SpatialBisection

end Box

section GridCoord

/-- Explicit base-2 grid coordinate `gridCoord p i ∈ [0, 2 ^ l)` along axis `i` determined by a
length-`l` bisection path `p`. -/
def gridCoord {d : ℕ} : {l : ℕ} → (Fin l → (Fin d → Fin 2)) → Fin d → ℕ
  | 0, _, _ => 0
  | l + 1, p, i => (p 0 i).val * 2 ^ l + gridCoord (fun j ↦ p j.succ) i

@[simp, grind =]
theorem gridCoord_zero {d : ℕ} (p : Fin 0 → (Fin d → Fin 2)) (i : Fin d) :
    gridCoord p i = 0 :=
  rfl

/-- Recursive step for `gridCoord` at successor depth. -/
theorem gridCoord_succ {d l : ℕ} (p : Fin (l + 1) → (Fin d → Fin 2)) (i : Fin d) :
    gridCoord p i = (p 0 i).val * 2 ^ l + gridCoord (fun j ↦ p j.succ) i :=
  rfl

/-- Appending a bisection choice `c` at the end doubles `gridCoord` and adds `(c i).1`. -/
@[simp, grind =]
theorem gridCoord_snoc {d l : ℕ} (p : Fin l → (Fin d → Fin 2)) (c : Fin d → Fin 2) (i : Fin d) :
    gridCoord (Fin.snoc p c) i = 2 * gridCoord p i + (c i).val := by
  induction l with
  | zero =>
    rw [gridCoord_succ, gridCoord_zero, gridCoord_zero,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    simp
  | succ l ih =>
    have h0 : (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) p c) 0 = p 0 := by simp
    conv_lhs => rw [gridCoord_succ, h0, Box.tail_snoc, ih (fun j ↦ p j.succ)]
    rw [gridCoord_succ]
    ring

/-- Every grid coordinate at depth `l` is strictly less than `2 ^ l`. -/
theorem gridCoord_lt {d l : ℕ} (p : Fin l → (Fin d → Fin 2)) (i : Fin d) :
    gridCoord p i < 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [gridCoord_succ, pow_succ']
    have hp0 : (p 0 i).val ≤ 1 := Nat.le_of_lt_succ (p 0 i).isLt
    nlinarith [ih (fun j ↦ p j.succ)]

/-- The coordinate map `p ↦ gridCoord p` is injective on paths of fixed depth `l`. -/
theorem gridCoord_injective (d l : ℕ) :
    Function.Injective (fun p : Fin l → (Fin d → Fin 2) ↦ gridCoord p) := by
  intro p q hpq
  induction l with
  | zero => exact funext fun j ↦ Fin.elim0 j
  | succ l ih =>
    have hcoord : ∀ i, (p 0 i).val * 2 ^ l + gridCoord (fun j ↦ p j.succ) i =
        (q 0 i).val * 2 ^ l + gridCoord (fun j ↦ q j.succ) i := fun i ↦ by
      simpa only [gridCoord_succ] using congrFun hpq i
    have hpow : 0 < 2 ^ l := Nat.two_pow_pos l
    have h0 : p 0 = q 0 := by
      funext i
      have hp_lt := gridCoord_lt (fun j ↦ p j.succ) i
      have hq_lt := gridCoord_lt (fun j ↦ q j.succ) i
      have hp_le : (p 0 i).val ≤ 1 := Nat.le_of_lt_succ (p 0 i).isLt
      have hq_le : (q 0 i).val ≤ 1 := Nat.le_of_lt_succ (q 0 i).isLt
      have hci := hcoord i
      exact Fin.ext (by nlinarith)
    have htail : (fun j : Fin l ↦ p j.succ) = (fun j : Fin l ↦ q j.succ) := by
      refine ih (funext fun i ↦ ?_)
      have hci := hcoord i
      have h0i : (p 0 i).val = (q 0 i).val := congrArg Fin.val (congrFun h0 i)
      rw [h0i] at hci
      exact Nat.add_left_cancel hci
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

namespace Box

private lemma iterBisect_endpoints {d l : ℕ} (B : Box d) (p : Fin l → (Fin d → Fin 2))
    (i : Fin d) :
    (B.iterBisect p).lo i = B.lo i + (gridCoord p i : ℝ) * ((B.hi i - B.lo i) / 2 ^ l) ∧
    (B.iterBisect p).hi i = B.lo i + (gridCoord p i + 1 : ℝ) * ((B.hi i - B.lo i) / 2 ^ l) := by
  induction l generalizing B with
  | zero => exact ⟨by simp, by simp⟩
  | succ l ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih (B.bisectChild (p 0)) (fun j ↦ p j.succ)
    rw [iterBisect_succ, gridCoord_succ]
    have hdiff : (B.bisectChild (p 0)).hi i - (B.bisectChild (p 0)).lo i =
        (B.hi i - B.lo i) / 2 := by
      simp only [bisectChild_hi, bisectChild_lo]
      split_ifs <;> ring
    rw [ih_lo, ih_hi, hdiff, div_div, ← pow_succ']
    push_cast
    simp only [bisectChild_lo]
    by_cases hp0 : p 0 i = 0
    · simp [hp0]
    · have hp1 : (p 0 i).val = 1 := by
        have hlt := (p 0 i).isLt
        have hne : (p 0 i).val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
        omega
      simp only [hp0, ↓reduceIte, hp1, Nat.cast_one, one_mul]
      have h2pow : (2 : ℝ) ^ (l + 1) = 2 * (2 : ℝ) ^ l := by rw [pow_succ']
      constructor <;> · field_simp; ring

/-- Exact lower endpoint of `B.iterBisect p` in terms of `gridCoord p`. -/
theorem iterBisect_lo {d l : ℕ} (B : Box d) (p : Fin l → (Fin d → Fin 2)) (i : Fin d) :
    (B.iterBisect p).lo i = B.lo i + (gridCoord p i : ℝ) * ((B.hi i - B.lo i) / 2 ^ l) :=
  (B.iterBisect_endpoints p i).1

/-- Exact upper endpoint of `B.iterBisect p` in terms of `gridCoord p`. -/
theorem iterBisect_hi {d l : ℕ} (B : Box d) (p : Fin l → (Fin d → Fin 2)) (i : Fin d) :
    (B.iterBisect p).hi i = B.lo i + (gridCoord p i + 1 : ℝ) * ((B.hi i - B.lo i) / 2 ^ l) :=
  (B.iterBisect_endpoints p i).2

/-- Exact lower endpoint of `(Box.cube α β h d).iterBisect p`. -/
theorem iterBisect_cube_lo {d l : ℕ} (α β : ℝ) (h : α ≤ β) (p : Fin l → (Fin d → Fin 2))
    (i : Fin d) :
    ((Box.cube α β h d).iterBisect p).lo i =
      α + (gridCoord p i : ℝ) * ((β - α) / 2 ^ l) := by
  rw [iterBisect_lo, cube_lo, cube_hi]

/-- Exact upper endpoint of `(Box.cube α β h d).iterBisect p`. -/
theorem iterBisect_cube_hi {d l : ℕ} (α β : ℝ) (h : α ≤ β) (p : Fin l → (Fin d → Fin 2))
    (i : Fin d) :
    ((Box.cube α β h d).iterBisect p).hi i =
      α + (gridCoord p i + 1 : ℝ) * ((β - α) / 2 ^ l) := by
  rw [iterBisect_hi, cube_lo, cube_hi]

end Box

end GridCoord

/-! ### 2. Abstract Cluster Trees -/

/-- An abstract finite rooted cluster tree over index type `ι` and node type `Node`, storing
parent/child links, node levels, and hierarchical finite index subsets partitioning `rootSet`. -/
structure Tree (ι Node : Type*) [Fintype ι] [Fintype Node] [DecidableEq Node] where
  /-- Distinguished root node at level `0`. -/
  root : Node
  /-- Parent pointer (`none` iff the node is `root`). -/
  parent : Node → Option Node
  /-- Finite set of immediate children of each node. -/
  children : Node → Finset Node
  /-- Depth (level) of each node (`0` at `root`, incremented by `1` per child). -/
  level : Node → ℕ
  /-- Finite cluster of indices associated with each node. -/
  indexSet : Node → Finset ι
  /-- Global finite index set at the root. -/
  rootSet : Finset ι
  /-- The root has level `0`. -/
  level_root : level root = 0
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- The root cluster equals `rootSet`. -/
  indexSet_root : indexSet root = rootSet
  /-- Compatibility between `parent` and `children`: `parent σ = some p ↔ σ ∈ children p`. -/
  parent_some_iff : ∀ {σ p : Node}, parent σ = some p ↔ σ ∈ children p
  /-- Uniqueness of the root: `parent σ = none ↔ σ = root`. -/
  parent_none_iff : ∀ {σ : Node}, parent σ = none ↔ σ = root
  /-- Every child has level one greater than its parent. -/
  level_child : ∀ {σ σ' : Node}, σ' ∈ children σ → level σ' = level σ + 1
  /-- Distinct children of any node carry disjoint index sets. -/
  children_disjoint : ∀ {σ τ₁ τ₂ : Node},
    τ₁ ∈ children σ → τ₂ ∈ children σ → τ₁ ≠ τ₂ → Disjoint (indexSet τ₁) (indexSet τ₂)
  /-- Non-leaf nodes equal the union of their children's index sets. -/
  indexSet_eq_biUnion_children : ∀ [DecidableEq ι] {σ : Node},
    (children σ).Nonempty → indexSet σ = (children σ).biUnion indexSet

namespace Tree

section AbstractAPI

variable {ι Node : Type*} [Fintype ι] [Fintype Node] [DecidableEq Node]

/-- The finite set of leaf nodes of `T` (nodes with empty `children` finset). -/
def leaves (T : Tree ι Node) : Finset Node :=
  Finset.univ.filter fun σ ↦ T.children σ = ∅

@[simp, grind =]
theorem mem_leaves_iff (T : Tree ι Node) {σ : Node} :
    σ ∈ T.leaves ↔ T.children σ = ∅ := by simp [leaves]

/-- A node has level `0` if and only if it is `T.root`. -/
theorem level_eq_zero_iff (T : Tree ι Node) {σ : Node} :
    T.level σ = 0 ↔ σ = T.root := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ T.level_root⟩
  cases hp : T.parent σ with
  | none => exact T.parent_none_iff.mp hp
  | some p => have := T.level_child (T.parent_some_iff.mp hp); omega

/-- A node cannot belong to the `children` finsets of two distinct parents. -/
theorem mem_children_unique_parent (T : Tree ι Node) {σ p₁ p₂ : Node}
    (h₁ : σ ∈ T.children p₁) (h₂ : σ ∈ T.children p₂) : p₁ = p₂ :=
  Option.some.inj ((T.parent_some_iff.mpr h₁).symm.trans (T.parent_some_iff.mpr h₂))

/-- Every child's index set is contained in its parent's index set. -/
theorem indexSet_subset_of_mem_children (T : Tree ι Node) {σ τ : Node}
    (hτ : τ ∈ T.children σ) : T.indexSet τ ⊆ T.indexSet σ := by
  classical
  rw [T.indexSet_eq_biUnion_children ⟨τ, hτ⟩]; exact Finset.subset_biUnion_of_mem T.indexSet hτ

/-- Every node's index set is contained in `T.rootSet`. -/
theorem indexSet_subset_rootSet (T : Tree ι Node) (σ : Node) :
    T.indexSet σ ⊆ T.rootSet := by
  suffices h : ∀ l : ℕ, ∀ τ : Node, T.level τ = l → T.indexSet τ ⊆ T.rootSet from
    h (T.level σ) σ rfl
  intro l; induction l with
  | zero => intro τ hτ; rw [(T.level_eq_zero_iff).mp hτ, T.indexSet_root]
  | succ l ih =>
    intro τ hτ; cases hp : T.parent τ with
    | none => rw [T.parent_none_iff.mp hp, T.level_root] at hτ; omega
    | some p =>
      have hmem := T.parent_some_iff.mp hp
      exact (T.indexSet_subset_of_mem_children hmem).trans
        (ih p (by have := T.level_child hmem; omega))

/-- Distinct nodes at the same tree level carry disjoint index sets. -/
theorem disjoint_indexSet_of_same_level (T : Tree ι Node) {σ₁ σ₂ : Node}
    (hl : T.level σ₁ = T.level σ₂) (hne : σ₁ ≠ σ₂) :
    Disjoint (T.indexSet σ₁) (T.indexSet σ₂) := by
  suffices h : ∀ l : ℕ, ∀ τ₁ τ₂ : Node,
      T.level τ₁ = l → T.level τ₂ = l → τ₁ ≠ τ₂ → Disjoint (T.indexSet τ₁) (T.indexSet τ₂) from
    h (T.level σ₁) σ₁ σ₂ rfl hl.symm hne
  intro l; induction l with
  | zero =>
    intro τ₁ τ₂ h₁ h₂ hne'
    exact absurd (((T.level_eq_zero_iff).mp h₁).trans ((T.level_eq_zero_iff).mp h₂).symm) hne'
  | succ l ih =>
    intro τ₁ τ₂ h₁ h₂ hne'
    cases hp₁ : T.parent τ₁ with
    | none => rw [T.parent_none_iff.mp hp₁, T.level_root] at h₁; omega
    | some p₁ =>
      cases hp₂ : T.parent τ₂ with
      | none => rw [T.parent_none_iff.mp hp₂, T.level_root] at h₂; omega
      | some p₂ =>
        have hm₁ := T.parent_some_iff.mp hp₁; have hm₂ := T.parent_some_iff.mp hp₂
        by_cases hp : p₁ = p₂
        · subst hp; exact T.children_disjoint hm₁ hm₂ hne'
        · exact (ih p₁ p₂ (by have := T.level_child hm₁; omega)
            (by have := T.level_child hm₂; omega) hp).mono
            (T.indexSet_subset_of_mem_children hm₁) (T.indexSet_subset_of_mem_children hm₂)

private lemma filter_level_zero (T : Tree ι Node) :
    Finset.univ.filter (fun σ : Node ↦ T.level σ = 0) = {T.root} := by
  ext σ; simp [T.level_eq_zero_iff]

private lemma filter_level_succ (T : Tree ι Node) (k : ℕ) :
    Finset.univ.filter (fun σ : Node ↦ T.level σ = k + 1) =
      (Finset.univ.filter (fun p : Node ↦ T.level p = k)).biUnion T.children := by
  ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  refine ⟨fun hlev ↦ ?_, fun ⟨p, hp_lev, hmem⟩ ↦ by rw [T.level_child hmem, hp_lev]⟩
  cases hp : T.parent σ with
  | none => rw [T.parent_none_iff.mp hp, T.level_root] at hlev; omega
  | some p =>
    have hmem := T.parent_some_iff.mp hp
    exact ⟨p, by have := T.level_child hmem; omega, hmem⟩

/-- Total cardinality of index sets across all nodes at level `k` equals `T.rootSet.card` whenever
every node strictly above level `k` has nonempty children. -/
theorem sum_card_indexSet_at_level (T : Tree ι Node) (k : ℕ)
    (hk : ∀ σ : Node, T.level σ < k → (T.children σ).Nonempty) :
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ T.level σ = k), (T.indexSet σ).card = T.rootSet.card := by
  classical
  induction k with
  | zero => rw [filter_level_zero, Finset.sum_singleton, T.indexSet_root]
  | succ k ih =>
    have hk' : ∀ σ : Node, T.level σ < k → (T.children σ).Nonempty :=
      fun σ h ↦ hk σ (Nat.lt_succ_of_lt h)
    rw [filter_level_succ, Finset.sum_biUnion]
    · calc ∑ p ∈ Finset.univ.filter (fun p : Node ↦ T.level p = k),
            ∑ σ ∈ T.children p, (T.indexSet σ).card
        _ = ∑ p ∈ Finset.univ.filter (fun p : Node ↦ T.level p = k),
              ((T.children p).biUnion T.indexSet).card :=
            Finset.sum_congr rfl fun p _ ↦
              (Finset.card_biUnion fun a ha b hb hab ↦ T.children_disjoint ha hb hab).symm
        _ = ∑ p ∈ Finset.univ.filter (fun p : Node ↦ T.level p = k), (T.indexSet p).card := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_lev : T.level p = k := (Finset.mem_filter.mp hp).2
            rw [← T.indexSet_eq_biUnion_children (hk p (hp_lev ▸ Nat.lt_succ_self k))]
        _ = T.rootSet.card := ih hk'
    · intro p₁ _ p₂ _ hp
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      exact fun σ h₁ h₂ ↦ hp (T.mem_children_unique_parent h₁ h₂)

/-- If all leaves of `T` lie at depth `lmax`, then for every `k ≤ lmax` the index-set
cardinalities at level `k` sum to `T.rootSet.card`. -/
theorem sum_card_indexSet_at_level_of_leaves_eq (T : Tree ι Node) (lmax k : ℕ)
    (hk : k ≤ lmax) (hleaves : ∀ σ ∈ T.leaves, T.level σ = lmax) :
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ T.level σ = k), (T.indexSet σ).card = T.rootSet.card := by
  refine T.sum_card_indexSet_at_level k fun σ hσ ↦ ?_
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
  have heq := hleaves σ ((T.mem_leaves_iff).mpr hnot); omega

end AbstractAPI

end Tree

/-! ### 3. Concrete Spatial Bisection Cluster Tree (`DyadicNode`, `bisectClusterTree`) -/

/-- Node in a depth-`lmax` spatial dyadic bisection tree over `ℝ^d`, encoded by its level
`level ≤ lmax` and bisection path `path : Fin level → (Fin d → Fin 2)`. -/
structure DyadicNode (d lmax : ℕ) where
  /-- Tree depth (level) of the node. -/
  level : ℕ
  /-- Upper bound ensuring tree depth does not exceed `lmax`. -/
  le_lmax : level ≤ lmax
  /-- Sequence of `d`-dimensional binary bisection choices from the root to this node. -/
  path : Fin level → (Fin d → Fin 2)

namespace DyadicNode

/-- Extensionality principle for `DyadicNode` matching levels and path entries. -/
@[ext (iff := false)]
theorem ext {d lmax : ℕ} {σ₁ σ₂ : DyadicNode d lmax} (hl : σ₁.level = σ₂.level)
    (hp : ∀ j : Fin σ₁.level, σ₁.path j = σ₂.path (Fin.cast hl j)) : σ₁ = σ₂ := by
  cases σ₁ with | mk l₁ h₁ p₁ =>
  cases σ₂ with | mk l₂ h₂ p₂ =>
  dsimp at hl hp
  subst hl
  congr 1
  exact funext hp

/-- Decidable equality on `DyadicNode d lmax`. -/
instance instDecidableEq (d lmax : ℕ) : DecidableEq (DyadicNode d lmax)
  | ⟨l₁, h₁, p₁⟩, ⟨l₂, h₂, p₂⟩ =>
    if hl : l₁ = l₂ then
      if hp : ∀ j : Fin l₁, p₁ j = p₂ (Fin.cast hl j) then
        isTrue (DyadicNode.ext hl hp)
      else
        isFalse fun h ↦ hp fun j ↦ by cases h; rfl
    else
      isFalse fun h ↦ hl (congrArg DyadicNode.level h)

/-- Canonical bijection between `DyadicNode d lmax` and the finite dependent sum over levels
`0 ≤ l ≤ lmax`. -/
def equivSigma (d lmax : ℕ) :
    DyadicNode d lmax ≃ Σ l : Fin (lmax + 1), (Fin l.val → (Fin d → Fin 2)) where
  toFun σ := ⟨⟨σ.level, Nat.lt_succ_of_le σ.le_lmax⟩, σ.path⟩
  invFun x := ⟨x.1.val, Nat.le_of_lt_succ x.1.isLt, x.2⟩
  left_inv σ := by cases σ; rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _⟩; rfl

/-- Finite enumeration instance on `DyadicNode d lmax`. -/
instance instFintype (d lmax : ℕ) : Fintype (DyadicNode d lmax) :=
  Fintype.ofEquiv _ (equivSigma d lmax).symm

/-- Root node at level `0` with empty bisection path. -/
def root (d lmax : ℕ) : DyadicNode d lmax :=
  ⟨0, Nat.zero_le lmax, Fin.elim0⟩

@[simp, grind =]
theorem root_level (d lmax : ℕ) : (root d lmax).level = 0 := rfl

/-- Any node at level `0` equals `DyadicNode.root d lmax`. -/
theorem eq_root_of_level_zero {d lmax : ℕ} {σ : DyadicNode d lmax} (h : σ.level = 0) :
    σ = root d lmax := DyadicNode.ext h fun j ↦ Fin.elim0 (Fin.cast h j)

/-- Ancestor of `σ` at level `k ≤ σ.level`, obtained by truncating `σ.path` to its first `k`
steps. -/
def ancestor {d lmax : ℕ} (σ : DyadicNode d lmax) (k : ℕ) (hk : k ≤ σ.level) :
    DyadicNode d lmax := ⟨k, hk.trans σ.le_lmax, fun j ↦ σ.path (Fin.castLE hk j)⟩

@[simp, grind =]
theorem ancestor_level {d lmax : ℕ} (σ : DyadicNode d lmax) (k : ℕ) (hk : k ≤ σ.level) :
    (σ.ancestor k hk).level = k := rfl

@[simp, grind =]
theorem ancestor_path {d lmax : ℕ} (σ : DyadicNode d lmax) (k : ℕ) (hk : k ≤ σ.level)
    (j : Fin k) : (σ.ancestor k hk).path j = σ.path (Fin.castLE hk j) := rfl

@[simp, grind =]
theorem ancestor_self {d lmax : ℕ} (σ : DyadicNode d lmax) :
    σ.ancestor σ.level le_rfl = σ := DyadicNode.ext rfl fun _ ↦ rfl

@[simp, grind =]
theorem ancestor_zero {d lmax : ℕ} (σ : DyadicNode d lmax) :
    σ.ancestor 0 (Nat.zero_le _) = root d lmax := eq_root_of_level_zero rfl

@[simp, grind =]
theorem ancestor_ancestor {d lmax : ℕ} (σ : DyadicNode d lmax) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ σ.level) :
    (σ.ancestor k₂ hk₂).ancestor k₁ hk₁ = σ.ancestor k₁ (hk₁.trans hk₂) :=
  DyadicNode.ext rfl fun _ ↦ rfl

/-- Geometric sub-box of `B` associated with `σ : DyadicNode d lmax`. -/
def boxOf {d lmax : ℕ} (σ : DyadicNode d lmax) (B : Box d) : Box d := B.iterBisect σ.path

/-- Definitional expansion of `DyadicNode.boxOf`. -/
theorem boxOf_def {d lmax : ℕ} (σ : DyadicNode d lmax) (B : Box d) :
    σ.boxOf B = B.iterBisect σ.path := rfl

@[simp, grind =]
theorem boxOf_root {d lmax : ℕ} (B : Box d) : (root d lmax).boxOf B = B := rfl

@[simp, grind =]
theorem diam_boxOf {d lmax : ℕ} (σ : DyadicNode d lmax) (B : Box d) :
    (σ.boxOf B).diam = B.diam / 2 ^ σ.level := B.diam_iterBisect σ.path

/-- The geometric box of `σ` is contained in the root box `B.toSet`. -/
theorem boxOf_toSet_subset {d lmax : ℕ} (σ : DyadicNode d lmax) (B : Box d) :
    (σ.boxOf B).toSet ⊆ B.toSet :=
  B.iterBisect_toSet_subset σ.path

/-- The geometric box of `σ` is contained in the geometric box of any ancestor of `σ`. -/
theorem boxOf_toSet_subset_ancestor {d lmax : ℕ} (σ : DyadicNode d lmax) (B : Box d) (k : ℕ)
    (hk : k ≤ σ.level) : (σ.boxOf B).toSet ⊆ ((σ.ancestor k hk).boxOf B).toSet :=
  B.iterBisect_toSet_subset_prefix hk σ.path

end DyadicNode

section BisectionTree

/-- Parent link on `DyadicNode d lmax`: `none` at the root, and `some` on the level-`l - 1`
prefix ancestor otherwise. -/
def bisectParent {d lmax : ℕ} (σ : DyadicNode d lmax) : Option (DyadicNode d lmax) :=
  if σ.level = 0 then none
  else some (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1))

@[simp, grind =]
theorem bisectParent_root (d lmax : ℕ) :
    bisectParent (DyadicNode.root d lmax) = none := by
  simp [bisectParent]

/-- Parent link on `DyadicNode` for any node of positive level. -/
theorem bisectParent_of_pos {d lmax : ℕ} {σ : DyadicNode d lmax} (h : 0 < σ.level) :
    bisectParent σ = some (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)) := by
  simp [bisectParent, h.ne']

/-- Parent of a depth-`k + 1` ancestor equals the depth-`k` ancestor. -/
@[simp, grind =]
theorem bisectParent_ancestor_succ {d lmax : ℕ} (σ : DyadicNode d lmax) {k : ℕ}
    (hk : k + 1 ≤ σ.level) :
    bisectParent (σ.ancestor (k + 1) hk) = some (σ.ancestor k (Nat.le_of_succ_le hk)) := by
  rw [bisectParent_of_pos (by simp)]
  rfl

/-- Children finset of `σ : DyadicNode d lmax`: all `2 ^ d` level-`σ.level + 1` extensions when
`σ.level < lmax`, and `∅` at depth `lmax`. -/
def bisectChildren {d lmax : ℕ} (σ : DyadicNode d lmax) : Finset (DyadicNode d lmax) :=
  if h : σ.level < lmax then
    Finset.univ.image fun c : Fin d → Fin 2 ↦ ⟨σ.level + 1, h, Fin.snoc σ.path c⟩
  else
    ∅

/-- Characterization of membership in `bisectChildren σ`. -/
theorem mem_bisectChildren_iff {d lmax : ℕ} {σ τ : DyadicNode d lmax} :
    τ ∈ bisectChildren σ ↔ ∃ h : σ.level < lmax, ∃ c : Fin d → Fin 2,
      τ = ⟨σ.level + 1, h, Fin.snoc σ.path c⟩ := by
  rw [bisectChildren]
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨h, c, hc.symm⟩, fun ⟨_, c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  · simp [h]

/-- Every non-leaf node `σ` (`σ.level < lmax`) has `2 ^ d` children. -/
theorem card_bisectChildren {d lmax : ℕ} {σ : DyadicNode d lmax} (h : σ.level < lmax) :
    (bisectChildren σ).card = 2 ^ d := by
  simp only [bisectChildren, h, ↓reduceDIte]
  rw [Finset.card_image_of_injective _ fun c₁ c₂ heq ↦ by
    have hp : (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) σ.path c₁) =
        Fin.snoc (α := fun _ ↦ Fin d → Fin 2) σ.path c₂ :=
      eq_of_heq (DyadicNode.mk.inj heq).2
    simpa [Fin.snoc_last] using congrFun hp (Fin.last σ.level)]
  simp

/-- Compatibility between `bisectParent` and `bisectChildren`. -/
theorem bisectParent_some_iff {d lmax : ℕ} {σ p : DyadicNode d lmax} :
    bisectParent σ = some p ↔ σ ∈ bisectChildren p := by
  constructor
  · intro hp
    by_cases h0 : σ.level = 0
    · simp [bisectParent, h0] at hp
    · rw [bisectParent_of_pos (Nat.pos_of_ne_zero h0)] at hp
      obtain rfl := Option.some.inj hp
      have hlt : (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level < lmax := by
        simp only [DyadicNode.ancestor_level]
        have := σ.le_lmax
        omega
      rw [mem_bisectChildren_iff]
      refine ⟨hlt, σ.path ⟨σ.level - 1, by omega⟩, ?_⟩
      have hlev : σ.level = (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level + 1 := by
        simp only [DyadicNode.ancestor_level]; omega
      apply DyadicNode.ext hlev
      intro j
      change σ.path j =
        (Fin.snoc (α := fun _ ↦ Fin d → Fin 2)
          (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).path
          (σ.path ⟨σ.level - 1, by omega⟩)) (Fin.cast hlev j)
      by_cases hj : j.val < σ.level - 1
      · have hcast :
            (Fin.cast hlev j : Fin ((σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level + 1)) =
            (⟨j.val, hj⟩ : Fin (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level).castSucc :=
          Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]; rfl
      · have hjl : j.val = σ.level - 1 := by omega
        have hcast :
            (Fin.cast hlev j : Fin ((σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level + 1)) =
            Fin.last (σ.ancestor (σ.level - 1) (Nat.sub_le _ 1)).level :=
          Fin.ext (by rw [Fin.val_cast, Fin.val_last, DyadicNode.ancestor_level, hjl])
        rw [hcast, Fin.snoc_last]
        exact congrArg σ.path (Fin.ext hjl)
  · intro hmem
    rw [mem_bisectChildren_iff] at hmem
    obtain ⟨_, c, rfl⟩ := hmem
    rw [bisectParent_of_pos (by simp)]
    congr 1
    apply DyadicNode.ext (by simp)
    intro j
    have hj : j.val < p.level := by simp only [DyadicNode.ancestor_level] at j; exact j.isLt
    change (Fin.snoc (α := fun _ ↦ Fin d → Fin 2) p.path c)
        (Fin.castLE (Nat.sub_le (p.level + 1) 1) (Fin.cast (by simp) j)) =
      p.path (Fin.cast (by simp) j)
    rw [show Fin.castLE (Nat.sub_le (p.level + 1) 1) (Fin.cast (by simp) j) =
        (⟨j.val, hj⟩ : Fin p.level).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    rfl

/-- Characterization of `bisectParent σ = none` as `σ = DyadicNode.root d lmax`. -/
theorem bisectParent_none_iff {d lmax : ℕ} {σ : DyadicNode d lmax} :
    bisectParent σ = none ↔ σ = DyadicNode.root d lmax := by
  constructor
  · intro h
    by_cases h0 : σ.level = 0
    · exact DyadicNode.eq_root_of_level_zero h0
    · simp [bisectParent, h0] at h
  · rintro rfl
    exact bisectParent_root d lmax

/-- Index subset of a point cloud `X : Fin n → EuclideanSpace ℝ (Fin d)` assigned to `σ` inside
root box `B`, via `B.iterBisectMem σ.path`. -/
def bisectIndexSet {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d)
    (σ : DyadicNode d lmax) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ B.iterBisectMem σ.path (X i)) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `bisectIndexSet`. -/
theorem bisectIndexSet_def {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d)
    (σ : DyadicNode d lmax) :
    bisectIndexSet X B σ =
      @Finset.filter (Fin n) (fun i ↦ B.iterBisectMem σ.path (X i))
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_bisectIndexSet {d lmax n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {B : Box d}
    {σ : DyadicNode d lmax} {i : Fin n} :
    i ∈ bisectIndexSet X B σ ↔ B.iterBisectMem σ.path (X i) := by
  simp [bisectIndexSet_def]

/-- Spatial bisection cluster tree of depth `lmax` for point cloud `X` inside bounding box `B`. -/
def bisectClusterTree {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) : Tree (Fin n) (DyadicNode d lmax) where
  root := DyadicNode.root d lmax
  parent := bisectParent
  children := bisectChildren
  level := DyadicNode.level
  indexSet := bisectIndexSet X B
  rootSet := @Finset.filter (Fin n) (fun i ↦ X i ∈ B.toSet) (Classical.decPred _) Finset.univ
  level_root := rfl
  parent_root := bisectParent_root d lmax
  indexSet_root := by
    ext i; simp only [mem_bisectIndexSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  parent_some_iff := bisectParent_some_iff
  parent_none_iff := bisectParent_none_iff
  level_child {σ σ'} hmem := by
    obtain ⟨_, _, rfl⟩ := mem_bisectChildren_iff.mp hmem; rfl
  children_disjoint {σ τ₁ τ₂} h₁ h₂ hne := by
    obtain ⟨_, c₁, rfl⟩ := mem_bisectChildren_iff.mp h₁
    obtain ⟨_, c₂, rfl⟩ := mem_bisectChildren_iff.mp h₂
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rw [mem_bisectIndexSet] at hi₁ hi₂
    have heq := Box.iterBisectMem_unique hi₁ hi₂
    have hc : c₁ = c₂ := funext fun k ↦ by
      simpa [Fin.snoc_last] using congrFun (congrFun heq (Fin.last σ.level)) k
    exact hne (by subst hc; rfl)
  indexSet_eq_biUnion_children {_} {σ} hne := by
    obtain ⟨τ, hτ⟩ := hne; obtain ⟨hlt, _, _⟩ := mem_bisectChildren_iff.mp hτ
    ext i; rw [Finset.mem_biUnion, mem_bisectIndexSet]
    refine ⟨fun hi ↦ ?_, fun ⟨τ', hτ', hi⟩ ↦ ?_⟩
    · obtain ⟨c, hc, _⟩ := Box.existsUnique_bisectMem (Box.iterBisectMem_implies_mem_iterBisect hi)
      refine ⟨⟨σ.level + 1, hlt, Fin.snoc σ.path c⟩,
        mem_bisectChildren_iff.mpr ⟨hlt, c, rfl⟩, ?_⟩
      rw [mem_bisectIndexSet, Box.iterBisectMem_snoc]; exact ⟨hi, hc⟩
    · obtain ⟨_, c, rfl⟩ := mem_bisectChildren_iff.mp hτ'
      rw [mem_bisectIndexSet, Box.iterBisectMem_snoc] at hi; exact hi.1

@[simp, grind =]
theorem bisectClusterTree_root {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) : (bisectClusterTree lmax X B).root = DyadicNode.root d lmax := rfl

@[simp, grind =]
theorem bisectClusterTree_parent {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) (σ : DyadicNode d lmax) :
    (bisectClusterTree lmax X B).parent σ = bisectParent σ := rfl

@[simp, grind =]
theorem bisectClusterTree_children {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) (σ : DyadicNode d lmax) :
    (bisectClusterTree lmax X B).children σ = bisectChildren σ := rfl

@[simp, grind =]
theorem bisectClusterTree_level {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) (σ : DyadicNode d lmax) :
    (bisectClusterTree lmax X B).level σ = σ.level := rfl

@[simp, grind =]
theorem bisectClusterTree_indexSet {d n : ℕ} (lmax : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) (σ : DyadicNode d lmax) :
    (bisectClusterTree lmax X B).indexSet σ = bisectIndexSet X B σ := rfl

@[simp, grind =]
theorem mem_rootSet_bisectClusterTree {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d) {i : Fin n} :
    i ∈ (bisectClusterTree lmax X B).rootSet ↔ X i ∈ B.toSet := by
  change i ∈ @Finset.filter (Fin n) (fun i ↦ X i ∈ B.toSet) (Classical.decPred _) Finset.univ ↔ _
  simp

/-- When all points lie in `B.toSet`, the root cluster of `bisectClusterTree` is `Finset.univ`. -/
theorem rootSet_bisectClusterTree_eq_univ {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d) (hX : ∀ i : Fin n, X i ∈ B.toSet) :
    (bisectClusterTree lmax X B).rootSet = Finset.univ := by ext i; simp [hX i]

/-- Number of `DyadicNode d lmax` nodes at level `l ≤ lmax` equals `(2 ^ d) ^ l`. -/
theorem card_dyadicNode_at_level {d lmax l : ℕ} (hl : l ≤ lmax) :
    (Finset.univ.filter fun σ : DyadicNode d lmax ↦ σ.level = l).card = (2 ^ d) ^ l := by
  have hcard := Finset.card_bij
    (s := Finset.univ.filter fun σ : DyadicNode d lmax ↦ σ.level = l)
    (t := (Finset.univ : Finset (Fin l → (Fin d → Fin 2))))
    (i := fun σ hσ ↦ fun j ↦ σ.path (Fin.cast (Finset.mem_filter.mp hσ).2.symm j))
    (hi := fun _ _ ↦ Finset.mem_univ _)
    (i_inj := fun σ₁ h₁ σ₂ h₂ heq ↦ by
      have hl₁ : σ₁.level = l := (Finset.mem_filter.mp h₁).2
      have hl₂ : σ₂.level = l := (Finset.mem_filter.mp h₂).2
      apply DyadicNode.ext (hl₁.trans hl₂.symm)
      intro j; simpa using congrFun heq (Fin.cast hl₁ j))
    (i_surj := fun p _ ↦ ⟨⟨l, hl, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  simp only [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Total number of nodes in `DyadicNode d lmax` equals
`∑ l ∈ Finset.range (lmax + 1), (2 ^ d) ^ l`. -/
theorem card_dyadicNode (d lmax : ℕ) :
    Fintype.card (DyadicNode d lmax) = ∑ l ∈ Finset.range (lmax + 1), (2 ^ d) ^ l := by
  rw [Fintype.card_congr (DyadicNode.equivSigma d lmax), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun l ↦ (2 ^ d) ^ l) (lmax + 1)

/-- The leaves of `bisectClusterTree lmax X B` are precisely the nodes at level `lmax`. -/
theorem leaves_bisectClusterTree {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d) :
    (bisectClusterTree lmax X B).leaves =
      Finset.univ.filter fun σ : DyadicNode d lmax ↦ σ.level = lmax := by
  ext σ; rw [Tree.mem_leaves_iff, bisectClusterTree_children]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [bisectChildren]
  split_ifs with hlt
  · refine ⟨fun hempty ↦ ?_, fun _ ↦ by omega⟩
    have hc : (⟨σ.level + 1, hlt, Fin.snoc σ.path (fun _ ↦ 0)⟩ : DyadicNode d lmax) ∈
        Finset.univ.image (fun c : Fin d → Fin 2 ↦ ⟨σ.level + 1, hlt, Fin.snoc σ.path c⟩) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hempty] at hc; exact absurd hc (Finset.notMem_empty _)
  · exact ⟨fun _ ↦ le_antisymm σ.le_lmax (not_lt.mp hlt), fun _ ↦ rfl⟩

/-- Number of leaves of `bisectClusterTree lmax X B` equals `(2 ^ d) ^ lmax`. -/
theorem card_leaves_bisectClusterTree {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d) :
    (bisectClusterTree lmax X B).leaves.card = (2 ^ d) ^ lmax := by
  rw [leaves_bisectClusterTree, card_dyadicNode_at_level le_rfl]

/-- When all points `X i` lie in `B.toSet`, the index-set cardinalities at any level `k ≤ lmax`
of `bisectClusterTree` sum to `n`. -/
theorem sum_card_indexSet_at_level_bisectClusterTree {d n : ℕ} (lmax : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (B : Box d) {k : ℕ} (hk : k ≤ lmax)
    (hX : ∀ i : Fin n, X i ∈ B.toSet) :
    ∑ σ ∈ Finset.univ.filter (fun σ : DyadicNode d lmax ↦
      (bisectClusterTree lmax X B).level σ = k),
      ((bisectClusterTree lmax X B).indexSet σ).card = n := by
  have hleaves : ∀ σ ∈ (bisectClusterTree lmax X B).leaves,
      (bisectClusterTree lmax X B).level σ = lmax := fun σ hσ ↦ by
    rw [leaves_bisectClusterTree] at hσ; exact (Finset.mem_filter.mp hσ).2
  rw [Tree.sum_card_indexSet_at_level_of_leaves_eq _ lmax k hk hleaves,
    rootSet_bisectClusterTree_eq_univ lmax X B hX, Finset.card_univ, Fintype.card_fin]

/-- Every point indexed in `(bisectClusterTree lmax X B).indexSet σ` lies in the geometric box
`(σ.boxOf B).toSet`. -/
theorem mem_boxOf_of_mem_indexSet {d lmax n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {B : Box d} {σ : DyadicNode d lmax} {i : Fin n}
    (hi : i ∈ (bisectClusterTree lmax X B).indexSet σ) :
    X i ∈ (σ.boxOf B).toSet := by
  rw [bisectClusterTree_indexSet, mem_bisectIndexSet] at hi
  exact Box.iterBisectMem_implies_mem_iterBisect hi

/-- Every point indexed in `σ` also belongs to the index set of any ancestor of `σ`. -/
theorem indexSet_subset_ancestor {d lmax n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (B : Box d) (σ : DyadicNode d lmax) (k : ℕ) (hk : k ≤ σ.level) :
    (bisectClusterTree lmax X B).indexSet σ ⊆
      (bisectClusterTree lmax X B).indexSet (σ.ancestor k hk) := by
  intro i hi; rw [bisectClusterTree_indexSet, mem_bisectIndexSet] at hi ⊢
  exact Box.iterBisectMem_prefix hk hi

end BisectionTree

/-! ### 4. Nontrivial Positive and Negative Witnesses on `[0, 1]^2` -/

section Witnesses

private def unitSquare2D : Box 2 := Box.cube 0 1 zero_le_one 2

private def witnessPoints2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1 / 4, 1 / 4], !₂[1 / 4, 3 / 4], !₂[3 / 4, 1 / 4], !₂[3 / 4, 3 / 4]]

private def outsidePoints2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2, 1 / 4], !₂[1 / 4, 3 / 4], !₂[3 / 4, 1 / 4], !₂[3 / 4, 3 / 4]]

private def quadrantNode2D (a b : Fin 2) : DyadicNode 2 1 :=
  ⟨1, le_rfl, fun _ i ↦ if i = 0 then a else b⟩

private def cornerPath2D (a : Fin 2) : Fin 2 → (Fin 2 → Fin 2) := fun _ _ ↦ a

private lemma witnessPoints2D_mem_unitSquare2D :
    ∀ i : Fin 4, witnessPoints2D i ∈ unitSquare2D.toSet := by
  intro i k; fin_cases i <;> fin_cases k <;> simp [witnessPoints2D, unitSquare2D] <;> norm_num

private lemma quadrantNode2D_indexSet (a b : Fin 2) (k : Fin 4)
    (hk : ∀ i : Fin 4, (i = k) ↔
      (unitSquare2D.bisectMem (fun j ↦ if j = 0 then a else b) (witnessPoints2D i))) :
    (bisectClusterTree 1 witnessPoints2D unitSquare2D).indexSet (quadrantNode2D a b) = {k} := by
  ext i
  simp only [bisectClusterTree_indexSet, mem_bisectIndexSet, Finset.mem_singleton]
  dsimp only [quadrantNode2D]; rw [Box.iterBisectMem_succ, Box.iterBisectMem_zero]
  exact ⟨fun h ↦ (hk i).mpr h.1, fun h ↦ by
    have hm := (hk i).mp h; exact ⟨hm, Box.bisectMem_implies_mem_bisectChild hm⟩⟩

private lemma cornerPath2D_endpoints (a : Fin 2) (i : Fin 2) :
    (unitSquare2D.iterBisect (cornerPath2D a)).lo i = (a.val : ℝ) * 3 / 4 ∧
    (unitSquare2D.iterBisect (cornerPath2D a)).hi i = (a.val : ℝ) * 3 / 4 + 1 / 4 := by
  have hg : gridCoord (cornerPath2D a) i = a.val * 2 + a.val := by simp [gridCoord, cornerPath2D]
  rw [unitSquare2D, Box.iterBisect_cube_lo, Box.iterBisect_cube_hi, hg]
  fin_cases a <;> constructor <;> norm_num

private lemma cornerPath2D_diam (a : Fin 2) :
    (unitSquare2D.iterBisect (cornerPath2D a)).diam = Real.sqrt 2 / 4 := by
  rw [Box.diam_iterBisect, unitSquare2D, Box.diam_cube]; norm_num

private lemma cornerPath2D_dist :
    (unitSquare2D.iterBisect (cornerPath2D 0)).dist
      (unitSquare2D.iterBisect (cornerPath2D 1)) = Real.sqrt 2 / 2 := by
  rw [Box.dist_def]
  have h00 : ∀ i : Fin 2, (unitSquare2D.iterBisect (cornerPath2D 0)).lo i = 0 ∧
      (unitSquare2D.iterBisect (cornerPath2D 0)).hi i = 1 / 4 := fun i ↦ by
    have h := cornerPath2D_endpoints 0 i; norm_num at h; exact h
  have h11 : ∀ i : Fin 2, (unitSquare2D.iterBisect (cornerPath2D 1)).lo i = 3 / 4 ∧
      (unitSquare2D.iterBisect (cornerPath2D 1)).hi i = 1 := fun i ↦ by
    have h := cornerPath2D_endpoints 1 i; norm_num at h; exact h
  simp only [Fin.sum_univ_two, (h00 0).1, (h00 0).2, (h00 1).1, (h00 1).2,
    (h11 0).1, (h11 0).2, (h11 1).1, (h11 1).2]
  norm_num
  rw [eq_div_iff two_ne_zero, inv_mul_eq_div, div_eq_iff (by positivity), mul_comm,
    Real.mul_self_sqrt zero_le_two]

/-- Positive cluster-tree witness for `d = 2`, `n = 4`, `lmax = 1` in `[0, 1]^2`:
`5` total tree nodes, `4` leaves, level-1 cardinality sum `4`, and each quadrant leaf isolates
exactly one point. -/
theorem bisectClusterTree_witness2D_pos :
    let B : Box 2 := Box.cube 0 1 zero_le_one 2
    let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1 / 4, 1 / 4], !₂[1 / 4, 3 / 4], !₂[3 / 4, 1 / 4], !₂[3 / 4, 3 / 4]]
    let q : Fin 2 → Fin 2 → DyadicNode 2 1 :=
      fun a b ↦ ⟨1, le_rfl, fun _ i ↦ if i = 0 then a else b⟩
    let T := bisectClusterTree 1 X B
    Fintype.card (DyadicNode 2 1) = 5 ∧
    T.leaves.card = 4 ∧
    (∑ σ ∈ Finset.univ.filter (fun σ : DyadicNode 2 1 ↦ T.level σ = 1),
      (T.indexSet σ).card) = 4 ∧
    T.indexSet (q 0 0) = {0} ∧ T.indexSet (q 0 1) = {1} ∧
    T.indexSet (q 1 0) = {2} ∧ T.indexSet (q 1 1) = {3} := by
  intro B X q T
  have h5 : Fintype.card (DyadicNode 2 1) = 5 := by
    rw [card_dyadicNode]; norm_num [Finset.sum_range_succ]
  have h4 : T.leaves.card = 4 := by rw [card_leaves_bisectClusterTree]; norm_num
  have hsum : (∑ σ ∈ Finset.univ.filter (fun σ : DyadicNode 2 1 ↦ T.level σ = 1),
      (T.indexSet σ).card) = 4 :=
    sum_card_indexSet_at_level_bisectClusterTree 1 witnessPoints2D unitSquare2D le_rfl
      witnessPoints2D_mem_unitSquare2D
  refine ⟨h5, h4, hsum, ?_, ?_, ?_, ?_⟩ <;> apply quadrantNode2D_indexSet <;>
    intro i <;> fin_cases i <;> simp [witnessPoints2D, unitSquare2D, Box.bisectMem] <;> norm_num

/-- Negative cluster-tree witness showing sharpness of `∀ i, X i ∈ B.toSet`: moving point `0`
to `(2, 1/4)` outside `[0, 1]^2` drops the root cluster cardinality and level-1 sum to `3 ≠ 4`. -/
theorem bisectClusterTree_outsidePoints2D_neg :
    let B : Box 2 := Box.cube 0 1 zero_le_one 2
    let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 1 / 4], !₂[1 / 4, 3 / 4], !₂[3 / 4, 1 / 4], !₂[3 / 4, 3 / 4]]
    let T := bisectClusterTree 1 X B
    T.rootSet = {1, 2, 3} ∧ T.rootSet.card = 3 ∧
      (∑ σ ∈ Finset.univ.filter (fun σ : DyadicNode 2 1 ↦ T.level σ = 1),
        (T.indexSet σ).card) = 3 := by
  intro B X T
  have hroot : T.rootSet = {1, 2, 3} := by
    ext i
    simp only [T, mem_rootSet_bisectClusterTree, Box.mem_toSet, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i <;> simp [X, B] <;> norm_num
  have hcard : T.rootSet.card = 3 := by rw [hroot]; decide
  have hleaves : ∀ σ ∈ T.leaves, T.level σ = 1 := fun σ hσ ↦ by
    rw [leaves_bisectClusterTree] at hσ; exact (Finset.mem_filter.mp hσ).2
  have hsum : (∑ σ ∈ Finset.univ.filter (fun σ : DyadicNode 2 1 ↦ T.level σ = 1),
      (T.indexSet σ).card) = 3 := by
    rw [Tree.sum_card_indexSet_at_level_of_leaves_eq T 1 1 le_rfl hleaves, hcard]
  exact ⟨hroot, hcard, hsum⟩

/-- Positive admissibility witness: the level-2 corner sub-boxes `[0, 1/4]^2` and `[3/4, 1]^2` of
`[0, 1]^2` are `1`-admissible. -/
theorem isAdmissible_one_corners_unitSquare2D :
    let B : Box 2 := Box.cube 0 1 zero_le_one 2
    let p : Fin 2 → (Fin 2 → (Fin 2 → Fin 2)) := fun a _ _ ↦ a
    Box.IsAdmissible 1 (B.iterBisect (p 0)) (B.iterBisect (p 1)) := by
  intro B p
  change Box.IsAdmissible 1 (unitSquare2D.iterBisect (cornerPath2D 0))
    (unitSquare2D.iterBisect (cornerPath2D 1))
  rw [Box.isAdmissible_iff, cornerPath2D_diam 0, cornerPath2D_diam 1, cornerPath2D_dist,
    max_self, one_mul]
  linarith [Real.sqrt_nonneg 2]

/-- Negative admissibility witnesses in `[0, 1]^2`: touching level-1 sibling quadrants `(0, 0)` and
`(1, 1)` are non-admissible for every `η : ℝ`, and the separated level-2 corners fail
`(1 / 3)`-admissibility. -/
theorem not_isAdmissible_unitSquare2D_witnesses :
    let B : Box 2 := Box.cube 0 1 zero_le_one 2
    let q : Fin 2 → Fin 2 → DyadicNode 2 1 :=
      fun a b ↦ ⟨1, le_rfl, fun _ i ↦ if i = 0 then a else b⟩
    let p : Fin 2 → (Fin 2 → (Fin 2 → Fin 2)) := fun a _ _ ↦ a
    (∀ η : ℝ, ¬ Box.IsAdmissible η ((q 0 0).boxOf B) ((q 1 1).boxOf B)) ∧
    ¬ Box.IsAdmissible (1 / 3) (B.iterBisect (p 0)) (B.iterBisect (p 1)) := by
  intro B q p
  change (∀ η : ℝ, ¬ Box.IsAdmissible η ((quadrantNode2D 0 0).boxOf unitSquare2D)
      ((quadrantNode2D 1 1).boxOf unitSquare2D)) ∧
    ¬ Box.IsAdmissible (1 / 3) (unitSquare2D.iterBisect (cornerPath2D 0))
      (unitSquare2D.iterBisect (cornerPath2D 1))
  refine ⟨fun η hadm ↦ ?_, fun hadm ↦ ?_⟩
  · rw [Box.isAdmissible_iff] at hadm
    have hdiam : ((quadrantNode2D 0 0).boxOf unitSquare2D).diam = Real.sqrt 2 / 2 := by
      rw [DyadicNode.diam_boxOf, unitSquare2D, Box.diam_cube]; norm_num [quadrantNode2D]
    have hq_lo_hi : ∀ (a : Fin 2) (i : Fin 2),
        ((quadrantNode2D a a).boxOf unitSquare2D).lo i = (a.val : ℝ) / 2 ∧
        ((quadrantNode2D a a).boxOf unitSquare2D).hi i = (a.val : ℝ) / 2 + 1 / 2 := fun a i ↦ by
      have hg : gridCoord (quadrantNode2D a a).path i = a.val := by
        fin_cases i <;> simp [gridCoord, quadrantNode2D]
      rw [DyadicNode.boxOf_def, unitSquare2D, Box.iterBisect_cube_lo, Box.iterBisect_cube_hi, hg]
      fin_cases a <;> simp [quadrantNode2D]; norm_num
    have hdist : ((quadrantNode2D 0 0).boxOf unitSquare2D).dist
        ((quadrantNode2D 1 1).boxOf unitSquare2D) = 0 := by
      rw [Box.dist_def]
      have h00 := hq_lo_hi 0; have h11 := hq_lo_hi 1
      simp only [Fin.sum_univ_two, (h00 0).1, (h00 0).2, (h00 1).1, (h00 1).2,
        (h11 0).1, (h11 0).2, (h11 1).1, (h11 1).2]
      norm_num
    have hle := (le_max_left _ _).trans hadm
    rw [hdiam, hdist, mul_zero] at hle; linarith [show 0 < Real.sqrt 2 / 2 by positivity]
  · rw [Box.isAdmissible_iff, cornerPath2D_diam 0, cornerPath2D_diam 1, cornerPath2D_dist,
      max_self] at hadm
    linarith [show 0 < Real.sqrt 2 by positivity]

end Witnesses

end ClusterTree
