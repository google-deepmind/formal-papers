module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.MetricSeparated

import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Tube Geometry, Projective Sine Pseudometric, and Spherical Cap Packing

This module develops the metric and Hilbert-space geometry of closed $\delta$-tubes around
affine lines in real inner product spaces, the projective sine pseudometric on unit directions,
sharp transverse tube-intersection bounds, and codimension-one spherical and projective cap
packing bounds in finite-dimensional Euclidean spaces.

Given a direction vector $v \in E$, we define the orthogonal rejection
$\mathrm{orthReject}_v(x) = x - \langle x, v \rangle v$, the affine line
$\ell(p, v) = \{p + t v: t \in \mathbb{R}\}$ through $p \in E$, the closed $\delta$-tube
$T_\delta(p, v) = \mathrm{cthickening}_\delta(\ell(p, v))$, and the projective sine
$\mathrm{dirSine}(v_1, v_2) = \sqrt{\max(0, 1 - \langle v_1, v_2 \rangle^2)}$ between directions.
For unit vectors, $\mathrm{dirSine}$ equals $\sqrt{1 - \langle v_1, v_2 \rangle^2}$ and the norm of
the orthogonal rejection, is comparable within $\sqrt{2}$ to $\min(\|v_1 - v_2\|, \|v_1 + v_2\|)$,
satisfies the triangle inequality on the unit sphere, controls the diameter of transverse tube
intersections via $\mathrm{dirSine}(v_1, v_2) \, \mathrm{dist}(x, y) \le 4\delta$, and yields sharp
codimension-one volumetric packing bounds on spherical and projective caps of exponent
$\dim_{\mathbb{R}} E - 1$.

## Main declarations

- `Metric.orthReject`: rank-one orthogonal rejection $x \mapsto x - \langle x, v \rangle v$.
- `Metric.lineThrough`: affine line $\{p + t v: t \in \mathbb{R}\}$ through $p$ along $v$.
- `Metric.closedTube`: closed $\delta$-tube $\mathrm{cthickening}_\delta(\ell(p, v))$.
- `Metric.dirSine`, `Metric.dirSine_eq_sqrt_of_abs_inner_le_one`, `Metric.dirSine_of_norm_eq_one`:
  projective sine $\sqrt{\max(0, 1 - \langle v_1, v_2 \rangle^2)}$ between directions and its
  reduction to $\sqrt{1 - \langle v_1, v_2 \rangle^2}$ when $|\langle v_1, v_2 \rangle| \le 1$ or
  on unit vectors.
- `Metric.infDist_lineThrough_eq_norm_orthReject`,
  `Metric.mem_closedTube_iff_norm_orthReject_le`: exact tube distance formula and membership
  characterization for unit directions $v$ and $\delta \ge 0$.
- `Metric.norm_orthReject_unit_eq_dirSine`, `Metric.dirSine_le_min_norm_sub_norm_add`,
  `Metric.min_norm_sub_norm_add_le_sqrt_two_mul_dirSine`, `Metric.dirSine_triangle`: antipodal
  chord comparison and triangle inequality for `Metric.dirSine` on the unit sphere.
- `Metric.one_sub_abs_inner_mul_norm_sq_le`, `Metric.dirSine_sq_mul_norm_sq_le`,
  `Metric.dirSine_mul_dist_le_four_mul`, `Metric.dirSine_unitChord_mul_dist_le_two_mul`: sharp
  transverse tube-intersection bounds and unit-chord angle bound in a closed $\delta$-tube.
- `Metric.norm_sub_le_sqrt_two_mul_norm_orthReject_sub`,
  `Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall`,
  `Metric.card_le_of_isSeparated_sphere_inter_closedBall`,
  `Metric.card_le_of_pairwise_le_dist_sphere_dirSine_le`,
  `Metric.card_le_of_isSeparated_sphere_dirSine_le`: $\sqrt{2}$-co-Lipschitz projection on
  spherical caps of radius $1 / 2$ and codimension-one spherical and projective cap packing bounds.
- `Metric.exists_unit_orthogonal_and_collinear_dirSine_euclideanSpace`: witness in
  `EuclideanSpace ℝ (Fin 2)` realizing both extremal values $\mathrm{dirSine} = 1$ and $0$.

## Source correspondence

- `Metric.orthReject`, `Metric.lineThrough`, `Metric.closedTube`,
  `Metric.dirSine`, `Metric.dirSine_mul_dist_le_four_mul`,
  `Metric.card_le_of_pairwise_le_dist_sphere_dirSine_le`,
  `Metric.card_le_of_isSeparated_sphere_dirSine_le`
- `Metric.orthReject`, `Metric.orthReject_def`,
  `Metric.orthReject_apply`, `Metric.orthReject_zero_right`, `Metric.orthReject_zero_left`,
  `Metric.orthReject_self_of_norm_eq_one`, `Metric.orthReject_neg_left`, `Metric.orthReject_add`,
  `Metric.orthReject_sub`, `Metric.orthReject_smul`, `Metric.lineThrough`,
  `Metric.lineThrough_def`, `Metric.mem_lineThrough_iff`, `Metric.self_mem_lineThrough`,
  `Metric.lineThrough_nonempty`, `Metric.lineThrough_neg_right`, `Metric.closedTube`,
  `Metric.closedTube_def`, `Metric.self_subset_closedTube`, `Metric.closedTube_mono`,
  `Metric.closedTube_neg_right`, `Metric.dirSine`, `Metric.dirSine_def`,
  `Metric.dirSine_eq_sqrt_of_abs_inner_le_one`, `Metric.dirSine_of_norm_eq_one`,
  `Metric.dirSine_nonneg`, `Metric.dirSine_comm`, `Metric.dirSine_neg_left`,
  `Metric.dirSine_neg_right`, `Metric.dirSine_self_of_norm_eq_one`
- `Metric.inner_orthReject_self`,
  `Metric.norm_sq_eq_inner_sq_add_norm_orthReject_sq`, `Metric.norm_orthReject_le`,
  `Metric.infDist_lineThrough_eq_norm_orthReject`, `Metric.mem_closedTube_iff_norm_orthReject_le`,
  `Metric.norm_orthReject_sub_le_two_mul_of_mem_closedTube`,
  `Metric.norm_orthReject_unit_eq_dirSine`, `Metric.dirSine_le_one`,
  `Metric.norm_sub_mul_norm_add_eq_two_mul_dirSine`, `Metric.dirSine_le_min_norm_sub_norm_add`,
  `Metric.min_norm_sub_norm_add_le_sqrt_two_mul_dirSine`,
  `Metric.mem_closedBall_or_neg_of_dirSine_le`, `Metric.dirSine_triangle`,
  `Metric.exists_unit_orthogonal_and_collinear_dirSine_euclideanSpace`
- `Metric.one_sub_abs_inner_mul_norm_sq_le`,
  `Metric.dirSine_sq_mul_norm_sq_le`, `Metric.dirSine_mul_dist_le_four_mul`,
  `Metric.dirSine_unitChord_mul_dist_le_two_mul`
- `Metric.norm_sub_le_sqrt_two_mul_norm_orthReject_sub`,
  `Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall`,
  `Metric.card_le_of_isSeparated_sphere_inter_closedBall`,
  `Metric.card_le_of_pairwise_le_dist_sphere_dirSine_le`,
  `Metric.card_le_of_isSeparated_sphere_dirSine_le`
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace NNReal

namespace Metric

/-! ### Core definitions: orthogonal rejection, lines, closed tubes, and projective sine -/

section OrthReject

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal rejection $x - \langle x, v \rangle_{\mathbb{R}} v$ of $x \in E$ away from a
direction vector $v \in E$ in a real inner product space. -/
def orthReject (v x : E) : E := x - ⟪x, v⟫_ℝ • v

/-- Function-level definitional unfolding of `Metric.orthReject`. -/
lemma orthReject_def (v : E) : orthReject v = fun x ↦ x - ⟪x, v⟫_ℝ • v := rfl

/-- Pointwise evaluation formula for `Metric.orthReject`. -/
lemma orthReject_apply (v x : E) : orthReject v x = x - ⟪x, v⟫_ℝ • v := rfl

/-- Orthogonal rejection of the zero vector is zero. -/
@[simp, grind =]
lemma orthReject_zero_right (v : E) : orthReject v 0 = 0 := by simp [orthReject_apply]

/-- Orthogonal rejection along the zero direction vector is the identity. -/
@[simp, grind =]
lemma orthReject_zero_left (x : E) : orthReject 0 x = x := by simp [orthReject_apply]

/-- A unit vector has zero orthogonal rejection along itself. -/
lemma orthReject_self_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : orthReject v v = 0 := by
  simp [orthReject_apply, hv]

/-- Orthogonal rejection is invariant under negating the direction vector. -/
@[simp]
lemma orthReject_neg_left (v x : E) : orthReject (-v) x = orthReject v x := by
  simp [orthReject_apply]

/-- `Metric.orthReject v` is additive in its vector argument. -/
lemma orthReject_add (v x y : E) : orthReject v (x + y) = orthReject v x + orthReject v y := by
  simp only [orthReject_apply, inner_add_left, add_smul]; abel

/-- `Metric.orthReject v` preserves subtraction in its vector argument. -/
lemma orthReject_sub (v x y : E) : orthReject v (x - y) = orthReject v x - orthReject v y := by
  simp only [orthReject_apply, inner_sub_left, sub_smul]; abel

/-- `Metric.orthReject v` is $\mathbb{R}$-homogeneous in its vector argument. -/
lemma orthReject_smul (v : E) (c : ℝ) (x : E) : orthReject v (c • x) = c • orthReject v x := by
  simp only [orthReject_apply, real_inner_smul_left, mul_smul, smul_sub]

end OrthReject

section LineThrough

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine line $\{p + t v : t \in \mathbb{R}\}$ through $p \in E$ spanned by $v \in E$. -/
def lineThrough (p v : E) : Set E := {x : E | ∃ t : ℝ, x = p + t • v}

/-- Definitional unfolding of `Metric.lineThrough`. -/
lemma lineThrough_def (p v : E) : lineThrough p v = {x : E | ∃ t : ℝ, x = p + t • v} := rfl

/-- Membership in `Metric.lineThrough p v` as existence of a real scalar parameter. -/
@[simp, grind =]
lemma mem_lineThrough_iff {p v x : E} : x ∈ lineThrough p v ↔ ∃ t : ℝ, x = p + t • v := Iff.rfl

/-- The basepoint $p$ belongs to `Metric.lineThrough p v`. -/
lemma self_mem_lineThrough (p v : E) : p ∈ lineThrough p v := ⟨0, by simp⟩

/-- Every line `Metric.lineThrough p v` is nonempty. -/
lemma lineThrough_nonempty (p v : E) : (lineThrough p v).Nonempty := ⟨p, self_mem_lineThrough p v⟩

/-- `Metric.lineThrough p v` is invariant under negating the direction vector $v$. -/
@[simp]
lemma lineThrough_neg_right (p v : E) : lineThrough p (-v) = lineThrough p v := by
  ext x
  simp only [mem_lineThrough_iff, smul_neg, ← neg_smul]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩

end LineThrough

section ClosedTube

variable {E : Type*} [PseudoMetricSpace E] [AddCommGroup E] [Module ℝ E]

/-- The closed $\delta$-tube around `Metric.lineThrough p v`, defined as its closed metric
$\delta$-thickening `Metric.cthickening δ (lineThrough p v)`. -/
def closedTube (δ : ℝ) (p v : E) : Set E := Metric.cthickening δ (lineThrough p v)

/-- Definitional unfolding of `Metric.closedTube`. -/
lemma closedTube_def (δ : ℝ) (p v : E) : closedTube δ p v = cthickening δ (lineThrough p v) := rfl

/-- The core line `Metric.lineThrough p v` is contained in `Metric.closedTube δ p v`. -/
lemma self_subset_closedTube {δ : ℝ} (p v : E) : lineThrough p v ⊆ closedTube δ p v :=
  Metric.self_subset_cthickening (lineThrough p v)

/-- Closed tubes are monotone in the thickness parameter $\delta$. -/
lemma closedTube_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (p v : E) :
    closedTube δ₁ p v ⊆ closedTube δ₂ p v :=
  Metric.cthickening_mono hδ (lineThrough p v)

/-- `Metric.closedTube δ p v` is invariant under negating the direction vector $v$. -/
@[simp]
lemma closedTube_neg_right (δ : ℝ) (p v : E) : closedTube δ p (-v) = closedTube δ p v := by
  simp only [closedTube_def, lineThrough_neg_right]

end ClosedTube

section DirSine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projective sine $\sqrt{\max(0, 1 - \langle v_1, v_2 \rangle_{\mathbb{R}}^2)}$ between two
vectors $v_1, v_2 \in E$ in a real inner product space. -/
noncomputable def dirSine (v₁ v₂ : E) : ℝ :=
  √(max 0 (1 - ⟪v₁, v₂⟫_ℝ ^ 2))

/-- Definitional unfolding of `Metric.dirSine`. -/
lemma dirSine_def (v₁ v₂ : E) : dirSine v₁ v₂ = √(max 0 (1 - ⟪v₁, v₂⟫_ℝ ^ 2)) := rfl

/-- When $|\langle v_1, v_2 \rangle_{\mathbb{R}}| \le 1$, `Metric.dirSine v₁ v₂` simplifies to
$\sqrt{1 - \langle v_1, v_2 \rangle_{\mathbb{R}}^2}$. -/
lemma dirSine_eq_sqrt_of_abs_inner_le_one {v₁ v₂ : E} (h : |⟪v₁, v₂⟫_ℝ| ≤ 1) :
    dirSine v₁ v₂ = √(1 - ⟪v₁, v₂⟫_ℝ ^ 2) := by
  have hnonneg : 0 ≤ 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
    nlinarith [sq_abs ⟪v₁, v₂⟫_ℝ, abs_nonneg ⟪v₁, v₂⟫_ℝ]
  rw [dirSine_def, max_eq_right hnonneg]

/-- For unit vectors $v_1, v_2 \in E$, `Metric.dirSine v₁ v₂` equals
$\sqrt{1 - \langle v_1, v_2 \rangle_{\mathbb{R}}^2}$. -/
lemma dirSine_of_norm_eq_one {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    dirSine v₁ v₂ = √(1 - ⟪v₁, v₂⟫_ℝ ^ 2) :=
  dirSine_eq_sqrt_of_abs_inner_le_one (by simpa [hv₁, hv₂] using abs_real_inner_le_norm v₁ v₂)

/-- `Metric.dirSine` is nonnegative for all vectors $v_1, v_2 \in E$. -/
@[simp, grind .]
lemma dirSine_nonneg (v₁ v₂ : E) : 0 ≤ dirSine v₁ v₂ := Real.sqrt_nonneg _

/-- `Metric.dirSine` is symmetric in its two vector arguments. -/
lemma dirSine_comm (v₁ v₂ : E) : dirSine v₁ v₂ = dirSine v₂ v₁ := by
  simp only [dirSine_def, real_inner_comm]

/-- `Metric.dirSine` is invariant under negating its first argument. -/
@[simp]
lemma dirSine_neg_left (v₁ v₂ : E) : dirSine (-v₁) v₂ = dirSine v₁ v₂ := by
  simp only [dirSine_def, inner_neg_left, neg_sq]

/-- `Metric.dirSine` is invariant under negating its second argument. -/
@[simp]
lemma dirSine_neg_right (v₁ v₂ : E) : dirSine v₁ (-v₂) = dirSine v₁ v₂ := by
  simp only [dirSine_def, inner_neg_right, neg_sq]

/-- A unit vector has zero projective sine with itself. -/
lemma dirSine_self_of_norm_eq_one {v : E} (hv : ‖v‖ = 1) : dirSine v v = 0 := by
  rw [dirSine_of_norm_eq_one hv hv]
  simp [hv]

/-! ### Exact tube distance and projective sine pseudometric -/

/-- For a unit vector $v$, the orthogonal rejection $\mathrm{orthReject}_v(x)$ is orthogonal
to $v$. -/
theorem inner_orthReject_self {v : E} (hv : ‖v‖ = 1) (x : E) : ⟪orthReject v x, v⟫_ℝ = 0 := by
  rw [orthReject_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring

/-- Pythagorean decomposition along a unit vector $v$:
$\|x\|^2 = \langle x, v \rangle_{\mathbb{R}}^2 + \|\mathrm{orthReject}_v(x)\|^2$. -/
theorem norm_sq_eq_inner_sq_add_norm_orthReject_sq {v : E} (hv : ‖v‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ⟪x, v⟫_ℝ ^ 2 + ‖orthReject v x‖ ^ 2 := by
  have hsub : ‖orthReject v x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
    rw [orthReject_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  linarith

/-- Orthogonal rejection away from a unit vector $v$ is $1$-Lipschitz in norm:
$\|\mathrm{orthReject}_v(x)\| \le \|x\|$. -/
theorem norm_orthReject_le {v : E} (hv : ‖v‖ = 1) (x : E) : ‖orthReject v x‖ ≤ ‖x‖ := by
  have hsq : ‖orthReject v x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_inner_sq_add_norm_orthReject_sq hv x, sq_nonneg ⟪x, v⟫_ℝ]
  nlinarith [norm_nonneg (orthReject v x), norm_nonneg x]

/-- For a unit direction $v$, the metric distance from $x \in E$ to `Metric.lineThrough p v`
equals $\|\mathrm{orthReject}_v(x - p)\|$. -/
theorem infDist_lineThrough_eq_norm_orthReject {v : E} (hv : ‖v‖ = 1) (p x : E) :
    Metric.infDist x (lineThrough p v) = ‖orthReject v (x - p)‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist (lineThrough_nonempty p v)).mpr ?_)
  · have hmem : p + ⟪x - p, v⟫_ℝ • v ∈ lineThrough p v := ⟨⟪x - p, v⟫_ℝ, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq
      (by rw [dist_eq_norm, orthReject_apply, sub_add_eq_sub_sub])
  · rintro y ⟨t, rfl⟩
    have hinv : orthReject v (x - (p + t • v)) = orthReject v (x - p) := by
      rw [sub_add_eq_sub_sub, orthReject_sub, orthReject_smul, orthReject_self_of_norm_eq_one hv,
        smul_zero, sub_zero]
    rw [dist_eq_norm, ← hinv]
    exact norm_orthReject_le hv (x - (p + t • v))

/-- For a unit vector $v$ and radius $\delta \ge 0$, a point $x$ belongs to
`Metric.closedTube δ p v` if and only if $\|\mathrm{orthReject}_v(x - p)\| \le \delta$. -/
theorem mem_closedTube_iff_norm_orthReject_le {v : E} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {p x : E} : x ∈ closedTube δ p v ↔ ‖orthReject v (x - p)‖ ≤ δ := by
  rw [closedTube_def, TauCeti.mem_cthickening_iff_infDist_le (lineThrough_nonempty p v) hδ,
    infDist_lineThrough_eq_norm_orthReject hv]

/-- If $x, y$ lie in the same closed $\delta$-tube ($\delta \ge 0$) with unit direction $v$, then
$\|\mathrm{orthReject}_v(x - y)\| \le 2\delta$. -/
theorem norm_orthReject_sub_le_two_mul_of_mem_closedTube {v : E} (hv : ‖v‖ = 1) {δ : ℝ}
    (hδ : 0 ≤ δ) {p x y : E} (hx : x ∈ closedTube δ p v) (hy : y ∈ closedTube δ p v) :
    ‖orthReject v (x - y)‖ ≤ 2 * δ := by
  have hx' : ‖orthReject v (x - p)‖ ≤ δ := (mem_closedTube_iff_norm_orthReject_le hv hδ).mp hx
  have hy' : ‖orthReject v (y - p)‖ ≤ δ := (mem_closedTube_iff_norm_orthReject_le hv hδ).mp hy
  have hsub : orthReject v (x - y) = orthReject v (x - p) - orthReject v (y - p) := by
    rw [← orthReject_sub, sub_sub_sub_cancel_right]
  linarith [norm_sub_le (orthReject v (x - p)) (orthReject v (y - p)), congrArg norm hsub]

/-- For unit vectors $v_1, v_2$, $\|\mathrm{orthReject}_{v_2}(v_1)\| = \mathrm{dirSine}(v_1, v_2)$.
-/
theorem norm_orthReject_unit_eq_dirSine {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ‖orthReject v₂ v₁‖ = dirSine v₁ v₂ := by
  have hpyth := norm_sq_eq_inner_sq_add_norm_orthReject_sq hv₂ v₁
  rw [hv₁, one_pow] at hpyth
  have hsq : ‖orthReject v₂ v₁‖ ^ 2 = 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by linarith
  rw [dirSine_of_norm_eq_one hv₁ hv₂, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For any two vectors $v_1, v_2 \in E$, `Metric.dirSine v₁ v₂ ≤ 1`. -/
theorem dirSine_le_one (v₁ v₂ : E) : dirSine v₁ v₂ ≤ 1 :=
  (Real.sqrt_le_sqrt (max_le zero_le_one (by linarith [sq_nonneg ⟪v₁, v₂⟫_ℝ]))).trans_eq
    Real.sqrt_one

/-- For unit vectors $v_1, v_2$,
$\|v_1 - v_2\| \cdot \|v_1 + v_2\| = 2 \, \mathrm{dirSine}(v_1, v_2)$. -/
theorem norm_sub_mul_norm_add_eq_two_mul_dirSine {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ‖v₁ - v₂‖ * ‖v₁ + v₂‖ = 2 * dirSine v₁ v₂ := by
  have hsub : ‖v₁ - v₂‖ ^ 2 = 2 - 2 * ⟪v₁, v₂⟫_ℝ := by rw [norm_sub_sq_real, hv₁, hv₂]; ring
  have hadd : ‖v₁ + v₂‖ ^ 2 = 2 + 2 * ⟪v₁, v₂⟫_ℝ := by rw [norm_add_sq_real, hv₁, hv₂]; ring
  have hnonneg : 0 ≤ 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
    have hpyth := norm_sq_eq_inner_sq_add_norm_orthReject_sq hv₂ v₁
    rw [hv₁] at hpyth
    nlinarith [sq_nonneg ‖orthReject v₂ v₁‖]
  have hsq : (‖v₁ - v₂‖ * ‖v₁ + v₂‖) ^ 2 = (2 * dirSine v₁ v₂) ^ 2 := by
    rw [mul_pow, hsub, hadd, mul_pow, dirSine_of_norm_eq_one hv₁ hv₂, Real.sq_sqrt hnonneg]; ring
  nlinarith [mul_nonneg (norm_nonneg (v₁ - v₂)) (norm_nonneg (v₁ + v₂)), dirSine_nonneg v₁ v₂]

/-- For unit vectors $v_1, v_2$,
$\mathrm{dirSine}(v_1, v_2) \le \min(\|v_1 - v_2\|, \|v_1 + v_2\|)$. -/
theorem dirSine_le_min_norm_sub_norm_add {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    dirSine v₁ v₂ ≤ min ‖v₁ - v₂‖ ‖v₁ + v₂‖ := by
  have h_sub : ∀ {w : E}, ‖w‖ = 1 → dirSine v₁ w ≤ ‖v₁ - w‖ := fun {w} hw ↦ by
    rw [← norm_orthReject_unit_eq_dirSine hv₁ hw]
    have heq : orthReject w (v₁ - w) = orthReject w v₁ := by
      rw [orthReject_sub, orthReject_self_of_norm_eq_one hw, sub_zero]
    exact heq ▸ norm_orthReject_le hw (v₁ - w)
  have hneg : ‖-v₂‖ = 1 := by rw [norm_neg, hv₂]
  exact le_min (h_sub hv₂) (by simpa [sub_neg_eq_add] using h_sub hneg)

/-- For unit vectors $v_1, v_2$,
$\min(\|v_1 - v_2\|, \|v_1 + v_2\|) \le \sqrt{2} \, \mathrm{dirSine}(v_1, v_2)$. -/
theorem min_norm_sub_norm_add_le_sqrt_two_mul_dirSine {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) : min ‖v₁ - v₂‖ ‖v₁ + v₂‖ ≤ √2 * dirSine v₁ v₂ := by
  set a : ℝ := ‖v₁ - v₂‖
  set b : ℝ := ‖v₁ + v₂‖
  set m : ℝ := min a b
  set M : ℝ := max a b
  have hm : 0 ≤ m := le_min (norm_nonneg _) (norm_nonneg _)
  have hpar : a ^ 2 + b ^ 2 = 4 := by
    have h₁ : a ^ 2 = 2 - 2 * ⟪v₁, v₂⟫_ℝ := by rw [norm_sub_sq_real, hv₁, hv₂]; ring
    have h₂ : b ^ 2 = 2 + 2 * ⟪v₁, v₂⟫_ℝ := by rw [norm_add_sq_real, hv₁, hv₂]; ring
    linarith
  have haM : a ^ 2 ≤ M ^ 2 := by nlinarith [le_max_left a b, norm_nonneg (v₁ - v₂)]
  have hbM : b ^ 2 ≤ M ^ 2 := by nlinarith [le_max_right a b, norm_nonneg (v₁ + v₂)]
  have hM2 : 2 ≤ M ^ 2 := by linarith
  have hprod : m * M = 2 * dirSine v₁ v₂ :=
    (min_mul_max a b).trans (norm_sub_mul_norm_add_eq_two_mul_dirSine hv₁ hv₂)
  have hsq : m ^ 2 ≤ (√2 * dirSine v₁ v₂) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hmul : 2 * m ^ 2 ≤ M ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg m)
    have heq : M ^ 2 * m ^ 2 = 4 * dirSine v₁ v₂ ^ 2 := by
      calc M ^ 2 * m ^ 2 = (m * M) ^ 2 := by ring
        _ = 4 * dirSine v₁ v₂ ^ 2 := by rw [hprod]; ring
    linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (dirSine_nonneg v₁ v₂)]

/-- If unit vectors $v_1, v_2$ satisfy $\mathrm{dirSine}(v_1, v_2) \le \sigma$, then $v_2$ lies in
$\overline{B}(v_1, \sqrt{2}\sigma)$ or $\overline{B}(-v_1, \sqrt{2}\sigma)$. -/
theorem mem_closedBall_or_neg_of_dirSine_le {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {σ : ℝ} (h : dirSine v₁ v₂ ≤ σ) :
    v₂ ∈ Metric.closedBall v₁ (√2 * σ) ∨ v₂ ∈ Metric.closedBall (-v₁) (√2 * σ) := by
  have hmin : min ‖v₁ - v₂‖ ‖v₁ + v₂‖ ≤ √2 * σ :=
    (min_norm_sub_norm_add_le_sqrt_two_mul_dirSine hv₁ hv₂).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2))
  rcases min_le_iff.mp hmin with hsub | hadd
  · exact Or.inl (by rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev])
  · exact Or.inr (by rwa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm])

/-- Triangle inequality for `Metric.dirSine` on the unit sphere of a real inner product space. -/
theorem dirSine_triangle {v₁ v₂ v₃ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hv₃ : ‖v₃‖ = 1) :
    dirSine v₁ v₃ ≤ dirSine v₁ v₂ + dirSine v₂ v₃ := by
  have hv₁_decomp : v₁ = ⟪v₁, v₂⟫_ℝ • v₂ + orthReject v₂ v₁ := by simp [orthReject_apply]
  have hrej : orthReject v₃ v₁ =
      ⟪v₁, v₂⟫_ℝ • orthReject v₃ v₂ + orthReject v₃ (orthReject v₂ v₁) := by
    conv_lhs => rw [hv₁_decomp]
    rw [orthReject_add, orthReject_smul]
  have hcs : |⟪v₁, v₂⟫_ℝ| ≤ 1 := by
    simpa [hv₁, hv₂] using abs_real_inner_le_norm v₁ v₂
  calc dirSine v₁ v₃
      = ‖orthReject v₃ v₁‖ := (norm_orthReject_unit_eq_dirSine hv₁ hv₃).symm
    _ ≤ |⟪v₁, v₂⟫_ℝ| * ‖orthReject v₃ v₂‖ + ‖orthReject v₃ (orthReject v₂ v₁)‖ := by
        rw [hrej, ← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
    _ ≤ 1 * ‖orthReject v₃ v₂‖ + ‖orthReject v₂ v₁‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
          (norm_orthReject_le hv₃ (orthReject v₂ v₁))
    _ = dirSine v₁ v₂ + dirSine v₂ v₃ := by
        rw [one_mul, norm_orthReject_unit_eq_dirSine hv₂ hv₃,
          norm_orthReject_unit_eq_dirSine hv₁ hv₂, add_comm]

/-! ### Sharp transverse tube-intersection bounds -/

/-- For unit vectors $v_1, v_2$ and any vector $w \in E$,
$(1 - |\langle v_1, v_2 \rangle_{\mathbb{R}}|) \|w\|^2 \le
\|\mathrm{orthReject}_{v_1}(w)\|^2 + \|\mathrm{orthReject}_{v_2}(w)\|^2$. -/
theorem one_sub_abs_inner_mul_norm_sq_le {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (w : E) :
    (1 - |⟪v₁, v₂⟫_ℝ|) * ‖w‖ ^ 2 ≤ ‖orthReject v₁ w‖ ^ 2 + ‖orthReject v₂ w‖ ^ 2 := by
  set a : ℝ := ⟪w, v₁⟫_ℝ
  set b : ℝ := ⟪w, v₂⟫_ℝ
  set c : ℝ := ⟪v₁, v₂⟫_ℝ
  set z : E := a • v₁ + b • v₂
  have hwz : ⟪w, z⟫_ℝ = a ^ 2 + b ^ 2 := by
    simp only [z, inner_add_right, real_inner_smul_right]; ring
  have hcs : (a ^ 2 + b ^ 2) ^ 2 ≤ ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← hwz, ← mul_pow]
    nlinarith [abs_real_inner_le_norm w z, mul_nonneg (norm_nonneg w) (norm_nonneg z),
      abs_nonneg ⟪w, z⟫_ℝ, sq_abs ⟪w, z⟫_ℝ]
  have hz_sq : ‖z‖ ^ 2 = a ^ 2 + 2 * a * b * c + b ^ 2 := by
    simp only [z, norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, hv₁, hv₂, mul_one,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have habc : 2 * a * b * c ≤ (a ^ 2 + b ^ 2) * |c| := by
    have h1 : a * b * c ≤ |a| * |b| * |c| := by
      simpa [abs_mul] using le_abs_self (a * b * c)
    have h2 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg c)]
  have hz_le : ‖z‖ ^ 2 ≤ (1 + |c|) * (a ^ 2 + b ^ 2) := by linarith
  have hab_le : a ^ 2 + b ^ 2 ≤ (1 + |c|) * ‖w‖ ^ 2 := by
    have hmul : (a ^ 2 + b ^ 2) ^ 2 ≤ (1 + |c|) * ‖w‖ ^ 2 * (a ^ 2 + b ^ 2) :=
      hcs.trans ((mul_le_mul_of_nonneg_left hz_le (sq_nonneg ‖w‖)).trans_eq (by ring))
    rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  linarith [norm_sq_eq_inner_sq_add_norm_orthReject_sq hv₁ w,
    norm_sq_eq_inner_sq_add_norm_orthReject_sq hv₂ w]

/-- Quadratic transverse projection inequality: for unit vectors $v_1, v_2$ and any $w \in E$,
$\mathrm{dirSine}(v_1, v_2)^2 \, \|w\|^2 \le
2 (\|\mathrm{orthReject}_{v_1}(w)\|^2 + \|\mathrm{orthReject}_{v_2}(w)\|^2)$. -/
theorem dirSine_sq_mul_norm_sq_le {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (w : E) :
    dirSine v₁ v₂ ^ 2 * ‖w‖ ^ 2 ≤ 2 * (‖orthReject v₁ w‖ ^ 2 + ‖orthReject v₂ w‖ ^ 2) := by
  have hcs : |⟪v₁, v₂⟫_ℝ| ≤ 1 := by simpa [hv₁, hv₂] using abs_real_inner_le_norm v₁ v₂
  have hnonneg : 0 ≤ 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by nlinarith [sq_abs ⟪v₁, v₂⟫_ℝ, abs_nonneg ⟪v₁, v₂⟫_ℝ]
  have hsine : dirSine v₁ v₂ ^ 2 ≤ 2 * (1 - |⟪v₁, v₂⟫_ℝ|) := by
    rw [dirSine_of_norm_eq_one hv₁ hv₂, Real.sq_sqrt hnonneg]
    nlinarith [sq_abs ⟪v₁, v₂⟫_ℝ, abs_nonneg ⟪v₁, v₂⟫_ℝ]
  calc dirSine v₁ v₂ ^ 2 * ‖w‖ ^ 2
      ≤ 2 * ((1 - |⟪v₁, v₂⟫_ℝ|) * ‖w‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right hsine (sq_nonneg ‖w‖)]
    _ ≤ 2 * (‖orthReject v₁ w‖ ^ 2 + ‖orthReject v₂ w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (one_sub_abs_inner_mul_norm_sq_le hv₁ hv₂ w) zero_le_two

/-- **Sharp transverse tube-intersection bound.** If $x, y \in E$ lie in the intersection of two
closed $\delta$-tubes ($\delta \ge 0$) with unit directions $v_1$ and $v_2$, then
$\mathrm{dirSine}(v_1, v_2) \, \mathrm{dist}(x, y) \le 4\delta$. -/
theorem dirSine_mul_dist_le_four_mul {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) {δ : ℝ}
    (hδ : 0 ≤ δ) {p₁ p₂ x y : E} (hx₁ : x ∈ closedTube δ p₁ v₁) (hy₁ : y ∈ closedTube δ p₁ v₁)
    (hx₂ : x ∈ closedTube δ p₂ v₂) (hy₂ : y ∈ closedTube δ p₂ v₂) :
    dirSine v₁ v₂ * dist x y ≤ 4 * δ := by
  have hb₁ := norm_orthReject_sub_le_two_mul_of_mem_closedTube hv₁ hδ hx₁ hy₁
  have hb₂ := norm_orthReject_sub_le_two_mul_of_mem_closedTube hv₂ hδ hx₂ hy₂
  have hb₁_sq : ‖orthReject v₁ (x - y)‖ ^ 2 ≤ 4 * δ ^ 2 := by
    nlinarith [norm_nonneg (orthReject v₁ (x - y))]
  have hb₂_sq : ‖orthReject v₂ (x - y)‖ ^ 2 ≤ 4 * δ ^ 2 := by
    nlinarith [norm_nonneg (orthReject v₂ (x - y))]
  have hsq : (dirSine v₁ v₂ * dist x y) ^ 2 ≤ (4 * δ) ^ 2 := by
    rw [dist_eq_norm, mul_pow]
    linarith [dirSine_sq_mul_norm_sq_le hv₁ hv₂ (x - y)]
  have hlhs : 0 ≤ dirSine v₁ v₂ * dist x y := mul_nonneg (dirSine_nonneg v₁ v₂) dist_nonneg
  nlinarith

/-- If two distinct points $x \neq y$ belong to the same closed $\delta$-tube ($\delta \ge 0$) with
unit direction $v$, then the unit chord direction $u = \|y - x\|^{-1} (y - x)$ satisfies
$\mathrm{dirSine}(u, v) \, \mathrm{dist}(x, y) \le 2\delta$. -/
theorem dirSine_unitChord_mul_dist_le_two_mul {v : E} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {p x y : E} (hxy : x ≠ y) (hx : x ∈ closedTube δ p v) (hy : y ∈ closedTube δ p v) :
    dirSine (‖y - x‖⁻¹ • (y - x)) v * dist x y ≤ 2 * δ := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  set u : E := ‖y - x‖⁻¹ • (y - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  calc dirSine u v * dist x y
      = ‖orthReject v u‖ * ‖y - x‖ := by
        rw [← norm_orthReject_unit_eq_dirSine hu hv, dist_comm, dist_eq_norm]
    _ = ‖y - x‖⁻¹ * ‖orthReject v (y - x)‖ * ‖y - x‖ := by
        rw [orthReject_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    _ = ‖orthReject v (y - x)‖ := by rw [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ 2 * δ := norm_orthReject_sub_le_two_mul_of_mem_closedTube hv hδ hy hx

/-! ### Codimension-one spherical and projective cap packing -/

/-- Orthogonal projection onto $(\mathbb{R} \cdot u)^{\perp}$ is $\sqrt{2}$-co-Lipschitz on the
spherical cap $S(0, 1) \cap \overline{B}(u, 1 / 2)$ around a unit vector $u$:
$\|v_1 - v_2\| \le \sqrt{2} \, \|\mathrm{orthReject}_u(v_1) - \mathrm{orthReject}_u(v_2)\|$. -/
theorem norm_sub_le_sqrt_two_mul_norm_orthReject_sub {u v₁ v₂ : E} (hu : ‖u‖ = 1)
    (hv₁ : v₁ ∈ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (1 / 2))
    (hv₂ : v₂ ∈ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (1 / 2)) :
    ‖v₁ - v₂‖ ≤ √2 * ‖orthReject u v₁ - orthReject u v₂‖ := by
  have hv₁_norm : ‖v₁‖ = 1 := by simpa using hv₁.1
  have hv₂_norm : ‖v₂‖ = 1 := by simpa using hv₂.1
  have hv₁_ball : ‖v₁ - u‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₁.2
  have hv₂_ball : ‖v₂ - u‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₂.2
  set t₁ : ℝ := ⟪v₁, u⟫_ℝ
  set t₂ : ℝ := ⟪v₂, u⟫_ℝ
  set y₁ : E := orthReject u v₁
  set y₂ : E := orthReject u v₂
  have ht₁ : 7 / 8 ≤ t₁ := by
    have hsq : ‖v₁ - u‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (v₁ - u)]
    rw [norm_sub_sq_real, hv₁_norm, hu] at hsq; linarith
  have ht₂ : 7 / 8 ≤ t₂ := by
    have hsq : ‖v₂ - u‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (v₂ - u)]
    rw [norm_sub_sq_real, hv₂_norm, hu] at hsq; linarith
  have hy₁_le : ‖y₁‖ ≤ 1 / 2 := by
    have heq : orthReject u (v₁ - u) = y₁ := by
      rw [orthReject_sub, orthReject_self_of_norm_eq_one hu, sub_zero]
    exact heq ▸ (norm_orthReject_le hu (v₁ - u)).trans hv₁_ball
  have hy₂_le : ‖y₂‖ ≤ 1 / 2 := by
    have heq : orthReject u (v₂ - u) = y₂ := by
      rw [orthReject_sub, orthReject_self_of_norm_eq_one hu, sub_zero]
    exact heq ▸ (norm_orthReject_le hu (v₂ - u)).trans hv₂_ball
  have hpyth₁ : t₁ ^ 2 + ‖y₁‖ ^ 2 = 1 := by
    simpa [hv₁_norm, eq_comm] using norm_sq_eq_inner_sq_add_norm_orthReject_sq hu v₁
  have hpyth₂ : t₂ ^ 2 + ‖y₂‖ ^ 2 = 1 := by
    simpa [hv₂_norm, eq_comm] using norm_sq_eq_inner_sq_add_norm_orthReject_sq hu v₂
  have hdiff_id : (t₁ - t₂) * (t₁ + t₂) = (‖y₂‖ - ‖y₁‖) * (‖y₁‖ + ‖y₂‖) := by linarith
  have habs_t : |t₁ - t₂| ≤ ‖y₁ - y₂‖ := by
    have hpos : 0 < t₁ + t₂ := by linarith
    have hsum_y : ‖y₁‖ + ‖y₂‖ ≤ t₁ + t₂ := by linarith
    have hy_nonneg : 0 ≤ ‖y₁‖ + ‖y₂‖ := add_nonneg (norm_nonneg y₁) (norm_nonneg y₂)
    have hmul : |t₁ - t₂| * (t₁ + t₂) ≤ ‖y₁ - y₂‖ * (t₁ + t₂) := by
      calc |t₁ - t₂| * (t₁ + t₂)
          = |(t₁ - t₂) * (t₁ + t₂)| := by rw [abs_mul, abs_of_pos hpos]
        _ = |‖y₁‖ - ‖y₂‖| * (‖y₁‖ + ‖y₂‖) := by
            rw [hdiff_id, abs_mul, abs_sub_comm, abs_of_nonneg hy_nonneg]
        _ ≤ ‖y₁ - y₂‖ * (‖y₁‖ + ‖y₂‖) :=
            mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le y₁ y₂) hy_nonneg
        _ ≤ ‖y₁ - y₂‖ * (t₁ + t₂) := mul_le_mul_of_nonneg_left hsum_y (norm_nonneg _)
    exact le_of_mul_le_mul_right hmul hpos
  have ht_sq : (t₁ - t₂) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    nlinarith [abs_nonneg (t₁ - t₂), sq_abs (t₁ - t₂), norm_nonneg (y₁ - y₂)]
  have hv_sq : ‖v₁ - v₂‖ ^ 2 ≤ (√2 * ‖y₁ - y₂‖) ^ 2 := by
    have hdecomp := norm_sq_eq_inner_sq_add_norm_orthReject_sq hu (v₁ - v₂)
    rw [inner_sub_left, orthReject_sub] at hdecomp
    rw [hdecomp, mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (y₁ - y₂)), norm_nonneg (v₁ - v₂)]

private lemma pairwise_le_dist_of_isSeparated {X : Type*} [PseudoMetricSpace X] {δ : ℝ≥0}
    {A : Set X} (h : Metric.IsSeparated δ A) : A.Pairwise fun x y ↦ (δ : ℝ) ≤ dist x y :=
  fun x hx y hy hne ↦ by
    have hlt : (δ : ℝ≥0∞) < edist x y := h hx hy hne
    rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at hlt
    exact hlt.le

/-- **Codimension-one spherical cap packing bound.** In a finite-dimensional real inner product
space $E$, any finite subset $S$ of the spherical cap $S(0, 1) \cap \overline{B}(u, r)$ around a
unit vector $u$ of radius $0 \le r \le 1 / 2$ whose distinct points satisfy
$\delta \le \mathrm{dist}(x, y)$ ($\delta > 0$) has cardinality at most
$(1 + 2\sqrt{2} r / \delta)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$. -/
theorem card_le_of_pairwise_le_dist_sphere_inter_closedBall [FiniteDimensional ℝ E] {u : E}
    (hu : ‖u‖ = 1) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) {S : Finset E}
    (hS : (S : Set E) ⊆ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r)
    (hsep : (S : Set E).Pairwise fun x y ↦ δ ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * √2 * r / δ) ^ (Module.finrank ℝ E - 1) := by
  classical
  let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let f : E → H := fun x ↦
    ⟨orthReject u x, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (inner_orthReject_self hu x)⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hdim : Module.finrank ℝ H = Module.finrank ℝ E - 1 := by
    have hsum : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ H = Module.finrank ℝ E :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne] at hsum
    omega
  have hcap_half : ∀ {x : E}, x ∈ S → x ∈ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (1 / 2) :=
    fun hx ↦ ⟨(hS hx).1, Metric.closedBall_subset_closedBall hr (hS hx).2⟩
  have hdist_le : ∀ {x y : E}, x ∈ S → y ∈ S → dist x y ≤ √2 * dist (f x) (f y) := by
    intro x y hx hy
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact norm_sub_le_sqrt_two_mul_norm_orthReject_sub hu (hcap_half hx) (hcap_half hy)
  have hinj : Set.InjOn f (S : Set E) := fun x hx y hy hfxy ↦
    dist_le_zero.mp (by simpa [hfxy] using hdist_le hx hy)
  let r₀ : ℝ≥0 := ⟨r, hr₀⟩
  have hball : ((S.image f : Finset H) : Set H) ⊆ Metric.closedBall (0 : H) r₀ := by
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    have hx_ball : ‖x - u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hS hx).2
    rw [Metric.mem_closedBall, dist_zero_right]
    have heq : orthReject u (x - u) = orthReject u x := by
      rw [orthReject_sub, orthReject_self_of_norm_eq_one hu, sub_zero]
    change ‖orthReject u x‖ ≤ r
    exact heq ▸ (norm_orthReject_le hu (x - u)).trans hx_ball
  have hsqrt_pos : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  set ε₀ : ℝ := δ / √2
  have hε₀ : 0 < ε₀ := div_pos hδ hsqrt_pos
  have hbound_lt : ∀ t ∈ Set.Ioo 0 ε₀,
      (S.card : ℝ) ≤ (1 + 2 * r / t) ^ (Module.finrank ℝ E - 1) := by
    rintro t ⟨ht₀, ht_lt⟩
    let ε : ℝ≥0 := ⟨t, ht₀.le⟩
    have hε : ε ≠ 0 := NNReal.coe_ne_zero.mp ht₀.ne'
    have hsep_img : Metric.IsSeparated ε ((S.image f : Finset H) : Set H) := by
      rw [Finset.coe_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : δ ≤ dist x y := hsep hx hy fun h ↦ hne (congrArg f h)
      have hε₀_le : ε₀ ≤ dist (f x) (f y) := by
        rw [div_le_iff₀' hsqrt_pos]
        exact hxy.trans (hdist_le hx hy)
      rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist]
      exact ht_lt.trans_le hε₀_le
    have hpack := TauCeti.card_le_of_isSeparated_of_subset_closedBall hε hsep_img hball
    rwa [Finset.card_image_of_injOn hinj, hdim] at hpack
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 2 * r / t) ^ (Module.finrank ℝ E - 1)) ε₀ :=
    (continuousAt_const.add (continuousAt_const.div continuousAt_id hε₀.ne')).pow _
  have hlim : (S.card : ℝ) ≤ (1 + 2 * r / ε₀) ^ (Module.finrank ℝ E - 1) := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    rcases Metric.continuousAt_iff.mp hcont η hη with ⟨ρ, hρ, hclose⟩
    set d : ℝ := min (ε₀ / 2) (ρ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε₀) (half_pos hρ)
    have ht_mem : ε₀ - d ∈ Set.Ioo 0 ε₀ :=
      ⟨by linarith [min_le_left (ε₀ / 2) (ρ / 2)], sub_lt_self ε₀ hd_pos⟩
    have ht_dist : dist (ε₀ - d) ε₀ < ρ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
      linarith [min_le_right (ε₀ / 2) (ρ / 2)]
    have hclose' := hclose ht_dist
    rw [Real.dist_eq] at hclose'
    linarith [hbound_lt (ε₀ - d) ht_mem, (abs_lt.mp hclose').2]
  have hratio : 1 + 2 * r / ε₀ = 1 + 2 * √2 * r / δ := by
    dsimp only [ε₀]
    have := hsqrt_pos.ne'
    have := hδ.ne'
    field_simp
  rwa [hratio] at hlim

/-- **Codimension-one spherical cap packing bound (`Metric.IsSeparated` form).** In a
finite-dimensional real inner product space $E$, any $\delta$-separated ($\delta \neq 0$) finite
subset $S$ of the spherical cap $S(0, 1) \cap \overline{B}(u, r)$ around a unit vector $u$ of
radius $0 \le r \le 1 / 2$ has cardinality at most
$(1 + 2\sqrt{2} r / \delta)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$. -/
theorem card_le_of_isSeparated_sphere_inter_closedBall [FiniteDimensional ℝ E] {u : E}
    (hu : ‖u‖ = 1) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) {δ : ℝ≥0} (hδ : δ ≠ 0)
    {S : Finset E} (hS : (S : Set E) ⊆ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r)
    (hsep : Metric.IsSeparated δ (S : Set E)) :
    (S.card : ℝ) ≤ (1 + 2 * √2 * r / δ) ^ (Module.finrank ℝ E - 1) :=
  card_le_of_pairwise_le_dist_sphere_inter_closedBall hu hr₀ hr
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)) hS (pairwise_le_dist_of_isSeparated hsep)

/-- **Codimension-one projective cap packing bound.** In a finite-dimensional real inner product
space $E$, any finite subset $S$ of the projective cap
$\{v \in S(0, 1) : \mathrm{dirSine}(u, v) \le \sigma_0\}$ around a unit vector $u$ with
$0 \le \sigma_0 \le 1 / (2\sqrt{2})$ whose distinct points satisfy $\delta \le \mathrm{dist}(x, y)$
($\delta > 0$) has cardinality at most
$2 (1 + 4\sigma_0 / \delta)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$. -/
theorem card_le_of_pairwise_le_dist_sphere_dirSine_le [FiniteDimensional ℝ E] {u : E}
    (hu : ‖u‖ = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ ≤ 1 / (2 * √2)) {δ : ℝ} (hδ : 0 < δ)
    {S : Finset E} (hS : (S : Set E) ⊆ {v : E | v ∈ Metric.sphere (0 : E) 1 ∧ dirSine u v ≤ σ₀})
    (hsep : (S : Set E).Pairwise fun x y ↦ δ ≤ dist x y) :
    (S.card : ℝ) ≤ 2 * (1 + 4 * σ₀ / δ) ^ (Module.finrank ℝ E - 1) := by
  classical
  set r : ℝ := √2 * σ₀
  have hr₀ : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg 2) hσ₀
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hr : r ≤ 1 / 2 := by
    calc √2 * σ₀ ≤ √2 * (1 / (2 * √2)) := mul_le_mul_of_nonneg_left hσ hsqrt_pos.le
      _ = 1 / 2 := by have := hsqrt_pos.ne'; field_simp
  let S₁ : Finset E := S.filter (· ∈ Metric.closedBall u r)
  let S₂ : Finset E := S.filter (· ∈ Metric.closedBall (-u) r)
  have hcov : S ⊆ S₁ ∪ S₂ := fun v hv ↦ by
    have hv_norm : ‖v‖ = 1 := by simpa using (hS hv).1
    rcases mem_closedBall_or_neg_of_dirSine_le hu hv_norm (hS hv).2 with hb₁ | hb₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hb₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hb₂⟩)
  have hcard_real : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S₁ S₂)
  have hS₁_sub : (S₁ : Set E) ⊆ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r := by
    intro v hv
    simp only [S₁, Finset.coe_filter, Set.mem_ofPred_eq] at hv
    exact ⟨(hS hv.1).1, hv.2⟩
  have hS₂_sub : (S₂ : Set E) ⊆ Metric.sphere (0 : E) 1 ∩ Metric.closedBall (-u) r := by
    intro v hv
    simp only [S₂, Finset.coe_filter, Set.mem_ofPred_eq] at hv
    exact ⟨(hS hv.1).1, hv.2⟩
  have hsep₁ : (S₁ : Set E).Pairwise fun x y ↦ δ ≤ dist x y :=
    hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
  have hsep₂ : (S₂ : Set E).Pairwise fun x y ↦ δ ≤ dist x y :=
    hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
  have hneg_u : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hb₁ := card_le_of_pairwise_le_dist_sphere_inter_closedBall hu hr₀ hr hδ hS₁_sub hsep₁
  have hb₂ := card_le_of_pairwise_le_dist_sphere_inter_closedBall hneg_u hr₀ hr hδ hS₂_sub hsep₂
  have hrad : 2 * √2 * r = 4 * σ₀ := by
    calc 2 * √2 * (√2 * σ₀) = 2 * (√2 * √2) * σ₀ := by ring
      _ = 4 * σ₀ := by rw [Real.mul_self_sqrt zero_le_two]; ring
  rw [hrad] at hb₁ hb₂
  linarith

/-- **Codimension-one projective cap packing bound (`Metric.IsSeparated` form).** In a
finite-dimensional real inner product space $E$, any $\delta$-separated ($\delta \neq 0$) finite
subset $S$ of the projective cap $\{v \in S(0, 1) : \mathrm{dirSine}(u, v) \le \sigma_0\}$ around a
unit vector $u$ with $0 \le \sigma_0 \le 1 / (2\sqrt{2})$ has cardinality at most
$2 (1 + 4\sigma_0 / \delta)^{\mathrm{finrank}_{\mathbb{R}} E - 1}$. -/
theorem card_le_of_isSeparated_sphere_dirSine_le [FiniteDimensional ℝ E] {u : E}
    (hu : ‖u‖ = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ ≤ 1 / (2 * √2)) {δ : ℝ≥0} (hδ : δ ≠ 0)
    {S : Finset E} (hS : (S : Set E) ⊆ {v : E | v ∈ Metric.sphere (0 : E) 1 ∧ dirSine u v ≤ σ₀})
    (hsep : Metric.IsSeparated δ (S : Set E)) :
    (S.card : ℝ) ≤ 2 * (1 + 4 * σ₀ / δ) ^ (Module.finrank ℝ E - 1) :=
  card_le_of_pairwise_le_dist_sphere_dirSine_le hu hσ₀ hσ
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)) hS (pairwise_le_dist_of_isSeparated hsep)

/-! ### Nontrivial witness in the Euclidean plane -/

/-- Domain-authentic witness in the Euclidean plane $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):
orthogonal unit vectors achieve `Metric.dirSine = 1`, whereas collinear (identical and antipodal)
unit vectors achieve `Metric.dirSine = 0`. -/
theorem exists_unit_orthogonal_and_collinear_dirSine_euclideanSpace :
    ∃ e₀ e₁ : EuclideanSpace ℝ (Fin 2),
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧
      dirSine e₀ e₁ = 1 ∧ dirSine e₀ e₀ = 0 ∧ dirSine e₀ (-e₀) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := horth.2 (by decide)
  refine ⟨e₀, e₁, he₀, he₁, he₀₁, ?_, dirSine_self_of_norm_eq_one he₀, ?_⟩
  · rw [dirSine_of_norm_eq_one he₀ he₁]; simp [he₀₁]
  · rw [dirSine_neg_right, dirSine_self_of_norm_eq_one he₀]

end DirSine

end Metric
