module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Lp.ProdLp.Rotation
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Unit-Normal Polyhedral Presentations, Facet Stratification, and Ridge Nullity

This module formulates finite unit-normal half-space presentations of convex polyhedra on
finite-dimensional real Hilbert spaces, proves their topological closure, facet stratification,
local half-space neighborhood structure around open facets, and `(finrank ℝ F - 1)`-dimensional
Euclidean Hausdorff nullity of codimension-two boundary ridges under pairwise distinct outer
normals, and constructs both the positive unit-cube witness `(0, 1)^n` and the non-convex planar
L-shaped Lipschitz polygon `(-1, 1)^2 \ [0, 1)^2`.

## Main declarations

* `TauCeti.polyhedronHyperplane`, `TauCeti.openPolyhedron`, `TauCeti.closedPolyhedron`,
  `TauCeti.polyhedronFacet`, `TauCeti.openPolyhedronFacet`, `TauCeti.polyhedronRidge`,
  `TauCeti.polyhedronRidgeLocus`: bounding hyperplanes $H_i(\nu, c)$, open polyhedron
  $\Omega(\nu, c)$, closed half-space intersection $P(\nu, c)$, boundary facets $\Gamma_i(\nu, c)$,
  open facets $\Gamma_i^\circ(\nu, c)$, pairwise boundary ridges $R_{ij}(\nu, c)$, and singular
  ridge locus $\Sigma(\nu, c)$, with `_def` and `@[simp, grind =]` membership APIs.
* `TauCeti.isLipschitzDomain_openPolyhedron`, `TauCeti.isOpen_openPolyhedron`,
  `TauCeti.convex_openPolyhedron`, `TauCeti.interior_closedPolyhedron`,
  `TauCeti.closure_openPolyhedron_eq_closedPolyhedron`,
  `TauCeti.polyhedronFacet_eq_closedPolyhedron_inter`,
  `TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet`,
  `TauCeti.frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus`,
  `TauCeti.pairwise_disjoint_openPolyhedronFacet`,
  `TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace`: Lipschitz domain regularity, topological
  closure, facet decomposition, and local flat half-space neighborhoods of open facets.
* `TauCeti.euclideanHausdorffMeasure_inter_hyperplanes_eq_zero`,
  `TauCeti.euclideanHausdorffMeasure_polyhedronRidge_eq_zero`,
  `TauCeti.euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero`,
  `TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero`: codimension-two boundary
  ridge $\mathcal{H}^{n-1}$-nullity under pairwise distinct unit outer normals.
* `TauCeti.unitCubeNormal`, `TauCeti.unitCubeThreshold`, `TauCeti.openPolyhedron_unitCube`,
  `TauCeti.euclideanHausdorffMeasure_polyhedronFacet_unitCube`,
  `TauCeti.lShapedPolygon`, `TauCeti.not_convex_lShapedPolygon`,
  `TauCeti.isLipschitzDomain_lShapedPolygon`: concrete unit-cube and non-convex L-shaped polygon
  witnesses.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

section PolyhedralPresentation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

/-- The `i`-th bounding affine hyperplane `{x ∈ F | ⟪x, ν i⟫ = c i}` of a half-space
presentation `(ν, c)`. -/
def polyhedronHyperplane (ν : ι → F) (c : ι → ℝ) (i : ι) : Set F :=
  {x | ⟪x, ν i⟫ = c i}

/-- Explicit definition of `TauCeti.polyhedronHyperplane`. -/
theorem polyhedronHyperplane_def (ν : ι → F) (c : ι → ℝ) (i : ι) :
    polyhedronHyperplane ν c i = {x | ⟪x, ν i⟫ = c i} :=
  rfl

/-- Pointwise membership in `TauCeti.polyhedronHyperplane`. -/
@[simp, grind =]
theorem mem_polyhedronHyperplane_iff {ν : ι → F} {c : ι → ℝ} {i : ι} {x : F} :
    x ∈ polyhedronHyperplane ν c i ↔ ⟪x, ν i⟫ = c i :=
  Iff.rfl

/-- The open polyhedral domain `{x ∈ F | ∀ i, ⟪x, ν i⟫ < c i}` cut out by strict half-space
inequalities. -/
def openPolyhedron (ν : ι → F) (c : ι → ℝ) : Set F :=
  {x | ∀ i, ⟪x, ν i⟫ < c i}

/-- Explicit definition of `TauCeti.openPolyhedron`. -/
theorem openPolyhedron_def (ν : ι → F) (c : ι → ℝ) :
    openPolyhedron ν c = {x | ∀ i, ⟪x, ν i⟫ < c i} :=
  rfl

/-- Pointwise membership in `TauCeti.openPolyhedron`. -/
@[simp, grind =]
theorem mem_openPolyhedron_iff {ν : ι → F} {c : ι → ℝ} {x : F} :
    x ∈ openPolyhedron ν c ↔ ∀ i, ⟪x, ν i⟫ < c i :=
  Iff.rfl

/-- The closed half-space intersection `{x ∈ F | ∀ i, ⟪x, ν i⟫ ≤ c i}` associated with `(ν, c)`. -/
def closedPolyhedron (ν : ι → F) (c : ι → ℝ) : Set F :=
  {x | ∀ i, ⟪x, ν i⟫ ≤ c i}

/-- Explicit definition of `TauCeti.closedPolyhedron`. -/
theorem closedPolyhedron_def (ν : ι → F) (c : ι → ℝ) :
    closedPolyhedron ν c = {x | ∀ i, ⟪x, ν i⟫ ≤ c i} :=
  rfl

/-- Pointwise membership in `TauCeti.closedPolyhedron`. -/
@[simp, grind =]
theorem mem_closedPolyhedron_iff {ν : ι → F} {c : ι → ℝ} {x : F} :
    x ∈ closedPolyhedron ν c ↔ ∀ i, ⟪x, ν i⟫ ≤ c i :=
  Iff.rfl

/-- The `i`-th boundary facet `frontier (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i`. -/
def polyhedronFacet (ν : ι → F) (c : ι → ℝ) (i : ι) : Set F :=
  frontier (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i

/-- Explicit definition of `TauCeti.polyhedronFacet`. -/
theorem polyhedronFacet_def (ν : ι → F) (c : ι → ℝ) (i : ι) :
    polyhedronFacet ν c i = frontier (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i :=
  rfl

/-- Pointwise membership in `TauCeti.polyhedronFacet`. -/
@[simp, grind =]
theorem mem_polyhedronFacet_iff {ν : ι → F} {c : ι → ℝ} {i : ι} {x : F} :
    x ∈ polyhedronFacet ν c i ↔ x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i :=
  Iff.rfl

/-- The `i`-th open facet (strict facet interior) consisting of frontier points lying on the
`i`-th hyperplane and strictly inside all remaining half-spaces. -/
def openPolyhedronFacet (ν : ι → F) (c : ι → ℝ) (i : ι) : Set F :=
  {x | x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i ∧ ∀ j, j ≠ i → ⟪x, ν j⟫ < c j}

/-- Explicit definition of `TauCeti.openPolyhedronFacet`. -/
theorem openPolyhedronFacet_def (ν : ι → F) (c : ι → ℝ) (i : ι) :
    openPolyhedronFacet ν c i =
      {x | x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i ∧ ∀ j, j ≠ i → ⟪x, ν j⟫ < c j} :=
  rfl

/-- Pointwise membership in `TauCeti.openPolyhedronFacet`. -/
@[simp, grind =]
theorem mem_openPolyhedronFacet_iff {ν : ι → F} {c : ι → ℝ} {i : ι} {x : F} :
    x ∈ openPolyhedronFacet ν c i ↔
      x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i ∧ ∀ j, j ≠ i → ⟪x, ν j⟫ < c j :=
  Iff.rfl

/-- The pairwise boundary ridge `frontier (openPolyhedron ν c) ∩ H_i ∩ H_j`. -/
def polyhedronRidge (ν : ι → F) (c : ι → ℝ) (i j : ι) : Set F :=
  frontier (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i ∩ polyhedronHyperplane ν c j

/-- Explicit definition of `TauCeti.polyhedronRidge`. -/
theorem polyhedronRidge_def (ν : ι → F) (c : ι → ℝ) (i j : ι) :
    polyhedronRidge ν c i j =
      frontier (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i ∩ polyhedronHyperplane ν c j :=
  rfl

/-- Pointwise membership in `TauCeti.polyhedronRidge`. -/
@[simp, grind =]
theorem mem_polyhedronRidge_iff {ν : ι → F} {c : ι → ℝ} {i j : ι} {x : F} :
    x ∈ polyhedronRidge ν c i j ↔
      (x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i) ∧ ⟪x, ν j⟫ = c j :=
  Iff.rfl

/-- The singular boundary ridge locus `⋃ i, ⋃ j ≠ i, polyhedronRidge ν c i j`. -/
def polyhedronRidgeLocus (ν : ι → F) (c : ι → ℝ) : Set F :=
  ⋃ i, ⋃ (j : ι) (_ : j ≠ i), polyhedronRidge ν c i j

/-- Explicit definition of `TauCeti.polyhedronRidgeLocus`. -/
theorem polyhedronRidgeLocus_def (ν : ι → F) (c : ι → ℝ) :
    polyhedronRidgeLocus ν c = ⋃ i, ⋃ (j : ι) (_ : j ≠ i), polyhedronRidge ν c i j :=
  rfl

/-- Pointwise membership in `TauCeti.polyhedronRidgeLocus`. -/
@[simp, grind =]
theorem mem_polyhedronRidgeLocus_iff {ν : ι → F} {c : ι → ℝ} {x : F} :
    x ∈ polyhedronRidgeLocus ν c ↔
      ∃ i j, j ≠ i ∧ (x ∈ frontier (openPolyhedron ν c) ∧ ⟪x, ν i⟫ = c i) ∧ ⟪x, ν j⟫ = c j := by
  simp only [polyhedronRidgeLocus, mem_iUnion, mem_polyhedronRidge_iff, exists_prop]

/-- Every bounding hyperplane `polyhedronHyperplane ν c i` is closed. -/
theorem isClosed_polyhedronHyperplane (ν : ι → F) (c : ι → ℝ) (i : ι) :
    IsClosed (polyhedronHyperplane ν c i) :=
  isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-- Every boundary facet `polyhedronFacet ν c i` is closed. -/
theorem isClosed_polyhedronFacet (ν : ι → F) (c : ι → ℝ) (i : ι) :
    IsClosed (polyhedronFacet ν c i) :=
  isClosed_frontier.inter (isClosed_polyhedronHyperplane ν c i)

/-- Every boundary facet is Borel measurable when `F` carries its Borel `σ`-algebra. -/
theorem measurableSet_polyhedronFacet [MeasurableSpace F] [BorelSpace F]
    (ν : ι → F) (c : ι → ℝ) (i : ι) :
    MeasurableSet (polyhedronFacet ν c i) :=
  (isClosed_polyhedronFacet ν c i).measurableSet

/-- Every open polyhedron `openPolyhedron ν c` is convex. -/
theorem convex_openPolyhedron (ν : ι → F) (c : ι → ℝ) : Convex ℝ (openPolyhedron ν c) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy i
  · calc a * ⟪x, ν i⟫ + b * ⟪y, ν i⟫
        < a * c i + b * c i :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha_pos)
            (mul_le_mul_of_nonneg_left (hy i).le hb)
      _ = c i := by rw [← add_mul, hab, one_mul]

/-- Every closed polyhedron `closedPolyhedron ν c` is closed. -/
theorem isClosed_closedPolyhedron (ν : ι → F) (c : ι → ℝ) : IsClosed (closedPolyhedron ν c) := by
  have h_eq : closedPolyhedron ν c = ⋂ i, {x : F | ⟪x, ν i⟫ ≤ c i} := by ext x; simp
  rw [h_eq]
  exact isClosed_iInter fun i => isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Every closed polyhedron `closedPolyhedron ν c` is convex. -/
theorem convex_closedPolyhedron (ν : ι → F) (c : ι → ℝ) : Convex ℝ (closedPolyhedron ν c) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪x, ν i⟫ + b * ⟪y, ν i⟫
      ≤ a * c i + b * c i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul, hab, one_mul]

/-- Every finite intersection `openPolyhedron ν c` of open half-spaces is open. -/
theorem isOpen_openPolyhedron [Finite ι] (ν : ι → F) (c : ι → ℝ) :
    IsOpen (openPolyhedron ν c) := by
  have h_eq : openPolyhedron ν c = ⋂ i, {x : F | ⟪x, ν i⟫ < c i} := by ext x; simp
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_id.inner continuous_const) continuous_const

/-- Every open convex polyhedron `openPolyhedron ν c` on a real inner product space `F` admitting a
surjective affine isometry onto `WithLp 2 (ℝ × E)` is a Lipschitz domain modeled on `ℝ × E`. -/
theorem isLipschitzDomain_openPolyhedron {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ι] (ν : ι → F) (c : ι → ℝ)
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) : (openPolyhedron ν c).IsLipschitzDomain E :=
  (convex_openPolyhedron ν c).isLipschitzDomain_of_affineIsometryEquiv (isOpen_openPolyhedron ν c) e

/-- The closure of `openPolyhedron ν c` is always contained in `closedPolyhedron ν c`. -/
theorem closure_openPolyhedron_subset_closedPolyhedron (ν : ι → F) (c : ι → ℝ) :
    closure (openPolyhedron ν c) ⊆ closedPolyhedron ν c :=
  closure_minimal (fun _ hx i => (hx i).le) (isClosed_closedPolyhedron ν c)

/-- For finite `ι` and nonzero normals `ν i ≠ 0`, the interior of `closedPolyhedron ν c` is
`openPolyhedron ν c`. -/
theorem interior_closedPolyhedron [Finite ι] {ν : ι → F} (hν : ∀ i, ν i ≠ 0) (c : ι → ℝ) :
    interior (closedPolyhedron ν c) = openPolyhedron ν c := by
  refine Subset.antisymm ?_ (interior_maximal (fun _ hx i => (hx i).le) (isOpen_openPolyhedron ν c))
  intro x hx i
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hν_pos : 0 < ‖ν i‖ := norm_pos_iff.2 (hν i)
  set y : F := x + (ε / (2 * ‖ν i‖)) • ν i
  have hy_mem : y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm]
    have hsub : y - x = (ε / (2 * ‖ν i‖)) • ν i := by simp [y]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ε / (2 * ‖ν i‖) * ‖ν i‖ = ε / 2 := by field_simp [hν_pos.ne']
    rw [h1]
    exact half_lt_self hε
  have hy_le : ⟪y, ν i⟫ ≤ c i := hball hy_mem i
  have hy_inner : ⟪y, ν i⟫ = ⟪x, ν i⟫ + ε / 2 * ‖ν i‖ := by
    simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hν_pos.ne']
  have hprod_pos : 0 < ε / 2 * ‖ν i‖ := by positivity
  linarith

/-- For finite `ι`, each boundary facet coincides with `closure (openPolyhedron ν c) ∩ H_i`. -/
theorem polyhedronFacet_eq_closure_inter [Finite ι] (ν : ι → F) (c : ι → ℝ) (i : ι) :
    polyhedronFacet ν c i = closure (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i := by
  ext x
  rw [mem_polyhedronFacet_iff, (isOpen_openPolyhedron ν c).frontier_eq, Set.mem_sdiff,
    mem_inter_iff, mem_polyhedronHyperplane_iff]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hxΩ => ?_⟩, h.2⟩⟩
  exact (hxΩ i).ne h.2

/-- When `openPolyhedron ν c` is nonempty, its closure equals `closedPolyhedron ν c`. -/
theorem closure_openPolyhedron_eq_closedPolyhedron {ν : ι → F} {c : ι → ℝ}
    (hne : (openPolyhedron ν c).Nonempty) :
    closure (openPolyhedron ν c) = closedPolyhedron ν c := by
  refine (closure_openPolyhedron_subset_closedPolyhedron ν c).antisymm fun x hx => ?_
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxx₀ : x = x₀
  · exact ⟨x₀, hx₀, by simpa [hxx₀] using hε⟩
  have hdist : 0 < ‖x₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxx₀))
  set t : ℝ := min (1 / 2) (ε / (2 * ‖x₀ - x‖))
  have ht_pos : 0 < t := by positivity
  refine ⟨(1 - t) • x + t • x₀, ?_, ?_⟩
  · intro i
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc (1 - t) * ⟪x, ν i⟫ + t * ⟪x₀, ν i⟫
        < (1 - t) * c i + t * c i :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i) (by linarith))
            (mul_lt_mul_of_pos_left (hx₀ i) ht_pos)
      _ = c i := by ring
  · rw [dist_eq_norm]
    have hsub : x - ((1 - t) • x + t • x₀) = t • (x - x₀) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
    have ht_le : t ≤ ε / (2 * ‖x₀ - x‖) := min_le_right _ _
    calc t * ‖x₀ - x‖ ≤ ε / (2 * ‖x₀ - x‖) * ‖x₀ - x‖ :=
          mul_le_mul_of_nonneg_right ht_le hdist.le
      _ = ε / 2 := by field_simp [hdist.ne']
      _ < ε := half_lt_self hε

/-- When `openPolyhedron ν c` is nonempty and `ι` is finite, each facet equals
`closedPolyhedron ν c ∩ H_i`. -/
theorem polyhedronFacet_eq_closedPolyhedron_inter [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hne : (openPolyhedron ν c).Nonempty) (i : ι) :
    polyhedronFacet ν c i = closedPolyhedron ν c ∩ polyhedronHyperplane ν c i := by
  rw [polyhedronFacet_eq_closure_inter, closure_openPolyhedron_eq_closedPolyhedron hne]

/-- When `openPolyhedron ν c` is nonempty and `ι` is finite, the `i`-th open facet is cut out by
`⟪x, ν i⟫ = c i` and `⟪x, ν j⟫ < c j` for all `j ≠ i`. -/
theorem openPolyhedronFacet_eq_of_nonempty [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hne : (openPolyhedron ν c).Nonempty) (i : ι) :
    openPolyhedronFacet ν c i = {x | ⟪x, ν i⟫ = c i ∧ ∀ j, j ≠ i → ⟪x, ν j⟫ < c j} := by
  ext x
  rw [mem_openPolyhedronFacet_iff, (isOpen_openPolyhedron ν c).frontier_eq,
    closure_openPolyhedron_eq_closedPolyhedron hne, Set.mem_sdiff, mem_ofPred_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun j => ?_, fun hxΩ => (hxΩ i).ne h.1⟩, h⟩⟩
  by_cases hji : j = i
  · subst hji; exact h.1.le
  · exact (h.2 j hji).le

/-- Unconditionally, the frontier of `openPolyhedron ν c` is the union of its facets. -/
theorem frontier_openPolyhedron_eq_iUnion_polyhedronFacet [Finite ι] (ν : ι → F) (c : ι → ℝ) :
    frontier (openPolyhedron ν c) = ⋃ i, polyhedronFacet ν c i := by
  ext x
  simp only [mem_iUnion, mem_polyhedronFacet_iff]
  refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
  have hx_cl : x ∈ closedPolyhedron ν c :=
    closure_openPolyhedron_subset_closedPolyhedron ν c (frontier_subset_closure hx)
  have hx_not : x ∉ openPolyhedron ν c := by
    rw [(isOpen_openPolyhedron ν c).frontier_eq] at hx
    exact hx.2
  rw [mem_openPolyhedron_iff] at hx_not
  push Not at hx_not
  obtain ⟨i, hi⟩ := hx_not
  exact ⟨i, hx, le_antisymm (hx_cl i) hi⟩

/-- Unconditionally, the frontier of `openPolyhedron ν c` decomposes into the union of the open
facets together with the singular ridge locus. -/
theorem frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus [Finite ι]
    (ν : ι → F) (c : ι → ℝ) :
    frontier (openPolyhedron ν c) =
      (⋃ i, openPolyhedronFacet ν c i) ∪ polyhedronRidgeLocus ν c := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, hxi⟩ := mem_iUnion.1
      ((frontier_openPolyhedron_eq_iUnion_polyhedronFacet ν c).subset hx)
    have hx_cl : x ∈ closedPolyhedron ν c :=
      closure_openPolyhedron_subset_closedPolyhedron ν c (frontier_subset_closure hx)
    by_cases hall : ∀ j, j ≠ i → ⟪x, ν j⟫ < c j
    · exact Or.inl (mem_iUnion.2 ⟨i, hx, hxi, hall⟩)
    · push Not at hall
      obtain ⟨j, hji, hxj⟩ := hall
      exact Or.inr (mem_polyhedronRidgeLocus_iff.2
        ⟨i, j, hji, ⟨hx, hxi⟩, le_antisymm (hx_cl j) hxj⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hxi, -, -⟩ := mem_iUnion.1 hx
      exact hxi
    · obtain ⟨i, j, -, ⟨hxi, -⟩, -⟩ := mem_polyhedronRidgeLocus_iff.1 hx
      exact hxi

/-- The open facets `openPolyhedronFacet ν c i` are pairwise disjoint. -/
theorem pairwise_disjoint_openPolyhedronFacet (ν : ι → F) (c : ι → ℝ) :
    Pairwise (Function.onFun Disjoint (openPolyhedronFacet ν c)) := by
  intro i j hij
  change Disjoint (openPolyhedronFacet ν c i) (openPolyhedronFacet ν c j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact (hxi.2.2 j hij.symm).ne hxj.2.1

/-- Every open facet is disjoint from the singular ridge locus. -/
theorem disjoint_openPolyhedronFacet_polyhedronRidgeLocus (ν : ι → F) (c : ι → ℝ) (i : ι) :
    Disjoint (openPolyhedronFacet ν c i) (polyhedronRidgeLocus ν c) := by
  rw [Set.disjoint_left]
  intro x hxi hxr
  obtain ⟨k, j, hjk, ⟨-, hxk⟩, hxj⟩ := mem_polyhedronRidgeLocus_iff.1 hxr
  by_cases hki : k = i
  · subst hki
    exact (hxi.2.2 j hjk).ne hxj
  · exact (hxi.2.2 k hki).ne hxk

/-- Around every point `x` of an open facet `openPolyhedronFacet ν c i`, a small open ball meets
`openPolyhedron ν c` in the single half-space `{z | ⟪z, ν i⟫ < c i}` and meets
`frontier (openPolyhedron ν c)` in the hyperplane `polyhedronHyperplane ν c i`. -/
theorem exists_ball_inter_openPolyhedron_eq_halfSpace [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ) {i : ι} {x : F} (hx : x ∈ openPolyhedronFacet ν c i) :
    ∃ δ > 0, openPolyhedron ν c ∩ ball x δ = {z : F | ⟪z, ν i⟫ < c i} ∩ ball x δ ∧
      frontier (openPolyhedron ν c) ∩ ball x δ = polyhedronHyperplane ν c i ∩ ball x δ := by
  have hopen_rest : IsOpen (⋂ (j : ι) (_ : j ≠ i), {z : F | ⟪z, ν j⟫ < c j}) := by
    have : Finite {j : ι // j ≠ i} := Subtype.finite
    have heq : (⋂ (j : ι) (_ : j ≠ i), {z : F | ⟪z, ν j⟫ < c j}) =
        ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} := by ext z; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hx_rest : x ∈ ⋂ (j : ι) (_ : j ≠ i), {z : F | ⟪z, ν j⟫ < c j} := by
    simp only [mem_iInter]
    exact hx.2.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_rest x hx_rest
  have hinter : openPolyhedron ν c ∩ ball x δ = {z : F | ⟪z, ν i⟫ < c i} ∩ ball x δ := by
    ext z
    simp only [mem_inter_iff, mem_openPolyhedron_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hz, hzδ⟩ => ⟨hz i, hzδ⟩, fun ⟨hzi, hzδ⟩ => ⟨fun j => ?_, hzδ⟩⟩
    by_cases hji : j = i
    · subst hji; exact hzi
    · exact mem_iInter₂.1 (hball hzδ) j hji
  refine ⟨δ, hδ, hinter, ?_⟩
  have hfront_half : frontier {z : F | ⟪z, ν i⟫ < c i} = polyhedronHyperplane ν c i := by
    have hopen_hi : IsOpen {z : F | ⟪z, ν i⟫ < c i} :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hcl_hi : closure {z : F | ⟪z, ν i⟫ < c i} = {z : F | ⟪z, ν i⟫ ≤ c i} := by
      refine (closure_minimal ?_
        (isClosed_le (continuous_id.inner continuous_const) continuous_const)).antisymm ?_
      · intro z hz
        rw [mem_ofPred_eq] at hz
        dsimp only [id_eq] at hz ⊢
        exact le_of_lt hz
      · intro z hz
        rw [mem_ofPred_eq] at hz
        dsimp only [id_eq] at hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨z - (ε / 2) • ν i, ?_, ?_⟩
        · simp only [mem_ofPred_eq, inner_sub_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hν i]
          linarith
        · rw [dist_eq_norm]
          have : z - (z - (ε / 2) • ν i) = (ε / 2) • ν i := by abel
          rw [this, norm_smul, hν i, mul_one, Real.norm_of_nonneg (by positivity)]
          exact half_lt_self hε
    rw [hopen_hi.frontier_eq, hcl_hi]
    ext z
    rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, not_lt, mem_polyhedronHyperplane_iff]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  rw [← frontier_inter_open_inter isOpen_ball, hinter, frontier_inter_open_inter isOpen_ball,
    hfront_half]

/-! ### Codimension-two ridge Hausdorff nullity -/

section RidgeNullity

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Any finite-dimensional Hilbert space of dimension strictly less than `d` has zero
`d`-dimensional Euclidean Hausdorff measure. -/
private lemma euclideanHausdorffMeasure_univ_eq_zero_of_finrank_lt {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : finrank ℝ V < d) :
    μHE[d] (univ : Set V) = 0 := by
  have hcov : (univ : Set V) = ⋃ n : ℕ, ball (0 : V) n := by ext x; simp
  rw [hcov]
  refine measure_iUnion_null_iff.2 fun n => ?_
  rcases Measure.euclideanHausdorffMeasure_zero_or_top hd (ball (0 : V) n) with h0 | htop
  · exact h0
  · exfalso
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at htop
    exact measure_ball_lt_top.ne htop

/-- Two non-parallel affine hyperplanes in a finite-dimensional real Hilbert space intersect in a
set of `(finrank ℝ F - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_inter_hyperplanes_eq_zero {ν₁ ν₂ : F} (hν₁ : ‖ν₁‖ = 1)
    (hν₂ : ‖ν₂‖ = 1) (hne : ν₁ ≠ ν₂) (hneg : ν₁ ≠ -ν₂) (c₁ c₂ : ℝ) :
    μHE[finrank ℝ F - 1] ({x : F | ⟪x, ν₁⟫ = c₁} ∩ {x : F | ⟪x, ν₂⟫ = c₂}) = 0 := by
  by_cases hne_set : ({x : F | ⟪x, ν₁⟫ = c₁} ∩ {x : F | ⟪x, ν₂⟫ = c₂}).Nonempty
  · obtain ⟨q, hq₁, hq₂⟩ := hne_set
    let W : Submodule ℝ F := (ℝ ∙ ν₁)ᗮ ⊓ (ℝ ∙ ν₂)ᗮ
    have hι : Isometry (fun w : W => q + (w : F)) :=
      (isometry_add_left q).comp isometry_subtypeVal
    have hs : {x : F | ⟪x, ν₁⟫ = c₁} ∩ {x : F | ⟪x, ν₂⟫ = c₂} =
        (fun w : W => q + (w : F)) '' univ := by
      ext x
      constructor
      · rintro ⟨hx₁, hx₂⟩
        have hw : x - q ∈ W := by
          rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_left,
            Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_sub_left,
            hx₁.out, hq₁.out, hx₂.out, hq₂.out, sub_self, sub_self]
          exact ⟨rfl, rfl⟩
        exact ⟨⟨x - q, hw⟩, mem_univ _, by simp⟩
      · rintro ⟨w, -, rfl⟩
        obtain ⟨hw₁, hw₂⟩ := Submodule.mem_inf.1 w.property
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw₁ hw₂
        exact ⟨by simp [inner_add_left, hq₁.out, hw₁], by simp [inner_add_left, hq₂.out, hw₂]⟩
    have hν₁0 : ν₁ ≠ 0 := norm_ne_zero_iff.1 (hν₁ ▸ one_ne_zero)
    have : Nontrivial F := ⟨⟨ν₁, 0, hν₁0⟩⟩
    have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
    have hlt_sub : W < (ℝ ∙ ν₁)ᗮ := by
      refine lt_of_le_of_ne inf_le_left fun hW => ?_
      have hle : (ℝ ∙ ν₁)ᗮ ≤ (ℝ ∙ ν₂)ᗮ := inf_eq_left.1 hW
      have hspan : (ℝ ∙ ν₂) ≤ (ℝ ∙ ν₁) := by simpa using Submodule.orthogonal_le hle
      obtain ⟨t, ht⟩ :=
        Submodule.mem_span_singleton.1 (hspan (Submodule.mem_span_singleton_self ν₂))
      have hnt : |t| = 1 := by
        have := congrArg norm ht
        simpa [norm_smul, hν₁, hν₂] using this
      rcases abs_eq (zero_le_one' ℝ) |>.1 hnt with rfl | rfl
      · exact hne (by simpa using ht)
      · exact hneg (by rw [← ht]; simp)
    have hdim : finrank ℝ W < finrank ℝ F - 1 :=
      (Submodule.finrank_lt_finrank_of_lt hlt_sub).trans_eq
        (Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hν₁0)
    rw [hs, hι.euclideanHausdorffMeasure_image]
    exact euclideanHausdorffMeasure_univ_eq_zero_of_finrank_lt hdim
  · rw [not_nonempty_iff_eq_empty.1 hne_set, measure_empty]

/-- Under pairwise distinct unit outer normals, every pairwise boundary ridge `R_{ij}` (`i ≠ j`)
has `(finrank ℝ F - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_polyhedronRidge_eq_zero {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    μHE[finrank ℝ F - 1] (polyhedronRidge ν c i j) = 0 := by
  rcases eq_empty_or_nonempty (openPolyhedron ν c) with hempty | ⟨x₀, hx₀⟩
  · have hfr : frontier (openPolyhedron ν c) = ∅ := by simp [hempty]
    simp [polyhedronRidge, hfr]
  · by_cases hneg : ν i = -ν j
    · have hempty_ridge : polyhedronRidge ν c i j = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨⟨-, hxi⟩, hxj⟩ := mem_polyhedronRidge_iff.1 hx
        have hsum_pos : 0 < c i + c j := by
          have h1 := hx₀ i
          have h2 := hx₀ j
          have h0 : ⟪x₀, ν i⟫ + ⟪x₀, ν j⟫ = 0 := by
            rw [← inner_add_right, hneg, neg_add_cancel, inner_zero_right]
          linarith
        have hsum_zero : c i + c j = 0 := by
          rw [← hxi, ← hxj, ← inner_add_right, hneg, neg_add_cancel, inner_zero_right]
        linarith
      simp [hempty_ridge]
    · refine measure_mono_null ?_
        (euclideanHausdorffMeasure_inter_hyperplanes_eq_zero (hν i) (hν j) (hdist hij) hneg
          (c i) (c j))
      intro x hx
      exact ⟨hx.1.2, hx.2⟩

/-- For finite `ι` and pairwise distinct unit outer normals, the singular ridge locus `Σ(ν, c)` has
`(finrank ℝ F - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) :
    μHE[finrank ℝ F - 1] (polyhedronRidgeLocus ν c) = 0 := by
  have : Countable ι := Finite.to_countable
  rw [polyhedronRidgeLocus_def]
  refine measure_iUnion_null fun i => ?_
  have : Countable {j : ι // j ≠ i} := Subtype.countable
  have heq : (⋃ (j : ι) (_ : j ≠ i), polyhedronRidge ν c i j) =
      ⋃ j : {j : ι // j ≠ i}, polyhedronRidge ν c i j.val := by ext x; simp
  rw [heq]
  exact measure_iUnion_null fun ⟨j, hji⟩ =>
    euclideanHausdorffMeasure_polyhedronRidge_eq_zero hν hdist c hji.symm

/-- For finite `ι` and pairwise distinct unit outer normals, each open facet has full
`μHE[finrank ℝ F - 1]`-measure inside its closed facet `polyhedronFacet ν c i`. -/
theorem euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) (i : ι) :
    μHE[finrank ℝ F - 1] (polyhedronFacet ν c i \ openPolyhedronFacet ν c i) = 0 := by
  refine measure_mono_null ?_ (euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c)
  intro x ⟨hxf, hxnot⟩
  have hx_cl : x ∈ closedPolyhedron ν c :=
    closure_openPolyhedron_subset_closedPolyhedron ν c (frontier_subset_closure hxf.1)
  have hnot_all : ¬∀ j, j ≠ i → ⟪x, ν j⟫ < c j := fun hall => hxnot ⟨hxf.1, hxf.2, hall⟩
  push Not at hnot_all
  obtain ⟨j, hji, hxj⟩ := hnot_all
  exact mem_polyhedronRidgeLocus_iff.2 ⟨i, j, hji, hxf, le_antisymm (hx_cl j) hxj⟩

end RidgeNullity

end PolyhedralPresentation

/-! ### Non-vacuity witnesses: the unit cube `(0, 1)^n` and the planar L-shaped polygon -/

section Witnesses

/-- Signed coordinate outer unit normals `± e_k` indexing the `2 n` half-spaces of the open unit
cube `(0, 1)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCubeNormal (n : ℕ) : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin n)
  | Sum.inl k => EuclideanSpace.single k 1
  | Sum.inr k => -EuclideanSpace.single k 1

/-- Half-space thresholds (`1` on `+e_k`, `0` on `-e_k`) cutting out `(0, 1)^n`. -/
def unitCubeThreshold (n : ℕ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- Every signed coordinate normal `unitCubeNormal n i` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitCubeNormal (n : ℕ) (i : Fin n ⊕ Fin n) : ‖unitCubeNormal n i‖ = 1 := by
  cases i <;> simp [unitCubeNormal]

/-- The `2 n` signed coordinate normals `unitCubeNormal n` are pairwise distinct. -/
theorem pairwise_ne_unitCubeNormal (n : ℕ) :
    Pairwise fun i j => unitCubeNormal n i ≠ unitCubeNormal n j := by
  intro i j hij h_eq
  cases i with
  | inl k =>
    cases j with
    | inl m =>
      have hk : k ≠ m := fun h => hij (congrArg Sum.inl h)
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h_eq
      simp [unitCubeNormal, hk] at this
    | inr m =>
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h_eq
      by_cases hkm : k = m
      · subst hkm; simp [unitCubeNormal] at this; norm_num at this
      · simp [unitCubeNormal, hkm] at this
  | inr k =>
    cases j with
    | inl m =>
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h_eq
      by_cases hkm : k = m
      · subst hkm; simp [unitCubeNormal] at this; norm_num at this
      · simp [unitCubeNormal, hkm] at this
    | inr m =>
      have hk : k ≠ m := fun h => hij (congrArg Sum.inr h)
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h_eq
      simp [unitCubeNormal, hk] at this

/-- The open polyhedron of `(unitCubeNormal n, unitCubeThreshold n)` is the open unit cube
`{x ∈ ℝ^n | ∀ k, 0 < x k ∧ x k < 1}`. -/
theorem openPolyhedron_unitCube (n : ℕ) :
    openPolyhedron (unitCubeNormal n) (unitCubeThreshold n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ k, 0 < x k ∧ x k < 1} := by
  ext x
  simp only [mem_openPolyhedron_iff, Sum.forall, unitCubeNormal, unitCubeThreshold,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_lt_zero, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h0⟩ k => ⟨h0 k, h1 k⟩, fun h => ⟨fun k => (h k).2, fun k => (h k).1⟩⟩

/-- The closed polyhedron of `(unitCubeNormal n, unitCubeThreshold n)` is the closed unit cube
`{x ∈ ℝ^n | ∀ k, 0 ≤ x k ∧ x k ≤ 1}`. -/
theorem closedPolyhedron_unitCube (n : ℕ) :
    closedPolyhedron (unitCubeNormal n) (unitCubeThreshold n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ k, 0 ≤ x k ∧ x k ≤ 1} := by
  ext x
  simp only [mem_closedPolyhedron_iff, Sum.forall, unitCubeNormal, unitCubeThreshold,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_nonpos, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h0⟩ k => ⟨h0 k, h1 k⟩, fun h => ⟨fun k => (h k).2, fun k => (h k).1⟩⟩

/-- The open unit cube in `EuclideanSpace ℝ (Fin n)` is nonempty (witnessed by `(1/2, ..., 1/2)`)
and bounded. -/
theorem nonempty_and_isBounded_openPolyhedron_unitCube (n : ℕ) :
    (openPolyhedron (unitCubeNormal n) (unitCubeThreshold n)).Nonempty ∧
      IsBounded (openPolyhedron (unitCubeNormal n) (unitCubeThreshold n)) := by
  rw [openPolyhedron_unitCube]
  refine ⟨⟨WithLp.toLp 2 fun _ => (1 / 2 : ℝ), fun _ => by simp; norm_num⟩, ?_⟩
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt n, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k : Fin n, ‖x k‖ ^ 2 ≤ ∑ _k : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hxk := hx k
        rw [Real.norm_of_nonneg hxk.1.le]
        nlinarith
    _ = n := by simp

/-- For every `n : ℕ`, on the nontrivial space `EuclideanSpace ℝ (Fin (n + 1))`, both
`openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))` and
`closedPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))` are nontrivial proper
subsets. -/
theorem nontrivial_openPolyhedron_and_closedPolyhedron_unitCube (n : ℕ) :
    (openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))).Nontrivial ∧
      (closedPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))).Nontrivial ∧
      (closedPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))ᶜ.Nonempty := by
  have hopen :
      (openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))).Nontrivial := by
    rw [openPolyhedron_unitCube]
    refine ⟨WithLp.toLp 2 fun _ => (1 / 4 : ℝ), fun _ => by simp; norm_num,
      WithLp.toLp 2 fun _ => (3 / 4 : ℝ), fun _ => by simp; norm_num, fun h => ?_⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h
    norm_num at h0
  refine ⟨hopen, hopen.mono (subset_closure.trans
    (closure_openPolyhedron_subset_closedPolyhedron _ _)), ?_⟩
  refine ⟨WithLp.toLp 2 fun _ => (2 : ℝ), ?_⟩
  rw [Set.mem_compl_iff, closedPolyhedron_unitCube]
  intro h
  have h0 := (h 0).2
  norm_num at h0

/-- Each of the `2 n` facets of the unit cube `(0, 1)^n` (`n ≥ 1`) has `(n - 1)`-dimensional
Euclidean Hausdorff measure equal to `1`. -/
theorem euclideanHausdorffMeasure_polyhedronFacet_unitCube {n : ℕ}
    (i : Fin (n + 1) ⊕ Fin (n + 1)) :
    μHE[n] (polyhedronFacet (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i) = 1 := by
  have hne := (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).1
  rw [polyhedronFacet_eq_closedPolyhedron_inter hne, closedPolyhedron_unitCube]
  set k : Fin (n + 1) := Sum.elim id id i
  set val : ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) i
  have hval : 0 ≤ val ∧ val ≤ 1 := by cases i <;> simp [val]
  let ins : (Fin n → ℝ) → Fin (n + 1) → ℝ := @Fin.insertNth n (fun _ => ℝ) k val
  have hfacet : {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ m, 0 ≤ x m ∧ x m ≤ 1} ∩
      polyhedronHyperplane (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) i =
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (ins (WithLp.ofLp y))) ''
        {y : EuclideanSpace ℝ (Fin n) | ∀ m, 0 ≤ y m ∧ y m ≤ 1} := by
    ext x
    constructor
    · rintro ⟨hx01, hxi⟩
      have hxk : x k = val := by
        cases i with
        | inl m =>
          simp only [mem_polyhedronHyperplane_iff, unitCubeNormal, unitCubeThreshold,
            EuclideanSpace.inner_single_right, one_mul] at hxi
          simpa [k, val] using hxi
        | inr m =>
          simp only [mem_polyhedronHyperplane_iff, unitCubeNormal, unitCubeThreshold,
            inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero] at hxi
          simpa [k, val] using hxi
      refine ⟨WithLp.toLp 2 (k.removeNth (WithLp.ofLp x)), fun m => hx01 (k.succAbove m), ?_⟩
      ext m
      change ins (k.removeNth (WithLp.ofLp x)) m = x m
      simp only [ins, Fin.insertNth_removeNth, Function.update_apply]
      split_ifs with hmk
      · subst hmk; exact hxk.symm
      · rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun m => ?_, ?_⟩
      · refine @Fin.succAboveCases n (fun m => 0 ≤ (WithLp.toLp 2 (ins y.ofLp)) m ∧
            (WithLp.toLp 2 (ins y.ofLp)) m ≤ 1) k ?_ (fun j => ?_) m
        · simpa [ins] using hval
        · simpa [ins] using hy j
      · cases i <;> simp [mem_polyhedronHyperplane_iff, unitCubeNormal, unitCubeThreshold,
          EuclideanSpace.inner_single_right, ins, k, val]
  have hiso : Isometry (fun y : EuclideanSpace ℝ (Fin n) =>
      WithLp.toLp 2 (ins (WithLp.ofLp y))) := by
    refine Isometry.of_dist_eq fun y₁ y₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
    simp [ins]
  rw [hfacet, hiso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hpi : {y : EuclideanSpace ℝ (Fin n) | ∀ m, 0 ≤ y m ∧ y m ≤ 1} =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        (univ.pi fun _ => Icc (0 : ℝ) 1) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]
  rw [hpi, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

/-- Helper: if two open subsets of `WithLp 2 (ℝ × ℝ)` agree inside an open neighborhood `U` of a
frontier point `p`, then a Lipschitz chart for the second set at `p` restricts to the first. -/
private lemma exists_lipschitzChart_of_inter_eq_of_isOpen {S T U : Set (WithLp 2 (ℝ × ℝ))}
    {p : WithLp 2 (ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U) (hloc : S ∩ U = T ∩ U)
    (hpS : p ∈ frontier S) (hT : T.IsLipschitzDomain ℝ) :
    ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (γ : ℝ → ℝ) (K : ℝ≥0) (a b : ℝ),
      S.IsLipschitzChart e γ K a b ∧ e p ∈ normalCylinder a b := by
  have hpT : p ∈ frontier T := by
    have hfr : frontier S ∩ U = frontier T ∩ U := by
      rw [← frontier_inter_open_inter hU, hloc, frontier_inter_open_inter hU]
    exact (hfr.subset ⟨hpS, hpU⟩).1
  obtain ⟨L, hTL⟩ := (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hT) p hpT
  obtain ⟨e, γ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 hTL
  have hc := hchart.toIsLipschitzChart
  set K := L
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.1 (hU.preimage e.symm.continuous) 0
    (by simpa [e.symm_apply_eq.2 hex.symm] using hpU)
  set a' := min a (ε / 3)
  set b' := min b (ε / 3)
  have ha' : 0 < a' := lt_min hc.height_pos (by positivity)
  have hb' : 0 < b' := lt_min hc.radius_pos (by positivity)
  refine ⟨e, γ, K, a', b', Set.isLipschitzChart_of_forall_mem_iff ha' hb' hc.lipschitzWith
    fun z hz => ?_, hex ▸ zero_mem_normalCylinder ha' hb'⟩
  have hz_big : z ∈ normalCylinder a b :=
    normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz
  have hzU : e.symm z ∈ U := by
    refine hballU ?_
    rw [mem_ball_zero_iff]
    rw [mem_normalCylinder, Real.norm_eq_abs] at hz
    have hzfst : |z.fst| < ε / 3 := abs_lt.2 ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hz.1,
      hz.2.1.trans_le (min_le_right _ _)⟩
    have hzsnd : |z.snd| < ε / 3 := hz.2.2.trans_le (min_le_right _ _)
    refine (sq_lt_sq₀ (norm_nonneg z) hε.le).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpos3 : 0 < ε / 3 := by positivity
    have hsq1 : |z.fst| ^ 2 < (ε / 3) ^ 2 := sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hpos3])
    have hsq2 : |z.snd| ^ 2 < (ε / 3) ^ 2 := sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hpos3])
    nlinarith
  have hmem_T := hc.mem_iff (x := e.symm z) (by simpa using hz_big)
  simp only [e.apply_symm_apply] at hmem_T
  have heqv : e.symm z ∈ S ↔ e.symm z ∈ T := by
    have := congrArg (e.symm z ∈ ·) hloc
    simpa [hzU] using this
  exact heqv.trans hmem_T

/-- The planar L-shaped polygon `(-1, 1)^2 \ [0, 1)^2` in `WithLp 2 (ℝ × ℝ)`. -/
def lShapedPolygon : Set (WithLp 2 (ℝ × ℝ)) :=
  {x | -1 < x.fst ∧ x.fst < 1 ∧ -1 < x.snd ∧ x.snd < 1 ∧ (x.fst < 0 ∨ x.snd < 0)}

/-- Explicit definition of `TauCeti.lShapedPolygon`. -/
theorem lShapedPolygon_def :
    lShapedPolygon =
      {x | -1 < x.fst ∧ x.fst < 1 ∧ -1 < x.snd ∧ x.snd < 1 ∧ (x.fst < 0 ∨ x.snd < 0)} :=
  rfl

/-- Pointwise membership in `TauCeti.lShapedPolygon`. -/
@[simp, grind =]
theorem mem_lShapedPolygon_iff {x : WithLp 2 (ℝ × ℝ)} :
    x ∈ lShapedPolygon ↔
      -1 < x.fst ∧ x.fst < 1 ∧ -1 < x.snd ∧ x.snd < 1 ∧ (x.fst < 0 ∨ x.snd < 0) :=
  Iff.rfl

/-- `lShapedPolygon` is open in `WithLp 2 (ℝ × ℝ)`. -/
theorem isOpen_lShapedPolygon : IsOpen lShapedPolygon := by
  have h1 : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.fst := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
  have h2 : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.snd := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
  exact (isOpen_lt continuous_const h1).inter <| (isOpen_lt h1 continuous_const).inter <|
    (isOpen_lt continuous_const h2).inter <| (isOpen_lt h2 continuous_const).inter <|
      (isOpen_lt h1 continuous_const).union (isOpen_lt h2 continuous_const)

/-- `lShapedPolygon` is bounded in `WithLp 2 (ℝ × ℝ)`. -/
theorem isBounded_lShapedPolygon : IsBounded lShapedPolygon := by
  refine (isBounded_normalCylinder (E := ℝ) 1 1).subset fun x hx => ?_
  rw [mem_normalCylinder, Real.norm_eq_abs]
  exact ⟨hx.1, hx.2.1, abs_lt.2 ⟨hx.2.2.1, hx.2.2.2.1⟩⟩

/-- `lShapedPolygon` is not convex: `(1/2, -1/2)` and `(-1/2, 1/2)` belong to it, while their
midpoint `(0, 0)` does not. -/
theorem not_convex_lShapedPolygon : ¬Convex ℝ lShapedPolygon := by
  intro hconv
  have hp : WithLp.toLp 2 (1 / 2, -1 / 2) ∈ lShapedPolygon := by simp; norm_num
  have hq : WithLp.toLp 2 (-1 / 2, 1 / 2) ∈ lShapedPolygon := by simp; norm_num
  have hmid := hconv hp hq (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • (WithLp.toLp 2 (1 / 2, -1 / 2) : WithLp 2 (ℝ × ℝ)) +
      (1 / 2 : ℝ) • WithLp.toLp 2 (-1 / 2, 1 / 2) = 0 :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by change (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (-1 / 2) = 0; ring)
      (by change (1 / 2 : ℝ) * (-1 / 2) + (1 / 2) * (1 / 2) = 0; ring)
  rw [hzero] at hmid
  simp at hmid

/-- Open convex rectangle helper `(a₁, b₁) × (a₂, b₂)` in `WithLp 2 (ℝ × ℝ)` is a Lipschitz
domain. -/
private lemma isLipschitzDomain_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    {x : WithLp 2 (ℝ × ℝ) | a₁ < x.fst ∧ x.fst < b₁ ∧ a₂ < x.snd ∧ x.snd < b₂}.IsLipschitzDomain
      ℝ := by
  have cf : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.fst := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
  have cs : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.snd := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
  have hopen : IsOpen {x : WithLp 2 (ℝ × ℝ) |
      a₁ < x.fst ∧ x.fst < b₁ ∧ a₂ < x.snd ∧ x.snd < b₂} :=
    (isOpen_lt continuous_const cf).inter <| (isOpen_lt cf continuous_const).inter <|
      (isOpen_lt continuous_const cs).inter (isOpen_lt cs continuous_const)
  have hconv : Convex ℝ {x : WithLp 2 (ℝ × ℝ) |
      a₁ < x.fst ∧ x.fst < b₁ ∧ a₂ < x.snd ∧ x.snd < b₂} := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul]
      exact hy
    · refine ⟨?_, ?_, ?_, ?_⟩
      · calc a₁ = a * a₁ + b * a₁ := by rw [← add_mul, hab, one_mul]
          _ < a * x.fst + b * y.fst :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha_pos)
                (mul_le_mul_of_nonneg_left hy.1.le hb)
      · calc a * x.fst + b * y.fst < a * b₁ + b * b₁ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.1 ha_pos)
                (mul_le_mul_of_nonneg_left hy.2.1.le hb)
          _ = b₁ := by rw [← add_mul, hab, one_mul]
      · calc a₂ = a * a₂ + b * a₂ := by rw [← add_mul, hab, one_mul]
          _ < a * x.snd + b * y.snd :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2.1 ha_pos)
                (mul_le_mul_of_nonneg_left hy.2.2.1.le hb)
      · calc a * x.snd + b * y.snd < a * b₂ + b * b₂ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2.2 ha_pos)
                (mul_le_mul_of_nonneg_left hy.2.2.2.le hb)
          _ = b₂ := by rw [← add_mul, hab, one_mul]
  exact hconv.isLipschitzDomain hopen

/-- Despite its non-convex re-entrant corner at `(0, 0)`, `lShapedPolygon` is a Lipschitz domain. -/
theorem isLipschitzDomain_lShapedPolygon : lShapedPolygon.IsLipschitzDomain ℝ := by
  refine Set.isLipschitzDomain_iff_exists_mem_normalCylinder.2 fun p hp => ?_
  have cf : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.fst := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
  have cs : Continuous fun x : WithLp 2 (ℝ × ℝ) => x.snd := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
  have hp_cl : -1 ≤ p.fst ∧ p.fst ≤ 1 ∧ -1 ≤ p.snd ∧ p.snd ≤ 1 ∧ (p.fst ≤ 0 ∨ p.snd ≤ 0) := by
    have hclosed : IsClosed {x : WithLp 2 (ℝ × ℝ) |
        -1 ≤ x.fst ∧ x.fst ≤ 1 ∧ -1 ≤ x.snd ∧ x.snd ≤ 1 ∧ (x.fst ≤ 0 ∨ x.snd ≤ 0)} :=
      (isClosed_le continuous_const cf).inter <| (isClosed_le cf continuous_const).inter <|
        (isClosed_le continuous_const cs).inter <| (isClosed_le cs continuous_const).inter <|
          (isClosed_le cf continuous_const).union (isClosed_le cs continuous_const)
    refine closure_minimal ?_ hclosed (frontier_subset_closure hp)
    exact fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le,
      hx.2.2.2.2.imp le_of_lt le_of_lt⟩
  by_cases h1 : p.fst < 0
  · refine exists_lipschitzChart_of_inter_eq_of_isOpen (isOpen_lt cf continuous_const) h1 ?_ hp
      (isLipschitzDomain_openRect (-1) 0 (-1) 1)
    ext x
    simp only [mem_inter_iff, mem_lShapedPolygon_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨a, _, c, d, _⟩, hf⟩ => ⟨⟨a, hf, c, d⟩, hf⟩,
      fun ⟨⟨a, hf, c, d⟩, _⟩ => ⟨⟨a, hf.trans zero_lt_one, c, d, Or.inl hf⟩, hf⟩⟩
  by_cases h2 : p.snd < 0
  · refine exists_lipschitzChart_of_inter_eq_of_isOpen (isOpen_lt cs continuous_const) h2 ?_ hp
      (isLipschitzDomain_openRect (-1) 1 (-1) 0)
    ext x
    simp only [mem_inter_iff, mem_lShapedPolygon_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨a, b, c, _, _⟩, hs⟩ => ⟨⟨a, b, c, hs⟩, hs⟩,
      fun ⟨⟨a, b, c, hs⟩, _⟩ => ⟨⟨a, b, c, hs.trans zero_lt_one, Or.inr hs⟩, hs⟩⟩
  have hp1_nonneg : 0 ≤ p.fst := not_lt.1 h1
  have hp2_nonneg : 0 ≤ p.snd := not_lt.1 h2
  by_cases hp0 : p.fst = 0 ∧ p.snd = 0
  · set s2 : ℝ := Real.sqrt 2 / 2
    have hs2_sq : (-s2) ^ 2 + (-s2) ^ 2 = 1 := by
      simp only [s2, neg_sq, div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hs2_pos : 0 < s2 := by simp only [s2]; positivity
    have hs2_le1 : s2 ≤ 1 := by
      simp only [s2]
      have : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    set e := prodRecentredRotation (-s2) (-s2) hs2_sq p
    have hlip : LipschitzWith 1 (fun y : ℝ => -|y|) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      have : -|y₁| - -|y₂| = -(|y₁| - |y₂|) := by ring
      rw [this, abs_neg]
      exact abs_abs_sub_abs_le_abs_sub y₁ y₂
    refine ⟨e, fun y => -|y|, 1, 1 / 2, 1 / 2,
      Set.isLipschitzChart_of_forall_mem_iff (by norm_num) (by norm_num) hlip fun z hz => ?_,
      by
        rw [prodRecentredRotation_apply_self]
        exact zero_mem_normalCylinder (by norm_num) (by norm_num)⟩
    rw [mem_normalCylinder, Real.norm_eq_abs] at hz
    have hsymm1 : (e.symm z).fst = -s2 * (z.fst - z.snd) := by
      rw [prodRecentredRotation_symm_apply_fst, hp0.1]; ring
    have hsymm2 : (e.symm z).snd = -s2 * (z.fst + z.snd) := by
      rw [prodRecentredRotation_symm_apply_snd, hp0.2]; ring
    have hbnd1 : -1 < (e.symm z).fst ∧ (e.symm z).fst < 1 := by
      rw [hsymm1]
      have habs := abs_lt.1 hz.2.2
      constructor <;> nlinarith
    have hbnd2 : -1 < (e.symm z).snd ∧ (e.symm z).snd < 1 := by
      rw [hsymm2]
      have habs := abs_lt.1 hz.2.2
      constructor <;> nlinarith
    rw [mem_lShapedPolygon_iff]
    refine ⟨fun ⟨_, _, _, _, hor⟩ => ?_, fun h => ⟨hbnd1.1, hbnd1.2, hbnd2.1, hbnd2.2, ?_⟩⟩
    · rcases hor with h | h
      · rw [hsymm1] at h
        have hlt : z.snd < z.fst := by nlinarith
        rcases le_or_gt 0 z.snd with h0 | h0
        · rw [abs_of_nonneg h0]; linarith
        · rw [abs_of_neg h0]; linarith
      · rw [hsymm2] at h
        have hlt : -z.snd < z.fst := by nlinarith
        rcases le_or_gt 0 z.snd with h0 | h0
        · rw [abs_of_nonneg h0]; linarith
        · rw [abs_of_neg h0]; linarith
    · rw [hsymm1, hsymm2]
      rcases le_or_gt 0 z.snd with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact Or.inr (by nlinarith)
      · rw [abs_of_neg h0] at h
        exact Or.inl (by nlinarith)
  rcases hp_cl.2.2.2.2 with hp1_le0 | hp2_le0
  · have hp1_0 : p.fst = 0 := le_antisymm hp1_le0 hp1_nonneg
    have hp2_pos : 0 < p.snd := lt_of_le_of_ne hp2_nonneg fun h => hp0 ⟨hp1_0, h.symm⟩
    refine exists_lipschitzChart_of_inter_eq_of_isOpen (isOpen_lt continuous_const cs) hp2_pos ?_
      hp (isLipschitzDomain_openRect (-1) 0 (-1) 1)
    ext x
    simp only [mem_inter_iff, mem_lShapedPolygon_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨a, _, c, d, e⟩, hs⟩ => ⟨⟨a, e.resolve_right (not_lt.2 hs.le), c, d⟩, hs⟩,
      fun ⟨⟨a, b, c, d⟩, hs⟩ => ⟨⟨a, b.trans zero_lt_one, c, d, Or.inl b⟩, hs⟩⟩
  · have hp2_0 : p.snd = 0 := le_antisymm hp2_le0 hp2_nonneg
    have hp1_pos : 0 < p.fst := lt_of_le_of_ne hp1_nonneg fun h => hp0 ⟨h.symm, hp2_0⟩
    refine exists_lipschitzChart_of_inter_eq_of_isOpen (isOpen_lt continuous_const cf) hp1_pos ?_
      hp (isLipschitzDomain_openRect (-1) 1 (-1) 0)
    ext x
    simp only [mem_inter_iff, mem_lShapedPolygon_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨a, b, c, _, e⟩, hf⟩ => ⟨⟨a, b, c, e.resolve_left (not_lt.2 hf.le)⟩, hf⟩,
      fun ⟨⟨a, b, c, d⟩, hf⟩ => ⟨⟨a, b, c, d.trans zero_lt_one, Or.inr d⟩, hf⟩⟩

end Witnesses

end TauCeti

end
