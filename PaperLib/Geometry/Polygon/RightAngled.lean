module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Right-Angled Planar Polygonal Domains

Intrinsic geometry of planar right-angled polygonal domains `D : Set (EuclideanSpace ℝ (Fin 2))`
via pure-predicate (`Prop`) local Euclidean isometric boundary charts (zero surrogate chart
structures): standard model sectors and truncated corner rays, local flat and convex/reflex
right-angled corner charts with local closure/exterior/regular-open/frontier/nullity and mutual
exclusion theorems, the choice-free unbounded exterior component, global regular-openness,
frontier nullity, and outer convex corner existence for bounded right-angled polygonal domains,
exterior connectedness of pairs of compact convex obstacles, Krein--Milman corner separation for
distinct convex right-angled polygons, and concrete positive and negative planar witnesses.

## Main declarations

* **Standard Model Sectors and Corner Rays**:
  - `Polygon.firstQuadrant`, `Polygon.upperHalfPlane`, `Polygon.reflexQuadrant`,
    `Polygon.cornerRayPlus`, `Polygon.cornerRayMinus`
  - `Polygon.closure_upperHalfPlane`, `Polygon.closure_firstQuadrant`,
    `Polygon.closure_reflexQuadrant`, `Polygon.interior_closure_upperHalfPlane`,
    `Polygon.interior_closure_firstQuadrant`, `Polygon.interior_closure_reflexQuadrant`,
    `Polygon.frontier_upperHalfPlane`, `Polygon.frontier_firstQuadrant`,
    `Polygon.frontier_reflexQuadrant`, `Polygon.frontier_firstQuadrant_inter_ball`
* **Local Euclidean Isometric Boundary Charts**:
  - `Polygon.IsFlatBoundaryAt`, `Polygon.IsConvexRightCornerAt`, `Polygon.IsReflexRightCornerAt`,
    `Polygon.IsRightAngledCornerAt`, `Polygon.HasFlatBoundaryAt`, `Polygon.HasRightAngledCornerAt`
  - `Polygon.IsFlatBoundaryAt.mem_closure_iff`, `Polygon.IsFlatBoundaryAt.mem_compl_closure_iff`,
    `Polygon.IsFlatBoundaryAt.mem_interior_closure_iff`,
    `Polygon.IsFlatBoundaryAt.mem_frontier_iff`, `Polygon.IsFlatBoundaryAt.frontier_inter_ball`,
    `Polygon.IsFlatBoundaryAt.volume_frontier_inter_ball` (and the corresponding
    `IsConvexRightCornerAt.*` and `IsReflexRightCornerAt.*` APIs)
  - `Polygon.not_isReflexRightCornerAt_of_convex`, `Polygon.isConvexRightCornerAt_of_convex`,
    `Polygon.not_isFlatBoundaryAt_and_isConvexRightCornerAt`,
    `Polygon.not_isFlatBoundaryAt_and_isReflexRightCornerAt`,
    `Polygon.not_isConvexRightCornerAt_and_isReflexRightCornerAt`,
    `Polygon.not_hasFlatBoundaryAt_and_hasRightAngledCornerAt`
* **Unbounded Exterior and Bounded Right-Angled Polygonal Domains**:
  - `Polygon.unboundedExterior`, `Polygon.unboundedExterior_subset_compl_closure`,
    `Polygon.isOpen_unboundedExterior`, `Polygon.exists_ball_compl_subset_unboundedExterior`,
    `Polygon.isConnected_unboundedExterior`,
    `Polygon.unboundedExterior_eq_compl_closure_of_isConnected`
  - `Polygon.IsBoundedRightAngledPolygon`, `Polygon.IsBoundedRightAngledPolygon.isCompact_closure`,
    `Polygon.IsBoundedRightAngledPolygon.interior_closure_eq`,
    `Polygon.IsBoundedRightAngledPolygon.measure_frontier_eq_zero`,
    `Polygon.IsBoundedRightAngledPolygon.exists_corner_mem_frontier_unboundedExterior`,
    `Polygon.IsBoundedRightAngledPolygon.exists_corner`
* **Convex Exterior Connectedness and Corner Separation**:
  - `Polygon.isConnected_compl_union_of_isCompact_convex`,
    `Polygon.isConnected_compl_closure_of_isBounded_convex`,
    `Polygon.unboundedExterior_eq_compl_closure_of_isBounded_convex`,
    `Polygon.isConnected_compl_closure_union_of_isBounded_convex`,
    `Polygon.exists_corner_not_mem_closure_of_ne`
* **Concrete Positive and Negative Planar Witnesses**:
  - `Polygon.unitOpenSquare`, `Polygon.convex_unitOpenSquare`,
    `Polygon.isBoundedRightAngledPolygon_unitOpenSquare`
  - `Polygon.lShapedOpenPolygon`, `Polygon.isReflexRightCornerAt_lShapedOpenPolygon`,
    `Polygon.not_convex_lShapedOpenPolygon`,
    `Polygon.isBoundedRightAngledPolygon_lShapedOpenPolygon`
  - `Polygon.not_isBoundedRightAngledPolygon_unitBall`
-/

@[expose] public section

namespace Polygon
open Set Metric MeasureTheory
open scoped Pointwise

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private abbrev P2Iso := EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)

private lemma vec2_0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vec2_1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma ball_abs {y : P2} {R : ℝ} (hy : y ∈ ball 0 R) : |y 0| < R ∧ |y 1| < R :=
  let hn : ‖y‖ < R := by simpa only [mem_ball, dist_zero_right] using hy
  ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0) hn,
   lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1) hn⟩

private lemma norm_sq_eq (y : P2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_vec2_lt {a b R : ℝ} (hR : 0 < R) (h : a ^ 2 + b ^ 2 < R ^ 2) :
    ‖(!₂[a, b] : P2)‖ < R := by
  have hsq := norm_sq_eq (!₂[a, b] : P2)
  change ‖(!₂[a, b] : P2)‖ ^ 2 = (![a, b] : Fin 2 → ℝ) 0 ^ 2 + (![a, b] : Fin 2 → ℝ) 1 ^ 2 at hsq
  rw [vec2_0, vec2_1] at hsq
  nlinarith [norm_nonneg (!₂[a, b] : P2)]

private lemma norm_axis0 {a : ℝ} (ha : 0 ≤ a) : ‖(!₂[a, 0] : P2)‖ = a := by
  have hsq := norm_sq_eq (!₂[a, 0] : P2)
  change ‖(!₂[a, 0] : P2)‖ ^ 2 = (![a, 0] : Fin 2 → ℝ) 0 ^ 2 + (![a, 0] : Fin 2 → ℝ) 1 ^ 2 at hsq
  rw [vec2_0, vec2_1] at hsq
  nlinarith [norm_nonneg (!₂[a, 0] : P2)]

private lemma norm_axis1 {b : ℝ} (hb : 0 ≤ b) : ‖(!₂[0, b] : P2)‖ = b := by
  have hsq := norm_sq_eq (!₂[0, b] : P2)
  change ‖(!₂[0, b] : P2)‖ ^ 2 = (![0, b] : Fin 2 → ℝ) 0 ^ 2 + (![0, b] : Fin 2 → ℝ) 1 ^ 2 at hsq
  rw [vec2_0, vec2_1] at hsq
  nlinarith [norm_nonneg (!₂[0, b] : P2)]

private lemma plane_ext_iff {x y : P2} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma chart_img_ball (p : P2) (V : P2Iso) (R : ℝ) :
    (fun y ↦ p + V y) '' ball 0 R = ball p R := by
  ext z; simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa only [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    using hy, fun hz ↦ ⟨V.symm (z - p), by simpa only [LinearIsometryEquiv.norm_map] using hz, by
    simp⟩⟩

private lemma chart_cl_iff {D M : Set P2} {p : P2} {V : P2Iso} {R : ℝ}
    (heq : ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ y ∈ M)) {y : P2} (hy : y ∈ ball 0 R) :
    p + V y ∈ closure D ↔ y ∈ closure M := by
  let e : P2 ≃ₜ P2 := V.toHomeomorph.trans (Homeomorph.addLeft p)
  have himg := e.image_closure (e ⁻¹' D); rw [e.image_preimage] at himg
  rw [show p + V y ∈ closure D ↔ y ∈ closure (e ⁻¹' D) from by
    change e y ∈ closure D ↔ _; rw [← himg, e.injective.mem_set_image]]
  simp only [Metric.mem_closure_iff]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
  constructor <;> intro h ε hε <;> obtain ⟨z, hz, hzd⟩ := h (min ε δ) (lt_min hε hδ) <;>
    have hzB : z ∈ ball 0 R := hball (by
      simpa only [mem_ball, dist_comm] using lt_of_lt_of_le hzd (min_le_right _ _))
  · exact ⟨z, (heq z hzB).1 hz, lt_of_lt_of_le hzd (min_le_left _ _)⟩
  · exact ⟨z, (heq z hzB).2 hz, lt_of_lt_of_le hzd (min_le_left _ _)⟩

private lemma chart_int_iff {D M : Set P2} {p : P2} {V : P2Iso} {R : ℝ}
    (heq : ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ y ∈ M)) {y : P2} (hy : y ∈ ball 0 R) :
    p + V y ∈ interior D ↔ y ∈ interior M := by
  rw [← compl_compl D, ← compl_compl M]; simp only [interior_compl, mem_compl_iff]
  exact not_congr (chart_cl_iff (fun z hz ↦ not_congr (heq z hz)) hy)

private lemma chart_fr_iff {D M : Set P2} {p : P2} {V : P2Iso} {R : ℝ}
    (heq : ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ y ∈ M)) {y : P2} (hy : y ∈ ball 0 R) :
    p + V y ∈ frontier D ↔ y ∈ frontier M := by
  simp only [frontier, mem_sdiff, chart_cl_iff heq hy, chart_int_iff heq hy]

private lemma chart_fr_ball {D M : Set P2} {p : P2} {V : P2Iso} {R : ℝ}
    (heq : ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ y ∈ M)) :
    frontier D ∩ ball p R = (fun y ↦ p + V y) '' (frontier M ∩ ball 0 R) := by
  ext z; exact ⟨fun ⟨hf, hb⟩ ↦ by
    rw [← chart_img_ball p V R] at hb; rcases hb with ⟨y, hy, rfl⟩
    exact ⟨y, ⟨(chart_fr_iff heq hy).1 hf, hy⟩, rfl⟩, fun ⟨y, ⟨hf, hb⟩, h⟩ ↦ h ▸
    ⟨(chart_fr_iff heq hb).2 hf, (chart_img_ball p V R) ▸ ⟨y, hb, rfl⟩⟩⟩

private lemma volume_affineLine_zero (p : P2) (V : P2Iso) (i : Fin 2) :
    volume ((fun y : P2 ↦ p + V y) '' {y | y i = 0}) = 0 := by
  let L : Submodule ℝ P2 :=
    Submodule.map V.toLinearMap (LinearMap.ker (EuclideanSpace.proj i).toLinearMap)
  have himg : (fun y : P2 ↦ p + V y) '' {y | y i = 0} = p +ᵥ (L : Set P2) := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe, Submodule.mem_map,
      LinearMap.mem_ker, L, vadd_eq_add, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨V y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
  rw [himg, measure_vadd]; refine Measure.addHaar_submodule volume L fun htop ↦ ?_
  have ⟨e, he⟩ : ∃ e : P2, e i = 1 :=
    match i with | 0 => ⟨!₂[1, 0], rfl⟩ | 1 => ⟨!₂[0, 1], rfl⟩
  rcases Submodule.mem_map.mp (show V e ∈ L by rw [htop]; trivial) with ⟨y, hy, hVy⟩
  have hy' : y = e := V.injective hVy; subst hy'; have : y i = 0 := hy; linarith

/-! ### Section 1: Standard model sectors and local boundary charts -/

/-- The open first quadrant `{y | 0 < y 0 ∧ 0 < y 1}` in `ℝ²`. -/
def firstQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∧ 0 < y 1}

/-- The open upper half-plane `{y | 0 < y 1}` in `ℝ²`. -/
def upperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 1}

/-- The open reflex (three-quarter) quadrant `{y | y 0 < 0 ∨ y 1 < 0}` in `ℝ²`. -/
def reflexQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 0 ∨ y 1 < 0}

/-- The nonnegative vertical corner ray `{y | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 < R}` of length `R`. -/
def cornerRayPlus (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 < R}

/-- The nonnegative horizontal corner ray `{y | y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 < R}` of length `R`. -/
def cornerRayMinus (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 < R}

/-- Definitional equality for `firstQuadrant`. -/
theorem firstQuadrant_def : firstQuadrant = {y | 0 < y 0 ∧ 0 < y 1} := rfl

/-- Definitional equality for `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {y | 0 < y 1} := rfl

/-- Definitional equality for `reflexQuadrant`. -/
theorem reflexQuadrant_def : reflexQuadrant = {y | y 0 < 0 ∨ y 1 < 0} := rfl

/-- Definitional equality for `cornerRayPlus`. -/
theorem cornerRayPlus_def (R : ℝ) : cornerRayPlus R = {y | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 < R} := rfl

/-- Definitional equality for `cornerRayMinus`. -/
theorem cornerRayMinus_def (R : ℝ) : cornerRayMinus R = {y | y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 < R} := rfl

/-- Membership characterization for `firstQuadrant`. -/
@[simp, grind =] theorem mem_firstQuadrant_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ firstQuadrant ↔ 0 < y 0 ∧ 0 < y 1 := Iff.rfl

/-- Membership characterization for `upperHalfPlane`. -/
@[simp, grind =] theorem mem_upperHalfPlane_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ upperHalfPlane ↔ 0 < y 1 := Iff.rfl

/-- Membership characterization for `reflexQuadrant`. -/
@[simp, grind =] theorem mem_reflexQuadrant_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ reflexQuadrant ↔ y 0 < 0 ∨ y 1 < 0 := Iff.rfl

/-- Membership characterization for `cornerRayPlus`. -/
@[simp, grind =] theorem mem_cornerRayPlus_iff {R : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ cornerRayPlus R ↔ y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 < R := Iff.rfl

/-- Membership characterization for `cornerRayMinus`. -/
@[simp, grind =] theorem mem_cornerRayMinus_iff {R : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ cornerRayMinus R ↔ y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 < R := Iff.rfl

/-- Exact closure of the open upper half-plane. -/
theorem closure_upperHalfPlane : closure upperHalfPlane = {y | 0 ≤ y 1} :=
  Subset.antisymm (closure_minimal (fun _ h ↦ le_of_lt (mem_upperHalfPlane_iff.1 h))
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)) fun y hy ↦
    Metric.mem_closure_iff.2 fun ε hε ↦ ⟨y + !₂[0, ε / 2], by
      have : 0 ≤ y 1 := hy; simp only [mem_upperHalfPlane_iff, PiLp.add_apply, vec2_1]; linarith,
      by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_axis1 (by linarith)]; linarith⟩

/-- Exact closure of the open first quadrant. -/
theorem closure_firstQuadrant : closure firstQuadrant = {y | 0 ≤ y 0 ∧ 0 ≤ y 1} :=
  Subset.antisymm (closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous))) fun y ⟨h0, h1⟩ ↦
    Metric.mem_closure_iff.2 fun ε hε ↦ ⟨y + !₂[ε / 4, ε / 4], by
      simp only [mem_firstQuadrant_iff, PiLp.add_apply, vec2_0, vec2_1]
      exact ⟨by linarith, by linarith⟩,
      by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact norm_vec2_lt hε (by nlinarith)⟩

/-- Exact closure of the open reflex quadrant. -/
theorem closure_reflexQuadrant : closure reflexQuadrant = {y | y 0 ≤ 0 ∨ y 1 ≤ 0} :=
  Subset.antisymm (closure_minimal (fun _ h ↦ h.imp le_of_lt le_of_lt)
    ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).union
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))) fun y hy ↦
    Metric.mem_closure_iff.2 fun ε hε ↦ hy.elim
      (fun h0 ↦ ⟨y - !₂[ε / 2, 0], Or.inl (by simp only [PiLp.sub_apply, vec2_0]; linarith),
        by rw [dist_eq_norm, sub_sub_cancel, norm_axis0 (by linarith)]; linarith⟩)
      (fun h1 ↦ ⟨y - !₂[0, ε / 2], Or.inr (by simp only [PiLp.sub_apply, vec2_1]; linarith),
        by rw [dist_eq_norm, sub_sub_cancel, norm_axis1 (by linarith)]; linarith⟩)

/-- Regular-open property of the open upper half-plane. -/
theorem interior_closure_upperHalfPlane : interior (closure upperHalfPlane) = upperHalfPlane := by
  refine Subset.antisymm (fun y hy ↦ ?_) (interior_maximal subset_closure
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  by_contra hle; simp only [mem_upperHalfPlane_iff, not_lt] at hle
  have hm := hball (show y - !₂[0, ε / 2] ∈ ball y ε by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_axis1 (by linarith)]; linarith)
  rw [closure_upperHalfPlane, mem_ofPred_eq] at hm; simp only [PiLp.sub_apply, vec2_1] at hm
  linarith

/-- Regular-open property of the open first quadrant. -/
theorem interior_closure_firstQuadrant : interior (closure firstQuadrant) = firstQuadrant := by
  have hc : (closure firstQuadrant)ᶜ = reflexQuadrant := by
    ext y; simp only [mem_compl_iff, closure_firstQuadrant, mem_ofPred_eq, not_and_or, not_le,
      mem_reflexQuadrant_iff]
  rw [← compl_compl (interior _), ← closure_compl, hc, closure_reflexQuadrant]
  ext y; simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_le, mem_firstQuadrant_iff]

/-- Regular-open property of the open reflex quadrant. -/
theorem interior_closure_reflexQuadrant : interior (closure reflexQuadrant) = reflexQuadrant := by
  have hc : (closure reflexQuadrant)ᶜ = firstQuadrant := by
    ext y; simp only [mem_compl_iff, closure_reflexQuadrant, mem_ofPred_eq, not_or, not_le,
      mem_firstQuadrant_iff]
  rw [← compl_compl (interior _), ← closure_compl, hc, closure_firstQuadrant]
  ext y; simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le, mem_reflexQuadrant_iff]

/-- Frontier of `upperHalfPlane`. -/
theorem frontier_upperHalfPlane : frontier upperHalfPlane = {y | y 1 = 0} := by
  have hO : IsOpen upperHalfPlane := isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous
  ext y; rw [frontier, mem_sdiff, closure_upperHalfPlane, hO.interior_eq]
  simp only [mem_ofPred_eq, mem_upperHalfPlane_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- Frontier of `firstQuadrant`. -/
theorem frontier_firstQuadrant :
    frontier firstQuadrant = {y | (y 0 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ 0 ≤ y 0)} := by
  have hO : IsOpen firstQuadrant :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  ext y; rw [frontier, mem_sdiff, closure_firstQuadrant, hO.interior_eq]
  simp only [mem_ofPred_eq, mem_firstQuadrant_iff, not_and, not_lt]
  exact ⟨fun ⟨⟨h0, h1⟩, hn⟩ ↦ (lt_or_ge 0 (y 0)).elim
      (fun h ↦ Or.inr ⟨le_antisymm (hn h) h1, h0⟩) (fun h ↦ Or.inl ⟨le_antisymm h h0, h1⟩),
    fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨⟨h0.symm.le, h1⟩, fun _ ↦ by linarith⟩)
      (fun ⟨h1, h0⟩ ↦ ⟨⟨h0, h1.symm.le⟩, fun _ ↦ h1.le⟩)⟩

/-- Frontier of `reflexQuadrant` coincides with that of `firstQuadrant`. -/
theorem frontier_reflexQuadrant : frontier reflexQuadrant = frontier firstQuadrant := by
  have hO : IsOpen reflexQuadrant :=
    (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).union
      (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  ext y; rw [frontier, mem_sdiff, closure_reflexQuadrant, hO.interior_eq, frontier_firstQuadrant]
  simp only [mem_ofPred_eq, mem_reflexQuadrant_iff, not_or, not_lt]
  exact ⟨fun ⟨h, h0', h1'⟩ ↦ h.imp (fun h0 ↦ ⟨le_antisymm h0 h0', h1'⟩)
      (fun h1 ↦ ⟨le_antisymm h1 h1', h0'⟩), fun h ↦ h.elim
    (fun ⟨h0, h1⟩ ↦ ⟨Or.inl h0.le, h0.symm.le, h1⟩) (fun ⟨h1, h0⟩ ↦ ⟨Or.inr h1.le, h0, h1.symm.le⟩)⟩

/-- Intersection of `frontier firstQuadrant` with `ball 0 R` equals the two corner rays. -/
theorem frontier_firstQuadrant_inter_ball (R : ℝ) :
    frontier firstQuadrant ∩ ball 0 R = cornerRayPlus R ∪ cornerRayMinus R := by
  ext y; rw [mem_inter_iff, frontier_firstQuadrant, mem_ball, dist_zero_right, mem_union]
  simp only [mem_ofPred_eq, mem_cornerRayPlus_iff, mem_cornerRayMinus_iff]
  have h1 : y 0 = 0 → 0 ≤ y 1 → ‖y‖ = y 1 := fun a _ ↦ by
    have := norm_sq_eq y; rw [a] at this; nlinarith [norm_nonneg y]
  have h0 : y 1 = 0 → 0 ≤ y 0 → ‖y‖ = y 0 := fun a _ ↦ by
    have := norm_sq_eq y; rw [a] at this; nlinarith [norm_nonneg y]
  exact ⟨fun ⟨h, hn⟩ ↦ h.imp (fun ⟨a, b⟩ ↦ ⟨a, b, h1 a b ▸ hn⟩) (fun ⟨a, b⟩ ↦ ⟨a, b, h0 a b ▸ hn⟩),
    fun h ↦ h.elim (fun ⟨a, b, r⟩ ↦ ⟨Or.inl ⟨a, b⟩, (h1 a b).symm ▸ r⟩)
      (fun ⟨a, b, r⟩ ↦ ⟨Or.inr ⟨a, b⟩, (h0 a b).symm ▸ r⟩)⟩

/-- `D` has a flat local boundary at `p` in orthonormal frame `V` on `ball p R`. -/
def IsFlatBoundaryAt (D : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop :=
  0 < R ∧ ∀ y ∈ Metric.ball 0 R, (p + V y ∈ D ↔ 0 < y 1)

/-- `D` has a convex right-angled (`π/2`) corner at `p` in orthonormal frame `V` on `ball p R`. -/
def IsConvexRightCornerAt (D : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop :=
  0 < R ∧ ∀ y ∈ Metric.ball 0 R, (p + V y ∈ D ↔ 0 < y 0 ∧ 0 < y 1)

/-- `D` has a reflex right-angled (`3π/2`) corner at `p` in orthonormal frame `V` on `ball p R`. -/
def IsReflexRightCornerAt (D : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop :=
  0 < R ∧ ∀ y ∈ Metric.ball 0 R, (p + V y ∈ D ↔ y 0 < 0 ∨ y 1 < 0)

/-- `D` has either a convex or reflex right-angled corner at `p` in frame `V` on `ball p R`. -/
def IsRightAngledCornerAt (D : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop :=
  IsConvexRightCornerAt D p V R ∨ IsReflexRightCornerAt D p V R

/-- `D` admits a local flat boundary chart at `p`. -/
def HasFlatBoundaryAt (D : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ V R, IsFlatBoundaryAt D p V R

/-- `D` admits a local right-angled corner chart (convex or reflex) at `p`. -/
def HasRightAngledCornerAt (D : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ V R, IsRightAngledCornerAt D p V R

section LocalCharts
variable {D D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))} {p y : EuclideanSpace ℝ (Fin 2)}
  {V V₁ V₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {R r R₁ R₂ : ℝ}

/-- Unfolding characterization of `IsFlatBoundaryAt`. -/
@[grind =] theorem isFlatBoundaryAt_iff :
    IsFlatBoundaryAt D p V R ↔ 0 < R ∧ ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ 0 < y 1) := Iff.rfl

/-- Unfolding characterization of `IsConvexRightCornerAt`. -/
@[grind =] theorem isConvexRightCornerAt_iff : IsConvexRightCornerAt D p V R ↔
    0 < R ∧ ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ 0 < y 0 ∧ 0 < y 1) := Iff.rfl

/-- Unfolding characterization of `IsReflexRightCornerAt`. -/
@[grind =] theorem isReflexRightCornerAt_iff : IsReflexRightCornerAt D p V R ↔
    0 < R ∧ ∀ y ∈ ball 0 R, (p + V y ∈ D ↔ y 0 < 0 ∨ y 1 < 0) := Iff.rfl

/-- Unfolding characterization of `IsRightAngledCornerAt`. -/
@[grind =] theorem isRightAngledCornerAt_iff : IsRightAngledCornerAt D p V R ↔
    IsConvexRightCornerAt D p V R ∨ IsReflexRightCornerAt D p V R := Iff.rfl

/-- Unfolding characterization of `HasFlatBoundaryAt`. -/
@[grind =] theorem hasFlatBoundaryAt_iff :
    HasFlatBoundaryAt D p ↔ ∃ V R, IsFlatBoundaryAt D p V R := Iff.rfl

/-- Unfolding characterization of `HasRightAngledCornerAt`. -/
@[grind =] theorem hasRightAngledCornerAt_iff :
    HasRightAngledCornerAt D p ↔ ∃ V R, IsRightAngledCornerAt D p V R := Iff.rfl

/-- Shrinking the chart radius preserves `IsFlatBoundaryAt`. -/
theorem IsFlatBoundaryAt.mono (h : IsFlatBoundaryAt D p V R) (hr : 0 < r) (hrR : r ≤ R) :
    IsFlatBoundaryAt D p V r := ⟨hr, fun y hy ↦ h.2 y (ball_subset_ball hrR hy)⟩

/-- Shrinking the chart radius preserves `IsConvexRightCornerAt`. -/
theorem IsConvexRightCornerAt.mono (h : IsConvexRightCornerAt D p V R) (hr : 0 < r) (hrR : r ≤ R) :
    IsConvexRightCornerAt D p V r := ⟨hr, fun y hy ↦ h.2 y (ball_subset_ball hrR hy)⟩

/-- Shrinking the chart radius preserves `IsReflexRightCornerAt`. -/
theorem IsReflexRightCornerAt.mono (h : IsReflexRightCornerAt D p V R) (hr : 0 < r) (hrR : r ≤ R) :
    IsReflexRightCornerAt D p V r := ⟨hr, fun y hy ↦ h.2 y (ball_subset_ball hrR hy)⟩

/-- Shrinking the chart radius preserves `IsRightAngledCornerAt`. -/
theorem IsRightAngledCornerAt.mono (h : IsRightAngledCornerAt D p V R) (hr : 0 < r) (hrR : r ≤ R) :
    IsRightAngledCornerAt D p V r := h.imp (fun hc ↦ hc.mono hr hrR) (fun href ↦ href.mono hr hrR)

private lemma volume_rays_zero (p : P2) (V : P2Iso) (R : ℝ) :
    volume ((fun y ↦ p + V y) '' (cornerRayPlus R ∪ cornerRayMinus R)) = 0 := by
  rw [image_union]; exact measure_union_null
    (measure_mono_null (image_mono fun _ hy ↦ hy.1) (volume_affineLine_zero p V 0))
    (measure_mono_null (image_mono fun _ hy ↦ hy.1) (volume_affineLine_zero p V 1))

/-- Local closure membership inside a flat boundary chart. -/
theorem IsFlatBoundaryAt.mem_closure_iff (h : IsFlatBoundaryAt D p V R) (hy : y ∈ ball 0 R) :
    p + V y ∈ closure D ↔ 0 ≤ y 1 := by
  rw [chart_cl_iff (M := upperHalfPlane) h.2 hy, closure_upperHalfPlane]; rfl

/-- Local exterior membership inside a flat boundary chart. -/
theorem IsFlatBoundaryAt.mem_compl_closure_iff (h : IsFlatBoundaryAt D p V R) (hy : y ∈ ball 0 R) :
    p + V y ∈ (closure D)ᶜ ↔ y 1 < 0 := by rw [mem_compl_iff, h.mem_closure_iff hy, not_le]

/-- Local regular-openness inside a flat boundary chart. -/
theorem IsFlatBoundaryAt.mem_interior_closure_iff (h : IsFlatBoundaryAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ interior (closure D) ↔ 0 < y 1 := by
  rw [chart_int_iff (fun _ hz ↦ chart_cl_iff (M := upperHalfPlane) h.2 hz) hy,
    interior_closure_upperHalfPlane]; rfl

/-- Local frontier membership inside a flat boundary chart. -/
theorem IsFlatBoundaryAt.mem_frontier_iff (h : IsFlatBoundaryAt D p V R) (hy : y ∈ ball 0 R) :
    p + V y ∈ frontier D ↔ y 1 = 0 := by
  rw [chart_fr_iff (M := upperHalfPlane) h.2 hy, frontier_upperHalfPlane]; rfl

/-- Local frontier description on `ball p R` for a flat boundary chart. -/
theorem IsFlatBoundaryAt.frontier_inter_ball (h : IsFlatBoundaryAt D p V R) :
    frontier D ∩ ball p R =
      (fun y ↦ p + V y) '' ({y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} ∩ ball 0 R) := by
  rw [chart_fr_ball (M := upperHalfPlane) h.2, frontier_upperHalfPlane]

/-- Local nullity of the frontier inside a flat boundary chart. -/
theorem IsFlatBoundaryAt.volume_frontier_inter_ball (h : IsFlatBoundaryAt D p V R) :
    volume (frontier D ∩ ball p R) = 0 :=
  h.frontier_inter_ball ▸ measure_mono_null (image_mono inter_subset_left)
    (volume_affineLine_zero p V 1)

/-- Local closure membership inside a convex right-angled corner chart. -/
theorem IsConvexRightCornerAt.mem_closure_iff (h : IsConvexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ closure D ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  rw [chart_cl_iff (M := firstQuadrant) h.2 hy, closure_firstQuadrant]; rfl

/-- Local exterior membership inside a convex right-angled corner chart. -/
theorem IsConvexRightCornerAt.mem_compl_closure_iff (h : IsConvexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ (closure D)ᶜ ↔ y 0 < 0 ∨ y 1 < 0 := by
  rw [mem_compl_iff, h.mem_closure_iff hy, not_and_or, not_le, not_le]

/-- Local regular-openness inside a convex right-angled corner chart. -/
theorem IsConvexRightCornerAt.mem_interior_closure_iff (h : IsConvexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ interior (closure D) ↔ 0 < y 0 ∧ 0 < y 1 := by
  rw [chart_int_iff (fun _ hz ↦ chart_cl_iff (M := firstQuadrant) h.2 hz) hy,
    interior_closure_firstQuadrant]; rfl

/-- Local frontier membership inside a convex right-angled corner chart. -/
theorem IsConvexRightCornerAt.mem_frontier_iff (h : IsConvexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) :
    p + V y ∈ frontier D ↔ (y 0 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ 0 ≤ y 0) := by
  rw [chart_fr_iff (M := firstQuadrant) h.2 hy, frontier_firstQuadrant]; rfl

/-- Local frontier description on `ball p R` as two corner rays for a convex corner chart. -/
theorem IsConvexRightCornerAt.frontier_inter_ball (h : IsConvexRightCornerAt D p V R) :
    frontier D ∩ ball p R = (fun y ↦ p + V y) '' (cornerRayPlus R ∪ cornerRayMinus R) := by
  rw [chart_fr_ball (M := firstQuadrant) h.2, frontier_firstQuadrant_inter_ball]

/-- Local nullity of the frontier inside a convex right-angled corner chart. -/
theorem IsConvexRightCornerAt.volume_frontier_inter_ball (h : IsConvexRightCornerAt D p V R) :
    volume (frontier D ∩ ball p R) = 0 := h.frontier_inter_ball ▸ volume_rays_zero p V R

/-- Local closure membership inside a reflex right-angled corner chart. -/
theorem IsReflexRightCornerAt.mem_closure_iff (h : IsReflexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ closure D ↔ y 0 ≤ 0 ∨ y 1 ≤ 0 := by
  rw [chart_cl_iff (M := reflexQuadrant) h.2 hy, closure_reflexQuadrant]; rfl

/-- Local exterior membership inside a reflex right-angled corner chart. -/
theorem IsReflexRightCornerAt.mem_compl_closure_iff (h : IsReflexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ (closure D)ᶜ ↔ 0 < y 0 ∧ 0 < y 1 := by
  rw [mem_compl_iff, h.mem_closure_iff hy, not_or, not_le, not_le]

/-- Local regular-openness inside a reflex right-angled corner chart. -/
theorem IsReflexRightCornerAt.mem_interior_closure_iff (h : IsReflexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) : p + V y ∈ interior (closure D) ↔ y 0 < 0 ∨ y 1 < 0 := by
  rw [chart_int_iff (fun _ hz ↦ chart_cl_iff (M := reflexQuadrant) h.2 hz) hy,
    interior_closure_reflexQuadrant]; rfl

/-- Local frontier membership inside a reflex right-angled corner chart. -/
theorem IsReflexRightCornerAt.mem_frontier_iff (h : IsReflexRightCornerAt D p V R)
    (hy : y ∈ ball 0 R) :
    p + V y ∈ frontier D ↔ (y 0 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ 0 ≤ y 0) := by
  rw [chart_fr_iff (M := reflexQuadrant) h.2 hy, frontier_reflexQuadrant, frontier_firstQuadrant]
  rfl

/-- Local frontier description on `ball p R` as two corner rays for a reflex corner chart. -/
theorem IsReflexRightCornerAt.frontier_inter_ball (h : IsReflexRightCornerAt D p V R) :
    frontier D ∩ ball p R = (fun y ↦ p + V y) '' (cornerRayPlus R ∪ cornerRayMinus R) := by
  rw [chart_fr_ball (M := reflexQuadrant) h.2, frontier_reflexQuadrant,
    frontier_firstQuadrant_inter_ball]

/-- Local nullity of the frontier inside a reflex right-angled corner chart. -/
theorem IsReflexRightCornerAt.volume_frontier_inter_ball (h : IsReflexRightCornerAt D p V R) :
    volume (frontier D ∩ ball p R) = 0 := h.frontier_inter_ball ▸ volume_rays_zero p V R

private lemma diag_mem_ball (hr : 0 < r) : (!₂[r / 4, -(r / 4)] : P2) ∈ ball 0 r := by
  rw [mem_ball, dist_zero_right]; exact norm_vec2_lt hr (by nlinarith)

private lemma antipodal_of_flat (h : IsFlatBoundaryAt D p V R) :
    ∃ w : P2, w ≠ 0 ∧ p + w ∈ closure D ∧ p - w ∈ closure D := by
  have hyB : (!₂[R / 2, 0] : P2) ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right, norm_axis0 (by linarith [h.1])]; linarith [h.1]
  refine ⟨V !₂[R / 2, 0], fun h0 ↦ ?_, (h.mem_closure_iff hyB).2 (by simp),
    by simpa only [sub_eq_add_neg, ← map_neg] using
      (h.mem_closure_iff (by simpa [mem_ball] using hyB)).2 (by simp)⟩
  have := congrArg (fun q : P2 ↦ q 0) (V.injective (h0.trans (map_zero V).symm))
  simp only [vec2_0, PiLp.zero_apply] at this; linarith [h.1]

private lemma antipodal_of_reflex (h : IsReflexRightCornerAt D p V R) :
    ∃ w : P2, w ≠ 0 ∧ p + w ∈ D ∧ p - w ∈ D := by
  refine ⟨V !₂[R / 4, -(R / 4)], fun h0 ↦ ?_,
    (h.2 _ (diag_mem_ball h.1)).2 (Or.inr (by simp; linarith [h.1])),
    by simpa only [sub_eq_add_neg, ← map_neg] using
      (h.2 _ (by simpa [mem_ball] using diag_mem_ball h.1)).2 (Or.inl (by simp; linarith [h.1]))⟩
  have := congrArg (fun q : P2 ↦ q 0) (V.injective (h0.trans (map_zero V).symm))
  simp only [vec2_0, PiLp.zero_apply] at this; linarith [h.1]

/-- A convex planar set cannot admit a reflex right-angled corner. -/
theorem not_isReflexRightCornerAt_of_convex (hconv : Convex ℝ D)
    (href : IsReflexRightCornerAt D p V R) : False := by
  obtain ⟨w, _, hp1, hp2⟩ := antipodal_of_reflex href
  have hm : (1 / 2 : ℝ) • (p + w) + (1 / 2 : ℝ) • (p - w) ∈ D :=
    hconv hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (p + w) + (1 / 2 : ℝ) • (p - w) = p + V 0 := by
    simp only [map_zero, add_zero, smul_add, smul_sub]; module
  have h0 := (href.2 0 (mem_ball_self href.1)).1 (heq ▸ hm); simp at h0

/-- A convex set's right-angled corners are automatically convex right-angled corners. -/
theorem isConvexRightCornerAt_of_convex (hconv : Convex ℝ D)
    (h : IsRightAngledCornerAt D p V R) : IsConvexRightCornerAt D p V R :=
  h.resolve_right (not_isReflexRightCornerAt_of_convex hconv)

private lemma flat_antipodal_false {S : Set P2} (hr : 0 < r)
    (h1 : p + V₂ !₂[r / 4, -(r / 4)] ∈ S) (h2 : p + V₂ (-!₂[r / 4, -(r / 4)]) ∈ S)
    (hsign : (∀ z ∈ ball 0 r, p + V₁ z ∈ S → z 1 < 0) ∨
      (∀ z ∈ ball 0 r, p + V₁ z ∈ S → 0 < z 1)) : False := by
  let z : P2 := V₁.symm (V₂ !₂[r / 4, -(r / 4)])
  have hzB : z ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, z, LinearIsometryEquiv.norm_map] using diag_mem_ball hr
  have hnzB : -z ∈ ball 0 r := by simpa only [mem_ball, dist_zero_right, norm_neg] using hzB
  have ha : p + V₁ z ∈ S := by simpa only [z, LinearIsometryEquiv.apply_symm_apply] using h1
  have hb : p + V₁ (-z) ∈ S := by
    simpa only [z, map_neg, LinearIsometryEquiv.apply_symm_apply] using h2
  rcases hsign with h | h <;> (have := h z hzB ha; have c := h (-z) hnzB hb; simp at c; linarith)

/-- A boundary point cannot simultaneously be flat and a convex right-angled corner. -/
theorem not_isFlatBoundaryAt_and_isConvexRightCornerAt
    (hf : IsFlatBoundaryAt D p V₁ R₁) (hc : IsConvexRightCornerAt D p V₂ R₂) : False :=
  let r := min R₁ R₂; have hr : 0 < r := lt_min hf.1 hc.1
  let hc' := hc.mono hr (min_le_right _ _)
  flat_antipodal_false (S := (closure D)ᶜ) hr
    ((hc'.mem_compl_closure_iff (diag_mem_ball hr)).2 (Or.inr (by simp only [vec2_1]; linarith)))
    ((hc'.mem_compl_closure_iff (by simpa [mem_ball] using diag_mem_ball hr)).2
      (Or.inl (by simp only [PiLp.neg_apply, vec2_0]; linarith)))
    (Or.inl fun z hz hm ↦ ((hf.mono hr (min_le_left _ _)).mem_compl_closure_iff hz).1 hm)

/-- A boundary point cannot simultaneously be flat and a reflex right-angled corner. -/
theorem not_isFlatBoundaryAt_and_isReflexRightCornerAt
    (hf : IsFlatBoundaryAt D p V₁ R₁) (href : IsReflexRightCornerAt D p V₂ R₂) : False :=
  let r := min R₁ R₂; have hr : 0 < r := lt_min hf.1 href.1
  let href' := href.mono hr (min_le_right _ _)
  flat_antipodal_false (S := D) hr
    ((href'.2 _ (diag_mem_ball hr)).2 (Or.inr (by simp only [vec2_1]; linarith)))
    ((href'.2 _ (by simpa [mem_ball] using diag_mem_ball hr)).2
      (Or.inl (by simp only [PiLp.neg_apply, vec2_0]; linarith)))
    (Or.inr fun z hz hm ↦ ((hf.mono hr (min_le_left _ _)).2 z hz).1 hm)

/-- A boundary point cannot simultaneously be a convex and a reflex right-angled corner. -/
theorem not_isConvexRightCornerAt_and_isReflexRightCornerAt
    (hc : IsConvexRightCornerAt D p V₁ R₁) (href : IsReflexRightCornerAt D p V₂ R₂) : False := by
  let r := min R₁ R₂; have hr : 0 < r := lt_min hc.1 href.1
  have hc' := hc.mono hr (min_le_left _ _); have href' := href.mono hr (min_le_right _ _)
  have hconv : Convex ℝ (D ∩ ball p r) := by
    have hsub : D ∩ ball p r = (fun y ↦ p + V₁ y) '' (firstQuadrant ∩ ball 0 r) := by
      ext z; exact ⟨fun ⟨hzD, hzb⟩ ↦ by
        rw [← chart_img_ball p V₁ r] at hzb; rcases hzb with ⟨y, hy, rfl⟩
        exact ⟨y, ⟨(hc'.2 y hy).1 hzD, hy⟩, rfl⟩, fun ⟨y, ⟨hyQ, hyB⟩, h⟩ ↦ h ▸
        ⟨(hc'.2 y hyB).2 hyQ, (chart_img_ball p V₁ r) ▸ ⟨y, hyB, rfl⟩⟩⟩
    rw [hsub, show (fun y ↦ p + V₁ y) = ⇑(AffineMap.const ℝ P2 p + V₁.toLinearMap.toAffineMap)
      from by ext y; simp]
    exact (((convex_halfSpace_gt (EuclideanSpace.proj 0).toLinearMap.isLinear 0).inter
      (convex_halfSpace_gt (EuclideanSpace.proj 1).toLinearMap.isLinear 0)).inter
      (convex_ball 0 r)).affine_image _
  exact not_isReflexRightCornerAt_of_convex hconv (V := V₂) (p := p) (R := r) ⟨hr, fun y hy ↦ by
    have hyB : p + V₂ y ∈ ball p r := (chart_img_ball p V₂ r) ▸ ⟨y, hy, rfl⟩
    simp only [mem_inter_iff, hyB, and_true]; exact href'.2 y hy⟩

/-- Mutual exclusion between flat boundary points and right-angled corners. -/
theorem not_hasFlatBoundaryAt_and_hasRightAngledCornerAt :
    ¬ (HasFlatBoundaryAt D p ∧ HasRightAngledCornerAt D p) := fun ⟨⟨_, _, hf⟩, ⟨_, _, h⟩⟩ ↦
  h.elim (not_isFlatBoundaryAt_and_isConvexRightCornerAt hf)
    (not_isFlatBoundaryAt_and_isReflexRightCornerAt hf)
end LocalCharts

/-! ### Section 2: Unbounded exterior component and bounded right-angled polygonal domains -/

/-- The unbounded exterior of a planar set `D`: the choice-free union of all unbounded connected
components of `(closure D)ᶜ`. When `D` is bounded, this is its unique unbounded component. -/
def unboundedExterior (D : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ¬ Bornology.IsBounded (connectedComponentIn (closure D)ᶜ x)}

section GlobalTheory

variable {D D₁ D₂ K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}

/-- Definitional equality for `unboundedExterior`. -/
theorem unboundedExterior_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    unboundedExterior D = {x | ¬ Bornology.IsBounded (connectedComponentIn (closure D)ᶜ x)} := rfl

/-- Membership characterization for `unboundedExterior`. -/
@[simp, grind =] theorem mem_unboundedExterior_iff :
    x ∈ unboundedExterior D ↔ ¬ Bornology.IsBounded (connectedComponentIn (closure D)ᶜ x) := Iff.rfl

/-- The unbounded exterior is always contained in `(closure D)ᶜ`. -/
theorem unboundedExterior_subset_compl_closure (D : Set (EuclideanSpace ℝ (Fin 2))) :
    unboundedExterior D ⊆ (closure D)ᶜ := fun x hx hcl ↦
  hx (connectedComponentIn_eq_empty (show x ∉ (closure D)ᶜ from fun h ↦ h hcl) ▸
    Bornology.isBounded_empty)

/-- The unbounded exterior of any planar set is open. -/
theorem isOpen_unboundedExterior (D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOpen (unboundedExterior D) := isOpen_iff_forall_mem_open.2 fun x hx ↦
  ⟨connectedComponentIn (closure D)ᶜ x, fun _ hy ↦ by
    rw [mem_unboundedExterior_iff, ← connectedComponentIn_eq hy]; exact hx,
    isClosed_closure.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn (unboundedExterior_subset_compl_closure D hx)⟩

private lemma isConnected_compl_ball {R : ℝ} (hR : 0 < R) : IsConnected (ball (0 : P2) R)ᶜ := by
  have h0 : IsConnected ({0}ᶜ : Set P2) := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0
  let g : P2 → P2 := fun x ↦ max 1 (R / ‖x‖) • x
  have himg : g '' ({0}ᶜ : Set P2) = (ball (0 : P2) R)ᶜ := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by
        have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt, norm_smul,
          Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
        calc R = (R / ‖x‖) * ‖x‖ := (div_mul_cancel₀ R hxn.ne').symm
          _ ≤ max 1 (R / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hxn.le,
      fun hy ↦ by
        rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hy
        have hyn : 0 < ‖y‖ := lt_of_lt_of_le hR hy
        exact ⟨y, norm_pos_iff.1 hyn, by simp [g, max_eq_left ((div_le_one hyn).2 hy)]⟩⟩
  exact himg ▸ h0.image g ((ContinuousOn.sup continuousOn_const (continuousOn_const.div
    continuous_norm.continuousOn fun _ hx ↦ norm_ne_zero_iff.2 hx)).smul continuousOn_id)

private lemma not_isBounded_compl_ball (R : ℝ) : ¬ Bornology.IsBounded (ball (0 : P2) R)ᶜ := by
  intro hb; obtain ⟨M, hM⟩ := hb.subset_ball 0
  have hxn : ‖(!₂[max (max R M) 0 + 1, 0] : P2)‖ = max (max R M) 0 + 1 :=
    norm_axis0 (by linarith [le_max_right (max R M) 0])
  have hin : (!₂[max (max R M) 0 + 1, 0] : P2) ∈ ball 0 M := hM (by
    rw [mem_compl_iff, mem_ball, dist_zero_right, hxn]
    linarith [le_max_left R M, le_max_left (max R M) 0])
  rw [mem_ball, dist_zero_right, hxn] at hin; linarith [le_max_right R M, le_max_left (max R M) 0]

/-- For a bounded set `D`, the complement of a sufficiently large ball lies in
`unboundedExterior D`. -/
theorem exists_ball_compl_subset_unboundedExterior (hbd : Bornology.IsBounded D) :
    ∃ R > 0, (ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ ⊆ unboundedExterior D := by
  obtain ⟨R₀, hR₀⟩ := hbd.closure.subset_ball 0
  let R := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨R, hR, fun x hx hb ↦ not_isBounded_compl_ball R (hb.subset
    ((isConnected_compl_ball hR).isPreconnected.subset_connectedComponentIn hx
      (compl_subset_compl.2 (hR₀.trans (ball_subset_ball (le_max_left _ _))))))⟩

/-- For a bounded planar set `D`, `unboundedExterior D` is connected. -/
theorem isConnected_unboundedExterior (hbd : Bornology.IsBounded D) :
    IsConnected (unboundedExterior D) := by
  obtain ⟨R, hR, hRsub⟩ := exists_ball_compl_subset_unboundedExterior hbd
  have hz₀ : (!₂[R + 1, 0] : P2) ∈ (ball (0 : P2) R)ᶜ := by
    rw [mem_compl_iff, mem_ball, dist_zero_right, norm_axis0 (by linarith)]; linarith
  have hball_in : (ball (0 : P2) R)ᶜ ⊆ connectedComponentIn (closure D)ᶜ !₂[R + 1, 0] :=
    (isConnected_compl_ball hR).isPreconnected.subset_connectedComponentIn hz₀
      (hRsub.trans (unboundedExterior_subset_compl_closure D))
  have heq : unboundedExterior D = connectedComponentIn (closure D)ᶜ !₂[R + 1, 0] :=
    Subset.antisymm (fun x hx ↦ by
      by_contra hnot
      exact hx (isBounded_ball.subset fun y hy ↦ by
        by_contra hy_out
        exact hnot (((connectedComponentIn_eq hy).trans
          (connectedComponentIn_eq (hball_in hy_out)).symm) ▸
          mem_connectedComponentIn (unboundedExterior_subset_compl_closure D hx))))
      fun _ hx ↦ by rw [mem_unboundedExterior_iff, ← connectedComponentIn_eq hx]; exact hRsub hz₀
  exact heq ▸ isConnected_connectedComponentIn_iff.2
    (unboundedExterior_subset_compl_closure D (hRsub hz₀))

/-- If `D` is bounded and `(closure D)ᶜ` is connected, then `unboundedExterior D = (closure D)ᶜ`. -/
theorem unboundedExterior_eq_compl_closure_of_isConnected (hbd : Bornology.IsBounded D)
    (hconn : IsConnected (closure D)ᶜ) : unboundedExterior D = (closure D)ᶜ := by
  refine Subset.antisymm (unboundedExterior_subset_compl_closure D) fun x hx ↦ ?_
  obtain ⟨R, _, hRsub⟩ := exists_ball_compl_subset_unboundedExterior hbd
  rw [mem_unboundedExterior_iff, Subset.antisymm (connectedComponentIn_subset _ _)
    (hconn.isPreconnected.subset_connectedComponentIn hx Subset.rfl)]
  exact fun hb ↦ not_isBounded_compl_ball R
    (hb.subset (hRsub.trans (unboundedExterior_subset_compl_closure D)))

/-- A bounded right-angled polygonal domain in `ℝ²`: a nonempty, open, connected, bounded set
whose frontier consists everywhere locally of either a flat boundary segment or a convex/reflex
right-angled corner. -/
def IsBoundedRightAngledPolygon (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsOpen D ∧ D.Nonempty ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    (∀ p ∈ frontier D, HasFlatBoundaryAt D p ∨ HasRightAngledCornerAt D p)

/-- Unfolding characterization of `IsBoundedRightAngledPolygon`. -/
@[grind =] theorem isBoundedRightAngledPolygon_iff :
    IsBoundedRightAngledPolygon D ↔
      IsOpen D ∧ D.Nonempty ∧ IsConnected D ∧ Bornology.IsBounded D ∧
        (∀ p ∈ frontier D, HasFlatBoundaryAt D p ∨ HasRightAngledCornerAt D p) := Iff.rfl

/-- Every bounded right-angled polygonal domain has compact closure. -/
theorem IsBoundedRightAngledPolygon.isCompact_closure (h : IsBoundedRightAngledPolygon D) :
    IsCompact (closure D) := isCompact_of_isClosed_isBounded isClosed_closure h.2.2.2.1.closure

/-- Every bounded right-angled polygonal domain is regular open: `interior (closure D) = D`. -/
theorem IsBoundedRightAngledPolygon.interior_closure_eq (h : IsBoundedRightAngledPolygon D) :
    interior (closure D) = D := by
  refine Subset.antisymm (fun p hp ↦ ?_) (interior_maximal subset_closure h.1)
  by_contra hpD
  have hpf : p ∈ frontier D := by
    rw [frontier, mem_sdiff, h.1.interior_eq]; exact ⟨interior_subset hp, hpD⟩
  rcases h.2.2.2.2 p hpf with ⟨_, _, hf⟩ | ⟨_, _, hc | href⟩
  · have := (hf.mem_interior_closure_iff (mem_ball_self hf.1)).1 (by simpa using hp); simp at this
  · have := (hc.mem_interior_closure_iff (mem_ball_self hc.1)).1 (by simpa using hp); simp at this
  · have := (href.mem_interior_closure_iff (mem_ball_self href.1)).1 (by simpa using hp)
    simp at this

/-- The frontier of every bounded right-angled polygonal domain has Lebesgue measure zero. -/
theorem IsBoundedRightAngledPolygon.measure_frontier_eq_zero (h : IsBoundedRightAngledPolygon D) :
    MeasureTheory.volume (frontier D) = 0 := by
  classical
  have hcov : ∀ p : frontier D, ∃ R > 0, volume (frontier D ∩ ball p.val R) = 0 := fun p ↦ by
    rcases h.2.2.2.2 p.val p.property with ⟨_, R, hf⟩ | ⟨_, R, hc | href⟩
    · exact ⟨R, hf.1, hf.volume_frontier_inter_ball⟩
    · exact ⟨R, hc.1, hc.volume_frontier_inter_ball⟩
    · exact ⟨R, href.1, href.volume_frontier_inter_ball⟩
  choose R hRpos hRvol using hcov
  have hcomp : IsCompact (frontier D) := isCompact_of_isClosed_isBounded isClosed_frontier
    (h.2.2.2.1.closure.subset frontier_subset_closure)
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun p : frontier D ↦ ball p.val (R p))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hRpos ⟨x, hx⟩)⟩)
  exact measure_mono_null (t := ⋃ p ∈ s, frontier D ∩ ball p.val (R p))
    (fun x hx ↦ by obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx); exact mem_biUnion hp ⟨hx, hxp⟩)
    ((measure_biUnion_null_iff s.countable_toSet).2 fun p _ ↦ hRvol p)

private lemma not_lexMax_of_antipodal {K : Set P2} {p w : P2}
    (hmax0 : ∀ q ∈ K, q 0 ≤ p 0) (hmax1 : ∀ q ∈ K, q 0 = p 0 → q 1 ≤ p 1)
    (hw : w ≠ 0) (hp1 : p + w ∈ K) (hp2 : p - w ∈ K) : False := by
  rcases lt_trichotomy (w 0) 0 with h0lt | h0eq | h0gt
  · have := hmax0 _ hp2; simp only [PiLp.sub_apply] at this; linarith
  · rcases lt_or_gt_of_ne (show w 1 ≠ 0 from fun h1 ↦ hw (plane_ext_iff.2 ⟨h0eq, h1⟩)) with h | h
    · have := hmax1 _ hp2 (by simp [h0eq]); simp only [PiLp.sub_apply] at this; linarith
    · have := hmax1 _ hp1 (by simp [h0eq]); simp only [PiLp.add_apply] at this; linarith
  · have := hmax0 _ hp1; simp only [PiLp.add_apply] at this; linarith

/-- Every bounded right-angled polygonal domain admits a convex right-angled corner lying on the
frontier of `unboundedExterior D` (obtained by lexicographic maximization on `closure D`). -/
theorem IsBoundedRightAngledPolygon.exists_corner_mem_frontier_unboundedExterior
    (h : IsBoundedRightAngledPolygon D) :
    ∃ p ∈ frontier D, p ∈ frontier (unboundedExterior D) ∧
      ∃ V R, IsConvexRightCornerAt D p V R := by
  have hc0 : Continuous (fun y : P2 ↦ y 0) := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous (fun y : P2 ↦ y 1) := (EuclideanSpace.proj 1).continuous
  obtain ⟨x₀, hx₀K, hx₀max⟩ := h.isCompact_closure.exists_isMaxOn (h.2.1.mono subset_closure)
    hc0.continuousOn
  obtain ⟨p, ⟨hpK, hp0⟩, hpmax1⟩ := (h.isCompact_closure.inter_right
    (isClosed_eq hc0 continuous_const)).exists_isMaxOn ⟨x₀, hx₀K, rfl⟩ hc1.continuousOn
  have hmax0 : ∀ q ∈ closure D, q 0 ≤ p 0 := fun q hq ↦ hp0 ▸ hx₀max hq
  have hmax1 : ∀ q ∈ closure D, q 0 = p 0 → q 1 ≤ p 1 := fun q hq hq0 ↦ hpmax1 ⟨hq, hq0.trans hp0⟩
  have hpf : p ∈ frontier D := by
    rw [frontier, mem_sdiff, h.1.interior_eq]; refine ⟨hpK, fun hpD ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.1 p hpD
    have := hmax0 (p + !₂[ε / 2, 0]) (subset_closure (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_axis0 (by linarith)]; linarith)))
    simp only [PiLp.add_apply, vec2_0] at this; linarith
  have hp_ext : p ∈ frontier (unboundedExterior D) := by
    rw [frontier, mem_sdiff, (isOpen_unboundedExterior D).interior_eq]
    refine ⟨?_, fun hm ↦ unboundedExterior_subset_compl_closure D hm hpK⟩
    let ray : Set P2 := (fun t : ℝ ↦ p + t • (!₂[1, 0] : P2)) '' Ioi 0
    have hray_sub : ray ⊆ (closure D)ᶜ := fun _ ⟨t, ht, hEq⟩ hcl ↦ by
      have ht' : 0 < t := ht; have := hmax0 _ (hEq ▸ hcl)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_0, mul_one] at this; linarith
    have hray_unbdd : ¬ Bornology.IsBounded ray := fun hb ↦ by
      obtain ⟨M, hM⟩ := hb.subset_ball p
      have hpos : (0 : ℝ) < max M 0 + 1 := by linarith [le_max_right M 0]
      have hm : p + (max M 0 + 1) • (!₂[1, 0] : P2) ∈ ball p M := hM ⟨max M 0 + 1, hpos, rfl⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le,
        norm_axis0 zero_le_one, mul_one] at hm; linarith [le_max_left M 0]
    have hray_conn : IsConnected ray := isConnected_Ioi.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ⟨p + (ε / 2) • (!₂[1, 0] : P2), fun hb ↦
      hray_unbdd (hb.subset (hray_conn.isPreconnected.subset_connectedComponentIn
        ⟨ε / 2, show (0 : ℝ) < ε / 2 by linarith, rfl⟩ hray_sub)), by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
        norm_axis0 zero_le_one, mul_one]; linarith⟩
  refine ⟨p, hpf, hp_ext, ?_⟩
  rcases h.2.2.2.2 p hpf with ⟨_, _, hf⟩ | ⟨V, R, hc | href⟩
  · obtain ⟨w, hw, hp1, hp2⟩ := antipodal_of_flat hf
    exact False.elim (not_lexMax_of_antipodal hmax0 hmax1 hw hp1 hp2)
  · exact ⟨V, R, hc⟩
  · obtain ⟨w, hw, hp1, hp2⟩ := antipodal_of_reflex href
    exact False.elim
      (not_lexMax_of_antipodal hmax0 hmax1 hw (subset_closure hp1) (subset_closure hp2))

/-- Every bounded right-angled polygonal domain has at least one right-angled corner. -/
theorem IsBoundedRightAngledPolygon.exists_corner (h : IsBoundedRightAngledPolygon D) :
    ∃ p ∈ frontier D, HasRightAngledCornerAt D p := by
  obtain ⟨p, hpf, _, V, R, hc⟩ := h.exists_corner_mem_frontier_unboundedExterior
  exact ⟨p, hpf, V, R, Or.inl hc⟩

/-! ### Section 3: Convex exterior connectedness and convex corner separation -/

private lemma exists_nonzero_nonneg_direction (f₁ f₂ : StrongDual ℝ P2) :
    ∃ v : P2, v ≠ 0 ∧ 0 ≤ f₁ v ∧ 0 ≤ f₂ v := by
  let a : ℝ := f₁ !₂[1, 0]; let b : ℝ := f₁ !₂[0, 1]
  have ⟨w, hwne, hfw⟩ : ∃ w : P2, w ≠ 0 ∧ f₁ w = 0 := by
    by_cases hab : a = 0 ∧ b = 0
    · exact ⟨!₂[1, 0], fun h0 ↦ by have := congrArg (fun q : P2 ↦ q 0) h0; simp at this, hab.1⟩
    · refine ⟨!₂[-b, a], fun h0 ↦ hab ⟨by simpa using congrArg (fun q : P2 ↦ q 1) h0,
        by simpa using congrArg (fun q : P2 ↦ q 0) h0⟩, ?_⟩
      rw [show (!₂[-b, a] : P2) = (-b) • !₂[1, 0] + a • !₂[0, 1] from by rw [plane_ext_iff]; simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (-b) * a + a * b = 0; ring
  exact (le_or_gt 0 (f₂ w)).elim (fun h ↦ ⟨w, hwne, hfw.symm.le, h⟩)
    fun h ↦ ⟨-w, neg_ne_zero.2 hwne, by simp [hfw], by simp; linarith⟩

/-- For any two compact convex sets `K₁, K₂ ⊆ ℝ²`, the complement `(K₁ ∪ K₂)ᶜ` is connected. -/
theorem isConnected_compl_union_of_isCompact_convex (hc₁ : IsCompact K₁) (hv₁ : Convex ℝ K₁)
    (hc₂ : IsCompact K₂) (hv₂ : Convex ℝ K₂) : IsConnected (K₁ ∪ K₂)ᶜ := by
  obtain ⟨R₀, hR₀⟩ := (hc₁.isBounded.union hc₂.isBounded).subset_ball 0
  let R := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcompl : (ball (0 : P2) R)ᶜ ⊆ (K₁ ∪ K₂)ᶜ :=
    compl_subset_compl.2 (hR₀.trans (ball_subset_ball (le_max_left _ _)))
  have hz₀ : (!₂[R + 1, 0] : P2) ∈ (ball (0 : P2) R)ᶜ := by
    rw [mem_compl_iff, mem_ball, dist_zero_right, norm_axis0 (by linarith)]; linarith
  have hball_in : (ball (0 : P2) R)ᶜ ⊆ connectedComponentIn (K₁ ∪ K₂)ᶜ !₂[R + 1, 0] :=
    (isConnected_compl_ball hR).isPreconnected.subset_connectedComponentIn hz₀ hcompl
  have hall : ∀ x ∈ (K₁ ∪ K₂)ᶜ, x ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ !₂[R + 1, 0] := fun x hx ↦ by
    simp only [mem_compl_iff, mem_union, not_or] at hx
    obtain ⟨f₁, _, hfu₁, hu₁⟩ := geometric_hahn_banach_closed_point hv₁ hc₁.isClosed hx.1
    obtain ⟨f₂, _, hfu₂, hu₂⟩ := geometric_hahn_banach_closed_point hv₂ hc₂.isClosed hx.2
    obtain ⟨v, hvne, hfv₁, hfv₂⟩ := exists_nonzero_nonneg_direction f₁ f₂
    let ray : Set P2 := (fun t : ℝ ↦ x + t • v) '' Ici 0
    have hray_sub : ray ⊆ (K₁ ∪ K₂)ᶜ := fun _ ⟨t, ht, hEq⟩ hm ↦ by
      have ht' : 0 ≤ t := ht; rcases hEq ▸ hm with h1 | h2
      · have hlt := (hfu₁ _ h1).trans hu₁; rw [map_add, map_smul, smul_eq_mul] at hlt; nlinarith
      · have hlt := (hfu₂ _ h2).trans hu₂; rw [map_add, map_smul, smul_eq_mul] at hlt; nlinarith
    let T : ℝ := (R + ‖x‖ + 1) / ‖v‖; have hT0 : 0 ≤ T := by positivity
    have hT_out : x + T • v ∈ (ball (0 : P2) R)ᶜ := by
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
      have hTv : ‖T • v‖ = R + ‖x‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg hT0, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hvne)]
      have htri := norm_add_le (x + T • v) (-x)
      rw [show x + T • v + -x = T • v from by abel, norm_neg] at htri; linarith
    rw [connectedComponentIn_eq (hball_in hT_out)]
    have hconn : IsConnected ray := isConnected_Ici.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact hconn.isPreconnected.subset_connectedComponentIn ⟨T, hT0, rfl⟩ hray_sub
      ⟨0, le_rfl, by simp⟩
  rw [← Subset.antisymm (connectedComponentIn_subset _ _) hall]
  exact isConnected_connectedComponentIn_iff.2 (hcompl hz₀)

/-- For any bounded convex planar set `D`, `(closure D)ᶜ` is connected. -/
theorem isConnected_compl_closure_of_isBounded_convex (hbd : Bornology.IsBounded D)
    (hconv : Convex ℝ D) : IsConnected (closure D)ᶜ := by
  have hc := isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
  simpa only [union_self] using
    isConnected_compl_union_of_isCompact_convex hc hconv.closure hc hconv.closure

/-- For any bounded convex planar set `D`, `unboundedExterior D = (closure D)ᶜ`. -/
theorem unboundedExterior_eq_compl_closure_of_isBounded_convex (hbd : Bornology.IsBounded D)
    (hconv : Convex ℝ D) : unboundedExterior D = (closure D)ᶜ :=
  unboundedExterior_eq_compl_closure_of_isConnected hbd
    (isConnected_compl_closure_of_isBounded_convex hbd hconv)

/-- For any two bounded convex planar sets `D₁, D₂`, `(closure D₁ ∪ closure D₂)ᶜ` is connected. -/
theorem isConnected_compl_closure_union_of_isBounded_convex
    (hbd₁ : Bornology.IsBounded D₁) (hconv₁ : Convex ℝ D₁)
    (hbd₂ : Bornology.IsBounded D₂) (hconv₂ : Convex ℝ D₂) :
    IsConnected (closure D₁ ∪ closure D₂)ᶜ :=
  isConnected_compl_union_of_isCompact_convex
    (isCompact_of_isClosed_isBounded isClosed_closure hbd₁.closure) hconv₁.closure
    (isCompact_of_isClosed_isBounded isClosed_closure hbd₂.closure) hconv₂.closure

private lemma exists_corner_of_not_closure_subset (h₁ : IsBoundedRightAngledPolygon D₁)
    (hconv₁ : Convex ℝ D₁) (hconv₂ : Convex ℝ D₂) (hnsub : ¬ closure D₁ ⊆ closure D₂) :
    ∃ p ∈ frontier D₁, HasRightAngledCornerAt D₁ p ∧ p ∉ closure D₂ := by
  obtain ⟨p, hpext, hp2⟩ : ∃ p ∈ (closure D₁).extremePoints ℝ, p ∉ closure D₂ := by
    by_contra hall; push Not at hall
    exact hnsub ((closure_convexHull_extremePoints h₁.isCompact_closure hconv₁.closure) ▸
      closure_minimal (convexHull_min hall hconv₂.closure) isClosed_closure)
  have hnot_antip : ∀ w : P2, w ≠ 0 → p + w ∈ closure D₁ → p - w ∈ closure D₁ → False :=
    fun w hw h1 h2 ↦ hw (sub_eq_self.1 (hpext.2 h2 h1 ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
      by norm_num, by simp only [smul_sub, smul_add]; module⟩))
  have hpf : p ∈ frontier D₁ := by
    rw [frontier, mem_sdiff, h₁.1.interior_eq]; refine ⟨hpext.1, fun hpD ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h₁.1 p hpD
    exact hnot_antip !₂[ε / 2, 0]
      (fun h0 ↦ by have := congrArg (fun q : P2 ↦ q 0) h0; simp at this; linarith)
      (subset_closure (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_axis0 (by linarith)]; linarith)))
      (subset_closure (hball (by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_axis0 (by linarith)]
        linarith)))
  rcases h₁.2.2.2.2 p hpf with ⟨_, _, hf⟩ | hcor
  · obtain ⟨w, hw, h1, h2⟩ := antipodal_of_flat hf; exact False.elim (hnot_antip w hw h1 h2)
  · exact ⟨p, hpf, hcor, hp2⟩

/-- Distinct convex bounded right-angled polygons are separated by at least one corner lying
outside the closure of the other polygon. -/
theorem exists_corner_not_mem_closure_of_ne
    (h₁ : IsBoundedRightAngledPolygon D₁) (hconv₁ : Convex ℝ D₁)
    (h₂ : IsBoundedRightAngledPolygon D₂) (hconv₂ : Convex ℝ D₂) (hne : D₁ ≠ D₂) :
    (∃ p ∈ frontier D₁, HasRightAngledCornerAt D₁ p ∧ p ∉ closure D₂) ∨
      (∃ p ∈ frontier D₂, HasRightAngledCornerAt D₂ p ∧ p ∉ closure D₁) := by
  have hcl_ne : closure D₁ ≠ closure D₂ := fun hcl ↦
    hne (by rw [← h₁.interior_closure_eq, ← h₂.interior_closure_eq, hcl])
  by_cases h12 : closure D₁ ⊆ closure D₂
  · exact Or.inr (exists_corner_of_not_closure_subset h₂ hconv₂ hconv₁
      fun h ↦ hcl_ne (Subset.antisymm h12 h))
  · exact Or.inl (exists_corner_of_not_closure_subset h₁ hconv₁ hconv₂ h12)

end GlobalTheory

/-! ### Section 4: Concrete non-vacuity positive and negative witnesses -/

private noncomputable def mkInvolIso (f : P2 → P2) (hinv : ∀ y, f (f y) = y)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hsq : ∀ y, (f y) 0 ^ 2 + (f y) 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2) : P2Iso where
  toLinearEquiv := ⟨⟨⟨f, hadd⟩, hsmul⟩, f, hinv, hinv⟩
  norm_map' y := by
    change ‖f y‖ = ‖y‖; have : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by rw [norm_sq_eq, norm_sq_eq, hsq]
    nlinarith [norm_nonneg (f y), norm_nonneg y]

private noncomputable def axisFlip (s₀ s₁ : ℝ) (h₀ : s₀ ^ 2 = 1) (h₁ : s₁ ^ 2 = 1) : P2Iso :=
  mkInvolIso (fun y ↦ !₂[s₀ * y 0, s₁ * y 1])
    (fun _ ↦ by rw [plane_ext_iff]; simp [← mul_assoc, ← sq, h₀, h₁])
    (fun _ _ ↦ by rw [plane_ext_iff]; simp [mul_add])
    (fun _ _ ↦ by rw [plane_ext_iff]; simp only [PiLp.smul_apply, smul_eq_mul, vec2_0, vec2_1]
                  exact ⟨by ring, by ring⟩)
    (fun _ ↦ by simp [mul_pow, h₀, h₁])

private noncomputable def axisSwap : P2Iso :=
  mkInvolIso (fun y ↦ !₂[y 1, y 0]) (fun _ ↦ by rw [plane_ext_iff]; simp)
    (fun _ _ ↦ by rw [plane_ext_iff]; simp) (fun _ _ ↦ by rw [plane_ext_iff]; simp)
    (fun _ ↦ by simp [add_comm])

private def openRect (b d : ℝ) : Set P2 := {x | 0 < x 0 ∧ x 0 < b ∧ 0 < x 1 ∧ x 1 < d}

private lemma isOpen_openRect (b d : ℝ) : IsOpen (openRect b d) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
        (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)))

private lemma convex_openRect (b d : ℝ) : Convex ℝ (openRect b d) :=
  (convex_halfSpace_gt (EuclideanSpace.proj 0).toLinearMap.isLinear 0).inter
    ((convex_halfSpace_lt (EuclideanSpace.proj 0).toLinearMap.isLinear b).inter
      ((convex_halfSpace_gt (EuclideanSpace.proj 1).toLinearMap.isLinear 0).inter
        (convex_halfSpace_lt (EuclideanSpace.proj 1).toLinearMap.isLinear d)))

private lemma closure_openRect {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    closure (openRect b d) = {x | 0 ≤ x 0 ∧ x 0 ≤ b ∧ 0 ≤ x 1 ∧ x 1 ≤ d} := by
  refine Subset.antisymm (closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
    ((isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).inter
          (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))))) ?_
  rintro x ⟨h0l, h0u, h1l, h1u⟩; refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  let m : P2 := !₂[b / 2, d / 2]; let t : ℝ := min (1 / 2) (ε / (2 * (‖x - m‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • x + t • m, by
    simp only [openRect, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m,
      vec2_0, vec2_1]; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  rw [dist_eq_norm, show x - ((1 - t) • x + t • m) = t • (x - m) from by module, norm_smul,
    Real.norm_of_nonneg ht0.le]
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * (‖x - m‖ + 1))))
    (show 0 ≤ ‖x - m‖ + 1 by positivity)
  have : ε / (2 * (‖x - m‖ + 1)) * (‖x - m‖ + 1) = ε / 2 := by field_simp
  nlinarith [norm_nonneg (x - m)]

private lemma coord_cases {u x : ℝ} (hu0 : 0 < u) (hl : 0 ≤ x) (hu : x ≤ u) :
    (∃ r > 0, ∀ t, |t| < r → 0 < x + t ∧ x + t < u) ∨
      (∃ s : ℝ, s ^ 2 = 1 ∧ ∃ r > 0, ∀ t, |t| < r → (0 < x + s * t ∧ x + s * t < u ↔ 0 < t)) := by
  rcases eq_or_lt_of_le hl with hl' | hlt
  · exact Or.inr ⟨1, by norm_num, u, hu0, fun t ht ↦ by
      rw [abs_lt] at ht; exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩⟩
  · rcases eq_or_lt_of_le hu with hu' | hgt
    · exact Or.inr ⟨-1, by norm_num, u, hu0, fun t ht ↦ by
        rw [abs_lt] at ht; exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩⟩
    · exact Or.inl ⟨min x (u - x), lt_min hlt (by linarith), fun t ht ↦ by
        rw [abs_lt] at ht
        exact ⟨by linarith [min_le_left x (u - x)], by linarith [min_le_right x (u - x)]⟩⟩

private lemma chart_openRect {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {p : P2}
    (hcl : 0 ≤ p 0 ∧ p 0 ≤ b ∧ 0 ≤ p 1 ∧ p 1 ≤ d) (hnot : p ∉ openRect b d) :
    HasFlatBoundaryAt (openRect b d) p ∨ HasRightAngledCornerAt (openRect b d) p := by
  rcases coord_cases hb hcl.1 hcl.2.1 with ⟨r₀, hr₀, h₀⟩ | ⟨s₀, hs₀, r₀, hr₀, h₀⟩
  · rcases coord_cases hd hcl.2.2.1 hcl.2.2.2 with ⟨r₁, hr₁, h₁⟩ | ⟨s₁, hs₁, r₁, hr₁, h₁⟩
    · exfalso; have := h₀ 0 (by simpa using hr₀); have := h₁ 0 (by simpa using hr₁)
      exact hnot ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨axisFlip 1 s₁ (by norm_num) hs₁, min r₀ r₁, lt_min hr₀ hr₁, fun y hy ↦ by
        obtain ⟨a0, a1⟩ := ball_abs hy
        have := h₀ (y 0) (lt_of_lt_of_le a0 (min_le_left _ _))
        have := h₁ (y 1) (lt_of_lt_of_le a1 (min_le_right _ _))
        change (0 < p 0 + 1 * y 0 ∧ p 0 + 1 * y 0 < b ∧ 0 < p 1 + s₁ * y 1 ∧ p 1 + s₁ * y 1 < d) ↔
          0 < y 1; rw [one_mul]; tauto⟩
  · rcases coord_cases hd hcl.2.2.1 hcl.2.2.2 with ⟨r₁, hr₁, h₁⟩ | ⟨s₁, hs₁, r₁, hr₁, h₁⟩
    · exact Or.inl ⟨(axisFlip 1 s₀ (by norm_num) hs₀).trans axisSwap, min r₀ r₁, lt_min hr₀ hr₁,
        fun y hy ↦ by
          obtain ⟨a0, a1⟩ := ball_abs hy
          have := h₀ (y 1) (lt_of_lt_of_le a1 (min_le_left _ _))
          have := h₁ (y 0) (lt_of_lt_of_le a0 (min_le_right _ _))
          change (0 < p 0 + s₀ * y 1 ∧ p 0 + s₀ * y 1 < b ∧
            0 < p 1 + 1 * y 0 ∧ p 1 + 1 * y 0 < d) ↔ 0 < y 1; rw [one_mul]; tauto⟩
    · exact Or.inr ⟨axisFlip s₀ s₁ hs₀ hs₁, min r₀ r₁, Or.inl ⟨lt_min hr₀ hr₁, fun y hy ↦ by
        obtain ⟨a0, a1⟩ := ball_abs hy
        have := h₀ (y 0) (lt_of_lt_of_le a0 (min_le_left _ _))
        have := h₁ (y 1) (lt_of_lt_of_le a1 (min_le_right _ _))
        change (0 < p 0 + s₀ * y 0 ∧ p 0 + s₀ * y 0 < b ∧
          0 < p 1 + s₁ * y 1 ∧ p 1 + s₁ * y 1 < d) ↔ 0 < y 0 ∧ 0 < y 1; tauto⟩⟩

private lemma chart_of_agree {D : Set P2} {b d r : ℝ} {p : P2} (hb : 0 < b) (hd : 0 < d)
    (hr : 0 < r) (hcl : 0 ≤ p 0 ∧ p 0 ≤ b ∧ 0 ≤ p 1 ∧ p 1 ≤ d) (hnot : p ∉ openRect b d)
    (heq : ∀ z ∈ ball p r, z ∈ openRect b d ↔ z ∈ D) :
    HasFlatBoundaryAt D p ∨ HasRightAngledCornerAt D p := by
  have htr : ∀ {V : P2Iso} {R : ℝ} {y : P2}, y ∈ ball 0 (min R r) →
      (p + V y ∈ openRect b d ↔ p + V y ∈ D) := fun hy ↦
    heq _ ((chart_img_ball p _ r) ▸ ⟨_, ball_subset_ball (min_le_right _ _) hy, rfl⟩)
  rcases chart_openRect hb hd hcl hnot with ⟨V, R, hf⟩ | ⟨V, R, hc | href⟩
  · exact Or.inl ⟨V, min R r, lt_min hf.1 hr,
      fun y hy ↦ (htr hy).symm.trans (hf.2 y (ball_subset_ball (min_le_left _ _) hy))⟩
  · exact Or.inr ⟨V, min R r, Or.inl ⟨lt_min hc.1 hr,
      fun y hy ↦ (htr hy).symm.trans (hc.2 y (ball_subset_ball (min_le_left _ _) hy))⟩⟩
  · exact Or.inr ⟨V, min R r, Or.inr ⟨lt_min href.1 hr,
      fun y hy ↦ (htr hy).symm.trans (href.2 y (ball_subset_ball (min_le_left _ _) hy))⟩⟩

private lemma chart_map_symm {D : Set P2} {U : P2Iso} {p : P2} (hD : ∀ z, U z ∈ D ↔ z ∈ D)
    (h : HasFlatBoundaryAt D (U p) ∨ HasRightAngledCornerAt D (U p)) :
    HasFlatBoundaryAt D p ∨ HasRightAngledCornerAt D p := by
  have heq : ∀ (V : P2Iso) y, U (p + (V.trans U.symm) y) = U p + V y := fun V y ↦ by simp
  rcases h with ⟨V, R, hR, hf⟩ | ⟨V, R, ⟨hR, hc⟩ | ⟨hR, hr⟩⟩
  · exact Or.inl ⟨V.trans U.symm, R, hR, fun y hy ↦ by rw [← hD, heq]; exact hf y hy⟩
  · exact Or.inr ⟨V.trans U.symm, R, Or.inl ⟨hR, fun y hy ↦ by rw [← hD, heq]; exact hc y hy⟩⟩
  · exact Or.inr ⟨V.trans U.symm, R, Or.inr ⟨hR, fun y hy ↦ by rw [← hD, heq]; exact hr y hy⟩⟩

/-- The open unit square `(0, 1) × (0, 1)` in `ℝ²`. -/
def unitOpenSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

/-- Definitional equality for `unitOpenSquare`. -/
theorem unitOpenSquare_def : unitOpenSquare =
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := rfl

/-- Membership characterization for `unitOpenSquare`. -/
@[simp, grind =] theorem mem_unitOpenSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitOpenSquare ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := Iff.rfl

/-- `unitOpenSquare` is convex. -/
theorem convex_unitOpenSquare : Convex ℝ unitOpenSquare := convex_openRect 1 1

/-- `unitOpenSquare` is a bounded right-angled polygonal domain. -/
theorem isBoundedRightAngledPolygon_unitOpenSquare :
    IsBoundedRightAngledPolygon unitOpenSquare := by
  have hne : unitOpenSquare.Nonempty := ⟨!₂[1 / 2, 1 / 2], by simp; norm_num⟩
  have hbd : Bornology.IsBounded unitOpenSquare := (isBounded_iff_subset_ball 0).2 ⟨2, fun x h ↦ by
    rw [mem_ball, dist_zero_right]
    have : ‖x‖ ^ 2 < 2 ^ 2 := by rw [norm_sq_eq]; nlinarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    nlinarith [norm_nonneg x]⟩
  refine ⟨isOpen_openRect 1 1, hne, convex_unitOpenSquare.isConnected hne, hbd, fun p hp ↦ ?_⟩
  change p ∈ frontier (openRect 1 1) at hp
  rw [frontier, mem_sdiff, (isOpen_openRect 1 1).interior_eq,
    closure_openRect zero_lt_one zero_lt_one] at hp
  exact chart_openRect zero_lt_one zero_lt_one hp.1 hp.2

/-- Open L-shaped polygon `(0, 2)² \ ([1, ∞) × [1, ∞))` with a reflex corner at `(1, 1)`. -/
def lShapedOpenPolygon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ (x 0 < 1 ∨ x 1 < 1)}

/-- Definitional equality for `lShapedOpenPolygon`. -/
theorem lShapedOpenPolygon_def : lShapedOpenPolygon = {x : EuclideanSpace ℝ (Fin 2) |
    0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ (x 0 < 1 ∨ x 1 < 1)} := rfl

/-- Membership characterization for `lShapedOpenPolygon`. -/
@[simp, grind =] theorem mem_lShapedOpenPolygon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapedOpenPolygon ↔
      0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ (x 0 < 1 ∨ x 1 < 1) := Iff.rfl

/-- `lShapedOpenPolygon` has a reflex right-angled corner at `!₂[1, 1]`. -/
theorem isReflexRightCornerAt_lShapedOpenPolygon :
    IsReflexRightCornerAt lShapedOpenPolygon !₂[1, 1] (.refl ℝ _) 1 := ⟨zero_lt_one, fun y hy ↦ by
  obtain ⟨a0, a1⟩ := ball_abs hy; rw [abs_lt] at a0 a1
  simp only [mem_lShapedOpenPolygon_iff, LinearIsometryEquiv.coe_refl, id_eq, PiLp.add_apply,
    vec2_0, vec2_1]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith), fun h ↦ h.elim
    (fun _ ↦ ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩)
    (fun _ ↦ ⟨by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩)⟩⟩

/-- `lShapedOpenPolygon` is not convex. -/
theorem not_convex_lShapedOpenPolygon : ¬ Convex ℝ lShapedOpenPolygon := fun hconv ↦
  not_isReflexRightCornerAt_of_convex hconv isReflexRightCornerAt_lShapedOpenPolygon

/-- `lShapedOpenPolygon` is a bounded right-angled polygonal domain. -/
theorem isBoundedRightAngledPolygon_lShapedOpenPolygon :
    IsBoundedRightAngledPolygon lShapedOpenPolygon := by
  have hu : lShapedOpenPolygon = openRect 1 2 ∪ openRect 2 1 := by
    ext x; simp only [mem_lShapedOpenPolygon_iff, mem_union, openRect, mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c, d, h⟩ ↦ h.imp (fun h ↦ ⟨a, h, c, d⟩) (fun h ↦ ⟨a, b, c, h⟩),
      fun h ↦ h.elim (fun ⟨a, b, c, d⟩ ↦ ⟨a, by linarith, c, d, Or.inl b⟩)
        (fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, by linarith, Or.inr d⟩)⟩
  have hO : IsOpen lShapedOpenPolygon := hu ▸ (isOpen_openRect 1 2).union (isOpen_openRect 2 1)
  have hm1 : (!₂[1 / 2, 1 / 2] : P2) ∈ openRect 1 2 := by simp [openRect]; norm_num
  have hm2 : (!₂[1 / 2, 1 / 2] : P2) ∈ openRect 2 1 := by simp [openRect]; norm_num
  have hc : IsConnected lShapedOpenPolygon := hu ▸
    ((convex_openRect 1 2).isConnected ⟨_, hm1⟩).union ⟨_, hm1, hm2⟩
      ((convex_openRect 2 1).isConnected ⟨_, hm2⟩)
  have hbd : Bornology.IsBounded lShapedOpenPolygon := (isBounded_iff_subset_ball 0).2 ⟨4,
    fun x h ↦ by
      rw [mem_ball, dist_zero_right]
      have : ‖x‖ ^ 2 < 4 ^ 2 := by rw [norm_sq_eq]; nlinarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
      nlinarith [norm_nonneg x]⟩
  have hswap : ∀ z : P2, axisSwap z ∈ lShapedOpenPolygon ↔ z ∈ lShapedOpenPolygon := fun z ↦ by
    simp only [mem_lShapedOpenPolygon_iff]; change (0 < z 1 ∧ z 1 < 2 ∧ 0 < z 0 ∧ z 0 < 2 ∧
      (z 1 < 1 ∨ z 0 < 1)) ↔ _; tauto
  have hside : ∀ {q : P2}, 0 ≤ q 0 → q 0 ≤ 1 → 0 ≤ q 1 → q 1 ≤ 2 → q ∉ lShapedOpenPolygon →
      (q 0 < 1 ∨ 1 < q 1) →
      HasFlatBoundaryAt lShapedOpenPolygon q ∨ HasRightAngledCornerAt lShapedOpenPolygon q := by
    intro q h0l h01 h1l h1u hnotL hlt
    have hnotR : q ∉ openRect 1 2 := fun h ↦
      hnotL ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2, Or.inl h.2.1⟩
    have hdist : ∀ {z : P2} {r : ℝ} (i : Fin 2), z ∈ ball q r → |z i - q i| < r := fun {z} _ i hz ↦
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - q) i)
        (by simpa [mem_ball, dist_eq_norm] using hz)
    rcases hlt with h0 | h1
    · exact chart_of_agree zero_lt_one (by norm_num) (r := 1 - q 0) (by linarith)
        ⟨h0l, h01, h1l, h1u⟩ hnotR fun z hz ↦ by
          have : z 0 < 1 := by linarith [(abs_lt.1 (hdist 0 hz)).2]
          simp only [openRect, mem_ofPred_eq, mem_lShapedOpenPolygon_iff]
          exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, by linarith, c, d, Or.inl b⟩,
            fun ⟨a, _, c, d, _⟩ ↦ ⟨a, this, c, d⟩⟩
    · exact chart_of_agree zero_lt_one (by norm_num) (r := q 1 - 1) (by linarith)
        ⟨h0l, h01, h1l, h1u⟩ hnotR fun z hz ↦ by
          have : 1 < z 1 := by linarith [(abs_lt.1 (hdist 1 hz)).1]
          simp only [openRect, mem_ofPred_eq, mem_lShapedOpenPolygon_iff]
          exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, by linarith, c, d, Or.inl b⟩,
            fun ⟨a, _, c, d, h⟩ ↦ ⟨a, h.resolve_right (by linarith), c, d⟩⟩
  refine ⟨hO, hc.nonempty, hc, hbd, fun p hp ↦ ?_⟩
  rw [frontier, mem_sdiff, hO.interior_eq, hu, closure_union,
    closure_openRect zero_lt_one (by norm_num), closure_openRect (by norm_num) zero_lt_one] at hp
  have hnotL : p ∉ lShapedOpenPolygon := by simpa [← hu] using hp.2
  have hcl : 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 ∧ (p 0 ≤ 1 ∨ p 1 ≤ 1) := hp.1.elim
    (fun h ↦ ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2, Or.inl h.2.1⟩)
    (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2], Or.inr h.2.2.2⟩)
  rcases hcl with ⟨h0l, h0u, h1l, h1u, hL⟩
  by_cases hp0 : p 0 < 1
  · exact hside h0l hp0.le h1l h1u hnotL (Or.inl hp0)
  · by_cases hp1 : p 1 < 1
    · exact chart_map_symm hswap (hside h1l hp1.le h0l h0u ((hswap p).not.2 hnotL) (Or.inl hp1))
    · rcases eq_or_lt_of_le (le_of_not_gt hp0) with h0eq | h0gt
      · rcases eq_or_lt_of_le (le_of_not_gt hp1) with h1eq | h1gt
        · rw [show p = !₂[1, 1] from plane_ext_iff.2 ⟨h0eq.symm, h1eq.symm⟩]
          exact Or.inr ⟨.refl ℝ _, 1, Or.inr isReflexRightCornerAt_lShapedOpenPolygon⟩
        · exact hside h0l h0eq.symm.le h1l h1u hnotL (Or.inr h1gt)
      · exact chart_map_symm hswap (hside h1l (hL.resolve_left (by linarith)) h0l h0u
          ((hswap p).not.2 hnotL) (Or.inr h0gt))

/-- Negative witness: the open unit disc `Metric.ball 0 1` is not a bounded right-angled polygon,
because the unit circle contains no non-degenerate straight line segment. -/
theorem not_isBoundedRightAngledPolygon_unitBall :
    ¬ IsBoundedRightAngledPolygon (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  let p : P2 := !₂[1, 0]; have hpnorm : ‖p‖ = 1 := norm_axis0 zero_le_one
  have hpf : p ∈ frontier (ball (0 : P2) 1) := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]; exact hpnorm
  have hsmul : ∀ (V : P2Iso) (t : ℝ), t • V !₂[1, 0] = V !₂[t, 0] := fun V t ↦ by
    rw [← map_smul]; congr 1; rw [plane_ext_iff]; simp
  obtain ⟨V, R, hR, hfront⟩ : ∃ V : P2Iso, ∃ R : ℝ, 0 < R ∧
      ∀ t : ℝ, 0 < t → t < R → p + t • V !₂[1, 0] ∈ frontier (ball (0 : P2) 1) := by
    rcases h.2.2.2.2 p hpf with ⟨V, R, hf⟩ | ⟨V, R, hc | href⟩
    · exact ⟨V, R, hf.1, fun t ht0 htR ↦ hsmul V t ▸ (hf.mem_frontier_iff
        (by rw [mem_ball, dist_zero_right, norm_axis0 ht0.le]; exact htR)).2 (by simp)⟩
    · exact ⟨V, R, hc.1, fun t ht0 htR ↦ hsmul V t ▸ (hc.mem_frontier_iff
        (by rw [mem_ball, dist_zero_right, norm_axis0 ht0.le]; exact htR)).2
        (Or.inr ⟨by simp, by simp [ht0.le]⟩)⟩
    · exact ⟨V, R, href.1, fun t ht0 htR ↦ hsmul V t ▸ (href.mem_frontier_iff
        (by rw [mem_ball, dist_zero_right, norm_axis0 ht0.le]; exact htR)).2
        (Or.inr ⟨by simp, by simp [ht0.le]⟩)⟩
  let u : P2 := V !₂[1, 0]
  have hunorm : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_axis0 zero_le_one]
  have hquad : ∀ t : ℝ, 0 < t → t < R → 2 * inner ℝ p u + t = 0 := fun t ht0 htR ↦ by
    have hnorm : ‖p + t • u‖ = 1 := by
      simpa [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] using hfront t ht0 htR
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_right,
      hpnorm, hunorm] at h1
    exact (mul_eq_zero.1 (show t * (2 * inner ℝ p u + t) = 0 by linarith)).resolve_left ht0.ne'
  linarith [hquad (R / 4) (by linarith) (by linarith), hquad (R / 2) (by linarith) (by linarith)]

end Polygon
