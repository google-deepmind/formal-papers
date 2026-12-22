/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Mul

/-!
# Edge-Concave Functions, Longest-Edge Bisection, and Interval Hausdorff Distance

Euclidean hyperbox geometry, longest-edge bisection, coordinatewise edge-concavity, Tardella's
vertex-minimum theorem, and exact Hausdorff distance between compact real intervals:

1. **Axis-aligned Euclidean boxes**: `Optimization.closedBox`, `Optimization.Hyperbox`,
   midpoints, vertices (`Hyperbox.vertex`, `Hyperbox.vertexFinset`, `Hyperbox.vertexSet`),
   convexity, closedness, boundedness, compactness, `UniqueDiffOn` regularity, Euclidean diameter
   identities, midpoint radius bounds, and `2 ^ n` vertex cardinality.
2. **Longest-edge bisection**: `Hyperbox.longestEdge`, `Hyperbox.bisectLeft`,
   `Hyperbox.bisectRight`, bisection partition `Hyperbox.bisect_union_eq`, strictness preservation,
   and squared-diameter contraction `1 - 3 / (4 * n)`.
3. **Edge-concavity and Tardella's vertex-minimum theorem**: `Optimization.IsEdgeConcaveOn`,
   ray equivalence `Optimization.isEdgeConcaveOn_iff_line`, closure laws
   (`isEdgeConcaveOn_const`, `isEdgeConcaveOn_affine`, `IsEdgeConcaveOn.add`,
   `IsEdgeConcaveOn.smul_nonneg`, `ConcaveOn.isEdgeConcaveOn`, `isEdgeConcaveOn_neg_norm_cube`),
   and vertex minimum attainment (`IsEdgeConcaveOn.exists_vertex_le`,
   `Hyperbox.exists_vertex_le`, `IsEdgeConcaveOn.exists_isMinOn_vertex`,
   `IsEdgeConcaveOn.sInf_eq_inf'_vertex`).
4. **Compact interval Hausdorff distance**: `Metric.hausdorffDist_Icc` and
   `Metric.hausdorffDist_Icc_of_subset`.
5. **Non-vacuity and sharpness witnesses**: `Optimization.isEdgeConcaveOn_bilinear_fin_two`,
   `Optimization.not_concaveOn_bilinear_fin_two`, `Optimization.not_isEdgeConcaveOn_sq_fin_two`,
   and `Optimization.hausdorffDist_Icc_witness`.

## Main declarations

- `Optimization.closedBox`, `Optimization.closedBox_def`, `Optimization.mem_closedBox_iff`,
  `Optimization.convex_closedBox`, `Optimization.isClosed_closedBox`,
  `Optimization.isBounded_closedBox`, `Optimization.isCompact_closedBox`,
  `Optimization.nonempty_closedBox`, `Optimization.midpoint_mem_closedBox`,
  `Optimization.uniqueDiffOn_closedBox`, `Optimization.diam_closedBox_eq`,
  `Optimization.diam_closedBox_eq_sqrt`, `Optimization.diam_closedBox_pos`,
  `Optimization.norm_sub_midpoint_le_half_diam`, `Optimization.sSup_norm_sub_midpoint_eq`.
- `Optimization.Hyperbox`, `Optimization.mem_hyperbox_iff`, `Optimization.Hyperbox.IsStrict`,
  `Optimization.Hyperbox.midpoint`, `Optimization.Hyperbox.vertex`,
  `Optimization.Hyperbox.vertexFinset`, `Optimization.Hyperbox.vertexSet`,
  `Optimization.Hyperbox.card_vertexFinset_eq_two_pow`, `Optimization.Hyperbox.longestEdge`,
  `Optimization.Hyperbox.le_longestEdge_width`, `Optimization.Hyperbox.bisectLeft`,
  `Optimization.Hyperbox.bisectRight`, `Optimization.Hyperbox.bisect_union_eq`,
  `Optimization.Hyperbox.IsStrict.bisectLeft`, `Optimization.Hyperbox.IsStrict.bisectRight`,
  `Optimization.Hyperbox.diam_bisectLeft_sq_le`, `Optimization.Hyperbox.diam_bisectRight_sq_le`.
- `Optimization.IsEdgeConcaveOn`, `Optimization.isEdgeConcaveOn_iff`,
  `Optimization.isEdgeConcaveOn_iff_line`, `Optimization.isEdgeConcaveOn_const`,
  `Optimization.isEdgeConcaveOn_affine`, `Optimization.IsEdgeConcaveOn.add`,
  `Optimization.IsEdgeConcaveOn.smul_nonneg`, `ConcaveOn.isEdgeConcaveOn`,
  `Optimization.isEdgeConcaveOn_neg_norm_cube`, `Optimization.IsEdgeConcaveOn.exists_vertex_le`,
  `Optimization.Hyperbox.exists_vertex_le`, `Optimization.IsEdgeConcaveOn.exists_isMinOn_vertex`,
  `Optimization.IsEdgeConcaveOn.sInf_eq_inf'_vertex`.
- `Metric.hausdorffDist_Icc`, `Metric.hausdorffDist_Icc_of_subset`,
  `Optimization.isEdgeConcaveOn_bilinear_fin_two`, `Optimization.not_concaveOn_bilinear_fin_two`,
  `Optimization.not_isEdgeConcaveOn_sq_fin_two`, `Optimization.hausdorffDist_Icc_witness`.

## References

* Krishan Kumar, Ishan Bajaj, *A Cubic Underestimator for Deterministic Global Optimization*,
  arXiv:2610.33836 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Set
open scoped InnerProductSpace
namespace Optimization

/-! ### Axis-Aligned Euclidean Boxes -/

section ClosedBox
variable {n : ℕ}

/-- Axis-aligned closed Euclidean hyperbox `{x | ∀ i, x i ∈ Set.Icc (l i) (u i)}`. -/
def closedBox (l u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (l i) (u i)}

/-- Definitional unfolding of `Optimization.closedBox`. -/
theorem closedBox_def (l u : Fin n → ℝ) :
    closedBox l u = {x | ∀ i, x i ∈ Icc (l i) (u i)} := rfl

@[simp, grind =] theorem mem_closedBox_iff {l u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBox l u ↔ ∀ i, x i ∈ Icc (l i) (u i) := Iff.rfl

/-- Every `Optimization.closedBox` is convex. -/
theorem convex_closedBox (l u : Fin n → ℝ) : Convex ℝ (closedBox l u) := fun x hx y hy a b ha hb
    hab i ↦ by
  have hxi := hx i; have hyi := hy i
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ⟨by
    rw [show l i = a * l i + b * l i by linear_combination -l i * hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha) (mul_le_mul_of_nonneg_left hyi.1 hb), by
    rw [show u i = a * u i + b * u i by linear_combination -u i * hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)⟩

/-- Every `Optimization.closedBox` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_closedBox (l u : Fin n → ℝ) : IsClosed (closedBox l u) := by
  rw [show closedBox l u =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc (l i) (u i) by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Every `Optimization.closedBox` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_closedBox (l u : Fin n → ℝ) : Bornology.IsBounded (closedBox l u) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√(∑ i : Fin n, (max |l i| |u i|) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := hx i
  have hle : |x i| ≤ max |l i| |u i| := abs_le.mpr
    ⟨by linarith [hxi.1, neg_abs_le (l i), le_max_left |l i| |u i|],
     by linarith [hxi.2, le_abs_self (u i), le_max_right |l i| |u i|]⟩
  simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i)]) hle

/-- Every `Optimization.closedBox` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_closedBox (l u : Fin n → ℝ) : IsCompact (closedBox l u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedBox l u) (isBounded_closedBox l u)

/-- Nonemptiness characterization of `Optimization.closedBox`. -/
theorem nonempty_closedBox_iff {l u : Fin n → ℝ} : (closedBox l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- If `∀ i, l i ≤ u i`, then `Optimization.closedBox l u` is nonempty. -/
theorem nonempty_closedBox {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) : (closedBox l u).Nonempty :=
  nonempty_closedBox_iff.mpr hlu

/-- The coordinate midpoint belongs to `Optimization.closedBox l u` when `∀ i, l i ≤ u i`. -/
theorem midpoint_mem_closedBox {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    WithLp.toLp 2 (fun i ↦ (l i + u i) / 2) ∈ closedBox l u := fun i ↦
  ⟨by linarith [hlu i], by linarith [hlu i]⟩

/-- A non-degenerate `Optimization.closedBox` (`∀ i, l i < u i`) satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_closedBox {l u : Fin n → ℝ} (hlu : ∀ i, l i < u i) :
    UniqueDiffOn ℝ (closedBox l u) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (l i) (u i)
  have hmid : WithLp.toLp 2 (fun i ↦ (l i + u i) / 2) ∈ U := by
    simp only [U, mem_iInter, mem_preimage, mem_Ioo]
    exact fun i ↦ ⟨by linarith [hlu i], by linarith [hlu i]⟩
  exact uniqueDiffOn_convex (convex_closedBox l u) ⟨WithLp.toLp 2 (fun i ↦ (l i + u i) / 2),
    mem_interior.mpr ⟨U, fun x hx i ↦ Ioo_subset_Icc_self (by simpa [U] using mem_iInter.mp hx i),
      isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous,
      hmid⟩⟩

/-- Exact Euclidean diameter `‖WithLp.toLp 2 (u - l)‖` of `Optimization.closedBox l u`. -/
theorem diam_closedBox_eq {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    Metric.diam (closedBox l u) = ‖WithLp.toLp 2 (u - l)‖ := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg _) fun x hx y hy ↦ ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hxi := hx i; have hyi := hy i
    have hdiff : |x i - y i| ≤ u i - l i :=
      abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
    simpa [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply,
      abs_of_nonneg (sub_nonneg.mpr (hlu i))] using
      sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) hdiff
  · exact (show ‖WithLp.toLp 2 (u - l)‖ = dist (WithLp.toLp 2 u) (WithLp.toLp 2 l) by
      rw [dist_eq_norm]; rfl).trans_le (Metric.dist_le_diam_of_mem (isBounded_closedBox l u)
      (fun i ↦ ⟨hlu i, le_rfl⟩) (fun i ↦ ⟨le_rfl, hlu i⟩))

/-- Square-root coordinate formula for the Euclidean diameter of `closedBox l u`. -/
theorem diam_closedBox_eq_sqrt {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    Metric.diam (closedBox l u) = Real.sqrt (∑ i : Fin n, (u i - l i) ^ 2) := by
  rw [diam_closedBox_eq hlu, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs, sq_abs]

/-- Positivity of the diameter of a strict `Optimization.closedBox` in positive dimension. -/
theorem diam_closedBox_pos [NeZero n] {l u : Fin n → ℝ} (hlu : ∀ i, l i < u i) :
    0 < Metric.diam (closedBox l u) := by
  rw [diam_closedBox_eq_sqrt fun i ↦ (hlu i).le]
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨0, Finset.mem_univ 0, sq_pos_of_pos (sub_pos.mpr (hlu 0))⟩)

private lemma half_sqrt_eq_sqrt_quarter (S : ℝ) :
    Real.sqrt ((1 / 4 : ℝ) * S) = Real.sqrt S / 2 := by
  rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; ring

/-- Every point of `Optimization.closedBox l u` lies within `diam / 2` of the midpoint. -/
theorem norm_sub_midpoint_le_half_diam {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBox l u) :
    ‖y - WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)‖ ≤ Metric.diam (closedBox l u) / 2 := by
  rw [diam_closedBox_eq_sqrt hlu, EuclideanSpace.norm_eq, ← half_sqrt_eq_sqrt_quarter]
  refine Real.sqrt_le_sqrt (by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi := hy i
    have hle : |y i - (l i + u i) / 2| ≤ (u i - l i) / 2 :=
      abs_le.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    calc ‖(y - WithLp.toLp 2 (fun j ↦ (l j + u j) / 2)) i‖ ^ 2
        = |y i - (l i + u i) / 2| ^ 2 := by simp [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ((u i - l i) / 2) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (y i - (l i + u i) / 2)]) hle
      _ = (1 / 4 : ℝ) * (u i - l i) ^ 2 := by ring)

/-- Supremum distance from the midpoint across `Optimization.closedBox l u` equals `diam / 2`. -/
theorem sSup_norm_sub_midpoint_eq {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    sSup ((fun y ↦ ‖y - WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)‖) '' closedBox l u) =
      Metric.diam (closedBox l u) / 2 := by
  let mid := WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)
  have hne : ((fun y ↦ ‖y - mid‖) '' closedBox l u).Nonempty := (nonempty_closedBox hlu).image _
  have hbdd : BddAbove ((fun y ↦ ‖y - mid‖) '' closedBox l u) := ⟨Metric.diam (closedBox l u) / 2,
    fun _ ⟨_, hy, hr⟩ ↦ hr ▸ norm_sub_midpoint_le_half_diam hlu hy⟩
  refine le_antisymm (csSup_le hne fun _ ⟨_, hy, hr⟩ ↦
    hr ▸ norm_sub_midpoint_le_half_diam hlu hy) (le_csSup hbdd ⟨WithLp.toLp 2 u,
    fun i ↦ ⟨hlu i, le_rfl⟩, ?_⟩)
  dsimp only; rw [diam_closedBox_eq_sqrt hlu, EuclideanSpace.norm_eq,
    ← half_sqrt_eq_sqrt_quarter, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring

/-- Square-root formula for the supremum distance from the midpoint across `closedBox l u`. -/
theorem sSup_norm_sub_midpoint_eq_sqrt {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    sSup ((fun y ↦ ‖y - WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)‖) '' closedBox l u) =
      (1 / 2) * Real.sqrt (∑ i : Fin n, (u i - l i) ^ 2) := by
  rw [sSup_norm_sub_midpoint_eq hlu, diam_closedBox_eq_sqrt hlu]; ring

end ClosedBox

/-! ### Bundled Hyperboxes, Midpoints, and Vertices -/

section HyperboxSection
/-- Bundled axis-aligned nonempty closed hyperbox in `EuclideanSpace ℝ (Fin n)`. -/
@[ext] structure Hyperbox (n : ℕ) where
  /-- Coordinatewise lower bounds. -/
  lower : Fin n → ℝ
  /-- Coordinatewise upper bounds. -/
  upper : Fin n → ℝ
  /-- Coordinatewise lower-bound compatibility `lower i ≤ upper i`. -/
  lower_le : ∀ i, lower i ≤ upper i

namespace Hyperbox
variable {n : ℕ}
instance : SetLike (Hyperbox n) (EuclideanSpace ℝ (Fin n)) where
  coe B := closedBox B.lower B.upper
  coe_injective B₁ B₂ h := by
    have heq : closedBox B₁.lower B₁.upper = closedBox B₂.lower B₂.upper := h
    have hlow : B₁.lower = B₂.lower := funext fun i ↦ le_antisymm
      ((by rw [heq]; exact fun j ↦ ⟨le_rfl, B₂.lower_le j⟩ :
        WithLp.toLp 2 B₂.lower ∈ closedBox B₁.lower B₁.upper) i).1
      ((by rw [← heq]; exact fun j ↦ ⟨le_rfl, B₁.lower_le j⟩ :
        WithLp.toLp 2 B₁.lower ∈ closedBox B₂.lower B₂.upper) i).1
    have hup : B₁.upper = B₂.upper := funext fun i ↦ le_antisymm
      ((by rw [← heq]; exact fun j ↦ ⟨B₁.lower_le j, le_rfl⟩ :
        WithLp.toLp 2 B₁.upper ∈ closedBox B₂.lower B₂.upper) i).2
      ((by rw [heq]; exact fun j ↦ ⟨B₂.lower_le j, le_rfl⟩ :
        WithLp.toLp 2 B₂.upper ∈ closedBox B₁.lower B₁.upper) i).2
    ext i <;> [exact congrFun hlow i; exact congrFun hup i]

/-- Identification of `(B : Set (EuclideanSpace ℝ (Fin n)))` with `closedBox B.lower B.upper`. -/
theorem coe_eq_closedBox (B : Hyperbox n) :
    (B : Set (EuclideanSpace ℝ (Fin n))) = closedBox B.lower B.upper := rfl

@[simp, grind =]
theorem _root_.Optimization.mem_hyperbox_iff {B : Hyperbox n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ B ↔ ∀ i, x i ∈ Icc (B.lower i) (B.upper i) := Iff.rfl

/-- Strict positivity of every side length of a hyperbox. -/
def IsStrict (B : Hyperbox n) : Prop := ∀ i, B.lower i < B.upper i

/-- Definitional unfolding of `Hyperbox.IsStrict`. -/
theorem isStrict_def (B : Hyperbox n) : B.IsStrict = ∀ i, B.lower i < B.upper i := rfl

@[simp, grind =]
theorem isStrict_iff {B : Hyperbox n} : B.IsStrict ↔ ∀ i, B.lower i < B.upper i := Iff.rfl

/-- Coordinate midpoint `WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)` of a hyperbox. -/
noncomputable def midpoint (B : Hyperbox n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)

/-- Definitional unfolding of `Hyperbox.midpoint`. -/
theorem midpoint_def (B : Hyperbox n) :
    B.midpoint = WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2) := rfl

@[simp, grind =]
theorem midpoint_apply (B : Hyperbox n) (i : Fin n) :
    B.midpoint i = (B.lower i + B.upper i) / 2 := rfl

/-- The midpoint of a hyperbox belongs to the hyperbox. -/
theorem midpoint_mem (B : Hyperbox n) : B.midpoint ∈ B := midpoint_mem_closedBox B.lower_le

/-- Corner vertex of `B` indexed by `S : Finset (Fin n)`. -/
def vertex (B : Hyperbox n) (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then B.lower i else B.upper i)

/-- Definitional unfolding of `Hyperbox.vertex`. -/
theorem vertex_def (B : Hyperbox n) (S : Finset (Fin n)) :
    B.vertex S = WithLp.toLp 2 (fun i ↦ if i ∈ S then B.lower i else B.upper i) := rfl

@[simp, grind =]
theorem vertex_apply (B : Hyperbox n) (S : Finset (Fin n)) (i : Fin n) :
    B.vertex S i = if i ∈ S then B.lower i else B.upper i := rfl

/-- Every corner vertex belongs to the hyperbox. -/
theorem vertex_mem (B : Hyperbox n) (S : Finset (Fin n)) : B.vertex S ∈ B := fun i ↦ by
  rw [vertex_apply]; split_ifs <;> [exact ⟨le_rfl, B.lower_le i⟩; exact ⟨B.lower_le i, le_rfl⟩]

/-- Finite set of all corner vertices of a hyperbox. -/
noncomputable def vertexFinset (B : Hyperbox n) : Finset (EuclideanSpace ℝ (Fin n)) :=
  by classical exact Finset.univ.image B.vertex

/-- Definitional unfolding of `Hyperbox.vertexFinset`. -/
theorem vertexFinset_def (B : Hyperbox n) :
    B.vertexFinset = by classical exact Finset.univ.image B.vertex := rfl

/-- Every `B.vertex S` belongs to `B.vertexFinset`. -/
theorem vertex_mem_vertexFinset (B : Hyperbox n) (S : Finset (Fin n)) :
    B.vertex S ∈ B.vertexFinset := by
  classical
  rw [vertexFinset_def]
  exact Finset.mem_image_of_mem B.vertex (Finset.mem_univ S)

/-- Every hyperbox has a nonempty vertex finset. -/
theorem vertexFinset_nonempty (B : Hyperbox n) : B.vertexFinset.Nonempty :=
  ⟨B.vertex ∅, B.vertex_mem_vertexFinset ∅⟩

@[simp, grind =]
theorem mem_vertexFinset_iff {B : Hyperbox n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ B.vertexFinset ↔ ∀ i, v i = B.lower i ∨ v i = B.upper i := by
  classical
  constructor
  · intro hv i; rw [vertexFinset_def] at hv
    rcases Finset.mem_image.mp hv with ⟨S, _, rfl⟩
    rw [vertex_apply]; split_ifs <;> simp
  · intro hv; rw [vertexFinset_def]
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i ↦ v i = B.lower i), Finset.mem_univ _,
      ?_⟩
    ext i; rw [vertex_apply]; split_ifs with h
    · exact (Finset.mem_filter.mp h).2.symm
    · exact ((hv i).resolve_left fun heq ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)).symm

/-- Every vertex in `B.vertexFinset` belongs to `B`. -/
theorem vertexFinset_subset (B : Hyperbox n) :
    (B.vertexFinset : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := fun v hv i ↦ by
  rcases mem_vertexFinset_iff.mp (Finset.mem_coe.mp hv) i with h | h <;> rw [h]
  · exact ⟨le_rfl, B.lower_le i⟩
  · exact ⟨B.lower_le i, le_rfl⟩

/-- Set of all corner vertices of a hyperbox. -/
noncomputable def vertexSet (B : Hyperbox n) : Set (EuclideanSpace ℝ (Fin n)) :=
  (B.vertexFinset : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `Hyperbox.vertexSet`. -/
theorem vertexSet_def (B : Hyperbox n) :
    B.vertexSet = (B.vertexFinset : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Characterization of `Hyperbox.vertexSet` as `{v | ∀ i, v i = B.lower i ∨ v i = B.upper i}`. -/
theorem vertexSet_eq (B : Hyperbox n) :
    B.vertexSet = {v | ∀ i, v i = B.lower i ∨ v i = B.upper i} := by
  ext v; simp [vertexSet_def]

@[simp, grind =]
theorem mem_vertexSet_iff {B : Hyperbox n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ B.vertexSet ↔ ∀ i, v i = B.lower i ∨ v i = B.upper i := by
  rw [vertexSet_eq, Set.mem_ofPred_eq]

/-- A strict hyperbox in `EuclideanSpace ℝ (Fin n)` has exactly `2 ^ n` distinct vertices. -/
theorem card_vertexFinset_eq_two_pow (B : Hyperbox n) (hB : ∀ i, B.lower i < B.upper i) :
    B.vertexFinset.card = 2 ^ n := by
  classical
  have hinj : Function.Injective B.vertex := fun S T hST ↦ by
    ext i
    have hi : B.vertex S i = B.vertex T i := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hST
    simp only [vertex_apply] at hi
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT, ↓reduceIte] at hi
    · simp [hS, hT]
    · exact absurd hi (hB i).ne
    · exact absurd hi.symm (hB i).ne
    · simp [hS, hT]
  rw [vertexFinset_def, Finset.card_image_of_injective Finset.univ hinj]; simp

/-- Convexity of a hyperbox as a subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem convex (B : Hyperbox n) : Convex ℝ (B : Set (EuclideanSpace ℝ (Fin n))) :=
  convex_closedBox B.lower B.upper

/-- Closedness of a hyperbox as a subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed (B : Hyperbox n) : IsClosed (B : Set (EuclideanSpace ℝ (Fin n))) :=
  isClosed_closedBox B.lower B.upper

/-- Boundedness of a hyperbox as a subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded (B : Hyperbox n) : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) :=
  isBounded_closedBox B.lower B.upper

/-- Compactness of a hyperbox as a subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact (B : Hyperbox n) : IsCompact (B : Set (EuclideanSpace ℝ (Fin n))) :=
  isCompact_closedBox B.lower B.upper

/-- Nonemptiness of a hyperbox as a subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem nonempty (B : Hyperbox n) : (B : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  nonempty_closedBox B.lower_le

/-- `UniqueDiffOn ℝ` regularity of a strict hyperbox. -/
theorem uniqueDiffOn {B : Hyperbox n} (hB : B.IsStrict) :
    UniqueDiffOn ℝ (B : Set (EuclideanSpace ℝ (Fin n))) := uniqueDiffOn_closedBox hB

/-- Euclidean diameter formula for a hyperbox. -/
theorem diam_eq (B : Hyperbox n) :
    Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) = ‖WithLp.toLp 2 (B.upper - B.lower)‖ :=
  diam_closedBox_eq B.lower_le

/-- Square-root coordinate sum formula for the Euclidean diameter of a hyperbox. -/
theorem diam_eq_sqrt (B : Hyperbox n) :
    Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) =
      Real.sqrt (∑ i : Fin n, (B.upper i - B.lower i) ^ 2) := diam_closedBox_eq_sqrt B.lower_le

/-- Positivity of the diameter of a strict hyperbox in positive dimension. -/
theorem diam_pos [NeZero n] {B : Hyperbox n} (hB : B.IsStrict) :
    0 < Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) := diam_closedBox_pos hB

end Hyperbox
end HyperboxSection

/-! ### Longest-Edge Bisection -/

section Bisection
namespace Hyperbox
variable {n : ℕ}

/-- Coordinate index maximizing the side length `B.upper i - B.lower i`. -/
noncomputable def longestEdge [NeZero n] (B : Hyperbox n) : Fin n :=
  Classical.choose
    (Finset.univ.exists_max_image (fun i ↦ B.upper i - B.lower i) Finset.univ_nonempty)

/-- Maximality of `B.longestEdge` among all coordinate widths of `B`. -/
theorem le_longestEdge_width [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.upper i - B.lower i ≤ B.upper B.longestEdge - B.lower B.longestEdge :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image (fun j ↦ B.upper j - B.lower j) Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

/-- Left half obtained by bisecting `B` at the midpoint of `B.longestEdge`. -/
noncomputable def bisectLeft [NeZero n] (B : Hyperbox n) : Hyperbox n where
  lower := B.lower
  upper := by
    classical
    exact Function.update B.upper B.longestEdge
      ((B.lower B.longestEdge + B.upper B.longestEdge) / 2)
  lower_le i := by
    classical
    by_cases hi : i = B.longestEdge
    · rw [hi, Function.update_self]; linarith [B.lower_le B.longestEdge]
    · rw [Function.update_of_ne hi]; exact B.lower_le i

/-- Right half obtained by bisecting `B` at the midpoint of `B.longestEdge`. -/
noncomputable def bisectRight [NeZero n] (B : Hyperbox n) : Hyperbox n where
  lower := by
    classical
    exact Function.update B.lower B.longestEdge
      ((B.lower B.longestEdge + B.upper B.longestEdge) / 2)
  upper := B.upper
  lower_le i := by
    classical
    by_cases hi : i = B.longestEdge
    · rw [hi, Function.update_self]; linarith [B.lower_le B.longestEdge]
    · rw [Function.update_of_ne hi]; exact B.lower_le i

@[simp, grind =] theorem bisectLeft_lower_apply [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectLeft.lower i = B.lower i := rfl

@[simp, grind =] theorem bisectLeft_upper_apply [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectLeft.upper i =
      if i = B.longestEdge then (B.lower B.longestEdge + B.upper B.longestEdge) / 2
      else B.upper i := by
  classical
  change Function.update B.upper B.longestEdge _ i = _
  by_cases hi : i = B.longestEdge <;> simp [hi]

@[simp, grind =] theorem bisectRight_lower_apply [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectRight.lower i =
      if i = B.longestEdge then (B.lower B.longestEdge + B.upper B.longestEdge) / 2
      else B.lower i := by
  classical
  change Function.update B.lower B.longestEdge _ i = _
  by_cases hi : i = B.longestEdge <;> simp [hi]

@[simp, grind =] theorem bisectRight_upper_apply [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectRight.upper i = B.upper i := rfl

/-- Inclusion of `B.bisectLeft` inside `B`. -/
theorem bisectLeft_subset [NeZero n] (B : Hyperbox n) :
    (B.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := fun _ hx i ↦ by
  have hxi := hx i; simp only [bisectLeft_lower_apply, bisectLeft_upper_apply] at hxi
  split_ifs at hxi with hi
  · rw [hi] at hxi ⊢; exact ⟨hxi.1, hxi.2.trans (by linarith [B.lower_le B.longestEdge])⟩
  · exact hxi

/-- Inclusion of `B.bisectRight` inside `B`. -/
theorem bisectRight_subset [NeZero n] (B : Hyperbox n) :
    (B.bisectRight : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := fun _ hx i ↦ by
  have hxi := hx i; simp only [bisectRight_lower_apply, bisectRight_upper_apply] at hxi
  split_ifs at hxi with hi
  · rw [hi] at hxi ⊢; exact ⟨(by linarith [B.lower_le B.longestEdge] :
      B.lower B.longestEdge ≤ _).trans hxi.1, hxi.2⟩
  · exact hxi

/-- Longest-edge bisection partitions `B` into two closed sub-boxes whose union is `B`. -/
theorem bisect_union_eq [NeZero n] (B : Hyperbox n) :
    (B.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ∪ B.bisectRight = B := by
  refine Subset.antisymm (union_subset B.bisectLeft_subset B.bisectRight_subset) fun x hx ↦ ?_
  have hxk := hx B.longestEdge
  rcases le_total (x B.longestEdge) ((B.lower B.longestEdge + B.upper B.longestEdge) / 2) with
      hle | hge
  · left; intro i; simp only [bisectLeft_lower_apply, bisectLeft_upper_apply]
    split_ifs with hi
    · rw [hi]; exact ⟨hxk.1, hle⟩
    · exact hx i
  · right; intro i; simp only [bisectRight_lower_apply, bisectRight_upper_apply]
    split_ifs with hi
    · rw [hi]; exact ⟨hge, hxk.2⟩
    · exact hx i

/-- Strictness is preserved by `Hyperbox.bisectLeft`. -/
theorem IsStrict.bisectLeft [NeZero n] {B : Hyperbox n} (hB : B.IsStrict) :
    B.bisectLeft.IsStrict := fun i ↦ by
  simp only [bisectLeft_lower_apply, bisectLeft_upper_apply]
  split_ifs with hi
  · rw [hi]; linarith [hB B.longestEdge]
  · exact hB i

/-- Strictness is preserved by `Hyperbox.bisectRight`. -/
theorem IsStrict.bisectRight [NeZero n] {B : Hyperbox n} (hB : B.IsStrict) :
    B.bisectRight.IsStrict := fun i ↦ by
  simp only [bisectRight_lower_apply, bisectRight_upper_apply]
  split_ifs with hi
  · rw [hi]; linarith [hB B.longestEdge]
  · exact hB i

private lemma diam_bisection_sq_le_aux [NeZero n] (B B' : Hyperbox n)
    (hwidth : ∀ i, B'.upper i - B'.lower i =
      if i = B.longestEdge then (B.upper B.longestEdge - B.lower B.longestEdge) / 2
      else B.upper i - B.lower i) :
    Metric.diam (B' : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      (1 - 3 / (4 * (n : ℝ))) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  classical
  let k := B.longestEdge; let w : Fin n → ℝ := fun i ↦ B.upper i - B.lower i
  have hdiamB : Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) ^ 2 = ∑ i : Fin n, w i ^ 2 := by
    rw [B.diam_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdiamB' : Metric.diam (B' : Set (EuclideanSpace ℝ (Fin n))) ^ 2 =
      (∑ i : Fin n, w i ^ 2) - (3 / 4 : ℝ) * w k ^ 2 := by
    rw [B'.diam_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsplit : ∑ i : Fin n, (B'.upper i - B'.lower i) ^ 2 =
        (w k / 2) ^ 2 + ∑ i ∈ Finset.univ.erase k, w i ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp [hwidth k, k, w]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hwidth i, (Finset.mem_erase.mp hi).1, k, w]
    have hfull : ∑ i : Fin n, w i ^ 2 = w k ^ 2 + ∑ i ∈ Finset.univ.erase k, w i ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ w i ^ 2) (Finset.mem_univ k)).symm
    linarith
  have hsum_le : ∑ i : Fin n, w i ^ 2 ≤ (n : ℝ) * w k ^ 2 := by
    calc ∑ i : Fin n, w i ^ 2 ≤ ∑ _i : Fin n, w k ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [sub_nonneg.mpr (B.lower_le i), B.le_longestEdge_width i])
            (B.le_longestEdge_width i)
      _ = (n : ℝ) * w k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiv : (3 / (4 * (n : ℝ))) * (∑ i : Fin n, w i ^ 2) ≤ (3 / 4 : ℝ) * w k ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  rw [hdiamB', hdiamB]; linarith

/-- Longest-edge bisection contracts squared Euclidean diameter of `B.bisectLeft`. -/
theorem diam_bisectLeft_sq_le [NeZero n] (B : Hyperbox n) :
    Metric.diam (B.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      (1 - 3 / (4 * (n : ℝ))) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  refine diam_bisection_sq_le_aux B B.bisectLeft fun i ↦ ?_
  simp only [bisectLeft_upper_apply, bisectLeft_lower_apply]
  split_ifs with hi <;> [rw [hi]; rfl]; ring

/-- Longest-edge bisection contracts squared Euclidean diameter of `B.bisectRight`. -/
theorem diam_bisectRight_sq_le [NeZero n] (B : Hyperbox n) :
    Metric.diam (B.bisectRight : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      (1 - 3 / (4 * (n : ℝ))) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
  refine diam_bisection_sq_le_aux B B.bisectRight fun i ↦ ?_
  simp only [bisectRight_upper_apply, bisectRight_lower_apply]
  split_ifs with hi <;> [rw [hi]; rfl]; ring

end Hyperbox
end Bisection

/-! ### Edge-Concavity and Tardella's Vertex-Minimum Theorem -/

section EdgeConcave
variable {n : ℕ}

/-- A function `g : EuclideanSpace ℝ (Fin n) → ℝ` is *edge-concave* on `closedBox l u` if every
coordinate-aligned slice through `y ∈ closedBox l u` is concave on `[l i, u i]`. -/
def IsEdgeConcaveOn (l u : Fin n → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ y ∈ closedBox l u, ∀ i : Fin n,
    ConcaveOn ℝ (Icc (l i) (u i)) (fun t ↦ g (WithLp.toLp 2 (Function.update y.ofLp i t)))

@[simp, grind =]
theorem isEdgeConcaveOn_iff {l u : Fin n → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEdgeConcaveOn l u g ↔
      ∀ y ∈ closedBox l u, ∀ i : Fin n,
        ConcaveOn ℝ (Icc (l i) (u i))
          (fun t ↦ g (WithLp.toLp 2 (Function.update y.ofLp i t))) := Iff.rfl

private lemma toLp_update_eq_add_smul_single (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    WithLp.toLp 2 (Function.update y.ofLp i t) =
      y + (t - y i) • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma toLp_update_combo (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {s t a b : ℝ}
    (hab : a + b = 1) :
    WithLp.toLp 2 (Function.update y.ofLp i (a * s + b * t)) =
      a • WithLp.toLp 2 (Function.update y.ofLp i s) +
        b • WithLp.toLp 2 (Function.update y.ofLp i t) := by
  classical
  ext j
  by_cases hj : j = i
  · subst hj; simp [smul_eq_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Function.update_of_ne hj]
    linear_combination -y j * hab

private lemma mem_closedBox_update {l u : Fin n → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBox l u) {i : Fin n} {r : ℝ} (hr : r ∈ Icc (l i) (u i)) :
    WithLp.toLp 2 (Function.update y.ofLp i r) ∈ closedBox l u := by
  classical
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hr
  · simpa [hj] using hy j

private lemma line_domain_eq_Icc {l u : Fin n → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBox l u) (i : Fin n) :
    {t : ℝ | y + t • EuclideanSpace.single i (1 : ℝ) ∈ closedBox l u} =
      Icc (l i - y i) (u i - y i) := by
  ext t
  simp only [Set.mem_ofPred_eq, mem_closedBox_iff, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, mem_Icc]
  refine ⟨fun h ↦ by have hi := h i; simp only [↓reduceIte, mul_one] at hi; exact
    ⟨by linarith, by linarith⟩, fun ht j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte, mul_one]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [hj, ↓reduceIte, mul_zero, add_zero]; exact hy j

/-- Equivalence between `Optimization.IsEdgeConcaveOn` and concavity along every coordinate ray
`t ↦ g (y + t • EuclideanSpace.single i 1)` restricted to the box. -/
theorem isEdgeConcaveOn_iff_line {l u : Fin n → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEdgeConcaveOn l u g ↔
      ∀ y ∈ closedBox l u, ∀ i : Fin n,
        ConcaveOn ℝ {t : ℝ | y + t • EuclideanSpace.single i (1 : ℝ) ∈ closedBox l u}
          (fun t ↦ g (y + t • EuclideanSpace.single i (1 : ℝ))) := by
  refine ⟨fun hg y hy i ↦ ?_, fun hline y hy i ↦ ?_⟩
  · rw [line_domain_eq_Icc hy i]; refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hs' : y i + s ∈ Icc (l i) (u i) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : y i + t ∈ Icc (l i) (u i) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmid : a * (y i + s) + b * (y i + t) = y i + (a * s + b * t) := by
      linear_combination y i * hab
    have hrew : ∀ r : ℝ, WithLp.toLp 2 (Function.update y.ofLp i (y i + r)) =
        y + r • EuclideanSpace.single i (1 : ℝ) := fun r ↦ by
      rw [toLp_update_eq_add_smul_single]; simp
    simpa only [smul_eq_mul, hmid, hrew] using (hg y hy i).2 hs' ht' ha hb hab
  · refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hconc := hline y hy i; rw [line_domain_eq_Icc hy i] at hconc
    have hs' : s - y i ∈ Icc (l i - y i) (u i - y i) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t - y i ∈ Icc (l i - y i) (u i - y i) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmid : a * (s - y i) + b * (t - y i) = (a * s + b * t) - y i := by
      linear_combination -y i * hab
    simpa only [smul_eq_mul, hmid, ← toLp_update_eq_add_smul_single] using
      hconc.2 hs' ht' ha hb hab

/-- Constant functions are edge-concave on every box. -/
theorem isEdgeConcaveOn_const (l u : Fin n → ℝ) (c : ℝ) : IsEdgeConcaveOn l u (fun _ ↦ c) :=
  fun _ _ _ ↦ concaveOn_const c (convex_Icc _ _)

/-- Affine functionals `y ↦ c + ⟪a, y⟫_ℝ` are edge-concave on every box. -/
theorem isEdgeConcaveOn_affine (l u : Fin n → ℝ) (c : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    IsEdgeConcaveOn l u (fun y ↦ c + ⟪a, y⟫_ℝ) := fun y _ i ↦
  ⟨convex_Icc _ _, fun s _ t _ α β _ _ hαβ ↦ by
    have hlin : c + ⟪a, WithLp.toLp 2 (Function.update y.ofLp i (α * s + β * t))⟫_ℝ =
        α * (c + ⟪a, WithLp.toLp 2 (Function.update y.ofLp i s)⟫_ℝ) +
          β * (c + ⟪a, WithLp.toLp 2 (Function.update y.ofLp i t)⟫_ℝ) := by
      rw [toLp_update_combo y i hαβ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination -c * hαβ
    simpa [smul_eq_mul] using hlin.ge⟩

/-- Sums of edge-concave functions on the same box are edge-concave. -/
theorem IsEdgeConcaveOn.add {l u : Fin n → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsEdgeConcaveOn l u g₁) (h₂ : IsEdgeConcaveOn l u g₂) :
    IsEdgeConcaveOn l u (fun y ↦ g₁ y + g₂ y) := fun y hy i ↦ (h₁ y hy i).add (h₂ y hy i)

/-- Nonnegative scalar multiples of edge-concave functions are edge-concave. -/
theorem IsEdgeConcaveOn.smul_nonneg {l u : Fin n → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsEdgeConcaveOn l u g) {c : ℝ} (hc : 0 ≤ c) :
    IsEdgeConcaveOn l u (fun y ↦ c * g y) := fun y hy i ↦ (hg y hy i).smul hc

/-- Every concave function on `Optimization.closedBox l u` is edge-concave on `closedBox l u`. -/
theorem _root_.ConcaveOn.isEdgeConcaveOn {l u : Fin n → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConcaveOn ℝ (closedBox l u) g) : IsEdgeConcaveOn l u g := fun y hy i ↦
  ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab ↦ by
    simpa only [smul_eq_mul, toLp_update_combo y i hab] using
      hg.2 (mem_closedBox_update hy hs) (mem_closedBox_update hy ht) ha hb hab⟩

/-- The negative cubic distance `y ↦ -‖y - x‖ ^ 3` is edge-concave on every box. -/
theorem isEdgeConcaveOn_neg_norm_cube (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEdgeConcaveOn l u (fun y ↦ -‖y - x‖ ^ 3) := by
  have hconv : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖ ^ 3) :=
    ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have hnorm : ‖a • y₁ + b • y₂ - x‖ ≤ a * ‖y₁ - x‖ + b * ‖y₂ - x‖ := by
        rw [show a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) by
          rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      simpa [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 3).trans (by
        simpa [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 3).2
          (mem_Ici.mpr (norm_nonneg (y₁ - x))) (mem_Ici.mpr (norm_nonneg (y₂ - x))) ha hb hab)⟩
  exact (hconv.neg.subset (subset_univ _) (convex_closedBox l u)).isEdgeConcaveOn

private lemma exists_coord_vertex_le {l u : Fin n → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsEdgeConcaveOn l u g) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBox l u)
    (i : Fin n) :
    ∃ y' ∈ closedBox l u, (y' i = l i ∨ y' i = u i) ∧ (∀ j ≠ i, y' j = y j) ∧ g y' ≤ g y := by
  classical
  have hyi := hy i
  by_cases heq : l i = u i
  · exact ⟨y, hy, Or.inl (le_antisymm (by rw [heq]; exact hyi.2) hyi.1), fun _ _ ↦ rfl, le_rfl⟩
  · have hlt : l i < u i := lt_of_le_of_ne (hyi.1.trans hyi.2) heq
    have hdiff : 0 < u i - l i := sub_pos.mpr hlt
    let a : ℝ := (u i - y i) / (u i - l i); let b : ℝ := (y i - l i) / (u i - l i)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyi.2) hdiff.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hyi.1) hdiff.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hdiff.ne']; ring
    have hcomb : a * l i + b * u i = y i := by simp only [a, b]; field_simp [hdiff.ne']; ring
    let φ : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 (Function.update y.ofLp i t))
    have hconc := (hg y hy i).2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ha hb hab
    have hmid : φ (a * l i + b * u i) = g y := by
      simp only [φ, hcomb]; congr 1; ext j
      by_cases hj : j = i; · subst hj; simp
      · simp [hj]
    change a * φ (l i) + b * φ (u i) ≤ φ (a * l i + b * u i) at hconc; rw [hmid] at hconc
    rcases le_total (φ (l i)) (φ (u i)) with hlu | hul
    · exact ⟨_, mem_closedBox_update hy ⟨le_rfl, hlt.le⟩, Or.inl (by simp),
        fun j hj ↦ by simp [hj], (show φ (l i) ≤ a * φ (l i) + b * φ (u i) by
          conv_lhs => rw [← one_mul (φ (l i)), ← hab, add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hlu hb) _).trans hconc⟩
    · exact ⟨_, mem_closedBox_update hy ⟨hlt.le, le_rfl⟩, Or.inr (by simp),
        fun j hj ↦ by simp [hj], (show φ (u i) ≤ a * φ (l i) + b * φ (u i) by
          conv_lhs => rw [← one_mul (φ (u i)), ← hab, add_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hul ha) _).trans hconc⟩

/-- **Tardella's vertex-minimum theorem** (coordinate form): an edge-concave function on
`Optimization.closedBox l u` attains a value at a box vertex no larger than at `y`. -/
theorem IsEdgeConcaveOn.exists_vertex_le {l u : Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsEdgeConcaveOn l u g) (hlu : ∀ i, l i ≤ u i)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBox l u) :
    ∃ v ∈ closedBox l u, (∀ i, v i = l i ∨ v i = u i) ∧ g v ≤ g y := by
  have hprefix : ∀ k : ℕ, k ≤ n →
      ∃ v ∈ closedBox l u, (∀ j : Fin n, j.val < k → (v j = l j ∨ v j = u j)) ∧ g v ≤ g y := by
    intro k hk; induction k with
    | zero => exact ⟨y, hy, fun j hj ↦ absurd hj (Nat.not_lt_zero _), le_rfl⟩
    | succ k ih =>
      obtain ⟨w, hw_mem, hw_pref, hw_le⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨v, hv_mem, hv_idx, hv_other, hv_le⟩ := exists_coord_vertex_le hg hw_mem ⟨k, hk⟩
      refine ⟨v, hv_mem, fun j hj ↦ ?_, hv_le.trans hw_le⟩
      by_cases hji : j = ⟨k, hk⟩
      · subst hji; exact hv_idx
      · rw [hv_other j hji]
        exact hw_pref j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq ↦ hji (Fin.ext heq))
  have _ := hlu
  obtain ⟨v, hv_mem, hv_vert, hv_le⟩ := hprefix n le_rfl
  exact ⟨v, hv_mem, fun i ↦ hv_vert i i.isLt, hv_le⟩

/-- **Tardella's vertex-minimum theorem** (bundled hyperbox form): for any `y ∈ B`, some vertex in
`B.vertexFinset` has objective value at most `g y`. -/
theorem Hyperbox.exists_vertex_le (B : Hyperbox n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsEdgeConcaveOn B.lower B.upper g) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ B) :
    ∃ v ∈ B.vertexFinset, g v ≤ g y := by
  obtain ⟨v, _, hv_vert, hv_le⟩ := hg.exists_vertex_le B.lower_le hy
  exact ⟨v, Hyperbox.mem_vertexFinset_iff.mpr hv_vert, hv_le⟩

/-- **Tardella's global vertex-minimum theorem**: every edge-concave function on a hyperbox `B`
attains its global minimum on `B` at a vertex in `B.vertexFinset` (without continuity). -/
theorem IsEdgeConcaveOn.exists_isMinOn_vertex {B : Hyperbox n}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsEdgeConcaveOn B.lower B.upper g) :
    ∃ v ∈ B.vertexFinset, IsMinOn g (B : Set (EuclideanSpace ℝ (Fin n))) v := by
  obtain ⟨v, hv, hv_min⟩ := Finset.exists_min_image B.vertexFinset g B.vertexFinset_nonempty
  exact ⟨v, hv, fun y hy ↦ by
    obtain ⟨w, hw, hw_le⟩ := B.exists_vertex_le hg hy; exact (hv_min w hw).trans hw_le⟩

/-- The infimum of an edge-concave function over a hyperbox `B` equals the finite minimum over its
corner vertices `B.vertexFinset`. -/
theorem IsEdgeConcaveOn.sInf_eq_inf'_vertex {B : Hyperbox n}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsEdgeConcaveOn B.lower B.upper g) :
    sInf (g '' (B : Set (EuclideanSpace ℝ (Fin n)))) =
      B.vertexFinset.inf' B.vertexFinset_nonempty g := by
  obtain ⟨v, hv, hv_min⟩ := hg.exists_isMinOn_vertex
  have hleast : IsLeast (g '' (B : Set (EuclideanSpace ℝ (Fin n)))) (g v) :=
    ⟨Set.mem_image_of_mem g (B.vertexFinset_subset hv), by rintro r ⟨y, hy, rfl⟩; exact hv_min hy⟩
  have hinf_eq : B.vertexFinset.inf' B.vertexFinset_nonempty g = g v := le_antisymm
    (Finset.inf'_le g hv) (Finset.le_inf' _ _ fun w hw ↦ hv_min (B.vertexFinset_subset hw))
  rw [hleast.csInf_eq, hinf_eq]
end EdgeConcave
end Optimization

/-! ### Compact Interval Hausdorff Distance -/

namespace Metric
private lemma le_hausdorffDist_Icc_left {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hfin : hausdorffEDist (Icc a₁ a₂) (Icc b₁ b₂) ≠ ⊤) :
    |a₁ - b₁| ≤ hausdorffDist (Icc a₁ a₂) (Icc b₁ b₂) := by
  rcases le_total a₁ b₁ with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact ((le_infDist ⟨b₁, left_mem_Icc.mpr hb⟩).mpr fun y hy ↦ by
      rw [Real.dist_eq]; linarith [hy.1, neg_le_abs (a₁ - y)]).trans
      (infDist_le_hausdorffDist_of_mem (left_mem_Icc.mpr ha) hfin)
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), hausdorffDist_comm]; rw [hausdorffEDist_comm] at hfin
    exact ((le_infDist ⟨a₁, left_mem_Icc.mpr ha⟩).mpr fun x hx ↦ by
      rw [Real.dist_eq]; linarith [hx.1, neg_le_abs (b₁ - x)]).trans
      (infDist_le_hausdorffDist_of_mem (left_mem_Icc.mpr hb) hfin)

private lemma le_hausdorffDist_Icc_right {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hfin : hausdorffEDist (Icc a₁ a₂) (Icc b₁ b₂) ≠ ⊤) :
    |a₂ - b₂| ≤ hausdorffDist (Icc a₁ a₂) (Icc b₁ b₂) := by
  rcases le_total a₂ b₂ with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, hausdorffDist_comm]
    rw [hausdorffEDist_comm] at hfin
    exact ((le_infDist ⟨a₂, right_mem_Icc.mpr ha⟩).mpr fun x hx ↦ by
      rw [Real.dist_eq]; linarith [hx.2, le_abs_self (b₂ - x)]).trans
      (infDist_le_hausdorffDist_of_mem (right_mem_Icc.mpr hb) hfin)
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact ((le_infDist ⟨b₂, right_mem_Icc.mpr hb⟩).mpr fun y hy ↦ by
      rw [Real.dist_eq]; linarith [hy.2, le_abs_self (a₂ - y)]).trans
      (infDist_le_hausdorffDist_of_mem (right_mem_Icc.mpr ha) hfin)

private lemma exists_mem_Icc_dist_le {a₁ a₂ b₁ b₂ x : ℝ} (hx : x ∈ Icc a₁ a₂) (hb : b₁ ≤ b₂) :
    ∃ y ∈ Icc b₁ b₂, dist x y ≤ max |a₁ - b₁| |a₂ - b₂| := by
  rcases lt_or_ge x b₁ with hxb1 | hb1x
  · refine ⟨b₁, left_mem_Icc.mpr hb, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb1), neg_sub]
    exact (show b₁ - x ≤ |a₁ - b₁| by linarith [hx.1, neg_le_abs (a₁ - b₁)]).trans (le_max_left _ _)
  · rcases le_or_gt x b₂ with hxb2 | hb2x
    · exact ⟨x, ⟨hb1x, hxb2⟩, by rw [dist_self]; exact le_max_of_le_left (abs_nonneg _)⟩
    · refine ⟨b₂, right_mem_Icc.mpr hb, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb2x)]
      exact (show x - b₂ ≤ |a₂ - b₂| by linarith [hx.2, le_abs_self (a₂ - b₂)]).trans
        (le_max_right _ _)

/-- Exact Hausdorff distance between two nonempty compact real intervals `[a₁, a₂]` and
`[b₁, b₂]`. -/
theorem hausdorffDist_Icc {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    hausdorffDist (Icc a₁ a₂) (Icc b₁ b₂) = max |a₁ - b₁| |a₂ - b₂| := by
  have hfin : hausdorffEDist (Icc a₁ a₂) (Icc b₁ b₂) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a₁, left_mem_Icc.mpr ha⟩
      ⟨b₁, left_mem_Icc.mpr hb⟩ (isBounded_Icc a₁ a₂) (isBounded_Icc b₁ b₂)
  refine le_antisymm ?_ (max_le (le_hausdorffDist_Icc_left ha hb hfin)
    (le_hausdorffDist_Icc_right ha hb hfin))
  refine hausdorffDist_le_of_mem_dist (le_max_of_le_left (abs_nonneg _))
    (fun x hx ↦ exists_mem_Icc_dist_le hx hb) fun x hx ↦ ?_
  simpa [max_comm, abs_sub_comm] using
    exists_mem_Icc_dist_le (a₁ := b₁) (a₂ := b₂) (b₁ := a₁) (b₂ := a₂) hx ha

/-- Exact Hausdorff distance between nested nonempty compact real intervals
`[a₁, a₂] ⊆ [b₁, b₂]`. -/
theorem hausdorffDist_Icc_of_subset {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hba : b₁ ≤ a₁)
    (hab : a₂ ≤ b₂) : hausdorffDist (Icc a₁ a₂) (Icc b₁ b₂) = max (a₁ - b₁) (b₂ - a₂) := by
  rw [hausdorffDist_Icc ha (hba.trans (ha.trans hab)),
    abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
end Metric

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Optimization
section Witnesses
private lemma mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ closedBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) ↔
      (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp [Fin.forall_fin_two]

/-- Positive witness: `(x ↦ x 0 * x 1)` is edge-concave on `[-1, 1]^2` and attains its global
minimum `-1` at a vertex. -/
theorem isEdgeConcaveOn_bilinear_fin_two :
    IsEdgeConcaveOn (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun x ↦ x 0 * x 1) ∧
      ∃ v ∈ closedBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)),
        (∀ i, v i = -1 ∨ v i = 1) ∧ IsMinOn (fun x ↦ x 0 * x 1)
          (closedBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) v ∧
          v 0 * v 1 = -1 := by
  refine ⟨fun y _ i ↦ ⟨convex_Icc _ _, fun s _ t _ a b _ _ _ ↦ ?_⟩,
    WithLp.toLp 2 ![(-1 : ℝ), 1], (mem_unitSquare_iff _).mpr (by norm_num),
    fun i ↦ by fin_cases i <;> simp, fun x hx ↦ ?_, by norm_num⟩
  · fin_cases i
    · simp [Function.update_self, smul_eq_mul,
        show (a * s + b * t) * y 1 = a * (s * y 1) + b * (t * y 1) by ring]
    · simp [Function.update_self, smul_eq_mul,
        show y 0 * (a * s + b * t) = a * (y 0 * s) + b * (y 0 * t) by ring]
  · rw [mem_unitSquare_iff] at hx; change (-1 : ℝ) * 1 ≤ x 0 * x 1
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

/-- Edge-concavity is strictly weaker than global concavity: `(x ↦ x 0 * x 1)` is not concave on
`[-1, 1]^2`. -/
theorem not_concaveOn_bilinear_fin_two :
    ¬ ConcaveOn ℝ (closedBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
      (fun x ↦ x 0 * x 1) := by
  intro hconc
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hineq := hconc.2 ((mem_unitSquare_iff x).mpr (by norm_num [x]))
    ((mem_unitSquare_iff y).mpr (by norm_num [y])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid :
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 * ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 = 0 := by
    simp [x, y, PiLp.add_apply, PiLp.smul_apply]
  have hval : (1 / 2 : ℝ) • (x 0 * x 1) + (1 / 2 : ℝ) • (y 0 * y 1) = 1 := by
    simp [x, y]; norm_num
  linarith

/-- Negative witness: `(x ↦ (x 0) ^ 2)` is not edge-concave on `[-1, 1]^2`. -/
theorem not_isEdgeConcaveOn_sq_fin_two :
    ¬ IsEdgeConcaveOn (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun x ↦ (x 0) ^ 2) := by
  intro h
  have hconc := (h 0 ((mem_unitSquare_iff _).mpr (by norm_num)) 0).2
    (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [Function.update_self, smul_eq_mul] at hconc; norm_num at hconc

/-- Explicit witness for compact interval Hausdorff distance:
`Metric.hausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (-1) 3) = 2`. -/
theorem hausdorffDist_Icc_witness :
    Metric.hausdorffDist (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 3) = 2 := by
  rw [Metric.hausdorffDist_Icc_of_subset (by norm_num) (by norm_num) (by norm_num)]; norm_num
end Witnesses

end Optimization
