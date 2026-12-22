/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.SteinerPoint

/-!
# Signed Inscribed Radius and Finite Polytope Hull Bodies

This module develops two reusable convex-geometric tools on `ConvexBody` under standard Lean
axioms, extending `ConvexBody.inscribedRadiusAt` (`PaperLib.Geometry.Convex.SteinerPoint`)
and adding a finite-polytope convex hull constructor:

- **Signed inscribed-radius characterizations** (`ConvexBody.inscribedRadiusAt`): monotonicity
  (`ConvexBody.inscribedRadiusAt_mono`), interior positivity
  (`ConvexBody.inscribedRadiusAt_pos_iff_mem_interior`), nonnegativity on `K`
  (`ConvexBody.inscribedRadiusAt_nonneg_iff_mem`), and exact exterior distance
  `-Metric.infDist p (K : Set E)` (`ConvexBody.inscribedRadiusAt_eq_neg_infDist_of_notMem`,
  `ConvexBody.inscribedRadiusAt_lt_zero_iff_notMem`).
- **Finite polytope hull bodies** (`ConvexBody.finRangeHullBody`): the convex hull of a nonempty
  finite family `v : ι → V` in a real topological vector space, with carrier, membership,
  inclusion, and finite-maximum inner support formula
  (`ConvexBody.innerSupportFun_finRangeHullBody`, `ConvexBody.finRangeHullBody_le_iff`).
- **Concrete two-dimensional Euclidean witnesses**: a shifted unit disk and a right triangle in
  `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

- `ConvexBody.finRangeHullBody`: convex body generated as the convex hull of a nonempty finite
  indexed family of points.
- `ConvexBody.shiftedUnitDiskEuclideanFinTwo`: closed unit disk centered at `(2, 0)` in
  `EuclideanSpace ℝ (Fin 2)`.
- `ConvexBody.triangleEuclideanFinTwo`: standard right triangle in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `ConvexBody.inscribedRadiusAt_mono`: monotonicity of `ConvexBody.inscribedRadiusAt` under body
  inclusion.
- `ConvexBody.inscribedRadiusAt_eq_neg_infDist_of_notMem`: outside `K`, `K.inscribedRadiusAt p`
  equals `-Metric.infDist p (K : Set E)`.
- `ConvexBody.inscribedRadiusAt_lt_zero_iff_notMem`,
  `ConvexBody.inscribedRadiusAt_nonneg_iff_mem`,
  `ConvexBody.inscribedRadiusAt_pos_iff_mem_interior`: complete sign characterizations of
  `ConvexBody.inscribedRadiusAt`.
- `ConvexBody.finRangeHullBody_le_iff`,
  `ConvexBody.finRangeHullBody_le_finRangeHullBody_of_subset`,
  `ConvexBody.innerSupportFun_finRangeHullBody`: inclusion characterization, monotonicity, and
  vertex-maximum support formula for finite polytope hulls.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014, §§1.1, 1.7,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton University
  Press, Princeton, NJ, 1970, §§13, 19, doi:10.1515/9781400873173, ISBN 978-0-691-01586-6.
* Clinton Enwerem, John S. Baras, Calin Belta, *FIRMGrasp: A Friction-Informed Risk Margin for
  Robust Grasp Synthesis*, arXiv:2607.25049 (2026) (source licensed under CC BY 4.0).

## Tags

convex body, inscribed radius, signed distance, polytope, convex hull, support function
-/

public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Signed inscribed radius characterizations -/

section SignedInscribedRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bddBelow_inscribedRadiusAt_image (C : ConvexBody E) (p : E) :
    BddBelow ((fun v : Metric.sphere (0 : E) 1 ↦
      C.innerSupportFun v - inner ℝ (v : E) p) '' Set.univ) := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty
  refine ⟨-‖u₀ - p‖, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  have hcs := abs_real_inner_le_norm (u₀ - p) (v : E)
  rw [mem_sphere_zero_iff_norm.mp v.property, mul_one, abs_le] at hcs
  have hsup := C.inner_le_innerSupportFun v hu₀
  have hsub_inner : ⟪u₀ - p, (v : E)⟫ = ⟪u₀, (v : E)⟫ - ⟪(v : E), p⟫ := by
    rw [inner_sub_left, real_inner_comm p (v : E)]
  linarith [hcs.1]

/-- First-order variational inequality at a nearest point `w₀ ∈ K` to `p` in a real inner product
space. -/
private lemma inner_sub_le_zero_of_infDist_eq_dist {K : ConvexBody E} {p w₀ : E}
    (hw₀ : w₀ ∈ (K : Set E)) (hinf : Metric.infDist p (K : Set E) = dist p w₀)
    {x : E} (hx : x ∈ K) :
    inner ℝ (x - w₀) (p - w₀) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rw [real_inner_comm] at hpos
  set r : ℝ := dist p w₀
  have hr_norm : ‖p - w₀‖ = r := (dist_eq_norm p w₀).symm
  set t : ℝ := min 1 (inner ℝ (p - w₀) (x - w₀) / (‖x - w₀‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hmem : (1 - t) • w₀ + t • x ∈ (K : Set E) :=
    K.convex hw₀ hx (by linarith) ht_pos.le (by ring)
  have hdist_le : r ≤ dist p ((1 - t) • w₀ + t • x) :=
    hinf ▸ Metric.infDist_le_dist_of_mem hmem
  have hsq : ‖p - w₀‖ ^ 2 ≤ ‖(p - w₀) - t • (x - w₀)‖ ^ 2 := by
    have hrew : p - ((1 - t) • w₀ + t • x) = (p - w₀) - t • (x - w₀) := by module
    rw [dist_eq_norm, hrew, ← hr_norm] at hdist_le
    exact sq_le_sq' (by linarith [norm_nonneg (p - w₀), norm_nonneg ((p - w₀) - t • (x - w₀))])
      hdist_le
  conv_rhs at hsq =>
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hquad : 2 * inner ℝ (p - w₀) (x - w₀) ≤ t * ‖x - w₀‖ ^ 2 := by nlinarith
  have ht_bound : t * (‖x - w₀‖ ^ 2 + 1) ≤ inner ℝ (p - w₀) (x - w₀) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  nlinarith

/-- Monotonicity of `ConvexBody.inscribedRadiusAt` under body inclusion `K ≤ L`. -/
@[gcongr]
theorem inscribedRadiusAt_mono {K L : ConvexBody E} {p : E} (hKL : K ≤ L) :
    K.inscribedRadiusAt p ≤ L.inscribedRadiusAt p := by
  by_cases hE : Nontrivial E
  · obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
    rw [L.inscribedRadiusAt_def]
    refine le_csInf ⟨_, ⟨⟨v₀, hv₀⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    have hK_le : K.inscribedRadiusAt p ≤ K.innerSupportFun v - inner ℝ (v : E) p := by
      rw [inscribedRadiusAt_def]
      exact csInf_le (bddBelow_inscribedRadiusAt_image K p) ⟨v, mem_univ _, rfl⟩
    have hsup : K.innerSupportFun v ≤ L.innerSupportFun v :=
      K.innerSupportFun_le_iff.mpr fun x hx ↦ L.inner_le_innerSupportFun v (hKL hx)
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hsp : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun v ↦ by
        have hnorm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
        have hv0 : (v : E) = 0 := Subsingleton.elim _ _
        simp [hv0] at hnorm⟩
    rw [inscribedRadiusAt_def, inscribedRadiusAt_def, image_univ, image_univ,
      range_eq_empty, range_eq_empty, Real.sInf_empty]

/-- Outside a convex body `K`, the anchor-relative inscribed radius at `p ∉ K` equals
`-Metric.infDist p (K : Set E)`. -/
theorem inscribedRadiusAt_eq_neg_infDist_of_notMem {K : ConvexBody E} {p : E}
    (hp : p ∉ (K : Set E)) :
    K.inscribedRadiusAt p = -Metric.infDist p (K : Set E) := by
  -- Step 1: Pick a nearest point `w₀ ∈ K` to `p` and form the unit direction `d₀ = r⁻¹ • (p - w₀)`.
  obtain ⟨w₀, hw₀, hinf⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty p
  have hne : p ≠ w₀ := fun h ↦ hp (h ▸ hw₀)
  set r : ℝ := dist p w₀
  have hr_pos : 0 < r := dist_pos.mpr hne
  have hr_norm : ‖p - w₀‖ = r := (dist_eq_norm p w₀).symm
  let d₀ : Metric.sphere (0 : E) 1 :=
    ⟨r⁻¹ • (p - w₀), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        hr_norm, inv_mul_cancel₀ hr_pos.ne']⟩
  -- Step 2: Evaluate the support functional along `d₀` using the nearest-point variational bound.
  have hsup_d₀ : K.innerSupportFun d₀ = inner ℝ w₀ (d₀ : E) := by
    refine le_antisymm (K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_)
      (K.inner_le_innerSupportFun d₀ hw₀)
    have hvar : inner ℝ (x - w₀) (p - w₀) ≤ 0 :=
      inner_sub_le_zero_of_infDist_eq_dist hw₀ hinf hx
    rw [inner_sub_left] at hvar
    change inner ℝ x (r⁻¹ • (p - w₀)) ≤ inner ℝ w₀ (r⁻¹ • (p - w₀))
    rw [inner_smul_right, inner_smul_right]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
  have heval_d₀ : K.innerSupportFun d₀ - inner ℝ (d₀ : E) p = -r := by
    rw [hsup_d₀]
    change inner ℝ w₀ (r⁻¹ • (p - w₀)) - inner ℝ (r⁻¹ • (p - w₀)) p = -r
    rw [inner_smul_right, inner_smul_left, real_inner_comm (p - w₀) w₀]
    simp only [conj_trivial]
    rw [← mul_sub]
    have hdiff : inner ℝ (p - w₀) w₀ - inner ℝ (p - w₀) p = -(r ^ 2) := by
      rw [← inner_sub_right, ← neg_sub p w₀, inner_neg_right, real_inner_self_eq_norm_sq, hr_norm]
    rw [hdiff]
    field_simp [hr_pos.ne']
  -- Step 3: Combine the upper bound at `d₀` with the Cauchy–Schwarz lower bound on the unit sphere.
  rw [hinf]
  refine le_antisymm ?_ ?_
  · rw [inscribedRadiusAt_def, ← heval_d₀]
    exact csInf_le (bddBelow_inscribedRadiusAt_image K p) ⟨d₀, mem_univ _, rfl⟩
  · rw [inscribedRadiusAt_def]
    refine le_csInf ⟨_, ⟨d₀, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hwv : inner ℝ w₀ (v : E) ≤ K.innerSupportFun v := K.inner_le_innerSupportFun v hw₀
    have hcs : inner ℝ (p - w₀) (v : E) ≤ r :=
      (real_inner_le_norm (p - w₀) (v : E)).trans (by rw [hr_norm, hv, mul_one])
    have hrel : inner ℝ (p - w₀) (v : E) = inner ℝ (v : E) p - inner ℝ w₀ (v : E) := by
      rw [inner_sub_left, real_inner_comm p (v : E)]
    linarith

/-- Strict negativity characterization of `ConvexBody.inscribedRadiusAt`:
`K.inscribedRadiusAt p < 0` holds if and only if `p ∉ (K : Set E)`. -/
theorem inscribedRadiusAt_lt_zero_iff_notMem {K : ConvexBody E} {p : E} :
    K.inscribedRadiusAt p < 0 ↔ p ∉ (K : Set E) := by
  refine ⟨fun hlt hp ↦ absurd (inscribedRadiusAt_nonneg_of_mem hp) hlt.not_ge, fun hp ↦ ?_⟩
  rw [inscribedRadiusAt_eq_neg_infDist_of_notMem hp, neg_lt_zero]
  obtain ⟨w₀, hw₀, hinf⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty p
  rw [hinf]
  exact dist_pos.mpr fun h ↦ hp (h ▸ hw₀)

/-- Nonnegativity characterization of `ConvexBody.inscribedRadiusAt`:
`0 ≤ K.inscribedRadiusAt p` holds if and only if `p ∈ (K : Set E)`. -/
theorem inscribedRadiusAt_nonneg_iff_mem {K : ConvexBody E} {p : E} :
    0 ≤ K.inscribedRadiusAt p ↔ p ∈ (K : Set E) := by
  simpa only [not_lt, not_not] using inscribedRadiusAt_lt_zero_iff_notMem.not

section CompleteNontrivial

variable [CompleteSpace E] [Nontrivial E]

/-- Interior characterization of `ConvexBody.inscribedRadiusAt` in a complete nontrivial real
inner product space: `0 < K.inscribedRadiusAt p` holds if and only if
`p ∈ interior (K : Set E)`. -/
theorem inscribedRadiusAt_pos_iff_mem_interior {K : ConvexBody E} {p : E} :
    0 < K.inscribedRadiusAt p ↔ p ∈ interior (K : Set E) := by
  constructor
  · intro hpos
    have hsub : Metric.closedBall p (K.inscribedRadiusAt p) ⊆ (K : Set E) :=
      (closedBall_subset_iff_le_inscribedRadiusAt hpos.le).mpr le_rfl
    exact mem_interior.mpr
      ⟨Metric.ball p (K.inscribedRadiusAt p), Metric.ball_subset_closedBall.trans hsub,
        Metric.isOpen_ball, Metric.mem_ball_self hpos⟩
  · intro hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hsub : Metric.closedBall p (r / 2) ⊆ (K : Set E) :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    exact lt_of_lt_of_le (half_pos hr_pos)
      ((closedBall_subset_iff_le_inscribedRadiusAt (half_pos hr_pos).le).mp hsub)

end CompleteNontrivial

end SignedInscribedRadius

/-! ### Finite polytope hull body API -/

section FinRangeHullBody

section TVS

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The convex hull of a nonempty finite indexed point family `v : ι → V`, packaged as a
`ConvexBody V`. -/
def finRangeHullBody {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → V) : ConvexBody V where
  carrier := convexHull ℝ (Set.range v)
  convex' := convex_convexHull ℝ (Set.range v)
  isCompact' := (Set.finite_range v).isCompact_convexHull ℝ
  nonempty' := (Set.range_nonempty v).convexHull

/-- Definitional carrier unfolding of `ConvexBody.finRangeHullBody`. -/
theorem finRangeHullBody_def {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → V) :
    (finRangeHullBody v).carrier = convexHull ℝ (Set.range v) := by
  rfl

/-- The underlying set of `ConvexBody.finRangeHullBody v` is `convexHull ℝ (Set.range v)`. -/
@[simp, grind =]
theorem coe_finRangeHullBody {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → V) :
    (finRangeHullBody v : Set V) = convexHull ℝ (Set.range v) := by
  rfl

/-- Membership criterion for `ConvexBody.finRangeHullBody`. -/
@[simp, grind =]
theorem mem_finRangeHullBody {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → V} {x : V} :
    x ∈ finRangeHullBody v ↔ x ∈ convexHull ℝ (Set.range v) :=
  Iff.rfl

/-- Every point in `Set.range v` lies in `ConvexBody.finRangeHullBody v`. -/
theorem mem_range_mem_finRangeHullBody {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → V} {x : V}
    (hx : x ∈ Set.range v) : x ∈ finRangeHullBody v :=
  subset_convexHull ℝ (Set.range v) hx

/-- Every vertex `v i` lies in `ConvexBody.finRangeHullBody v`. -/
theorem apply_mem_finRangeHullBody {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → V) (i : ι) :
    v i ∈ finRangeHullBody v :=
  subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩

/-- Inclusion of `ConvexBody.finRangeHullBody v` into `K` holds if and only if every vertex
`v i` belongs to `K`. -/
theorem finRangeHullBody_le_iff {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → V)
    (K : ConvexBody V) :
    finRangeHullBody v ≤ K ↔ ∀ i : ι, v i ∈ K :=
  ⟨fun h i ↦ h (subset_convexHull ℝ _ ⟨i, rfl⟩),
    fun h ↦ convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) K.convex⟩

/-- Monotonicity of `ConvexBody.finRangeHullBody` under vertex-range inclusion. -/
theorem finRangeHullBody_le_finRangeHullBody_of_subset {ι κ : Type*} [Finite ι] [Nonempty ι]
    [Finite κ] [Nonempty κ] {v : ι → V} {w : κ → V} (hsub : Set.range v ⊆ Set.range w) :
    finRangeHullBody v ≤ finRangeHullBody w :=
  convexHull_mono hsub

end TVS

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner support function of a finite polytope hull body:
`(finRangeHullBody v).innerSupportFun d = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪v i, d⟫`.
-/
@[simp, grind =]
theorem innerSupportFun_finRangeHullBody {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → E)
    (d : E) :
    (finRangeHullBody v).innerSupportFun d =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ inner ℝ (v i) d := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ inner ℝ (v i) d
  refine le_antisymm ((finRangeHullBody v).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · have hconv : Convex ℝ {y : E | inner ℝ y d ≤ M} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change inner ℝ (a • x₁ + b • x₂) d ≤ M
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hlin := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
        (mul_le_mul_of_nonneg_left hx₂ hb)
      rwa [← add_mul, hab, one_mul] at hlin
    have hsub : Set.range v ⊆ {y : E | inner ℝ y d ≤ M} := by
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun i ↦ inner ℝ (v i) d) (Finset.mem_univ i)
    exact convexHull_min hsub hconv hx
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact (finRangeHullBody v).inner_le_innerSupportFun d (apply_mem_finRangeHullBody v i)

end InnerProduct

end FinRangeHullBody

/-! ### Concrete two-dimensional Euclidean witnesses -/

section EuclideanTwoWitnesses

/-- The closed unit disk centered at `(2, 0)` in `EuclideanSpace ℝ (Fin 2)`, packaged as a
`ConvexBody`. -/
noncomputable def shiftedUnitDiskEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 zero_le_one

/-- Definitional unfolding of `ConvexBody.shiftedUnitDiskEuclideanFinTwo`. -/
theorem shiftedUnitDiskEuclideanFinTwo_def :
    shiftedUnitDiskEuclideanFinTwo =
      ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 zero_le_one := by
  rfl

/-- Underlying carrier of `ConvexBody.shiftedUnitDiskEuclideanFinTwo`. -/
@[simp, grind =]
theorem coe_shiftedUnitDiskEuclideanFinTwo :
    (shiftedUnitDiskEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 := by
  rw [shiftedUnitDiskEuclideanFinTwo_def, coe_closedBall]

/-- The origin `0` does not lie in `ConvexBody.shiftedUnitDiskEuclideanFinTwo`. -/
theorem zero_notMem_shiftedUnitDiskEuclideanFinTwo :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      (shiftedUnitDiskEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_shiftedUnitDiskEuclideanFinTwo, Metric.mem_closedBall, dist_zero_left,
    PiLp.norm_single, Real.norm_eq_abs]
  norm_num

/-- The Euclidean distance from `0` to `ConvexBody.shiftedUnitDiskEuclideanFinTwo` equals `1`. -/
theorem infDist_zero_shiftedUnitDiskEuclideanFinTwo :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (shiftedUnitDiskEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx₀_mem : x₀ ∈ (shiftedUnitDiskEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_shiftedUnitDiskEuclideanFinTwo, Metric.mem_closedBall, dist_eq_norm]
    have hdiff : x₀ - c = EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) := by
      ext i
      fin_cases i <;> norm_num [x₀, c]
    rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hx₀_dist : dist (0 : EuclideanSpace ℝ (Fin 2)) x₀ = 1 := by
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hx₀_mem).trans_eq hx₀_dist) ?_
  refine (Metric.le_infDist shiftedUnitDiskEuclideanFinTwo.nonempty).mpr fun x hx ↦ ?_
  rw [coe_shiftedUnitDiskEuclideanFinTwo, Metric.mem_closedBall] at hx
  have hc_norm : dist (0 : EuclideanSpace ℝ (Fin 2)) c = 2 := by
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  linarith [dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x c, hx]

/-- Exterior signed inscribed-radius witness: `shiftedUnitDiskEuclideanFinTwo.inscribedRadiusAt 0`
equals `-1`. -/
theorem inscribedRadiusAt_zero_shiftedUnitDiskEuclideanFinTwo :
    shiftedUnitDiskEuclideanFinTwo.inscribedRadiusAt (0 : EuclideanSpace ℝ (Fin 2)) = -1 := by
  rw [inscribedRadiusAt_eq_neg_infDist_of_notMem zero_notMem_shiftedUnitDiskEuclideanFinTwo,
    infDist_zero_shiftedUnitDiskEuclideanFinTwo]

/-- Center signed inscribed-radius witness: `shiftedUnitDiskEuclideanFinTwo` has inscribed
radius `1` at its center `(2, 0)`. -/
theorem inscribedRadiusAt_center_shiftedUnitDiskEuclideanFinTwo :
    shiftedUnitDiskEuclideanFinTwo.inscribedRadiusAt
      (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) = 1 := by
  rw [shiftedUnitDiskEuclideanFinTwo_def, inscribedRadiusAt_closedBall]

/-- Interior witness via `inscribedRadiusAt_pos_iff_mem_interior`: `(2, 0)` lies in the
interior of `ConvexBody.shiftedUnitDiskEuclideanFinTwo`. -/
theorem center_mem_interior_shiftedUnitDiskEuclideanFinTwo :
    EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈
      interior (shiftedUnitDiskEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  inscribedRadiusAt_pos_iff_mem_interior.mp
    (by rw [inscribedRadiusAt_center_shiftedUnitDiskEuclideanFinTwo]; exact zero_lt_one)

/-- The standard right triangle $\mathrm{conv}\{(0, 0), (1, 0), (0, 1)\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def triangleEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  finRangeHullBody ![0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)]

/-- Definitional unfolding of `ConvexBody.triangleEuclideanFinTwo`. -/
theorem triangleEuclideanFinTwo_def :
    triangleEuclideanFinTwo =
      finRangeHullBody ![0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
  rfl

/-- Witness evaluation of `ConvexBody.innerSupportFun_finRangeHullBody`: along `(1, 1)`, the
inner support function of `ConvexBody.triangleEuclideanFinTwo` equals `1`. -/
theorem innerSupportFun_triangleEuclideanFinTwo_diag :
    triangleEuclideanFinTwo.innerSupportFun
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
  rw [triangleEuclideanFinTwo_def, innerSupportFun_finRangeHullBody]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  · exact le_trans (by simp [EuclideanSpace.inner_single_left])
      (Finset.le_sup' (fun i : Fin 3 ↦
        inner ℝ (![0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] i)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (Finset.mem_univ (1 : Fin 3)))

end EuclideanTwoWitnesses

end ConvexBody

end
