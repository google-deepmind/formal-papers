module

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Planar Vector Reconstruction and Convex Lattice Polygon Rearrangement

Reconstruction of planar polygons from edge vectors sorted by polar angle in
`EuclideanSpace ℝ (Fin 2)`, together with Maehara-type rearrangement and two-edge extension
theorems for equilateral simple and convex polygons with vertices in an additive subgroup
`L : AddSubgroup (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `Polygon.polarAngle`, `Polygon.polarAngle_eq_polarAngle_iff`,
  `Polygon.eq_norm_smul_cos_sin_polarAngle`, `Polygon.polarAngle_unique`,
  `Polygon.stdPlaneOrientation_areaForm_{pos,nonneg,neg,eq_zero}_iff_ccwAngle`,
  `Polygon.stdPlaneOrientation_areaForm_{pos,nonneg,neg,eq_zero}_iff_polarAngle`.
* `Polygon.ofEdgeVectors`, `Polygon.ofEdgeVectors_edgeVec`, `Polygon.ofEdgeVectors_mem_addSubgroup`,
  `Polygon.ofEdgeVectors_mem_submodule`, `Polygon.ofEdgeVectors_isEquilateral`,
  `Polygon.ofEdgeVectors_hasNondegenerateEdges`, `Polygon.sum_Iio_edgeVec`.
* `Polygon.ofEdgeVectors_isWeaklyPosConvex`, `Polygon.ofEdgeVectors_isSimple`,
  `Polygon.ofEdgeVectors_isStrictlyPosConvex`, `Polygon.exists_polygon_of_edgeVectors`,
  `Polygon.exists_polygon_of_edgeVectors_equilateral`,
  `Polygon.exists_polygon_of_edgeVectors_injective_polarAngle`,
  `Polygon.exists_polygon_of_edgeVectors_strictlyPosConvex`.
* `Polygon.not_isPlanarCollinear_iff_exists_areaForm_ne_zero_of_sum_eq_zero`,
  `Polygon.IsWeaklyPosConvex.isPositivelyOriented_and_signedArea_eq`,
  `Polygon.IsSimple.exists_ne_zero_areaForm`, `Polygon.IsStrictlyPosConvex.edgeVec_injective`,
  `Polygon.exists_equilateral_add_two_of_mem_addSubgroup`,
  `Polygon.exists_equilateral_add_two_mul_of_mem_addSubgroup`,
  `Polygon.maehara_convex_equilateral_iff_exists_vectors`,
  `Polygon.maehara_weaklyPosConvex_equilateral_iff_exists_vectors`.
* `Polygon.latticeTwoByOneVecs`, `Polygon.latticeTwoByOneVecs_witness`,
  `Polygon.collinearFourVecs`, `Polygon.collinearFourVecs_not_isSimple`.

## References

* Ghaura Mahabaduge, *Equilateral n-gons in planar integer lattices*, arXiv:2512.07839 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open EuclideanGeometry Module Set MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Polygon

/-! ### Section 1: Polar Angles and Oriented Area Bridges -/

section PolarAngle

/-- Counterclockwise polar angle of `v : EuclideanSpace ℝ (Fin 2)` from `(1, 0)` in `[0, 2π)`. -/
noncomputable def polarAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ := ccwAngle 1 (planeToComplexL2 v)

/-- Definitional unfolding of `Polygon.polarAngle`. -/
theorem polarAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v = ccwAngle 1 (planeToComplexL2 v) := rfl

/-- The polar angle of the zero vector is `0`. -/
@[simp, grind =] theorem polarAngle_zero : polarAngle 0 = 0 := by
  rw [polarAngle_def, map_zero, ccwAngle_def, zero_div, Complex.arg_zero]; simp

/-- `Polygon.polarAngle v` is always nonnegative. -/
theorem polarAngle_nonneg (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polarAngle v := ccwAngle_nonneg _ _

/-- `Polygon.polarAngle v` is always strictly less than `2 * π`. -/
theorem polarAngle_lt_two_pi (v : EuclideanSpace ℝ (Fin 2)) : polarAngle v < 2 * π :=
  ccwAngle_lt_two_pi _ _

/-- Positive scalar multiplication preserves `Polygon.polarAngle`. -/
@[simp] theorem polarAngle_smul_of_pos {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle (r • v) = polarAngle v := by
  rw [polarAngle_def, polarAngle_def, map_smul]
  simpa only [one_smul] using ccwAngle_smul zero_lt_one hr 1 (planeToComplexL2 v)

/-- Nonzero vectors have equal `Polygon.polarAngle` iff one is a positive multiple of the other. -/
theorem polarAngle_eq_polarAngle_iff {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    polarAngle u = polarAngle v ↔ ∃ r : ℝ, 0 < r ∧ v = r • u := by
  refine ⟨fun heq ↦ ?_, fun ⟨r, hr, h⟩ ↦ h ▸ (polarAngle_smul_of_pos hr u).symm⟩
  have hzu : planeToComplexL2 u ≠ 0 := by simpa using planeToComplexL2.injective.ne hu
  have hzv : planeToComplexL2 v ≠ 0 := by simpa using planeToComplexL2.injective.ne hv
  have hadd := ccwAngle_add_ccwAngle one_ne_zero hzv hzu
    (show ccwAngle 1 (planeToComplexL2 u) ≤ ccwAngle 1 (planeToComplexL2 v) from heq.le)
  rw [← polarAngle_def, ← polarAngle_def, heq] at hadd
  obtain ⟨r, hr, hrel⟩ := (ccwAngle_eq_zero_iff hzu hzv).mp (by linarith)
  exact ⟨r, hr, planeToComplexL2.injective (by simpa [map_smul] using hrel)⟩

/-- Every planar vector equals `‖v‖ • (cos (polarAngle v), sin (polarAngle v))`. -/
theorem eq_norm_smul_cos_sin_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    v = ‖v‖ • !₂[Real.cos (polarAngle v), Real.sin (polarAngle v)] := by
  have hexp : (‖planeToComplexL2 v‖ : ℂ) * Complex.exp ((polarAngle v : ℂ) * Complex.I) =
      planeToComplexL2 v := by
    simpa [polarAngle_def] using norm_mul_exp_ccwAngle_mul_I (1 : ℂ) (planeToComplexL2 v)
  apply planeToComplexL2.injective
  apply Complex.ext
  · have hre := congrArg Complex.re hexp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, planeToComplexL2.norm_map, planeToComplexL2_re] at hre
    simp [hre]
  · have him := congrArg Complex.im hexp
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, planeToComplexL2.norm_map, planeToComplexL2_im] at him
    simp [him]

/-- `Polygon.polarAngle v` is the unique angle `θ ∈ [0, 2π)` satisfying
`v = ‖v‖ • (cos θ, sin θ)` for `v ≠ 0`. -/
theorem polarAngle_unique {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * π)
    (heq : v = ‖v‖ • !₂[Real.cos θ, Real.sin θ]) : θ = polarAngle v := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hz_eq : planeToComplexL2 v = (‖v‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := congrArg planeToComplexL2 heq
    apply Complex.ext
    · have hre := congrArg Complex.re h1
      simp only [map_smul, planeToComplexL2_re, Matrix.cons_val_zero, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      simp [hre, Complex.exp_ofReal_mul_I_re]
    · have him := congrArg Complex.im h1
      simp only [map_smul, planeToComplexL2_im, Matrix.cons_val_one, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      simp [him, Complex.exp_ofReal_mul_I_im]
  have harg : Complex.arg (planeToComplexL2 v / 1) =
      Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [div_one, hz_eq, Complex.arg_ofReal_mul hnorm]
  rw [polarAngle_def, ccwAngle_def, harg]
  by_cases hpi : θ ≤ π
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hpi⟩]
    split_ifs; linarith
  · push Not at hpi
    have hmem : θ - 2 * π ∈ Set.Ioc (-π) π := ⟨by linarith, by linarith⟩
    have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ - 2 * π : ℝ) : ℂ) * Complex.I) := by
      rw [show ((θ - 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - (2 * π : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hexp_eq, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
    split_ifs <;> linarith

private lemma div_planeToComplexL2_im (u v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplexL2 v / planeToComplexL2 u).im =
      stdPlaneOrientation.areaForm u v / Complex.normSq (planeToComplexL2 u) := by
  rw [Complex.div_im, ← sub_div, stdPlaneOrientation_areaForm_apply,
    planeToComplexL2_re, planeToComplexL2_re, planeToComplexL2_im, planeToComplexL2_im]; ring_nf

/-- Unconditional bridge: `0 < areaForm u v ↔ ccwAngle u v ∈ (0, π)`. -/
theorem stdPlaneOrientation_areaForm_pos_iff_ccwAngle (u v : EuclideanSpace ℝ (Fin 2)) :
    0 < stdPlaneOrientation.areaForm u v ↔
      0 < ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) ∧
        ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) < π := by
  rw [ccwAngle_mem_Ioo_pi_iff, div_planeToComplexL2_im]
  by_cases hu : u = 0; · subst hu; simp
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr
    (by simpa using planeToComplexL2.injective.ne hu))).symm

/-- Unconditional bridge: `areaForm u v < 0 ↔ π < ccwAngle u v`. -/
theorem stdPlaneOrientation_areaForm_neg_iff_ccwAngle (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v < 0 ↔
      π < ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) := by
  rw [pi_lt_ccwAngle_iff, div_planeToComplexL2_im]
  by_cases hu : u = 0; · subst hu; simp
  rw [div_lt_iff₀ (Complex.normSq_pos.mpr (by simpa using planeToComplexL2.injective.ne hu)),
    zero_mul]

/-- Unconditional bridge: `0 ≤ areaForm u v ↔ ccwAngle u v ≤ π`. -/
theorem stdPlaneOrientation_areaForm_nonneg_iff_ccwAngle (u v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stdPlaneOrientation.areaForm u v ↔
      ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) ≤ π := by
  rw [← not_lt, ← not_lt, stdPlaneOrientation_areaForm_neg_iff_ccwAngle]

/-- Unconditional bridge: `areaForm u v = 0 ↔ ccwAngle u v = 0 ∨ ccwAngle u v = π`. -/
theorem stdPlaneOrientation_areaForm_eq_zero_iff_ccwAngle (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = 0 ↔
      ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) = 0 ∨
        ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) = π := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · have hle := (stdPlaneOrientation_areaForm_nonneg_iff_ccwAngle u v).mp hz.ge
    have hnot := (stdPlaneOrientation_areaForm_pos_iff_ccwAngle u v).not.mp (by rw [hz]; simp)
    rcases (ccwAngle_nonneg (planeToComplexL2 u) (planeToComplexL2 v)).eq_or_lt with h0' | h0'
    · exact Or.inl h0'.symm
    · exact Or.inr (le_antisymm hle (not_lt.mp fun hlt ↦ hnot ⟨h0', hlt⟩))
  · rcases h with h | h <;> exact le_antisymm (not_lt.mp fun hpos ↦ by
        have := (stdPlaneOrientation_areaForm_pos_iff_ccwAngle u v).mp hpos; linarith)
      ((stdPlaneOrientation_areaForm_nonneg_iff_ccwAngle u v).mpr (by linarith [Real.pi_pos]))

/-- For nonzero `u, v` with `polarAngle u ≤ polarAngle v`,
`ccwAngle u v = polarAngle v - polarAngle u`. -/
theorem ccwAngle_planeToComplexL2_of_polarAngle_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hle : polarAngle u ≤ polarAngle v) :
    ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) = polarAngle v - polarAngle u := by
  have hzu : planeToComplexL2 u ≠ 0 := by simpa using planeToComplexL2.injective.ne hu
  have hzv : planeToComplexL2 v ≠ 0 := by simpa using planeToComplexL2.injective.ne hv
  have hadd := ccwAngle_add_ccwAngle one_ne_zero hzv hzu hle
  rw [← polarAngle_def, ← polarAngle_def] at hadd; linarith

/-- For nonzero `u, v` with `polarAngle v < polarAngle u`,
`ccwAngle u v = polarAngle v + 2 * π - polarAngle u`. -/
theorem ccwAngle_planeToComplexL2_of_polarAngle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : polarAngle v < polarAngle u) :
    ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) = polarAngle v + 2 * π - polarAngle u := by
  have hzu : planeToComplexL2 u ≠ 0 := by simpa using planeToComplexL2.injective.ne hu
  have hzv : planeToComplexL2 v ≠ 0 := by simpa using planeToComplexL2.injective.ne hv
  have hvu := ccwAngle_planeToComplexL2_of_polarAngle_le hv hu hlt.le
  have hsymm := ccwAngle_add_symm hzv hzu (by rw [hvu]; linarith)
  rw [hvu] at hsymm; linarith

/-- Positivity of `areaForm u v` when `polarAngle u ≤ polarAngle v`. -/
theorem stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hle : polarAngle u ≤ polarAngle v) :
    0 < stdPlaneOrientation.areaForm u v ↔
      polarAngle u < polarAngle v ∧ polarAngle v < polarAngle u + π := by
  rw [stdPlaneOrientation_areaForm_pos_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_le hu hv hle]
  exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Nonnegativity of `areaForm u v` when `polarAngle u ≤ polarAngle v`. -/
theorem stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hle : polarAngle u ≤ polarAngle v) :
    0 ≤ stdPlaneOrientation.areaForm u v ↔ polarAngle v ≤ polarAngle u + π := by
  rw [stdPlaneOrientation_areaForm_nonneg_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_le hu hv hle]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Negativity of `areaForm u v` when `polarAngle u ≤ polarAngle v`. -/
theorem stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hle : polarAngle u ≤ polarAngle v) :
    stdPlaneOrientation.areaForm u v < 0 ↔ polarAngle u + π < polarAngle v := by
  rw [stdPlaneOrientation_areaForm_neg_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_le hu hv hle]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Vanishing of `areaForm u v` when `polarAngle u ≤ polarAngle v`. -/
theorem stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hle : polarAngle u ≤ polarAngle v) :
    stdPlaneOrientation.areaForm u v = 0 ↔
      polarAngle v = polarAngle u ∨ polarAngle v = polarAngle u + π := by
  rw [stdPlaneOrientation_areaForm_eq_zero_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_le hu hv hle]
  exact ⟨fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith),
    fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

/-- Positivity of `areaForm u v` when `polarAngle v < polarAngle u`. -/
theorem stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : polarAngle v < polarAngle u) :
    0 < stdPlaneOrientation.areaForm u v ↔ polarAngle v + π < polarAngle u := by
  rw [stdPlaneOrientation_areaForm_pos_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_lt hu hv hlt]
  have := polarAngle_lt_two_pi u; have := polarAngle_nonneg v
  exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Nonnegativity of `areaForm u v` when `polarAngle v < polarAngle u`. -/
theorem stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : polarAngle v < polarAngle u) :
    0 ≤ stdPlaneOrientation.areaForm u v ↔ polarAngle v + π ≤ polarAngle u := by
  rw [stdPlaneOrientation_areaForm_nonneg_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_lt hu hv hlt]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Negativity of `areaForm u v` when `polarAngle v < polarAngle u`. -/
theorem stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : polarAngle v < polarAngle u) :
    stdPlaneOrientation.areaForm u v < 0 ↔ polarAngle u < polarAngle v + π := by
  rw [stdPlaneOrientation_areaForm_neg_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_lt hu hv hlt]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Vanishing of `areaForm u v` when `polarAngle v < polarAngle u`. -/
theorem stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_lt {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : polarAngle v < polarAngle u) :
    stdPlaneOrientation.areaForm u v = 0 ↔ polarAngle u = polarAngle v + π := by
  rw [stdPlaneOrientation_areaForm_eq_zero_iff_ccwAngle,
    ccwAngle_planeToComplexL2_of_polarAngle_lt hu hv hlt]
  have := polarAngle_lt_two_pi u; have := polarAngle_nonneg v
  exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith), fun _ ↦ Or.inr (by linarith)⟩

/-- Characterization of `0 < stdPlaneOrientation.areaForm u v` via `Polygon.polarAngle`. -/
theorem stdPlaneOrientation_areaForm_pos_iff_polarAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) : 0 < stdPlaneOrientation.areaForm u v ↔
      (polarAngle u < polarAngle v ∧ polarAngle v < polarAngle u + π) ∨
        polarAngle v + π < polarAngle u := by
  rcases le_or_gt (polarAngle u) (polarAngle v) with h | h
  · rw [stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_le hu hv h]
    exact ⟨Or.inl, fun k ↦ k.elim id fun _ ↦ by linarith [Real.pi_pos]⟩
  · rw [stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_lt hu hv h]
    exact ⟨Or.inr, fun k ↦ k.elim (fun m ↦ absurd m.1 h.not_gt) id⟩

/-- Characterization of `0 ≤ stdPlaneOrientation.areaForm u v` via `Polygon.polarAngle`. -/
theorem stdPlaneOrientation_areaForm_nonneg_iff_polarAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) : 0 ≤ stdPlaneOrientation.areaForm u v ↔
      (polarAngle u ≤ polarAngle v ∧ polarAngle v ≤ polarAngle u + π) ∨
        polarAngle v + π ≤ polarAngle u := by
  rcases le_or_gt (polarAngle u) (polarAngle v) with h | h
  · rw [stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_le hu hv h]
    exact ⟨fun k ↦ Or.inl ⟨h, k⟩, fun k ↦ k.elim And.right fun _ ↦ by linarith [Real.pi_pos]⟩
  · rw [stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_lt hu hv h]
    exact ⟨Or.inr, fun k ↦ k.elim (fun m ↦ absurd m.1 h.not_ge) id⟩

/-- Characterization of `stdPlaneOrientation.areaForm u v < 0` via `Polygon.polarAngle`. -/
theorem stdPlaneOrientation_areaForm_neg_iff_polarAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) : stdPlaneOrientation.areaForm u v < 0 ↔
      polarAngle u + π < polarAngle v ∨
        (polarAngle v < polarAngle u ∧ polarAngle u < polarAngle v + π) := by
  rcases le_or_gt (polarAngle u) (polarAngle v) with h | h
  · rw [stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le hu hv h]
    exact ⟨Or.inl, fun k ↦ k.elim id fun m ↦ absurd m.1 h.not_gt⟩
  · rw [stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_lt hu hv h]
    exact ⟨fun k ↦ Or.inr ⟨h, k⟩, fun k ↦ k.elim (fun _ ↦ by linarith [Real.pi_pos]) And.right⟩

/-- Characterization of `stdPlaneOrientation.areaForm u v = 0` via `Polygon.polarAngle`. -/
theorem stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) : stdPlaneOrientation.areaForm u v = 0 ↔
      polarAngle u = polarAngle v ∨
        polarAngle v = polarAngle u + π ∨ polarAngle u = polarAngle v + π := by
  rcases le_or_gt (polarAngle u) (polarAngle v) with h | h
  · rw [stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_le hu hv h]
    exact ⟨fun k ↦ k.imp Eq.symm Or.inl, fun k ↦ by
      rcases k with k | k | k; exacts [Or.inl k.symm, Or.inr k, by linarith [Real.pi_pos]]⟩
  · rw [stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_lt hu hv h]
    exact ⟨fun k ↦ Or.inr (Or.inr k), fun k ↦ by
      rcases k with k | k | k; exacts [by linarith, by linarith [Real.pi_pos], k]⟩

end PolarAngle

/-! ### Section 2: Cumulative Polygons from Edge Vectors -/

section OfEdgeVectors

/-- Polygon placing vertex `k` at the prefix sum `∑ j ∈ Finset.Iio k, u j`. -/
def ofEdgeVectors {V : Type*} [AddCommMonoid V] {n : ℕ} (u : Fin n → V) : Polygon V n :=
  ⟨fun k ↦ ∑ j ∈ Finset.Iio k, u j⟩

/-- Definitional unfolding of `Polygon.ofEdgeVectors`. -/
theorem ofEdgeVectors_def {V : Type*} [AddCommMonoid V] {n : ℕ} (u : Fin n → V) :
    ofEdgeVectors u = ⟨fun k ↦ ∑ j ∈ Finset.Iio k, u j⟩ := rfl

/-- Evaluation of `Polygon.ofEdgeVectors u` at vertex index `k : Fin n`. -/
@[simp, grind =] theorem ofEdgeVectors_apply {V : Type*} [AddCommMonoid V] {n : ℕ}
    (u : Fin n → V) (k : Fin n) : ofEdgeVectors u k = ∑ j ∈ Finset.Iio k, u j := rfl

/-- Vertex `0` of `Polygon.ofEdgeVectors u` is `0`. -/
theorem ofEdgeVectors_zero {V : Type*} [AddCommMonoid V] {n : ℕ} [NeZero n] (u : Fin n → V) :
    ofEdgeVectors u 0 = 0 :=
  Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Iio.mp hj) (Fin.not_lt_zero j)

/-- Difference between vertices `k` and `i` of `ofEdgeVectors u` when `i ≤ k`. -/
theorem ofEdgeVectors_sub_of_le {V : Type*} [AddCommGroup V] {n : ℕ} (u : Fin n → V)
    {i k : Fin n} (hik : i ≤ k) :
    ofEdgeVectors u k - ofEdgeVectors u i = ∑ j ∈ Finset.Ico i k, u j := by
  have hpart : Finset.Iio k = Finset.Iio i ∪ Finset.Ico i k := by
    ext j; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ico]
    exact ⟨fun hjk ↦ (lt_or_ge j i).imp id fun hij ↦ ⟨hij, hjk⟩,
      fun h ↦ h.elim (fun hji ↦ lt_of_lt_of_le hji hik) And.right⟩
  have hdisj : Disjoint (Finset.Iio i) (Finset.Ico i k) := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_Iio.mp h1).not_ge (Finset.mem_Ico.mp h2).1
  rw [ofEdgeVectors_apply, ofEdgeVectors_apply, hpart, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma ofEdgeVectors_sub_of_le_eq_neg_compl {V : Type*} [AddCommGroup V] {n : ℕ}
    {u : Fin n → V} (hu : ∑ j : Fin n, u j = 0) {i k : Fin n} (hik : i ≤ k) :
    ofEdgeVectors u k - ofEdgeVectors u i = -∑ j ∈ (Finset.Ico i k)ᶜ, u j := by
  rw [ofEdgeVectors_sub_of_le u hik]
  have := Finset.sum_add_sum_compl (Finset.Ico i k) u; rw [hu] at this
  exact eq_neg_of_add_eq_zero_left this

private lemma ofEdgeVectors_sub_of_lt_eq_compl {V : Type*} [AddCommGroup V] {n : ℕ}
    {u : Fin n → V} (hu : ∑ j : Fin n, u j = 0) {i k : Fin n} (hki : k < i) :
    ofEdgeVectors u k - ofEdgeVectors u i = ∑ j ∈ (Finset.Ico k i)ᶜ, u j := by
  rw [← neg_sub (ofEdgeVectors u i) (ofEdgeVectors u k), ofEdgeVectors_sub_of_le u hki.le]
  have := Finset.sum_add_sum_compl (Finset.Ico k i) u; rw [hu] at this
  exact (eq_neg_of_add_eq_zero_right this).symm

/-- Edge vectors of `Polygon.ofEdgeVectors u` recover `u` whenever `∑ i, u i = 0`. -/
theorem ofEdgeVectors_edgeVec {V : Type*} [AddCommGroup V] {n : ℕ} {u : Fin n → V}
    (hu : ∑ i : Fin n, u i = 0) (i : Fin n) : (ofEdgeVectors u).edgeVec i = u i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [edgeVec_def, vsub_eq_sub]
    by_cases hlast : i = Fin.last m
    · subst hlast; rw [finRotate_last, ofEdgeVectors_zero, zero_sub, ofEdgeVectors_apply]
      have hpart : insert (Fin.last m) (Finset.Iio (Fin.last m)) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true]
        exact j.le_last.lt_or_eq.symm
      have hsum' := hu; rw [← hpart, Finset.sum_insert (by simp)] at hsum'
      exact (eq_neg_of_add_eq_zero_left hsum').symm
    · have hlt : i.val + 1 < m + 1 := by have := Fin.val_lt_last hlast; omega
      let i' : Fin (m + 1) := ⟨i.val + 1, hlt⟩
      have hico : Finset.Ico i i' = {i} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.lt_def,
          i']; omega
      rw [Fin.ext (Fin.coe_finRotate_of_add_one_lt hlt) (b := i'),
        ofEdgeVectors_sub_of_le u (Fin.le_def.mpr (by simp [i'])), hico, Finset.sum_singleton]

/-- Every edge length of `Polygon.ofEdgeVectors u` equals `‖u i‖` whenever `∑ i, u i = 0`. -/
theorem ofEdgeVectors_edgeLength {V : Type*} [NormedAddCommGroup V] {n : ℕ} {u : Fin n → V}
    (hu : ∑ i : Fin n, u i = 0) (i : Fin n) : (ofEdgeVectors u).edgeLength i = ‖u i‖ := by
  rw [edgeLength_eq_norm_edgeVec, ofEdgeVectors_edgeVec hu]

/-- If every `u i` lies in an `AddSubgroup` `L`, then every vertex of `Polygon.ofEdgeVectors u`
lies in `L`. -/
theorem ofEdgeVectors_mem_addSubgroup {V : Type*} [AddCommGroup V] {n : ℕ} {u : Fin n → V}
    (L : AddSubgroup V) (hu : ∀ i : Fin n, u i ∈ L) (k : Fin n) :
    ofEdgeVectors u k ∈ L := L.sum_mem fun j _ ↦ hu j

/-- If every `u i` lies in a `Submodule` `L`, then every vertex of `Polygon.ofEdgeVectors u` lies
in `L`. -/
theorem ofEdgeVectors_mem_submodule {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {n : ℕ} {u : Fin n → V} (L : Submodule R V) (hu : ∀ i : Fin n, u i ∈ L) (k : Fin n) :
    ofEdgeVectors u k ∈ L := L.sum_mem fun j _ ↦ hu j

/-- If `∑ i, u i = 0` and all `u i` have equal norm, `Polygon.ofEdgeVectors u` is equilateral. -/
theorem ofEdgeVectors_isEquilateral {V : Type*} [NormedAddCommGroup V] {n : ℕ} {u : Fin n → V}
    (hu : ∑ i : Fin n, u i = 0) (hnorm : ∀ i j : Fin n, ‖u i‖ = ‖u j‖) :
    (ofEdgeVectors u).IsEquilateral := fun i j ↦ by
  rw [ofEdgeVectors_edgeLength hu, ofEdgeVectors_edgeLength hu]; exact hnorm i j

/-- Characterization of `Polygon.IsEquilateral` on `Polygon.ofEdgeVectors u` (`∑ u = 0`). -/
theorem ofEdgeVectors_isEquilateral_iff {V : Type*} [NormedAddCommGroup V] {n : ℕ}
    {u : Fin n → V} (hu : ∑ i : Fin n, u i = 0) :
    (ofEdgeVectors u).IsEquilateral ↔ ∀ i j : Fin n, ‖u i‖ = ‖u j‖ := by
  simp only [isEquilateral_iff, ofEdgeVectors_edgeLength hu]

/-- If `∑ i, u i = 0` and every `u i ≠ 0`, `Polygon.ofEdgeVectors u` has nondegenerate edges. -/
theorem ofEdgeVectors_hasNondegenerateEdges {V : Type*} [NormedAddCommGroup V] {n : ℕ}
    {u : Fin n → V} (hu : ∑ i : Fin n, u i = 0) (hne : ∀ i : Fin n, u i ≠ 0) :
    (ofEdgeVectors u).HasNondegenerateEdges := fun i heq ↦ hne i <| by
  rw [← ofEdgeVectors_edgeVec hu i, edgeVec_def, heq, vsub_self]

/-- Characterization of `Polygon.HasNondegenerateEdges` on `Polygon.ofEdgeVectors u`. -/
theorem ofEdgeVectors_hasNondegenerateEdges_iff {V : Type*} [NormedAddCommGroup V] {n : ℕ}
    {u : Fin n → V} (hu : ∑ i : Fin n, u i = 0) :
    (ofEdgeVectors u).HasNondegenerateEdges ↔ ∀ i : Fin n, u i ≠ 0 := by
  rw [hasNondegenerateEdges_iff_edgeLength_pos]
  exact forall_congr' fun i ↦ by rw [ofEdgeVectors_edgeLength hu, norm_pos_iff]

/-- Telescoping partial sum of directed edge vectors of an arbitrary polygon. -/
theorem sum_Iio_edgeVec {V P : Type*} [AddCommGroup V] [AddTorsor V P] {n : ℕ} [NeZero n]
    (poly : Polygon P n) (k : Fin n) : ∑ j ∈ Finset.Iio k, poly.edgeVec j = poly k -ᵥ poly 0 := by
  obtain ⟨kval, hklt⟩ := k
  induction kval with
  | zero =>
    rw [show (⟨0, hklt⟩ : Fin n) = 0 from Fin.ext (Nat.zero_mod n).symm, vsub_self]
    exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Iio.mp hj) (Fin.not_lt_zero j)
  | succ m ih =>
    let kprev : Fin n := ⟨m, Nat.lt_of_succ_lt hklt⟩; let kcur : Fin n := ⟨m + 1, hklt⟩
    have hsplit : Finset.Iio kcur = insert kprev (Finset.Iio kprev) := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, kcur, kprev]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih (Nat.lt_of_succ_lt hklt), edgeVec_def,
      show finRotate n kprev = kcur from Fin.ext (Fin.coe_finRotate_of_add_one_lt hklt),
      vsub_add_vsub_cancel]

end OfEdgeVectors

/-! ### Section 3: Angle-Sorted Convex and Simple Reconstruction -/

section AngleSortedReconstruction

private lemma sum_eq_zero_of_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s, f x ≤ 0) (hsum : ∑ x ∈ s, f x = 0) : ∀ x ∈ s, f x = 0 := fun x hx ↦ by
  have hneg : ∑ y ∈ s, (-f y) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ neg_nonneg.mpr (hf y hy)).mp hneg x hx]

private lemma sum_neg_of_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s, f x ≤ 0) (hex : ∃ x ∈ s, f x < 0) : ∑ x ∈ s, f x < 0 := by
  obtain ⟨x, hx, hfx⟩ := hex
  have hpos := Finset.sum_pos' (s := s) (f := fun y ↦ -f y)
    (fun y hy ↦ neg_nonneg.mpr (hf y hy)) ⟨x, hx, neg_pos.mpr hfx⟩
  rw [Finset.sum_neg_distrib] at hpos; linarith

private lemma one_lt_sum_norm_div {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, u i ≠ 0) {i i₁ : Fin n} (hii : i ≠ i₁) {s : Finset (Fin n)}
    (hi : i ∈ s) (hi₁ : i₁ ∈ s) : 1 < ∑ l ∈ s, ‖u l‖ / ‖u i‖ := by
  have hpos₁ : 0 < ‖u i₁‖ / ‖u i‖ := div_pos (norm_pos_iff.mpr (hne i₁)) (norm_pos_iff.mpr (hne i))
  have hpair : ‖u i‖ / ‖u i‖ + ‖u i₁‖ / ‖u i‖ ≤ ∑ l ∈ s, ‖u l‖ / ‖u i‖ :=
    (Finset.sum_pair (f := fun l ↦ ‖u l‖ / ‖u i‖) hii).symm.trans_le <|
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hi₁⟩)
        (fun _ _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [div_self (norm_ne_zero_iff.mpr (hne i))] at hpair; linarith

private lemma smul_injective_coeff {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) {a b : ℝ}
    (h : a • u = b • u) : a = b := by_contra fun hne ↦
  hu ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne))

private lemma exists_smul_of_areaForm_eq_zero {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h0 : stdPlaneOrientation.areaForm u v = 0) : ∃ c : ℝ, v = c • u := by
  refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ext_inner_left ℝ fun y ↦ ?_⟩
  rw [real_inner_smul_right, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
  have hy := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u v y
  rw [h0, zero_mul, add_zero, ← real_inner_comm u y, ← real_inner_comm v y] at hy; linarith

private lemma exists_areaForm_ne_zero_at {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, u i ≠ 0) (hnoncol : ∃ a b, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0)
    (i : Fin n) : ∃ q : Fin n, stdPlaneOrientation.areaForm (u i) (u q) ≠ 0 := by
  by_contra hzero; push Not at hzero; obtain ⟨a, b, hab⟩ := hnoncol
  obtain ⟨ca, hca⟩ := exists_smul_of_areaForm_eq_zero (hne i) (hzero a)
  obtain ⟨cb, hcb⟩ := exists_smul_of_areaForm_eq_zero (hne i) (hzero b)
  apply hab; simp only [hca, hcb, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, mul_zero]

private lemma eq_norm_div_norm_smul_of_polarAngle_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : polarAngle u = polarAngle v) : v = (‖v‖ / ‖u‖) • u := by
  obtain ⟨r, hr, rfl⟩ := (polarAngle_eq_polarAngle_iff hu hv).mp h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]

private lemma eq_neg_norm_div_norm_smul_of_polarAngle_opp {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hopp : polarAngle v = polarAngle u + π ∨ polarAngle u = polarAngle v + π) :
    v = -(‖v‖ / ‖u‖) • u := by
  have hzu : planeToComplexL2 u ≠ 0 := by simpa using planeToComplexL2.injective.ne hu
  have hccw : ccwAngle (planeToComplexL2 u) (planeToComplexL2 v) = π := by
    rcases hopp with h | h
    · rw [ccwAngle_planeToComplexL2_of_polarAngle_le hu hv (by linarith [Real.pi_pos]), h,
        add_sub_cancel_left]
    · rw [ccwAngle_planeToComplexL2_of_polarAngle_lt hu hv (by linarith [Real.pi_pos]), h]; ring
  obtain ⟨r, hr, hrel⟩ := (ccwAngle_eq_pi_iff hzu).mp hccw
  have hv_eq : v = -(r • u) := planeToComplexL2.injective (by simpa [map_neg, map_smul] using hrel)
  have hr_eq : r = ‖v‖ / ‖u‖ := by
    rw [hv_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]
  exact hv_eq.trans (by rw [hr_eq, neg_smul])

private lemma sum_smul_of_polarAngle_eq {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, u i ≠ 0) (i : Fin n) {s : Finset (Fin n)}
    (hs : ∀ l ∈ s, polarAngle (u l) = polarAngle (u i)) :
    ∑ l ∈ s, u l = (∑ l ∈ s, ‖u l‖ / ‖u i‖) • u i := by
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun l hl ↦
    eq_norm_div_norm_smul_of_polarAngle_eq (hne i) (hne l) (hs l hl).symm

private lemma compl_areaForm_sum_eq_zero {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hsum : ∑ i, u i = 0) {i : Fin n} {s : Finset (Fin n)}
    (hs : ∀ j ∈ s, stdPlaneOrientation.areaForm (u i) (u j) = 0) :
    ∑ l ∈ sᶜ, stdPlaneOrientation.areaForm (u i) (u l) = 0 := by
  have htot := Finset.sum_add_sum_compl s (fun l ↦ stdPlaneOrientation.areaForm (u i) (u l))
  have hall0 : ∑ l : Fin n, stdPlaneOrientation.areaForm (u i) (u l) = 0 := by
    rw [← map_sum, hsum, map_zero]
  rw [Finset.sum_eq_zero hs, zero_add, hall0] at htot; exact htot

private lemma polarAngle_eq_of_Ico_lt_areaForm_zero {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0)
    (hmono : Monotone (fun i ↦ polarAngle (u i)))
    (hnoncol : ∃ a b, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0) {i m : Fin n}
    (hzero : ∀ j ∈ Finset.Ico m i, stdPlaneOrientation.areaForm (u i) (u j) = 0) :
    ∀ j ∈ Finset.Ico m i, polarAngle (u j) = polarAngle (u i) := fun j hj ↦ by
  rcases (hmono (Finset.mem_Ico.mp hj).2.le).eq_or_lt with heq | hlt; · exact heq
  have hpi := (stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_lt (hne i) (hne j) hlt).mp
    (hzero j hj)
  exfalso; obtain ⟨q, hq⟩ := exists_areaForm_ne_zero_at hne hnoncol i; apply hq
  by_cases hq_mem : q ∈ Finset.Ico m i; · exact hzero q hq_mem
  refine (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦ ?_).mp
    (compl_areaForm_sum_eq_zero hsum hzero) q (Finset.mem_compl.mpr hq_mem)
  have hl_not : ¬ (m ≤ l ∧ l < i) := by simpa [Finset.mem_Ico] using hl
  rcases lt_or_ge l i with hli | hil
  · have hlm := hmono ((by omega : l < m).le.trans (Finset.mem_Ico.mp hj).1)
    exact (stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_lt (hne i) (hne l)
      (hlm.trans_lt hlt)).mpr (by linarith)
  · exact (stdPlaneOrientation_areaForm_nonneg_iff_of_polarAngle_le (hne i) (hne l)
      (hmono hil)).mpr (by linarith [polarAngle_lt_two_pi (u l), polarAngle_nonneg (u j)])

private lemma polarAngle_eq_of_Ico_ge_areaForm_zero {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0)
    (hmono : Monotone (fun i ↦ polarAngle (u i)))
    (hnoncol : ∃ a b, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0) {i m : Fin n}
    (hzero : ∀ j ∈ Finset.Ico i m, stdPlaneOrientation.areaForm (u i) (u j) = 0) :
    ∀ j ∈ Finset.Ico i m, polarAngle (u j) = polarAngle (u i) := fun j hj ↦ by
  have hle_ij := hmono (Finset.mem_Ico.mp hj).1
  rcases hle_ij.eq_or_lt with heq | hlt; · exact heq.symm
  have hpi := ((stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_le (hne i) (hne j)
    hle_ij).mp (hzero j hj)).resolve_left hlt.ne'
  exfalso; obtain ⟨q, hq⟩ := exists_areaForm_ne_zero_at hne hnoncol i; apply hq
  by_cases hq_mem : q ∈ Finset.Ico i m; · exact hzero q hq_mem
  refine sum_eq_zero_of_nonpos (fun l hl ↦ ?_) (compl_areaForm_sum_eq_zero hsum hzero) q
    (Finset.mem_compl.mpr hq_mem)
  have hl_not : ¬ (i ≤ l ∧ l < m) := by simpa [Finset.mem_Ico] using hl
  rcases lt_or_ge l i with hli | hil
  · rcases (hmono hli.le).eq_or_lt with heq' | hlt'
    · rw [(stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne l)).mpr
        (Or.inl heq'.symm)]
    · exact (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_lt (hne i) (hne l) hlt').mpr
        (by linarith [polarAngle_lt_two_pi (u j), polarAngle_nonneg (u l)]) |>.le
  · have hle_pi : polarAngle (u i) + π ≤ polarAngle (u l) := by
      linarith [hmono ((Finset.mem_Ico.mp hj).2.le.trans (not_lt.mp fun h ↦ hl_not ⟨hil, h⟩))]
    rcases hle_pi.eq_or_lt with heq' | hlt'
    · rw [(stdPlaneOrientation_areaForm_eq_zero_iff_of_polarAngle_le (hne i) (hne l)
        (hmono hil)).mpr (Or.inr heq'.symm)]
    · exact (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le (hne i) (hne l)
        (hmono hil)).mpr hlt' |>.le

private lemma compl_Ico_areaForm_nonpos_of_neg {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, u i ≠ 0) (hmono : Monotone (fun i ↦ polarAngle (u i))) {i b j₀ : Fin n}
    (hij₀ : i ≤ j₀) (hj₀b : j₀ < b) (hneg : stdPlaneOrientation.areaForm (u i) (u j₀) < 0) :
    ∀ l ∈ (Finset.Ico i b)ᶜ, stdPlaneOrientation.areaForm (u i) (u l) ≤ 0 := fun l hl ↦ by
  have hlt_j₀ := (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le (hne i) (hne j₀)
    (hmono hij₀)).mp hneg
  have hi_lt_pi : polarAngle (u i) < π := by linarith [polarAngle_lt_two_pi (u j₀)]
  have hl_not : ¬ (i ≤ l ∧ l < b) := by simpa [Finset.mem_Ico] using hl
  rcases lt_or_ge l i with hli | hil
  · rcases (hmono hli.le).eq_or_lt with heq | hlt
    · rw [(stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne l)).mpr
        (Or.inl heq.symm)]
    · exact (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_lt (hne i) (hne l) hlt).mpr
        (by linarith [polarAngle_nonneg (u l)]) |>.le
  · exact (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le (hne i) (hne l) (hmono hil)).mpr
      (by linarith [hmono (hj₀b.le.trans (not_lt.mp fun h ↦ hl_not ⟨hil, h⟩))]) |>.le

private lemma compl_Ico_polarAngle_or_areaForm_pos {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i, u i ≠ 0) (hmono : Monotone (fun i ↦ polarAngle (u i))) {i a j₀ : Fin n}
    (haj₀ : a ≤ j₀) (hj₀i : j₀ < i) (hpos : 0 < stdPlaneOrientation.areaForm (u i) (u j₀)) :
    ∀ l ∈ (Finset.Ico a i)ᶜ,
      (l < a → 0 < stdPlaneOrientation.areaForm (u i) (u l)) ∧
      (polarAngle (u l) = polarAngle (u i) ∨ 0 < stdPlaneOrientation.areaForm (u i) (u l)) := by
  have hlt_j₀i : polarAngle (u j₀) < polarAngle (u i) := by
    rcases (hmono hj₀i.le).eq_or_lt with heq | hlt
    · have := (stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne j₀)).mpr
        (Or.inl heq.symm)
      linarith
    · exact hlt
  have hpi_j₀ := (stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_lt (hne i) (hne j₀)
    hlt_j₀i).mp hpos
  have hpi_lt_i : π < polarAngle (u i) := by linarith [polarAngle_nonneg (u j₀)]
  intro l hl
  have hl_not : ¬ (a ≤ l ∧ l < i) := by simpa [Finset.mem_Ico] using hl
  rcases lt_or_ge l i with hli | hil
  · have hla := hmono ((not_le.mp fun h ↦ hl_not ⟨h, hli⟩).le.trans haj₀)
    have hpos' := (stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_lt (hne i) (hne l)
      (hla.trans_lt hlt_j₀i)).mpr (by linarith)
    exact ⟨fun _ ↦ hpos', Or.inr hpos'⟩
  · rcases (hmono hil).eq_or_lt with heq | hlt
    · exact ⟨fun hla ↦ absurd (hla.trans (haj₀.trans_lt hj₀i)) hil.not_gt, Or.inl heq.symm⟩
    · have hpos' := (stdPlaneOrientation_areaForm_pos_iff_of_polarAngle_le (hne i) (hne l)
        (hmono hil)).mpr ⟨hlt, by linarith [polarAngle_lt_two_pi (u l)]⟩
      exact ⟨fun _ ↦ hpos', Or.inr hpos'⟩

private lemma areaForm_ofEdgeVectors_sub_nonneg {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0)
    (hmono : Monotone (fun i ↦ polarAngle (u i))) (i k : Fin n) :
    0 ≤ stdPlaneOrientation.areaForm (u i) (ofEdgeVectors u k - ofEdgeVectors u i) := by
  rcases le_or_gt i k with hik | hki
  · by_cases hall : ∀ j ∈ Finset.Ico i k, 0 ≤ stdPlaneOrientation.areaForm (u i) (u j)
    · rw [ofEdgeVectors_sub_of_le u hik, map_sum]; exact Finset.sum_nonneg hall
    · push Not at hall; obtain ⟨j₀, hm, hneg⟩ := hall
      rw [ofEdgeVectors_sub_of_le_eq_neg_compl hsum hik, map_neg, map_sum, neg_nonneg]
      exact Finset.sum_nonpos (compl_Ico_areaForm_nonpos_of_neg hne hmono
        (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 hneg)
  · by_cases hall : ∀ j ∈ Finset.Ico k i, stdPlaneOrientation.areaForm (u i) (u j) ≤ 0
    · rw [← neg_sub (ofEdgeVectors u i) (ofEdgeVectors u k), ofEdgeVectors_sub_of_le u hki.le,
        map_neg, map_sum, neg_nonneg]; exact Finset.sum_nonpos hall
    · push Not at hall; obtain ⟨j₀, hm, hpos⟩ := hall
      rw [ofEdgeVectors_sub_of_lt_eq_compl hsum hki, map_sum]
      refine Finset.sum_nonneg fun m hmc ↦ ?_
      rcases (compl_Ico_polarAngle_or_areaForm_pos hne hmono (Finset.mem_Ico.mp hm).1
        (Finset.mem_Ico.mp hm).2 hpos m hmc).2 with heq | hpos'
      · rw [(stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne m)).mpr
          (Or.inl heq.symm)]
      · exact hpos'.le

private lemma ofEdgeVectors_sub_eq_of_areaForm_eq_zero {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0)
    (hmono : Monotone (fun i ↦ polarAngle (u i)))
    (hnoncol : ∃ a b, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0) {i m : Fin n}
    (hz : stdPlaneOrientation.areaForm (u i) (ofEdgeVectors u m - ofEdgeVectors u i) = 0) :
    m = i ∨ m = finRotate n i ∨
      ((∃ j : Fin n, j ≠ i ∧ polarAngle (u j) = polarAngle (u i)) ∧
        (∃ c : ℝ, 1 < c ∧ ofEdgeVectors u m - ofEdgeVectors u i = c • u i)) ∨
      ((∃ j : Fin n, j ≠ i ∧ polarAngle (u j) = polarAngle (u i)) ∧ m < i ∧
        (∃ c : ℝ, c < 0 ∧ ofEdgeVectors u m - ofEdgeVectors u i = c • u i)) := by
  by_cases hmi : m = i; · exact Or.inl hmi
  by_cases hmr : m = finRotate n i; · exact Or.inr (Or.inl hmr)
  right; right
  rcases lt_or_gt_of_ne hmi with hlt_mi | hlt_im
  · by_cases hall : ∀ j ∈ Finset.Ico m i, stdPlaneOrientation.areaForm (u i) (u j) ≤ 0
    · rw [← neg_sub (ofEdgeVectors u i) (ofEdgeVectors u m),
        ofEdgeVectors_sub_of_le u hlt_mi.le, map_neg, map_sum, neg_eq_zero] at hz
      have hneg_zero := polarAngle_eq_of_Ico_lt_areaForm_zero hne hsum hmono hnoncol
        (sum_eq_zero_of_nonpos hall hz)
      have hpos_m : 0 < ‖u m‖ / ‖u i‖ :=
        div_pos (norm_pos_iff.mpr (hne m)) (norm_pos_iff.mpr (hne i))
      have hle := Finset.single_le_sum (f := fun j ↦ ‖u j‖ / ‖u i‖)
        (fun j _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_Ico.mpr ⟨le_rfl, hlt_mi⟩)
      exact Or.inr ⟨⟨m, hmi, hneg_zero m (Finset.mem_Ico.mpr ⟨le_rfl, hlt_mi⟩)⟩, hlt_mi,
        -∑ j ∈ Finset.Ico m i, ‖u j‖ / ‖u i‖, by linarith, by
          rw [← neg_sub (ofEdgeVectors u i) (ofEdgeVectors u m),
            ofEdgeVectors_sub_of_le u hlt_mi.le, sum_smul_of_polarAngle_eq hne i hneg_zero,
            neg_smul]⟩
    · push Not at hall; obtain ⟨j₀, hm, hj₀_pos⟩ := hall
      have hchar := compl_Ico_polarAngle_or_areaForm_pos hne hmono (Finset.mem_Ico.mp hm).1
        (Finset.mem_Ico.mp hm).2 hj₀_pos
      rw [ofEdgeVectors_sub_of_lt_eq_compl hsum hlt_mi, map_sum] at hz
      have hcomp_nn : ∀ l ∈ (Finset.Ico m i)ᶜ, 0 ≤ stdPlaneOrientation.areaForm (u i) (u l) :=
        fun l hl ↦ (hchar l hl).2.elim (fun h ↦ by
          rw [(stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne l)).mpr
            (Or.inl h.symm)]) le_of_lt
      have hcomp_zero := (Finset.sum_eq_zero_iff_of_nonneg hcomp_nn).mp hz
      have hcomp_pol : ∀ l ∈ (Finset.Ico m i)ᶜ, polarAngle (u l) = polarAngle (u i) := fun l hl ↦
        (hchar l hl).2.resolve_right (by linarith [hcomp_zero l hl])
      have hi_not_last : i.val + 1 < n := by
        by_contra hge
        have hm0 : m.val = 0 := by
          by_contra hmne
          let z0 : Fin n := ⟨0, by omega⟩
          have hz0 : z0 ∈ (Finset.Ico m i)ᶜ := by
            simp only [Finset.mem_compl, Finset.mem_Ico, Fin.le_def, z0]; omega
          linarith [(hchar z0 hz0).1 (Fin.lt_def.mpr (Nat.pos_of_ne_zero hmne)), hcomp_zero z0 hz0]
        apply hmr; ext; rw [hm0, Fin.coe_finRotate_eq_ite]; split_ifs <;> omega
      let i₁ : Fin n := ⟨i.val + 1, hi_not_last⟩
      have hi₁_mem : i₁ ∈ (Finset.Ico m i)ᶜ := by simp [Finset.mem_Ico, Fin.lt_def, i₁]
      exact Or.inl ⟨⟨i₁, (Fin.ne_of_lt (by simp [Fin.lt_def, i₁])).symm, hcomp_pol i₁ hi₁_mem⟩,
        ∑ l ∈ (Finset.Ico m i)ᶜ, ‖u l‖ / ‖u i‖,
        one_lt_sum_norm_div hne (Fin.ne_of_lt (by simp [Fin.lt_def, i₁]))
          (by simp [Finset.mem_Ico]) hi₁_mem, by
          rw [ofEdgeVectors_sub_of_lt_eq_compl hsum hlt_mi,
            sum_smul_of_polarAngle_eq hne i hcomp_pol]⟩
  · have hi_not_last : i.val + 1 < n := Nat.lt_of_le_of_lt (Fin.lt_def.mp hlt_im) m.isLt
    let i₁ : Fin n := ⟨i.val + 1, hi_not_last⟩
    have hi₁_lt_m : i₁ < m := lt_of_le_of_ne (Fin.le_def.mpr hlt_im)
      (fun h ↦ hmr (h.symm.trans (Fin.ext (Fin.coe_finRotate_of_add_one_lt hi_not_last)).symm))
    by_cases hall : ∀ j ∈ Finset.Ico i m, 0 ≤ stdPlaneOrientation.areaForm (u i) (u j)
    · rw [ofEdgeVectors_sub_of_le u hlt_im.le, map_sum] at hz
      have hIco_pol := polarAngle_eq_of_Ico_ge_areaForm_zero hne hsum hmono hnoncol
        ((Finset.sum_eq_zero_iff_of_nonneg hall).mp hz)
      have hi₁_mem : i₁ ∈ Finset.Ico i m :=
        Finset.mem_Ico.mpr ⟨by simp [Fin.le_def, i₁], hi₁_lt_m⟩
      exact Or.inl ⟨⟨i₁, (Fin.ne_of_lt (by simp [Fin.lt_def, i₁])).symm, hIco_pol i₁ hi₁_mem⟩,
        ∑ j ∈ Finset.Ico i m, ‖u j‖ / ‖u i‖,
        one_lt_sum_norm_div hne (Fin.ne_of_lt (by simp [Fin.lt_def, i₁]))
          (Finset.mem_Ico.mpr ⟨le_rfl, hlt_im⟩) hi₁_mem, by
          rw [ofEdgeVectors_sub_of_le u hlt_im.le, sum_smul_of_polarAngle_eq hne i hIco_pol]⟩
    · push Not at hall; obtain ⟨j₀, hm, hj₀_neg⟩ := hall
      rw [ofEdgeVectors_sub_of_le_eq_neg_compl hsum hlt_im.le, map_neg, map_sum, neg_eq_zero] at hz
      have hcomp_nonpos := compl_Ico_areaForm_nonpos_of_neg hne hmono
        (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2 hj₀_neg
      have hlt_j₀ := (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le (hne i) (hne j₀)
        (hmono (Finset.mem_Ico.mp hm).1)).mp hj₀_neg
      have hm_neg := (stdPlaneOrientation_areaForm_neg_iff_of_polarAngle_le (hne i) (hne m)
        (hmono hlt_im.le)).mpr (by linarith [hmono (Finset.mem_Ico.mp hm).2.le])
      linarith [sum_neg_of_nonpos hcomp_nonpos ⟨m, by simp [Finset.mem_Ico], hm_neg⟩]

private lemma ofEdgeVectors_eq_zero_or_finRotate_of_sub_eq_smul {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0)
    (hmono : Monotone (fun i ↦ polarAngle (u i)))
    (hnoncol : ∃ a b, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0) {i m : Fin n} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hsub : ofEdgeVectors u m - ofEdgeVectors u i = s • u i)
    (hz : stdPlaneOrientation.areaForm (u i) (ofEdgeVectors u m - ofEdgeVectors u i) = 0) :
    m = i ∨ m = finRotate n i := by
  rcases ofEdgeVectors_sub_eq_of_areaForm_eq_zero hne hsum hmono hnoncol hz with
    h | h | ⟨_, c, _, hc⟩ | ⟨_, _, c, _, hc⟩ <;> [exact Or.inl h; exact Or.inr h;
      (exfalso; rw [hsub] at hc; linarith [smul_injective_coeff (hne i) hc, hs.2]);
      (exfalso; rw [hsub] at hc; linarith [smul_injective_coeff (hne i) hc, hs.1])]

/-- **Weakly positively convex reconstruction**: sorting nonzero, zero-sum planar vectors by
`Polygon.polarAngle` yields a weakly positively convex polygon. -/
theorem ofEdgeVectors_isWeaklyPosConvex {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i : Fin n, u i ≠ 0)
    (hsum : ∑ i : Fin n, u i = 0) (hmono : Monotone (fun i ↦ polarAngle (u i))) :
    (ofEdgeVectors u).IsWeaklyPosConvex stdPlaneOrientation := ⟨ofEdgeVectors_hasNondegenerateEdges
  hsum hne, fun i k ↦ by
  rw [mem_closedEdgeHalfPlane_iff, ofEdgeVectors_edgeVec hsum, vsub_eq_sub]
  exact areaForm_ofEdgeVectors_sub_nonneg hne hsum hmono i k⟩

/-- **Simple-polygon reconstruction**: sorting nonzero, zero-sum, noncollinear planar vectors by
`Polygon.polarAngle` with `3 ≤ n` yields a simple polygon (`Polygon.IsSimple ℝ`). -/
theorem ofEdgeVectors_isSimple {n : ℕ} (hn : 3 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i : Fin n, u i ≠ 0)
    (hsum : ∑ i : Fin n, u i = 0) (hmono : Monotone (fun i ↦ polarAngle (u i)))
    (hnoncol : ∃ i j : Fin n, stdPlaneOrientation.areaForm (u i) (u j) ≠ 0) :
    (ofEdgeVectors u).IsSimple ℝ := by
  have _ : NeZero n := ⟨by omega⟩
  let poly := ofEdgeVectors u
  refine ⟨(ofEdgeVectors_isWeaklyPosConvex hne hsum hmono).hasNondegenerateEdges,
    fun i j x hij hxi hxj ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := hxi; obtain ⟨t, ht, hxt⟩ := hxj
  have hline_i : AffineMap.lineMap (poly i) (poly (finRotate n i)) s = poly i + s • u i := by
    rw [AffineMap.lineMap_apply_module', ← vsub_eq_sub, ← edgeVec_def, ofEdgeVectors_edgeVec hsum,
      add_comm]
  have hline_j : AffineMap.lineMap (poly j) (poly (finRotate n j)) t = poly j + t • u j := by
    rw [AffineMap.lineMap_apply_module', ← vsub_eq_sub, ← edgeVec_def, ofEdgeVectors_edgeVec hsum,
      add_comm]
  have hcomb : (1 - t) * stdPlaneOrientation.areaForm (u i) (poly j - poly i) +
      t * stdPlaneOrientation.areaForm (u i) (poly (finRotate n j) - poly i) = 0 := by
    have h0 : stdPlaneOrientation.areaForm (u i)
        (AffineMap.lineMap (poly j) (poly (finRotate n j)) t - poly i) = 0 := by
      rw [hxt, hline_i, add_sub_cancel_left, map_smul, stdPlaneOrientation.areaForm_apply_self,
        smul_zero]
    rw [AffineMap.lineMap_apply_module'] at h0
    have hsub : t • (poly (finRotate n j) - poly j) + poly j - poly i =
        (1 - t) • (poly j - poly i) + t • (poly (finRotate n j) - poly i) := by module
    rwa [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  have hnn_j := areaForm_ofEdgeVectors_sub_nonneg hne hsum hmono i j
  have hnn_jr := areaForm_ofEdgeVectors_sub_nonneg hne hsum hmono i (finRotate n j)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hz_j : stdPlaneOrientation.areaForm (u i) (poly j - poly i) = 0 := by simpa using hcomb
    have hsub_j : poly j - poly i = s • u i :=
      (eq_sub_of_add_eq' (by rw [← hline_i, ← hxt, hline_j, zero_smul, add_zero])).symm
    rcases ofEdgeVectors_eq_zero_or_finRotate_of_sub_eq_smul hne hsum hmono hnoncol hs hsub_j hz_j
      with rfl | hrot
    · exact absurd rfl hij
    · exact Or.inl ⟨hrot, by rw [← hxt, AffineMap.lineMap_apply_zero]⟩
  rcases h1t.eq_or_lt with h1t0 | h1t_pos
  · have ht1 : t = 1 := by linarith
    subst ht1
    have hz_jr : stdPlaneOrientation.areaForm (u i) (poly (finRotate n j) - poly i) = 0 := by
      simpa using hcomb
    have hsub_jr : poly (finRotate n j) - poly i = s • u i :=
      (eq_sub_of_add_eq' (by rw [← hline_i, ← hxt, AffineMap.lineMap_apply_one])).symm
    rcases ofEdgeVectors_eq_zero_or_finRotate_of_sub_eq_smul hne hsum hmono hnoncol hs hsub_jr
      hz_jr with hji | hrot
    · exact Or.inr ⟨hji.symm, by rw [← hxt, AffineMap.lineMap_apply_one, hji]⟩
    · exact absurd ((finRotate n).injective hrot).symm hij
  exfalso
  have hz_j : stdPlaneOrientation.areaForm (u i) (poly j - poly i) = 0 := by nlinarith
  have hz_jr : stdPlaneOrientation.areaForm (u i) (poly (finRotate n j) - poly i) = 0 := by
    nlinarith
  have harea_ij : stdPlaneOrientation.areaForm (u i) (u j) = 0 := by
    rw [← ofEdgeVectors_edgeVec hsum j, edgeVec_def, vsub_eq_sub,
      show poly (finRotate n j) - poly j =
        (poly (finRotate n j) - poly i) - (poly j - poly i) by abel,
      map_sub, hz_jr, hz_j, sub_zero]
  let r : ℝ := ‖u j‖ / ‖u i‖
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr (hne j)) (norm_pos_iff.mpr (hne i))
  rcases (stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i) (hne j)).mp harea_ij
    with hsame | hopp
  · have huj_pos : u j = r • u i := eq_norm_div_norm_smul_of_polarAngle_eq (hne i) (hne j) hsame
    have hxj_eq : poly i + s • u i = poly j + t • u j := by
      rw [← hline_i, ← hline_j]; exact hxt.symm
    have hs_of : ∀ c : ℝ, poly j - poly i = c • u i → s = c + t * r := fun c hsub ↦
      smul_injective_coeff (hne i) <| by
        calc s • u i = (poly j - poly i) + t • u j := by rw [eq_sub_of_add_eq' hxj_eq]; abel
          _ = (c + t * r) • u i := by rw [hsub, huj_pos, smul_smul, add_smul]
    rcases ofEdgeVectors_sub_eq_of_areaForm_eq_zero hne hsum hmono hnoncol hz_j with
      rfl | hrot | ⟨_, c₁, hc1, hsub_j⟩ | ⟨_, hji_lt, c₁, hc0, hsub_j⟩
    · exact hij rfl
    · have := hs_of 1 (by rw [one_smul, hrot, ← vsub_eq_sub, ← edgeVec_def,
        ofEdgeVectors_edgeVec hsum])
      nlinarith [hs.2]
    · have := hs_of c₁ hsub_j; nlinarith [hs.2]
    · have hj_lt_n : j.val + 1 < n := Nat.lt_of_le_of_lt (Fin.lt_def.mp hji_lt) i.isLt
      let j' : Fin n := ⟨j.val + 1, hj_lt_n⟩
      have hrot_j : finRotate n j = j' := Fin.ext (Fin.coe_finRotate_of_add_one_lt hj_lt_n)
      have hj'i : j' ≤ i := Fin.le_def.mpr hji_lt
      have := hs_of c₁ hsub_j
      have hc1r_nonpos : c₁ + r ≤ 0 := by
        have hsum_j' : (c₁ + r) • u i = -(poly i - poly j') := by
          rw [add_smul, ← hsub_j, ← huj_pos, ← ofEdgeVectors_edgeVec hsum j, edgeVec_def,
            vsub_eq_sub, hrot_j]; abel
        have hIco_nn : 0 ≤ ∑ l ∈ Finset.Ico j' i, ⟪u i, u l⟫ := Finset.sum_nonneg fun l hl ↦ by
          have hpol := le_antisymm (hmono (Finset.mem_Ico.mp hl).2.le) (hsame.trans_le (hmono
            ((show j ≤ j' from Fin.le_def.mpr (by simp [j'])).trans (Finset.mem_Ico.mp hl).1)))
          rw [eq_norm_div_norm_smul_of_polarAngle_eq (hne i) (hne l) hpol.symm,
            real_inner_smul_right, real_inner_self_eq_norm_sq]
          exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
        have hdot : (c₁ + r) * ‖u i‖ ^ 2 = -∑ l ∈ Finset.Ico j' i, ⟪u i, u l⟫ := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, hsum_j', inner_neg_right,
            ofEdgeVectors_sub_of_le u hj'i, inner_sum]
        have hnorm_pos : 0 < ‖u i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hne i))
        nlinarith
      nlinarith [hs.1]
  · have huj_neg : u j = (-r) • u i := by
      simpa [r, neg_smul] using eq_neg_norm_div_norm_smul_of_polarAngle_opp (hne i) (hne j) hopp
    have hvert_zero : ∀ k : Fin n, stdPlaneOrientation.areaForm (u i) (poly k - poly i) = 0 :=
      fun k ↦ by
        have hk_i := areaForm_ofEdgeVectors_sub_nonneg hne hsum hmono i k
        have hk_j := areaForm_ofEdgeVectors_sub_nonneg hne hsum hmono j k
        have hsub_jk : poly k - poly j = (poly k - poly i) - (poly j - poly i) := by abel
        rw [huj_neg, hsub_jk, map_smul, LinearMap.smul_apply, map_sub, hz_j, sub_zero,
          smul_eq_mul] at hk_j; nlinarith
    obtain ⟨q, hq⟩ := exists_areaForm_ne_zero_at hne hnoncol i; apply hq
    rw [← ofEdgeVectors_edgeVec hsum q, edgeVec_def, vsub_eq_sub,
      show poly (finRotate n q) - poly q =
        (poly (finRotate n q) - poly i) - (poly q - poly i) by abel,
      map_sub, hvert_zero (finRotate n q), hvert_zero q, sub_zero]

/-- **Strictly positively convex reconstruction**: sorting nonzero, zero-sum planar vectors with
`3 ≤ n` by strictly increasing `Polygon.polarAngle` yields a strictly positively convex polygon. -/
theorem ofEdgeVectors_isStrictlyPosConvex {n : ℕ} (hn : 3 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin 2)} (hne : ∀ i : Fin n, u i ≠ 0)
    (hsum : ∑ i : Fin n, u i = 0) (hstrict : StrictMono (fun i ↦ polarAngle (u i))) :
    (ofEdgeVectors u).IsStrictlyPosConvex stdPlaneOrientation := by
  have hnoncol : ∃ a b : Fin n, stdPlaneOrientation.areaForm (u a) (u b) ≠ 0 := by
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    by_contra hall; push Not at hall
    have h012 : ∀ q : Fin n, polarAngle (u i₀) = polarAngle (u q) ∨
        polarAngle (u q) = polarAngle (u i₀) + π ∨
        polarAngle (u i₀) = polarAngle (u q) + π := fun q ↦
      (stdPlaneOrientation_areaForm_eq_zero_iff_polarAngle (hne i₀) (hne q)).mp (hall i₀ q)
    have h01 := hstrict (show i₀ < i₁ by simp [Fin.lt_def, i₀, i₁])
    have h12 := hstrict (show i₁ < i₂ by simp [Fin.lt_def, i₁, i₂])
    rcases h012 i₁ with h | h | h <;> rcases h012 i₂ with h' | h' | h' <;> linarith
  refine ⟨hn, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, ofEdgeVectors_edgeVec hsum, vsub_eq_sub]
  refine (areaForm_ofEdgeVectors_sub_nonneg hne hsum hstrict.monotone i k).lt_of_ne' fun hz ↦ ?_
  rcases ofEdgeVectors_sub_eq_of_areaForm_eq_zero hne hsum hstrict.monotone hnoncol hz with
    rfl | rfl | ⟨⟨j, hj, hpol⟩, _⟩ | ⟨⟨j, hj, hpol⟩, _⟩
  · exact hki rfl
  · exact hkr rfl
  · exact hj (hstrict.injective hpol)
  · exact hj (hstrict.injective hpol)

end AngleSortedReconstruction

/-! ### Section 4: Permutation Sorting and Maehara's Lattice Polygon Theorems -/

section PermutationAndMaehara

private lemma edgeVec_mem_of_vertexSet_subset (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hvert : poly.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2)))) (j : Fin n) :
    poly.edgeVec j ∈ L := by
  rw [edgeVec_def, vsub_eq_sub]
  exact L.sub_mem (hvert (poly.apply_mem_vertexSet _)) (hvert (poly.apply_mem_vertexSet _))

private lemma edgeVec_ne_zero_of_hasNondegenerateEdges {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hnd : poly.HasNondegenerateEdges) (j : Fin n) :
    poly.edgeVec j ≠ 0 := fun h0 ↦
  hnd j (by rw [edgeVec_def, vsub_eq_zero_iff_eq] at h0; exact h0.symm)

private lemma mem_of_mem_closure_range {n : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    {e : Fin n → EuclideanSpace ℝ (Fin 2)} (he : ∀ i, e i ∈ L) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ AddSubgroup.closure (Set.range e)) : v ∈ L :=
  (AddSubgroup.closure_le L).mpr (Set.range_subset_iff.mpr he) hv

/-- **Zero-sum planar collinearity equivalence**: when `∑ i, e i = 0`, the vectors `e` are
non-collinear (`¬ Polygon.IsPlanarCollinear`) iff `stdPlaneOrientation.areaForm (e a) (e b) ≠ 0`
for some `a, b : Fin n`. -/
theorem not_isPlanarCollinear_iff_exists_areaForm_ne_zero_of_sum_eq_zero {n : ℕ}
    (e : Fin n → EuclideanSpace ℝ (Fin 2)) (hsum : ∑ i : Fin n, e i = 0) :
    ¬ Polygon.IsPlanarCollinear (fun i ↦ WithLp.ofLp (e i)) ↔
      ∃ a b : Fin n, stdPlaneOrientation.areaForm (e a) (e b) ≠ 0 := by
  rw [Polygon.isPlanarCollinear_iff]
  refine ⟨fun hncol ↦ ?_, fun ⟨a, b, hab⟩ ⟨A, B, C, hAB, hline⟩ ↦ ?_⟩
  · by_contra hall; push Not at hall
    apply hncol
    by_cases h0 : ∀ i : Fin n, e i = 0
    · exact ⟨1, 0, 0, Or.inl one_ne_zero, fun i ↦ by simp [h0 i]⟩
    · push Not at h0; obtain ⟨i₀, hi₀⟩ := h0
      refine ⟨-(e i₀).ofLp 1, (e i₀).ofLp 0, 0, ?_, fun j ↦ ?_⟩
      · by_contra hboth; push Not at hboth
        exact hi₀ (by ext c; fin_cases c <;> simp_all)
      · have h := hall i₀ j
        rw [stdPlaneOrientation_areaForm_apply] at h
        linarith
  · have hn0 : n ≠ 0 := by rintro rfl; exact a.elim0
    have hsumC : (n : ℝ) * C = 0 := by
      have hs0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsum
      have hs1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hsum
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hs0 hs1
      have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hline i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs0, hs1, mul_zero, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
      exact htot
    have hC0 : C = 0 := (mul_eq_zero.mp hsumC).resolve_left (Nat.cast_ne_zero.mpr hn0)
    have ha := hline a; have hb := hline b
    rw [hC0, add_zero] at ha hb
    rw [stdPlaneOrientation_areaForm_apply] at hab
    rcases hAB with hA | hB
    · apply hab; apply mul_left_cancel₀ hA
      linear_combination (e b).ofLp 1 * ha - (e a).ofLp 1 * hb
    · apply hab; apply mul_left_cancel₀ hB
      linear_combination -(e b).ofLp 0 * ha + (e a).ofLp 0 * hb

/-- Every simple, weakly positively convex planar polygon (`3 ≤ n`) is positively oriented in `ℂ`
and has `poly.signedArea stdPlaneOrientation = volume.real poly.enclosedRegion > 0`. -/
theorem IsWeaklyPosConvex.isPositivelyOriented_and_signedArea_eq {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hwp : poly.IsWeaklyPosConvex stdPlaneOrientation) (hs : poly.IsSimple ℝ) :
    (poly.map planeToComplexL2).IsPositivelyOriented ∧
      poly.signedArea stdPlaneOrientation = volume.real poly.enclosedRegion ∧
      0 < volume.real poly.enclosedRegion := by
  have _ : NeZero n := ⟨by omega⟩
  have harea_nn : 0 ≤ poly.signedArea stdPlaneOrientation := by
    let i₀ : Fin n := ⟨0, by omega⟩
    rw [poly.signedArea_eq_sum_vertex stdPlaneOrientation i₀]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hv : poly (finRotate n i) -ᵥ poly i₀ = poly.edgeVec i + (poly i -ᵥ poly i₀) := by
      rw [edgeVec_def, vsub_add_vsub_cancel]
    rw [hv, map_add, stdPlaneOrientation.areaForm_apply_self, add_zero,
      stdPlaneOrientation.areaForm_swap, ← neg_vsub_eq_vsub_rev (poly i₀) (poly i), map_neg,
      neg_neg]
    exact mem_closedEdgeHalfPlane_iff.mp (hwp.vertex_mem_closedEdgeHalfPlane i i₀)
  have hposC : (poly.map planeToComplexL2).IsPositivelyOriented := by
    rcases hs.map_planeToComplexL2.isPositivelyOriented_or_reverse with hpos | hrev
    · exact hpos
    · exfalso
      have hrev_eq : poly.reverse.map planeToComplexL2 = (poly.map planeToComplexL2).reverse :=
        Polygon.ext fun i ↦ by rw [Polygon.map_apply, Polygon.reverse_apply, Polygon.reverse_apply,
          Polygon.map_apply]
      have hrev' : (poly.reverse.map planeToComplexL2).IsPositivelyOriented := hrev_eq ▸ hrev
      have hpos_rev := hs.reverse.signedArea_pos_of_isPositivelyOriented hrev'
      rw [poly.signedArea_reverse] at hpos_rev
      linarith
  exact ⟨hposC, (hs.measureReal_enclosedRegion_eq_signedArea_of_isPositivelyOriented hposC).symm,
    hs.measureReal_enclosedRegion_pos⟩

/-- **Vector-reconstruction theorem**: any `n ≥ 3` nonzero, zero-sum, noncollinear planar vectors
`e` admit a permutation `σ` sorting them in non-decreasing `polarAngle` order such that
`poly = ofEdgeVectors (e ∘ σ)` is weakly positively convex, simple, positively oriented, starts at
`0`, has edge vectors `e ∘ σ`, vertices in `AddSubgroup.closure (Set.range e)`, and
`poly.signedArea stdPlaneOrientation = volume.real poly.enclosedRegion > 0`. -/
theorem exists_polygon_of_edgeVectors {n : ℕ} (hn : 3 ≤ n)
    (e : Fin n → EuclideanSpace ℝ (Fin 2)) (hne : ∀ i : Fin n, e i ≠ 0)
    (hsum : ∑ i : Fin n, e i = 0)
    (hnoncol : ∃ i j : Fin n, stdPlaneOrientation.areaForm (e i) (e j) ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin n)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      Monotone (fun i ↦ polarAngle (e (σ i))) ∧
      poly ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin n, poly.edgeVec i = e (σ i)) ∧
      (∀ k : Fin n, poly k ∈ AddSubgroup.closure (Set.range e)) ∧
      poly.IsWeaklyPosConvex stdPlaneOrientation ∧ poly.IsSimple ℝ ∧
      (poly.map planeToComplexL2).IsPositivelyOriented ∧
      poly.signedArea stdPlaneOrientation = volume.real poly.enclosedRegion ∧
      0 < volume.real poly.enclosedRegion := by
  have _ : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ polarAngle (e i))
  let u := e ∘ σ
  have husum : ∑ i : Fin n, u i = 0 := (Equiv.sum_comp σ e).trans hsum
  obtain ⟨a, b, hab⟩ := hnoncol
  have hmono : Monotone (fun i ↦ polarAngle (e (σ i))) :=
    Tuple.monotone_sort (fun i ↦ polarAngle (e i))
  have hwp := ofEdgeVectors_isWeaklyPosConvex (fun i ↦ hne (σ i)) husum hmono
  have hs := ofEdgeVectors_isSimple hn (fun i ↦ hne (σ i)) husum hmono
    ⟨σ.symm a, σ.symm b, by simpa [u] using hab⟩
  obtain ⟨hposC, harea, hvol⟩ := hwp.isPositivelyOriented_and_signedArea_eq hn hs
  exact ⟨σ, ofEdgeVectors u, hmono, ofEdgeVectors_zero u, fun i ↦ ofEdgeVectors_edgeVec husum i,
    fun k ↦ ofEdgeVectors_mem_addSubgroup (AddSubgroup.closure (Set.range e))
      (fun i ↦ AddSubgroup.subset_closure (Set.mem_range_self (σ i))) k,
    hwp, hs, hposC, harea, hvol⟩

/-- Equilateral specialization of `Polygon.exists_polygon_of_edgeVectors`. -/
theorem exists_polygon_of_edgeVectors_equilateral {n : ℕ} (hn : 3 ≤ n)
    (e : Fin n → EuclideanSpace ℝ (Fin 2)) (hne : ∀ i : Fin n, e i ≠ 0)
    (hsum : ∑ i : Fin n, e i = 0)
    (hnoncol : ∃ i j : Fin n, stdPlaneOrientation.areaForm (e i) (e j) ≠ 0)
    (hnorm : ∀ i j : Fin n, ‖e i‖ = ‖e j‖) :
    ∃ (σ : Equiv.Perm (Fin n)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      poly ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin n, poly.edgeVec i = e (σ i)) ∧
      (∀ k : Fin n, poly k ∈ AddSubgroup.closure (Set.range e)) ∧ poly.IsEquilateral ∧
      poly.HasNondegenerateEdges ∧ poly.IsWeaklyPosConvex stdPlaneOrientation ∧
      poly.IsSimple ℝ := by
  obtain ⟨σ, poly, _, h0, hedge, hmem, hwp, hs, _, _, _⟩ :=
    exists_polygon_of_edgeVectors hn e hne hsum hnoncol
  refine ⟨σ, poly, h0, hedge, hmem, fun i j ↦ ?_, hs.hasNondegenerateEdges, hwp, hs⟩
  simp only [edgeLength_eq_norm_edgeVec, hedge]; exact hnorm (σ i) (σ j)

/-- **Strictly positively convex reconstruction (distinct polar angles)**: any `n ≥ 3` nonzero,
zero-sum planar vectors `e` with pairwise distinct `Polygon.polarAngle` admit a permutation `σ`
sorting them strictly by `polarAngle` into a strictly positively convex, simple polygon. -/
theorem exists_polygon_of_edgeVectors_injective_polarAngle {n : ℕ} (hn : 3 ≤ n)
    (e : Fin n → EuclideanSpace ℝ (Fin 2)) (hne : ∀ i : Fin n, e i ≠ 0)
    (hsum : ∑ i : Fin n, e i = 0) (hinj : Function.Injective (fun i ↦ polarAngle (e i))) :
    ∃ (σ : Equiv.Perm (Fin n)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      StrictMono (fun i ↦ polarAngle (e (σ i))) ∧
      poly ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin n, poly.edgeVec i = e (σ i)) ∧
      (∀ k : Fin n, poly k ∈ AddSubgroup.closure (Set.range e)) ∧
      poly.IsStrictlyPosConvex stdPlaneOrientation ∧ poly.IsSimple ℝ := by
  have _ : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ polarAngle (e i))
  let u := e ∘ σ
  have husum : ∑ i : Fin n, u i = 0 := (Equiv.sum_comp σ e).trans hsum
  have hstrict : StrictMono (fun i ↦ polarAngle (u i)) :=
    (Tuple.monotone_sort (fun i ↦ polarAngle (e i))).strictMono_of_injective (hinj.comp σ.injective)
  have hconv := ofEdgeVectors_isStrictlyPosConvex hn (fun i ↦ hne (σ i)) husum hstrict
  exact ⟨σ, ofEdgeVectors u, hstrict, ofEdgeVectors_zero u, fun i ↦ ofEdgeVectors_edgeVec husum i,
    fun k ↦ ofEdgeVectors_mem_addSubgroup (AddSubgroup.closure (Set.range e))
      (fun i ↦ AddSubgroup.subset_closure (Set.mem_range_self (σ i))) k,
    hconv, hconv.isSimple⟩

/-- Strictly convex specialization of `Polygon.exists_polygon_of_edgeVectors`: injective
equal-norm vectors yield a strictly positively convex, simple, equilateral polygon. -/
theorem exists_polygon_of_edgeVectors_strictlyPosConvex {n : ℕ} (hn : 3 ≤ n)
    (e : Fin n → EuclideanSpace ℝ (Fin 2)) (hne : ∀ i : Fin n, e i ≠ 0)
    (hsum : ∑ i : Fin n, e i = 0) (hinj : Function.Injective e)
    (hnorm : ∀ i j : Fin n, ‖e i‖ = ‖e j‖) :
    ∃ (σ : Equiv.Perm (Fin n)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      poly ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin n, poly.edgeVec i = e (σ i)) ∧
      (∀ k : Fin n, poly k ∈ AddSubgroup.closure (Set.range e)) ∧ poly.IsEquilateral ∧
      poly.HasNondegenerateEdges ∧ poly.IsStrictlyPosConvex stdPlaneOrientation ∧
      poly.IsSimple ℝ := by
  have hpinj : Function.Injective (fun i ↦ polarAngle (e i)) := fun i j hij ↦ by
    obtain ⟨r, hr, hrel⟩ := (polarAngle_eq_polarAngle_iff (hne i) (hne j)).mp hij
    have hr1 : r = 1 := by
      have hnorm_eq := congrArg norm hrel
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnorm j i] at hnorm_eq
      exact (mul_eq_right₀ (norm_ne_zero_iff.mpr (hne i))).mp hnorm_eq.symm
    rw [hr1, one_smul] at hrel; exact hinj hrel.symm
  obtain ⟨σ, poly, _, h0, hedge, hmem, hconv, hs⟩ :=
    exists_polygon_of_edgeVectors_injective_polarAngle hn e hne hsum hpinj
  refine ⟨σ, poly, h0, hedge, hmem, fun i j ↦ ?_,
    hconv.isWeaklyPosConvex.hasNondegenerateEdges, hconv, hs⟩
  simp only [edgeLength_eq_norm_edgeVec, hedge]; exact hnorm (σ i) (σ j)

/-- Every simple planar polygon in `EuclideanSpace ℝ (Fin 2)` with `3 ≤ n` has two edge vectors
with nonzero `stdPlaneOrientation.areaForm`. -/
theorem IsSimple.exists_ne_zero_areaForm {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hs : poly.IsSimple ℝ) :
    ∃ i j : Fin n, stdPlaneOrientation.areaForm (poly.edgeVec i) (poly.edgeVec j) ≠ 0 := by
  have _ : NeZero n := ⟨by omega⟩
  by_contra hall; push Not at hall
  have hpos := hs.measureReal_enclosedRegion_pos
  rw [hs.measureReal_enclosedRegion_eq_abs_signedArea] at hpos
  have hzero : poly.signedArea stdPlaneOrientation = 0 := by
    rw [poly.signedArea_eq_sum_vsub_edge stdPlaneOrientation (poly 0)]
    refine mul_eq_zero_of_right 2⁻¹ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [← sum_Iio_edgeVec poly j, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hall i j
  rw [hzero, abs_zero] at hpos; exact lt_irrefl 0 hpos

/-- Every strictly positively convex polygon has pairwise distinct directed edge vectors. -/
theorem IsStrictlyPosConvex.edgeVec_injective {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) [Fact (finrank ℝ E = 2)] {poly : Polygon P n}
    (h : poly.IsStrictlyPosConvex o) :
    Function.Injective poly.edgeVec := by
  intro i j heq; by_contra hne
  by_cases hjr : j = finRotate n i
  · have := h.areaForm_edgeVec_pos i; rw [← hjr, heq, o.areaForm_apply_self] at this; linarith
  by_cases hir : i = finRotate n j
  · have := h.areaForm_edgeVec_pos j; rw [← hir, heq, o.areaForm_apply_self] at this; linarith
  have hi := mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane i j (Ne.symm hne) hjr)
  have hj := mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane j i hne hir)
  rw [← heq, ← neg_vsub_eq_vsub_rev (poly j) (poly i), map_neg] at hj; linarith

/-- **Maehara `+ 2` lattice extension**: any simple equilateral `n`-gon (`3 ≤ n`) with vertices
in `L` extends to a weakly positively convex, simple, equilateral `(n + 2)`-gon in `L`. -/
theorem exists_equilateral_add_two_of_mem_addSubgroup
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hvert : poly.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))))
    (heq : poly.IsEquilateral) (hs : poly.IsSimple ℝ) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2),
      poly'.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      poly'.IsEquilateral ∧ poly'.HasNondegenerateEdges ∧
      poly'.IsWeaklyPosConvex stdPlaneOrientation ∧ poly'.IsSimple ℝ ∧
      ∀ (i : Fin (n + 2)) (j : Fin n), poly'.edgeLength i = poly.edgeLength j := by
  let i₀ : Fin n := ⟨0, by omega⟩; let v := poly.edgeVec i₀
  let e : Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := Fin.snoc (Fin.snoc poly.edgeVec v) (-v)
  have hv_mem : v ∈ L := edgeVec_mem_of_vertexSet_subset L hvert i₀
  have he_mem : ∀ i : Fin (n + 2), e i ∈ L := Fin.lastCases (by simpa [e] using L.neg_mem hv_mem)
    (Fin.lastCases (by simpa [e] using hv_mem)
      (fun j ↦ by simpa [e] using edgeVec_mem_of_vertexSet_subset L hvert j))
  have hedge_ne := edgeVec_ne_zero_of_hasNondegenerateEdges hs.hasNondegenerateEdges
  have he_ne : ∀ i : Fin (n + 2), e i ≠ 0 := Fin.lastCases
    (by simpa [e] using neg_ne_zero.mpr (hedge_ne i₀))
    (Fin.lastCases (by simpa [e] using hedge_ne i₀) (fun j ↦ by simpa [e] using hedge_ne j))
  have he_sum : ∑ i : Fin (n + 2), e i = 0 := by
    dsimp [e]; rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, poly.sum_edgeVec, zero_add, add_neg_cancel]
  have he_v : ∀ i : Fin (n + 2), ‖e i‖ = ‖v‖ := Fin.lastCases (by simp [e])
    (Fin.lastCases (by simp [e]) fun k ↦ by
      simp only [e, Fin.snoc_castSucc, ← edgeLength_eq_norm_edgeVec, v]; exact heq k i₀)
  obtain ⟨a, b, hab⟩ := hs.exists_ne_zero_areaForm hn
  obtain ⟨σ, poly', _, hedge', hmem', heq', hnd', hwp', hs'⟩ :=
    exists_polygon_of_edgeVectors_equilateral (by omega : 3 ≤ n + 2) e he_ne he_sum
      ⟨a.castSucc.castSucc, b.castSucc.castSucc, by simpa [e] using hab⟩
      (fun i j ↦ by rw [he_v i, he_v j])
  refine ⟨poly', fun _ ⟨k, hk⟩ ↦ hk ▸ mem_of_mem_closure_range L he_mem (hmem' k),
    heq', hnd', hwp', hs', fun i j ↦ ?_⟩
  rw [edgeLength_eq_norm_edgeVec, hedge' i, he_v (σ i), ← edgeLength_eq_norm_edgeVec]
  exact heq i₀ j

private noncomputable def castPolygon {m m' : ℕ} (h : m = m')
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Polygon (EuclideanSpace ℝ (Fin 2)) m' :=
  ⟨fun i ↦ poly (i.cast h.symm)⟩

private lemma castPolygon_spec {m m' : ℕ} (h : m = m')
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    (castPolygon h poly).vertexSet = poly.vertexSet ∧
    ((castPolygon h poly).IsEquilateral ↔ poly.IsEquilateral) ∧
    ((castPolygon h poly).HasNondegenerateEdges ↔ poly.HasNondegenerateEdges) ∧
    ((castPolygon h poly).IsWeaklyPosConvex stdPlaneOrientation ↔
      poly.IsWeaklyPosConvex stdPlaneOrientation) ∧
    ((castPolygon h poly).IsSimple ℝ ↔ poly.IsSimple ℝ) ∧
    (∀ i : Fin m', (castPolygon h poly).edgeLength i = poly.edgeLength (i.cast h.symm)) := by
  subst h; exact ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ ↦ rfl⟩

/-- **Maehara `+ 2 * k` lattice extension**: for every `k : ℕ`, any simple equilateral `n`-gon
(`3 ≤ n`) in `L` gives a weakly positively convex, simple, equilateral `(n + 2 * k)`-gon in `L`. -/
theorem exists_equilateral_add_two_mul_of_mem_addSubgroup
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hvert : poly.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))))
    (heq : poly.IsEquilateral) (hs : poly.IsSimple ℝ) (k : ℕ) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2 * k),
      poly'.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      poly'.IsEquilateral ∧ poly'.HasNondegenerateEdges ∧
      poly'.IsWeaklyPosConvex stdPlaneOrientation ∧ poly'.IsSimple ℝ ∧
      ∀ (i : Fin (n + 2 * k)) (j : Fin n), poly'.edgeLength i = poly.edgeLength j := by
  induction k with
  | zero =>
    obtain ⟨σ, poly', _, hedge', hmem', heq', hnd', hwp', hs'⟩ :=
      exists_polygon_of_edgeVectors_equilateral hn poly.edgeVec
        (edgeVec_ne_zero_of_hasNondegenerateEdges hs.hasNondegenerateEdges) poly.sum_edgeVec
        (hs.exists_ne_zero_areaForm hn) (fun i j ↦ by simp [← edgeLength_eq_norm_edgeVec, heq i j])
    exact ⟨poly', fun _ ⟨k, hk⟩ ↦ hk ▸ mem_of_mem_closure_range L
      (edgeVec_mem_of_vertexSet_subset L hvert) (hmem' k), heq', hnd', hwp', hs', fun i j ↦ by
        rw [edgeLength_eq_norm_edgeVec, hedge' i, ← edgeLength_eq_norm_edgeVec]; exact heq (σ i) j⟩
  | succ k ih =>
    obtain ⟨polyₖ, hvertₖ, heqₖ, _, _, hsₖ, hlenₖ⟩ := ih
    obtain ⟨poly', hvert', heq', hnd', hwp', hs', hlen'⟩ :=
      exists_equilateral_add_two_of_mem_addSubgroup L (by omega) hvertₖ heqₖ hsₖ
    have h_eq : (n + 2 * k) + 2 = n + 2 * (k + 1) := by omega
    obtain ⟨hvs, heq_iff, hnd_iff, hwp_iff, hs_iff, hlen_eq⟩ := castPolygon_spec h_eq poly'
    exact ⟨castPolygon h_eq poly', hvs ▸ hvert', heq_iff.mpr heq', hnd_iff.mpr hnd',
      hwp_iff.mpr hwp', hs_iff.mpr hs', fun i j ↦ by
        rw [hlen_eq i]
        exact (hlen' (i.cast h_eq.symm) ⟨0, by omega⟩).trans (hlenₖ ⟨0, by omega⟩ j)⟩

/-- **Maehara's theorem (strictly convex case)**: `L ≤ ℝ²` admits a strictly positively convex
equilateral `n`-gon (`3 ≤ n`) iff there exist `n` pairwise distinct nonzero equal-norm vectors in
`L` summing to `0`. -/
theorem maehara_convex_equilateral_iff_exists_vectors
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 3 ≤ n) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      poly.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      poly.IsEquilateral ∧ poly.IsStrictlyPosConvex stdPlaneOrientation) ↔
    (∃ e : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin n, e i ∈ L) ∧ (∀ i : Fin n, e i ≠ 0) ∧ (∑ i : Fin n, e i = 0) ∧
      Function.Injective e ∧ (∀ i j : Fin n, ‖e i‖ = ‖e j‖)) := by
  refine ⟨fun ⟨poly, hvert, heq, hconv⟩ ↦ ⟨poly.edgeVec, edgeVec_mem_of_vertexSet_subset L hvert,
      edgeVec_ne_zero_of_hasNondegenerateEdges hconv.isWeaklyPosConvex.hasNondegenerateEdges,
      poly.sum_edgeVec, IsStrictlyPosConvex.edgeVec_injective stdPlaneOrientation hconv,
      fun i j ↦ by simp [← edgeLength_eq_norm_edgeVec, heq i j]⟩,
    fun ⟨e, he_mem, hne, hsum, hinj, hnorm⟩ ↦ ?_⟩
  obtain ⟨_, poly, _, _, hmem, heq, _, hconv, _⟩ :=
    exists_polygon_of_edgeVectors_strictlyPosConvex hn e hne hsum hinj hnorm
  exact ⟨poly, fun _ ⟨k, hk⟩ ↦ hk ▸ mem_of_mem_closure_range L he_mem (hmem k), heq, hconv⟩

/-- **Maehara's theorem (weakly convex / simple case)**: `L ≤ ℝ²` admits a weakly positively
convex, simple, equilateral `n`-gon (`3 ≤ n`) iff there exist `n` nonzero noncollinear equal-norm
vectors in `L` summing to `0`. -/
theorem maehara_weaklyPosConvex_equilateral_iff_exists_vectors
    (L : AddSubgroup (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 3 ≤ n) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      poly.vertexSet ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧ poly.IsEquilateral ∧
      poly.IsWeaklyPosConvex stdPlaneOrientation ∧ poly.IsSimple ℝ) ↔
    (∃ e : Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin n, e i ∈ L) ∧ (∀ i : Fin n, e i ≠ 0) ∧ (∑ i : Fin n, e i = 0) ∧
      (∀ i j : Fin n, ‖e i‖ = ‖e j‖) ∧
      (∃ i j : Fin n, stdPlaneOrientation.areaForm (e i) (e j) ≠ 0)) := by
  refine ⟨fun ⟨poly, hvert, heq, hwp, hs⟩ ↦ ⟨poly.edgeVec, edgeVec_mem_of_vertexSet_subset L hvert,
      edgeVec_ne_zero_of_hasNondegenerateEdges hwp.hasNondegenerateEdges, poly.sum_edgeVec,
      fun i j ↦ by simp [← edgeLength_eq_norm_edgeVec, heq i j],
      hs.exists_ne_zero_areaForm hn⟩,
    fun ⟨e, he_mem, hne, hsum, hnorm, hnoncol⟩ ↦ ?_⟩
  obtain ⟨_, poly, _, _, hmem, heq, _, hwp, hs⟩ :=
    exists_polygon_of_edgeVectors_equilateral hn e hne hsum hnoncol hnorm
  exact ⟨poly, fun _ ⟨k, hk⟩ ↦ hk ▸ mem_of_mem_closure_range L he_mem (hmem k), heq, hwp, hs⟩

end PermutationAndMaehara

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `6`-tuple of unit integer-lattice edge vectors
`[(1,0), (1,0), (0,1), (-1,0), (-1,0), (0,-1)]`, generating the `2 × 1` subdivided lattice
rectangle. -/
noncomputable def latticeTwoByOneVecs : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[-1, 0], !₂[0, -1]]

/-- Definitional unfolding of `Polygon.latticeTwoByOneVecs`. -/
theorem latticeTwoByOneVecs_def :
    latticeTwoByOneVecs = ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[-1, 0], !₂[0, -1]] := rfl

private lemma polarAngle_unit_pos_x : polarAngle !₂[1, 0] = 0 := by
  have hz : planeToComplexL2 !₂[1, 0] = 1 := Complex.ext (by simp) (by simp)
  rw [polarAngle_def, hz, ccwAngle_self 1]

private lemma polarAngle_unit_pos_y : polarAngle !₂[0, 1] = π / 2 := by
  have hz : planeToComplexL2 !₂[0, 1] = Complex.I := Complex.ext (by simp) (by simp)
  rw [polarAngle_def, hz, ccwAngle_def, div_one, Complex.arg_I, ite_eq_left_iff]
  intro _; linarith [Real.pi_pos]

private lemma polarAngle_unit_neg_x : polarAngle !₂[-1, 0] = π := by
  have hz : planeToComplexL2 !₂[-1, 0] = -1 := Complex.ext (by simp) (by simp)
  rw [polarAngle_def, hz, ccwAngle_def, div_one, Complex.arg_neg_one, ite_eq_left_iff]
  intro _; linarith [Real.pi_pos]

private lemma polarAngle_unit_neg_y : polarAngle !₂[0, -1] = 3 * π / 2 := by
  have hz : planeToComplexL2 !₂[0, -1] = -Complex.I := Complex.ext (by simp) (by simp)
  rw [polarAngle_def, hz, ccwAngle_def, div_one, Complex.arg_neg_I]
  split_ifs <;> [linarith [Real.pi_pos]; ring]

/-- The `6`-gon reconstructed from `Polygon.latticeTwoByOneVecs` is equilateral, weakly positively
convex, and simple, while failing strict positive convexity. -/
theorem latticeTwoByOneVecs_witness :
    let poly := ofEdgeVectors latticeTwoByOneVecs
    poly.IsEquilateral ∧ poly.IsWeaklyPosConvex stdPlaneOrientation ∧ poly.IsSimple ℝ ∧
      ¬ poly.IsStrictlyPosConvex stdPlaneOrientation := by
  have h1 : ∀ i : Fin 6, ‖latticeTwoByOneVecs i‖ = 1 := fun i ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> norm_num [latticeTwoByOneVecs])
  have hne : ∀ i : Fin 6, latticeTwoByOneVecs i ≠ 0 := fun i h ↦ by
    have hi := h1 i; rw [h, norm_zero] at hi; norm_num at hi
  have hsum : ∑ i : Fin 6, latticeTwoByOneVecs i = 0 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_six, latticeTwoByOneVecs]
  have hmono : Monotone (fun i ↦ polarAngle (latticeTwoByOneVecs i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, latticeTwoByOneVecs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, polarAngle_unit_pos_x,
        polarAngle_unit_pos_y, polarAngle_unit_neg_x, polarAngle_unit_neg_y] at hij ⊢ <;>
      first | exact absurd hij (by decide) | linarith [Real.pi_pos]
  refine ⟨ofEdgeVectors_isEquilateral hsum (fun i j ↦ by rw [h1 i, h1 j]),
    ofEdgeVectors_isWeaklyPosConvex hne hsum hmono,
    ofEdgeVectors_isSimple (by omega) hne hsum hmono ⟨0, 2, by norm_num [latticeTwoByOneVecs]⟩,
    fun hconv ↦ ?_⟩
  have h01 : (ofEdgeVectors latticeTwoByOneVecs).edgeVec 0 =
      (ofEdgeVectors latticeTwoByOneVecs).edgeVec 1 := by
    rw [ofEdgeVectors_edgeVec hsum, ofEdgeVectors_edgeVec hsum]; rfl
  exact absurd ((hconv.edgeVec_injective) h01) (by decide)

/-- Collinear `4`-tuple `[(1,0), (1,0), (-1,0), (-1,0)]` of unit vectors summing to `0`. -/
noncomputable def collinearFourVecs : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 0], !₂[-1, 0], !₂[-1, 0]]

/-- Definitional unfolding of `Polygon.collinearFourVecs`. -/
theorem collinearFourVecs_def :
    collinearFourVecs = ![!₂[1, 0], !₂[1, 0], !₂[-1, 0], !₂[-1, 0]] := rfl

/-- Sharpness of the noncollinearity hypothesis in `Polygon.ofEdgeVectors_isSimple`:
`Polygon.collinearFourVecs` consists of nonzero unit vectors summing to `0` in nondecreasing
`polarAngle` order, so `ofEdgeVectors collinearFourVecs` is equilateral and weakly positively
convex, yet fails `Polygon.IsSimple ℝ`. -/
theorem collinearFourVecs_not_isSimple :
    let poly := ofEdgeVectors collinearFourVecs
    poly.IsEquilateral ∧ poly.IsWeaklyPosConvex stdPlaneOrientation ∧ ¬ poly.IsSimple ℝ := by
  have h1 : ∀ i : Fin 4, ‖collinearFourVecs i‖ = 1 := fun i ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> norm_num [collinearFourVecs])
  have hne : ∀ i : Fin 4, collinearFourVecs i ≠ 0 := fun i h ↦ by
    have hi := h1 i; rw [h, norm_zero] at hi; norm_num at hi
  have hsum : ∑ i : Fin 4, collinearFourVecs i = 0 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_four, collinearFourVecs]
  have hmono : Monotone (fun i ↦ polarAngle (collinearFourVecs i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, collinearFourVecs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, polarAngle_unit_pos_x,
        polarAngle_unit_neg_x] at hij ⊢ <;>
      first | exact absurd hij (by decide) | linarith [Real.pi_pos]
  refine ⟨ofEdgeVectors_isEquilateral hsum (fun i j ↦ by rw [h1 i, h1 j]),
    ofEdgeVectors_isWeaklyPosConvex hne hsum hmono, fun hs ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := hs.exists_ne_zero_areaForm (by decide)
  rw [ofEdgeVectors_edgeVec hsum, ofEdgeVectors_edgeVec hsum,
    stdPlaneOrientation_areaForm_apply] at hij
  fin_cases i <;> fin_cases j <;> norm_num [collinearFourVecs] at hij

end Witnesses

end Polygon

