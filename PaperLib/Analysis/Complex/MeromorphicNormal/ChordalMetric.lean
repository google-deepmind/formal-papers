/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Chordal Metric, Reciprocal Involution, and Chordally Locally Uniform Convergence

This module extends the canonical spherical chordal distance `Complex.sphericalChordalDist` and
round-sphere homeomorphism `OnePoint.homeomorphSphere` on `OnePoint ℂ` with explicit coordinate
formulas, the global `2`-Lipschitz planar bound, the global holomorphic reciprocal involution
`z ↦ 1 / z` on `OnePoint ℂ` (`Complex.recipSphere`), and chordally locally uniform convergence
`Complex.TendstoChordallyOn` on subsets of `ℂ` together with its bridges to finite Euclidean
locally uniform convergence and locally uniform divergence to `∞`.

## Main declarations

* `Complex.sphericalChordalDist_le_two`, `Complex.sphericalChordalDist_coe_coe`,
  `Complex.sphericalChordalDist_coe_coe_le`, `Complex.lipschitzWith_homeomorphSphere_coe`,
  `Complex.sphericalChordalDist_coe_infty`: diameter bound, explicit chordal formulas, and global
  Lipschitz bound for `Complex.sphericalChordalDist` and `OnePoint.homeomorphSphere`.
* `Complex.recipSphere`, `Complex.contMDiff_recipSphere`, `Complex.mdifferentiable_recipSphere`,
  `Complex.sphericalChordalDist_recipSphere`: global holomorphic reciprocal involution `z ↦ 1 / z`
  on `OnePoint ℂ` acting as an exact chordal isometry.
* `Complex.TendstoChordallyOn`, `Complex.tendstoChordallyOn_iff_forall_isCompact`,
  `Complex.TendstoChordallyOn.tendstoLocallyUniformlyOn_affineChart`,
  `Complex.TendstoLocallyUniformlyOn.tendstoChordallyOn_coe`,
  `Complex.tendstoChordallyOn_infty_iff_forall_isCompact`,
  `Complex.TendstoChordallyOn.tendstoLocallyUniformlyOn_inv_affineChart`: chordally locally
  uniform convergence and bridges to finite and infinite limits.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979.
* J. L. Schiff, *Normal Families*, Universitext, Springer, 1993.
* Shahar Nevo, Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*,
  arXiv:1111.0841 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold NNReal

namespace Complex

/-! ### Section 1: Chordal distance formulas and the reciprocal involution -/

section RiemannSphere

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  ring

private lemma euclidean3_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

private lemma euclidean3_dist_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [dist_eq_norm]
  exact euclidean3_norm_sq (u - v)

private lemma norm_coe_homeomorphSphere (x : OnePoint ℂ) :
    ‖(OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (OnePoint.homeomorphSphere x).property

private lemma continuous_coe_homeomorphSphere :
    Continuous (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) :=
  continuous_subtypeVal.comp OnePoint.homeomorphSphere.continuous

private lemma coe_homeomorphSphere_coe (z : ℂ) :
    (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * z.re / (1 + ‖z‖ ^ 2), -(2 * z.im) / (1 + ‖z‖ ^ 2),
        (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)] := by
  ext i
  simp only [OnePoint.coe_homeomorphSphere, PiLp.toLp_apply, OnePoint.sphereCoords_coe,
    normSq_eq_norm_sq]
  fin_cases i <;> simp [div_eq_inv_mul]

private lemma coe_homeomorphSphere_infty :
    (OnePoint.homeomorphSphere (∞ : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by
  ext i
  simp only [OnePoint.coe_homeomorphSphere, PiLp.toLp_apply, OnePoint.sphereCoords_infty]

private lemma sphericalChordalDist_eq_dist_coe (x y : OnePoint ℂ) :
    sphericalChordalDist x y =
      dist (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere y : EuclideanSpace ℝ (Fin 3)) :=
  sphericalChordalDist_apply x y

/-- Strict positivity of `Complex.sphericalChordalDist` for distinct points of `OnePoint ℂ`. -/
theorem sphericalChordalDist_pos {x y : OnePoint ℂ} (h : x ≠ y) :
    0 < sphericalChordalDist x y :=
  lt_of_le_of_ne (sphericalChordalDist_nonneg x y)
    (Ne.symm (sphericalChordalDist_eq_zero_iff.not.mpr h))

/-- Every chordal distance on `OnePoint ℂ` is at most `2` (the diameter of the unit sphere). -/
theorem sphericalChordalDist_le_two (x y : OnePoint ℂ) : sphericalChordalDist x y ≤ 2 := by
  calc
    sphericalChordalDist x y =
        dist (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))
          (OnePoint.homeomorphSphere y : EuclideanSpace ℝ (Fin 3)) :=
      sphericalChordalDist_eq_dist_coe x y
    _ ≤ ‖(OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))‖ +
          ‖(OnePoint.homeomorphSphere y : EuclideanSpace ℝ (Fin 3))‖ :=
      dist_le_norm_add_norm _ _
    _ = 2 := by
      rw [norm_coe_homeomorphSphere, norm_coe_homeomorphSphere]
      norm_num

/-- **Exact chordal distance between finite points**:
`sphericalChordalDist z w = 2 * ‖z - w‖ / √((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))`. -/
theorem sphericalChordalDist_coe_coe (z w : ℂ) :
    sphericalChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have hz : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hw : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have hsq : sphericalChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ^ 2 =
      (2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))) ^ 2 := by
    rw [sphericalChordalDist_eq_dist_coe, euclidean3_dist_sq, coe_homeomorphSphere_coe,
      coe_homeomorphSphere_coe]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq_re_sq_add_im_sq (z - w),
      sub_re, sub_im]
    have hzr := norm_sq_eq_re_sq_add_im_sq z
    have hwr := norm_sq_eq_re_sq_add_im_sq w
    field_simp [hz, hw]
    rw [hzr, hwr]
    ring
  nlinarith [sphericalChordalDist_nonneg (z : OnePoint ℂ) (w : OnePoint ℂ),
    show 0 ≤ 2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) by positivity]

/-- The chordal distance between finite points is bounded by twice their Euclidean distance. -/
theorem sphericalChordalDist_coe_coe_le (z w : ℂ) :
    sphericalChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ≤ 2 * ‖z - w‖ := by
  rw [sphericalChordalDist_coe_coe]
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]
  have hsqrt : 1 ≤ Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    simpa using Real.sqrt_le_sqrt h1
  exact div_le_self (by positivity) hsqrt

/-- The inclusion `z ↦ (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))`
from `ℂ` into `ℝ³` is `2`-Lipschitz. -/
theorem lipschitzWith_homeomorphSphere_coe :
    LipschitzWith 2
      (fun z : ℂ ↦ (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    simpa [sphericalChordalDist_eq_dist_coe, dist_eq_norm] using sphericalChordalDist_coe_coe_le z w

/-- **Exact chordal distance from a finite point `z` to `∞`**:
`sphericalChordalDist z ∞ = 2 / √(1 + ‖z‖ ^ 2)`. -/
theorem sphericalChordalDist_coe_infty (z : ℂ) :
    sphericalChordalDist (z : OnePoint ℂ) ∞ = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  have hz : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hsq : sphericalChordalDist (z : OnePoint ℂ) ∞ ^ 2 =
      (2 / Real.sqrt (1 + ‖z‖ ^ 2)) ^ 2 := by
    rw [sphericalChordalDist_eq_dist_coe, euclidean3_dist_sq, coe_homeomorphSphere_coe,
      coe_homeomorphSphere_infty]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hzr := norm_sq_eq_re_sq_add_im_sq z
    field_simp [hz]
    nlinarith [hzr]
  nlinarith [sphericalChordalDist_nonneg (z : OnePoint ℂ) ∞,
    show 0 ≤ 2 / Real.sqrt (1 + ‖z‖ ^ 2) by positivity]

/-- **Exact chordal distance from `∞` to a finite point `z`**:
`sphericalChordalDist ∞ z = 2 / √(1 + ‖z‖ ^ 2)`. -/
theorem sphericalChordalDist_infty_coe (z : ℂ) :
    sphericalChordalDist ∞ (z : OnePoint ℂ) = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [sphericalChordalDist_comm, sphericalChordalDist_coe_infty]

/-- Continuity of `x ↦ sphericalChordalDist x y` for fixed `y : OnePoint ℂ`. -/
theorem continuous_sphericalChordalDist_right (y : OnePoint ℂ) :
    Continuous (fun x : OnePoint ℂ ↦ sphericalChordalDist x y) := by
  simp_rw [sphericalChordalDist_apply]
  exact OnePoint.homeomorphSphere.continuous.dist continuous_const

/-- The global reciprocal involution `z ↦ 1 / z` on the Riemann sphere `OnePoint ℂ`, sending `∞` to
`0`, `0` to `∞`, and `z ≠ 0` to `z⁻¹`. -/
noncomputable def recipSphere (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) OnePoint.invChart.symm

theorem recipSphere_def (x : OnePoint ℂ) :
    recipSphere x = x.elim ((0 : ℂ) : OnePoint ℂ) OnePoint.invChart.symm := by
  rfl

@[simp, grind =]
theorem recipSphere_infty : recipSphere (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rfl

theorem recipSphere_coe (z : ℂ) : recipSphere (z : OnePoint ℂ) = OnePoint.invChart.symm z := by
  rfl

@[simp, grind =]
theorem recipSphere_zero : recipSphere ((0 : ℂ) : OnePoint ℂ) = ∞ :=
  OnePoint.invChart_symm_zero

@[simp]
theorem recipSphere_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    recipSphere (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) :=
  OnePoint.invChart_symm_of_ne_zero hz

@[simp, grind =]
theorem recipSphere_recipSphere (x : OnePoint ℂ) : recipSphere (recipSphere x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [hz]

/-- `Complex.recipSphere` is an involution on `OnePoint ℂ`. -/
theorem recipSphere_involutive : Involutive recipSphere :=
  recipSphere_recipSphere

/-- `Complex.recipSphere` is bijective. -/
theorem recipSphere_bijective : Bijective recipSphere :=
  recipSphere_involutive.bijective

@[simp]
theorem recipSphere_eq_infty_iff {x : OnePoint ℂ} :
    recipSphere x = ∞ ↔ x = ((0 : ℂ) : OnePoint ℂ) :=
  ⟨fun h ↦ by rw [← recipSphere_recipSphere x, h, recipSphere_infty],
    fun h ↦ by rw [h, recipSphere_zero]⟩

@[simp]
theorem recipSphere_eq_zero_iff {x : OnePoint ℂ} :
    recipSphere x = ((0 : ℂ) : OnePoint ℂ) ↔ x = ∞ :=
  ⟨fun h ↦ by rw [← recipSphere_recipSphere x, h, recipSphere_zero],
    fun h ↦ by rw [h, recipSphere_infty]⟩

@[simp, grind =]
theorem affineChart_recipSphere (x : OnePoint ℂ) :
    OnePoint.affineChart (recipSphere x) = OnePoint.invChart x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz <;> simp [recipSphere_coe, *]

@[simp, grind =]
theorem invChart_recipSphere (x : OnePoint ℂ) :
    OnePoint.invChart (recipSphere x) = OnePoint.affineChart x := by
  simpa using (affineChart_recipSphere (recipSphere x)).symm

/-- Reading `Complex.recipSphere x` in `OnePoint.affineChart` gives `(OnePoint.affineChart x)⁻¹`
at every point of `OnePoint ℂ` (including `0` and `∞`, where both sides equal `0`). -/
theorem affineChart_recipSphere_eq_inv (x : OnePoint ℂ) :
    OnePoint.affineChart (recipSphere x) = (OnePoint.affineChart x)⁻¹ := by
  rw [affineChart_recipSphere, ← OnePoint.inv_invChart, inv_inv]

open scoped ContDiff in
/-- `Complex.recipSphere` is complex-analytic on `OnePoint ℂ`. -/
theorem contMDiff_recipSphere : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω recipSphere := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    have hev : recipSphere =ᶠ[𝓝 (∞ : OnePoint ℂ)] ((↑) : ℂ → OnePoint ℂ) ∘ OnePoint.invChart := by
      filter_upwards [OnePoint.invChart.open_source.mem_nhds (by simp)] with y hy
      induction y using OnePoint.rec with
      | infty => simp
      | coe z =>
        have hz : z ≠ 0 := by rintro rfl; simp at hy
        simp [hz]
    exact ((OnePoint.contMDiff_coe _).comp _
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr rfl))
        (by simp))).congr_of_eventuallyEq hev
  | coe z =>
    have hev : recipSphere =ᶠ[𝓝 (z : OnePoint ℂ)]
        OnePoint.invChart.symm ∘ OnePoint.affineChart := by
      filter_upwards [OnePoint.affineChart.open_source.mem_nhds (by simp)] with y hy
      induction y using OnePoint.rec with
      | infty => simp at hy
      | coe w => simp [recipSphere_coe]
    exact ((OnePoint.contMDiff_invChart_symm _).comp _
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inl rfl))
        (by simp))).congr_of_eventuallyEq hev

/-- `Complex.recipSphere` is holomorphic on `OnePoint ℂ`. -/
theorem mdifferentiable_recipSphere : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) recipSphere :=
  fun x ↦ (contMDiff_recipSphere x).mdifferentiableAt (by simp)

/-- `Complex.recipSphere` is continuous on `OnePoint ℂ`. -/
theorem continuous_recipSphere : Continuous recipSphere :=
  contMDiff_recipSphere.continuous

private lemma coe_homeomorphSphere_recipSphere_coords (x : OnePoint ℂ) :
    (OnePoint.homeomorphSphere (recipSphere x) : EuclideanSpace ℝ (Fin 3)) 0 =
        (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (OnePoint.homeomorphSphere (recipSphere x) : EuclideanSpace ℝ (Fin 3)) 1 =
        -(OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (OnePoint.homeomorphSphere (recipSphere x) : EuclideanSpace ℝ (Fin 3)) 2 =
        -(OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 2 := by
  induction x using OnePoint.rec with
  | infty => simp [OnePoint.coe_homeomorphSphere]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [OnePoint.coe_homeomorphSphere]
    · have ht_pos : 0 < normSq z := normSq_pos.mpr hz
      rw [recipSphere_coe_of_ne_zero hz]
      simp only [OnePoint.coe_homeomorphSphere, PiLp.toLp_apply, OnePoint.sphereCoords_coe,
        map_inv₀, inv_re, inv_im, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      simp only [inv_eq_one_div]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The reciprocal map `z ↦ 1 / z` is an exact chordal isometry on `OnePoint ℂ`**. -/
@[simp, grind =]
theorem sphericalChordalDist_recipSphere (x y : OnePoint ℂ) :
    sphericalChordalDist (recipSphere x) (recipSphere y) = sphericalChordalDist x y := by
  obtain ⟨hx0, hx1, hx2⟩ := coe_homeomorphSphere_recipSphere_coords x
  obtain ⟨hy0, hy1, hy2⟩ := coe_homeomorphSphere_recipSphere_coords y
  have hsq :
      sphericalChordalDist (recipSphere x) (recipSphere y) ^ 2 = sphericalChordalDist x y ^ 2 := by
    rw [sphericalChordalDist_eq_dist_coe, sphericalChordalDist_eq_dist_coe, euclidean3_dist_sq,
      euclidean3_dist_sq, hx0, hx1, hx2, hy0, hy1, hy2]
    ring
  nlinarith [sphericalChordalDist_nonneg (recipSphere x) (recipSphere y),
    sphericalChordalDist_nonneg x y]

/-- `OnePoint.invChart.symm` preserves `Complex.sphericalChordalDist` on all of `ℂ`. -/
theorem sphericalChordalDist_comp_inv (u v : ℂ) :
    sphericalChordalDist (OnePoint.invChart.symm u) (OnePoint.invChart.symm v) =
      sphericalChordalDist (u : OnePoint ℂ) (v : OnePoint ℂ) :=
  sphericalChordalDist_recipSphere (u : OnePoint ℂ) (v : OnePoint ℂ)

private noncomputable def invSphereNorth (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((v 0 / (1 - v 2) : ℝ) : ℂ) + ((-v 1 / (1 - v 2) : ℝ) : ℂ) * I

private lemma invSphereNorth_coe_homeomorphSphere (z : ℂ) :
    invSphereNorth (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      z := by
  have hden : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [invSphereNorth, coe_homeomorphSphere_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, sub_zero,
      add_zero, add_im, mul_im, mul_one, zero_add] <;>
    field_simp [hden] <;> ring

private lemma one_sub_coe_homeomorphSphere_two (x : OnePoint ℂ) :
    1 - (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 2 =
      sphericalChordalDist x ∞ ^ 2 / 2 := by
  have hnorm :
      (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
          (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
          (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    rw [← euclidean3_norm_sq, norm_coe_homeomorphSphere, one_pow]
  rw [sphericalChordalDist_eq_dist_coe, euclidean3_dist_sq, coe_homeomorphSphere_infty]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

end RiemannSphere

/-! ### Section 2: Chordally locally uniform convergence and bridges to `ℂ` and `∞` -/

section TendstoChordallyOn

/-- **Chordally locally uniform convergence** on `D : Set ℂ` along a filter `l`: locally uniform
convergence after embedding `OnePoint ℂ` into `EuclideanSpace ℝ (Fin 3)` via
`OnePoint.homeomorphSphere`. -/
def TendstoChordallyOn {ι : Type*} (F : ι → ℂ → OnePoint ℂ) (G : ℂ → OnePoint ℂ)
    (l : Filter ι) (D : Set ℂ) : Prop :=
  TendstoLocallyUniformlyOn
    (fun i z ↦ (OnePoint.homeomorphSphere (F i z) : EuclideanSpace ℝ (Fin 3)))
    (fun z ↦ (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) l D

theorem tendstoChordallyOn_def {ι : Type*} (F : ι → ℂ → OnePoint ℂ) (G : ℂ → OnePoint ℂ)
    (l : Filter ι) (D : Set ℂ) :
    TendstoChordallyOn F G l D ↔
      TendstoLocallyUniformlyOn
        (fun i z ↦ (OnePoint.homeomorphSphere (F i z) : EuclideanSpace ℝ (Fin 3)))
        (fun z ↦ (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) l D :=
  Iff.rfl

@[grind =]
theorem tendstoChordallyOn_iff {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D : Set ℂ} :
    TendstoChordallyOn F G l D ↔
      TendstoLocallyUniformlyOn
        (fun i z ↦ (OnePoint.homeomorphSphere (F i z) : EuclideanSpace ℝ (Fin 3)))
        (fun z ↦ (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) l D :=
  Iff.rfl

/-- Constant families converge chordally on every subset of `ℂ`. -/
@[simp]
theorem tendstoChordallyOn_const {ι : Type*} (G : ℂ → OnePoint ℂ) (l : Filter ι) (D : Set ℂ) :
    TendstoChordallyOn (fun _ ↦ G) G l D := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff]
  exact fun ε hε _ _ ↦ ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩

@[simp]
theorem tendstoChordallyOn_empty {ι : Type*} (F : ι → ℂ → OnePoint ℂ) (G : ℂ → OnePoint ℂ)
    (l : Filter ι) :
    TendstoChordallyOn F G l ∅ := by
  simp [tendstoChordallyOn_def, TendstoLocallyUniformlyOn]

/-- Monotonicity of `Complex.TendstoChordallyOn` under shrinking the domain. -/
theorem TendstoChordallyOn.mono {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D D' : Set ℂ} (h : TendstoChordallyOn F G l D) (hsub : D' ⊆ D) :
    TendstoChordallyOn F G l D' :=
  TendstoLocallyUniformlyOn.mono h hsub

/-- Monotonicity of `Complex.TendstoChordallyOn` in the index filter. -/
theorem TendstoChordallyOn.mono_filter {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l l' : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D) (hl : l' ≤ l) :
    TendstoChordallyOn F G l' D := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, hev⟩ := h ε hε x hx
  exact ⟨t, ht, hev.filter_mono hl⟩

/-- Reindexing `Complex.TendstoChordallyOn` along a filter-convergent map on indices. -/
theorem TendstoChordallyOn.comp_tendsto_index {ι κ : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G : ℂ → OnePoint ℂ} {l : Filter ι} {l' : Filter κ} {D : Set ℂ}
    (h : TendstoChordallyOn F G l D) {φ : κ → ι} (hφ : Tendsto φ l' l) :
    TendstoChordallyOn (fun k ↦ F (φ k)) G l' D := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, hev⟩ := h ε hε x hx
  exact ⟨t, ht, hφ.eventually hev⟩

/-- Congruence of `Complex.TendstoChordallyOn` under eventual equality on `D`. -/
theorem TendstoChordallyOn.congr {ι : Type*} {F F' : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D)
    (heq : ∀ᶠ i in l, EqOn (F i) (F' i) D) :
    TendstoChordallyOn F' G l D := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, hev⟩ := h ε hε x hx
  refine ⟨t ∩ D, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [hev, heq] with i hi hi' y hy
  rw [← hi' hy.2]
  exact hi y hy.1

/-- Congruence of `Complex.TendstoChordallyOn` in the limit map on `D`. -/
theorem TendstoChordallyOn.congr_right {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G G' : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D)
    (heq : EqOn G G' D) :
    TendstoChordallyOn F G' l D :=
  TendstoLocallyUniformlyOn.congr_right h fun _ hz ↦
    congrArg (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)))
      (heq hz)

/-- Precomposition of `Complex.TendstoChordallyOn` with a continuous map `φ : ℂ → ℂ` mapping `E`
into `D`. -/
theorem TendstoChordallyOn.comp {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D E : Set ℂ} (h : TendstoChordallyOn F G l D) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ E) (hmaps : MapsTo φ E D) :
    TendstoChordallyOn (fun i z ↦ F i (φ z)) (fun z ↦ G (φ z)) l E := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, hev⟩ := h ε hε (φ x) (hmaps hx)
  refine ⟨φ ⁻¹' t, ((hφ x hx).tendsto_nhdsWithin hmaps) ht, ?_⟩
  filter_upwards [hev] with i hi y hy
  exact hi (φ y) hy

/-- Gluing `Complex.TendstoChordallyOn` across a binary union of open sets. -/
theorem TendstoChordallyOn.union {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hFU : TendstoChordallyOn F G l U) (hFV : TendstoChordallyOn F G l V) :
    TendstoChordallyOn F G l (U ∪ V) := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  rcases hz with hzU | hzV
  · obtain ⟨t, ht, hev⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hFU) ε hε z hzU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    refine ⟨ball z r ∩ U,
      nhdsWithin_le_nhds ((isOpen_ball.inter hU).mem_nhds ⟨mem_ball_self hr, hzU⟩), ?_⟩
    filter_upwards [hev] with i hi y hy
    exact hi y (hball hy)
  · obtain ⟨t, ht, hev⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hFV) ε hε z hzV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    refine ⟨ball z r ∩ V,
      nhdsWithin_le_nhds ((isOpen_ball.inter hV).mem_nhds ⟨mem_ball_self hr, hzV⟩), ?_⟩
    filter_upwards [hev] with i hi y hy
    exact hi y (hball hy)

/-- Gluing `Complex.TendstoChordallyOn` across an indexed union of open sets. -/
theorem tendstoChordallyOn_iUnion {ι α : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {U : α → Set ℂ} (hU : ∀ a, IsOpen (U a))
    (hF : ∀ a, TendstoChordallyOn F G l (U a)) :
    TendstoChordallyOn F G l (⋃ a, U a) := by
  rw [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨a, ha⟩ := mem_iUnion.mp hz
  obtain ⟨t, ht, hev⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp (hF a)) ε hε z ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨ball z r ∩ U a,
    nhdsWithin_le_nhds ((isOpen_ball.inter (hU a)).mem_nhds ⟨mem_ball_self hr, ha⟩), ?_⟩
  filter_upwards [hev] with i hi y hy
  exact hi y (hball hy)

/-- Postcomposition with `Complex.recipSphere` preserves `Complex.TendstoChordallyOn` exactly. -/
theorem tendstoChordallyOn_recipSphere_iff {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ} :
    TendstoChordallyOn (fun i z ↦ recipSphere (F i z)) (fun z ↦ recipSphere (G z)) l D ↔
      TendstoChordallyOn F G l D := by
  simp only [tendstoChordallyOn_def, Metric.tendstoLocallyUniformlyOn_iff,
    ← sphericalChordalDist_eq_dist_coe, sphericalChordalDist_recipSphere]

/-- On any compact subset `K ⊆ D`, `Complex.TendstoChordallyOn` yields uniform chordal convergence
on `K`. -/
theorem TendstoChordallyOn.eventually_sphericalChordalDist_lt_of_isCompact {ι : Type*}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {l : Filter ι} {D K : Set ℂ}
    (h : TendstoChordallyOn F G l D) (hKD : K ⊆ D) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ K, sphericalChordalDist (F i z) (G z) < ε := by
  have hunif : TendstoUniformlyOn
      (fun i z ↦ (OnePoint.homeomorphSphere (F i z) : EuclideanSpace ℝ (Fin 3)))
      (fun z ↦ (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) l K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (h.mono hKD)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with i hi z hz
  simpa [sphericalChordalDist_eq_dist_coe, dist_comm] using hi z hz

/-- On an open set `D ⊆ ℂ`, `Complex.TendstoChordallyOn` is equivalent to uniform chordal
convergence on all compact subsets of `D`. -/
theorem tendstoChordallyOn_iff_forall_isCompact {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ} (hD : IsOpen D) :
    TendstoChordallyOn F G l D ↔
      ∀ K ⊆ D, IsCompact K →
        ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K, sphericalChordalDist (F i z) (G z) < ε := by
  rw [tendstoChordallyOn_def, tendstoLocallyUniformlyOn_iff_forall_isCompact hD]
  refine forall₃_congr fun K _ _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_)
  exact forall₂_congr fun z _ ↦ by
    rw [sphericalChordalDist_comm, sphericalChordalDist_eq_dist_coe]

private lemma isClosedEmbedding_coe_homeomorphSphere :
    Topology.IsClosedEmbedding
      (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) :=
  isClosed_sphere.isClosedEmbedding_subtypeVal.comp OnePoint.homeomorphSphere.isClosedEmbedding

/-- A chordally locally uniform limit of frequently continuous maps is continuous on `D`. -/
theorem TendstoChordallyOn.continuousOn {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D)
    (hc : ∃ᶠ i in l, ContinuousOn (F i) D) :
    ContinuousOn G D := by
  have h1 : ContinuousOn
      ((fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) ∘ G) D :=
    TendstoLocallyUniformlyOn.continuousOn h
      (hc.mono fun _ hi ↦ continuous_coe_homeomorphSphere.comp_continuousOn hi)
  exact isClosedEmbedding_coe_homeomorphSphere.continuousOn_iff.mpr h1

/-- Pointwise convergence in `OnePoint ℂ` at any point of `D` from `Complex.TendstoChordallyOn`. -/
theorem TendstoChordallyOn.tendsto_at {ι : Type*} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ}
    {l : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D) {z : ℂ} (hz : z ∈ D) :
    Tendsto (fun i ↦ F i z) l (𝓝 (G z)) := by
  have h1 : Tendsto
      ((fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) ∘
        fun i ↦ F i z)
      l (𝓝 (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) :=
    TendstoLocallyUniformlyOn.tendsto_at h hz
  exact isClosedEmbedding_coe_homeomorphSphere.tendsto_nhds_iff.mpr h1

/-- Diagonal evaluation along a convergent family of points `w i → z₀` within `D`. -/
theorem TendstoChordallyOn.tendsto_comp_nhdsWithin {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ} (h : TendstoChordallyOn F G l D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hG : ContinuousWithinAt G D z₀) {w : ι → ℂ}
    (hw : Tendsto w l (𝓝[D] z₀)) :
    Tendsto (fun i ↦ F i (w i)) l (𝓝 (G z₀)) := by
  rw [← tendsto_sphericalChordalDist_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₁, ht₁, hev₁⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp h) (ε / 2) (half_pos hε) z₀ hz₀
  have hG_sph : ContinuousWithinAt
      (fun z ↦ (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))) D z₀ :=
    continuous_coe_homeomorphSphere.continuousAt.comp_continuousWithinAt hG
  have ht₂ :
      {z : ℂ | dist (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere (G z₀) : EuclideanSpace ℝ (Fin 3)) < ε / 2} ∈ 𝓝[D] z₀ :=
    hG_sph (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hev₁, hw.eventually (inter_mem ht₁ ht₂)] with i hi hwi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphericalChordalDist_nonneg _ _)]
  calc
    sphericalChordalDist (F i (w i)) (G z₀)
      ≤ sphericalChordalDist (F i (w i)) (G (w i)) + sphericalChordalDist (G (w i)) (G z₀) :=
        sphericalChordalDist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ hwi.2
        rw [sphericalChordalDist_comm]
        exact hi (w i) hwi.1
    _ = ε := add_halves ε

/-- Diagonal evaluation `F i (w i) → G z₀` on an open set `D` when `w i → z₀ ∈ D` and `G` is
continuous at `z₀` within `D`. -/
theorem TendstoChordallyOn.tendsto_comp {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {G : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ} (hD : IsOpen D)
    (h : TendstoChordallyOn F G l D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hG : ContinuousWithinAt G D z₀) {w : ι → ℂ} (hw : Tendsto w l (𝓝 z₀)) :
    Tendsto (fun i ↦ F i (w i)) l (𝓝 (G z₀)) :=
  h.tendsto_comp_nhdsWithin hz₀ hG (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw
    (hw.eventually (hD.mem_nhds hz₀)))

/-- If `G` is continuous on `D` and avoids `∞` on `D`, then on every compact subset `K ⊆ D` the
approximants `F i` eventually avoid `∞`. -/
theorem TendstoChordallyOn.eventually_ne_infty_of_isCompact {ι : Type*}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {l : Filter ι} {D K : Set ℂ}
    (hconv : TendstoChordallyOn F G l D) (hG_cont : ContinuousOn G D)
    (hG_fin : ∀ z ∈ D, G z ≠ ∞) (hKD : K ⊆ D) (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ z ∈ K, F i z ≠ ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hz ↦ False.elim hz
  have hd_cont : ContinuousOn (fun z ↦ sphericalChordalDist (G z) ∞) K :=
    (continuous_sphericalChordalDist_right ∞).comp_continuousOn (hG_cont.mono hKD)
  obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne hd_cont
  have hδ : 0 < sphericalChordalDist (G z_min) ∞ :=
    sphericalChordalDist_pos (hG_fin z_min (hKD hz_min))
  filter_upwards
    [hconv.eventually_sphericalChordalDist_lt_of_isCompact hKD hK hδ] with i hi z hz hinf
  have hlt := hi z hz
  rw [hinf, sphericalChordalDist_comm] at hlt
  exact lt_irrefl _ (lt_of_lt_of_le hlt (hmin hz))

/-- **Bridge from chordal convergence to Euclidean locally uniform convergence**: if `G` is
continuous on `D` and avoids `∞` on `D`, then `OnePoint.affineChart ∘ F i` converges locally
uniformly on `D` to `OnePoint.affineChart ∘ G`. -/
theorem TendstoChordallyOn.tendstoLocallyUniformlyOn_affineChart {ι : Type*}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ}
    (hconv : TendstoChordallyOn F G l D) (hG_cont : ContinuousOn G D)
    (hG_fin : ∀ z ∈ D, G z ≠ ∞) :
    TendstoLocallyUniformlyOn (fun i z ↦ OnePoint.affineChart (F i z))
      (fun z ↦ OnePoint.affineChart (G z)) l D := by
  have hcoord : ∀ j : Fin 3, Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  let δ : ℝ := sphericalChordalDist (G z₀) ∞
  have hδ : 0 < δ := sphericalChordalDist_pos (hG_fin z₀ hz₀)
  have hd_cont : ContinuousWithinAt (fun z ↦ sphericalChordalDist (G z) ∞) D z₀ :=
    (continuous_sphericalChordalDist_right ∞).continuousAt.comp_continuousWithinAt (hG_cont z₀ hz₀)
  have ht₁ : {z : ℂ | δ / 2 < sphericalChordalDist (G z) ∞} ∈ 𝓝[D] z₀ :=
    hd_cont (lt_mem_nhds (half_lt_self hδ))
  let C : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | ‖v‖ ≤ 1 ∧ v 2 ≤ 1 - δ ^ 2 / 32}
  have hC_cpt : IsCompact C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (hcoord 2) continuous_const))
      fun _ hv ↦ mem_closedBall_zero_iff.mpr hv.1
  have hN_cont : ContinuousOn invSphereNorth C := by
    have hδ2 : 0 < δ ^ 2 / 32 := by positivity
    have hden_ne : ∀ v ∈ C, 1 - v 2 ≠ 0 := fun v hv ↦ by linarith [hv.2]
    have hu : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 / (1 - v 2)) C :=
      ContinuousOn.div (hcoord 0).continuousOn (continuous_const.sub (hcoord 2)).continuousOn
        hden_ne
    have hv : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 3) ↦ -v 1 / (1 - v 2)) C :=
      ContinuousOn.div (hcoord 1).neg.continuousOn (continuous_const.sub (hcoord 2)).continuousOn
        hden_ne
    exact (continuous_ofReal.comp_continuousOn hu).add
      ((continuous_ofReal.comp_continuousOn hv).mul continuousOn_const)
  obtain ⟨η, hη, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hC_cpt.uniformContinuousOn_of_continuous hN_cont) ε hε
  obtain ⟨t₂, ht₂, hev⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hconv)
    (min η (δ / 4)) (lt_min hη (by positivity)) z₀ hz₀
  have hmem_C : ∀ x : OnePoint ℂ, δ / 4 ≤ sphericalChordalDist x ∞ →
      (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) ∈ C ∧
        invSphereNorth (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) =
          OnePoint.affineChart x := by
    intro x hx
    have h2 : (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 - δ ^ 2 / 32 := by
      have hsub := one_sub_coe_homeomorphSphere_two x
      have hsq : (δ / 4) ^ 2 ≤ sphericalChordalDist x ∞ ^ 2 := by nlinarith [hδ]
      linarith
    refine ⟨⟨(norm_coe_homeomorphSphere x).le, h2⟩, ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [sphericalChordalDist_self] at hx
      linarith
    | coe w =>
      rw [OnePoint.affineChart_coe]
      exact invSphereNorth_coe_homeomorphSphere w
  refine ⟨{z : ℂ | δ / 2 < sphericalChordalDist (G z) ∞} ∩ t₂, inter_mem ht₁ ht₂, ?_⟩
  filter_upwards [hev] with i hi z hz
  have hz1 : δ / 2 < sphericalChordalDist (G z) ∞ := hz.1
  have hGz := hmem_C (G z) (by linarith)
  have hFiz_dist :
      dist (OnePoint.homeomorphSphere (G z) : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere (F i z) : EuclideanSpace ℝ (Fin 3)) < min η (δ / 4) :=
    hi z hz.2
  have hFiz_inf : δ / 4 ≤ sphericalChordalDist (F i z) ∞ := by
    have htri := sphericalChordalDist_triangle (G z) (F i z) ∞
    have hlt : sphericalChordalDist (G z) (F i z) < δ / 4 := by
      rw [sphericalChordalDist_eq_dist_coe]
      exact lt_of_lt_of_le hFiz_dist (min_le_right _ _)
    linarith
  have hFiz := hmem_C (F i z) hFiz_inf
  rw [← hGz.2, ← hFiz.2]
  exact huc _ hGz.1 _ hFiz.1 (lt_of_lt_of_le hFiz_dist (min_le_left _ _))

/-- **Bridge from Euclidean locally uniform convergence to chordal convergence**: every locally
uniformly convergent family of `ℂ`-valued functions converges chordally when coerced to
`OnePoint ℂ`. -/
theorem TendstoLocallyUniformlyOn.tendstoChordallyOn_coe {ι : Type*} {f : ι → ℂ → ℂ}
    {g : ℂ → ℂ} {l : Filter ι} {D : Set ℂ} (h : TendstoLocallyUniformlyOn f g l D) :
    TendstoChordallyOn (fun i z ↦ (f i z : OnePoint ℂ)) (fun z ↦ (g z : OnePoint ℂ)) l D :=
  lipschitzWith_homeomorphSphere_coe.uniformContinuous.comp_tendstoLocallyUniformlyOn h

/-- **Bridge to chordal convergence to `∞` on open domains**: `F i` converges chordally to `∞` on an
open set `D` if and only if for every `M : ℝ` and every compact `K ⊆ D`, eventually on `K` either
`F i z = ∞` or `M ≤ ‖OnePoint.affineChart (F i z)‖`. -/
theorem tendstoChordallyOn_infty_iff_forall_isCompact {ι : Type*} {F : ι → ℂ → OnePoint ℂ}
    {l : Filter ι} {D : Set ℂ} (hD : IsOpen D) :
    TendstoChordallyOn F (fun _ ↦ (∞ : OnePoint ℂ)) l D ↔
      ∀ M : ℝ, ∀ K ⊆ D, IsCompact K →
        ∀ᶠ i in l, ∀ z ∈ K, F i z = ∞ ∨ M ≤ ‖OnePoint.affineChart (F i z)‖ := by
  rw [tendstoChordallyOn_iff_forall_isCompact hD]
  constructor
  · intro h M K hKD hK
    let R : ℝ := max M 0
    have hε : 0 < 2 / Real.sqrt (1 + R ^ 2) := by positivity
    filter_upwards [h K hKD hK _ hε] with i hi z hz
    have hd := hi z hz
    induction hFz : F i z using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w =>
      right
      rw [OnePoint.affineChart_coe]
      rw [hFz, sphericalChordalDist_coe_infty] at hd
      have hsqrt_lt : Real.sqrt (1 + R ^ 2) < Real.sqrt (1 + ‖w‖ ^ 2) :=
        (div_lt_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity)
          (by positivity)).mp hd
      have hsq_lt : 1 + R ^ 2 < 1 + ‖w‖ ^ 2 :=
        (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt_lt
      have hR_le : R ≤ ‖w‖ := by
        nlinarith [norm_nonneg w, le_max_right M 0]
      exact (le_max_left M 0).trans hR_le
  · intro h K hKD hK ε hε
    let M : ℝ := 2 / ε + 1
    have hM_pos : 0 < M := by positivity
    filter_upwards [h M K hKD hK] with i hi z hz
    have hiz := hi z hz
    induction hFz : F i z using OnePoint.rec with
    | infty => simpa using hε
    | coe w =>
      have hwM : M ≤ ‖w‖ := by
        rcases hiz with hinf | hle
        · exact absurd (hFz.symm.trans hinf) (OnePoint.coe_ne_infty w)
        · simpa [hFz] using hle
      rw [sphericalChordalDist_coe_infty]
      have hM_lt_sqrt : M ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
        calc
          M ≤ ‖w‖ := hwM
          _ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
          _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      calc
        2 / Real.sqrt (1 + ‖w‖ ^ 2) ≤ 2 / M :=
          div_le_div_of_nonneg_left (by norm_num) hM_pos hM_lt_sqrt
        _ < 2 / (2 / ε) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by dsimp [M]; linarith)
        _ = ε := by field_simp [hε.ne']

/-- Specialization of `Complex.tendstoChordallyOn_infty_iff_forall_isCompact` to `ℂ`-valued
functions coerced into `OnePoint ℂ`. -/
theorem tendstoChordallyOn_coe_infty_iff_forall_isCompact {ι : Type*} {f : ι → ℂ → ℂ}
    {l : Filter ι} {D : Set ℂ} (hD : IsOpen D) :
    TendstoChordallyOn (fun i z ↦ (f i z : OnePoint ℂ)) (fun _ ↦ (∞ : OnePoint ℂ)) l D ↔
      ∀ M : ℝ, ∀ K ⊆ D, IsCompact K → ∀ᶠ i in l, ∀ z ∈ K, M ≤ ‖f i z‖ := by
  rw [tendstoChordallyOn_infty_iff_forall_isCompact hD]
  simp

/-- If `F i` converges chordally to `∞` on `D`, then on every compact subset `K ⊆ D` the functions
`F i` eventually avoid `0`. -/
theorem TendstoChordallyOn.eventually_ne_zero_of_infty_of_isCompact {ι : Type*}
    {F : ι → ℂ → OnePoint ℂ} {l : Filter ι} {D K : Set ℂ}
    (h : TendstoChordallyOn F (fun _ ↦ (∞ : OnePoint ℂ)) l D) (hKD : K ⊆ D) (hK : IsCompact K) :
    ∀ᶠ i in l, ∀ z ∈ K, F i z ≠ ((0 : ℂ) : OnePoint ℂ) := by
  have hrec : TendstoChordallyOn (fun i z ↦ recipSphere (F i z))
      (fun _ ↦ ((0 : ℂ) : OnePoint ℂ)) l D := by
    simpa using tendstoChordallyOn_recipSphere_iff.mpr h
  filter_upwards [hrec.eventually_ne_infty_of_isCompact continuousOn_const
    (fun _ _ ↦ OnePoint.coe_ne_infty 0) hKD hK] with i hi z hz h0
  exact hi z hz (by simp [h0])

/-- If `F i` converges chordally to `∞` on `D`, then `(OnePoint.affineChart (F i z))⁻¹` converges
locally uniformly on `D` to `0` (with poles of `F i` automatically mapped to `0⁻¹ = 0`). -/
theorem TendstoChordallyOn.tendstoLocallyUniformlyOn_inv_affineChart {ι : Type*}
    {F : ι → ℂ → OnePoint ℂ} {l : Filter ι} {D : Set ℂ}
    (h : TendstoChordallyOn F (fun _ ↦ (∞ : OnePoint ℂ)) l D) :
    TendstoLocallyUniformlyOn (fun i z ↦ (OnePoint.affineChart (F i z))⁻¹) 0 l D := by
  have hrec : TendstoChordallyOn (fun i z ↦ recipSphere (F i z))
      (fun _ ↦ ((0 : ℂ) : OnePoint ℂ)) l D := by
    simpa using tendstoChordallyOn_recipSphere_iff.mpr h
  have haff := hrec.tendstoLocallyUniformlyOn_affineChart continuousOn_const
    (fun _ _ ↦ OnePoint.coe_ne_infty 0)
  simp only [affineChart_recipSphere_eq_inv, OnePoint.affineChart_coe] at haff
  exact haff

end TendstoChordallyOn

end Complex
