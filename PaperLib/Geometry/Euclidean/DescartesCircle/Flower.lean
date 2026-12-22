/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CirclePacking.Basic
public import PaperLib.Geometry.Euclidean.DescartesCircle.Spinor

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Mathews--Zymaris $n$-Flowers and Generalized Curvature Equations

This module formalizes Mathews--Zymaris $n$-flowers (a central circle surrounded by $n \ge 3$
cyclically tangent petal circles in $\mathbb{C}$) and their general algebraic curvature equations
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.CircleFlower`: $n$-flower structure encoding a central circle, $n \ge 3$
  petals, external tangencies, orientation flag `isCCW`, strict cyclic ordering, and non-reflex
  sector orientation.
* `EuclideanGeometry.CircleFlower.next`, `EuclideanGeometry.CircleFlower.ray`,
  `EuclideanGeometry.CircleFlower.centerCurvature`, `EuclideanGeometry.CircleFlower.petalCurvature`,
  `EuclideanGeometry.CircleFlower.stepAngle`, `EuclideanGeometry.CircleFlower.flip`: cyclic index,
  displacement ray, circle curvatures, oriented step angle $\theta_j \in (0, \pi)$, and
  conjugate orientation-reversing reflection.
* `EuclideanGeometry.mathewsRootZero`, `EuclideanGeometry.mathewsRoot`: auxiliary half-angle
  cotangent parameters $m_0^*$ and $m_j$.
* `EuclideanGeometry.gaussianThreeFlower`, `EuclideanGeometry.rationalFourFlower`: explicit
  Gaussian $3$-flower and rational $4$-flower witnesses.

## Main results

* `EuclideanGeometry.CircleFlower.stepAngle_pos`, `EuclideanGeometry.CircleFlower.stepAngle_lt_pi`,
  `EuclideanGeometry.CircleFlower.sum_stepAngle_eq_two_pi`: step angles lie in $(0, \pi)$ and
  sum to $2\pi$.
* `EuclideanGeometry.CircleFlower.cot_half_stepAngle`,
  `EuclideanGeometry.CircleFlower.cot_half_stepAngle_eq_mathewsRoot`: half-angle cotangent law
  $\cot(\theta_j / 2) = m_j$.
* `EuclideanGeometry.CircleFlower.mathews_odd`,
  `EuclideanGeometry.CircleFlower.mathews_odd_subset_sum`,
  `EuclideanGeometry.CircleFlower.mathews_even`,
  `EuclideanGeometry.CircleFlower.mathews_even_subset_sum`: general odd-$n$ and even-$n$
  Mathews--Zymaris curvature equations in complex product and real subset-sum forms.
* `EuclideanGeometry.CircleFlower.three_flower_descartes`,
  `EuclideanGeometry.CircleFlower.four_flower_quartic`: specializations recovering Descartes'
  circle theorem at $n = 3$ and the quartic curvature equation at $n = 4$.

## References

* R. Descartes, *Letter to Princess Elisabeth of Bohemia*, 1643.
* F. Soddy, *The kiss precise*, Nature **137** (1936), 1021, doi:10.1038/1371021a0.
* J. C. Lagarias, C. L. Mallows, and A. R. Wilks, *Beyond the Descartes circle theorem*,
  Amer. Math. Monthly **109** (2002), no. 4, 338--361, doi:10.1080/00029890.2002.11919860.
* G. M. Mathews and N. Zymaris, *Generalizations of Descartes' circle theorem to $n$-flowers*.
* Daniel Parrochia, *Descartes' Circle Theorem, Princess Elizabeth, and Spinors*,
  arXiv:2609.22388 (2026) (source licensed under CC BY 4.0).

## Tags

Descartes circle theorem, circle packing, Mathews-Zymaris flower, curvature equation
-/

public section

namespace EuclideanGeometry

section CircleFlowers

/-- A **Mathews--Zymaris $n$-flower** in `ℂ`: a central circle `centerCircle` surrounded by
`n ≥ 3` petal circles `petals 0, ..., petals (n - 1)` in cyclic order (`isCCW = true` for
counterclockwise, `false` for clockwise), such that each petal is externally tangent to
`centerCircle` and to its cyclic successor, and each central sector `(w j, w (j + 1))` is
consistently oriented and non-reflex (central angle strictly in `(0, π)`). -/
@[ext]
structure CircleFlower (n : ℕ) where
  /-- The central circle of the flower. -/
  centerCircle : Sphere ℂ
  /-- The `n` petal circles ordered cyclically around `centerCircle`. -/
  petals : Fin n → Sphere ℂ
  /-- Every flower has at least three petals. -/
  three_le : 3 ≤ n
  /-- The central circle has strictly positive radius. -/
  center_radius_pos : 0 < centerCircle.radius
  /-- Every petal circle has strictly positive radius. -/
  petal_radius_pos : ∀ j, 0 < (petals j).radius
  /-- Every petal is externally tangent to the central circle. -/
  extTangent_center : ∀ j, (petals j).IsExtTangent centerCircle
  /-- Consecutive petals around the cycle are externally tangent. -/
  extTangent_petal : ∀ j : Fin n,
    (petals ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩).IsExtTangent (petals j)
  /-- Orientation flag: `true` if petals advance counterclockwise, `false` if clockwise. -/
  isCCW : Bool
  /-- Strict cyclic angular ordering of petal centers around `centerCircle.center`. -/
  cyclicOrder : if isCCW then ∀ j k : Fin n, k ≠ j →
      k ≠ ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩ →
      PlanarPacking.ccwAngle ((petals j).center - centerCircle.center)
        ((petals ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩).center -
          centerCircle.center) <
      PlanarPacking.ccwAngle ((petals j).center - centerCircle.center)
        ((petals k).center - centerCircle.center)
    else ∀ j k : Fin n, k ≠ j →
      k ≠ ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩ →
      PlanarPacking.ccwAngle
        ((petals ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩).center -
          centerCircle.center) ((petals j).center - centerCircle.center) <
      PlanarPacking.ccwAngle ((petals k).center - centerCircle.center)
        ((petals j).center - centerCircle.center)
  /-- Consistent non-reflex sector orientation: each central sector `(w j, w (j + 1))` has
  positive complex cross product when `isCCW = true` and negative when `isCCW = false`. -/
  sector_oriented : if isCCW then ∀ j : Fin n,
      0 < complexCross ((petals j).center - centerCircle.center)
        ((petals ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩).center -
          centerCircle.center)
    else ∀ j : Fin n,
      complexCross ((petals j).center - centerCircle.center)
        ((petals ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := three_le; omega)⟩).center -
          centerCircle.center) < 0

/-- Mathews--Zymaris auxiliary variable `m₀ = √(κ₀ / κ_∞ + 1)` associated with the initial
petal curvature `κ₀` and central curvature `κ_∞`. -/
@[expose]
noncomputable def mathewsRootZero (κInf κ₀ : ℝ) : ℝ := Real.sqrt (κ₀ / κInf + 1)

/-- Mathews--Zymaris auxiliary variable `m_j = √((κCurr / κInf + 1) * (κPrev / κInf + 1) - 1)`
associated with two consecutive petal curvatures and the central curvature. -/
@[expose]
noncomputable def mathewsRoot (κInf κPrev κCurr : ℝ) : ℝ :=
  Real.sqrt ((κCurr / κInf + 1) * (κPrev / κInf + 1) - 1)

/-- Definitional unfolding of `mathewsRootZero`. -/
lemma mathewsRootZero_def (κInf κ₀ : ℝ) : mathewsRootZero κInf κ₀ = Real.sqrt (κ₀ / κInf + 1) := rfl

/-- Definitional unfolding of `mathewsRoot`. -/
lemma mathewsRoot_def (κInf κPrev κCurr : ℝ) :
    mathewsRoot κInf κPrev κCurr = Real.sqrt ((κCurr / κInf + 1) * (κPrev / κInf + 1) - 1) := rfl

/-- Evaluation formula for `mathewsRootZero`. -/
@[simp] lemma mathewsRootZero_apply (κInf κ₀ : ℝ) :
    mathewsRootZero κInf κ₀ = Real.sqrt (κ₀ / κInf + 1) := rfl

/-- Evaluation formula for `mathewsRoot`. -/
@[simp] lemma mathewsRoot_apply (κInf κPrev κCurr : ℝ) :
    mathewsRoot κInf κPrev κCurr = Real.sqrt ((κCurr / κInf + 1) * (κPrev / κInf + 1) - 1) := rfl

/-- Square of `mathewsRootZero` for positive central curvature and nonnegative petal curvature. -/
lemma sq_mathewsRootZero {κInf κ₀ : ℝ} (hInf : 0 < κInf) (h₀ : 0 ≤ κ₀) :
    mathewsRootZero κInf κ₀ ^ 2 = κ₀ / κInf + 1 := Real.sq_sqrt (by positivity)

/-- Square of `mathewsRoot` for positive central curvature and nonnegative petal curvatures. -/
lemma sq_mathewsRoot {κInf κPrev κCurr : ℝ} (hInf : 0 < κInf) (hp : 0 ≤ κPrev) (hc : 0 ≤ κCurr) :
    mathewsRoot κInf κPrev κCurr ^ 2 = (κCurr / κInf + 1) * (κPrev / κInf + 1) - 1 :=
  Real.sq_sqrt (by nlinarith [le_add_of_nonneg_left (a := (1 : ℝ)) (div_nonneg hc hInf.le),
    le_add_of_nonneg_left (a := (1 : ℝ)) (div_nonneg hp hInf.le)])

namespace CircleFlower

/-- Cyclic successor index `j + 1` in `Fin n` for a flower `F : CircleFlower n`. -/
@[expose]
def next {n : ℕ} (F : CircleFlower n) (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩

/-- Value of the cyclic successor index `(F.next j).val`. -/
@[simp] lemma next_val {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    (F.next j).val = (j.val + 1) % n := rfl

/-- The cyclic successor `F.next j` agrees with `j + 1` in `Fin n`. -/
@[simp] lemma next_eq_add_one {n : ℕ} [NeZero n] (F : CircleFlower n) (j : Fin n) :
    F.next j = j + 1 := by
  have hn1 : 1 < n := by have := F.three_le; omega
  have hj : j.val < n := j.isLt
  ext; simp [next_val, Fin.val_add, Nat.mod_eq_of_lt hn1]

/-- Displacement vector from `F.centerCircle.center` to `(F.petals j).center`. -/
@[expose]
def ray {n : ℕ} (F : CircleFlower n) (j : Fin n) : ℂ :=
  (F.petals j).center - F.centerCircle.center

/-- Definitional unfolding of `CircleFlower.ray`. -/
lemma ray_def {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.ray j = (F.petals j).center - F.centerCircle.center := rfl

/-- Evaluation formula for `CircleFlower.ray`. -/
@[simp] lemma ray_apply {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.ray j = (F.petals j).center - F.centerCircle.center := rfl

/-- The norm of `F.ray j` equals the sum of the central and `j`-th petal radii. -/
lemma norm_ray {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    ‖F.ray j‖ = F.centerCircle.radius + (F.petals j).radius := by
  rw [ray, ← dist_eq_norm, (F.extTangent_center j).dist_center, add_comm]

/-- Every displacement ray `F.ray j` is nonzero. -/
lemma ray_ne_zero {n : ℕ} (F : CircleFlower n) (j : Fin n) : F.ray j ≠ 0 := by
  rw [← norm_ne_zero_iff, F.norm_ray]; linarith [F.center_radius_pos, F.petal_radius_pos j]

/-- Curvature `centerCircle.radius⁻¹` of the central circle of `F`. -/
@[expose]
noncomputable def centerCurvature {n : ℕ} (F : CircleFlower n) : ℝ := F.centerCircle.radius⁻¹

/-- Curvature `(petals j).radius⁻¹` of the `j`-th petal of `F`. -/
@[expose]
noncomputable def petalCurvature {n : ℕ} (F : CircleFlower n) (j : Fin n) : ℝ :=
  (F.petals j).radius⁻¹

/-- Definitional unfolding of `CircleFlower.centerCurvature`. -/
lemma centerCurvature_def {n : ℕ} (F : CircleFlower n) :
    F.centerCurvature = F.centerCircle.radius⁻¹ := rfl

/-- Definitional unfolding of `CircleFlower.petalCurvature`. -/
lemma petalCurvature_def {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.petalCurvature j = (F.petals j).radius⁻¹ := rfl

/-- Evaluation formula for `CircleFlower.centerCurvature`. -/
@[simp] lemma centerCurvature_apply {n : ℕ} (F : CircleFlower n) :
    F.centerCurvature = F.centerCircle.radius⁻¹ := rfl

/-- Evaluation formula for `CircleFlower.petalCurvature`. -/
@[simp] lemma petalCurvature_apply {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.petalCurvature j = (F.petals j).radius⁻¹ := rfl

/-- The central curvature `F.centerCurvature` is strictly positive. -/
lemma centerCurvature_pos {n : ℕ} (F : CircleFlower n) : 0 < F.centerCurvature :=
  inv_pos.mpr F.center_radius_pos

/-- Each petal curvature `F.petalCurvature j` is strictly positive. -/
lemma petalCurvature_pos {n : ℕ} (F : CircleFlower n) (j : Fin n) : 0 < F.petalCurvature j :=
  inv_pos.mpr (F.petal_radius_pos j)

/-- Oriented central step angle `θ_j ∈ (0, π)` between petal `j` and petal `j + 1` around
`centerCircle.center` (counterclockwise when `F.isCCW = true`, clockwise when `F.isCCW = false`). -/
@[expose]
noncomputable def stepAngle {n : ℕ} (F : CircleFlower n) (j : Fin n) : ℝ :=
  if F.isCCW then PlanarPacking.ccwAngle (F.ray j) (F.ray (F.next j))
  else PlanarPacking.ccwAngle (F.ray (F.next j)) (F.ray j)

/-- Definitional unfolding of `CircleFlower.stepAngle`. -/
lemma stepAngle_def {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.stepAngle j = if F.isCCW then PlanarPacking.ccwAngle (F.ray j) (F.ray (F.next j))
      else PlanarPacking.ccwAngle (F.ray (F.next j)) (F.ray j) := rfl

/-- Step angle formula in the counterclockwise orientation (`F.isCCW = true`). -/
@[simp] lemma stepAngle_of_isCCW {n : ℕ} (F : CircleFlower n) (h : F.isCCW = true) (j : Fin n) :
    F.stepAngle j = PlanarPacking.ccwAngle (F.ray j) (F.ray (F.next j)) := by simp [stepAngle, h]

/-- Step angle formula in the clockwise orientation (`F.isCCW = false`). -/
@[simp] lemma stepAngle_of_not_isCCW {n : ℕ} (F : CircleFlower n) (h : F.isCCW = false)
    (j : Fin n) : F.stepAngle j = PlanarPacking.ccwAngle (F.ray (F.next j)) (F.ray j) := by
  simp [stepAngle, h]

private lemma ccwAngle_conj (u v : ℂ) :
    PlanarPacking.ccwAngle (starRingEnd ℂ u) (starRingEnd ℂ v) = PlanarPacking.ccwAngle v u := by
  by_cases hu : u = 0
  · subst hu; simp only [PlanarPacking.ccwAngle_def, map_zero, div_zero, zero_div]
  by_cases hv : v = 0
  · subst hv; simp only [PlanarPacking.ccwAngle_def, map_zero, zero_div, div_zero]
  have harg : Complex.arg (starRingEnd ℂ v / starRingEnd ℂ u) = Complex.arg ((v / u)⁻¹) := by
    rw [← map_div₀, Complex.arg_inv, Complex.arg_conj]
  simp only [PlanarPacking.ccwAngle_def, harg, inv_div]

/-- Complex-conjugate reflection of a `CircleFlower n`, reversing `isCCW` while preserving all
radii, tangencies, and step angles. -/
@[expose]
def flip {n : ℕ} (F : CircleFlower n) : CircleFlower n where
  centerCircle := ⟨starRingEnd ℂ F.centerCircle.center, F.centerCircle.radius⟩
  petals j := ⟨starRingEnd ℂ (F.petals j).center, (F.petals j).radius⟩
  three_le := F.three_le; center_radius_pos := F.center_radius_pos
  petal_radius_pos := F.petal_radius_pos
  extTangent_center j := by
    rw [Sphere.isExtTangent_iff_dist_center]
    have h := Sphere.isExtTangent_iff_dist_center.mp (F.extTangent_center j)
    exact ⟨by simpa [dist_eq_norm, ← map_sub, Complex.norm_conj] using h.1, h.2⟩
  extTangent_petal j := by
    rw [Sphere.isExtTangent_iff_dist_center]
    have h := Sphere.isExtTangent_iff_dist_center.mp (F.extTangent_petal j)
    exact ⟨by simpa [dist_eq_norm, ← map_sub, Complex.norm_conj] using h.1, h.2⟩
  isCCW := !F.isCCW
  cyclicOrder := by
    have hord := F.cyclicOrder
    cases hccw : F.isCCW <;> simp only [hccw, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;>
      intro j k hkj hkn <;> simpa only [← map_sub, ccwAngle_conj] using hord j k hkj hkn
  sector_oriented := by
    have hcross : ∀ u v : ℂ, complexCross (starRingEnd ℂ u) (starRingEnd ℂ v) =
        -complexCross u v := fun u v ↦ by
      simp only [complexCross_re_im, Complex.conj_re, Complex.conj_im]; ring
    have hsec := F.sector_oriented
    cases hccw : F.isCCW <;> simp only [hccw, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hsec ⊢ <;> intro j
    · simpa only [← map_sub, hcross, neg_pos] using hsec j
    · simpa only [← map_sub, hcross, neg_lt_zero] using hsec j

/-- Conjugate reflection flips the orientation flag `isCCW`. -/
@[simp] lemma flip_isCCW {n : ℕ} (F : CircleFlower n) : F.flip.isCCW = !F.isCCW := rfl

/-- Conjugate reflection preserves every oriented step angle. -/
@[simp] lemma flip_stepAngle {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.flip.stepAngle j = F.stepAngle j := by
  cases hccw : F.isCCW <;> simp [stepAngle, flip, next, ray, hccw, ← map_sub, ccwAngle_conj]

/-- Conjugate reflection preserves the central curvature. -/
lemma flip_centerCurvature {n : ℕ} (F : CircleFlower n) :
    F.flip.centerCurvature = F.centerCurvature := rfl

/-- Conjugate reflection preserves every petal curvature. -/
lemma flip_petalCurvature {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    F.flip.petalCurvature j = F.petalCurvature j := rfl

private lemma starRingEnd_mul_eq_normSq_mul_div {u v : ℂ} (hu : u ≠ 0) :
    starRingEnd ℂ u * v = ((Complex.normSq u : ℝ) : ℂ) * (v / u) := by
  calc starRingEnd ℂ u * v = (u * starRingEnd ℂ u) * (v / u) := by field_simp [hu]
    _ = ((Complex.normSq u : ℝ) : ℂ) * (v / u) := by rw [Complex.mul_conj]

private lemma ccwAngle_pos_and_lt_pi_of_complexCross_pos {u v : ℂ} (h : 0 < complexCross u v) :
    0 < PlanarPacking.ccwAngle u v ∧ PlanarPacking.ccwAngle u v < Real.pi := by
  have hu : u ≠ 0 := by
    rintro rfl; rw [complexCross_re_im] at h; simp only [Complex.zero_re, Complex.zero_im,
      zero_mul, sub_self, lt_self_iff_false] at h
  have him : 0 < (v / u).im := pos_of_mul_pos_right (by
    rw [← Complex.im_ofReal_mul, ← starRingEnd_mul_eq_normSq_mul_div hu]; exact h)
    (Complex.normSq_pos.mpr hu).le
  have harg_nonneg : 0 ≤ Complex.arg (v / u) := Complex.arg_nonneg_iff.mpr him.le
  have harg_ne : Complex.arg (v / u) ≠ 0 := fun h0 ↦ by
    have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  rw [PlanarPacking.ccwAngle_def, ite_eq_left harg_nonneg]
  exact ⟨lt_of_le_of_ne harg_nonneg harg_ne.symm, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma stepAngle_mem_Ioo {n : ℕ} (F : CircleFlower n) (j : Fin n) :
    0 < F.stepAngle j ∧ F.stepAngle j < Real.pi := by
  cases hccw : F.isCCW
  · rw [← F.flip_stepAngle]
    have hsec := F.flip.sector_oriented
    simp only [F.flip_isCCW, hccw, Bool.not_false, ↓reduceIte] at hsec
    rw [F.flip.stepAngle_of_isCCW (by simp [hccw])]
    exact ccwAngle_pos_and_lt_pi_of_complexCross_pos (hsec j)
  · have hsec := F.sector_oriented; simp only [hccw, ↓reduceIte] at hsec
    rw [F.stepAngle_of_isCCW hccw]; exact ccwAngle_pos_and_lt_pi_of_complexCross_pos (hsec j)

/-- Every step angle `F.stepAngle j` of a `CircleFlower n` is strictly positive. -/
theorem stepAngle_pos {n : ℕ} (F : CircleFlower n) (j : Fin n) : 0 < F.stepAngle j :=
  (F.stepAngle_mem_Ioo j).1

/-- Every step angle `F.stepAngle j` of a `CircleFlower n` is strictly less than `π`. -/
theorem stepAngle_lt_pi {n : ℕ} (F : CircleFlower n) (j : Fin n) : F.stepAngle j < Real.pi :=
  (F.stepAngle_mem_Ioo j).2

private lemma ccwAngle_eq_of_exp_mul_I {u v : ℂ} (hu : u ≠ 0) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2pi : θ < 2 * Real.pi)
    (hv : v / ‖v‖ = Complex.exp (θ * Complex.I) * (u / ‖u‖)) (hv0 : v ≠ 0) :
    PlanarPacking.ccwAngle u v = θ := by
  have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
  have hdiv : v / u = ((‖v‖ / ‖u‖ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    calc v / u = (‖v‖ : ℂ) * (v / ‖v‖) / u := by rw [mul_div_cancel₀ _ hnv]
      _ = ((‖v‖ / ‖u‖ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        rw [hv]; push_cast; field_simp [hnu]
  rw [PlanarPacking.ccwAngle_def, hdiv,
    Complex.arg_ofReal_mul (div_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hu))]
  rcases le_or_gt θ Real.pi with hpi | hpi
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show Complex.arg (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) = θ from by
        exact_mod_cast Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hpi⟩,
      ite_eq_left hθ0]
  · have hexp : Complex.arg (Complex.exp (θ * Complex.I)) = θ - 2 * Real.pi := by
      rw [show Complex.exp (θ * Complex.I) =
        Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) by
        rw [show ((θ : ℂ) * Complex.I) = (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) +
          (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
          mul_one], Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      exact_mod_cast Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [hexp, ite_eq_right (by linarith : ¬ (0 ≤ θ - 2 * Real.pi))]; ring

private lemma unit_ray_step_of_isCCW {n : ℕ} (F : CircleFlower n) (hccw : F.isCCW = true)
    (j : Fin n) :
    F.ray (F.next j) / ‖F.ray (F.next j)‖ =
      Complex.exp ((F.stepAngle j : ℂ) * Complex.I) * (F.ray j / ‖F.ray j‖) := by
  have hj_ne := F.ray_ne_zero j; have hnj_ne := F.ray_ne_zero (F.next j)
  have hθpi := F.stepAngle_lt_pi j
  have harg_nonneg : 0 ≤ Complex.arg (F.ray (F.next j) / F.ray j) := by
    by_contra hneg
    have h1 : F.stepAngle j = Complex.arg (F.ray (F.next j) / F.ray j) + 2 * Real.pi := by
      rw [F.stepAngle_of_isCCW hccw, PlanarPacking.ccwAngle_def, ite_eq_right hneg]
    linarith [Complex.neg_pi_lt_arg (F.ray (F.next j) / F.ray j)]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (F.ray (F.next j) / F.ray j)
  rw [show Complex.arg (F.ray (F.next j) / F.ray j) = F.stepAngle j by
    rw [F.stepAngle_of_isCCW hccw, PlanarPacking.ccwAngle_def, ite_eq_left harg_nonneg],
    norm_div] at hpolar
  have hnj_norm : (‖F.ray (F.next j)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnj_ne)
  have hj_norm : (‖F.ray j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj_ne)
  conv_lhs => arg 1; rw [(div_mul_cancel₀ (F.ray (F.next j)) hj_ne).symm, ← hpolar]
  push_cast; field_simp [hnj_norm, hj_norm]

private noncomputable def partialStepAngle {n : ℕ} (F : CircleFlower n) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), F.stepAngle j

private lemma partialStepAngle_succ {n : ℕ} (F : CircleFlower n) {m : ℕ} (hm : m < n) :
    partialStepAngle F (m + 1) = partialStepAngle F m + F.stepAngle ⟨m, hm⟩ := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < m)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [partialStepAngle, hset, Finset.sum_insert (by simp), add_comm]; rfl

private lemma partialStepAngle_pos {n : ℕ} (F : CircleFlower n) {m : ℕ}
    (hm1 : 1 ≤ m) : 0 < partialStepAngle F m :=
  Finset.sum_pos' (fun j _ ↦ (F.stepAngle_pos j).le) ⟨⟨0, by have := F.three_le; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, F.stepAngle_pos _⟩

private lemma unit_ray_partialStepAngle {n : ℕ} (F : CircleFlower n) (hccw : F.isCCW = true) :
    ∀ {m : ℕ}, m ≤ n →
      F.ray ⟨m % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩ /
          ‖F.ray ⟨m % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩‖ =
        Complex.exp ((partialStepAngle F m : ℂ) * Complex.I) *
          (F.ray ⟨0, by have := F.three_le; omega⟩ / ‖F.ray ⟨0, by have := F.three_le; omega⟩‖)
  | 0, _ => by simp [partialStepAngle]
  | m + 1, hm => by
    have hm_lt : m < n := by omega
    have ih := unit_ray_partialStepAngle F hccw (Nat.le_of_lt hm_lt)
    have hidx_m : (⟨m % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩ : Fin n) = ⟨m, hm_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm_lt)
    rw [show (⟨(m + 1) % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩ : Fin n) =
      F.next ⟨m, hm_lt⟩ from Fin.ext rfl, unit_ray_step_of_isCCW F hccw ⟨m, hm_lt⟩,
      ← hidx_m, ih, partialStepAngle_succ F hm_lt, hidx_m]
    push_cast; rw [add_mul, Complex.exp_add]; ring

private lemma partialStepAngle_lt_two_pi {n : ℕ} (F : CircleFlower n) (hccw : F.isCCW = true) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 → partialStepAngle F m < 2 * Real.pi
  | 0, hm1, _ => by omega
  | 1, _, _ => by
    have hlt : 0 < n := by have := F.three_le; omega
    rw [partialStepAngle_succ F hlt]
    simp only [partialStepAngle, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
    linarith [F.stepAngle_lt_pi ⟨0, hlt⟩, Real.pi_pos]
  | k + 2, _, hmn => by
    have hk_lt : k + 1 < n := by have := F.three_le; omega
    have ih_lt := partialStepAngle_lt_two_pi F hccw (by omega : 1 ≤ k + 1) (by omega)
    have ih_pos := partialStepAngle_pos F (by omega : 1 ≤ k + 1)
    have hray := unit_ray_partialStepAngle F hccw (Nat.le_of_lt hk_lt)
    rw [show (⟨(k + 1) % n, Nat.mod_lt _ (by have := F.three_le; omega)⟩ : Fin n) = ⟨k + 1, hk_lt⟩
      from Fin.ext (Nat.mod_eq_of_lt hk_lt)] at hray
    let θ := partialStepAngle F (k + 1)
    have hinv : F.ray ⟨0, by have := F.three_le; omega⟩ /
          ‖F.ray ⟨0, by have := F.three_le; omega⟩‖ =
        Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) *
          (F.ray ⟨k + 1, hk_lt⟩ / ‖F.ray ⟨k + 1, hk_lt⟩‖) := by
      rw [hray, ← mul_assoc, ← Complex.exp_add, show (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) +
        ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, one_mul]
    have hccw0 := ccwAngle_eq_of_exp_mul_I (F.ray_ne_zero _) (by linarith) (by linarith) hinv
      (F.ray_ne_zero _)
    have hord := F.cyclicOrder; simp only [hccw, ↓reduceIte] at hord
    have hne2 : (⟨0, by have := F.three_le; omega⟩ : Fin n) ≠ F.next ⟨k + 1, hk_lt⟩ := by
      simp only [Fin.ext_iff, next_val, Ne]; rw [Nat.mod_eq_of_lt (by omega : k + 2 < n)]; omega
    have hstep_lt : F.stepAngle ⟨k + 1, hk_lt⟩ < 2 * Real.pi - θ := by
      rw [F.stepAngle_of_isCCW hccw, ← hccw0]
      exact hord ⟨k + 1, hk_lt⟩ ⟨0, by have := F.three_le; omega⟩ (by simp [Fin.ext_iff]) hne2
    rw [partialStepAngle_succ F hk_lt]; change θ + F.stepAngle ⟨k + 1, hk_lt⟩ < 2 * Real.pi
    linarith

private lemma sum_stepAngle_eq_two_pi_of_isCCW {n : ℕ} (F : CircleFlower n)
    (hccw : F.isCCW = true) : ∑ j : Fin n, F.stepAngle j = 2 * Real.pi := by
  have hn3 : 3 ≤ n := F.three_le
  have hray := unit_ray_partialStepAngle F hccw (le_refl n)
  rw [show (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ by ext; simp] at hray
  let u₀ := F.ray ⟨0, by omega⟩ / ‖F.ray ⟨0, by omega⟩‖
  have hu₀_ne : u₀ ≠ 0 := div_ne_zero (F.ray_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (F.ray_ne_zero _)))
  have hexp_one : Complex.exp ((partialStepAngle F n : ℂ) * Complex.I) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by
      have hsub : Complex.exp ((partialStepAngle F n : ℂ) * Complex.I) * u₀ - u₀ = 0 := by
        rw [← hray, sub_self]
      linear_combination hsub : (Complex.exp ((partialStepAngle F n : ℂ) * Complex.I) - 1) * u₀ =
        0)).resolve_right hu₀_ne)
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hsum_eq_q : partialStepAngle F n = (q : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hq
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hsplit : partialStepAngle F n = partialStepAngle F (n - 1) + F.stepAngle lastIdx := by
    simpa [show n - 1 + 1 = n by omega] using partialStepAngle_succ F (by omega : n - 1 < n)
  have hpos1 := partialStepAngle_pos F (by omega : 1 ≤ n - 1)
  have hlt1 := partialStepAngle_lt_two_pi F hccw (by omega : 1 ≤ n - 1) (le_refl (n - 1))
  have hpos2 := F.stepAngle_pos lastIdx; have hlt2 := F.stepAngle_lt_pi lastIdx
  have hq_one : q = 1 := by
    have h0i : 0 < q := Int.cast_pos.mp
      (pos_of_mul_pos_left (by linarith : 0 < (q : ℝ) * (2 * Real.pi)) (by positivity))
    have h2i : q < 2 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
      (by linarith : (q : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi)) (by positivity))
    omega
  rw [← show partialStepAngle F n = ∑ j : Fin n, F.stepAngle j from by
    rw [partialStepAngle, show Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ by
      ext j; simp], hsum_eq_q, hq_one, Int.cast_one, one_mul]

/-- The sum of the `n` central step angles of any `CircleFlower n` equals `2 * π`. -/
theorem sum_stepAngle_eq_two_pi {n : ℕ} (F : CircleFlower n) :
    ∑ j : Fin n, F.stepAngle j = 2 * Real.pi := by
  cases hccw : F.isCCW
  · rw [← sum_stepAngle_eq_two_pi_of_isCCW F.flip (by simp [hccw])]; simp
  · exact sum_stepAngle_eq_two_pi_of_isCCW F hccw

private lemma cos_stepAngle_eq_of_isCCW {n : ℕ} (F : CircleFlower n) (hccw : F.isCCW = true)
    (i : Fin n) :
    Real.cos (F.stepAngle i) =
      complexDot (F.ray i) (F.ray (F.next i)) / (‖F.ray i‖ * ‖F.ray (F.next i)‖) := by
  have hi_ne : F.ray i ≠ 0 := F.ray_ne_zero i
  have hmul : starRingEnd ℂ (F.ray i / ‖F.ray i‖) *
      (F.ray (F.next i) / ‖F.ray (F.next i)‖) =
      Complex.exp ((F.stepAngle i : ℂ) * Complex.I) := by
    rw [unit_ray_step_of_isCCW F hccw i, mul_comm (Complex.exp _), ← mul_assoc,
      show starRingEnd ℂ (F.ray i / ‖F.ray i‖) * (F.ray i / ‖F.ray i‖) = 1 from by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
          norm_norm, div_self (norm_ne_zero_iff.mpr hi_ne), one_pow, Complex.ofReal_one],
      one_mul]
  have hre := congrArg Complex.re hmul
  rw [Complex.exp_ofReal_mul_I_re] at hre
  rw [← hre, complexDot_def]; simp only [map_div₀, Complex.conj_ofReal]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Complex.div_ofReal_re]

private lemma cos_stepAngle_eq {n : ℕ} (F : CircleFlower n) (i : Fin n) :
    Real.cos (F.stepAngle i) =
      complexDot (F.ray i) (F.ray (F.next i)) / (‖F.ray i‖ * ‖F.ray (F.next i)‖) := by
  cases hccw : F.isCCW
  · rw [← F.flip_stepAngle, cos_stepAngle_eq_of_isCCW F.flip (by simp [hccw]),
      show complexDot (F.flip.ray i) (F.flip.ray (F.flip.next i)) =
        complexDot (F.ray i) (F.ray (F.next i)) by
          rw [complexDot_re_im, complexDot_re_im]; simp [flip, ray, next]; ring,
      show ‖F.flip.ray i‖ = ‖F.ray i‖ by simp [flip, ray, ← map_sub],
      show ‖F.flip.ray (F.flip.next i)‖ = ‖F.ray (F.next i)‖ by
        simp [flip, ray, next, ← map_sub]]
  · exact cos_stepAngle_eq_of_isCCW F hccw i

/-- Half-angle cotangent identity for any cyclic step `i : Fin n` of a `CircleFlower n`:
`cot (F.stepAngle i / 2) = mathewsRoot F.centerCurvature (F.petalCurvature i)
(F.petalCurvature (F.next i))`. -/
theorem cot_half_stepAngle {n : ℕ} (F : CircleFlower n) (i : Fin n) :
    Real.cot (F.stepAngle i / 2) =
      mathewsRoot F.centerCurvature (F.petalCurvature i) (F.petalCurvature (F.next i)) := by
  -- Step 1: Express `cot²(θ / 2)` in terms of `cos θ` and verify `0 ≤ cot(θ / 2)`.
  let θ := F.stepAngle i; have hθ0 := F.stepAngle_pos i; have hθpi := F.stepAngle_lt_pi i
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcot_nonneg : 0 ≤ Real.cot (θ / 2) :=
    Real.cot_eq_cos_div_sin (θ / 2) ▸ div_nonneg hcos.le hsin.le
  have hcos1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hcot_sq : Real.cot (θ / 2) ^ 2 = (1 + Real.cos θ) / (1 - Real.cos θ) := by
    rw [Real.cot_eq_cos_div_sin, div_pow, show 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 by
      linarith, show 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 by linarith]
    field_simp [hsin.ne']
  -- Step 2: Apply the law of cosines to the central-petal triangle `(z_∞, z_i, z_{i+1})`.
  let R := F.centerCircle.radius; let r₀ := (F.petals i).radius
  let r₁ := (F.petals (F.next i)).radius
  have hR := F.center_radius_pos; have hr₀ := F.petal_radius_pos i
  have hr₁ := F.petal_radius_pos (F.next i)
  have hn0 := F.norm_ray i; have hn1 := F.norm_ray (F.next i)
  have hdiff : ‖F.ray (F.next i) - F.ray i‖ = r₀ + r₁ := by
    have htan := F.extTangent_petal i
    change (F.petals (F.next i)).IsExtTangent (F.petals i) at htan
    rw [show F.ray (F.next i) - F.ray i = (F.petals (F.next i)).center - (F.petals i).center by
      simp only [ray]; ring, ← dist_eq_norm, htan.dist_center, add_comm]
  have hdot : 2 * complexDot (F.ray i) (F.ray (F.next i)) =
      (R + r₀) ^ 2 + (R + r₁) ^ 2 - (r₀ + r₁) ^ 2 := by
    have hpol := complexNormSq_sub_eq (F.ray (F.next i)) (F.ray i)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hdiff, hn1, hn0, complexDot_comm] at hpol; linarith
  have hcos_val : Real.cos θ =
      ((R + r₀) ^ 2 + (R + r₁) ^ 2 - (r₀ + r₁) ^ 2) / (2 * (R + r₀) * (R + r₁)) := by
    rw [cos_stepAngle_eq F i, hn0, hn1, show complexDot (F.ray i) (F.ray (F.next i)) =
      ((R + r₀) ^ 2 + (R + r₁) ^ 2 - (r₀ + r₁) ^ 2) / 2 by linarith]
    dsimp only [R, r₀, r₁]; field_simp
  -- Step 3: Simplify `(1 + cos θ) / (1 - cos θ)` in curvatures and take the nonnegative root.
  have hdiv : (1 + Real.cos θ) / (1 - Real.cos θ) = R * (R + r₀ + r₁) / (r₀ * r₁) := by
    rw [hcos_val]; have hRr0 : R + r₀ ≠ 0 := by linarith
    have hRr1 : R + r₁ ≠ 0 := by linarith
    field_simp; ring
  have htarget_sq : Real.cot (θ / 2) ^ 2 =
      (F.petalCurvature (F.next i) / F.centerCurvature + 1) *
        (F.petalCurvature i / F.centerCurvature + 1) - 1 := by
    rw [hcot_sq, hdiv]; dsimp only [R, r₀, r₁]; simp only [centerCurvature, petalCurvature]
    field_simp [hR.ne', hr₀.ne', hr₁.ne']; ring
  rw [← Real.sqrt_sq hcot_nonneg, htarget_sq, mathewsRoot_def]

/-- Half-angle cotangent formula indexed by `j : Fin n` with `1 ≤ j.val`:
`cot (F.stepAngle ⟨j.val - 1, _⟩ / 2) = mathewsRoot F.centerCurvature
(F.petalCurvature ⟨j.val - 1, _⟩) (F.petalCurvature j)`. -/
theorem cot_half_stepAngle_eq_mathewsRoot {n : ℕ} (F : CircleFlower n)
    (j : Fin n) (hj : 1 ≤ j.val) :
    Real.cot (F.stepAngle ⟨j.val - 1, by omega⟩ / 2) =
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val - 1, by omega⟩) (F.petalCurvature j) := by
  have h := F.cot_half_stepAngle ⟨j.val - 1, by omega⟩
  rwa [show F.next ⟨j.val - 1, by omega⟩ = j from
    Fin.ext (by simp only [next_val]; rw [Nat.mod_eq_of_lt (by omega : j.val - 1 + 1 < n)]; omega)]
    at h

private lemma prod_cot_add_I_eq_neg_prod {n : ℕ} (F : CircleFlower n) :
    let x : Fin n → ℝ := fun k ↦ F.petalCurvature k / F.centerCurvature + 1
    ∏ k : Fin n, ((Real.cot (F.stepAngle k / 2) : ℂ) + Complex.I) =
      -((∏ k : Fin n, x k : ℝ) : ℂ) := by
  -- Step 1: Multiply by `S = ∏ sin(θ_k / 2) > 0` to telescope into `exp(iπ) = -1`.
  intro x; let θ : Fin n → ℝ := fun k ↦ F.stepAngle k / 2
  have hsin_pos : ∀ k : Fin n, 0 < Real.sin (θ k) := fun k ↦
    Real.sin_pos_of_pos_of_lt_pi (div_pos (F.stepAngle_pos k) two_pos)
      ((div_lt_self (F.stepAngle_pos k) one_lt_two).trans (F.stepAngle_lt_pi k))
  have hterm : ∀ k : Fin n,
      ((Real.cot (θ k) : ℂ) + Complex.I) * ((Real.sin (θ k) : ℝ) : ℂ) =
        Complex.exp ((θ k : ℂ) * Complex.I) := fun k ↦ by
    rw [Real.cot_eq_cos_div_sin, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_div]
    have hs : ((Real.sin (θ k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin_pos k).ne'
    rw [add_mul, div_mul_cancel₀ _ hs, mul_comm Complex.I]
  let S : ℝ := ∏ k : Fin n, Real.sin (θ k)
  have hS_pos : 0 < S := Finset.prod_pos fun k _ ↦ hsin_pos k
  have hprod_mul : (∏ k : Fin n, ((Real.cot (θ k) : ℂ) + Complex.I)) * (S : ℂ) = -1 := by
    calc (∏ k : Fin n, ((Real.cot (θ k) : ℂ) + Complex.I)) * (S : ℂ)
      _ = ∏ k : Fin n, (((Real.cot (θ k) : ℂ) + Complex.I) * ((Real.sin (θ k) : ℝ) : ℂ)) := by
        simp only [S, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      _ = ∏ k : Fin n, Complex.exp ((θ k : ℂ) * Complex.I) :=
        Finset.prod_congr rfl fun k _ ↦ hterm k
      _ = Complex.exp (∑ k : Fin n, (θ k : ℂ) * Complex.I) := (Complex.exp_sum _ _).symm
      _ = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        congr 1; rw [← Finset.sum_mul, show (∑ k : Fin n, (θ k : ℂ)) = Real.pi by
          exact_mod_cast (show (∑ k : Fin n, θ k) = Real.pi by
            simp only [θ, ← Finset.sum_div, F.sum_stepAngle_eq_two_pi]; ring)]
      _ = -1 := Complex.exp_pi_mul_I
  have hP_real : ∏ k : Fin n, ((Real.cot (θ k) : ℂ) + Complex.I) = ((-S⁻¹ : ℝ) : ℂ) := by
    rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hS_pos.ne') hprod_mul]; push_cast; ring
  -- Step 2: Equate squared moduli via `cot²(θ_k / 2) + 1 = x_k x_{k+1}` to obtain `S⁻¹ = X`.
  let X : ℝ := ∏ k : Fin n, x k
  have hX_pos : 0 < X := Finset.prod_pos fun k _ ↦ by
    have := F.petalCurvature_pos k; have := F.centerCurvature_pos; positivity
  have hns1 : Complex.normSq (∏ k : Fin n, ((Real.cot (θ k) : ℂ) + Complex.I)) = (S⁻¹) ^ 2 := by
    rw [hP_real, Complex.normSq_ofReal]; ring
  have hns2 : Complex.normSq (∏ k : Fin n, ((Real.cot (θ k) : ℂ) + Complex.I)) = X ^ 2 := by
    have hnormSq_prod : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
        Complex.normSq (∏ k ∈ s, f k) = ∏ k ∈ s, Complex.normSq (f k) := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Complex.normSq_mul, ih, Finset.prod_insert ha]
    rw [hnormSq_prod]
    have hterm_ns : ∀ k : Fin n,
        Complex.normSq ((Real.cot (θ k) : ℂ) + Complex.I) = x k * x (F.next k) := fun k ↦ by
      rw [show Complex.normSq ((Real.cot (θ k) : ℂ) + Complex.I) = Real.cot (θ k) ^ 2 + 1 by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add, mul_one, sq],
        F.cot_half_stepAngle k, sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos k).le
          (F.petalCurvature_pos (F.next k)).le]
      simp only [x]; ring
    have : NeZero n := ⟨by have := F.three_le; omega⟩
    simp_rw [hterm_ns, Finset.prod_mul_distrib, F.next_eq_add_one]
    rw [Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) (fun k ↦ x (k + 1)) x (fun _ ↦ rfl), ← sq]
  rw [hP_real, show S⁻¹ = X by nlinarith [inv_pos.mpr hS_pos, hns1, hns2], Complex.ofReal_neg]

private lemma universal_flower_prod_identity {n : ℕ} (F : CircleFlower n) :
    let x : Fin n → ℝ := fun k ↦ F.petalCurvature k / F.centerCurvature + 1
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    (Complex.I / 2) *
        (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
          ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) =
      ((∏ k : Fin (n - 2), x ⟨k.val + 1, by have := F.three_le; omega⟩ : ℝ) : ℂ) := by
  -- Step 1: Split off the last cotangent factor `c (Fin.last N)` from `Z_+` and `Z_-`.
  intro x m
  have hn3 : 3 ≤ n := F.three_le
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let c : Fin (N + 1) → ℝ := fun k ↦ Real.cot (F.stepAngle k / 2)
  have hm_eq : ∀ j : Fin N, m j = c j.castSucc := fun j ↦ by
    have hj : j.val < N := j.isLt
    have h := F.cot_half_stepAngle ⟨j.val, Nat.lt_succ_of_lt hj⟩
    have hnext : F.next ⟨j.val, Nat.lt_succ_of_lt hj⟩ = ⟨j.val + 1, Nat.succ_lt_succ hj⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hj))
    rw [hnext] at h; exact h.symm
  let Zp : ℂ := ∏ j : Fin N, ((m j : ℂ) + Complex.I)
  let Zm : ℂ := ∏ j : Fin N, ((m j : ℂ) - Complex.I)
  let X : ℝ := ∏ k : Fin (N + 1), x k
  have hplus : Zp * ((c (Fin.last N) : ℂ) + Complex.I) = -(X : ℂ) := by
    have hprod := prod_cot_add_I_eq_neg_prod F
    change ∏ k : Fin (N + 1), ((c k : ℂ) + Complex.I) = -(X : ℂ) at hprod
    rw [Fin.prod_univ_castSucc] at hprod
    rwa [show ∏ j : Fin N, ((c j.castSucc : ℂ) + Complex.I) = Zp from
      Finset.prod_congr rfl fun j _ ↦ by rw [hm_eq j]] at hprod
  have hminus : Zm * ((c (Fin.last N) : ℂ) - Complex.I) = -(X : ℂ) := by
    have hprod := congrArg (starRingEnd ℂ) (prod_cot_add_I_eq_neg_prod F)
    dsimp only at hprod
    simp only [map_prod, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I,
      ← sub_eq_add_neg] at hprod
    change ∏ k : Fin (N + 1), ((c k : ℂ) - Complex.I) = -(X : ℂ) at hprod
    rw [Fin.prod_univ_castSucc] at hprod
    rwa [show ∏ j : Fin N, ((c j.castSucc : ℂ) - Complex.I) = Zm from
      Finset.prod_congr rfl fun j _ ↦ by rw [hm_eq j]] at hprod
  -- Step 2: Eliminate `c (Fin.last N)` and expand `Z_+ * Z_-` as `X * ∏_{k=1}^{n-2} x_k`.
  have hdiff : -2 * Complex.I * (Zp * Zm) = (X : ℂ) * (Zm - Zp) := by
    linear_combination -Zm * hplus + Zp * hminus
  have hZpZm : Zp * Zm = ((∏ j : Fin N, (m j ^ 2 + 1) : ℝ) : ℂ) := by
    simp only [Zp, Zm, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; linear_combination -Complex.I_sq
  have hm_sq : ∀ j : Fin N, m j ^ 2 + 1 = x j.castSucc * x j.succ := fun j ↦ by
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos _).le
      (F.petalCurvature_pos _).le]
    have h1 : (⟨j.val, by omega⟩ : Fin (N + 1)) = j.castSucc := rfl
    have h2 : (⟨j.val + 1, by omega⟩ : Fin (N + 1)) = j.succ := rfl
    rw [h1, h2]; dsimp only [x]; ring
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hprod_pair : ∏ j : Fin (M + 1), (m j ^ 2 + 1) =
      X * (∏ k : Fin M, x k.castSucc.succ) := by
    have h2 : ∏ j : Fin (M + 1), x j.succ =
        (∏ k : Fin M, x k.castSucc.succ) * x (Fin.last (M + 1)) := by
      rw [Fin.prod_univ_castSucc]; rfl
    calc ∏ j : Fin (M + 1), (m j ^ 2 + 1)
      _ = (∏ j : Fin (M + 1), x j.castSucc) * (∏ j : Fin (M + 1), x j.succ) := by
        simp_rw [hm_sq, Finset.prod_mul_distrib]
      _ = ((∏ j : Fin (M + 1), x j.castSucc) * x (Fin.last (M + 1))) *
          (∏ k : Fin M, x k.castSucc.succ) := by rw [h2]; ring
      _ = X * (∏ k : Fin M, x k.castSucc.succ) := by rw [← Fin.prod_univ_castSucc x]
  -- Step 3: Cancel `X > 0` and multiply by `I / 2`.
  have hX_pos : 0 < X := Finset.prod_pos fun k _ ↦ by
    have := F.petalCurvature_pos k; have := F.centerCurvature_pos; positivity
  have hZdiff : Zm - Zp = -2 * Complex.I * ((∏ k : Fin M, x k.castSucc.succ : ℝ) : ℂ) := by
    have hsub_eq : -2 * Complex.I * (Zp * Zm) =
        -2 * Complex.I * ((X * ∏ k : Fin M, x k.castSucc.succ : ℝ) : ℂ) := by
      rw [← hprod_pair, ← hZpZm]
    rw [hdiff, Complex.ofReal_mul] at hsub_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hsub_eq : (X : ℂ) * ((Zm - Zp) -
        -2 * Complex.I * ((∏ k : Fin M, x k.castSucc.succ : ℝ) : ℂ)) = 0)).resolve_left
      (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
  change (Complex.I / 2) * (Zm - Zp) = ((∏ k : Fin M, x k.castSucc.succ : ℝ) : ℂ)
  rw [hZdiff]; linear_combination -((∏ k : Fin M, x k.castSucc.succ : ℝ) : ℂ) * Complex.I_sq

private lemma prod_fin_eq {A B : ℕ} (h : A = B) {f : Fin A → ℝ} {g : Fin B → ℝ}
    (hfg : ∀ i : Fin A, f i = g ⟨i.val, h ▸ i.isLt⟩) : (∏ i : Fin A, f i) = ∏ j : Fin B, g j := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i

private lemma prod_fin_two_mul (K : ℕ) (f : ℕ → ℝ) :
    ∏ k : Fin (2 * K), f k.val = ∏ j : Fin K, (f (2 * j.val) * f (2 * j.val + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_fin_eq (by ring : 2 * (K + 1) = (2 * K + 1) + 1) (fun _ ↦ rfl),
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Fin.prod_univ_castSucc]; simp [mul_assoc]

private lemma prod_even_pairs {n : ℕ} (F : CircleFlower n) (offset K : ℕ)
    (hb : offset + 2 * K ≤ n) :
    let x : Fin n → ℝ := fun k ↦ F.petalCurvature k / F.centerCurvature + 1
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by omega⟩) (F.petalCurvature ⟨j.val + 1, by omega⟩)
    ∏ k : Fin (2 * K), x ⟨offset + k.val, by omega⟩ =
      ∏ j : Fin K, (m ⟨offset + 2 * j.val, by omega⟩ ^ 2 + 1) := by
  intro x m
  let f : ℕ → ℝ := fun idx ↦ if h : offset + idx < n then x ⟨offset + idx, h⟩ else 1
  rw [show ∏ k : Fin (2 * K), x ⟨offset + k.val, by omega⟩ = ∏ k : Fin (2 * K), f k.val from
    Finset.prod_congr rfl fun k _ ↦ by simp [f, show offset + k.val < n by omega],
    prod_fin_two_mul K f]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [f, show offset + 2 * j.val < n by omega, show offset + (2 * j.val + 1) < n by omega,
    ↓reduceDIte]
  have hmsq := sq_mathewsRoot F.centerCurvature_pos
    (F.petalCurvature_pos ⟨offset + 2 * j.val, by omega⟩).le
    (F.petalCurvature_pos ⟨offset + 2 * j.val + 1, by omega⟩).le
  change x ⟨offset + 2 * j.val, _⟩ * x ⟨offset + (2 * j.val + 1), _⟩ =
    m ⟨offset + 2 * j.val, by omega⟩ ^ 2 + 1
  rw [hmsq]; simp only [x, show offset + (2 * j.val + 1) = offset + 2 * j.val + 1 by omega]; ring

/-- **Mathews--Zymaris Odd-Flower Curvature Theorem** (complex product form): for any
`CircleFlower n` with `Odd n`,
`(I * m₀ ^ 2 / 2) * (∏ j, (m j - I) - ∏ j, (m j + I)) = ∏ j : Fin ((n - 1) / 2), (m (2j) ^ 2 + 1)`.
-/
theorem mathews_odd {n : ℕ} (F : CircleFlower n) (hn : Odd n) :
    let m₀ := mathewsRootZero F.centerCurvature (F.petalCurvature ⟨0, by have := F.three_le; omega⟩)
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    (Complex.I * (m₀ ^ 2 : ℂ) / 2) *
        (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
          ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) -
      ∏ j : Fin ((n - 1) / 2),
        ((m ⟨2 * j.val, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1 : ℝ) : ℂ) =
      0 := by
  intro m₀ m; have hn3 : 3 ≤ n := F.three_le
  let x : Fin n → ℝ := fun k ↦ F.petalCurvature k / F.centerCurvature + 1
  have huniv := universal_flower_prod_identity F; dsimp only at huniv
  have hm₀_sq : m₀ ^ 2 = x ⟨0, by omega⟩ :=
    sq_mathewsRootZero F.centerCurvature_pos (F.petalCurvature_pos _).le
  have hmul_lhs : (Complex.I * (m₀ ^ 2 : ℂ) / 2) *
      (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
        ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) =
      ((x ⟨0, by omega⟩ * ∏ k : Fin (n - 2), x ⟨k.val + 1, by omega⟩ : ℝ) : ℂ) := by
    rw [show (Complex.I * (m₀ ^ 2 : ℂ) / 2) * (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
      ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) = ((m₀ ^ 2 : ℝ) : ℂ) * ((Complex.I / 2) *
      (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
        ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I))) by push_cast; ring, huniv, hm₀_sq,
      Complex.ofReal_mul]
  obtain ⟨K, rfl⟩ := hn
  have hsplit : x ⟨0, by omega⟩ * ∏ k : Fin (2 * K + 1 - 2), x ⟨k.val + 1, by omega⟩ =
      ∏ k : Fin (2 * K), x ⟨0 + k.val, by omega⟩ := by
    rw [← show (∏ k : Fin ((2 * K + 1 - 2) + 1), x ⟨k.val, by omega⟩) =
      x ⟨0, by omega⟩ * ∏ k : Fin (2 * K + 1 - 2), x ⟨k.val + 1, by omega⟩ from by
      rw [Fin.prod_univ_succ]; simp]
    exact prod_fin_eq (by omega) fun i ↦ by simp
  have hpairs := prod_even_pairs F 0 K (by omega); dsimp only at hpairs
  have hcast : (∏ j : Fin K, (m ⟨0 + 2 * j.val, by omega⟩ ^ 2 + 1)) =
      ∏ j : Fin ((2 * K + 1 - 1) / 2), (m ⟨2 * j.val, by omega⟩ ^ 2 + 1) :=
    prod_fin_eq (by omega) fun j ↦ by simp
  rw [hmul_lhs, hsplit, hpairs, hcast, Complex.ofReal_prod, sub_self]

/-- **Mathews--Zymaris Even-Flower Curvature Theorem** (complex product form): for any
`CircleFlower n` with `Even n`,
`(I / 2) * (∏ j, (m j - I) - ∏ j, (m j + I)) = ∏ j : Fin (n / 2 - 1), (m (2j + 1) ^ 2 + 1)`. -/
theorem mathews_even {n : ℕ} (F : CircleFlower n) (hn : Even n) :
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    (Complex.I / 2) *
        (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
          ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) -
      ∏ j : Fin (n / 2 - 1),
        ((m ⟨2 * j.val + 1, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1 : ℝ) : ℂ) =
      0 := by
  intro m; have hn3 : 3 ≤ n := F.three_le
  let x : Fin n → ℝ := fun k ↦ F.petalCurvature k / F.centerCurvature + 1
  have huniv := universal_flower_prod_identity F; dsimp only at huniv
  obtain ⟨K, _⟩ := hn
  have hsplit : ∏ k : Fin (n - 2), x ⟨k.val + 1, by omega⟩ =
      ∏ k : Fin (2 * (K - 1)), x ⟨1 + k.val, by omega⟩ :=
    prod_fin_eq (by omega) fun k ↦ by simp [Nat.add_comm]
  have hpairs := prod_even_pairs F 1 (K - 1) (by omega); dsimp only at hpairs
  have hcast : (∏ j : Fin (K - 1), (m ⟨1 + 2 * j.val, by omega⟩ ^ 2 + 1)) =
      ∏ j : Fin (n / 2 - 1), (m ⟨2 * j.val + 1, by omega⟩ ^ 2 + 1) :=
    prod_fin_eq (by omega) fun j ↦ by simp [Nat.add_comm]
  rw [huniv, hsplit, hpairs, hcast, Complex.ofReal_prod, sub_self]

private lemma I_div_two_mul_neg_I_pow_sub_I_pow :
    ∀ d : ℕ, (Complex.I / 2) * ((-Complex.I) ^ d - Complex.I ^ d) =
      if d % 2 = 1 then (((-1 : ℝ) ^ (d / 2) : ℝ) : ℂ) else 0
  | 0 => by simp
  | 1 => by ring_nf; simp [Complex.I_sq]
  | d + 2 => by
    have ihd := I_div_two_mul_neg_I_pow_sub_I_pow d
    have hpow1 : (-Complex.I) ^ (d + 2) = -((-Complex.I) ^ d) := by
      rw [pow_add]; ring_nf; simp [Complex.I_sq]
    have hpow2 : Complex.I ^ (d + 2) = -(Complex.I ^ d) := by rw [pow_add, Complex.I_sq]; ring
    rw [hpow1, hpow2, show (Complex.I / 2) * (-((-Complex.I) ^ d) - -(Complex.I ^ d)) =
      -((Complex.I / 2) * ((-Complex.I) ^ d - Complex.I ^ d)) by ring, ihd,
      show (d + 2) % 2 = d % 2 by omega, show (d + 2) / 2 = d / 2 + 1 by omega]
    split_ifs <;> [ (push_cast; ring); simp ]

private lemma imag_part_prod_sub_I (N : ℕ) (a : Fin N → ℝ) :
    (Complex.I / 2) * (∏ j : Fin N, ((a j : ℂ) - Complex.I) -
        ∏ j : Fin N, ((a j : ℂ) + Complex.I)) =
      ((∑ K ∈ (Finset.univ : Finset (Fin N)).powerset.filter
          (fun K ↦ (N - K.card) % 2 = 1),
        (-1 : ℝ) ^ ((N - K.card) / 2) * ∏ k ∈ K, a k : ℝ) : ℂ) := by
  simp_rw [sub_eq_add_neg _ Complex.I, Finset.prod_add, Finset.prod_const]
  have hcard : ∀ K ∈ (Finset.univ : Finset (Fin N)).powerset,
      (Finset.univ \ K).card = N - K.card := fun K hK ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hK), Finset.card_univ, Fintype.card_fin]
  have hsum : (Complex.I / 2) *
      (∑ x ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∏ x_1 ∈ x, (a x_1 : ℂ)) * (-Complex.I) ^ (Finset.univ \ x).card -
        ∑ x ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∏ x_1 ∈ x, (a x_1 : ℂ)) * Complex.I ^ (Finset.univ \ x).card) =
      ∑ K ∈ (Finset.univ : Finset (Fin N)).powerset,
        if (N - K.card) % 2 = 1 then
          (((-1 : ℝ) ^ ((N - K.card) / 2) * ∏ k ∈ K, a k : ℝ) : ℂ) else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [hcard K hK, ← mul_sub, mul_left_comm, I_div_two_mul_neg_I_pow_sub_I_pow]
    split_ifs <;> [ (push_cast; ring); simp ]
  rw [Complex.ofReal_sum]; rwa [← Finset.sum_filter] at hsum

/-- **Mathews--Zymaris Odd-Flower Curvature Theorem** (real subset-sum form): for any
`CircleFlower n` with `Odd n`,
`m₀ ^ 2 * ∑_{|K| ≡ n (mod 2)} (-1)^((n - 1 - |K|)/2) ∏_{k ∈ K} m_k = ∏_{j} (m_{2j} ^ 2 + 1)`.
-/
theorem mathews_odd_subset_sum {n : ℕ} (F : CircleFlower n) (hn : Odd n) :
    let m₀ := mathewsRootZero F.centerCurvature (F.petalCurvature ⟨0, by have := F.three_le; omega⟩)
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    m₀ ^ 2 *
        ∑ K ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter
          (fun K ↦ (n - 1 - K.card) % 2 = 1),
          (-1 : ℝ) ^ ((n - 1 - K.card) / 2) * ∏ k ∈ K, m k =
      ∏ j : Fin ((n - 1) / 2),
        (m ⟨2 * j.val, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1) := by
  intro m₀ m
  have hC := F.mathews_odd hn; dsimp only at hC
  rw [show (Complex.I * (m₀ ^ 2 : ℂ) / 2) * (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
    ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) = ((m₀ ^ 2 : ℝ) : ℂ) * ((Complex.I / 2) *
    (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
      ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I))) by push_cast; ring,
    imag_part_prod_sub_I (n - 1) m, ← Complex.ofReal_mul, ← Complex.ofReal_prod] at hC
  exact Complex.ofReal_injective (sub_eq_zero.mp hC)

/-- **Mathews--Zymaris Even-Flower Curvature Theorem** (real subset-sum form): for any
`CircleFlower n` with `Even n`,
`∑_{|K| ≢ n (mod 2)} (-1)^((n - 1 - |K|)/2) ∏_{k ∈ K} m_k = ∏_{j} (m_{2j+1} ^ 2 + 1)`. -/
theorem mathews_even_subset_sum {n : ℕ} (F : CircleFlower n) (hn : Even n) :
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    ∑ K ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter
        (fun K ↦ (n - 1 - K.card) % 2 = 1),
        (-1 : ℝ) ^ ((n - 1 - K.card) / 2) * ∏ k ∈ K, m k =
      ∏ j : Fin (n / 2 - 1),
        (m ⟨2 * j.val + 1, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1) := by
  intro m
  have hC := F.mathews_even hn; dsimp only at hC
  rw [imag_part_prod_sub_I (n - 1) m, ← Complex.ofReal_prod] at hC
  exact Complex.ofReal_injective (sub_eq_zero.mp hC)

private lemma three_flower_clear {κInf κ₀ κ₁ κ₂ : ℝ} (hκInf : κInf ≠ 0)
    (hquad : ((κ₀ / κInf + 1) + (κ₁ / κInf + 1) - (κ₂ / κInf + 1)) ^ 2 =
      4 * ((κ₀ / κInf + 1) * (κ₁ / κInf + 1) - 1)) :
    (κInf + κ₀ + κ₁ + κ₂) ^ 2 = 2 * (κInf ^ 2 + κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2) := by
  have hmul := congrArg (· * κInf ^ 2) hquad
  have h1 : ((κ₀ / κInf + 1) + (κ₁ / κInf + 1) - (κ₂ / κInf + 1)) ^ 2 * κInf ^ 2 =
      (κ₀ + κ₁ - κ₂ + κInf) ^ 2 := by field_simp; ring
  have h2 : 4 * ((κ₀ / κInf + 1) * (κ₁ / κInf + 1) - 1) * κInf ^ 2 =
      4 * ((κ₀ + κInf) * (κ₁ + κInf) - κInf ^ 2) := by field_simp
  rw [h1, h2] at hmul; linarith

/-- **Descartes' Circle Theorem for $3$-Flowers**: deduced directly from `CircleFlower.mathews_odd`
at `n = 3`. For any `F : CircleFlower 3`, the central curvature `κInf = F.centerCurvature` and petal
curvatures `κ₀, κ₁, κ₂` satisfy
`(κInf + κ₀ + κ₁ + κ₂) ^ 2 = 2 * (κInf ^ 2 + κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2)`. -/
theorem three_flower_descartes (F : CircleFlower 3) :
    let κInf := F.centerCurvature
    let κ₀ := F.petalCurvature 0; let κ₁ := F.petalCurvature 1; let κ₂ := F.petalCurvature 2
    (κInf + κ₀ + κ₁ + κ₂) ^ 2 = 2 * (κInf ^ 2 + κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2) := by
  intro κInf κ₀ κ₁ κ₂
  have hodd := F.mathews_odd_subset_sum (by decide : Odd 3)
  let m₀ := mathewsRootZero κInf κ₀; let m₁ := mathewsRoot κInf κ₀ κ₁
  let m₂ := mathewsRoot κInf κ₁ κ₂
  have hprod_eval : m₀ ^ 2 * (m₁ + m₂) = m₁ ^ 2 + 1 := by
    have hset : (Finset.univ : Finset (Fin 2)).powerset.filter (fun K ↦ (2 - K.card) % 2 = 1) =
        {{0}, {1}} := by decide
    dsimp only at hodd
    rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton, Fin.prod_univ_one] at hodd
    simpa [m₀, m₁, m₂, κInf, κ₀, κ₁, κ₂] using hodd
  have hκInf := F.centerCurvature_pos; have hκ₀ := F.petalCurvature_pos 0
  have hκ₁ := F.petalCurvature_pos 1; have hκ₂ := F.petalCurvature_pos 2
  let x₀ := κ₀ / κInf + 1; let x₁ := κ₁ / κInf + 1; let x₂ := κ₂ / κInf + 1
  have hm₀_sq : m₀ ^ 2 = x₀ := sq_mathewsRootZero hκInf hκ₀.le
  have hm₁_sq : m₁ ^ 2 = x₀ * x₁ - 1 := by
    rw [sq_mathewsRoot hκInf hκ₀.le hκ₁.le]; dsimp only [x₀, x₁]; ring
  have hm₂_sq : m₂ ^ 2 = x₁ * x₂ - 1 := by
    rw [sq_mathewsRoot hκInf hκ₁.le hκ₂.le]; dsimp only [x₁, x₂]; ring
  rw [hm₀_sq, hm₁_sq, sub_add_cancel] at hprod_eval
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; positivity
  have hsum_m : m₁ + m₂ = x₁ := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hprod_eval : x₀ * (m₁ + m₂ - x₁) = 0)).resolve_left hx₀_pos.ne')
  have hsq_m₂ : (x₁ - m₁) ^ 2 = x₁ * x₂ - 1 := by rw [← eq_sub_of_add_eq' hsum_m, hm₂_sq]
  have hx_m₁ : x₀ + x₁ - x₂ = 2 * m₁ := sub_eq_zero.mp ((mul_eq_zero.mp (by
    dsimp only [x₀, x₁, x₂] at hm₁_sq hsq_m₂ ⊢; linear_combination -hm₁_sq + hsq_m₂ :
    x₁ * (x₀ + x₁ - x₂ - 2 * m₁) = 0)).resolve_left hx₁_pos.ne')
  exact three_flower_clear hκInf.ne' (by rw [hx_m₁]; linear_combination 4 * hm₁_sq)

private lemma quartic_of_mathews_rel {x₀ x₁ x₂ x₃ m₀ m₁ m₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hm₀ : m₀ ^ 2 = x₀ * x₁ - 1) (hm₁ : m₁ ^ 2 = x₁ * x₂ - 1) (hm₂ : m₂ ^ 2 = x₂ * x₃ - 1)
    (hrel : m₀ * m₁ + m₀ * m₂ + m₁ * m₂ - 1 = m₁ ^ 2 + 1) :
    16 * x₀ * x₁ * x₂ * x₃ = (x₀ - x₂) ^ 2 * (x₁ - x₃) ^ 2 + 8 * (x₀ + x₂) * (x₁ + x₃) := by
  have hsq1 := congrArg (· ^ 2) (by linarith : m₀ * (m₁ + m₂) = x₁ * x₂ + 1 - m₁ * m₂)
  have hstep1' : 2 * (x₀ + x₂) * (m₁ * m₂) = x₂ * (x₁ + x₃) * (x₂ - x₀) + 2 * (x₀ + x₂) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hsq1 - (m₁ + m₂) ^ 2 * hm₀ - (x₀ * x₁ - 1 - m₂ ^ 2) * hm₁ -
        (x₀ * x₁ - x₁ * x₂) * hm₂ :
      x₁ * (2 * (x₀ + x₂) * (m₁ * m₂) -
        (x₂ * (x₁ + x₃) * (x₂ - x₀) + 2 * (x₀ + x₂))) = 0)).resolve_left hx₁)
  have hsq2 := congrArg (· ^ 2) hstep1'
  have hstep3 : x₂ ^ 2 * (16 * x₀ * x₁ * x₂ * x₃ -
      ((x₀ - x₂) ^ 2 * (x₁ - x₃) ^ 2 + 8 * (x₀ + x₂) * (x₁ + x₃))) = 0 := by
    linear_combination hsq2 - 4 * (x₀ + x₂) ^ 2 * (m₂ ^ 2 * hm₁ + (x₁ * x₂ - 1) * hm₂)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hstep3).resolve_left (pow_ne_zero 2 hx₂))

private lemma four_flower_clear {κInf κ₀ κ₁ κ₂ κ₃ : ℝ} (hκInf : κInf ≠ 0)
    (hx : 16 * (κ₀ / κInf + 1) * (κ₁ / κInf + 1) * (κ₂ / κInf + 1) * (κ₃ / κInf + 1) =
      ((κ₀ / κInf + 1) - (κ₂ / κInf + 1)) ^ 2 * ((κ₁ / κInf + 1) - (κ₃ / κInf + 1)) ^ 2 +
        8 * ((κ₀ / κInf + 1) + (κ₂ / κInf + 1)) * ((κ₁ / κInf + 1) + (κ₃ / κInf + 1))) :
    16 * (κInf + κ₀) * (κInf + κ₁) * (κInf + κ₂) * (κInf + κ₃) =
      (κ₀ - κ₂) ^ 2 * (κ₁ - κ₃) ^ 2 +
        8 * κInf ^ 2 * (2 * κInf + κ₀ + κ₂) * (2 * κInf + κ₁ + κ₃) := by
  field_simp at hx; linear_combination hx

/-- **Mathews--Zymaris $4$-Flower Curvature Quartic**: deduced directly from
`CircleFlower.mathews_even` at `n = 4`. For any `F : CircleFlower 4`, the central curvature
`κInf = F.centerCurvature` and petal curvatures `κ₀, κ₁, κ₂, κ₃` satisfy
`16 * (κInf + κ₀) * (κInf + κ₁) * (κInf + κ₂) * (κInf + κ₃) =
(κ₀ - κ₂) ^ 2 * (κ₁ - κ₃) ^ 2 + 8 * κInf ^ 2 * (2 * κInf + κ₀ + κ₂) * (2 * κInf + κ₁ + κ₃)`. -/
theorem four_flower_quartic (F : CircleFlower 4) :
    let κInf := F.centerCurvature
    let κ₀ := F.petalCurvature 0; let κ₁ := F.petalCurvature 1
    let κ₂ := F.petalCurvature 2; let κ₃ := F.petalCurvature 3
    16 * (κInf + κ₀) * (κInf + κ₁) * (κInf + κ₂) * (κInf + κ₃) =
      (κ₀ - κ₂) ^ 2 * (κ₁ - κ₃) ^ 2 +
        8 * κInf ^ 2 * (2 * κInf + κ₀ + κ₂) * (2 * κInf + κ₁ + κ₃) := by
  intro κInf κ₀ κ₁ κ₂ κ₃
  have heven := F.mathews_even_subset_sum (by decide : Even 4)
  let m₀ := mathewsRoot κInf κ₀ κ₁; let m₁ := mathewsRoot κInf κ₁ κ₂
  let m₂ := mathewsRoot κInf κ₂ κ₃
  have hprod_eval : m₀ * m₁ + m₀ * m₂ + m₁ * m₂ - 1 = m₁ ^ 2 + 1 := by
    have hset : (Finset.univ : Finset (Fin 3)).powerset.filter (fun K ↦ (3 - K.card) % 2 = 1) =
        {{0, 1}, {0, 2}, {1, 2}, ∅} := by decide
    dsimp only at heven
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at heven
    simp only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_empty] at heven
    dsimp only [m₀, m₁, m₂, κInf, κ₀, κ₁, κ₂, κ₃] at heven ⊢
    norm_num [mathewsRoot] at heven ⊢; linarith
  have hκInf := F.centerCurvature_pos; have hκ₀ := F.petalCurvature_pos 0
  have hκ₁ := F.petalCurvature_pos 1; have hκ₂ := F.petalCurvature_pos 2
  have hκ₃ := F.petalCurvature_pos 3
  let x₀ := κ₀ / κInf + 1; let x₁ := κ₁ / κInf + 1; let x₂ := κ₂ / κInf + 1; let x₃ := κ₃ / κInf + 1
  have hm₀_sq : m₀ ^ 2 = x₀ * x₁ - 1 := by
    rw [sq_mathewsRoot hκInf hκ₀.le hκ₁.le]; dsimp only [x₀, x₁]; ring
  have hm₁_sq : m₁ ^ 2 = x₁ * x₂ - 1 := by
    rw [sq_mathewsRoot hκInf hκ₁.le hκ₂.le]; dsimp only [x₁, x₂]; ring
  have hm₂_sq : m₂ ^ 2 = x₂ * x₃ - 1 := by
    rw [sq_mathewsRoot hκInf hκ₂.le hκ₃.le]; dsimp only [x₂, x₃]; ring
  exact four_flower_clear hκInf.ne' (quartic_of_mathews_rel (by positivity : x₁ ≠ 0)
    (by positivity : x₂ ≠ 0) hm₀_sq hm₁_sq hm₂_sq hprod_eval)

end CircleFlower

section ConcreteWitnesses

private lemma isExtTangent_mk_iff (z₁ z₂ : ℂ) (r₁ r₂ : ℝ) :
    (⟨z₁, r₁⟩ : Sphere ℂ).IsExtTangent ⟨z₂, r₂⟩ ↔
      Complex.normSq (z₁ - z₂) = (r₁ + r₂) ^ 2 ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ := by
  rw [Sphere.isExtTangent_iff_dist_center]; refine and_congr_left fun ⟨hr₁, hr₂⟩ ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg (add_nonneg hr₁ hr₂), dist_eq_norm, ← Complex.normSq_eq_norm_sq]

private lemma ccwAngle_lt_of_cross_pos_of_cross_neg {u v w : ℂ}
    (h1 : 0 < complexCross u v) (h2 : complexCross u w < 0) :
    PlanarPacking.ccwAngle u v < PlanarPacking.ccwAngle u w := by
  have hu : u ≠ 0 := by
    rintro rfl; rw [complexCross_re_im] at h2; simp only [Complex.zero_re, Complex.zero_im,
      zero_mul, sub_self, lt_self_iff_false] at h2
  have him : (w / u).im < 0 := neg_of_mul_neg_right (by
    rw [← Complex.im_ofReal_mul, ← CircleFlower.starRingEnd_mul_eq_normSq_mul_div hu]; exact h2)
    (Complex.normSq_pos.mpr hu).le
  have hgt : Real.pi < PlanarPacking.ccwAngle u w := by
    rw [PlanarPacking.ccwAngle_def, ite_eq_right (Complex.arg_neg_iff.mpr him).not_ge]
    linarith [Complex.neg_pi_lt_arg (w / u)]
  exact (CircleFlower.ccwAngle_pos_and_lt_pi_of_complexCross_pos h1).2.trans hgt

private lemma div_re_im_of_cross_pos {u v : ℂ} (hcross : 0 < complexCross u v) :
    0 < (v / u).im ∧
      ((0 < complexDot u v → 0 < (v / u).re) ∧ (complexDot u v < 0 → (v / u).re < 0)) := by
  have hu : u ≠ 0 := by
    rintro rfl; rw [complexCross_re_im] at hcross; simp only [Complex.zero_re, Complex.zero_im,
      zero_mul, sub_self, lt_self_iff_false] at hcross
  have hns := (Complex.normSq_pos.mpr hu).le
  have hmul := @CircleFlower.starRingEnd_mul_eq_normSq_mul_div u v hu
  refine ⟨pos_of_mul_pos_right (by rw [← Complex.im_ofReal_mul, ← hmul]; exact hcross) hns,
    fun hd ↦ pos_of_mul_pos_right (by rw [← Complex.re_ofReal_mul, ← hmul]; exact hd) hns,
    fun hd ↦ neg_of_mul_neg_right (by rw [← Complex.re_ofReal_mul, ← hmul]; exact hd) hns⟩

private lemma ccwAngle_lt_pi_div_two_of_dot_pos {u v : ℂ}
    (hcross : 0 < complexCross u v) (hdot : 0 < complexDot u v) :
    PlanarPacking.ccwAngle u v < Real.pi / 2 := by
  rcases div_re_im_of_cross_pos hcross with ⟨him, hp, _⟩
  rw [PlanarPacking.ccwAngle_def, ite_eq_left (Complex.arg_nonneg_iff.mpr him.le)]
  exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hp hdot))

private lemma pi_div_two_lt_ccwAngle_of_dot_neg {u v : ℂ}
    (hcross : 0 < complexCross u v) (hdot : complexDot u v < 0) :
    Real.pi / 2 < PlanarPacking.ccwAngle u v := by
  rcases div_re_im_of_cross_pos hcross with ⟨him, _, hn⟩; have hre := hn hdot
  rw [PlanarPacking.ccwAngle_def, ite_eq_left (Complex.arg_nonneg_iff.mpr him.le)]
  exact lt_of_not_ge (fun h ↦ by
    rw [Complex.arg_le_pi_div_two_iff] at h; rcases h with h1 | h2 <;> linarith)

/-- Concrete positive witness: a Gaussian-integer $3$-flower `gaussianThreeFlower : CircleFlower 3`
with central circle `⟨0, 1⟩` and three petals `⟨-4, 3⟩`, `⟨5 - 12i, 12⟩`, `⟨5 + 12i, 12⟩`
realizing the $(3, 4, 5)$ and $(5, 12, 13)$ Pythagorean triples. -/
@[expose]
noncomputable def gaussianThreeFlower : CircleFlower 3 where
  centerCircle := ⟨0, 1⟩
  petals j := match j with | 0 => ⟨-4, 3⟩ | 1 => ⟨⟨5, -12⟩, 12⟩ | 2 => ⟨⟨5, 12⟩, 12⟩
  three_le := le_refl 3
  center_radius_pos := by norm_num
  petal_radius_pos j := by fin_cases j <;> norm_num
  extTangent_center j := by
    fin_cases j <;> simp only [isExtTangent_mk_iff] <;> norm_num [Complex.normSq_apply]
  extTangent_petal j := by
    fin_cases j <;> simp only [isExtTangent_mk_iff] <;> norm_num [Complex.normSq_apply]
  isCCW := true
  cyclicOrder := by
    simp only [↓reduceIte]; intro j k hkj hkn
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hkj | exact absurd rfl hkn | simp only [sub_zero]
    all_goals
      apply ccwAngle_lt_of_cross_pos_of_cross_neg <;> (simp only [complexCross_re_im]; norm_num)
  sector_oriented := by
    simp only [↓reduceIte]; intro j; fin_cases j <;> simp only [complexCross_re_im] <;> norm_num

/-- Central circle of `gaussianThreeFlower`. -/
@[simp]
theorem gaussianThreeFlower_centerCircle : gaussianThreeFlower.centerCircle = ⟨0, 1⟩ := rfl

/-- Explicit petal circles of `gaussianThreeFlower`. -/
theorem gaussianThreeFlower_petals_def (j : Fin 3) :
    gaussianThreeFlower.petals j =
      match j with | 0 => ⟨-4, 3⟩ | 1 => ⟨⟨5, -12⟩, 12⟩ | 2 => ⟨⟨5, 12⟩, 12⟩ := rfl

/-- Central curvature of `gaussianThreeFlower` equals `1`. -/
theorem gaussianThreeFlower_centerCurvature : gaussianThreeFlower.centerCurvature = 1 := by
  rw [CircleFlower.centerCurvature_def, gaussianThreeFlower_centerCircle]; norm_num

/-- Petal curvatures of `gaussianThreeFlower` equal `1 / 3`, `1 / 12`, and `1 / 12`. -/
theorem gaussianThreeFlower_petalCurvature (j : Fin 3) :
    gaussianThreeFlower.petalCurvature j = ![1 / 3, 1 / 12, 1 / 12] j := by
  rw [CircleFlower.petalCurvature_def, gaussianThreeFlower_petals_def]
  fin_cases j <;> norm_num

/-- Concrete positive witness: a rational $4$-flower `rationalFourFlower : CircleFlower 4` with
central circle `⟨0, 1⟩` and petals `⟨-4, 3⟩`, `⟨5 - 12i, 12⟩`, `⟨3/2, 1/2⟩`, `⟨5 + 12i, 12⟩`
realizing the $(3, 4, 5)$, $(5, 12, 13)$, and $(7, 24, 25)$ Pythagorean triples. -/
@[expose]
noncomputable def rationalFourFlower : CircleFlower 4 where
  centerCircle := ⟨0, 1⟩
  petals j := match j with
    | 0 => ⟨-4, 3⟩ | 1 => ⟨⟨5, -12⟩, 12⟩ | 2 => ⟨3 / 2, 1 / 2⟩ | 3 => ⟨⟨5, 12⟩, 12⟩
  three_le := by decide
  center_radius_pos := by norm_num
  petal_radius_pos j := by fin_cases j <;> norm_num
  extTangent_center j := by
    fin_cases j <;> simp only [isExtTangent_mk_iff] <;> norm_num [Complex.normSq_apply]
  extTangent_petal j := by
    fin_cases j <;> simp only [isExtTangent_mk_iff] <;> norm_num [Complex.normSq_apply]
  isCCW := true
  cyclicOrder := by
    simp only [↓reduceIte]; intro j k hkj hkn
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hkj | exact absurd rfl hkn | simp only [sub_zero]
    · have hpi : PlanarPacking.ccwAngle (-4 : ℂ) (3 / 2) = Real.pi := by
        rw [PlanarPacking.ccwAngle_def, show (3 / 2 : ℂ) / (-4 : ℂ) = ((-3 / 8 : ℝ) : ℂ) by
          push_cast; ring, Complex.arg_ofReal_of_neg (by norm_num), ite_eq_left Real.pi_pos.le]
      exact hpi ▸ (CircleFlower.ccwAngle_pos_and_lt_pi_of_complexCross_pos
        (by simp only [complexCross_re_im]; norm_num : 0 < complexCross (-4 : ℂ) ⟨5, -12⟩)).2
    · apply ccwAngle_lt_of_cross_pos_of_cross_neg <;> (simp only [complexCross_re_im]; norm_num)
    · apply ccwAngle_lt_of_cross_pos_of_cross_neg <;> (simp only [complexCross_re_im]; norm_num)
    · exact (ccwAngle_lt_pi_div_two_of_dot_pos (by simp only [complexCross_re_im]; norm_num)
        (by simp only [complexDot_re_im]; norm_num)).trans
        (pi_div_two_lt_ccwAngle_of_dot_neg (by simp only [complexCross_re_im]; norm_num)
          (by simp only [complexDot_re_im]; norm_num))
    · have hpi : PlanarPacking.ccwAngle (3 / 2 : ℂ) (-4) = Real.pi := by
        rw [PlanarPacking.ccwAngle_def, show (-4 : ℂ) / (3 / 2 : ℂ) = ((-8 / 3 : ℝ) : ℂ) by
          push_cast; ring, Complex.arg_ofReal_of_neg (by norm_num), ite_eq_left Real.pi_pos.le]
      exact hpi ▸ (CircleFlower.ccwAngle_pos_and_lt_pi_of_complexCross_pos
        (by simp only [complexCross_re_im]; norm_num : 0 < complexCross (3 / 2 : ℂ) ⟨5, 12⟩)).2
    all_goals
      apply ccwAngle_lt_of_cross_pos_of_cross_neg <;> (simp only [complexCross_re_im]; norm_num)
  sector_oriented := by
    simp only [↓reduceIte]; intro j; fin_cases j <;> simp only [complexCross_re_im] <;> norm_num

/-- Central circle of `rationalFourFlower`. -/
@[simp]
theorem rationalFourFlower_centerCircle : rationalFourFlower.centerCircle = ⟨0, 1⟩ := rfl

/-- Explicit petal circles of `rationalFourFlower`. -/
theorem rationalFourFlower_petals_def (j : Fin 4) :
    rationalFourFlower.petals j = match j with
      | 0 => ⟨-4, 3⟩ | 1 => ⟨⟨5, -12⟩, 12⟩ | 2 => ⟨3 / 2, 1 / 2⟩ | 3 => ⟨⟨5, 12⟩, 12⟩ := rfl

/-- Central curvature of `rationalFourFlower` equals `1`. -/
theorem rationalFourFlower_centerCurvature : rationalFourFlower.centerCurvature = 1 := by
  rw [CircleFlower.centerCurvature_def, rationalFourFlower_centerCircle]; norm_num

/-- Petal curvatures of `rationalFourFlower` equal `1 / 3`, `1 / 12`, `2`, and `1 / 12`. -/
theorem rationalFourFlower_petalCurvature (j : Fin 4) :
    rationalFourFlower.petalCurvature j = ![1 / 3, 1 / 12, 2, 1 / 12] j := by
  rw [CircleFlower.petalCurvature_def, rationalFourFlower_petals_def]
  fin_cases j <;> norm_num

end ConcreteWitnesses

end CircleFlowers

end EuclideanGeometry
