module

public import PaperLib.Algebra.Field.CrossRatio
public import PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solid-Angle Euler–Oosterhout Formulas and Rudenko Cross-Ratio Identities

Face-perimeter products `Affine.Simplex.facePerimeterProd`, the Euler–Oosterhout solid-angle
denominator `Affine.Simplex.eulerOosterhoutDenom`, Euler–Oosterhout complex exponential and
half-angle cotangent formulas for tetrahedral solid angles, strict vertex-order monotonicities
relating face perimeters, vertex edge sums, solid angles, and vertex dihedral sums, and
Rudenko's cross-ratio invariance between `exp (I * Ω_m)` and opposite face perimeters `P_m`.

## Main declarations

- `Affine.Simplex.facePerimeterProd`, `Affine.Simplex.facePerimeterProd_def`,
  `Affine.Simplex.facePerimeterProd_pos`, `Affine.Simplex.facePerimeterProd_map`,
  `Affine.Simplex.facePerimeterProd_reindex`.
- `Affine.Simplex.eulerOosterhoutDenom`, `Affine.Simplex.eulerOosterhoutDenom_def`,
  `Affine.Simplex.eulerOosterhoutDenom_pos`, `Affine.Simplex.eulerOosterhoutDenom_map`,
  `Affine.Simplex.eulerOosterhoutDenom_reindex`.
- `Affine.Simplex.eulerOosterhout_moebius_denom_ne_zero`,
  `Affine.Simplex.exp_I_mul_solidAngle_eq`, `Affine.Simplex.cot_solidAngle_div_two_eq`.
- `Affine.Simplex.facePerimeter_lt_iff_solidAngle_lt`,
  `Affine.Simplex.facePerimeter_eq_iff_solidAngle_eq`,
  `Affine.Simplex.vertexEdgeSum_gt_iff_facePerimeter_lt`,
  `Affine.Simplex.vertexEdgeSum_gt_iff_solidAngle_lt`,
  `Affine.Simplex.vertexEdgeSum_gt_iff_vertexDihedralSum_lt`,
  `Affine.Simplex.vertexEdgeSum_eq_iff_vertexDihedralSum_eq`.
- `Affine.Simplex.crossRatio_exp_I_mul_solidAngle_eq_crossRatio_facePerimeter`,
  `Affine.Simplex.crossRatio_exp_I_mul_solidAngle_one_eq_crossRatio_facePerimeter_zero`.

## References

* Daniil Rudenko, *Joseph Wolstenholme and the Trigonometry of Tetrahedra*, arXiv:2401.13188
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

private lemma dist_pos_of_ne (T : Affine.Simplex ℝ P 3) {a b : Fin 4} (hab : a ≠ b) :
    0 < dist (T.points a) (T.points b) :=
  dist_pos.mpr (T.independent.injective.ne hab)

/-! ### 1. Face-perimeter product and Euler–Oosterhout denominator -/

section SolidAngleInvariants

/-- The product `Q = P₀ P₁ P₂ P₃` of the four triangular face perimeters of a tetrahedron `T`. -/
noncomputable def facePerimeterProd (T : Affine.Simplex ℝ P 3) : ℝ :=
  ∏ m : Fin 4, T.facePerimeter m

/-- Definitional unfolding of `Affine.Simplex.facePerimeterProd`. -/
theorem facePerimeterProd_def (T : Affine.Simplex ℝ P 3) :
    T.facePerimeterProd = ∏ m : Fin 4, T.facePerimeter m := by
  rw [facePerimeterProd]

/-- The product of the four face perimeters of a nondegenerate tetrahedron is strictly
positive. -/
theorem facePerimeterProd_pos (T : Affine.Simplex ℝ P 3) : 0 < T.facePerimeterProd := by
  rw [facePerimeterProd_def]
  exact Finset.prod_pos fun m _ ↦ T.facePerimeter_pos m

@[simp]
theorem facePerimeterProd_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) :
    (T.map f.toAffineMap f.injective).facePerimeterProd = T.facePerimeterProd := by
  simp [facePerimeterProd_def]

@[simp]
theorem facePerimeterProd_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).facePerimeterProd = T.facePerimeterProd := by
  rw [facePerimeterProd_def, facePerimeterProd_def]
  simp_rw [facePerimeter_reindex]
  exact Fintype.prod_equiv e.symm _ (fun m ↦ T.facePerimeter m) fun _ ↦ rfl

/-- The Euler–Oosterhout solid-angle denominator
`(∑ l_{ab})(l₀₁ l₂₃ + l₀₂ l₁₃ + l₀₃ l₁₂) + l₀₁ l₀₂ l₁₂ + l₀₁ l₀₃ l₁₃ + l₀₂ l₀₃ l₂₃ +`
`l₁₂ l₁₃ l₂₃`. -/
noncomputable def eulerOosterhoutDenom (T : Affine.Simplex ℝ P 3) : ℝ :=
  let d : Fin 4 → Fin 4 → ℝ := fun a b ↦ dist (T.points a) (T.points b)
  (d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3) *
      (d 0 1 * d 2 3 + d 0 2 * d 1 3 + d 0 3 * d 1 2) +
    d 0 1 * d 0 2 * d 1 2 + d 0 1 * d 0 3 * d 1 3 +
    d 0 2 * d 0 3 * d 2 3 + d 1 2 * d 1 3 * d 2 3

/-- Definitional unfolding of `Affine.Simplex.eulerOosterhoutDenom`. -/
theorem eulerOosterhoutDenom_def (T : Affine.Simplex ℝ P 3) :
    T.eulerOosterhoutDenom =
      let d : Fin 4 → Fin 4 → ℝ := fun a b ↦ dist (T.points a) (T.points b)
      (d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3) *
          (d 0 1 * d 2 3 + d 0 2 * d 1 3 + d 0 3 * d 1 2) +
        d 0 1 * d 0 2 * d 1 2 + d 0 1 * d 0 3 * d 1 3 +
        d 0 2 * d 0 3 * d 2 3 + d 1 2 * d 1 3 * d 2 3 := by
  rw [eulerOosterhoutDenom]

/-- The Euler–Oosterhout denominator of a nondegenerate tetrahedron is strictly positive. -/
theorem eulerOosterhoutDenom_pos (T : Affine.Simplex ℝ P 3) : 0 < T.eulerOosterhoutDenom := by
  rw [eulerOosterhoutDenom_def]
  have h01 := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 1)
  have h02 := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 3)
  have h12 := T.dist_pos_of_ne (by decide : (1 : Fin 4) ≠ 2)
  have h13 := T.dist_pos_of_ne (by decide : (1 : Fin 4) ≠ 3)
  have h23 := T.dist_pos_of_ne (by decide : (2 : Fin 4) ≠ 3)
  positivity

@[simp]
theorem eulerOosterhoutDenom_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) :
    (T.map f.toAffineMap f.injective).eulerOosterhoutDenom = T.eulerOosterhoutDenom := by
  simp [eulerOosterhoutDenom_def, f.dist_map]

private lemma eulerOosterhoutDenom_eq_symm (T : Affine.Simplex ℝ P 3) :
    T.eulerOosterhoutDenom =
      ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, dist (T.points a) (T.points b)) *
          ((1 / 8 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, dist (T.points a) (T.points b) *
            ((∑ x : Fin 4, ∑ y : Fin 4, dist (T.points x) (T.points y)) -
              2 * (∑ y : Fin 4, dist (T.points a) (T.points y) +
                ∑ y : Fin 4, dist (T.points b) (T.points y)) +
              2 * dist (T.points a) (T.points b))) +
        (1 / 6 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          dist (T.points a) (T.points b) * dist (T.points b) (T.points c) *
            dist (T.points c) (T.points a) := by
  rw [eulerOosterhoutDenom_def]
  dsimp only
  simp only [Fin.sum_univ_four, dist_self, dist_comm]
  ring

@[simp]
theorem eulerOosterhoutDenom_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) :
    (T.reindex e).eulerOosterhoutDenom = T.eulerOosterhoutDenom := by
  rw [eulerOosterhoutDenom_eq_symm, eulerOosterhoutDenom_eq_symm]
  let d : Fin 4 → Fin 4 → ℝ := fun a b ↦ dist (T.points a) (T.points b)
  have hre : ∀ a b : Fin 4,
      dist ((T.reindex e).points a) ((T.reindex e).points b) = d (e.symm a) (e.symm b) :=
    fun _ _ ↦ rfl
  simp_rw [hre]
  have hs0 : ∀ a : Fin 4, ∑ y : Fin 4, d (e.symm a) (e.symm y) = ∑ y : Fin 4, d (e.symm a) y :=
    fun a ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hs1 : ∑ x : Fin 4, ∑ y : Fin 4, d (e.symm x) (e.symm y) =
      ∑ x : Fin 4, ∑ y : Fin 4, d x y := by
    simp_rw [hs0]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hs2 : ∑ a : Fin 4, ∑ b : Fin 4, d (e.symm a) (e.symm b) *
      ((∑ x : Fin 4, ∑ y : Fin 4, d (e.symm x) (e.symm y)) -
        2 * (∑ y : Fin 4, d (e.symm a) (e.symm y) +
          ∑ y : Fin 4, d (e.symm b) (e.symm y)) + 2 * d (e.symm a) (e.symm b)) =
      ∑ a : Fin 4, ∑ b : Fin 4, d a b * ((∑ x : Fin 4, ∑ y : Fin 4, d x y) -
        2 * (∑ y : Fin 4, d a y + ∑ y : Fin 4, d b y) + 2 * d a b) := by
    rw [hs1]
    simp_rw [hs0]
    refine Fintype.sum_equiv e.symm _ _ fun a ↦ Fintype.sum_equiv e.symm _ _ fun b ↦ rfl
  have hs3 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      d (e.symm a) (e.symm b) * d (e.symm b) (e.symm c) * d (e.symm c) (e.symm a) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, d a b * d b c * d c a := by
    refine Fintype.sum_equiv e.symm _ _ fun a ↦ Fintype.sum_equiv e.symm _ _ fun b ↦
      Fintype.sum_equiv e.symm _ _ fun c ↦ rfl
  rw [hs2, hs1, hs3]

end SolidAngleInvariants

/-! ### 2. Euler–Oosterhout complex exponential and cotangent solid-angle formulas -/

section EulerOosterhout

/-- The Möbius denominator `Q + (-A - 12 i V) w` of the Euler–Oosterhout solid-angle transform
never vanishes for real `w`. -/
theorem eulerOosterhout_moebius_denom_ne_zero (T : Affine.Simplex ℝ P 3) (w : ℝ) :
    (T.facePerimeterProd : ℂ) +
      (-(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)) * (w : ℂ) ≠ 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [T.facePerimeterProd_pos.ne']
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im, zero_add] at him
    have hv : (12 : ℝ) * T.volume * w ≠ 0 := by
      have := T.volume_pos
      positivity
    exact hv (by linarith)

private lemma two_mul_dist_mul_edgeCos (T : Affine.Simplex ℝ P 3) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) :
    2 * dist (T.points i) (T.points j) * dist (T.points i) (T.points k) * T.edgeCos i j k =
      dist (T.points i) (T.points j) ^ 2 + dist (T.points i) (T.points k) ^ 2 -
        dist (T.points j) (T.points k) ^ 2 := by
  let u : V := T.points j -ᵥ T.points i
  let v : V := T.points k -ᵥ T.points i
  have hsub : T.points j -ᵥ T.points k = u - v := by
    simp [u, v, vsub_sub_vsub_cancel_right]
  have hnorm : dist (T.points j) (T.points k) ^ 2 =
      dist (T.points i) (T.points j) ^ 2 - 2 * ⟪u, v⟫ + dist (T.points i) (T.points k) ^ 2 := by
    rw [dist_eq_norm_vsub V, dist_comm (T.points i), dist_comm (T.points i),
      dist_eq_norm_vsub V, dist_eq_norm_vsub V, hsub]
    exact norm_sub_pow_two_real u v
  have hdj : dist (T.points i) (T.points j) ≠ 0 := (T.dist_pos_of_ne hij).ne'
  have hdk : dist (T.points i) (T.points k) ≠ 0 := (T.dist_pos_of_ne hik).ne'
  rw [edgeCos_def]
  change 2 * dist (T.points i) (T.points j) * dist (T.points i) (T.points k) *
    (⟪u, v⟫ / (dist (T.points i) (T.points j) * dist (T.points i) (T.points k))) = _
  field_simp
  linarith

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma solidAngle_zero_complex_alg {c12 c13 c23 W : ℝ}
    (hgram : 1 - c12 ^ 2 - c13 ^ 2 - c23 ^ 2 + 2 * c12 * c13 * c23 = W ^ 2) :
    -((((c23 - c12 * c13 : ℝ) : ℂ) + Complex.I * (W : ℂ)) *
        (((c13 - c12 * c23 : ℝ) : ℂ) + Complex.I * (W : ℂ)) *
        (((c12 - c13 * c23 : ℝ) : ℂ) + Complex.I * (W : ℂ))) *
      (((1 + c12 + c13 + c23 : ℝ) : ℂ) - Complex.I * (W : ℂ)) =
    (((1 + c12 + c13 + c23 : ℝ) : ℂ) + Complex.I * (W : ℂ)) *
      ((1 - (c12 : ℂ) ^ 2) * (1 - (c13 : ℂ) ^ 2) * (1 - (c23 : ℂ) ^ 2)) := by
  let X := c23 - c12 * c13
  let Y := c13 - c12 * c23
  let Z := c12 - c13 * c23
  let S := 1 + c12 + c13 + c23
  have h3 : -(((X : ℂ) + Complex.I * (W : ℂ)) * ((Y : ℂ) + Complex.I * (W : ℂ)) *
      ((Z : ℂ) + Complex.I * (W : ℂ))) =
      ((-(X * Y * Z - (X + Y + Z) * W ^ 2) : ℝ) : ℂ) +
        Complex.I * ((-(W * (X * Y + Y * Z + Z * X - W ^ 2)) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        one_mul, sub_zero, add_zero]
      ring
    · simp only [Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        one_mul, sub_zero, add_zero]
      ring
  have hP : (1 - (c12 : ℂ) ^ 2) * (1 - (c13 : ℂ) ^ 2) * (1 - (c23 : ℂ) ^ 2) =
      (((1 - c12 ^ 2) * (1 - c13 ^ 2) * (1 - c23 ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  change -(((X : ℂ) + Complex.I * (W : ℂ)) * ((Y : ℂ) + Complex.I * (W : ℂ)) *
      ((Z : ℂ) + Complex.I * (W : ℂ))) * ((S : ℂ) - Complex.I * (W : ℂ)) =
    ((S : ℂ) + Complex.I * (W : ℂ)) *
      ((1 - (c12 : ℂ) ^ 2) * (1 - (c13 : ℂ) ^ 2) * (1 - (c23 : ℂ) ^ 2))
  rw [h3, hP]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero]
    dsimp only [X, Y, Z, S]
    linear_combination (W ^ 2 + (1 + c12 + c13 + c23) * (1 - c12 * c13 * c23)) * hgram.symm
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero]
    dsimp only [X, Y, Z, S]
    linear_combination (W * (1 + c12 * c13 + c12 * c23 + c13 * c23)) * hgram.symm

private lemma exp_I_mul_solidAngle_zero (T : Affine.Simplex ℝ P 3) :
    Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)) =
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter 0 : ℂ)) /
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter 0 : ℂ)) := by
  let a := dist (T.points 0) (T.points 1)
  let b := dist (T.points 0) (T.points 2)
  let c := dist (T.points 0) (T.points 3)
  let x := dist (T.points 2) (T.points 3)
  let y := dist (T.points 1) (T.points 3)
  let z := dist (T.points 1) (T.points 2)
  let c12 := T.edgeCos 0 1 2
  let c13 := T.edgeCos 0 1 3
  let c23 := T.edgeCos 0 2 3
  let W := 6 * T.volume / (a * b * c)
  have ha := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 1)
  have hb := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 2)
  have hc := T.dist_pos_of_ne (by decide : (0 : Fin 4) ≠ 3)
  have hV := T.volume_pos
  have hW : 0 < W := by dsimp [W]; positivity
  have h12 : 0 < 1 - c12 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have h13 : 0 < 1 - c13 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have h23 : 0 < 1 - c23 ^ 2 := T.one_sub_edgeCos_sq_pos (by decide) (by decide) (by decide)
  have hcos1 := T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsin1 := T.sin_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcos2 := T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 2) (k := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsin2 := T.sin_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 2) (k := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcos3 := T.cos_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 3) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsin3 := T.sin_edgeDihedralAngle_eq_edgeCos (i := 0) (j := 3) (k := 1) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [T.edgeCos_comm 0 2 1] at hcos2 hsin2
  rw [T.edgeCos_comm 0 3 1, T.edgeCos_comm 0 3 2] at hcos3 hsin3
  rw [mul_comm (dist (T.points 0) (T.points 2)) (dist (T.points 0) (T.points 1))] at hsin2
  rw [show dist (T.points 0) (T.points 3) * dist (T.points 0) (T.points 1) *
      dist (T.points 0) (T.points 2) =
      dist (T.points 0) (T.points 1) * dist (T.points 0) (T.points 2) *
        dist (T.points 0) (T.points 3) by ring] at hsin3
  let r12 := Real.sqrt ((1 - c12 ^ 2) * (1 - c13 ^ 2))
  let r13 := Real.sqrt ((1 - c12 ^ 2) * (1 - c23 ^ 2))
  let r23 := Real.sqrt ((1 - c13 ^ 2) * (1 - c23 ^ 2))
  have hr12 : 0 < r12 := Real.sqrt_pos.mpr (mul_pos h12 h13)
  have hr13 : 0 < r13 := Real.sqrt_pos.mpr (mul_pos h12 h23)
  have hr23 : 0 < r23 := Real.sqrt_pos.mpr (mul_pos h13 h23)
  have hexp1 : Complex.exp (Complex.I * (T.edgeDihedralAngle 0 1 : ℂ)) =
      (((c23 - c12 * c13 : ℝ) : ℂ) + Complex.I * (W : ℂ)) / (r12 : ℂ) := by
    rw [exp_I_mul_ofReal, hcos1, hsin1]
    dsimp only [a, b, c, c12, c13, c23, W, r12]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hexp2 : Complex.exp (Complex.I * (T.edgeDihedralAngle 0 2 : ℂ)) =
      (((c13 - c12 * c23 : ℝ) : ℂ) + Complex.I * (W : ℂ)) / (r13 : ℂ) := by
    rw [exp_I_mul_ofReal, hcos2, hsin2]
    dsimp only [a, b, c, c12, c13, c23, W, r13]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hexp3 : Complex.exp (Complex.I * (T.edgeDihedralAngle 0 3 : ℂ)) =
      (((c12 - c13 * c23 : ℝ) : ℂ) + Complex.I * (W : ℂ)) / (r23 : ℂ) := by
    rw [exp_I_mul_ofReal, hcos3, hsin3]
    dsimp only [a, b, c, c12, c13, c23, W, r23]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hsol : T.solidAngle 0 = T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 0 2 +
      T.edgeDihedralAngle 0 3 - Real.pi := by
    rw [solidAngle_def, T.vertexDihedralSum_eq_add (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hexp_sol : Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)) =
      -(Complex.exp (Complex.I * (T.edgeDihedralAngle 0 1 : ℂ)) *
        Complex.exp (Complex.I * (T.edgeDihedralAngle 0 2 : ℂ)) *
        Complex.exp (Complex.I * (T.edgeDihedralAngle 0 3 : ℂ))) := by
    rw [hsol]
    push_cast
    rw [show Complex.I * ((T.edgeDihedralAngle 0 1 : ℂ) + (T.edgeDihedralAngle 0 2 : ℂ) +
        (T.edgeDihedralAngle 0 3 : ℂ) - Real.pi) =
        Complex.I * (T.edgeDihedralAngle 0 1 : ℂ) + Complex.I * (T.edgeDihedralAngle 0 2 : ℂ) +
        Complex.I * (T.edgeDihedralAngle 0 3 : ℂ) - Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, div_neg, div_one]
  have hr_prod : r12 * r13 * r23 = (1 - c12 ^ 2) * (1 - c13 ^ 2) * (1 - c23 ^ 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [r12, r13, r23]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos h12 h13).le,
      Real.sq_sqrt (mul_pos h12 h23).le, Real.sq_sqrt (mul_pos h13 h23).le]
    ring
  have hgram : 1 - c12 ^ 2 - c13 ^ 2 - c23 ^ 2 + 2 * c12 * c13 * c23 = W ^ 2 :=
    T.edgeCos_gramDet_eq (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let S : ℝ := 1 + c12 + c13 + c23
  have hS_denom : (S : ℂ) - Complex.I * (W : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_sub, Complex.zero_im] at him
    linarith
  have hprod_denom : ((1 - c12 ^ 2 : ℂ) * (1 - c13 ^ 2 : ℂ) * (1 - c23 ^ 2 : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero h12.ne' h13.ne') h23.ne')
  have hexp_cos : Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)) =
      ((S : ℂ) + Complex.I * (W : ℂ)) / ((S : ℂ) - Complex.I * (W : ℂ)) := by
    rw [hexp_sol, hexp1, hexp2, hexp3, div_mul_div_comm, div_mul_div_comm, ← neg_div]
    rw [show (r12 : ℂ) * (r13 : ℂ) * (r23 : ℂ) =
        ((1 - c12 ^ 2 : ℂ) * (1 - c13 ^ 2 : ℂ) * (1 - c23 ^ 2 : ℂ)) by exact_mod_cast hr_prod]
    rw [div_eq_div_iff hprod_denom hS_denom]
    simpa [S] using solidAngle_zero_complex_alg hgram
  have hc12_pol : 2 * a * b * c12 = a ^ 2 + b ^ 2 - z ^ 2 :=
    T.two_mul_dist_mul_edgeCos (by decide) (by decide)
  have hc13_pol : 2 * a * c * c13 = a ^ 2 + c ^ 2 - y ^ 2 :=
    T.two_mul_dist_mul_edgeCos (by decide) (by decide)
  have hc23_pol : 2 * b * c * c23 = b ^ 2 + c ^ 2 - x ^ 2 :=
    T.two_mul_dist_mul_edgeCos (by decide) (by decide)
  have hP0 : T.facePerimeter 0 = x + y + z := by
    rw [T.facePerimeter_eq_add (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp [x, y, z]; rw [dist_comm (T.points 1) (T.points 3)]; ring
  have hP1 : T.facePerimeter 1 = b + c + x := by
    rw [T.facePerimeter_eq_add (i := 1) (j := 0) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hP2 : T.facePerimeter 2 = a + c + y := by
    rw [T.facePerimeter_eq_add (i := 2) (j := 0) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hP3 : T.facePerimeter 3 = a + b + z := by
    rw [T.facePerimeter_eq_add (i := 3) (j := 0) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hQ : T.facePerimeterProd = (x + y + z) * (b + c + x) * (a + c + y) * (a + b + z) := by
    rw [facePerimeterProd_def, Fin.prod_univ_four, hP0, hP1, hP2, hP3]
  have hA : T.eulerOosterhoutDenom =
      (a + b + c + z + y + x) * (a * x + b * y + c * z) +
        a * b * z + a * c * y + b * c * x + z * y * x := by
    rw [eulerOosterhoutDenom_def]
  have hre : 2 * a * b * c * T.facePerimeter 0 * S =
      T.facePerimeterProd - T.eulerOosterhoutDenom * T.facePerimeter 0 := by
    dsimp [S]
    rw [hQ, hA, hP0]
    linear_combination (x + y + z) * c * hc12_pol + (x + y + z) * b * hc13_pol +
      (x + y + z) * a * hc23_pol
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have him : 2 * a * b * c * T.facePerimeter 0 * W = 12 * T.volume * T.facePerimeter 0 := by
    dsimp [W]
    field_simp [ha0, hb0, hc0]
    ring
  have hreC : (2 * (a : ℂ) * (b : ℂ) * (c : ℂ) * (T.facePerimeter 0 : ℂ)) * (S : ℂ) =
      (T.facePerimeterProd : ℂ) - (T.eulerOosterhoutDenom : ℂ) * (T.facePerimeter 0 : ℂ) := by
    exact_mod_cast hre
  have himC : (2 * (a : ℂ) * (b : ℂ) * (c : ℂ) * (T.facePerimeter 0 : ℂ)) * (W : ℂ) =
      12 * (T.volume : ℂ) * (T.facePerimeter 0 : ℂ) := by
    exact_mod_cast him
  let k : ℂ := 2 * (a : ℂ) * (b : ℂ) * (c : ℂ) * (T.facePerimeter 0 : ℂ)
  have hnum : k * ((S : ℂ) + Complex.I * (W : ℂ)) =
      (T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter 0 : ℂ) := by
    dsimp [k]; linear_combination hreC + Complex.I * himC
  have hden : k * ((S : ℂ) - Complex.I * (W : ℂ)) =
      (T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter 0 : ℂ) := by
    dsimp [k]; linear_combination hreC - Complex.I * himC
  rw [hexp_cos, div_eq_div_iff hS_denom
    (T.eulerOosterhout_moebius_denom_ne_zero (T.facePerimeter 0))]
  have hscale_ne : k ≠ 0 := by
    have hP0pos := T.facePerimeter_pos 0
    dsimp only [k]
    exact_mod_cast (by positivity : 2 * a * b * c * T.facePerimeter 0 ≠ 0)
  refine (mul_left_inj' hscale_ne).mp ?_
  rw [← hnum, ← hden]
  ring

/-- **Euler–Oosterhout complex exponential formula** for the solid angle at vertex `m`:
`exp (i Ω_m) = (Q + (-A + 12 i V) P_m) / (Q + (-A - 12 i V) P_m)`. -/
theorem exp_I_mul_solidAngle_eq (T : Affine.Simplex ℝ P 3) (m : Fin 4) :
    Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter m : ℂ)) /
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)) *
          (T.facePerimeter m : ℂ)) := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 m
  have h := (T.reindex e).exp_I_mul_solidAngle_zero
  rw [volume_reindex] at h
  simpa [e] using h

/-- **Euler–Oosterhout half-angle cotangent formula** for the solid angle at vertex `m`:
`cot (Ω_m / 2) = (Q / P_m - A) / (12 V)`. -/
theorem cot_solidAngle_div_two_eq (T : Affine.Simplex ℝ P 3) (m : Fin 4) :
    Real.cot (T.solidAngle m / 2) =
      (T.facePerimeterProd / T.facePerimeter m - T.eulerOosterhoutDenom) / (12 * T.volume) := by
  let t : ℝ := T.solidAngle m / 2
  have ht0 : 0 < t := half_pos (T.solidAngle_pos m)
  have htpi : t < Real.pi := by
    have := T.solidAngle_lt_two_pi m
    dsimp [t]; linarith
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hexp_cot : Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
      ((Real.cot t : ℂ) + Complex.I) / ((Real.cot t : ℂ) - Complex.I) := by
    have hsplit : T.solidAngle m = 2 * t := by dsimp [t]; ring
    rw [hsplit, exp_I_mul_ofReal, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
    have hden1 : (Real.cos t : ℂ) / (Real.sin t : ℂ) - Complex.I ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.ofReal_im, zero_div,
        Complex.I_im, zero_sub, Complex.zero_im] at him
      norm_num at him
    have hsinC : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
    rw [eq_div_iff hden1]
    refine (mul_left_inj' hsinC).mp ?_
    rw [show ((Real.cos (2 * t) : ℂ) + Complex.I * (Real.sin (2 * t) : ℂ)) *
        ((Real.cos t : ℂ) / (Real.sin t : ℂ) - Complex.I) * (Real.sin t : ℂ) =
        ((Real.cos (2 * t) : ℂ) + Complex.I * (Real.sin (2 * t) : ℂ)) *
          ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) by field_simp [hsinC],
      show ((Real.cos t : ℂ) / (Real.sin t : ℂ) + Complex.I) * (Real.sin t : ℂ) =
        (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) by field_simp [hsinC]]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero]
      have hc : Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * Real.sin t = Real.cos t := by
        rw [← Real.cos_sub, show 2 * t - t = t by ring]
      linarith
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero]
      have hs : Real.sin (2 * t) * Real.cos t - Real.cos (2 * t) * Real.sin t = Real.sin t := by
        rw [← Real.sin_sub, show 2 * t - t = t by ring]
      linarith
  let y : ℝ :=
    (T.facePerimeterProd / T.facePerimeter m - T.eulerOosterhoutDenom) / (12 * T.volume)
  have hPm : T.facePerimeter m ≠ 0 := (T.facePerimeter_pos m).ne'
  have hV : T.volume ≠ 0 := T.volume_pos.ne'
  have hden_y : (y : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, Complex.zero_im] at him
    norm_num at him
  have hexp_y : Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
      ((y : ℂ) + Complex.I) / ((y : ℂ) - Complex.I) := by
    rw [T.exp_I_mul_solidAngle_eq m,
      div_eq_div_iff (T.eulerOosterhout_moebius_denom_ne_zero (T.facePerimeter m)) hden_y]
    have hyC : 12 * (T.volume : ℂ) * (T.facePerimeter m : ℂ) * (y : ℂ) =
        (T.facePerimeterProd : ℂ) - (T.eulerOosterhoutDenom : ℂ) * (T.facePerimeter m : ℂ) := by
      have : 12 * T.volume * T.facePerimeter m * y =
          T.facePerimeterProd - T.eulerOosterhoutDenom * T.facePerimeter m := by
        dsimp [y]; field_simp
      exact_mod_cast this
    linear_combination 2 * Complex.I * hyC
  have hden_cot : (Real.cot t : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, Complex.zero_im] at him
    norm_num at him
  have heq : ((Real.cot t : ℂ) + Complex.I) / ((Real.cot t : ℂ) - Complex.I) =
      ((y : ℂ) + Complex.I) / ((y : ℂ) - Complex.I) := hexp_cot.symm.trans hexp_y
  rw [div_eq_div_iff hden_cot hden_y] at heq
  have hsub : 2 * Complex.I * ((y : ℂ) - (Real.cot t : ℂ)) = 0 := by
    linear_combination heq
  have hc : (Real.cot t : ℂ) = (y : ℂ) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2I)).symm
  exact Complex.ofReal_injective hc

end EulerOosterhout

/-! ### 3. Strict monotonicity and equality characterizations -/

section Monotonicity

private lemma strictAntiOn_cot_Ioo : StrictAntiOn Real.cot (Set.Ioo 0 Real.pi) := by
  intro u hu v hv huv
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hsub : 0 < Real.sin (v - u) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr huv) (by linarith [hu.1, hv.2])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_pos,
    show Real.cos u / Real.sin u - Real.cos v / Real.sin v =
      Real.sin (v - u) / (Real.sin u * Real.sin v) by
      rw [Real.sin_sub]; field_simp [hsu.ne', hsv.ne']]
  positivity

/-- A strictly smaller opposite face perimeter corresponds to a strictly smaller solid angle. -/
theorem facePerimeter_lt_iff_solidAngle_lt (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.facePerimeter j < T.facePerimeter k ↔ T.solidAngle j < T.solidAngle k := by
  have hj_mem : T.solidAngle j / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨half_pos (T.solidAngle_pos j), by linarith [T.solidAngle_lt_two_pi j]⟩
  have hk_mem : T.solidAngle k / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨half_pos (T.solidAngle_pos k), by linarith [T.solidAngle_lt_two_pi k]⟩
  have hcot_iff : Real.cot (T.solidAngle k / 2) < Real.cot (T.solidAngle j / 2) ↔
      T.solidAngle j < T.solidAngle k := by
    rw [strictAntiOn_cot_Ioo.lt_iff_gt hk_mem hj_mem]
    constructor <;> intro h <;> linarith
  rw [← hcot_iff, T.cot_solidAngle_div_two_eq j, T.cot_solidAngle_div_two_eq k]
  have hQ := T.facePerimeterProd_pos
  have hV := T.volume_pos
  have hPj := T.facePerimeter_pos j
  have hPk := T.facePerimeter_pos k
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 12 * T.volume), sub_lt_sub_iff_right,
    div_lt_div_iff₀ hPk hPj]
  constructor
  · intro h
    exact mul_lt_mul_of_pos_left h hQ
  · intro h
    exact lt_of_mul_lt_mul_left h hQ.le

/-- Equality of opposite face perimeters holds if and only if the solid angles are equal. -/
theorem facePerimeter_eq_iff_solidAngle_eq (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.facePerimeter j = T.facePerimeter k ↔ T.solidAngle j = T.solidAngle k := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((T.facePerimeter_lt_iff_solidAngle_lt j k).mpr hlt)
        (by rw [h]; exact lt_irrefl _)
    · exact absurd ((T.facePerimeter_lt_iff_solidAngle_lt k j).mpr hgt)
        (by rw [h]; exact lt_irrefl _)
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((T.facePerimeter_lt_iff_solidAngle_lt j k).mp hlt)
        (by rw [h]; exact lt_irrefl _)
    · exact absurd ((T.facePerimeter_lt_iff_solidAngle_lt k j).mp hgt)
        (by rw [h]; exact lt_irrefl _)

/-- A strictly larger vertex edge sum corresponds to a strictly smaller opposite face
perimeter. -/
theorem vertexEdgeSum_gt_iff_facePerimeter_lt (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.vertexEdgeSum k < T.vertexEdgeSum j ↔ T.facePerimeter j < T.facePerimeter k := by
  have h := T.vertexEdgeSum_sub_vertexEdgeSum_eq j k
  constructor <;> intro hlt <;> linarith

/-- A strictly larger vertex edge sum corresponds to a strictly smaller solid angle. -/
theorem vertexEdgeSum_gt_iff_solidAngle_lt (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.vertexEdgeSum k < T.vertexEdgeSum j ↔ T.solidAngle j < T.solidAngle k :=
  (T.vertexEdgeSum_gt_iff_facePerimeter_lt j k).trans (T.facePerimeter_lt_iff_solidAngle_lt j k)

/-- A strictly larger vertex edge sum corresponds to a strictly smaller vertex dihedral sum. -/
theorem vertexEdgeSum_gt_iff_vertexDihedralSum_lt (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.vertexEdgeSum k < T.vertexEdgeSum j ↔ T.vertexDihedralSum j < T.vertexDihedralSum k := by
  rw [T.vertexEdgeSum_gt_iff_solidAngle_lt j k, solidAngle_def, solidAngle_def]
  constructor <;> intro h <;> linarith

/-- Equality of vertex edge sums holds if and only if vertex dihedral sums are equal. -/
theorem vertexEdgeSum_eq_iff_vertexDihedralSum_eq (T : Affine.Simplex ℝ P 3) (j k : Fin 4) :
    T.vertexEdgeSum j = T.vertexEdgeSum k ↔ T.vertexDihedralSum j = T.vertexDihedralSum k := by
  have hdiff := T.vertexEdgeSum_sub_vertexEdgeSum_eq j k
  have hp : T.vertexEdgeSum j = T.vertexEdgeSum k ↔ T.facePerimeter j = T.facePerimeter k := by
    constructor <;> intro h <;> linarith
  rw [hp, T.facePerimeter_eq_iff_solidAngle_eq j k, solidAngle_def, solidAngle_def]
  constructor <;> intro h <;> linarith

end Monotonicity

/-! ### 4. Rudenko cross-ratio identities -/

section RudenkoCrossRatio

/-- **Rudenko's tetrahedral cross-ratio identity** for four vertices `i, j, k, l`:
the cross-ratio of `(exp (i Ω_i), exp (i Ω_j), exp (i Ω_k), exp (i Ω_l))` equals the
cross-ratio of the opposite face perimeters `(P_i, P_j, P_k, P_l)`. -/
theorem crossRatio_exp_I_mul_solidAngle_eq_crossRatio_facePerimeter
    (T : Affine.Simplex ℝ P 3) (i j k l : Fin 4) :
    Field.crossRatio
        (Complex.exp (Complex.I * (T.solidAngle i : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle j : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle k : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle l : ℂ))) =
      Field.crossRatio
        (T.facePerimeter i : ℂ) (T.facePerimeter j : ℂ)
        (T.facePerimeter k : ℂ) (T.facePerimeter l : ℂ) := by
  let α : ℂ := -(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)
  let β : ℂ := (T.facePerimeterProd : ℂ)
  let γ : ℂ := -(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)
  let δ : ℂ := (T.facePerimeterProd : ℂ)
  have hdet : α * δ - β * γ ≠ 0 := by
    have hmul : α * δ - β * γ = 24 * Complex.I * (T.volume : ℂ) * (T.facePerimeterProd : ℂ) := by
      dsimp [α, β, γ, δ]; ring
    rw [hmul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr T.volume_pos.ne'))
      (Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne')
  have hden (m : Fin 4) : γ * (T.facePerimeter m : ℂ) + δ ≠ 0 := by
    rw [add_comm]
    exact T.eulerOosterhout_moebius_denom_ne_zero (T.facePerimeter m)
  have hval (m : Fin 4) :
      Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
        (α * (T.facePerimeter m : ℂ) + β) / (γ * (T.facePerimeter m : ℂ) + δ) := by
    rw [T.exp_I_mul_solidAngle_eq m]
    dsimp [α, β, γ, δ]
    rw [add_comm (T.facePerimeterProd : ℂ), add_comm (T.facePerimeterProd : ℂ)]
  rw [hval i, hval j, hval k, hval l]
  exact Field.crossRatio_moebius hdet (hden i) (hden j) (hden k) (hden l)

/-- **Rudenko's pointed cross-ratio identity** for three vertices `i, j, k`:
the cross-ratio of `(exp (i Ω_i), exp (i Ω_j), exp (i Ω_k), 1)` equals the cross-ratio of
`(P_i, P_j, P_k, 0)`. -/
theorem crossRatio_exp_I_mul_solidAngle_one_eq_crossRatio_facePerimeter_zero
    (T : Affine.Simplex ℝ P 3) (i j k : Fin 4) :
    Field.crossRatio
        (Complex.exp (Complex.I * (T.solidAngle i : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle j : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle k : ℂ)))
        1 =
      Field.crossRatio
        (T.facePerimeter i : ℂ) (T.facePerimeter j : ℂ)
        (T.facePerimeter k : ℂ) 0 := by
  let α : ℂ := -(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)
  let β : ℂ := (T.facePerimeterProd : ℂ)
  let γ : ℂ := -(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)
  let δ : ℂ := (T.facePerimeterProd : ℂ)
  have hdet : α * δ - β * γ ≠ 0 := by
    have hmul : α * δ - β * γ = 24 * Complex.I * (T.volume : ℂ) * (T.facePerimeterProd : ℂ) := by
      dsimp [α, β, γ, δ]; ring
    rw [hmul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr T.volume_pos.ne'))
      (Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne')
  have hden (m : Fin 4) : γ * (T.facePerimeter m : ℂ) + δ ≠ 0 := by
    rw [add_comm]
    exact T.eulerOosterhout_moebius_denom_ne_zero (T.facePerimeter m)
  have hden0 : γ * (0 : ℂ) + δ ≠ 0 := by
    simpa [δ] using Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne'
  have hval (m : Fin 4) :
      Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
        (α * (T.facePerimeter m : ℂ) + β) / (γ * (T.facePerimeter m : ℂ) + δ) := by
    rw [T.exp_I_mul_solidAngle_eq m]
    dsimp [α, β, γ, δ]
    rw [add_comm (T.facePerimeterProd : ℂ), add_comm (T.facePerimeterProd : ℂ)]
  have hval0 : (1 : ℂ) = (α * (0 : ℂ) + β) / (γ * (0 : ℂ) + δ) := by
    have hQ : (T.facePerimeterProd : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne'
    simp [β, δ, div_self hQ]
  rw [hval i, hval j, hval k, hval0]
  exact Field.crossRatio_moebius hdet (hden i) (hden j) (hden k) hden0

end RudenkoCrossRatio

end Affine.Simplex

end
