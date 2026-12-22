module

public import PaperLib.Geometry.Hyperbolic.GeodesicReflection
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar

import PaperLib.Analysis.Complex.Fuchsian.TwoGeneratorFree
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Hyperbolic Collar Inequality, Cross-Ratios, and Commutator Trace Formula

This module establishes the hyperbolic trigonometry, cross-ratio identities, commutator trace
formula, and collar inequality on the upper half-plane `ℍ` and `PSL(2, ℝ)`, proved entirely under
standard Lean axioms:

1. **Poincaré-disc cross-ratio formulas**: `crossRatio_axes_eq_neg_tan_sq`,
   `abs_crossRatio_axes_eq_tan_sq`, `onePoint_crossRatio_axes_eq_neg_tan_sq`,
   `crossRatio_onePointCayleyEquiv_psl_smul`, `crossRatio_geodesic_endpoints_eq_neg_tan_sq`, and
   `norm_crossRatio_geodesic_endpoints_eq_tan_sq`.
2. **Intersecting axes and commutator trace**: `two_sub_trace_commutator_eq`,
   `sin_sq_geodesicAngle_eq_commutator_trace`, `trace_commutator_lt_two_of_axes_inter`,
   `not_commute_of_axes_inter`, and `one_le_sinh_half_mul_sinh_half_mul_sin_of_axes_inter`.
3. **Buser collar inequality**: `dist_orthoInter_le_dist_of_areUltraparallel`,
   `areUltraparallel_of_disjoint_translate`,
   `sinh_half_translationLength_mul_sinh_half_dist_ge_one`,
   `disjoint_collar_translate_of_isSimpleAxis`, `buserCollar_sinh_mul_sinh_ge_one`,
   `exists_intersecting_hyperbolic_sinh_mul_sinh_lt_one`, and
   `exists_intersecting_hyperbolic_sinh_mul_sinh_eq_one`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup hiding IsHyperbolic
open Matrix.SpecialLinearGroup Metric Real Set UpperHalfPlane
open TauCeti.UpperHalfPlane hiding translationLength
open TopologicalSpace (cayleySphereHomeo_onePointCayleyEquiv
  coe_onePointCayleyEquiv_coe coe_onePointCayleyEquiv_infty
  coe_onePointCayleyEquiv_zero eq_mul_dilation_or_pslS_of_range_geodesicLine_eq
  onePointCayleyEquiv)
open scoped commutatorElement MatrixGroups OnePoint Pointwise Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Poincaré-Disc Cross-Ratio and Geodesic Endpoint Formulas -/

section CrossRatio

private lemma cos_half_ne_zero_of_cos_ne_neg_one {θ : ℝ} (hcos : Real.cos θ ≠ -1) :
    Real.cos (θ / 2) ≠ 0 := by
  intro hc; apply hcos
  have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (θ / 2)
  rw [h2, hc]; ring

private lemma one_add_exp_mul_I_ne_zero {θ : ℝ} (hcos : Real.cos θ ≠ -1) :
    1 + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.exp_ofReal_mul_I_re] at hre
  exact hcos (by linarith)

/-- Exact Cayley-circle cross-ratio identity for two intersecting Poincaré-disc diameters meeting
at signed angle `θ`: the ratio `(1 - e^{iθ})/(1 + e^{iθ}) * (-1 + e^{iθ})/(-1 - e^{iθ})` equals
`-tan(θ / 2) ^ 2`. -/
theorem crossRatio_axes_eq_neg_tan_sq (θ : ℝ) (hcos : Real.cos θ ≠ -1) :
    ((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) *
      ((-1 + Complex.exp (θ * Complex.I)) / (-1 - Complex.exp (θ * Complex.I))) =
      -((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hcos_half := cos_half_ne_zero_of_cos_ne_neg_one hcos
  have h1p := one_add_exp_mul_I_ne_zero hcos
  have hm1 : -1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [show -1 - Complex.exp ((θ : ℂ) * Complex.I) = -(1 + Complex.exp ((θ : ℂ) * Complex.I)) by
      ring]
    exact neg_ne_zero.mpr h1p
  set u : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u * u = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -(((θ / 2 : ℝ) : ℂ) * Complex.I) = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  have h2 : u = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    dsimp [u]; rw [Complex.exp_ofReal_mul_I]; ring
  have hinv : u * Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsub : 1 - Complex.exp ((θ : ℂ) * Complex.I) =
      u * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [← hu2, ← hinv, ← mul_sub, h1, h2]; ring
  have hadd : 1 + Complex.exp ((θ : ℂ) * Complex.I) = u * (2 * (Real.cos (θ / 2) : ℂ)) := by
    rw [← hu2, ← hinv, ← mul_add, h1, h2]; ring
  have hquo : (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 + Complex.exp ((θ : ℂ) * Complex.I)) = -Complex.I * (Real.tan (θ / 2) : ℂ) := by
    rw [hsub, hadd, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hu, Complex.ofReal_ne_zero.mpr hcos_half]
  rw [show (-1 + Complex.exp ((θ : ℂ) * Complex.I)) / (-1 - Complex.exp ((θ : ℂ) * Complex.I)) =
      (1 - Complex.exp ((θ : ℂ) * Complex.I)) / (1 + Complex.exp ((θ : ℂ) * Complex.I)) by
      field_simp [h1p, hm1]; ring, hquo]
  calc (-Complex.I * (Real.tan (θ / 2) : ℂ)) * (-Complex.I * (Real.tan (θ / 2) : ℂ)) =
        Complex.I ^ 2 * ((Real.tan (θ / 2) : ℂ) ^ 2) := by ring
    _ = -((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, Complex.ofReal_pow]; ring

/-- Modulus of the Poincaré-disc cross-ratio for unit-circle endpoints `± 1` and `± exp (iθ)`. -/
theorem abs_crossRatio_axes_eq_tan_sq (θ : ℝ) (hcos : Real.cos θ ≠ -1) :
    ‖((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) *
      ((-1 + Complex.exp (θ * Complex.I)) / (-1 - Complex.exp (θ * Complex.I)))‖ =
      Real.tan (θ / 2) ^ 2 := by
  rw [crossRatio_axes_eq_neg_tan_sq θ hcos, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

/-- Projective cross-ratio on `OnePoint ℂ` for the unit-circle quadruples `1`, `-exp(iθ)`, `-1`,
`exp(iθ)`: `crossRatio 1 (-exp(iθ)) (-1) (exp(iθ)) = -tan(θ / 2) ^ 2`. -/
theorem onePoint_crossRatio_axes_eq_neg_tan_sq (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    OnePoint.crossRatio ((1 : ℂ) : OnePoint ℂ) ((-Complex.exp (θ * Complex.I) : ℂ) : OnePoint ℂ)
      ((-1 : ℂ) : OnePoint ℂ) ((Complex.exp (θ * Complex.I) : ℂ) : OnePoint ℂ) =
      ((-(Real.tan (θ / 2) ^ 2) : ℝ) : ℂ) := by
  have hcos : Real.cos θ ≠ -1 := fun hc ↦ by
    have h := Real.sin_sq_add_cos_sq θ; rw [hc] at h
    exact hsin (sq_eq_zero_iff.mp (by linarith))
  have hz1 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := fun h ↦
    hsin (by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h)
  have hzp1 : Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := fun h ↦
    hcos (by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h)
  have hab : (1 : ℂ) ≠ -Complex.exp ((θ : ℂ) * Complex.I) := fun h ↦
    hzp1 (neg_inj.mp (by simpa using h.symm))
  have hbc : -Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := fun h ↦
    hz1 (neg_inj.mp (by simpa using h))
  rw [OnePoint.crossRatio_coe hab (by norm_num) hbc hzp1]
  congr 1
  have h1p := one_add_exp_mul_I_ne_zero hcos
  have hm1 : -1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [show -1 - Complex.exp ((θ : ℂ) * Complex.I) = -(1 + Complex.exp ((θ : ℂ) * Complex.I)) by
      ring]
    exact neg_ne_zero.mpr h1p
  calc (Complex.exp ((θ : ℂ) * Complex.I) - 1) * (-Complex.exp ((θ : ℂ) * Complex.I) - -1) /
        ((Complex.exp ((θ : ℂ) * Complex.I) - -1) * (-Complex.exp ((θ : ℂ) * Complex.I) - 1)) =
        ((1 - Complex.exp ((θ : ℂ) * Complex.I)) / (1 + Complex.exp ((θ : ℂ) * Complex.I))) *
          ((-1 + Complex.exp ((θ : ℂ) * Complex.I)) /
            (-1 - Complex.exp ((θ : ℂ) * Complex.I))) := by field_simp [h1p, hm1]; ring
    _ = -((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) := crossRatio_axes_eq_neg_tan_sq θ hcos
    _ = ((-(Real.tan (θ / 2) ^ 2) : ℝ) : ℂ) := by push_cast; ring

private def toOnePointC : OnePoint ℝ → OnePoint ℂ
  | (x : ℝ) => (x : ℂ)
  | ∞ => ∞

private lemma mapGL_C_apply (A : SL(2, ℝ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℂ A : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((A i j : ℝ) : ℂ) := by rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; rfl

private lemma toOnePointC_mapGL_smul (A : SL(2, ℝ)) (p : OnePoint ℝ) :
    toOnePointC ((A : PSL(2, ℝ)) • p) = (Matrix.SpecialLinearGroup.mapGL ℂ A) • toOnePointC p := by
  induction p with
  | infty =>
    change toOnePointC ((A : PSL(2, ℝ)) • ∞) = (Matrix.SpecialLinearGroup.mapGL ℂ A) • ∞
    rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases h10 : A 1 0 = 0
    · have h10c : ((Matrix.SpecialLinearGroup.mapGL ℂ A : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by rw [mapGL_C_apply, h10, Complex.ofReal_zero]
      simp only [h10, ↓reduceIte, h10c]; rfl
    · have h10c' : ((A 1 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h10
      simp only [h10, ↓reduceIte, mapGL_C_apply, h10c']
      dsimp [toOnePointC]; push_cast; rfl
  | coe x =>
    change toOnePointC ((A : PSL(2, ℝ)) • (x : OnePoint ℝ)) =
      (Matrix.SpecialLinearGroup.mapGL ℂ A) • ((x : ℂ) : OnePoint ℂ)
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    by_cases h0 : A 1 0 * x + A 1 1 = 0
    · have h0c : ((Matrix.SpecialLinearGroup.mapGL ℂ A : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (x : ℂ) +
          ((Matrix.SpecialLinearGroup.mapGL ℂ A : GL (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
        rw [mapGL_C_apply, mapGL_C_apply]
        have h0' : ((A 1 0 : ℝ) : ℂ) * (x : ℂ) + ((A 1 1 : ℝ) : ℂ) = 0 := by exact_mod_cast h0
        exact h0'
      simp only [h0, ↓reduceIte, h0c]; rfl
    · have h0c' : ((A 1 0 : ℝ) : ℂ) * (x : ℂ) + ((A 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
      simp only [h0, ↓reduceIte, mapGL_C_apply, h0c']
      dsimp [toOnePointC]; push_cast; rfl

private def cayleyMatrixC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -Complex.I | 1, 0 => 1 | 1, 1 => Complex.I

private def cayleyGLC : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero cayleyMatrixC (by
    intro h; have him := congrArg Complex.im h
    simp [cayleyMatrixC, Matrix.det_fin_two] at him)

private lemma cayleyGLC_smul_toOnePointC (p : OnePoint ℝ) :
    cayleyGLC • toOnePointC p = ((onePointCayleyEquiv p : ℂ) : OnePoint ℂ) := by
  induction p with
  | infty =>
    rw [coe_onePointCayleyEquiv_infty]; change cayleyGLC • ∞ = _
    rw [OnePoint.smul_infty_eq_ite]; simp [cayleyGLC, cayleyMatrixC]
  | coe x =>
    rw [coe_onePointCayleyEquiv_coe]; change cayleyGLC • ((x : ℂ) : OnePoint ℂ) = _
    rw [OnePoint.smul_some_eq_ite]
    have hden : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him
    simp [cayleyGLC, cayleyMatrixC, hden, sub_eq_add_neg]

/-- **Cayley-circle Möbius invariance**: the `OnePoint ℂ` cross-ratio of four boundary points on
`Metric.sphere (0 : ℂ) 1` induced by `onePointCayleyEquiv` is invariant under `PSL(2, ℝ)`. -/
theorem crossRatio_onePointCayleyEquiv_psl_smul (g : PSL(2, ℝ)) (a b c d : OnePoint ℝ) :
    OnePoint.crossRatio
      ((onePointCayleyEquiv (g • a) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g • b) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g • c) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g • d) : ℂ) : OnePoint ℂ) =
      OnePoint.crossRatio
        ((onePointCayleyEquiv a : ℂ) : OnePoint ℂ)
        ((onePointCayleyEquiv b : ℂ) : OnePoint ℂ)
        ((onePointCayleyEquiv c : ℂ) : OnePoint ℂ)
        ((onePointCayleyEquiv d : ℂ) : OnePoint ℂ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  simp only [← cayleyGLC_smul_toOnePointC, OnePoint.crossRatio_gl_smul, toOnePointC_mapGL_smul]

private lemma onePointCayleyEquiv_rotation_zero (φ : ℝ) :
    (onePointCayleyEquiv ((↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) =
      -Complex.exp ((2 * φ : ℝ) * Complex.I) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  simp only [coe_rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, mul_zero, zero_add]
  have he2 : Complex.exp ((2 * φ : ℝ) * Complex.I) =
      ((Real.cos φ : ℂ) + Complex.I * Real.sin φ) /
        ((Real.cos φ : ℂ) - Complex.I * Real.sin φ) := by
    have hden : (Real.cos φ : ℂ) - Complex.I * Real.sin φ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add] at hre him
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [Complex.exp_ofReal_mul_I, Real.cos_two_mul, Real.sin_two_mul, eq_div_iff hden]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_sub]
      linear_combination (2 * Real.cos φ) * Real.sin_sq_add_cos_sq φ
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_sub]
      ring
  by_cases hc : Real.cos φ = 0
  · simp only [hc, ↓reduceIte, coe_onePointCayleyEquiv_infty, he2, Complex.ofReal_zero]
    have hs : Real.sin φ ≠ 0 := fun h ↦ by nlinarith [Real.sin_sq_add_cos_sq φ]
    have hsC : Complex.I * (Real.sin φ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
    rw [zero_add, zero_sub, div_neg, div_self hsC, neg_neg]
  · simp only [hc, ↓reduceIte, coe_onePointCayleyEquiv_coe, he2]
    have hcC : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hd1 : ((Real.sin φ / Real.cos φ : ℝ) : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add] at him
      exact one_ne_zero him
    have hd1' : (Real.sin φ : ℂ) / (Real.cos φ : ℂ) + Complex.I ≠ 0 := by
      rwa [← Complex.ofReal_div]
    have hd2 : (Real.cos φ : ℂ) - Complex.I * Real.sin φ ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, sub_zero] at hre
      exact hc hre
    rw [Complex.ofReal_div, ← neg_div, div_eq_div_iff hd1' hd2]
    field_simp [hcC]
    ring_nf; simp only [Complex.I_sq]; ring

private lemma onePointCayleyEquiv_rotation_infty (φ : ℝ) :
    (onePointCayleyEquiv ((↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) : ℂ) =
      Complex.exp ((2 * φ : ℝ) * Complex.I) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  simp only [coe_rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, neg_eq_zero]
  have he2 : Complex.exp ((2 * φ : ℝ) * Complex.I) =
      ((Real.cos φ : ℂ) + Complex.I * Real.sin φ) /
        ((Real.cos φ : ℂ) - Complex.I * Real.sin φ) := by
    have hden : (Real.cos φ : ℂ) - Complex.I * Real.sin φ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add] at hre him
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [Complex.exp_ofReal_mul_I, Real.cos_two_mul, Real.sin_two_mul, eq_div_iff hden]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_sub]
      linear_combination (2 * Real.cos φ) * Real.sin_sq_add_cos_sq φ
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_sub]
      ring
  by_cases hs : Real.sin φ = 0
  · simp only [hs, ↓reduceIte, coe_onePointCayleyEquiv_infty, he2, Complex.ofReal_zero]
    have hc : Real.cos φ ≠ 0 := fun h ↦ by nlinarith [Real.sin_sq_add_cos_sq φ]
    have hcC : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    rw [mul_zero, add_zero, sub_zero, div_self hcC]
  · simp only [hs, ↓reduceIte, coe_onePointCayleyEquiv_coe, he2]
    have hsC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hd1 : ((Real.cos φ / -Real.sin φ : ℝ) : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add] at him
      exact one_ne_zero him
    have hd1' : (Real.cos φ : ℂ) / -(Real.sin φ : ℂ) + Complex.I ≠ 0 := by
      rwa [← Complex.ofReal_neg, ← Complex.ofReal_div]
    have hd2 : (Real.cos φ : ℂ) - Complex.I * Real.sin φ ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, zero_sub,
        Complex.zero_im, neg_eq_zero] at him
      exact hs him
    rw [Complex.ofReal_div, Complex.ofReal_neg, div_eq_div_iff hd1' hd2]
    field_simp [hsC]
    ring

private lemma geodesicLine_zero_eq_imp_rotation {g₁ g₂ : PSL(2, ℝ)}
    (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0) :
    ∃ φ : ℝ, |φ| ≤ Real.pi / 2 ∧ g₁⁻¹ * g₂ = ↑(rotation φ) ∧ geodesicAngle g₁ g₂ = 2 * |φ| := by
  have hkI : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, ← geodesicLine_zero, ← h0, geodesicLine_zero, inv_smul_smul]
  obtain ⟨φ, hφ_le, hk_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  have hang : geodesicAngle g₁ g₂ = 2 * |φ| := by
    conv_lhs => rw [← mul_one g₁, show g₂ = g₁ * (g₁⁻¹ * g₂) by group]
    rw [geodesicAngle_mul g₁ 1 (g₁⁻¹ * g₂) (by simp [geodesicLine_zero, hkI]), hk_eq,
      geodesicAngle_one_rotation hφ_le]
  exact ⟨φ, hφ_le, hk_eq, hang⟩

private lemma pslMk_rotation_neg_pi_div_two :
    (↑(rotation (-(Real.pi / 2))) : PSL(2, ℝ)) = TauCeti.pslS := by
  rw [← pslMk_rotation_pi_div_two, show rotation (-(Real.pi / 2)) = -rotation (Real.pi / 2) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_rotation],
    Matrix.ProjectiveSpecialLinearGroup.mk_neg]

private lemma sin_two_mul_ne_zero_of_range_ne {g₁ g₂ : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂))
    {φ : ℝ} (hφ_le : |φ| ≤ Real.pi / 2) (hk : g₁⁻¹ * g₂ = ↑(rotation φ)) :
    Real.sin (2 * φ) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk_eq⟩ := Real.sin_eq_zero_iff.mp hsin
  have h2φ : |2 * φ| ≤ Real.pi := by rw [abs_mul, abs_of_pos two_pos]; linarith
  have hk_abs : |k| ≤ 1 := by
    by_contra hk_gt; push Not at hk_gt
    have hk2 : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (by omega : (2 : ℤ) ≤ |k|)
    have hpi : 2 * Real.pi ≤ |(k : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    rw [hk_eq] at hpi; linarith [Real.pi_pos]
  rw [abs_le] at hk_abs
  rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
  · have hφ : φ = -(Real.pi / 2) := by push_cast at hk_eq; linarith
    exact hne (by
      rw [show g₂ = g₁ * TauCeti.pslS by
        calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * TauCeti.pslS := by rw [hk, hφ, pslMk_rotation_neg_pi_div_two],
        range_geodesicLine_mul_pslS])
  · have hφ0 : φ = 0 := by push_cast at hk_eq; linarith
    rw [hφ0, rotation_zero, QuotientGroup.mk_one] at hk
    exact hne (congrArg (fun g ↦ Set.range (geodesicLine g)) (inv_mul_eq_one.mp hk))
  · have hφ : φ = Real.pi / 2 := by push_cast at hk_eq; linarith
    exact hne (by
      rw [show g₂ = g₁ * TauCeti.pslS by
        calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * TauCeti.pslS := by rw [hk, hφ, pslMk_rotation_pi_div_two],
        range_geodesicLine_mul_pslS])

/-- **Geodesic endpoint cross-ratio**: for two distinct geodesic lines in `ℍ` intersecting at
`geodesicLine g₁ t₁ = geodesicLine g₂ t₂` with intersection angle `θ`, the `OnePoint ℂ`
cross-ratio of their Cayley-circle endpoints equals `-tan(θ / 2) ^ 2`. -/
theorem crossRatio_geodesic_endpoints_eq_neg_tan_sq {g₁ g₂ : PSL(2, ℝ)} {t₁ t₂ : ℝ}
    (hinter : geodesicLine g₁ t₁ = geodesicLine g₂ t₂)
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    let θ := geodesicAngle (g₁ * ↑(dilation t₁)) (g₂ * ↑(dilation t₂))
    OnePoint.crossRatio
      ((onePointCayleyEquiv (g₁ • (∞ : OnePoint ℝ)) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ) : OnePoint ℂ)
      ((onePointCayleyEquiv (g₂ • (∞ : OnePoint ℝ)) : ℂ) : OnePoint ℂ) =
      ((-(Real.tan (θ / 2) ^ 2) : ℝ) : ℂ) := by
  intro θ
  set p₁ : PSL(2, ℝ) := g₁ * ↑(dilation t₁); set p₂ : PSL(2, ℝ) := g₂ * ↑(dilation t₂)
  have hp0 : geodesicLine p₁ 0 = geodesicLine p₂ 0 := by
    dsimp [p₁, p₂]; rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero]
    exact hinter
  have hpne : Set.range (geodesicLine p₁) ≠ Set.range (geodesicLine p₂) := by
    dsimp [p₁, p₂]; rw [range_geodesicLine_mul_dilation, range_geodesicLine_mul_dilation]
    exact hne
  obtain ⟨φ, hφ_le, hk_eq, hang⟩ := geodesicLine_zero_eq_imp_rotation hp0
  have hsin := sin_two_mul_ne_zero_of_range_ne hpne hφ_le hk_eq
  have htan_sq : Real.tan (θ / 2) ^ 2 = Real.tan ((2 * φ) / 2) ^ 2 := by
    dsimp only [θ]
    rw [hang, show 2 * |φ| / 2 = |φ| by ring, show 2 * φ / 2 = φ by ring]
    rcases abs_choice φ with h | h <;> rw [h]; simp [Real.tan_neg]
  have hp2_eq : p₂ = p₁ * ↑(rotation φ) := by rw [← hk_eq]; group
  have hq1 : (onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ) = 1 := coe_onePointCayleyEquiv_infty
  have hq0 : (onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ) = -1 := coe_onePointCayleyEquiv_zero
  have hr0 : (onePointCayleyEquiv ((↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) =
      -Complex.exp ((2 * φ : ℝ) * Complex.I) := onePointCayleyEquiv_rotation_zero φ
  have hr1 : (onePointCayleyEquiv ((↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) : ℂ) =
      Complex.exp ((2 * φ : ℝ) * Complex.I) := onePointCayleyEquiv_rotation_infty φ
  rw [show g₁ • (∞ : OnePoint ℝ) = p₁ • ∞ by dsimp [p₁]; rw [mul_smul, dilation_smul_infty],
    show g₁ • ((0 : ℝ) : OnePoint ℝ) = p₁ • ((0 : ℝ) : OnePoint ℝ) by
      dsimp [p₁]; rw [mul_smul, dilation_smul_zero],
    show g₂ • (∞ : OnePoint ℝ) = p₂ • ∞ by dsimp [p₂]; rw [mul_smul, dilation_smul_infty],
    show g₂ • ((0 : ℝ) : OnePoint ℝ) = p₂ • ((0 : ℝ) : OnePoint ℝ) by
      dsimp [p₂]; rw [mul_smul, dilation_smul_zero]]
  conv_lhs =>
    rw [hp2_eq, ← crossRatio_onePointCayleyEquiv_psl_smul p₁⁻¹]
    simp only [mul_smul, inv_smul_smul]
  rw [hq1, hq0, hr0, hr1, onePoint_crossRatio_axes_eq_neg_tan_sq (2 * φ) hsin, htan_sq]

/-- Modulus of the complex cross-ratio of Cayley-circle endpoints of two distinct intersecting
geodesics in `ℍ`, equal to `tan(θ / 2) ^ 2`. -/
theorem norm_crossRatio_geodesic_endpoints_eq_tan_sq {g₁ g₂ : PSL(2, ℝ)} {t₁ t₂ : ℝ}
    (hinter : geodesicLine g₁ t₁ = geodesicLine g₂ t₂)
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    let z₁ : ℂ := onePointCayleyEquiv (g₁ • (∞ : OnePoint ℝ))
    let w₁ : ℂ := onePointCayleyEquiv (g₁ • ((0 : ℝ) : OnePoint ℝ))
    let z₂ : ℂ := onePointCayleyEquiv (g₂ • (∞ : OnePoint ℝ))
    let w₂ : ℂ := onePointCayleyEquiv (g₂ • ((0 : ℝ) : OnePoint ℝ))
    let θ := geodesicAngle (g₁ * ↑(dilation t₁)) (g₂ * ↑(dilation t₂))
    z₁ ≠ w₂ ∧ z₁ ≠ w₁ ∧ w₂ ≠ w₁ ∧ z₂ ≠ w₁ ∧
      ‖((z₂ - z₁) * (w₂ - w₁)) / ((z₂ - w₁) * (w₂ - z₁))‖ = Real.tan (θ / 2) ^ 2 := by
  intro z₁ w₁ z₂ w₂ θ
  have hcr := crossRatio_geodesic_endpoints_eq_neg_tan_sq hinter hne
  change OnePoint.crossRatio (z₁ : OnePoint ℂ) (w₂ : OnePoint ℂ) (w₁ : OnePoint ℂ)
      (z₂ : OnePoint ℂ) = ((-(Real.tan (θ / 2) ^ 2) : ℝ) : ℂ) at hcr
  have h3 := not_or.mp (mt OnePoint.crossRatio_eq_infty_iff.mpr (hcr ▸ OnePoint.coe_ne_infty _))
  have htri : z₁ ≠ w₂ ∧ z₁ ≠ w₁ ∧ w₂ ≠ w₁ := by
    have h' := not_not.mp h3.1
    exact ⟨fun h ↦ h'.1 (by rw [h]), fun h ↦ h'.2.1 (by rw [h]), fun h ↦ h'.2.2 (by rw [h])⟩
  have h4 : z₂ ≠ w₁ := fun h ↦ h3.2 (by rw [h])
  refine ⟨htri.1, htri.2.1, htri.2.2, h4, ?_⟩
  rw [OnePoint.crossRatio_coe htri.1 htri.2.1 htri.2.2 h4, OnePoint.coe_eq_coe] at hcr
  rw [hcr, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]

end CrossRatio

/-! ### 2. Commutator Trace and Intersecting Geodesic Axes Angle Formula -/

section CommutatorTrace

private lemma psl_translationLength_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    translationLength g = TauCeti.UpperHalfPlane.translationLength hg := by
  conv_lhs => rw [eq_conj_dilation_translationLength hg]
  rw [translationLength_conj_dilation, abs_of_pos (TauCeti.UpperHalfPlane.translationLength_pos hg)]

private lemma sinh_half_translationLength_pos {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    0 < Real.sinh (translationLength g / 2) := by
  rw [psl_translationLength_eq hg]
  exact Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg))

private lemma mk_dilation_conj_dilation (s t : ℝ) :
    (↑(dilation s) : PSL(2, ℝ)) * ↑(dilation t) * (↑(dilation s) : PSL(2, ℝ))⁻¹ =
      ↑(dilation t) := by
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, dilation_inv,
    ← dilation_add, ← dilation_add]; congr 2; ring

private lemma trace_sq_sub_four_eq_four_mul_sinh_sq {A : SL(2, ℝ)}
    (h : IsHyperbolic (A : PSL(2, ℝ))) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - 4 =
      4 * Real.sinh (translationLength (A : PSL(2, ℝ)) / 2) ^ 2 := by
  rw [← sq_abs (Matrix.trace _), abs_trace_eq_two_mul_cosh_half_translationLength h rfl]
  linear_combination 4 * Real.cosh_sq_sub_sinh_sq (translationLength (A : PSL(2, ℝ)) / 2)

private lemma two_sub_trace_commutator_dilation_conj_rotation (ℓ₁ ℓ₂ φ : ℝ) :
    2 - Matrix.trace (↑⁅dilation ℓ₁, rotation φ * dilation ℓ₂ * (rotation φ)⁻¹⁆ :
      Matrix (Fin 2) (Fin 2) ℝ) =
      4 * Real.sinh (ℓ₁ / 2) ^ 2 * Real.sinh (ℓ₂ / 2) ^ 2 * Real.sin (2 * φ) ^ 2 := by
  rw [trace_commutatorElement_dilation, conj_dilation_apply_zero_one, conj_dilation_apply_one_zero,
    coe_rotation]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  rw [show Real.exp (ℓ₁ / 2) - Real.exp (-(ℓ₁ / 2)) = 2 * Real.sinh (ℓ₁ / 2) by
      rw [Real.sinh_eq]; ring,
    show Real.exp (-(ℓ₂ / 2)) - Real.exp (ℓ₂ / 2) = -(2 * Real.sinh (ℓ₂ / 2)) by
      rw [Real.sinh_eq]; ring,
    show Real.exp (ℓ₂ / 2) - Real.exp (-(ℓ₂ / 2)) = 2 * Real.sinh (ℓ₂ / 2) by
      rw [Real.sinh_eq]; ring, Real.sin_two_mul]
  ring

private lemma mk_eq_conj_dilation_of_geodesicLine {A : SL(2, ℝ)} (h : IsHyperbolic (A : PSL(2, ℝ)))
    (t : ℝ) {P : SL(2, ℝ)} (hP : (P : PSL(2, ℝ)) = hyperbolicAxis h * ↑(dilation t)) :
    (A : PSL(2, ℝ)) = ↑(P * dilation (translationLength (A : PSL(2, ℝ))) * P⁻¹) := by
  rw [psl_translationLength_eq h, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    hP]
  conv_lhs => rw [eq_conj_dilation_translationLength h]
  calc hyperbolicAxis h * ↑(dilation (TauCeti.UpperHalfPlane.translationLength h)) *
        (hyperbolicAxis h)⁻¹ = hyperbolicAxis h * (↑(dilation t) *
          ↑(dilation (TauCeti.UpperHalfPlane.translationLength h)) *
          (↑(dilation t) : PSL(2, ℝ))⁻¹) * (hyperbolicAxis h)⁻¹ := by
          rw [mk_dilation_conj_dilation]
    _ = _ := by simp only [mul_inv_rev, mul_assoc]

/-- **Commutator trace / intersecting-axes angle identity** in hyperbolic-sine form:
for two hyperbolic matrices `A₁, A₂ : SL(2, ℝ)` whose axes intersect at
`geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂` at angle `θ`,
`2 - tr ⁅A₁, A₂⁆ = 4 * sinh(ℓ₁ / 2)^2 * sinh(ℓ₂ / 2)^2 * sin(θ)^2`. -/
theorem two_sub_trace_commutator_eq {A₁ A₂ : SL(2, ℝ)}
    (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ))) (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ))) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂) :
    let θ := geodesicAngle
      (hyperbolicAxis h₁ * ↑(dilation t₁)) (hyperbolicAxis h₂ * ↑(dilation t₂))
    2 - Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) =
      4 * Real.sinh (translationLength (A₁ : PSL(2, ℝ)) / 2) ^ 2 *
        Real.sinh (translationLength (A₂ : PSL(2, ℝ)) / 2) ^ 2 * Real.sin θ ^ 2 := by
  intro θ
  set p₁ : PSL(2, ℝ) := hyperbolicAxis h₁ * ↑(dilation t₁)
  set p₂ : PSL(2, ℝ) := hyperbolicAxis h₂ * ↑(dilation t₂)
  have hp0 : geodesicLine p₁ 0 = geodesicLine p₂ 0 := by
    simpa [p₁, p₂, geodesicLine_mul_dilation] using hinter
  obtain ⟨φ, -, hk_eq, hang⟩ := geodesicLine_zero_eq_imp_rotation hp0
  have hsin_sq : Real.sin θ ^ 2 = Real.sin (2 * φ) ^ 2 := by
    dsimp [θ, p₁, p₂] at hang ⊢; rw [hang]
    rcases abs_choice φ with h | h <;> rw [h]; simp [Real.sin_neg]
  obtain ⟨P₁, hP₁⟩ := QuotientGroup.mk_surjective p₁
  have hP₂ : ((P₁ * rotation φ : SL(2, ℝ)) : PSL(2, ℝ)) = p₂ := by
    rw [QuotientGroup.mk_mul, hP₁, ← hk_eq]; group
  have hA₁ := mk_eq_conj_dilation_of_geodesicLine h₁ t₁ hP₁
  have hA₂ := mk_eq_conj_dilation_of_geodesicLine h₂ t₂ hP₂
  set ℓ₁ := translationLength (A₁ : PSL(2, ℝ))
  set ℓ₂ := translationLength (A₂ : PSL(2, ℝ))
  have hcomm_tr : Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (↑⁅dilation ℓ₁, rotation φ * dilation ℓ₂ * (rotation φ)⁻¹⁆ :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    have h1 : A₁ = P₁ * dilation ℓ₁ * P₁⁻¹ ∨ A₁ = -(P₁ * dilation ℓ₁ * P₁⁻¹) := by
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA₁ with h | h
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
    have h2 : A₂ = (P₁ * rotation φ) * dilation ℓ₂ * (P₁ * rotation φ)⁻¹ ∨
        A₂ = -((P₁ * rotation φ) * dilation ℓ₂ * (P₁ * rotation φ)⁻¹) := by
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hA₂ with h | h
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
    have hA12 : ⁅A₁, A₂⁆ =
        ⁅P₁ * dilation ℓ₁ * P₁⁻¹,
          (P₁ * rotation φ) * dilation ℓ₂ * (P₁ * rotation φ)⁻¹⁆ := by
      rcases h1 with hA₁' | hA₁' <;> rcases h2 with hA₂' | hA₂'
      · rw [hA₁', hA₂']
      · rw [hA₁', hA₂']; simp only [commutatorElement_def, inv_neg, neg_mul, mul_neg, neg_neg]
      · rw [hA₁', hA₂']; simp only [commutatorElement_def, inv_neg, neg_mul, mul_neg, neg_neg]
      · rw [hA₁', hA₂']; simp only [commutatorElement_def, inv_neg, neg_mul, mul_neg, neg_neg]
    have hconj : (P₁ * rotation φ) * dilation ℓ₂ * (P₁ * rotation φ)⁻¹ =
        P₁ * (rotation φ * dilation ℓ₂ * (rotation φ)⁻¹) * P₁⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hA12, hconj, ← conjugate_commutatorElement, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mul]
  rw [hcomm_tr, two_sub_trace_commutator_dilation_conj_rotation, hsin_sq]

/-- **Intersecting axes commutator-trace angle formula**:
`sin(θ)^2 = 4 * (2 - tr ⁅A₁, A₂⁆) / ((tr(A₁)^2 - 4) * (tr(A₂)^2 - 4))`. -/
theorem sin_sq_geodesicAngle_eq_commutator_trace {A₁ A₂ : SL(2, ℝ)}
    (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ))) (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ))) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂) :
    let θ := geodesicAngle
      (hyperbolicAxis h₁ * ↑(dilation t₁)) (hyperbolicAxis h₂ * ↑(dilation t₂))
    Real.sin θ ^ 2 =
      4 * (2 - Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ)) /
        ((Matrix.trace (A₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - 4) *
          (Matrix.trace (A₂ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - 4)) := by
  intro θ
  rw [two_sub_trace_commutator_eq h₁ h₂ hinter, trace_sq_sub_four_eq_four_mul_sinh_sq h₁,
    trace_sq_sub_four_eq_four_mul_sinh_sq h₂]
  dsimp only [θ]
  field_simp [(sinh_half_translationLength_pos h₁).ne', (sinh_half_translationLength_pos h₂).ne']

private lemma sin_geodesicAngle_pos_of_axes_inter {g₁ g₂ : PSL(2, ℝ)} {t₁ t₂ : ℝ}
    (hinter : geodesicLine g₁ t₁ = geodesicLine g₂ t₂)
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    0 < Real.sin (geodesicAngle (g₁ * ↑(dilation t₁)) (g₂ * ↑(dilation t₂))) := by
  set p₁ : PSL(2, ℝ) := g₁ * ↑(dilation t₁)
  set p₂ : PSL(2, ℝ) := g₂ * ↑(dilation t₂)
  have hp0 : geodesicLine p₁ 0 = geodesicLine p₂ 0 := by
    simpa [p₁, p₂, geodesicLine_mul_dilation] using hinter
  obtain ⟨φ, hφ_le, hk_eq, hang⟩ := geodesicLine_zero_eq_imp_rotation hp0
  have hsin := sin_two_mul_ne_zero_of_range_ne
    (by simpa [p₁, p₂, range_geodesicLine_mul_dilation] using hne) hφ_le hk_eq
  have hφ0 : φ ≠ 0 := fun h ↦ hsin (by simp [h])
  have hφ_lt : |φ| < Real.pi / 2 := lt_of_le_of_ne hφ_le fun heq ↦ hsin (by
    rcases abs_eq (div_nonneg Real.pi_pos.le two_pos.le) |>.1 heq with h | h <;> rw [h]
    · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
    · simp [show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring])
  change 0 < Real.sin (geodesicAngle p₁ p₂)
  rw [hang]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

/-- Hyperbolic elements whose axes intersect transversely have commutator trace strictly less than
`2`. -/
theorem trace_commutator_lt_two_of_axes_inter {A₁ A₂ : SL(2, ℝ)}
    (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ))) (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ))) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) < 2 := by
  have hsin := sin_geodesicAngle_pos_of_axes_inter hinter hne
  have hs₁ := sinh_half_translationLength_pos h₁
  have hs₂ := sinh_half_translationLength_pos h₂
  have hpos : 0 < 2 - Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [two_sub_trace_commutator_eq h₁ h₂ hinter]; positivity
  linarith

/-- Hyperbolic elements with distinct geodesic axes do not commute in `PSL(2, ℝ)`. -/
theorem not_commute_of_axes_inter {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    g₁ * g₂ ≠ g₂ * g₁ := by
  intro hcomm
  have hstab : g₂ • (g₁ • Set.range (geodesicLine (hyperbolicAxis h₂))) =
      g₁ • Set.range (geodesicLine (hyperbolicAxis h₂)) := by
    rw [smul_smul, ← hcomm, ← smul_smul, smul_range_geodesicLine_hyperbolicAxis h₂]
  rw [← range_geodesicLine_hyperbolicAxis_conj g₁ h₂] at hstab
  have heq := range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq h₂ hstab
  rw [range_geodesicLine_hyperbolicAxis_conj g₁ h₂] at heq
  exact hne (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq h₁ heq).symm

/-- **Sharp trigonometric collar bound for intersecting axes**: in any discrete torsion-free
subgroup `Γ ≤ PSL(2, ℝ)`, if the axes of two hyperbolic elements `g₁, g₂ ∈ Γ` intersect
transversely at angle `θ`, then `1 ≤ sinh(ℓ₁ / 2) * sinh(ℓ₂ / 2) * sin θ`. -/
theorem one_le_sinh_half_mul_sinh_half_mul_sin_of_axes_inter (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    let θ := geodesicAngle
      (hyperbolicAxis h₁ * ↑(dilation t₁)) (hyperbolicAxis h₂ * ↑(dilation t₂))
    1 ≤ Real.sinh (translationLength g₁ / 2) * Real.sinh (translationLength g₂ / 2) *
      Real.sin θ := by
  intro θ
  obtain ⟨A₁, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨A₂, rfl⟩ := QuotientGroup.mk_surjective g₂
  have hcomm_mem : ((⁅A₁, A₂⁆ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ := by
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg₁ hg₂) (Γ.inv_mem hg₁)) (Γ.inv_mem hg₂)
  have h2le := Fuchsian.two_le_abs_trace_of_discrete_torsionFree Γ htf hcomm_mem
  have hlt2 := trace_commutator_lt_two_of_axes_inter h₁ h₂ hinter hne
  have htr_le : Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) ≤ -2 := by
    rcases le_or_gt 0 (Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ)) with hnn | hneg
    · rw [abs_of_nonneg hnn] at h2le; linarith
    · rw [abs_of_neg hneg] at h2le; linarith
  have h4le : 4 ≤ 4 * Real.sinh (translationLength (A₁ : PSL(2, ℝ)) / 2) ^ 2 *
      Real.sinh (translationLength (A₂ : PSL(2, ℝ)) / 2) ^ 2 * Real.sin θ ^ 2 := by
    rw [← two_sub_trace_commutator_eq h₁ h₂ hinter]; linarith
  have h1le_sq : 1 ≤ (Real.sinh (translationLength (A₁ : PSL(2, ℝ)) / 2) *
      Real.sinh (translationLength (A₂ : PSL(2, ℝ)) / 2) * Real.sin θ) ^ 2 := by linarith
  have hpos := mul_nonneg (mul_nonneg (sinh_half_translationLength_pos h₁).le
    (sinh_half_translationLength_pos h₂).le) (sin_geodesicAngle_pos_of_axes_inter hinter hne).le
  nlinarith

end CommutatorTrace

/-! ### 3. Buser's Collar Inequality and Distance Between Ultraparallel Translates -/

section BuserCollar

/-- A hyperbolic element `g ∈ Γ` has a **simple axis** with respect to `Γ` if every
`Γ`-translate of `ax(g)` either coincides with `ax(g)` or is disjoint from `ax(g)`. -/
@[expose] def IsSimpleAxis (Γ : Subgroup PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : Prop :=
  ∀ δ ∈ Γ,
    δ • Set.range (geodesicLine (hyperbolicAxis hg)) =
      Set.range (geodesicLine (hyperbolicAxis hg)) ∨
    Disjoint (δ • Set.range (geodesicLine (hyperbolicAxis hg)))
      (Set.range (geodesicLine (hyperbolicAxis hg)))

/-- Definitional unfolding of `UpperHalfPlane.IsSimpleAxis`. -/
lemma isSimpleAxis_def (Γ : Subgroup PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    IsSimpleAxis Γ hg =
      ∀ δ ∈ Γ,
        δ • Set.range (geodesicLine (hyperbolicAxis hg)) =
          Set.range (geodesicLine (hyperbolicAxis hg)) ∨
        Disjoint (δ • Set.range (geodesicLine (hyperbolicAxis hg)))
          (Set.range (geodesicLine (hyperbolicAxis hg))) :=
  rfl

/-- Characterization of `UpperHalfPlane.IsSimpleAxis`. -/
@[simp, grind =]
lemma isSimpleAxis_iff (Γ : Subgroup PSL(2, ℝ)) {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    IsSimpleAxis Γ hg ↔
      ∀ δ ∈ Γ,
        δ • Set.range (geodesicLine (hyperbolicAxis hg)) =
          Set.range (geodesicLine (hyperbolicAxis hg)) ∨
        Disjoint (δ • Set.range (geodesicLine (hyperbolicAxis hg)))
          (Set.range (geodesicLine (hyperbolicAxis hg))) :=
  Iff.rfl

/-- In any discrete subgroup `Γ ≤ PSL(2, ℝ)`, if a `Γ`-translate `δ • ax(g)` is disjoint from
`ax(g)` in `ℍ`, then `ax(g)` and `δ • ax(g)` cannot share an ideal endpoint and hence are
`AreUltraparallel`. -/
theorem areUltraparallel_of_disjoint_translate (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    {g δ : PSL(2, ℝ)} (hg : g ∈ Γ) (hh : IsHyperbolic g) (hδ : δ ∈ Γ)
    (hdisj : Disjoint (δ • Set.range (geodesicLine (hyperbolicAxis hh)))
      (Set.range (geodesicLine (hyperbolicAxis hh)))) :
    AreUltraparallel (hyperbolicAxis hh) (δ * hyperbolicAxis hh) := by
  rw [areUltraparallel_iff_disjoint]
  refine ⟨by simpa only [← smul_range_geodesicLine] using hdisj.symm, ?_⟩
  rw [Set.disjoint_left]
  intro ξ hξ1 hξ2
  have hgξ : g • ξ = ξ := by
    rw [smul_eq_self_iff_of_isHyperbolic hh]
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hξ1
  have hδξ : (δ * g * δ⁻¹) • ξ = ξ := by
    have h1 : δ⁻¹ • ξ ∈ ({repellingFixedPoint hh, attractingFixedPoint hh} :
        Set (OnePoint ℝ)) := by
      simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, mul_smul,
        Set.mem_insert_iff, Set.mem_singleton_iff, inv_smul_eq_iff] using hξ2
    rw [mul_smul, mul_smul]
    exact eq_comm.mp (inv_smul_eq_iff.mp ((smul_eq_self_iff_of_isHyperbolic hh _).mpr h1).symm)
  have hk_mem : δ * g * δ⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hδ hg) (Γ.inv_mem hδ)
  have hσ : ∃ (σ : PSL(2, ℝ)) (s : ℝ), s ≠ 0 ∧ σ • (∞ : OnePoint ℝ) = ξ ∧
      σ⁻¹ * g * σ = ↑(dilation s) := by
    rcases (smul_eq_self_iff_of_isHyperbolic hh ξ).1 hgξ with rfl | rfl
    · refine ⟨hyperbolicAxis hh * TauCeti.pslS, -TauCeti.UpperHalfPlane.translationLength hh,
        neg_ne_zero.mpr (TauCeti.UpperHalfPlane.translationLength_pos hh).ne',
        by rw [mul_smul, pslS_smul_infty, hyperbolicAxis_smul_zero], ?_⟩
      have hp : (TauCeti.pslS : PSL(2, ℝ))⁻¹ = TauCeti.pslS :=
        inv_eq_of_mul_eq_one_right TauCeti.pslS_mul_self
      have hmid : (hyperbolicAxis hh)⁻¹ * g * hyperbolicAxis hh =
          ↑(dilation (TauCeti.UpperHalfPlane.translationLength hh)) := by
        conv_lhs => arg 1; arg 2; exact eq_conj_dilation_translationLength hh
        group
      calc (hyperbolicAxis hh * TauCeti.pslS)⁻¹ * g * (hyperbolicAxis hh * TauCeti.pslS) =
            TauCeti.pslS * ((hyperbolicAxis hh)⁻¹ * g * hyperbolicAxis hh) * TauCeti.pslS := by
              rw [mul_inv_rev, hp]; group
        _ = ↑(dilation (-TauCeti.UpperHalfPlane.translationLength hh)) := by
          rw [hmid, pslS_mul_dilation_mul_pslS]
    · refine ⟨hyperbolicAxis hh, TauCeti.UpperHalfPlane.translationLength hh,
        (TauCeti.UpperHalfPlane.translationLength_pos hh).ne', hyperbolicAxis_smul_infty hh, ?_⟩
      conv_lhs => arg 1; arg 2; exact eq_conj_dilation_translationLength hh
      group
  obtain ⟨σ, s, hs, hσξ, hσg⟩ := hσ
  let Γ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct σ⁻¹ • Γ
  have : DiscreteTopology Γ' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  have hDmem : (↑(dilation s) : PSL(2, ℝ)) ∈ Γ' :=
    ⟨g, hg, show (ConjAct.toConjAct σ⁻¹) • g = ↑(dilation s) by
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv, hσg]⟩
  have hKmem : σ⁻¹ * (δ * g * δ⁻¹) * σ ∈ Γ' :=
    ⟨δ * g * δ⁻¹, hk_mem, show (ConjAct.toConjAct σ⁻¹) • (δ * g * δ⁻¹) = σ⁻¹ * (δ * g * δ⁻¹) * σ by
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]⟩
  obtain ⟨X, hX⟩ := QuotientGroup.mk_surjective (σ⁻¹ * (δ * g * δ⁻¹) * σ)
  have hX10 : X 1 0 = 0 := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff X).1
    (by rw [hX, mul_smul, mul_smul, hσξ, hδξ, ← hσξ, inv_smul_smul])
  have htrD : 2 ≤ |((dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [trace_dilation, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)),
      show Real.exp (s / 2) + Real.exp (-(s / 2)) = 2 * Real.cosh (s / 2) by
        rw [Real.cosh_eq]; ring]
    linarith [Real.one_lt_cosh.mpr (div_ne_zero hs two_ne_zero)]
  have hcomm' : (↑(dilation s) : PSL(2, ℝ)) * (X : PSL(2, ℝ)) =
      (X : PSL(2, ℝ)) * ↑(dilation s) := by
    by_contra hnc
    exact (Fuchsian.trace_commutatorElement_ne_two_of_discrete_noncomm
      Γ' hDmem (hX ▸ hKmem) hnc htrD) (by rw [trace_commutatorElement_dilation, hX10]; ring)
  have hcomm : g * (δ * g * δ⁻¹) = (δ * g * δ⁻¹) * g := by
    have h' : (σ⁻¹ * g * σ) * (σ⁻¹ * (δ * g * δ⁻¹) * σ) =
        (σ⁻¹ * (δ * g * δ⁻¹) * σ) * (σ⁻¹ * g * σ) := by rw [hσg, ← hX]; exact hcomm'
    simpa [mul_assoc] using congrArg (fun x ↦ σ * x * σ⁻¹) h'
  have hk_hyp : IsHyperbolic (δ * g * δ⁻¹) := isHyperbolic_conj δ hh
  have heq : Set.range (geodesicLine (hyperbolicAxis hh)) =
      Set.range (geodesicLine (hyperbolicAxis hk_hyp)) := by
    by_contra hne; exact not_commute_of_axes_inter hh hk_hyp hne hcomm
  rw [range_geodesicLine_hyperbolicAxis_conj δ hh] at heq
  have hmem0 : geodesicLine (hyperbolicAxis hh) 0 ∈
      δ • Set.range (geodesicLine (hyperbolicAxis hh)) := by
    rw [← heq]; exact ⟨0, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem0 ⟨0, rfl⟩

private lemma ultraparallel_standard_frame {u v : PSL(2, ℝ)} (hu : AreUltraparallel u v) :
    ∃ (p₁ : PSL(2, ℝ)) (r : ℝ),
      |r| = dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ∧
      Set.range (geodesicLine u) = p₁ • Set.range (geodesicLine (1 : PSL(2, ℝ))) ∧
      Set.range (geodesicLine v) =
        p₁ • ((↑(rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) : PSL(2, ℝ)) •
          Set.range (geodesicLine (1 : PSL(2, ℝ)))) := by
  set m := commonPerpendicular hu
  set ho₁ := areOrthogonal_left_commonPerpendicular hu
  set ho₂ := (areOrthogonal_commonPerpendicular_right hu).symm
  obtain ⟨t₁, hm_range⟩ := (areOrthogonal_iff_exists_range_eq u m).mp ho₁
  set p₁ : PSL(2, ℝ) := u * ↑(dilation t₁)
  set m'' : PSL(2, ℝ) := p₁ * ↑(rotation (Real.pi / 4))
  have hm_eq : Set.range (geodesicLine m) = Set.range (geodesicLine m'') := hm_range
  have hrotI : (↑(rotation (Real.pi / 4)) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hz₁ : orthoInter ho₁ = geodesicLine m'' 0 := by
    refine (orthoInter_eq_of_mem ho₁ ?_ ?_).symm
    · rw [geodesicLine_zero, mul_smul, hrotI, ← geodesicLine_zero,
        ← range_geodesicLine_mul_dilation u t₁]
      exact ⟨0, rfl⟩
    · rw [hm_eq]; exact ⟨0, rfl⟩
  have ho₂' : AreOrthogonal m'' v := (areOrthogonal_of_range_eq hm_eq rfl).mp ho₂.symm
  obtain ⟨r, hv_range⟩ := (areOrthogonal_iff_exists_range_eq m'' v).mp ho₂'
  have hz₂ : orthoInter ho₂ = geodesicLine m'' r := by
    refine (orthoInter_eq_of_mem ho₂ ?_ ?_).symm
    · rw [hv_range]; refine ⟨0, ?_⟩
      rw [geodesicLine_zero, mul_smul, hrotI, mul_smul, UpperHalfPlane.pslMk_smul,
        ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
    · rw [hm_eq]; exact ⟨r, rfl⟩
  have hpsl : m'' * ↑(dilation r) * ↑(rotation (Real.pi / 4)) =
      p₁ * (↑(rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) : PSL(2, ℝ)) *
        TauCeti.pslS := by
    have hpi : (↑(rotation (Real.pi / 4)) : PSL(2, ℝ)) * ↑(rotation (Real.pi / 4)) =
        TauCeti.pslS := by
      rw [← QuotientGroup.mk_mul, ← rotation_add, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by
        ring, pslMk_rotation_pi_div_two]
    calc m'' * ↑(dilation r) * ↑(rotation (Real.pi / 4)) =
          p₁ * (↑(rotation (Real.pi / 4)) * ↑(dilation r) * (↑(rotation (Real.pi / 4)))⁻¹) *
            (↑(rotation (Real.pi / 4)) * ↑(rotation (Real.pi / 4))) := by dsimp [m'']; group
      _ = _ := by rw [hpi, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  refine ⟨p₁, r, ?_, ?_, ?_⟩
  · rw [hz₁, hz₂, dist_geodesicLine, zero_sub, abs_neg]
  · rw [smul_range_geodesicLine, mul_one, range_geodesicLine_mul_dilation]
  · rw [hv_range, hpsl, range_geodesicLine_mul_pslS, smul_range_geodesicLine,
      smul_range_geodesicLine, mul_one]

private lemma rotation_pi_div_four_conj_dilation_entries (r : ℝ) :
    let K : SL(2, ℝ) := rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹
    K 0 0 = Real.cosh (r / 2) ∧ K 1 1 = Real.cosh (r / 2) ∧
      K 0 1 ^ 2 = Real.sinh (r / 2) ^ 2 ∧ K 1 0 ^ 2 = Real.sinh (r / 2) ^ 2 := by
  intro K
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs_sq : (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) ^ 2 = 1 / 4 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h01_sq : (rotation (Real.pi / 4) 0 1 * rotation (Real.pi / 4) 1 0) =
      -(Real.sin (Real.pi / 4) ^ 2) := by
    rw [coe_rotation]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 0 0 = _
    rw [conj_dilation_apply_zero_zero, h01_sq, hsin_sq, Real.cosh_eq]; ring
  · change (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 1 1 = _
    rw [conj_dilation_apply_one_one, h01_sq, hsin_sq, Real.cosh_eq]; ring
  · change (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 0 1 ^ 2 = _
    rw [conj_dilation_apply_zero_one, coe_rotation]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]; rw [mul_pow, hcs_sq, Real.sinh_eq]; ring
  · change (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 1 0 ^ 2 = _
    rw [conj_dilation_apply_one_zero, coe_rotation]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    rw [mul_pow, show (-Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) ^ 2 =
      (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) ^ 2 by ring, hcs_sq, Real.sinh_eq]; ring

private lemma dilation_mul_sl_mul_dilation (a b : ℝ) (X : SL(2, ℝ)) :
    (dilation a * X * dilation b) 0 0 = Real.exp ((a + b) / 2) * X 0 0 ∧
    (dilation a * X * dilation b) 1 1 = Real.exp (-(a + b) / 2) * X 1 1 ∧
    (dilation a * X * dilation b) 0 1 = Real.exp ((a - b) / 2) * X 0 1 ∧
    (dilation a * X * dilation b) 1 0 = Real.exp (-(a - b) / 2) * X 1 0 := by
  have hcoe : ((dilation a * X * dilation b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (dilation a : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ) *
        (dilation b : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hcoe, coe_dilation, coe_dilation]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      first
      | (rw [show (Real.exp (a / 2) * X 0 0 + 0 * X 1 0) * Real.exp (b / 2) +
          (Real.exp (a / 2) * X 0 1 + 0 * X 1 1) * 0 =
          (Real.exp (a / 2) * Real.exp (b / 2)) * X 0 0 by ring, ← Real.exp_add]; ring_nf)
      | (rw [show (0 * X 0 0 + Real.exp (-(a / 2)) * X 1 0) * 0 +
          (0 * X 0 1 + Real.exp (-(a / 2)) * X 1 1) * Real.exp (-(b / 2)) =
          (Real.exp (-(a / 2)) * Real.exp (-(b / 2))) * X 1 1 by ring, ← Real.exp_add]; ring_nf)
      | (rw [show (Real.exp (a / 2) * X 0 0 + 0 * X 1 0) * 0 +
          (Real.exp (a / 2) * X 0 1 + 0 * X 1 1) * Real.exp (-(b / 2)) =
          (Real.exp (a / 2) * Real.exp (-(b / 2))) * X 0 1 by ring, ← Real.exp_add]; ring_nf)
      | (rw [show (0 * X 0 0 + Real.exp (-(a / 2)) * X 1 0) * Real.exp (b / 2) +
          (0 * X 0 1 + Real.exp (-(a / 2)) * X 1 1) * 0 =
          (Real.exp (-(a / 2)) * Real.exp (b / 2)) * X 1 0 by ring, ← Real.exp_add]; ring_nf)

/-- **Minimal distance along the common perpendicular**: for any two ultraparallel geodesics
`u, v : PSL(2, ℝ)` and any points `z ∈ ax(u)`, `w ∈ ax(v)`, the distance `dist z w` is bounded
below by the distance between the feet of the common perpendicular. -/
theorem dist_orthoInter_le_dist_of_areUltraparallel {u v : PSL(2, ℝ)} (hu : AreUltraparallel u v)
    {z w : ℍ} (hz : z ∈ Set.range (geodesicLine u)) (hw : w ∈ Set.range (geodesicLine v)) :
    dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
      (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) ≤ dist z w := by
  obtain ⟨p₁, r, hr_dist, hu_range, hv_range⟩ := ultraparallel_standard_frame hu
  set d := dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
    (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm)
  set K : SL(2, ℝ) := rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹
  obtain ⟨t, ht⟩ : p₁⁻¹ • z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    rw [hu_range] at hz; rwa [Set.mem_smul_set_iff_inv_smul_mem] at hz
  obtain ⟨s, hs⟩ : (K : PSL(2, ℝ))⁻¹ • (p₁⁻¹ • w) ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    rw [hv_range] at hw; rw [Set.mem_smul_set_iff_inv_smul_mem] at hw
    rwa [Set.mem_smul_set_iff_inv_smul_mem] at hw
  have hz_eq : p₁⁻¹ • z = dilation t • UpperHalfPlane.I := by
    rw [← ht, geodesicLine_one_eq_dilation_smul_I]
  have hw_eq : p₁⁻¹ • w = (K * dilation s) • UpperHalfPlane.I := by
    have h1 : (K : PSL(2, ℝ))⁻¹ • (p₁⁻¹ • w) =
        ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I := by
      rw [← hs, geodesicLine_one_eq_dilation_smul_I, UpperHalfPlane.pslMk_smul]
    rw [inv_smul_eq_iff] at h1
    simpa [QuotientGroup.mk_mul, mul_smul, UpperHalfPlane.pslMk_smul] using h1
  set G : SL(2, ℝ) := dilation (-t) * K * dilation s
  have hdist_eq : dist z w = dist (G • UpperHalfPlane.I) UpperHalfPlane.I := by
    calc dist z w = dist (p₁⁻¹ • z) (p₁⁻¹ • w) := ((isometry_smul ℍ p₁⁻¹).dist_eq z w).symm
      _ = dist (dilation t • UpperHalfPlane.I) ((K * dilation s) • UpperHalfPlane.I) := by
          rw [hz_eq, hw_eq]
      _ = dist ((dilation t)⁻¹ • (dilation t • UpperHalfPlane.I))
            ((dilation t)⁻¹ • ((K * dilation s) • UpperHalfPlane.I)) :=
          ((isometry_smul ℍ (dilation t)⁻¹).dist_eq _ _).symm
      _ = dist UpperHalfPlane.I (G • UpperHalfPlane.I) := by
          rw [inv_smul_smul, ← mul_smul, dilation_inv, ← mul_assoc]
      _ = dist (G • UpperHalfPlane.I) UpperHalfPlane.I := dist_comm _ _
  have hK := rotation_pi_div_four_conj_dilation_entries r
  obtain ⟨hG00, hG11, hG01, hG10⟩ := dilation_mul_sl_mul_dilation (-t) s K
  have hcosh_eq : Real.cosh (dist z w) =
      Real.cosh (s - t) * Real.cosh (r / 2) ^ 2 +
        Real.cosh (s + t) * Real.sinh (r / 2) ^ 2 := by
    rw [hdist_eq, cosh_dist_smul_I, hG00, hG11, hG01, hG10, hK.1, hK.2.1,
      mul_pow, mul_pow, mul_pow, mul_pow, hK.2.2.1, hK.2.2.2,
      ← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul]
    rw [show (2 : ℕ) * ((-t + s) / 2) = s - t by ring,
      show (2 : ℕ) * (-(-t + s) / 2) = -(s - t) by ring,
      show (2 : ℕ) * ((-t - s) / 2) = -(s + t) by ring,
      show (2 : ℕ) * (-(-t - s) / 2) = s + t by ring,
      Real.cosh_eq (s - t), Real.cosh_eq (s + t)]; ring
  have hcosh_le : Real.cosh d ≤ Real.cosh (dist z w) := by
    have hcoshr : Real.cosh d = Real.cosh (r / 2) ^ 2 + Real.sinh (r / 2) ^ 2 := by
      rw [← hr_dist, Real.cosh_abs, ← Real.cosh_two_mul, show 2 * (r / 2) = r by ring]
    rw [hcosh_eq, hcoshr]
    have h1 := Real.one_le_cosh (s - t); have h2 := Real.one_le_cosh (s + t)
    nlinarith [sq_nonneg (Real.cosh (r / 2)), sq_nonneg (Real.sinh (r / 2))]
  exact (abs_of_nonneg (dist_nonneg (x := orthoInter _))).symm.trans_le
    ((Real.cosh_le_cosh.mp hcosh_le).trans_eq (abs_of_nonneg dist_nonneg))

/-- **Universal collar-separation inequality**: in a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)`,
for any hyperbolic `g ∈ Γ` and any `δ ∈ Γ` such that `ax(g)` and `δ • ax(g)` are ultraparallel at
common-perpendicular distance `d`, `1 ≤ sinh(translationLength g / 2) * sinh(d / 2)`. -/
theorem sinh_half_translationLength_mul_sinh_half_dist_ge_one (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g δ : PSL(2, ℝ)} (hg : g ∈ Γ) (hh : IsHyperbolic g) (hδ : δ ∈ Γ)
    (hu : AreUltraparallel (hyperbolicAxis hh) (δ * hyperbolicAxis hh)) :
    1 ≤ Real.sinh (translationLength g / 2) *
      Real.sinh (dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm) / 2) := by
  obtain ⟨p₁, r, hr_dist, hu_range, hv_range⟩ := ultraparallel_standard_frame hu
  set d := dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
    (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm)
  have hd_pos : 0 < d := dist_orthoInter_commonPerpendicular_pos hu
  set ℓ := translationLength g
  let Γ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct p₁⁻¹ • Γ
  have : DiscreteTopology Γ' := TauCeti.discreteTopology_of_conjAct_smul_eq rfl
  have hmem (x : PSL(2, ℝ)) : x ∈ Γ' ↔ p₁ * x * p₁⁻¹ ∈ Γ := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  have htf' : ∀ x ∈ Γ', ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1 := by
    intro x hx n hn hpow
    have h1 := htf (p₁ * x * p₁⁻¹) ((hmem x).mp hx) n hn (by
      rw [conj_pow, hpow, mul_one, mul_inv_cancel])
    calc x = p₁⁻¹ * (p₁ * x * p₁⁻¹) * p₁ := by group
      _ = 1 := by rw [h1]; group
  have hp₁_ax : Set.range (geodesicLine (1 : PSL(2, ℝ))) =
      Set.range (geodesicLine (p₁⁻¹ * hyperbolicAxis hh)) := by
    rw [← smul_range_geodesicLine, hu_range, inv_smul_smul]
  have hg'_mem : p₁⁻¹ * g * p₁ ∈ Γ' := (hmem _).mpr (by simpa [mul_assoc] using hg)
  have hD_mem : (↑(dilation ℓ) : PSL(2, ℝ)) ∈ Γ' := by
    have hconj : g = hyperbolicAxis hh * ↑(dilation ℓ) * (hyperbolicAxis hh)⁻¹ := by
      dsimp [ℓ]; rw [psl_translationLength_eq hh]; exact eq_conj_dilation_translationLength hh
    have hg'_eq : p₁⁻¹ * g * p₁ = (p₁⁻¹ * hyperbolicAxis hh) * ↑(dilation ℓ) *
        (p₁⁻¹ * hyperbolicAxis hh)⁻¹ := by
      conv_lhs => arg 1; arg 2; exact hconj
      group
    rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hp₁_ax with ⟨s, hs⟩ | ⟨s, hs⟩
    · have : p₁⁻¹ * g * p₁ = ↑(dilation ℓ) := by
        rw [hg'_eq, hs, one_mul, mk_dilation_conj_dilation]
      exact this ▸ hg'_mem
    · have hp : (TauCeti.pslS : PSL(2, ℝ))⁻¹ = TauCeti.pslS :=
        inv_eq_of_mul_eq_one_right TauCeti.pslS_mul_self
      have hinv : p₁⁻¹ * g * p₁ = (↑(dilation ℓ) : PSL(2, ℝ))⁻¹ := by
        calc p₁⁻¹ * g * p₁ = TauCeti.pslS * (↑(dilation s) * ↑(dilation ℓ) *
              (↑(dilation s) : PSL(2, ℝ))⁻¹) * TauCeti.pslS := by
                rw [hg'_eq, hs, one_mul, mul_inv_rev, hp]; group
          _ = (↑(dilation ℓ) : PSL(2, ℝ))⁻¹ := by
            rw [mk_dilation_conj_dilation, pslS_mul_dilation_mul_pslS, ← QuotientGroup.mk_inv,
              dilation_inv]
      exact inv_inv (↑(dilation ℓ) : PSL(2, ℝ)) ▸ Γ'.inv_mem (hinv ▸ hg'_mem)
  have hδ'_mem : p₁⁻¹ * δ * p₁ ∈ Γ' := (hmem _).mpr (by simpa [mul_assoc] using hδ)
  set K : SL(2, ℝ) := rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹
  have hK_ax : Set.range (geodesicLine (1 : PSL(2, ℝ))) =
      Set.range (geodesicLine ((K : PSL(2, ℝ))⁻¹ * (p₁⁻¹ * δ * p₁))) := by
    calc Set.range (geodesicLine (1 : PSL(2, ℝ))) =
          (K : PSL(2, ℝ))⁻¹ • (p₁⁻¹ • (δ • (p₁ • Set.range (geodesicLine (1 : PSL(2, ℝ)))))) := by
          rw [← hu_range, smul_range_geodesicLine, hv_range, inv_smul_smul, inv_smul_smul]
      _ = Set.range (geodesicLine ((K : PSL(2, ℝ))⁻¹ * (p₁⁻¹ * δ * p₁))) := by
          simp only [smul_range_geodesicLine, mul_one, mul_assoc]
  have hH_mem : ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ' := by
    have hpsl : ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) =
        ↑(dilation ℓ) * (K : PSL(2, ℝ)) * (↑(dilation ℓ) : PSL(2, ℝ))⁻¹ * (K : PSL(2, ℝ))⁻¹ := by
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv]
    rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hK_ax with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hδ'_eq : p₁⁻¹ * δ * p₁ = (K : PSL(2, ℝ)) * ↑(dilation s) := by
        calc p₁⁻¹ * δ * p₁ = (K : PSL(2, ℝ)) * ((K : PSL(2, ℝ))⁻¹ * (p₁⁻¹ * δ * p₁)) := by group
          _ = (K : PSL(2, ℝ)) * ↑(dilation s) := by rw [hs, one_mul]
      have hcomm_eq : ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) =
          ↑(dilation ℓ) * ((p₁⁻¹ * δ * p₁) * (↑(dilation ℓ) : PSL(2, ℝ))⁻¹ *
            (p₁⁻¹ * δ * p₁)⁻¹) := by
        calc ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) =
              ↑(dilation ℓ) * ((K : PSL(2, ℝ)) * (↑(dilation s) * ↑(dilation (-ℓ)) *
                (↑(dilation s) : PSL(2, ℝ))⁻¹) * (K : PSL(2, ℝ))⁻¹) := by
              rw [hpsl, mk_dilation_conj_dilation, ← QuotientGroup.mk_inv, dilation_inv]; group
          _ = _ := by
            simp only [hδ'_eq, mul_inv_rev, ← QuotientGroup.mk_inv, dilation_inv, mul_assoc]
      rw [hcomm_eq]
      exact Γ'.mul_mem hD_mem (Γ'.mul_mem (Γ'.mul_mem hδ'_mem (Γ'.inv_mem hD_mem))
        (Γ'.inv_mem hδ'_mem))
    · have hδ'_eq : p₁⁻¹ * δ * p₁ = (K : PSL(2, ℝ)) * TauCeti.pslS * ↑(dilation s) := by
        calc p₁⁻¹ * δ * p₁ = (K : PSL(2, ℝ)) * ((K : PSL(2, ℝ))⁻¹ * (p₁⁻¹ * δ * p₁)) := by group
          _ = (K : PSL(2, ℝ)) * TauCeti.pslS * ↑(dilation s) := by rw [hs, one_mul]; group
      have hp : (TauCeti.pslS : PSL(2, ℝ))⁻¹ = TauCeti.pslS :=
        inv_eq_of_mul_eq_one_right TauCeti.pslS_mul_self
      have hcomm_eq : ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) =
          ↑(dilation ℓ) * ((p₁⁻¹ * δ * p₁) * ↑(dilation ℓ) * (p₁⁻¹ * δ * p₁)⁻¹) := by
        calc ((⁅dilation ℓ, K⁆ : SL(2, ℝ)) : PSL(2, ℝ)) =
              ↑(dilation ℓ) * ((K : PSL(2, ℝ)) * (TauCeti.pslS * (↑(dilation s) * ↑(dilation ℓ) *
                (↑(dilation s) : PSL(2, ℝ))⁻¹) * TauCeti.pslS) * (K : PSL(2, ℝ))⁻¹) := by
              rw [hpsl, mk_dilation_conj_dilation, pslS_mul_dilation_mul_pslS,
                ← QuotientGroup.mk_inv, dilation_inv]; group
          _ = _ := by rw [hδ'_eq]; simp only [mul_inv_rev, hp]; group
      rw [hcomm_eq]
      exact Γ'.mul_mem hD_mem (Γ'.mul_mem (Γ'.mul_mem hδ'_mem hD_mem) (Γ'.inv_mem hδ'_mem))
  have h2le := Fuchsian.two_le_abs_trace_of_discrete_torsionFree Γ' htf' hH_mem
  have hK_entries := rotation_pi_div_four_conj_dilation_entries r
  have hK01_eq_10 : K 0 1 = K 1 0 := by
    change (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 0 1 =
      (rotation (Real.pi / 4) * dilation r * (rotation (Real.pi / 4))⁻¹) 1 0
    rw [conj_dilation_apply_zero_one, conj_dilation_apply_one_zero, coe_rotation]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]; ring
  have htr : Matrix.trace (↑⁅dilation ℓ, K⁆ : Matrix (Fin 2) (Fin 2) ℝ) =
      2 - 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sinh (d / 2) ^ 2 := by
    rw [trace_commutatorElement_dilation, hK01_eq_10, ← sq, hK_entries.2.2.2,
      show Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2)) = 2 * Real.sinh (ℓ / 2) by
        rw [Real.sinh_eq]; ring,
      show Real.sinh (r / 2) ^ 2 = Real.sinh (d / 2) ^ 2 by
        rw [← hr_dist]
        rcases abs_choice r with h | h
        · rw [h]
        · rw [h]; simp [neg_div, Real.sinh_neg]]
    ring
  rw [htr] at h2le
  have hsℓ : 0 < Real.sinh (ℓ / 2) := sinh_half_translationLength_pos hh
  have hsd : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.mpr (half_pos hd_pos)
  have h4pos : 0 < 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sinh (d / 2) ^ 2 := by positivity
  have hle_neg2 : 2 - 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sinh (d / 2) ^ 2 ≤ -2 := by
    rcases le_or_gt 0 (2 - 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sinh (d / 2) ^ 2) with hnn | hneg
    · rw [abs_of_nonneg hnn] at h2le; linarith
    · rw [abs_of_neg hneg] at h2le; linarith
  nlinarith [mul_nonneg hsℓ.le hsd.le]

/-- **Embedded open collar disjointness**: if `g ∈ Γ` has a simple axis in a discrete torsion-free
subgroup `Γ ≤ PSL(2, ℝ)`, then the open `w`-collar around `ax(g)` of half-width
`w = arsinh(1 / sinh(translationLength g / 2))` is disjoint from every `Γ`-translate `δ • C` with
`δ • ax(g) ≠ ax(g)`. -/
theorem disjoint_collar_translate_of_isSimpleAxis (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g δ : PSL(2, ℝ)} (hg : g ∈ Γ) (hh : IsHyperbolic g) (hsimple : IsSimpleAxis Γ hh)
    (hδ : δ ∈ Γ)
    (hne : δ • Set.range (geodesicLine (hyperbolicAxis hh)) ≠
      Set.range (geodesicLine (hyperbolicAxis hh))) :
    let w := Real.arsinh (1 / Real.sinh (translationLength g / 2))
    let C : Set ℍ := {z : ℍ | ∃ p ∈ Set.range (geodesicLine (hyperbolicAxis hh)), dist z p < w}
    Disjoint (δ • C) C := by
  intro w C
  have hdisj := (hsimple δ hδ).resolve_left hne
  have hu := areUltraparallel_of_disjoint_translate Γ hg hh hδ hdisj
  have hge := sinh_half_translationLength_mul_sinh_half_dist_ge_one Γ htf hg hh hδ hu
  set d := dist (orthoInter (areOrthogonal_left_commonPerpendicular hu))
    (orthoInter (areOrthogonal_commonPerpendicular_right hu).symm)
  have hw_le : w ≤ d / 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact (div_le_iff₀' (sinh_half_translationLength_pos hh)).mpr hge
  rw [Set.disjoint_left]
  rintro z ⟨z', hz', rfl⟩ hzC
  obtain ⟨q, hq, hzq⟩ := hz'; obtain ⟨p, hp, hzp⟩ := hzC
  have hq' : δ • q ∈ Set.range (geodesicLine (δ * hyperbolicAxis hh)) := by
    rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hq
  have hd_le := dist_orthoInter_le_dist_of_areUltraparallel hu hp hq'
  have htri := dist_triangle p (δ • z') (δ • q)
  have h1 : dist p (δ • z') < w := by rw [dist_comm]; exact hzp
  have h2 : dist (δ • z') (δ • q) < w := by rw [(isometry_smul ℍ δ).dist_eq]; exact hzq
  linarith

private lemma smul_axis_ne_axis_of_hyperbolic {g₁ g₂ : PSL(2, ℝ)} (h₁ : IsHyperbolic g₁)
    (h₂ : IsHyperbolic g₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    g₂ • Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₁)) := by
  intro heq
  rw [smul_range_geodesicLine] at heq
  rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq.symm with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hg₂ : g₂ = hyperbolicAxis h₁ * ↑(dilation s) * (hyperbolicAxis h₁)⁻¹ := by
      calc g₂ = (g₂ * hyperbolicAxis h₁) * (hyperbolicAxis h₁)⁻¹ := by group
        _ = hyperbolicAxis h₁ * ↑(dilation s) * (hyperbolicAxis h₁)⁻¹ := by rw [hs]
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, dilation_zero, QuotientGroup.mk_one, mul_one, mul_inv_cancel] at hg₂
      have hpos : 0 < translationLength g₂ := by
        rw [psl_translationLength_eq h₂]; exact TauCeti.UpperHalfPlane.translationLength_pos h₂
      rw [hg₂, translationLength_one] at hpos; exact lt_irrefl 0 hpos
    have hstab : (hyperbolicAxis h₁ * ↑(dilation s) * (hyperbolicAxis h₁)⁻¹) •
        Set.range (geodesicLine (hyperbolicAxis h₂)) =
        Set.range (geodesicLine (hyperbolicAxis h₂)) := by
      rw [← hg₂]; exact smul_range_geodesicLine_hyperbolicAxis h₂
    rw [smul_range_geodesicLine_eq_iff_of_conj_dilation hs0] at hstab
    exact hne hstab.symm
  · have hg₂ : g₂ = hyperbolicAxis h₁ * (TauCeti.pslS * ↑(dilation s)) *
        (hyperbolicAxis h₁)⁻¹ := by
      calc g₂ = (g₂ * hyperbolicAxis h₁) * (hyperbolicAxis h₁)⁻¹ := by group
        _ = hyperbolicAxis h₁ * (TauCeti.pslS * ↑(dilation s)) * (hyperbolicAxis h₁)⁻¹ := by
          rw [hs]; group
    have hsq : (TauCeti.pslS * ↑(dilation s)) ^ 2 = 1 := by
      rw [sq, ← mul_assoc, pslS_mul_dilation_mul_pslS, ← QuotientGroup.mk_mul, ← dilation_add,
        neg_add_cancel, dilation_zero, QuotientGroup.mk_one]
    exact not_isOfFinOrder_of_isHyperbolic h₂ (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by
      rw [hg₂, conj_pow, hsq, mul_one, mul_inv_cancel]⟩)

/-- **Buser's collar inequality**: in a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)`, if
`g₁, g₂ ∈ Γ` are hyperbolic elements with distinct intersecting axes and `g₁` has a simple axis,
then `1 ≤ sinh(translationLength g₁ / 2) * sinh(translationLength g₂ / 2)`. -/
theorem buserCollar_sinh_mul_sinh_ge_one (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂)
    (hsimple : IsSimpleAxis Γ h₁) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    1 ≤ Real.sinh (translationLength g₁ / 2) * Real.sinh (translationLength g₂ / 2) := by
  have hdisj := (hsimple g₂ hg₂).resolve_left (smul_axis_ne_axis_of_hyperbolic h₁ h₂ hne)
  have hu := areUltraparallel_of_disjoint_translate Γ hg₁ h₁ hg₂ hdisj
  have hge := sinh_half_translationLength_mul_sinh_half_dist_ge_one Γ htf hg₁ h₁ hg₂ hu
  set z₀ := geodesicLine (hyperbolicAxis h₁) t₁
  have hz₀₁ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis h₁)) := ⟨t₁, rfl⟩
  have hg₂z₀ : g₂ • z₀ ∈ Set.range (geodesicLine (g₂ * hyperbolicAxis h₁)) := by
    rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz₀₁
  have hd_le := dist_orthoInter_le_dist_of_areUltraparallel hu hz₀₁ hg₂z₀
  rw [show dist z₀ (g₂ • z₀) = translationLength g₂ by
    rw [dist_comm, psl_translationLength_eq h₂]
    exact dist_smul_eq_translationLength_of_mem_axis h₂ ⟨t₂, hinter.symm⟩] at hd_le
  exact hge.trans (mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hd_le two_pos.le))
    (sinh_half_translationLength_pos h₁).le)

private lemma orthogonal_dilation_pair_axes {t : ℝ} (ht : 0 < t) :
    let A₁ : SL(2, ℝ) := dilation t
    let A₂ : SL(2, ℝ) := rotation (Real.pi / 4) * dilation t * (rotation (Real.pi / 4))⁻¹
    ∃ (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ))) (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ))),
      translationLength (A₁ : PSL(2, ℝ)) = t ∧ translationLength (A₂ : PSL(2, ℝ)) = t ∧
      (∃ t₁ t₂ : ℝ, geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂) ∧
      Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis h₂)) := by
  intro A₁ A₂
  have h₁ : IsHyperbolic (A₁ : PSL(2, ℝ)) := (isHyperbolic_def _).mpr ⟨1, t, ht, by simp [A₁]⟩
  have h₂ : IsHyperbolic (A₂ : PSL(2, ℝ)) := (isHyperbolic_def _).mpr
    ⟨↑(rotation (Real.pi / 4)), t, ht, by
      simp only [A₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
  have hℓ₁ : translationLength (A₁ : PSL(2, ℝ)) = t := by
    rw [show (A₁ : PSL(2, ℝ)) = (1 : PSL(2, ℝ)) * ↑(dilation t) * 1⁻¹ by simp [A₁],
      translationLength_conj_dilation, abs_of_pos ht]
  have hℓ₂ : translationLength (A₂ : PSL(2, ℝ)) = t := by
    rw [show (A₂ : PSL(2, ℝ)) = ↑(rotation (Real.pi / 4)) * ↑(dilation t) *
        (↑(rotation (Real.pi / 4)) : PSL(2, ℝ))⁻¹ by
        simp only [A₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv],
      translationLength_conj_dilation, abs_of_pos ht]
  have hax₁ : Set.range (geodesicLine (hyperbolicAxis h₁)) =
      Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    refine (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq h₁ ?_).symm
    rw [smul_range_geodesicLine, mul_one, show (A₁ : PSL(2, ℝ)) = 1 * ↑(dilation t) by simp [A₁],
      range_geodesicLine_mul_dilation]
  have hax₂ : Set.range (geodesicLine (hyperbolicAxis h₂)) =
      Set.range (geodesicLine (↑(rotation (Real.pi / 4)) : PSL(2, ℝ))) := by
    refine (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq h₂ ?_).symm
    have hmul : (A₂ : PSL(2, ℝ)) * ↑(rotation (Real.pi / 4)) =
        ↑(rotation (Real.pi / 4)) * ↑(dilation t) := by
      simp only [A₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
    rw [smul_range_geodesicLine, hmul, range_geodesicLine_mul_dilation]
  have hI₁ : UpperHalfPlane.I ∈ Set.range (geodesicLine (hyperbolicAxis h₁)) := by
    rw [hax₁]; exact ⟨0, (geodesicLine_zero 1).trans (one_smul _ _)⟩
  have hI₂ : UpperHalfPlane.I ∈ Set.range (geodesicLine (hyperbolicAxis h₂)) := by
    rw [hax₂]; exact ⟨0, by rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]⟩
  obtain ⟨t₁, ht₁⟩ := hI₁; obtain ⟨t₂, ht₂⟩ := hI₂
  refine ⟨h₁, h₂, hℓ₁, hℓ₂, ⟨t₁, t₂, ht₁.trans ht₂.symm⟩, ?_⟩
  rw [hax₁, hax₂]
  intro heq
  have hang : geodesicAngle (1 : PSL(2, ℝ)) ↑(rotation (Real.pi / 4)) = Real.pi / 2 := by
    rw [geodesicAngle_one_rotation (by
        rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]; linarith [Real.pi_pos]),
      abs_of_pos (div_pos Real.pi_pos (by norm_num))]; ring
  rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hI : geodesicLine (1 : PSL(2, ℝ)) r = geodesicLine 1 0 := by
      rw [geodesicLine_one_eq_dilation_smul_I, ← UpperHalfPlane.pslMk_smul,
        ← one_mul ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)), ← hr, UpperHalfPlane.pslMk_smul,
        rotation_smul_I, geodesicLine_zero, one_smul]
    rw [geodesicLine_injective 1 hI, dilation_zero, QuotientGroup.mk_one, mul_one] at hr
    rw [hr, geodesicAngle_self] at hang; linarith [Real.pi_pos]
  · have hrot : (↑(rotation (Real.pi / 4)) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [UpperHalfPlane.pslMk_smul, rotation_smul_I]
    rw [hr, one_mul, mul_smul] at hrot
    have hds : ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
      calc ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I =
            TauCeti.pslS • (TauCeti.pslS • ((dilation r : SL(2, ℝ)) : PSL(2, ℝ)) •
              UpperHalfPlane.I) := by rw [← mul_smul, TauCeti.pslS_mul_self, one_smul]
        _ = TauCeti.pslS • UpperHalfPlane.I := by rw [hrot]
        _ = UpperHalfPlane.I := pslS_smul_I
    have hI : geodesicLine (1 : PSL(2, ℝ)) r = geodesicLine 1 0 := by
      rw [geodesicLine_one_eq_dilation_smul_I, ← UpperHalfPlane.pslMk_smul, hds, geodesicLine_zero,
        one_smul]
    rw [geodesicLine_injective 1 hI, dilation_zero, QuotientGroup.mk_one, mul_one, one_mul] at hr
    rw [hr, geodesicAngle_comm, show (TauCeti.pslS : PSL(2, ℝ)) = 1 * TauCeti.pslS by rw [one_mul],
      geodesicAngle_mul_pslS_left, geodesicAngle_self, sub_zero] at hang
    linarith [Real.pi_pos]

/-- **Necessity of discreteness / torsion-free hypothesis**: without the discrete torsion-free
subgroup hypothesis, two hyperbolic elements with transversely intersecting axes can satisfy
`sinh(ℓ₁ / 2) * sinh(ℓ₂ / 2) < 1`. -/
theorem exists_intersecting_hyperbolic_sinh_mul_sinh_lt_one :
    ∃ (g₁ g₂ : PSL(2, ℝ)) (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂),
      (∃ t₁ t₂ : ℝ, geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂) ∧
      Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis h₂)) ∧
      Real.sinh (translationLength g₁ / 2) * Real.sinh (translationLength g₂ / 2) < 1 := by
  obtain ⟨h₁, h₂, hℓ₁, hℓ₂, hinter, hne⟩ := orthogonal_dilation_pair_axes zero_lt_one
  refine ⟨_, _, h₁, h₂, hinter, hne, ?_⟩
  rw [hℓ₁, hℓ₂]
  have hexp : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hsinh : Real.sinh (1 / 2) < 1 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(1 / 2))]
  have hsinh_pos : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
  nlinarith

/-- **Sharpness of Buser's collar inequality**: taking translation length `t = 2 * arsinh 1` and
orthogonal rotation `π / 4` yields two intersecting hyperbolic matrices with
`sinh(ℓ₁ / 2) * sinh(ℓ₂ / 2) = 1` and commutator trace `-2`. -/
theorem exists_intersecting_hyperbolic_sinh_mul_sinh_eq_one :
    ∃ (A₁ A₂ : SL(2, ℝ)) (h₁ : IsHyperbolic (A₁ : PSL(2, ℝ)))
      (h₂ : IsHyperbolic (A₂ : PSL(2, ℝ))),
      (∃ t₁ t₂ : ℝ, geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂) ∧
      Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis h₂)) ∧
      Real.sinh (translationLength (A₁ : PSL(2, ℝ)) / 2) *
        Real.sinh (translationLength (A₂ : PSL(2, ℝ)) / 2) = 1 ∧
      Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) = -2 := by
  set t : ℝ := 2 * Real.arsinh 1
  have ht : 0 < t := mul_pos two_pos (Real.arsinh_pos_iff.mpr zero_lt_one)
  obtain ⟨h₁, h₂, hℓ₁, hℓ₂, hinter, hne⟩ := orthogonal_dilation_pair_axes ht
  refine ⟨dilation t, rotation (Real.pi / 4) * dilation t * (rotation (Real.pi / 4))⁻¹,
    h₁, h₂, hinter, hne, ?_, ?_⟩
  · rw [hℓ₁, hℓ₂, show t / 2 = Real.arsinh 1 by dsimp [t]; ring, Real.sinh_arsinh, one_mul]
  · have htr := two_sub_trace_commutator_dilation_conj_rotation t t (Real.pi / 4)
    rw [show t / 2 = Real.arsinh 1 by dsimp [t]; ring, Real.sinh_arsinh,
      show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at htr
    linarith

end BuserCollar

end UpperHalfPlane
