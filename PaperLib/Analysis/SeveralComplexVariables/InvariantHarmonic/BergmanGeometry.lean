module

public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bergman Riemannian Geometry on the Complex Euclidean Unit Ball

The Bergman Riemannian inner product, Bergman tangent norm, true Riemannian Bergman gradient,
Möbius and unitary invariance, Bergman curve length, Bergman (hyperbolic) distance with its
closed-form evaluation, and the global Bergman–Lipschitz estimate for `C¹` functions on the
complex Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`.

## Main declarations

* `PaperLib.Complex.bergmanInner`, `PaperLib.Complex.bergmanNorm`,
  `PaperLib.Complex.bergmanInner_eq_leviForm`,
  `PaperLib.Complex.abs_bergmanInner_le_bergmanNorm_mul`,
  `PaperLib.Complex.bergmanInner_linearIsometryEquiv`,
  `PaperLib.Complex.bergmanInner_unitBallMobius`,
  `PaperLib.Complex.bergmanNorm_unitBallMobius`.
* `PaperLib.Complex.bergmanGradient`, `PaperLib.Complex.bergmanInner_bergmanGradient`,
  `PaperLib.Complex.bergmanNorm_bergmanGradient_sq`,
  `PaperLib.Complex.mul_norm_gradient_le_bergmanNorm_bergmanGradient`,
  `PaperLib.Complex.bergmanNorm_bergmanGradient_comp_unitBallMobius`,
  `PaperLib.Complex.bergmanNorm_bergmanGradient_eq_norm_gradient_comp_unitBallMobius_zero`.
* `PaperLib.Complex.bergmanCurveLength`, `PaperLib.Complex.bergmanDist`,
  `PaperLib.Complex.bergmanDist_unitBallMobius`,
  `PaperLib.Complex.bergmanDist_linearIsometryEquiv`,
  `PaperLib.Complex.abs_sub_le_mul_bergmanDist`, `PaperLib.Complex.bergmanDist_eq`,
  `PaperLib.Complex.bergmanDist_nonneg`, `PaperLib.Complex.bergmanDist_self`,
  `PaperLib.Complex.bergmanDist_symm`, `PaperLib.Complex.bergmanDist_eq_zero_iff`.

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace PaperLib.Complex

open _root_.Complex

variable {n : ℕ}

/-! ### Part 1: Bergman Riemannian Inner Product and Norm -/

section BergmanMetric

private lemma real_inner_eq_re_complex_inner (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]; rfl

private lemma re_inner_self (v : EuclideanSpace ℂ (Fin n)) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re]

private lemma norm_complex_inner_le (u v : EuclideanSpace ℂ (Fin n)) :
    ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm (𝕜 := ℂ) u v

private lemma one_sub_norm_sq_pos {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]

private lemma dim_add_one_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) + 1 := by positivity

/-- The Bergman Riemannian inner product on tangent vectors `u, v` at `z` in the complex Euclidean
unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
noncomputable def bergmanInner (z u v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ((n : ℝ) + 1) * ((1 - ‖z‖ ^ 2)⁻¹ * (inner ℂ u v).re +
    ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * (inner ℂ u z * inner ℂ z v).re)

/-- Unfolding equation for `bergmanInner`. -/
theorem bergmanInner_def (z u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u v =
      ((n : ℝ) + 1) * ((1 - ‖z‖ ^ 2)⁻¹ * (inner ℂ u v).re +
        ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * (inner ℂ u z * inner ℂ z v).re) := by rfl

/-- Identification of `bergmanInner` with `(n + 1)` times the real part of the Levi form of
`unitBallPotential` on `Metric.ball 0 1`. -/
theorem bergmanInner_eq_leviForm {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u v = ((n : ℝ) + 1) * (TauCeti.leviForm unitBallPotential z u v).re := by
  rw [bergmanInner_def, leviForm_unitBallPotential hz u v]
  simp only [add_re, ← ofReal_inv, re_ofReal_mul]

/-- The Bergman Riemannian tangent norm `‖v‖_{B,z} = √(bergmanInner z v v)`. -/
noncomputable def bergmanNorm (z v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Real.sqrt (bergmanInner z v v)

/-- Unfolding equation for `bergmanNorm`. -/
theorem bergmanNorm_def (z v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm z v = Real.sqrt (bergmanInner z v v) := by rfl

@[simp] theorem bergmanInner_zero (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner 0 u v = ((n : ℝ) + 1) * (inner ℂ u v).re := by simp [bergmanInner_def]

@[simp] theorem bergmanNorm_zero (v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm 0 v = Real.sqrt ((n : ℝ) + 1) * ‖v‖ := by
  rw [bergmanNorm_def, bergmanInner_zero, re_inner_self,
    Real.sqrt_mul (dim_add_one_pos n).le, Real.sqrt_sq (norm_nonneg v)]

/-- Symmetry of the Bergman Riemannian inner product. -/
theorem bergmanInner_symm (z u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u v = bergmanInner z v u := by
  simp only [bergmanInner_def]
  have h1 : (inner ℂ u v).re = (inner ℂ v u).re := by rw [← inner_conj_symm v u, conj_re]
  have h2 : (inner ℂ u z * inner ℂ z v).re = (inner ℂ v z * inner ℂ z u).re := by
    rw [← inner_conj_symm z u, ← inner_conj_symm v z, ← map_mul, conj_re, mul_comm]
  rw [h1, h2]

@[simp] theorem bergmanInner_zero_left (z v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z 0 v = 0 := by simp [bergmanInner_def]

@[simp] theorem bergmanInner_zero_right (z u : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u 0 = 0 := by rw [bergmanInner_symm, bergmanInner_zero_left]

/-- Left additivity of `bergmanInner`. -/
theorem bergmanInner_add_left (z u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (u₁ + u₂) v = bergmanInner z u₁ v + bergmanInner z u₂ v := by
  simp only [bergmanInner_def, inner_add_left, add_re, add_mul]; ring

/-- Right additivity of `bergmanInner`. -/
theorem bergmanInner_add_right (z u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u (v₁ + v₂) = bergmanInner z u v₁ + bergmanInner z u v₂ := by
  rw [bergmanInner_symm, bergmanInner_add_left, bergmanInner_symm z v₁ u, bergmanInner_symm z v₂ u]

/-- Left real-scalar homogeneity of `bergmanInner`. -/
theorem bergmanInner_smul_left (z : EuclideanSpace ℂ (Fin n)) (c : ℝ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (c • u) v = c * bergmanInner z u v := by
  simp only [bergmanInner_def, ← coe_smul c u, inner_smul_left, conj_ofReal, mul_assoc,
    re_ofReal_mul]; ring

/-- Right real-scalar homogeneity of `bergmanInner`. -/
theorem bergmanInner_smul_right (z : EuclideanSpace ℂ (Fin n)) (c : ℝ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u (c • v) = c * bergmanInner z u v := by
  rw [bergmanInner_symm, bergmanInner_smul_left, bergmanInner_symm]

@[simp] theorem bergmanInner_neg_left (z u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (-u) v = -bergmanInner z u v := by
  simpa using bergmanInner_smul_left z (-1 : ℝ) u v

@[simp] theorem bergmanInner_neg_right (z u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u (-v) = -bergmanInner z u v := by
  simpa using bergmanInner_smul_right z (-1 : ℝ) u v

/-- Left subtraction formula for `bergmanInner`. -/
theorem bergmanInner_sub_left (z u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (u₁ - u₂) v = bergmanInner z u₁ v - bergmanInner z u₂ v := by
  rw [sub_eq_add_neg, bergmanInner_add_left, bergmanInner_neg_left, sub_eq_add_neg]

/-- Right subtraction formula for `bergmanInner`. -/
theorem bergmanInner_sub_right (z u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z u (v₁ - v₂) = bergmanInner z u v₁ - bergmanInner z u v₂ := by
  rw [sub_eq_add_neg, bergmanInner_add_right, bergmanInner_neg_right, sub_eq_add_neg]

/-- Diagonal formula for `bergmanInner z v v`. -/
theorem bergmanInner_self_eq (z v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z v v = ((n : ℝ) + 1) *
      ((1 - ‖z‖ ^ 2)⁻¹ * ‖v‖ ^ 2 + ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * ‖inner ℂ z v‖ ^ 2) := by
  have h2 : (inner ℂ v z * inner ℂ z v).re = ‖inner ℂ z v‖ ^ 2 := by
    rw [← inner_conj_symm v z, mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_re]
  rw [bergmanInner_def, re_inner_self, h2]

/-- Nonnegativity of `bergmanInner z v v` for `z ∈ Metric.ball 0 1`. -/
theorem bergmanInner_self_nonneg {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (v : EuclideanSpace ℂ (Fin n)) : 0 ≤ bergmanInner z v v := by
  rw [bergmanInner_self_eq]; have hz1 := one_sub_norm_sq_pos hz; positivity

/-- Strict positivity of `bergmanInner z v v` for `z ∈ Metric.ball 0 1` and `v ≠ 0`. -/
theorem bergmanInner_self_pos {z v : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (hv : v ≠ 0) : 0 < bergmanInner z v v := by
  rw [bergmanInner_self_eq]; have hz1 := one_sub_norm_sq_pos hz
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; positivity

/-- Nonnegativity of `bergmanNorm`. -/
theorem bergmanNorm_nonneg (z v : EuclideanSpace ℂ (Fin n)) : 0 ≤ bergmanNorm z v :=
  Real.sqrt_nonneg _

@[simp] theorem bergmanNorm_zero_right (z : EuclideanSpace ℂ (Fin n)) : bergmanNorm z 0 = 0 := by
  simp [bergmanNorm_def]

@[simp] theorem bergmanNorm_neg (z v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm z (-v) = bergmanNorm z v := by simp [bergmanNorm_def]

/-- Squared Bergman norm identity on `Metric.ball 0 1`. -/
theorem bergmanNorm_sq {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (v : EuclideanSpace ℂ (Fin n)) : bergmanNorm z v ^ 2 = bergmanInner z v v :=
  Real.sq_sqrt (bergmanInner_self_nonneg hz v)

/-- Real-scalar homogeneity of `bergmanNorm`. -/
theorem bergmanNorm_smul (z : EuclideanSpace ℂ (Fin n)) (c : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm z (c • v) = |c| * bergmanNorm z v := by
  rw [bergmanNorm_def, bergmanInner_smul_left, bergmanInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, bergmanNorm_def]

/-- Vanishing characterization of `bergmanNorm` on `Metric.ball 0 1`. -/
theorem bergmanNorm_eq_zero_iff {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (v : EuclideanSpace ℂ (Fin n)) : bergmanNorm z v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  have hsq : bergmanNorm z v ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
  linarith [bergmanInner_self_pos hz hv, bergmanNorm_sq hz v]

/-- Cauchy–Schwarz inequality for the Bergman Riemannian inner product on `Metric.ball 0 1`. -/
theorem abs_bergmanInner_le_bergmanNorm_mul {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (u v : EuclideanSpace ℂ (Fin n)) :
    |bergmanInner z u v| ≤ bergmanNorm z u * bergmanNorm z v := by
  set a := bergmanInner z u u; set b := bergmanInner z u v; set c := bergmanInner z v v
  have ha : 0 ≤ a := bergmanInner_self_nonneg hz u
  have hdisc : b ^ 2 ≤ a * c := by
    by_cases hv : v = 0
    · subst hv; simp [b, c]
    · have hc_pos : 0 < c := bergmanInner_self_pos hz hv
      have hquad : 0 ≤ bergmanInner z (u + (-b / c) • v) (u + (-b / c) • v) :=
        bergmanInner_self_nonneg hz _
      rw [bergmanInner_add_left, bergmanInner_add_right, bergmanInner_add_right,
        bergmanInner_smul_left, bergmanInner_smul_right, bergmanInner_smul_left,
        bergmanInner_smul_right, bergmanInner_symm z v u] at hquad
      have hsimpl : a + (-b / c) * b + ((-b / c) * b + (-b / c) * ((-b / c) * c)) =
          a - b ^ 2 / c := by field_simp [hc_pos.ne']; ring
      exact (div_le_iff₀ hc_pos).mp (by linarith)
  have hsqrt : |b| ≤ Real.sqrt (a * c) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc
  simpa [bergmanNorm_def, Real.sqrt_mul ha] using hsqrt

/-- Unitary invariance of `bergmanInner`. -/
theorem bergmanInner_linearIsometryEquiv
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner (U z) (U u) (U v) = bergmanInner z u v := by
  simp [bergmanInner_def, U.norm_map, U.inner_map_map]

/-- Unitary invariance of `bergmanNorm`. -/
theorem bergmanNorm_linearIsometryEquiv
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm (U z) (U v) = bergmanNorm z v := by
  simp [bergmanNorm_def, bergmanInner_linearIsometryEquiv]

private lemma fderiv_real_unitBallMobius_apply {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (unitBallMobius a) z v = fderiv ℂ (unitBallMobius a) z v := by
  have hd : DifferentiableAt ℂ (unitBallMobius a) z :=
    (contDiffAt_unitBallMobius ha hz (n := 1)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (hd.hasFDerivAt.restrictScalars ℝ).fderiv v

/-- Möbius invariance of the Bergman Riemannian inner product on `Metric.ball 0 1`. -/
theorem bergmanInner_unitBallMobius {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) (u v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner (unitBallMobius a z)
      (fderiv ℝ (unitBallMobius a) z u) (fderiv ℝ (unitBallMobius a) z v) =
      bergmanInner z u v := by
  rw [bergmanInner_eq_leviForm (mapsTo_unitBallMobius ha hz), bergmanInner_eq_leviForm hz,
    fderiv_real_unitBallMobius_apply ha hz u, fderiv_real_unitBallMobius_apply ha hz v,
    leviForm_unitBallPotential_unitBallMobius ha hz u v]

/-- Möbius invariance of the Bergman tangent norm on `Metric.ball 0 1`. -/
theorem bergmanNorm_unitBallMobius {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) (v : EuclideanSpace ℂ (Fin n)) :
    bergmanNorm (unitBallMobius a z) (fderiv ℝ (unitBallMobius a) z v) = bergmanNorm z v := by
  rw [bergmanNorm_def, bergmanNorm_def, bergmanInner_unitBallMobius ha hz v v]

end BergmanMetric

/-! ### Part 2: Riemannian Bergman Gradient -/

section BergmanGradient

/-- The true Riemannian Bergman gradient of `f : EuclideanSpace ℂ (Fin n) → ℝ` at `z`. -/
noncomputable def bergmanGradient (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  ((1 - ‖z‖ ^ 2) / ((n : ℝ) + 1)) • (gradient f z - (inner ℂ z (gradient f z)) • z)

/-- Unfolding equation for `bergmanGradient`. -/
theorem bergmanGradient_def (f : EuclideanSpace ℂ (Fin n) → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    bergmanGradient f z =
      ((1 - ‖z‖ ^ 2) / ((n : ℝ) + 1)) • (gradient f z - (inner ℂ z (gradient f z)) • z) := by rfl

@[simp] theorem bergmanGradient_zero (f : EuclideanSpace ℂ (Fin n) → ℝ) :
    bergmanGradient f 0 = ((n : ℝ) + 1)⁻¹ • gradient f 0 := by simp [bergmanGradient_def]

private lemma bergmanInner_bergmanGradient_eq_inner {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (bergmanGradient f z) v = inner ℝ (gradient f z) v := by
  set g := gradient f z; set c := 1 - ‖z‖ ^ 2
  have hc : c ≠ 0 := (one_sub_norm_sq_pos hz).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := (dim_add_one_pos n).ne'
  rw [bergmanGradient_def, bergmanInner_smul_left, bergmanInner_def]
  have h1 : inner ℂ (g - (inner ℂ z g) • z) v = inner ℂ g v - inner ℂ g z * inner ℂ z v := by
    rw [inner_sub_left, inner_smul_left, inner_conj_symm]
  have h2 : inner ℂ (g - (inner ℂ z g) • z) z = (c : ℂ) * inner ℂ g z := by
    rw [inner_sub_left, inner_smul_left, inner_conj_symm, inner_self_eq_norm_sq_to_K]
    simp only [c, RCLike.ofReal_eq_complex_ofReal, ofReal_sub, ofReal_one, ofReal_pow]; ring
  rw [h1, h2, sub_re, mul_assoc, re_ofReal_mul, real_inner_eq_re_complex_inner]
  change (c / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * (c⁻¹ * ((inner ℂ g v).re -
    (inner ℂ g z * inner ℂ z v).re) + (c ^ 2)⁻¹ * (c * (inner ℂ g z * inner ℂ z v).re))) =
    (inner ℂ g v).re
  field_simp [hc, hn]; ring

/-- Riesz representation property of `bergmanGradient`: its Bergman inner product with any tangent
vector `v` equals the Fréchet directional derivative `fderiv ℝ f z v`. -/
theorem bergmanInner_bergmanGradient {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) (hf : DifferentiableAt ℝ f z)
    (v : EuclideanSpace ℂ (Fin n)) :
    bergmanInner z (bergmanGradient f z) v = fderiv ℝ f z v := by
  rw [bergmanInner_bergmanGradient_eq_inner hz f v, hf.hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply]

/-- Explicit squared Bergman norm of the Bergman gradient on `Metric.ball 0 1`. -/
theorem bergmanNorm_bergmanGradient_sq {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    bergmanNorm z (bergmanGradient f z) ^ 2 =
      ((1 - ‖z‖ ^ 2) / ((n : ℝ) + 1)) * (‖gradient f z‖ ^ 2 - ‖inner ℂ z (gradient f z)‖ ^ 2) := by
  set g := gradient f z
  rw [bergmanNorm_sq hz, bergmanInner_bergmanGradient_eq_inner hz f (bergmanGradient f z),
    bergmanGradient_def, inner_smul_right, real_inner_eq_re_complex_inner, inner_sub_right,
    inner_smul_right, sub_re, re_inner_self]
  have h2 : (inner ℂ z g * inner ℂ g z).re = ‖inner ℂ z g‖ ^ 2 := by
    rw [← inner_conj_symm g z, mul_conj, normSq_eq_norm_sq, ofReal_re]
  rw [h2]

/-- Lower bound comparing the weighted Euclidean gradient norm with the Bergman gradient norm. -/
theorem mul_norm_gradient_le_bergmanNorm_bergmanGradient {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ((1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ ≤
      bergmanNorm z (bergmanGradient f z) := by
  have hz1 := one_sub_norm_sq_pos hz; have hn := dim_add_one_pos n
  have hcs : ‖inner ℂ z (gradient f z)‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖gradient f z‖ ^ 2 := by
    have h := norm_complex_inner_le z (gradient f z)
    nlinarith [norm_nonneg (inner ℂ z (gradient f z)), norm_nonneg z, norm_nonneg (gradient f z)]
  have hsq : (((1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖) ^ 2 ≤
      bergmanNorm z (bergmanGradient f z) ^ 2 := by
    rw [bergmanNorm_bergmanGradient_sq hz, mul_pow, div_pow, Real.sq_sqrt hn.le]
    have hdiff : (1 - ‖z‖ ^ 2) * ‖gradient f z‖ ^ 2 ≤
        ‖gradient f z‖ ^ 2 - ‖inner ℂ z (gradient f z)‖ ^ 2 := by nlinarith
    calc (1 - ‖z‖ ^ 2) ^ 2 / ((n : ℝ) + 1) * ‖gradient f z‖ ^ 2
        = ((1 - ‖z‖ ^ 2) / ((n : ℝ) + 1)) * ((1 - ‖z‖ ^ 2) * ‖gradient f z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (div_pos hz1 hn).le
  have hlhs : 0 ≤ ((1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ := by positivity
  nlinarith [bergmanNorm_nonneg z (bergmanGradient f z)]

/-- Upper bound comparing the Bergman gradient norm with the Euclidean gradient norm. -/
theorem bergmanNorm_bergmanGradient_le_mul_norm_gradient {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    bergmanNorm z (bergmanGradient f z) ≤
      (Real.sqrt (1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ := by
  have hz1 := one_sub_norm_sq_pos hz; have hn := dim_add_one_pos n
  have hsq : bergmanNorm z (bergmanGradient f z) ^ 2 ≤
      ((Real.sqrt (1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖) ^ 2 := by
    rw [bergmanNorm_bergmanGradient_sq hz, mul_pow, div_pow, Real.sq_sqrt hz1.le,
      Real.sq_sqrt hn.le]
    exact mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg ‖inner ℂ z (gradient f z)‖]) (div_pos hz1 hn).le
  have hrhs : 0 ≤ (Real.sqrt (1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ := by
    positivity
  nlinarith [bergmanNorm_nonneg z (bergmanGradient f z)]

/-- Linear boundary-distance corollary of `mul_norm_gradient_le_bergmanNorm_bergmanGradient`. -/
theorem one_sub_norm_mul_norm_gradient_le_bergmanNorm_bergmanGradient
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ((1 - ‖z‖) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ ≤
      bergmanNorm z (bergmanGradient f z) := by
  have hle : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  exact (by gcongr : ((1 - ‖z‖) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖ ≤
    ((1 - ‖z‖ ^ 2) / Real.sqrt ((n : ℝ) + 1)) * ‖gradient f z‖).trans
    (mul_norm_gradient_le_bergmanNorm_bergmanGradient hz)

/-- Factor-of-2 boundary-distance upper bound for the Bergman gradient norm on `Metric.ball 0 1`. -/
theorem bergmanNorm_bergmanGradient_le_sqrt_two_mul_norm_gradient
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    bergmanNorm z (bergmanGradient f z) ≤
      Real.sqrt (2 * (1 - ‖z‖) / ((n : ℝ) + 1)) * ‖gradient f z‖ := by
  have hz1 := one_sub_norm_sq_pos hz; have hn := dim_add_one_pos n
  have h2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by
    rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hstep := bergmanNorm_bergmanGradient_le_mul_norm_gradient (f := f) hz
  rw [← Real.sqrt_div hz1.le] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2 hn.le)) (norm_nonneg _))

private lemma fderiv_unitBallMobius_comp_self {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (unitBallMobius a) (unitBallMobius a z) (fderiv ℝ (unitBallMobius a) z v) = v := by
  have hd1 : DifferentiableAt ℝ (unitBallMobius a) z :=
    ((contDiffAt_unitBallMobius ha hz (n := 1)).differentiableAt one_ne_zero).restrictScalars ℝ
  have hd2 : DifferentiableAt ℝ (unitBallMobius a) (unitBallMobius a z) :=
    ((contDiffAt_unitBallMobius ha (mapsTo_unitBallMobius ha hz) (n := 1)).differentiableAt
      one_ne_zero).restrictScalars ℝ
  have hev : (unitBallMobius a ∘ unitBallMobius a) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun _ hy ↦ unitBallMobius_unitBallMobius ha hy
  have hid : fderiv ℝ (unitBallMobius a ∘ unitBallMobius a) z = ContinuousLinearMap.id ℝ _ := by
    rw [hev.fderiv_eq, fderiv_id]
  simpa using DFunLike.congr_fun ((fderiv_comp z hd2 hd1).symm.trans hid) v

/-- Pushforward equivariance of the Bergman gradient under Rudin's Möbius automorphisms. -/
theorem fderiv_unitBallMobius_bergmanGradient {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) :
    fderiv ℝ (unitBallMobius a) z (bergmanGradient (f ∘ unitBallMobius a) z) =
      bergmanGradient f (unitBallMobius a z) := by
  set Φ := unitBallMobius a; set w := Φ z
  have hw : w ∈ Metric.ball 0 1 := mapsTo_unitBallMobius ha hz
  have hΦz : DifferentiableAt ℝ Φ z :=
    ((contDiffAt_unitBallMobius ha hz (n := 1)).differentiableAt one_ne_zero).restrictScalars ℝ
  have hΦw : DifferentiableAt ℝ Φ w :=
    ((contDiffAt_unitBallMobius ha hw (n := 1)).differentiableAt one_ne_zero).restrictScalars ℝ
  by_cases hf : DifferentiableAt ℝ f w
  · have hcomp_diff : DifferentiableAt ℝ (f ∘ Φ) z := hf.comp z hΦz
    set u₁ := bergmanGradient (f ∘ Φ) z; set u₂ := fderiv ℝ Φ w (bergmanGradient f w)
    have hLu₂ : fderiv ℝ Φ z u₂ = bergmanGradient f w := by
      have h := fderiv_unitBallMobius_comp_self ha hw (bergmanGradient f w)
      rwa [unitBallMobius_unitBallMobius ha hz] at h
    have hinner : ∀ v, bergmanInner z (u₁ - u₂) v = 0 := fun v ↦ by
      rw [bergmanInner_sub_left, bergmanInner_bergmanGradient hz hcomp_diff v,
        fderiv_comp z hf hΦz, ContinuousLinearMap.comp_apply,
        ← bergmanInner_bergmanGradient hw hf (fderiv ℝ Φ z v), ← hLu₂,
        bergmanInner_unitBallMobius ha hz u₂ v, sub_self]
    have hu : u₁ = u₂ := sub_eq_zero.mp (by
      by_contra hne; linarith [bergmanInner_self_pos hz hne, hinner (u₁ - u₂)])
    rw [hu, hLu₂]
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ Φ) z := by
      intro hcomp_diff
      have hev : ((f ∘ Φ) ∘ Φ) =ᶠ[𝓝 w] f := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
        fun _ hy ↦ by simp [Φ, unitBallMobius_unitBallMobius ha hy]
      have hcomp_diff' : DifferentiableAt ℝ (f ∘ Φ) (Φ w) := by
        simpa [Φ, w, unitBallMobius_unitBallMobius ha hz] using hcomp_diff
      exact hf (hev.differentiableAt_iff.mp (hcomp_diff'.comp w hΦw))
    simp [bergmanGradient_def, gradient_eq_zero_of_not_differentiableAt hf,
      gradient_eq_zero_of_not_differentiableAt hnot]

/-- Möbius invariance of the Bergman gradient norm on `Metric.ball 0 1`. -/
theorem bergmanNorm_bergmanGradient_comp_unitBallMobius {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) :
    bergmanNorm z (bergmanGradient (f ∘ unitBallMobius a) z) =
      bergmanNorm (unitBallMobius a z) (bergmanGradient f (unitBallMobius a z)) := by
  rw [← bergmanNorm_unitBallMobius ha hz (bergmanGradient (f ∘ unitBallMobius a) z),
    fderiv_unitBallMobius_bergmanGradient ha hz]

/-- Evaluation of the Bergman gradient norm at `z` in terms of the Euclidean gradient of the
Möbius pullback `f ∘ unitBallMobius z` at the origin. -/
theorem bergmanNorm_bergmanGradient_eq_norm_gradient_comp_unitBallMobius_zero
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    bergmanNorm z (bergmanGradient f z) =
      ‖gradient (f ∘ unitBallMobius z) 0‖ / Real.sqrt ((n : ℝ) + 1) := by
  have hmob := bergmanNorm_bergmanGradient_comp_unitBallMobius (f := f) hz
    (mem_ball_self zero_lt_one)
  rw [unitBallMobius_zero_right] at hmob
  rw [← hmob, bergmanGradient_zero, bergmanNorm_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (dim_add_one_pos n))]
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (dim_add_one_pos n)
  field_simp [hsqrt.ne', (dim_add_one_pos n).ne']
  rw [Real.sq_sqrt (dim_add_one_pos n).le]

end BergmanGradient

/-! ### Part 3: Bergman Curve Length, Distance, and Global Lipschitz Theorem -/

section BergmanDistance

/-- The Bergman Riemannian length of a curve `γ : ℝ → EuclideanSpace ℂ (Fin n)` over `[0, 1]`. -/
noncomputable def bergmanCurveLength (γ : ℝ → EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..1, bergmanNorm (γ t) (deriv γ t)

/-- Unfolding equation for `bergmanCurveLength`. -/
theorem bergmanCurveLength_def (γ : ℝ → EuclideanSpace ℂ (Fin n)) :
    bergmanCurveLength γ = ∫ t in (0 : ℝ)..1, bergmanNorm (γ t) (deriv γ t) := by rfl

/-- Nonnegativity of `bergmanCurveLength`. -/
theorem bergmanCurveLength_nonneg (γ : ℝ → EuclideanSpace ℂ (Fin n)) :
    0 ≤ bergmanCurveLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ bergmanNorm_nonneg (γ t) (deriv γ t)

/-- The Bergman (hyperbolic) Riemannian distance on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`
defined as the infimum of Bergman lengths of `C¹` curves connecting `z` and `w` inside the ball. -/
noncomputable def bergmanDist (z w : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
    ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
    γ 0 = z ∧ γ 1 = w ∧ L = bergmanCurveLength γ}

/-- Unfolding equation for `bergmanDist`. -/
theorem bergmanDist_def (z w : EuclideanSpace ℂ (Fin n)) :
    bergmanDist z w = sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
      ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
      γ 0 = z ∧ γ 1 = w ∧ L = bergmanCurveLength γ} := by rfl

private lemma ae_mem_Ioo_of_mem_uIoc :
    ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma derivWithin_Icc_eq_deriv {γ : ℝ → EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : derivWithin γ (Set.Icc 0 1) t = deriv γ t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

private lemma continuousOn_bergmanNorm_comp {γ v : ℝ → EuclideanSpace ℂ (Fin n)}
    (hγ : ContinuousOn γ (Set.Icc 0 1)) (hv : ContinuousOn v (Set.Icc 0 1))
    (hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1)) :
    ContinuousOn (fun t ↦ bergmanNorm (γ t) (v t)) (Set.Icc 0 1) := by
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ‖γ t‖ ^ 2 ≠ 0 :=
    fun _ ht ↦ (one_sub_norm_sq_pos (hmaps ht)).ne'
  have hsub : ContinuousOn (fun t ↦ 1 - ‖γ t‖ ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.sub (hγ.norm.pow 2)
  have hre1 := Complex.continuous_re.comp_continuousOn (hv.inner hv)
  have hre2 := Complex.continuous_re.comp_continuousOn ((hv.inner hγ).mul (hγ.inner hv))
  have hbi : ContinuousOn (fun t ↦ bergmanInner (γ t) (v t) (v t)) (Set.Icc 0 1) := by
    simp only [bergmanInner_def]
    exact continuousOn_const.mul (((hsub.inv₀ hden).mul hre1).add
      (((hsub.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hden t ht)).mul hre2))
  exact Real.continuous_sqrt.comp_continuousOn hbi

private lemma contDiffOn_unitBallMobius_real {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) : ContDiffOn ℝ 1 (unitBallMobius a) (Metric.ball 0 1) :=
  fun _ hz ↦ ((contDiffAt_unitBallMobius ha hz (n := 1)).restrict_scalars ℝ).contDiffWithinAt

/-- Möbius invariance of `bergmanCurveLength` for `C¹` curves inside `Metric.ball 0 1`. -/
theorem bergmanCurveLength_unitBallMobius {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {γ : ℝ → EuclideanSpace ℂ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1)) :
    bergmanCurveLength (unitBallMobius a ∘ γ) = bergmanCurveLength γ := by
  rw [bergmanCurveLength_def, bergmanCurveLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
  have htIoo := ht hmem
  have hγt : DifferentiableAt ℝ γ t :=
    (hγ.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)).differentiableAt one_ne_zero
  have hΦt : DifferentiableAt ℝ (unitBallMobius a) (γ t) :=
    ((contDiffAt_unitBallMobius ha (hmaps (Set.Ioo_subset_Icc_self htIoo))
      (n := 1)).differentiableAt one_ne_zero).restrictScalars ℝ
  rw [Function.comp_apply, (hΦt.hasFDerivAt.comp_hasDerivAt t hγt.hasDerivAt).deriv,
    bergmanNorm_unitBallMobius ha (hmaps (Set.Ioo_subset_Icc_self htIoo))]

/-- Unitary invariance of `bergmanCurveLength` for `C¹` curves. -/
theorem bergmanCurveLength_linearIsometryEquiv
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {γ : ℝ → EuclideanSpace ℂ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    bergmanCurveLength (U ∘ γ) = bergmanCurveLength γ := by
  rw [bergmanCurveLength_def, bergmanCurveLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
  have htIoo := ht hmem
  have hγt : DifferentiableAt ℝ γ t :=
    (hγ.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)).differentiableAt one_ne_zero
  have hU := (U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (x := γ t)
  have hderiv : deriv (U ∘ γ) t = U (deriv γ t) := by
    simpa using (hU.comp_hasDerivAt t hγt.hasDerivAt).deriv
  rw [Function.comp_apply, hderiv, bergmanNorm_linearIsometryEquiv]

private lemma bddBelow_bergmanCurveLengths (z w : EuclideanSpace ℂ (Fin n)) :
    BddBelow {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
      ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
      γ 0 = z ∧ γ 1 = w ∧ L = bergmanCurveLength γ} :=
  ⟨0, fun _ ⟨γ, _, _, _, _, hL⟩ ↦ hL ▸ bergmanCurveLength_nonneg γ⟩

private lemma nonempty_bergmanCurveLengths {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
      ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
      γ 0 = z ∧ γ 1 = w ∧ L = bergmanCurveLength γ}.Nonempty := by
  let γ : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ (1 - t) • z + t • w
  refine ⟨bergmanCurveLength γ, γ, (((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)).contDiffOn, fun t ht ↦
      convex_ball (0 : EuclideanSpace ℂ (Fin n)) 1 hz hw (sub_nonneg.mpr ht.2) ht.1 (by ring),
    by simp [γ], by simp [γ], rfl⟩

/-- Nonnegativity of `bergmanDist`. -/
theorem bergmanDist_nonneg (z w : EuclideanSpace ℂ (Fin n)) : 0 ≤ bergmanDist z w := by
  rw [bergmanDist_def]
  exact Real.sInf_nonneg fun _ ⟨γ, _, _, _, _, hL⟩ ↦ hL ▸ bergmanCurveLength_nonneg γ

/-- Symmetry of `bergmanDist`. -/
theorem bergmanDist_symm (z w : EuclideanSpace ℂ (Fin n)) : bergmanDist z w = bergmanDist w z := by
  have hrev (a b : EuclideanSpace ℂ (Fin n)) :
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = a ∧ γ 1 = b ∧ L = bergmanCurveLength γ} ⊆
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = b ∧ γ 1 = a ∧ L = bergmanCurveLength γ} := by
    rintro L ⟨γ, hγ, hmaps, h0, h1, rfl⟩
    let σ : ℝ → ℝ := fun t ↦ 1 - t
    have hσ_maps : Set.MapsTo σ (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨γ ∘ σ, hγ.comp (contDiff_const.sub contDiff_id).contDiffOn hσ_maps,
      hmaps.comp hσ_maps, by simp [σ, h1], by simp [σ, h0], ?_⟩
    rw [bergmanCurveLength_def, bergmanCurveLength_def]
    have hcongr : ∫ t in (0 : ℝ)..1, bergmanNorm ((γ ∘ σ) t) (deriv (γ ∘ σ) t) =
        ∫ t in (0 : ℝ)..1, bergmanNorm (γ (1 - t)) (deriv γ (1 - t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
      have htIoo := ht hmem
      have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [htIoo.2], by linarith [htIoo.1]⟩
      have hγt : DifferentiableAt ℝ γ (σ t) :=
        (hγ.contDiffAt (Icc_mem_nhds h1t.1 h1t.2)).differentiableAt one_ne_zero
      have hσd : HasDerivAt σ (-1 : ℝ) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hderiv : deriv (γ ∘ σ) t = -(deriv γ (1 - t)) := by
        simpa [σ] using (hγt.hasFDerivAt.comp_hasDerivAt t hσd).deriv
      rw [Function.comp_apply, hderiv, bergmanNorm_neg]
    rw [hcongr]
    simpa using (intervalIntegral.integral_comp_sub_left
      (fun s ↦ bergmanNorm (γ s) (deriv γ s)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)).symm
  rw [bergmanDist_def, bergmanDist_def, Set.Subset.antisymm (hrev z w) (hrev w z)]

/-- Unitary invariance of `bergmanDist`. -/
theorem bergmanDist_linearIsometryEquiv
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z w : EuclideanSpace ℂ (Fin n)) : bergmanDist (U z) (U w) = bergmanDist z w := by
  have hsub (V : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
      (a b : EuclideanSpace ℂ (Fin n)) :
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = a ∧ γ 1 = b ∧ L = bergmanCurveLength γ} ⊆
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = V a ∧ γ 1 = V b ∧ L = bergmanCurveLength γ} := by
    rintro L ⟨γ, hγ, hmaps, h0, h1, rfl⟩
    have hV_cd := (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff (n := 1)
    have hV_maps : Set.MapsTo (fun x ↦ V x) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun _ hx ↦ by simpa [mem_ball_zero_iff, V.norm_map] using hx
    exact ⟨V ∘ γ, hV_cd.comp_contDiffOn hγ, hV_maps.comp hmaps, by simp [h0], by simp [h1],
      (bergmanCurveLength_linearIsometryEquiv V hγ).symm⟩
  rw [bergmanDist_def, bergmanDist_def,
    Set.Subset.antisymm (by simpa using hsub U.symm (U z) (U w)) (hsub U z w)]

/-- Möbius invariance of `bergmanDist` on `Metric.ball 0 1`. -/
theorem bergmanDist_unitBallMobius {a z w : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    bergmanDist (unitBallMobius a z) (unitBallMobius a w) = bergmanDist z w := by
  have hsub (x y : EuclideanSpace ℂ (Fin n)) :
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = x ∧ γ 1 = y ∧ L = bergmanCurveLength γ} ⊆
      {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) ∧
        γ 0 = unitBallMobius a x ∧ γ 1 = unitBallMobius a y ∧ L = bergmanCurveLength γ} := by
    rintro L ⟨γ, hγ, hmaps, h0, h1, rfl⟩
    exact ⟨unitBallMobius a ∘ γ, (contDiffOn_unitBallMobius_real ha).comp hγ hmaps,
      (mapsTo_unitBallMobius ha).comp hmaps, by simp [h0], by simp [h1],
      (bergmanCurveLength_unitBallMobius ha hγ hmaps).symm⟩
  have hback := hsub (unitBallMobius a z) (unitBallMobius a w)
  rw [unitBallMobius_unitBallMobius ha hz, unitBallMobius_unitBallMobius ha hw] at hback
  rw [bergmanDist_def, bergmanDist_def, Set.Subset.antisymm hback (hsub z w)]

private lemma abs_sub_le_mul_bergmanCurveLength {f : EuclideanSpace ℂ (Fin n) → ℝ} {L : ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 1))
    (hgrad : ∀ x ∈ Metric.ball 0 1, bergmanNorm x (bergmanGradient f x) ≤ L)
    {γ : ℝ → EuclideanSpace ℂ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1)) :
    |f (γ 1) - f (γ 0)| ≤ L * bergmanCurveLength γ := by
  let v : ℝ → EuclideanSpace ℂ (Fin n) := derivWithin γ (Set.Icc 0 1)
  have hv_cont := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hf_fd : ContinuousOn (fderiv ℝ f) (Metric.ball 0 1) :=
    (hf.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      fun _ hx ↦ (fderivWithin_of_isOpen isOpen_ball hx).symm
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) (v t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (hf_fd.comp hγ.continuousOn hmaps).clm_apply hv_cont
  have hcomp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (f ∘ γ) (g t) t := fun t ht ↦ by
    have hγt := (hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have hft := (hf.contDiffAt (isOpen_ball.mem_nhds (hmaps (Set.Ioo_subset_Icc_self
      ht)))).differentiableAt one_ne_zero
    simpa [g, v, derivWithin_Icc_eq_deriv ht] using hft.hasFDerivAt.comp_hasDerivAt t hγt.hasDerivAt
  have hftc : ∫ t in (0 : ℝ)..1, g t = f (γ 1) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hf.continuousOn.comp hγ.continuousOn hmaps) hcomp_deriv
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)
  let b : ℝ → ℝ := fun t ↦ L * bergmanNorm (γ t) (v t)
  have hb_cont : ContinuousOn b (Set.Icc 0 1) :=
    continuousOn_const.mul (continuousOn_bergmanNorm_comp hγ.continuousOn hv_cont hmaps)
  have hbound : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 → ‖g t‖ ≤ b t := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    have htIoo := ht (by rwa [Set.uIoc_of_le zero_le_one])
    have hx := hmaps (Set.Ioo_subset_Icc_self htIoo)
    have hft := (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
    rw [Real.norm_eq_abs, show g t = bergmanInner (γ t) (bergmanGradient f (γ t)) (v t) from
      (bergmanInner_bergmanGradient hx hft _).symm]
    exact (abs_bergmanInner_le_bergmanNorm_mul hx _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad (γ t) hx) (bergmanNorm_nonneg _ _))
  have hint_le : |f (γ 1) - f (γ 0)| ≤ ∫ t in (0 : ℝ)..1, b t := by
    rw [← hftc, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
      (hb_cont.intervalIntegrable_of_Icc zero_le_one)
  have hb_eq : ∫ t in (0 : ℝ)..1, b t = L * bergmanCurveLength γ := by
    rw [bergmanCurveLength_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht hmem
    simp [b, v, derivWithin_Icc_eq_deriv (ht hmem)]
  exact hint_le.trans_eq hb_eq

/-- **Global Bergman–Lipschitz Theorem**: a `C¹` real-valued function on `Metric.ball 0 1` whose
Bergman gradient norm is uniformly bounded by `L ≥ 0` is `L`-Lipschitz with respect to
`bergmanDist`. -/
theorem abs_sub_le_mul_bergmanDist {f : EuclideanSpace ℂ (Fin n) → ℝ} {L : ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 1)) (hL : 0 ≤ L)
    (hgrad : ∀ x ∈ Metric.ball 0 1, bergmanNorm x (bergmanGradient f x) ≤ L)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    |f z - f w| ≤ L * bergmanDist z w := by
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨_, γ, hγ, hmaps, h0, h1, _⟩ := nonempty_bergmanCurveLengths hz hw
    have h := abs_sub_le_mul_bergmanCurveLength hf hgrad hγ hmaps
    rw [h0, h1, zero_mul, abs_sub_comm] at h; simpa using h
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rw [← div_le_iff₀' hL_pos, bergmanDist_def]
    refine le_csInf (nonempty_bergmanCurveLengths hz hw) ?_
    rintro M ⟨γ, hγ, hmaps, h0, h1, rfl⟩
    rw [div_le_iff₀' hL_pos]
    have h := abs_sub_le_mul_bergmanCurveLength hf hgrad hγ hmaps
    rwa [h0, h1, abs_sub_comm] at h

private lemma hasDerivAt_artanh_scaled {r t : ℝ} (h1 : 0 < 1 + t * r) (h2 : 0 < 1 - t * r) :
    HasDerivAt (fun s ↦ Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + s * r) / (1 - s * r)) / 2))
      (Real.sqrt ((n : ℝ) + 1) * (r / (1 - (t * r) ^ 2))) t := by
  have hd1 : HasDerivAt (fun s ↦ 1 + s * r) r t := by
    simpa using ((hasDerivAt_id t).mul_const r).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun s ↦ 1 - s * r) (-r) t := by
    simpa using ((hasDerivAt_id t).mul_const r).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun s ↦ (1 + s * r) / (1 - s * r))
      ((r * (1 - t * r) - (1 + t * r) * (-r)) / (1 - t * r) ^ 2) t := hd1.div hd2 h2.ne'
  have hlog : HasDerivAt (fun s ↦ Real.log ((1 + s * r) / (1 - s * r)))
      (((r * (1 - t * r) - (1 + t * r) * (-r)) / (1 - t * r) ^ 2) /
        ((1 + t * r) / (1 - t * r))) t := hq.log (div_pos h1 h2).ne'
  have hF' : HasDerivAt (fun s ↦ Real.sqrt ((n : ℝ) + 1) *
      (Real.log ((1 + s * r) / (1 - s * r)) / 2))
      (Real.sqrt ((n : ℝ) + 1) * ((((r * (1 - t * r) - (1 + t * r) * (-r)) / (1 - t * r) ^ 2) /
        ((1 + t * r) / (1 - t * r))) / 2)) t :=
    (hlog.div_const 2).const_mul (Real.sqrt ((n : ℝ) + 1))
  have hden : 1 - (t * r) ^ 2 ≠ 0 := by nlinarith
  have heq : Real.sqrt ((n : ℝ) + 1) * ((((r * (1 - t * r) - (1 + t * r) * (-r)) /
      (1 - t * r) ^ 2) / ((1 + t * r) / (1 - t * r))) / 2) =
      Real.sqrt ((n : ℝ) + 1) * (r / (1 - (t * r) ^ 2)) := by
    field_simp [h1.ne', h2.ne', hden]; ring
  rwa [heq] at hF'

private lemma bergmanDist_zero_le {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ Metric.ball 0 1) :
    bergmanDist 0 y ≤
      Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2) := by
  let γ : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ t • y
  have hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := (contDiff_id.smul contDiff_const).contDiffOn
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 1) := fun t ht ↦ by
    rw [mem_ball_zero_iff] at hy ⊢; rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg y, ht.2]
  have hle : bergmanDist 0 y ≤ bergmanCurveLength γ :=
    csInf_le (bddBelow_bergmanCurveLengths 0 y) ⟨γ, hγ, hmaps, by simp [γ], by simp [γ], rfl⟩
  set r := ‖y‖; have hr_nn : 0 ≤ r := norm_nonneg y; have hr_lt : r < 1 := mem_ball_zero_iff.mp hy
  have hnorm_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bergmanNorm (γ t) (deriv γ t) = Real.sqrt ((n : ℝ) + 1) * (r / (1 - (t * r) ^ 2)) := by
    intro t ht
    have htr_lt : t * r < 1 := by nlinarith [ht.1, ht.2]
    have hden : 0 < 1 - (t * r) ^ 2 := by nlinarith [mul_nonneg ht.1 hr_nn]
    have hd : deriv γ t = y := by simpa using ((hasDerivAt_id t).smul_const y).deriv
    rw [hd, bergmanNorm_def, bergmanInner_self_eq]
    have hny : ‖γ t‖ ^ 2 = (t * r) ^ 2 := by simp [γ, r, norm_smul, Real.norm_of_nonneg ht.1]
    have hinn : ‖inner ℂ (γ t) y‖ ^ 2 = t ^ 2 * r ^ 4 := by
      simp only [γ, ← coe_smul t y, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_real, Real.norm_of_nonneg ht.1,
        norm_pow, Real.norm_of_nonneg hr_nn, mul_pow, r]; ring
    rw [hny, hinn]
    have halg : (1 - (t * r) ^ 2)⁻¹ * r ^ 2 + ((1 - (t * r) ^ 2) ^ 2)⁻¹ * (t ^ 2 * r ^ 4) =
        (r / (1 - (t * r) ^ 2)) ^ 2 := by field_simp [hden.ne']; ring
    rw [halg, Real.sqrt_mul (dim_add_one_pos n).le, Real.sqrt_sq (div_nonneg hr_nn hden.le)]
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + s * r) / (1 - s * r)) / 2))
        (Real.sqrt ((n : ℝ) + 1) * (r / (1 - (t * r) ^ 2))) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_artanh_scaled (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2])
  have hcont_rhs : ContinuousOn (fun t ↦ Real.sqrt ((n : ℝ) + 1) * (r / (1 - (t * r) ^ 2)))
      (Set.Icc 0 1) := continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.sub ((continuousOn_id.mul continuousOn_const).pow 2)) fun t ht ↦ by
      have : t * r < 1 := by nlinarith [ht.1, ht.2]
      nlinarith [mul_nonneg ht.1 hr_nn])
  have hlen : bergmanCurveLength γ =
      Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + r) / (1 - r)) / 2) := by
    rw [bergmanCurveLength_def, intervalIntegral.integral_congr fun t ht ↦
      hnorm_eq t (by rwa [Set.uIcc_of_le zero_le_one] at ht),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hcont_rhs.intervalIntegrable_of_Icc zero_le_one)]
    simp
  exact hle.trans_eq hlen

private lemma le_bergmanDist_zero {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ Metric.ball 0 1) :
    Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2) ≤ bergmanDist 0 y := by
  by_cases hy0 : y = 0
  · subst hy0; simpa using bergmanDist_nonneg (0 : EuclideanSpace ℂ (Fin n)) 0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let e : EuclideanSpace ℂ (Fin n) := (‖y‖⁻¹ : ℝ) • y
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  let hs_lin : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n)) e
  let s : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ hs_lin x
  have hs_re : ∀ x, s x = (inner ℂ e x).re := fun x ↦ by
    simp [s, hs_lin, InnerProductSpace.toDual_apply_apply, real_inner_eq_re_complex_inner]
  have hs_abs : ∀ x ∈ Metric.ball 0 1, |s x| < 1 := fun x hx ↦ by
    rw [hs_re]
    have h2 : ‖inner ℂ e x‖ ≤ ‖x‖ := by simpa [he_norm] using norm_complex_inner_le e x
    exact ((Complex.abs_re_le_norm _).trans h2).trans_lt (mem_ball_zero_iff.mp hx)
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + t) / (1 - t)) / 2)
  let H : EuclideanSpace ℂ (Fin n) → ℝ := φ ∘ s
  have hs_cd : ContDiff ℝ 1 s := hs_lin.contDiff
  have hH_cd : ContDiffOn ℝ 1 H (Metric.ball 0 1) := fun x hx ↦ by
    have h1 : 0 < 1 + s x := by linarith [(abs_lt.mp (hs_abs x hx)).1]
    have h2 : 0 < 1 - s x := by linarith [(abs_lt.mp (hs_abs x hx)).2]
    have hq : ContDiffAt ℝ 1 (fun u ↦ (1 + s u) / (1 - s u)) x :=
      (contDiffAt_const.add hs_cd.contDiffAt).div (contDiffAt_const.sub hs_cd.contDiffAt) h2.ne'
    have hlog : ContDiffAt ℝ 1 (fun u ↦ Real.log ((1 + s u) / (1 - s u))) x :=
      hq.log (div_pos h1 h2).ne'
    exact (contDiffAt_const.mul (hlog.div_const 2)).contDiffWithinAt
  have hgrad_H : ∀ x ∈ Metric.ball 0 1,
      gradient H x = (Real.sqrt ((n : ℝ) + 1) / (1 - s x ^ 2)) • e := fun x hx ↦ by
    have h1 : 0 < 1 + s x := by linarith [(abs_lt.mp (hs_abs x hx)).1]
    have h2 : 0 < 1 - s x := by linarith [(abs_lt.mp (hs_abs x hx)).2]
    have hφ_d : HasDerivAt φ (Real.sqrt ((n : ℝ) + 1) / (1 - s x ^ 2)) (s x) := by
      simpa [φ, div_eq_mul_inv] using
        hasDerivAt_artanh_scaled (n := n) (r := 1) (t := s x) (by simpa using h1)
          (by simpa using h2)
    have hH_fd : HasFDerivAt H ((Real.sqrt ((n : ℝ) + 1) / (1 - s x ^ 2)) • hs_lin) x :=
      hφ_d.comp_hasFDerivAt x hs_lin.hasFDerivAt
    have hfd_eq : fderiv ℝ H x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n))
          ((Real.sqrt ((n : ℝ) + 1) / (1 - s x ^ 2)) • e) := by
      rw [hH_fd.fderiv, map_smul]
    rw [gradient, hfd_eq, LinearIsometryEquiv.symm_apply_apply]
  have hH_bound : ∀ x ∈ Metric.ball 0 1, bergmanNorm x (bergmanGradient H x) ≤ 1 := fun x hx ↦ by
    have hz1 := one_sub_norm_sq_pos hx; have hn := dim_add_one_pos n
    have hs1 : 0 < 1 - s x ^ 2 := by nlinarith [abs_lt.mp (hs_abs x hx)]
    have hsq : bergmanNorm x (bergmanGradient H x) ^ 2 ≤ 1 ^ 2 := by
      rw [bergmanNorm_bergmanGradient_sq hx, hgrad_H x hx, norm_smul, Real.norm_of_nonneg
        (div_nonneg (Real.sqrt_nonneg _) hs1.le), he_norm, mul_one, ← coe_smul _ e,
        inner_smul_right, norm_mul, norm_real, Real.norm_of_nonneg
        (div_nonneg (Real.sqrt_nonneg _) hs1.le), mul_pow, div_pow, Real.sq_sqrt hn.le]
      have hre : s x ^ 2 ≤ ‖inner ℂ e x‖ ^ 2 := by
        rw [hs_re, ← sq_abs]
        have h := Complex.abs_re_le_norm (inner ℂ e x)
        nlinarith [abs_nonneg (inner ℂ e x).re, norm_nonneg (inner ℂ e x)]
      have hcs : ‖inner ℂ e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have := norm_complex_inner_le e x; rw [he_norm, one_mul] at this
        nlinarith [norm_nonneg (inner ℂ e x), norm_nonneg x]
      have hprod : (1 - ‖x‖ ^ 2) * (1 - ‖inner ℂ x e‖ ^ 2) ≤ (1 - s x ^ 2) ^ 2 := by
        rw [norm_inner_symm]; nlinarith
      have hrew : (1 - ‖x‖ ^ 2) / ((n : ℝ) + 1) *
          (((n : ℝ) + 1) / (1 - s x ^ 2) ^ 2 -
            ((n : ℝ) + 1) / (1 - s x ^ 2) ^ 2 * ‖inner ℂ x e‖ ^ 2) =
          (1 - ‖x‖ ^ 2) * (1 - ‖inner ℂ x e‖ ^ 2) / (1 - s x ^ 2) ^ 2 := by
        field_simp [hn.ne', hs1.ne']
      rw [hrew, one_pow, div_le_one (sq_pos_of_pos hs1)]; exact hprod
    nlinarith [bergmanNorm_nonneg x (bergmanGradient H x)]
  have hlip := abs_sub_le_mul_bergmanDist hH_cd zero_le_one hH_bound (mem_ball_self zero_lt_one) hy
  have hHy : H y = Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2) := by
    have hsy : s y = ‖y‖ := by
      rw [hs_re]
      simp only [e, ← coe_smul _ y, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ← ofReal_mul, ofReal_re]
      field_simp [hy_pos.ne']
    simp [H, φ, hsy]
  have hHy_nn : 0 ≤ H y := by
    rw [hHy]
    have h1 : 1 ≤ (1 + ‖y‖) / (1 - ‖y‖) :=
      (one_le_div (by linarith [mem_ball_zero_iff.mp hy])).mpr (by linarith [norm_nonneg y])
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.log_nonneg h1) zero_le_two)
  rw [show H 0 = 0 by simp [H, φ, s], zero_sub, abs_neg, abs_of_nonneg hHy_nn, one_mul, hHy] at hlip
  exact hlip

/-- Closed-form evaluation of the Bergman distance from the origin on `Metric.ball 0 1`. -/
theorem bergmanDist_zero_left {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball 0 1) :
    bergmanDist 0 w = Real.sqrt ((n : ℝ) + 1) * (Real.log ((1 + ‖w‖) / (1 - ‖w‖)) / 2) :=
  le_antisymm (bergmanDist_zero_le hw) (le_bergmanDist_zero hw)

/-- Closed-form evaluation of the Bergman distance on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`
in terms of Rudin's Möbius automorphism `unitBallMobius`. -/
theorem bergmanDist_eq {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    bergmanDist z w =
      Real.sqrt ((n : ℝ) + 1) *
        (Real.log ((1 + ‖unitBallMobius z w‖) / (1 - ‖unitBallMobius z w‖)) / 2) := by
  have h := bergmanDist_unitBallMobius hz hz hw
  rw [unitBallMobius_self] at h
  rw [← h, bergmanDist_zero_left (mapsTo_unitBallMobius hz hw)]

/-- Vanishing of `bergmanDist z z` on `Metric.ball 0 1`. -/
theorem bergmanDist_self {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    bergmanDist z z = 0 := by rw [bergmanDist_eq hz hz]; simp

/-- Definiteness of `bergmanDist` on `Metric.ball 0 1`. -/
theorem bergmanDist_eq_zero_iff {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    bergmanDist z w = 0 ↔ z = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bergmanDist_self hz⟩
  rw [bergmanDist_eq hz hw] at h
  have hsqrt : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (dim_add_one_pos n)).ne'
  have hlog : Real.log ((1 + ‖unitBallMobius z w‖) / (1 - ‖unitBallMobius z w‖)) = 0 := by
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 hsqrt
    · linarith
  set r := ‖unitBallMobius z w‖
  have hr_lt : r < 1 := mem_ball_zero_iff.mp (mapsTo_unitBallMobius hz hw)
  have h1 : 0 < 1 + r := by linarith [norm_nonneg (unitBallMobius z w)]
  have h2 : 0 < 1 - r := by linarith
  have hq : (1 + r) / (1 - r) = 1 := by
    have := Real.exp_log (div_pos h1 h2); rw [hlog, Real.exp_zero] at this; exact this.symm
  have hr0 : r = 0 := by rw [div_eq_one_iff_eq h2.ne'] at hq; linarith
  have hinv := unitBallMobius_unitBallMobius hz hw
  rw [norm_eq_zero.mp hr0, unitBallMobius_zero_right] at hinv; exact hinv

/-- Strict positivity of `bergmanDist z w` for distinct points in `Metric.ball 0 1`. -/
theorem bergmanDist_pos {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) (hne : z ≠ w) :
    0 < bergmanDist z w :=
  lt_of_le_of_ne (bergmanDist_nonneg z w) (Ne.symm ((bergmanDist_eq_zero_iff hz hw).not.mpr hne))

/-- Nontriviality witness on `EuclideanSpace ℂ (Fin 2)`: there exist distinct points in the unit
ball with strictly positive Bergman distance and a smooth function with strictly positive Bergman
gradient norm at the origin. -/
theorem exists_bergmanDist_pos_and_bergmanGradient_ne_zero :
    ∃ z w : EuclideanSpace ℂ (Fin 2), z ∈ Metric.ball 0 1 ∧ w ∈ Metric.ball 0 1 ∧
      0 < bergmanDist z w ∧
      ∃ f : EuclideanSpace ℂ (Fin 2) → ℝ, bergmanGradient f 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let w : EuclideanSpace ℂ (Fin 2) := (2⁻¹ : ℝ) • e₀
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw_mem : w ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), he0_norm]
    norm_num
  have hw_ne : (0 : EuclideanSpace ℂ (Fin 2)) ≠ w := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    simp [w, e₀] at h0
  let f : EuclideanSpace ℂ (Fin 2) → ℝ := InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin 2)) e₀
  have hgrad_f : gradient f 0 = e₀ := by
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin 2)) e₀) 0 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin 2)) e₀).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  refine ⟨0, w, mem_ball_self zero_lt_one, hw_mem,
    bergmanDist_pos (mem_ball_self zero_lt_one) hw_mem hw_ne, f, ?_⟩
  rw [bergmanGradient_zero, hgrad_f]
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [e₀] at h0
  norm_num at h0

end BergmanDistance

end PaperLib.Complex
