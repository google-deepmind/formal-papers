module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.VertexAngle
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.CycleOrder
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Elliptic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Regular Hyperbolic `4g`-gon and Commutator Side Pairing

Constructs the Beltrami–Klein model of `ℍ`, the regular hyperbolic `4g`-gon of genus `g ≥ 2`
with interior angles `π / (2g)`, and its commutator side pairing:
1. Beltrami–Klein transition `poincareToKlein`, Cayley homeomorphism `cayleyBallHomeomorph`,
   Beltrami–Klein homeomorphism `kleinHomeomorph`, and geodesic straightness
   `kleinHomeomorph_image_geodesicSegment`.
2. Regular hyperbolic `4g`-gon `hyperbolicCommPolygon g hg` with interior angles `π / (2g)` and
   Beltrami–Klein image `(hyperbolicCommKleinRadius g) • regularPolygon (4 * g)`.
3. Commutator side pairing `hyperbolicCommPairing g hg` with a single vertex cycle of angle sum
   `2π` and trivial cycle transformation `cycleMap j = 1`.
-/

public section

noncomputable section

open Complex Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Metric MulAction Real Set
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Beltrami–Klein model -/

section BeltramiKlein

private theorem re_mul_exp_ofReal_mul_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem im_mul_exp_ofReal_mul_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem poincareToKlein_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(2 / (1 + ‖w‖ ^ 2)) • w‖ < 1 := by
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one hden]
  nlinarith [sq_nonneg (1 - ‖w‖)]

private theorem kleinToPoincare_norm_lt_one {k : ℂ} (hk : ‖k‖ < 1) :
    ‖(1 / (1 + Real.sqrt (1 - ‖k‖ ^ 2))) • k‖ < 1 := by
  have hpos : 0 < 1 + Real.sqrt (1 - ‖k‖ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - ‖k‖ ^ 2)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div, div_lt_one hpos]
  linarith [Real.sqrt_nonneg (1 - ‖k‖ ^ 2)]

/-- Beltrami–Klein transition homeomorphism `w ↦ (2 / (1 + ‖w‖^2)) • w` on the open unit disc. -/
def poincareToKlein : Metric.ball (0 : ℂ) 1 ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun w := ⟨(2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ),
    mem_ball_zero_iff.mpr (poincareToKlein_norm_lt_one (mem_ball_zero_iff.mp w.property))⟩
  invFun k := ⟨(1 / (1 + Real.sqrt (1 - ‖(k : ℂ)‖ ^ 2))) • (k : ℂ),
    mem_ball_zero_iff.mpr (kleinToPoincare_norm_lt_one (mem_ball_zero_iff.mp k.property))⟩
  left_inv w := Subtype.ext <| by
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
    have hden : 0 < 1 + ‖(w : ℂ)‖ ^ 2 := by positivity
    have hsub : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    have hnorm : ‖(2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ)‖ =
        2 * ‖(w : ℂ)‖ / (1 + ‖(w : ℂ)‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    have hsqrt : Real.sqrt (1 - ‖(2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ)‖ ^ 2) =
        (1 - ‖(w : ℂ)‖ ^ 2) / (1 + ‖(w : ℂ)‖ ^ 2) := by
      rw [hnorm, show 1 - (2 * ‖(w : ℂ)‖ / (1 + ‖(w : ℂ)‖ ^ 2)) ^ 2 =
        ((1 - ‖(w : ℂ)‖ ^ 2) / (1 + ‖(w : ℂ)‖ ^ 2)) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    change (1 / (1 + Real.sqrt (1 - ‖(2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ)‖ ^ 2))) •
      ((2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ)) = (w : ℂ)
    rw [hsqrt, smul_smul]
    have hne : 1 + (1 - ‖(w : ℂ)‖ ^ 2) / (1 + ‖(w : ℂ)‖ ^ 2) ≠ 0 := by positivity
    rw [show (1 / (1 + (1 - ‖(w : ℂ)‖ ^ 2) / (1 + ‖(w : ℂ)‖ ^ 2))) *
      (2 / (1 + ‖(w : ℂ)‖ ^ 2)) = 1 by field_simp; ring, one_smul]
  right_inv k := Subtype.ext <| by
    have hk : ‖(k : ℂ)‖ < 1 := mem_ball_zero_iff.mp k.property
    have hsub : 0 < 1 - ‖(k : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (k : ℂ)]
    set u := Real.sqrt (1 - ‖(k : ℂ)‖ ^ 2)
    have hu : 0 < u := Real.sqrt_pos.mpr hsub
    have hu2 : u ^ 2 = 1 - ‖(k : ℂ)‖ ^ 2 := Real.sq_sqrt hsub.le
    have h1u : 0 < 1 + u := by linarith
    have hnorm : ‖(1 / (1 + u)) • (k : ℂ)‖ = ‖(k : ℂ)‖ / (1 + u) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    change (2 / (1 + ‖(1 / (1 + u)) • (k : ℂ)‖ ^ 2)) • ((1 / (1 + u)) • (k : ℂ)) = (k : ℂ)
    rw [hnorm, smul_smul, show 1 + (‖(k : ℂ)‖ / (1 + u)) ^ 2 = 2 / (1 + u) by
      have : ‖(k : ℂ)‖ ^ 2 = 1 - u ^ 2 := by linarith
      field_simp; nlinarith,
      show (2 / (2 / (1 + u))) * (1 / (1 + u)) = 1 by field_simp, one_smul]
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.div
      (continuous_const.add ((continuous_norm.comp continuous_subtypeVal).pow 2))
      fun _ ↦ by dsimp; positivity).smul continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.div
      (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtypeVal).pow 2))))
      fun k ↦ by dsimp; linarith [Real.sqrt_nonneg (1 - ‖(k : ℂ)‖ ^ 2)]).smul
      continuous_subtypeVal) _

@[simp] theorem coe_poincareToKlein (w : Metric.ball (0 : ℂ) 1) :
    (poincareToKlein w : ℂ) = (2 / (1 + ‖(w : ℂ)‖ ^ 2)) • (w : ℂ) := by rfl

@[simp] theorem coe_poincareToKlein_symm (k : Metric.ball (0 : ℂ) 1) :
    (poincareToKlein.symm k : ℂ) = (1 / (1 + Real.sqrt (1 - ‖(k : ℂ)‖ ^ 2))) • (k : ℂ) := by
  rfl

/-- Cayley transform `z ↦ (z - I) / (z + I)` as a homeomorphism `ℍ ≃ₜ Metric.ball (0 : ℂ) 1`. -/
def cayleyBallHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (discCoordinateHomeomorph UpperHalfPlane.I).trans
    { toFun := fun w ↦ ⟨(w : ℂ), mem_ball_zero_iff.mpr w.norm_lt_one⟩
      invFun := fun w ↦ Complex.UnitDisc.mk (w : ℂ) (mem_ball_zero_iff.mp w.property)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := Continuous.subtype_mk Complex.UnitDisc.continuous_coe _
      continuous_invFun :=
        Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr continuous_subtypeVal }

private theorem coe_cayleyBallHomeomorph_eq_discCoordinate (z : ℍ) :
    (cayleyBallHomeomorph z : ℂ) = discCoordinate UpperHalfPlane.I z :=
  coe_discCoordinateHomeomorph_apply UpperHalfPlane.I z

@[simp] theorem coe_cayleyBallHomeomorph (z : ℍ) :
    (cayleyBallHomeomorph z : ℂ) = ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) := by
  rw [coe_cayleyBallHomeomorph_eq_discCoordinate, discCoordinate_def]
  simp [UpperHalfPlane.coe_I, sub_neg_eq_add]

/-- The Beltrami–Klein homeomorphism `ℍ ≃ₜ Metric.ball (0 : ℂ) 1`. -/
def kleinHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 := cayleyBallHomeomorph.trans poincareToKlein

theorem kleinHomeomorph_def : kleinHomeomorph = cayleyBallHomeomorph.trans poincareToKlein := by
  rfl

@[simp] theorem coe_kleinHomeomorph_I : (kleinHomeomorph UpperHalfPlane.I : ℂ) = 0 := by
  rw [kleinHomeomorph_def, Homeomorph.trans_apply, coe_poincareToKlein, coe_cayleyBallHomeomorph]
  simp [UpperHalfPlane.coe_I]

private theorem normSq_add_one_pos (z : ℍ) : 0 < Complex.normSq (z : ℂ) + 1 := by
  linarith [Complex.normSq_nonneg (z : ℂ)]

theorem kleinHomeomorph_re (z : ℍ) :
    (kleinHomeomorph z : ℂ).re =
      (Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1) := by
  rw [kleinHomeomorph_def, Homeomorph.trans_apply, coe_poincareToKlein, coe_cayleyBallHomeomorph,
    Complex.real_smul, Complex.re_ofReal_mul, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.div_re]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, sub_zero, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have h1 : z.re * z.re + (z.im + 1) * (z.im + 1) ≠ 0 := by nlinarith [z.im_pos]
  have h2 : z.re * z.re + z.im * z.im + 1 ≠ 0 := by nlinarith [z.im_pos]
  field_simp; ring

theorem kleinHomeomorph_im (z : ℍ) :
    (kleinHomeomorph z : ℂ).im = -2 * z.re / (Complex.normSq (z : ℂ) + 1) := by
  rw [kleinHomeomorph_def, Homeomorph.trans_apply, coe_poincareToKlein, coe_cayleyBallHomeomorph,
    Complex.real_smul, Complex.im_ofReal_mul, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.div_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, sub_zero, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have h1 : z.re * z.re + (z.im + 1) * (z.im + 1) ≠ 0 := by nlinarith [z.im_pos]
  have h2 : z.re * z.re + z.im * z.im + 1 ≠ 0 := by nlinarith [z.im_pos]
  field_simp; ring

private theorem tanh_eq_exp_sq (s : ℝ) :
    Real.tanh s = (Real.exp s ^ 2 - 1) / (Real.exp s ^ 2 + 1) := by
  have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
  have h1 : Real.exp s + (Real.exp s)⁻¹ ≠ 0 := by positivity
  have h2 : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]; field_simp

theorem coe_kleinHomeomorph_geodesicLine_one (t : ℝ) :
    (kleinHomeomorph (geodesicLine 1 t) : ℂ) = (Real.tanh t : ℂ) := by
  apply Complex.ext
  · rw [kleinHomeomorph_re, Complex.ofReal_re, geodesicLine_one_apply, tanh_eq_exp_sq]
    simp [Complex.normSq_apply, sq]
  · rw [kleinHomeomorph_im, Complex.ofReal_im, geodesicLine_one_apply]; simp

theorem coe_kleinHomeomorph_rotation_smul (θ : ℝ) (z : ℍ) :
    (kleinHomeomorph ((↑(rotation θ) : PSL(2, ℝ)) • z) : ℂ) =
      Complex.exp (2 * (θ : ℂ) * Complex.I) * (kleinHomeomorph z : ℂ) := by
  have hfix : (↑(rotation θ) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hderiv : smulDeriv (↑(rotation θ) : PSL(2, ℝ)) UpperHalfPlane.I =
      Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    have hv := velocity_rotation_zero θ
    rw [velocity_def, Real.exp_zero, Complex.ofReal_one, mul_one, geodesicLine_zero, one_smul] at hv
    exact mul_right_cancel₀ Complex.I_ne_zero (hv.trans (mul_comm _ _))
  have hcay : (cayleyBallHomeomorph ((↑(rotation θ) : PSL(2, ℝ)) • z) : ℂ) =
      Complex.exp (2 * (θ : ℂ) * Complex.I) * (cayleyBallHomeomorph z : ℂ) := by
    rw [coe_cayleyBallHomeomorph_eq_discCoordinate, coe_cayleyBallHomeomorph_eq_discCoordinate,
      discCoordinate_psl_smul_of_smul_eq_self hfix z, hderiv]
  have hu : ‖Complex.exp (2 * (θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [kleinHomeomorph_def, Homeomorph.trans_apply, Homeomorph.trans_apply, coe_poincareToKlein,
    coe_poincareToKlein, hcay, norm_mul, hu, one_mul, Complex.real_smul, Complex.real_smul]
  ring

private theorem one_add_klein_re_mul_tanh_pos (s : ℝ) (z : ℍ) :
    0 < 1 + (kleinHomeomorph z : ℂ).re * Real.tanh s := by
  have hre : |(kleinHomeomorph z : ℂ).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp (kleinHomeomorph z).property)
  have ht : |Real.tanh s| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩
  have hprod : |(kleinHomeomorph z : ℂ).re * Real.tanh s| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (kleinHomeomorph z : ℂ).re, abs_nonneg (Real.tanh s)]
  linarith [(abs_lt.mp hprod).1]

private theorem one_add_klein_re_mul_tanh_eq (s : ℝ) (z : ℍ) :
    1 + (kleinHomeomorph z : ℂ).re * Real.tanh s =
      2 * (Real.exp s ^ 2 * Complex.normSq (z : ℂ) + 1) /
        ((Complex.normSq (z : ℂ) + 1) * (Real.exp s ^ 2 + 1)) := by
  rw [kleinHomeomorph_re, tanh_eq_exp_sq]
  have hns : Complex.normSq (z : ℂ) + 1 ≠ 0 := (normSq_add_one_pos z).ne'
  have he2 : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

theorem kleinHomeomorph_dilation_smul_re (s : ℝ) (z : ℍ) :
    (kleinHomeomorph ((↑(dilation s) : PSL(2, ℝ)) • z) : ℂ).re =
      ((kleinHomeomorph z : ℂ).re + Real.tanh s) /
        (1 + (kleinHomeomorph z : ℂ).re * Real.tanh s) := by
  rw [one_add_klein_re_mul_tanh_eq, kleinHomeomorph_re, kleinHomeomorph_re,
    UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    tanh_eq_exp_sq, show Real.exp s * Real.exp s = Real.exp s ^ 2 from (sq _).symm]
  have hns0 : 0 ≤ Complex.normSq (z : ℂ) := Complex.normSq_nonneg _
  have hns : Complex.normSq (z : ℂ) + 1 ≠ 0 := (normSq_add_one_pos z).ne'
  have he2 : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
  have hden : Real.exp s ^ 2 * Complex.normSq (z : ℂ) + 1 ≠ 0 := by positivity
  field_simp; ring

theorem kleinHomeomorph_dilation_smul_im (s : ℝ) (z : ℍ) :
    (kleinHomeomorph ((↑(dilation s) : PSL(2, ℝ)) • z) : ℂ).im =
      (kleinHomeomorph z : ℂ).im /
        (Real.cosh s * (1 + (kleinHomeomorph z : ℂ).re * Real.tanh s)) := by
  have hcosh_eq : Real.cosh s = (Real.exp s ^ 2 + 1) / (2 * Real.exp s) := by
    have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
    rw [Real.cosh_eq, Real.exp_neg]; field_simp
  rw [one_add_klein_re_mul_tanh_eq, kleinHomeomorph_im, kleinHomeomorph_im,
    UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_re, coe_dilation_smul, Complex.re_ofReal_mul,
    UpperHalfPlane.coe_re, Complex.normSq_mul, Complex.normSq_ofReal, hcosh_eq,
    show Real.exp s * Real.exp s = Real.exp s ^ 2 from (sq _).symm]
  have hns0 : 0 ≤ Complex.normSq (z : ℂ) := Complex.normSq_nonneg _
  have hns : Complex.normSq (z : ℂ) + 1 ≠ 0 := (normSq_add_one_pos z).ne'
  have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
  have he2 : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
  have hden : Real.exp s ^ 2 * Complex.normSq (z : ℂ) + 1 ≠ 0 := by positivity
  field_simp

private theorem exists_klein_affine_sideForm (g : PSL(2, ℝ)) :
    ∃ α β γ : ℝ, ∀ z : ℍ,
      sideForm g z = (Complex.normSq (z : ℂ) + 1) *
        (α * (kleinHomeomorph z : ℂ).re + β * (kleinHomeomorph z : ℂ).im + γ) := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    refine ⟨(A 0 0 * A 0 1 - A 1 0 * A 1 1) / 2, -(A 0 0 * A 1 1 + A 0 1 * A 1 0) / 2,
      -(A 1 0 * A 1 1 + A 0 0 * A 0 1) / 2, fun z ↦ ?_⟩
    rw [sideForm_mk, kleinHomeomorph_re, kleinHomeomorph_im]
    have hns : Complex.normSq (z : ℂ) + 1 ≠ 0 := (normSq_add_one_pos z).ne'
    simp only [UpperHalfPlane.coe_re]; field_simp; ring

/-- **Beltrami–Klein geodesic straightness**: `kleinHomeomorph` maps every hyperbolic geodesic
segment in `ℍ` onto the Euclidean straight line segment between its endpoints in the unit disc. -/
theorem kleinHomeomorph_image_geodesicSegment (z w : ℍ) :
    (fun u : ℍ ↦ (kleinHomeomorph u : ℂ)) '' UpperHalfPlane.geodesicSegment z w =
      segment ℝ (kleinHomeomorph z : ℂ) (kleinHomeomorph w : ℂ) := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [UpperHalfPlane.geodesicSegment_self, Set.image_singleton, segment_same]
  set g := geodesicBetween z w
  obtain ⟨α, β, γ, hform⟩ := exists_klein_affine_sideForm g
  set L : ℂ → ℝ := fun p ↦ α * p.re + β * p.im + γ
  have hmem_line : ∀ u : ℍ, u ∈ Set.range (geodesicLine g) ↔ L (kleinHomeomorph u : ℂ) = 0 :=
    fun u ↦ by rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hform u, mul_eq_zero,
      or_iff_right (normSq_add_one_pos u).ne']
  have hLz := (hmem_line z).1 (mem_range_geodesicLine_geodesicBetween_left z w)
  have hLw := (hmem_line w).1 (mem_range_geodesicLine_geodesicBetween_right z w)
  let segPt : ℝ → ℂ := fun t ↦ (1 - t) • (kleinHomeomorph z : ℂ) + t • (kleinHomeomorph w : ℂ)
  have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, segPt t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
    convex_ball (0 : ℂ) 1 (kleinHomeomorph z).property (kleinHomeomorph w).property
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let q : I → ℍ := fun t ↦ kleinHomeomorph.symm ⟨segPt t.val, hseg_ball t.val t.property⟩
  have hkq : ∀ t : I, (kleinHomeomorph (q t) : ℂ) = segPt t.val := fun t ↦
    congrArg Subtype.val
        (kleinHomeomorph.apply_symm_apply ⟨segPt t.val, hseg_ball t.val t.property⟩)
  have hq_range : ∀ t : I, q t ∈ Set.range (geodesicLine g) := fun t ↦ by
    rw [hmem_line, hkq]
    have hlin : L (segPt t.val) =
        (1 - t.val) * L (kleinHomeomorph z : ℂ) + t.val * L (kleinHomeomorph w : ℂ) := by
      simp only [L, segPt, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [hlin, hLz, hLw, mul_zero, mul_zero, add_zero]
  let isoRange : ℝ ≃ₜ Set.range (geodesicLine g) :=
    (isometry_geodesicLine g).isEmbedding.toHomeomorph
  let ψ : I → ℝ := fun t ↦ isoRange.symm ⟨q t, hq_range t⟩
  have hψ_spec : ∀ t : I, geodesicLine g (ψ t) = q t := fun t ↦
    congrArg Subtype.val (isoRange.apply_symm_apply ⟨q t, hq_range t⟩)
  have hψ_cont : Continuous ψ := isoRange.symm.continuous.comp
    ((kleinHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk
      hq_range)
  have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ by
    have hseq : segPt t₁.val = segPt t₂.val := by
      rw [← hkq t₁, ← hkq t₂, ← hψ_spec t₁, ← hψ_spec t₂, h]
    have hdiff : (t₁.val - t₂.val) • ((kleinHomeomorph w : ℂ) - (kleinHomeomorph z : ℂ)) = 0 := by
      have : segPt t₁.val - segPt t₂.val = 0 := sub_eq_zero.mpr hseq
      rwa [show segPt t₁.val - segPt t₂.val =
        (t₁.val - t₂.val) • ((kleinHomeomorph w : ℂ) - (kleinHomeomorph z : ℂ)) by
        simp only [segPt, Complex.real_smul]; push_cast; ring] at this
    have hne : (kleinHomeomorph w : ℂ) - (kleinHomeomorph z : ℂ) ≠ 0 := fun heq ↦
      hzw (kleinHomeomorph.injective (Subtype.ext (sub_eq_zero.mp heq).symm))
    exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne))
  have hψ0 : ψ 0 = 0 := geodesicLine_injective g <| by
    rw [hψ_spec 0, geodesicLine_geodesicBetween_zero]
    exact kleinHomeomorph.injective (Subtype.ext (by rw [hkq 0]; simp [segPt]))
  have hψ1 : ψ 1 = dist z w := geodesicLine_injective g <| by
    rw [hψ_spec 1, geodesicLine_geodesicBetween_dist]
    exact kleinHomeomorph.injective (Subtype.ext (by rw [hkq 1]; simp [segPt]))
  have hd : 0 < dist z w := dist_pos.mpr hzw
  let ψR : ℝ → ℝ := fun t ↦ ψ (Set.projIcc 0 1 zero_le_one t)
  have hψR_cont : Continuous ψR := hψ_cont.comp continuous_projIcc
  have hψR_eq : ∀ t : I, ψR t.val = ψ t :=
      fun t ↦ by simp [ψR, Set.projIcc_of_mem zero_le_one t.property]
  have hψ_mem : ∀ t : I, ψ t ∈ Set.Icc 0 (dist z w) := fun t ↦ by
    constructor
    · by_contra hlt; push Not at hlt
      have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 fun h0 ↦ by
        have ht : t = 0 := Subtype.ext h0.symm; rw [ht, hψ0] at hlt; exact lt_irrefl 0 hlt
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc t.property.2 hψR_cont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (ψR t.val) (ψR 1) by
          rw [hψR_eq t, show ψR 1 = ψ 1 from hψR_eq 1, hψ1]; exact ⟨hlt.le, hd.le⟩)
      have : s = 0 := congrArg Subtype.val
        (hψ_inj ((hψR_eq ⟨s, ht0.le.trans hs.1, hs.2⟩).symm.trans (hs0.trans hψ0.symm)))
      linarith [hs.1]
    · by_contra hgt; push Not at hgt
      have ht1 : t.val < 1 := lt_of_le_of_ne t.property.2 fun h1 ↦ by
        have ht : t = 1 := Subtype.ext h1; rw [ht, hψ1] at hgt; exact lt_irrefl _ hgt
      obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc t.property.1 hψR_cont.continuousOn
        (show dist z w ∈ Set.Icc (ψR 0) (ψR t.val) by
          rw [show ψR 0 = ψ 0 from hψR_eq 0, hψ0, hψR_eq t]; exact ⟨hd.le, hgt.le⟩)
      have : s = 1 := congrArg Subtype.val
        (hψ_inj ((hψR_eq ⟨s, hs.1, hs.2.trans ht1.le⟩).symm.trans (hsd.trans hψ1.symm)))
      linarith [hs.2]
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (UpperHalfPlane.mem_geodesicSegment_iff z w u).mp hu
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hψR_cont.continuousOn
      (show r ∈ Set.Icc (ψR 0) (ψR 1) by
        rwa [show ψR 0 = ψ 0 from hψR_eq 0, show ψR 1 = ψ 1 from hψR_eq 1, hψ0, hψ1])
    dsimp only
    rw [show geodesicLine g r = q ⟨t, ht⟩ by rw [← htr, hψR_eq ⟨t, ht⟩, hψ_spec ⟨t, ht⟩], hkq]
    exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    refine ⟨q ⟨b, hbI⟩, (UpperHalfPlane.mem_geodesicSegment_iff z w _).mpr
      ⟨ψ ⟨b, hbI⟩, hψ_mem ⟨b, hbI⟩, hψ_spec ⟨b, hbI⟩⟩, ?_⟩
    dsimp only; rw [hkq ⟨b, hbI⟩]; simp only [segPt, show a = 1 - b by linarith]

end BeltramiKlein

/-! ### Section 2: Regular hyperbolic `4g`-gon -/

section RegularHyperbolicPolygon

private theorem regularPolyVertex_eq (n : ℕ) (k : Fin n) :
    regularPolyVertex n k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) := rfl

private theorem regularPolygon_eq (n : ℕ) :
    regularPolygon n = convexHull ℝ (Set.range (regularPolyVertex n)) := rfl

private theorem regularPolyParam_eq (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) := rfl

private theorem fin_one_val {g : ℕ} [NeZero g] (hg : 2 ≤ g) : (1 : Fin (4 * g)).val = 1 :=
  Nat.mod_eq_of_lt (show (1 : ℕ) < 4 * g by omega)

private theorem fin_neg_one_val {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    (-1 : Fin (4 * g)).val = 4 * g - 1 := by
  change (4 * g - (1 : Fin (4 * g)).val) % (4 * g) = _
  rw [fin_one_val hg, Nat.mod_eq_of_lt (by omega)]

private theorem tanh_half_log {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.tanh ((1 / 2) * Real.log ((1 + u) / (1 - u))) = u := by
  set d := (1 / 2) * Real.log ((1 + u) / (1 - u))
  have hsq : Real.exp d ^ 2 = (1 + u) / (1 - u) := by
    rw [sq, ← Real.exp_add, ← two_mul,
      show 2 * d = Real.log ((1 + u) / (1 - u)) by dsimp [d]; ring,
      Real.exp_log (div_pos (by linarith) (by linarith))]
  rw [tanh_eq_exp_sq, hsq]
  have h1u : 1 - u ≠ 0 := by linarith
  field_simp; ring

private def commHalfAngle (g : ℕ) : ℝ := π / (4 * (g : ℝ))

/-- Poincaré disc radius `ρ = √(cos (π / (2 * g)))` of the regular hyperbolic `4g`-gon. -/
def hyperbolicCommPoincareRadius (g : ℕ) : ℝ := Real.sqrt (Real.cos (π / (2 * (g : ℝ))))

/-- Hyperbolic radius `R = log ((1 + ρ) / (1 - ρ))` of the regular hyperbolic `4g`-gon. -/
def hyperbolicCommRadius (g : ℕ) : ℝ :=
  Real.log ((1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g))

/-- Beltrami–Klein radius `R_K = tanh R` of the regular hyperbolic `4g`-gon. -/
def hyperbolicCommKleinRadius (g : ℕ) : ℝ := Real.tanh (hyperbolicCommRadius g)

private def hyperbolicCommApothem (g : ℕ) : ℝ :=
  hyperbolicCommKleinRadius g * Real.cos (commHalfAngle g)

private def hyperbolicCommHalfShift (g : ℕ) : ℝ :=
  (1 / 2) * Real.log ((1 + hyperbolicCommApothem g) / (1 - hyperbolicCommApothem g))

private theorem commHalfAngle_bounds {g : ℕ} (hg : 2 ≤ g) :
    0 < commHalfAngle g ∧ commHalfAngle g ≤ π / 8 ∧
      0 < Real.sin (commHalfAngle g) ∧ 0 < Real.cos (commHalfAngle g) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h0 : 0 < commHalfAngle g := div_pos Real.pi_pos (by linarith)
  have h8 : commHalfAngle g ≤ π / 8 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  exact ⟨h0, h8, Real.sin_pos_of_pos_of_lt_pi h0 (h8.trans_lt (by linarith [Real.pi_pos])),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h8.trans_lt (by linarith [Real.pi_pos])⟩⟩

private theorem poincareRadius_bounds {g : ℕ} (hg : 2 ≤ g) :
    0 < hyperbolicCommPoincareRadius g ∧ hyperbolicCommPoincareRadius g < 1 ∧
      hyperbolicCommPoincareRadius g ^ 2 = Real.cos (2 * commHalfAngle g) := by
  obtain ⟨h0, h8, _, _⟩ := commHalfAngle_bounds hg
  have h2 : 2 * commHalfAngle g = π / (2 * (g : ℝ)) := by rw [commHalfAngle]; ring
  have hpos : 0 < Real.cos (2 * commHalfAngle g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt1 : Real.cos (2 * commHalfAngle g) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by linarith)
  refine ⟨Real.sqrt_pos.mpr (h2 ▸ hpos), ?_, ?_⟩
  · rw [hyperbolicCommPoincareRadius, Real.sqrt_lt' one_pos]; simpa [h2] using hlt1
  · rw [hyperbolicCommPoincareRadius, Real.sq_sqrt (h2 ▸ hpos).le, h2]

theorem hyperbolicCommRadius_pos {g : ℕ} (hg : 2 ≤ g) : 0 < hyperbolicCommRadius g := by
  obtain ⟨hρ0, hρ1, _⟩ := poincareRadius_bounds hg
  exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

private theorem radius_identities {g : ℕ} (hg : 2 ≤ g) :
    Real.cosh (hyperbolicCommRadius g) =
        Real.cos (commHalfAngle g) ^ 2 / Real.sin (commHalfAngle g) ^ 2 ∧
      hyperbolicCommKleinRadius g =
        hyperbolicCommPoincareRadius g / Real.cos (commHalfAngle g) ^ 2 := by
  obtain ⟨hρ0, hρ1, hρ2⟩ := poincareRadius_bounds hg
  obtain ⟨_, _, hs0, hc0⟩ := commHalfAngle_bounds hg
  have hexp : Real.exp (hyperbolicCommRadius g) =
      (1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g) :=
    Real.exp_log (div_pos (by linarith) (by linarith))
  have h1 : 1 - hyperbolicCommPoincareRadius g ≠ 0 := by linarith
  have h2 : 1 + hyperbolicCommPoincareRadius g ≠ 0 := by linarith
  have h1p : 1 + hyperbolicCommPoincareRadius g ^ 2 = 2 * Real.cos (commHalfAngle g) ^ 2 := by
    rw [hρ2, Real.cos_two_mul]; ring
  have h1m : 1 - hyperbolicCommPoincareRadius g ^ 2 = 2 * Real.sin (commHalfAngle g) ^ 2 := by
    rw [hρ2, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (commHalfAngle g)]
  have h1m0 : 1 - hyperbolicCommPoincareRadius g ^ 2 ≠ 0 := by nlinarith
  have h1p0 : 1 + hyperbolicCommPoincareRadius g ^ 2 ≠ 0 := by positivity
  constructor
  · rw [Real.cosh_eq, Real.exp_neg, hexp,
      show ((1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g) +
        ((1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g))⁻¹) / 2 =
        (1 + hyperbolicCommPoincareRadius g ^ 2) / (1 - hyperbolicCommPoincareRadius g ^ 2) by
        field_simp; ring, h1p, h1m]
    field_simp [hs0.ne']
  · rw [hyperbolicCommKleinRadius, tanh_eq_exp_sq, hexp,
      show (((1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g)) ^ 2 - 1) /
        (((1 + hyperbolicCommPoincareRadius g) / (1 - hyperbolicCommPoincareRadius g)) ^ 2 + 1) =
        2 * hyperbolicCommPoincareRadius g / (1 + hyperbolicCommPoincareRadius g ^ 2) by
        field_simp; ring, h1p]
    field_simp [hc0.ne']

theorem hyperbolicCommKleinRadius_pos {g : ℕ} (hg : 2 ≤ g) :
    0 < hyperbolicCommKleinRadius g := by
  rw [(radius_identities hg).2]
  exact div_pos (poincareRadius_bounds hg).1 (pow_pos (commHalfAngle_bounds hg).2.2.2 2)

theorem hyperbolicCommKleinRadius_lt_one {g : ℕ} (_hg : 2 ≤ g) :
    hyperbolicCommKleinRadius g < 1 := Real.tanh_lt_one _

private theorem hyperbolicCommApothem_bounds {g : ℕ} (hg : 2 ≤ g) :
    0 < hyperbolicCommApothem g ∧ hyperbolicCommApothem g < 1 := by
  obtain ⟨hρ0, _, hρ2⟩ := poincareRadius_bounds hg
  obtain ⟨_, _, hs0, hc0⟩ := commHalfAngle_bounds hg
  have heq : hyperbolicCommApothem g =
      hyperbolicCommPoincareRadius g / Real.cos (commHalfAngle g) := by
    rw [hyperbolicCommApothem, (radius_identities hg).2]; field_simp [hc0.ne']
  refine ⟨by rw [heq]; exact div_pos hρ0 hc0, ?_⟩
  rw [heq, div_lt_one hc0]
  have : hyperbolicCommPoincareRadius g ^ 2 < Real.cos (commHalfAngle g) ^ 2 := by
    rw [hρ2, Real.cos_two_mul']; nlinarith [pow_pos hs0 2]
  nlinarith

private theorem tanh_halfShift {g : ℕ} (hg : 2 ≤ g) :
    Real.tanh (hyperbolicCommHalfShift g) = hyperbolicCommApothem g :=
  tanh_half_log (hyperbolicCommApothem_bounds hg).1 (hyperbolicCommApothem_bounds hg).2

private theorem tanh_and_cosh_neg_two_halfShift {g : ℕ} (hg : 2 ≤ g) :
    Real.tanh (-(2 * hyperbolicCommHalfShift g)) =
        -(2 * hyperbolicCommApothem g) / (1 + hyperbolicCommApothem g ^ 2) ∧
      Real.cosh (-(2 * hyperbolicCommHalfShift g)) =
        (1 + hyperbolicCommApothem g ^ 2) / (1 - hyperbolicCommApothem g ^ 2) := by
  obtain ⟨hx0, hx1⟩ := hyperbolicCommApothem_bounds hg
  have hexp : Real.exp (2 * hyperbolicCommHalfShift g) =
      (1 + hyperbolicCommApothem g) / (1 - hyperbolicCommApothem g) := by
    rw [show 2 * hyperbolicCommHalfShift g =
      Real.log ((1 + hyperbolicCommApothem g) / (1 - hyperbolicCommApothem g)) by
      rw [hyperbolicCommHalfShift]; ring, Real.exp_log (div_pos (by linarith) (by linarith))]
  have h1 : 1 - hyperbolicCommApothem g ≠ 0 := by linarith
  have h2 : 1 + hyperbolicCommApothem g ≠ 0 := by linarith
  have h3 : 1 + hyperbolicCommApothem g ^ 2 ≠ 0 := by positivity
  have h4 : 1 - hyperbolicCommApothem g ^ 2 ≠ 0 := by nlinarith
  exact ⟨by rw [Real.tanh_neg, tanh_eq_exp_sq, hexp]; field_simp; ring,
    by rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg, hexp]; field_simp; ring⟩

private theorem pslMk_rotation_pi : ((rotation π : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
  have h : rotation π = (-1 : SL(2, ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_rotation]
  rw [h, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

/-- The `k`-th vertex of the regular hyperbolic `4g`-gon centred at `I`. -/
def hyperbolicCommVertex (g : ℕ) (k : Fin (4 * g)) : ℍ :=
  ((rotation (π * (k.val : ℝ) / (4 * (g : ℝ))) : SL(2, ℝ)) : PSL(2, ℝ)) •
    geodesicLine 1 (hyperbolicCommRadius g)

theorem coe_kleinHomeomorph_hyperbolicCommVertex (g : ℕ) (k : Fin (4 * g)) :
    (kleinHomeomorph (hyperbolicCommVertex g k) : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyVertex (4 * g) k := by
  rw [hyperbolicCommVertex, coe_kleinHomeomorph_rotation_smul, coe_kleinHomeomorph_geodesicLine_one,
    regularPolyVertex_eq, Complex.real_smul, hyperbolicCommKleinRadius, mul_comm]
  congr 2; push_cast; ring

theorem rotation_smul_hyperbolicCommVertex (g : ℕ) [NeZero g] (j k : Fin (4 * g)) :
    ((rotation (π * (k.val : ℝ) / (4 * (g : ℝ))) : SL(2, ℝ)) : PSL(2, ℝ)) •
      hyperbolicCommVertex g j = hyperbolicCommVertex g (j + k) := by
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne g)
  rw [hyperbolicCommVertex, hyperbolicCommVertex, ← mul_smul, ← QuotientGroup.mk_mul,
    ← rotation_add]
  have hval : (j + k).val = (j.val + k.val) % (4 * g) := rfl
  by_cases hlt : j.val + k.val < 4 * g
  · congr 2; rw [hval, Nat.mod_eq_of_lt hlt]; push_cast; ring_nf
  · have hmod : ((j + k).val : ℝ) + 4 * (g : ℝ) = (j.val : ℝ) + (k.val : ℝ) := by
      have h1 : (j + k).val + 4 * g = j.val + k.val := by
        rw [hval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact_mod_cast h1
    rw [show π * (k.val : ℝ) / (4 * (g : ℝ)) + π * (j.val : ℝ) / (4 * (g : ℝ)) =
      π * ((j + k).val : ℝ) / (4 * (g : ℝ)) + π by
      field_simp; linarith [congrArg (π * ·) hmod],
      rotation_add, QuotientGroup.mk_mul, pslMk_rotation_pi, mul_one]

private def commSideMidHalfAngle (g : ℕ) (i : Fin (4 * g)) : ℝ :=
  π * ((i.val : ℝ) + 1 / 2) / (4 * (g : ℝ))

private theorem regularPolyVertex_succ_eq (g : ℕ) [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    regularPolyVertex (4 * g) (i + 1) =
      regularPolyVertex (4 * g) i *
        Complex.exp (((2 * commHalfAngle g : ℝ) : ℂ) * Complex.I) := by
  rw [regularPolyVertex_eq, regularPolyVertex_eq, ← Complex.exp_add]
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : i.val + 1 < 4 * g
  · have hval : (i + 1).val = i.val + 1 := by
      change (i.val + (1 : Fin (4 * g)).val) % (4 * g) = _
      rw [fin_one_val hg, Nat.mod_eq_of_lt hi]
    congr 1; rw [hval, commHalfAngle]; push_cast; ring
  · have hval0 : (i + 1).val = 0 := by
      change (i.val + (1 : Fin (4 * g)).val) % (4 * g) = _
      rw [fin_one_val hg, show i.val + 1 = 4 * g by omega, Nat.mod_self]
    have hiC : (i.val : ℂ) = 4 * (g : ℂ) - 1 := by
      have hnat : (i.val + 1 : ℕ) = 4 * g := by omega
      have hcast : (i.val : ℂ) + 1 = 4 * (g : ℂ) := by exact_mod_cast hnat
      exact eq_sub_of_add_eq hcast
    rw [hval0, show 2 * Real.pi * Complex.I * (i.val : ℝ) / ((4 * g : ℕ) : ℂ) +
      ((2 * commHalfAngle g : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
      rw [commHalfAngle]; push_cast; rw [hiC]; field_simp; ring, Complex.exp_two_pi_mul_I]
    simp

private theorem exp_neg_mid_mul_scaled_param (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) (t : I) :
    Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
        ((hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) =
      ⟨hyperbolicCommApothem g,
        (2 * (t : ℝ) - 1) * (hyperbolicCommKleinRadius g * Real.sin (commHalfAngle g))⟩ := by
  have hL : Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
      regularPolyVertex (4 * g) i =
      Complex.exp (((-commHalfAngle g : ℝ) : ℂ) * Complex.I) := by
    rw [regularPolyVertex_eq, ← Complex.exp_add]
    congr 1; rw [commSideMidHalfAngle, commHalfAngle]; push_cast; ring
  have hR : Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
      regularPolyVertex (4 * g) (i + 1) =
      Complex.exp (((commHalfAngle g : ℝ) : ℂ) * Complex.I) := by
    rw [regularPolyVertex_succ_eq g hg i, ← mul_assoc, hL, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcomb : Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
      ((hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) =
      (((hyperbolicCommKleinRadius g * (1 - (t : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-commHalfAngle g : ℝ) : ℂ) * Complex.I)) +
      (((hyperbolicCommKleinRadius g * (t : ℝ) : ℝ) : ℂ) *
        Complex.exp (((commHalfAngle g : ℝ) : ℂ) * Complex.I)) := by
    rw [← hL, ← hR, regularPolyParam_eq, smul_add, Complex.real_smul, Complex.real_smul,
      Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hcomb]
  apply Complex.ext
  · rw [Complex.add_re, re_mul_exp_ofReal_mul_I, re_mul_exp_ofReal_mul_I, Real.cos_neg]
    dsimp [hyperbolicCommApothem]; ring
  · rw [Complex.add_im, im_mul_exp_ofReal_mul_I, im_mul_exp_ofReal_mul_I, Real.sin_neg]
    dsimp; ring

private def canonicalSideGeodesic (g : ℕ) : PSL(2, ℝ) :=
  ((dilation (hyperbolicCommHalfShift g) : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))

private theorem coe_kleinHomeomorph_canonicalSideGeodesic (g : ℕ) (hg : 2 ≤ g) (t : ℝ) :
    (kleinHomeomorph (geodesicLine (canonicalSideGeodesic g) t) : ℂ) =
      ⟨hyperbolicCommApothem g, Real.tanh t / Real.cosh (hyperbolicCommHalfShift g)⟩ := by
  have h1 : geodesicLine (canonicalSideGeodesic g) t =
      ((dilation (hyperbolicCommHalfShift g) : SL(2, ℝ)) : PSL(2, ℝ)) •
        (((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 t) := by
    rw [canonicalSideGeodesic, smul_geodesicLine, smul_geodesicLine, mul_one]
  have hrot : (kleinHomeomorph (((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) •
      geodesicLine 1 t) : ℂ) = ⟨0, Real.tanh t⟩ := by
    rw [coe_kleinHomeomorph_rotation_smul, coe_kleinHomeomorph_geodesicLine_one, mul_comm,
      show 2 * ((π / 4 : ℝ) : ℂ) * Complex.I = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · rw [re_mul_exp_ofReal_mul_I, Real.cos_pi_div_two, mul_zero]
    · rw [im_mul_exp_ofReal_mul_I, Real.sin_pi_div_two, mul_one]
  apply Complex.ext
  · rw [h1, kleinHomeomorph_dilation_smul_re, hrot]; simp [tanh_halfShift hg]
  · rw [h1, kleinHomeomorph_dilation_smul_im, hrot]; simp

private theorem exists_pos_canonicalSideGeodesic_inv_smul_re (g : ℕ) (hg : 2 ≤ g) (z : ℍ) :
    ∃ κ : ℝ, 0 < κ ∧
      (((canonicalSideGeodesic g)⁻¹ • z : ℍ)).re =
        κ * ((kleinHomeomorph z : ℂ).re - hyperbolicCommApothem g) := by
  set d := hyperbolicCommHalfShift g
  set w : ℍ := ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) • z
  set u : ℍ := ((rotation (-(π / 4)) : SL(2, ℝ)) : PSL(2, ℝ)) • w
  have hinv : (canonicalSideGeodesic g)⁻¹ • z = u := by
    rw [canonicalSideGeodesic, mul_inv_rev, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      rotation_inv, dilation_inv, mul_smul]
  have hu_im : (kleinHomeomorph u : ℂ).im = -(kleinHomeomorph w : ℂ).re := by
    rw [show u = ((rotation (-(π / 4)) : SL(2, ℝ)) : PSL(2, ℝ)) • w from rfl,
      coe_kleinHomeomorph_rotation_smul,
      show 2 * ((-(π / 4) : ℝ) : ℂ) * Complex.I = ((-(π / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hw_re : (kleinHomeomorph w : ℂ).re =
      ((kleinHomeomorph z : ℂ).re - hyperbolicCommApothem g) /
        (1 + (kleinHomeomorph z : ℂ).re * Real.tanh (-d)) := by
    rw [show w = ((dilation (-d) : SL(2, ℝ)) : PSL(2, ℝ)) • z from rfl,
      kleinHomeomorph_dilation_smul_re, Real.tanh_neg, tanh_halfShift hg]
    ring
  have hden := one_add_klein_re_mul_tanh_pos (-d) z
  refine ⟨(Complex.normSq (u : ℂ) + 1) / (2 * (1 + (kleinHomeomorph z : ℂ).re * Real.tanh (-d))),
    div_pos (normSq_add_one_pos u) (by positivity), ?_⟩
  rw [hinv]
  have hku := kleinHomeomorph_im u; rw [hu_im, hw_re] at hku
  have hns : Complex.normSq (u : ℂ) + 1 ≠ 0 := (normSq_add_one_pos u).ne'
  have h1 : 1 + (kleinHomeomorph z : ℂ).re * Real.tanh (-d) ≠ 0 := hden.ne'
  have hmul := congrArg (· * (Complex.normSq (u : ℂ) + 1)) hku
  simp only [div_mul_cancel₀ _ hns] at hmul
  have halg : (Complex.normSq (u : ℂ) + 1) /
        (2 * (1 + (kleinHomeomorph z : ℂ).re * Real.tanh (-d))) *
      ((kleinHomeomorph z : ℂ).re - hyperbolicCommApothem g) =
      -((-( ((kleinHomeomorph z : ℂ).re - hyperbolicCommApothem g) /
        (1 + (kleinHomeomorph z : ℂ).re * Real.tanh (-d)))) *
        (Complex.normSq (u : ℂ) + 1)) / 2 := by
    field_simp
  linarith

private theorem rotated_vertices_on_canonicalSideGeodesic (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) :
    ∃ L : ℝ, 0 < L ∧
      ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) •
          hyperbolicCommVertex g i = geodesicLine (canonicalSideGeodesic g) (-L) ∧
      ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) •
          hyperbolicCommVertex g (i + 1) = geodesicLine (canonicalSideGeodesic g) L := by
  set α := commHalfAngle g; set Rk := hyperbolicCommKleinRadius g
  set x0 := hyperbolicCommApothem g; set y0 := Rk * Real.sin α; set d := hyperbolicCommHalfShift g
  have hy0 : 0 < y0 := mul_pos (hyperbolicCommKleinRadius_pos hg) (commHalfAngle_bounds hg).2.2.1
  have hcosh_sq : Real.cosh d ^ 2 * (1 - x0 ^ 2) = 1 := by
    have ht : Real.sinh d = Real.cosh d * x0 := by
      dsimp only [d, x0]; rw [← tanh_halfShift hg, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos _).ne']
    have ht2 : Real.sinh d ^ 2 = Real.cosh d ^ 2 * x0 ^ 2 := by rw [ht]; ring
    linarith [Real.cosh_sq_sub_sinh_sq d]
  have hyc_lt : y0 * Real.cosh d < 1 := by
    have hpyth : x0 ^ 2 + y0 ^ 2 = Rk ^ 2 := by
      change (Rk * Real.cos α) ^ 2 + (Rk * Real.sin α) ^ 2 = Rk ^ 2
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hRk1 : Rk ^ 2 < 1 := by
      nlinarith [hyperbolicCommKleinRadius_pos hg, hyperbolicCommKleinRadius_lt_one hg]
    have : y0 ^ 2 * Real.cosh d ^ 2 < (1 - x0 ^ 2) * Real.cosh d ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos (Real.cosh_pos d) 2)
    nlinarith [mul_pos hy0 (Real.cosh_pos d)]
  set u := y0 * Real.cosh d
  have hu0 : 0 < u := mul_pos hy0 (Real.cosh_pos d)
  set L := (1 / 2) * Real.log ((1 + u) / (1 - u))
  have htL : Real.tanh L = u := tanh_half_log hu0 hyc_lt
  have hcd : Real.cosh d ≠ 0 := (Real.cosh_pos d).ne'
  refine ⟨L, mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))),
    ?_, ?_⟩
  · apply kleinHomeomorph.injective; apply Subtype.ext
    rw [coe_kleinHomeomorph_rotation_smul, coe_kleinHomeomorph_hyperbolicCommVertex,
      coe_kleinHomeomorph_canonicalSideGeodesic g hg (-L), Real.tanh_neg, htL,
      ← regularPolyParam_zero (4 * g) i, exp_neg_mid_mul_scaled_param g hg i 0]
    apply Complex.ext
    · rfl
    · simp only [Set.Icc.coe_zero, mul_zero, zero_sub, neg_mul, one_mul, u, y0, d]
      rw [neg_div, mul_div_cancel_right₀ _ hcd]
  · apply kleinHomeomorph.injective; apply Subtype.ext
    rw [coe_kleinHomeomorph_rotation_smul, coe_kleinHomeomorph_hyperbolicCommVertex,
      coe_kleinHomeomorph_canonicalSideGeodesic g hg L, htL,
      ← regularPolyParam_one (4 * g) i, exp_neg_mid_mul_scaled_param g hg i 1]
    apply Complex.ext
    · rfl
    · simp only [Set.Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, u, y0, d]
      rw [mul_div_cancel_right₀ _ hcd]

private theorem hyperbolicCommVertex_ne_succ (g : ℕ) [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    hyperbolicCommVertex g i ≠ hyperbolicCommVertex g (i + 1) := by
  obtain ⟨L, hL0, h1, h2⟩ := rotated_vertices_on_canonicalSideGeodesic g hg i
  intro heq; have := geodesicLine_injective _ (h1.symm.trans ((congrArg _ heq).trans h2)); linarith

private theorem leftHalfPlane_hyperbolicCommSide (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) :
    leftHalfPlane (geodesicBetween (hyperbolicCommVertex g i) (hyperbolicCommVertex g (i + 1))) =
      ((rotation (commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) •
        leftHalfPlane (canonicalSideGeodesic g) := by
  obtain ⟨L, hL0, h1, h2⟩ := rotated_vertices_on_canonicalSideGeodesic g hg i
  have hrot_inv : ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) =
      (((rotation (commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ := by
    rw [← QuotientGroup.mk_inv, rotation_inv]
  have hsub := leftHalfPlane_geodesicBetween_geodesicLine_of_lt (canonicalSideGeodesic g)
    (show -L < L by linarith)
  rw [← h1, ← h2, geodesicBetween_smul _ (hyperbolicCommVertex_ne_succ g hg i),
    ← smul_leftHalfPlane, hrot_inv] at hsub
  rw [← hsub, smul_inv_smul]

private theorem mem_leftHalfPlane_hyperbolicCommSide_iff (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) (z : ℍ) :
    z ∈ leftHalfPlane
        (geodesicBetween (hyperbolicCommVertex g i) (hyperbolicCommVertex g (i + 1))) ↔
      (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
        (kleinHomeomorph z : ℂ)).re < hyperbolicCommApothem g := by
  rw [leftHalfPlane_hyperbolicCommSide g hg i, Set.mem_smul_set_iff_inv_smul_mem,
    ← QuotientGroup.mk_inv, rotation_inv, mem_leftHalfPlane_iff]
  obtain ⟨κ, hκ, hre⟩ := exists_pos_canonicalSideGeodesic_inv_smul_re g hg
    (((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) • z)
  rw [hre, coe_kleinHomeomorph_rotation_smul]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hκ.le),
    fun h ↦ mul_neg_of_pos_of_neg hκ (sub_neg.mpr h)⟩

private theorem mem_closure_leftHalfPlane_hyperbolicCommSide_iff (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) (z : ℍ) :
    z ∈ closure (leftHalfPlane
        (geodesicBetween (hyperbolicCommVertex g i) (hyperbolicCommVertex g (i + 1)))) ↔
      (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
        (kleinHomeomorph z : ℂ)).re ≤ hyperbolicCommApothem g := by
  rw [leftHalfPlane_hyperbolicCommSide g hg i, closure_smul, Set.mem_smul_set_iff_inv_smul_mem,
    ← QuotientGroup.mk_inv, rotation_inv, mem_closure_leftHalfPlane_iff]
  obtain ⟨κ, hκ, hre⟩ := exists_pos_canonicalSideGeodesic_inv_smul_re g hg
    (((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) • z)
  rw [hre, coe_kleinHomeomorph_rotation_smul]
  exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hκ),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr h)⟩

/-- Regular hyperbolic `4g`-gon centred at `I`, with all interior angles equal to `π / (2g)`. -/
def hyperbolicCommPolygon (g : ℕ) [NeZero g] (hg : 2 ≤ g) : CompactConvexPolygon (4 * g) where
  three_le := by omega
  vertex := hyperbolicCommVertex g
  vertex_mem_leftHalfPlane i j hji hji1 := by
    rw [mem_leftHalfPlane_hyperbolicCommSide_iff g hg i, coe_kleinHomeomorph_hyperbolicCommVertex,
      regularPolyVertex_eq, Complex.real_smul]
    set d : ℕ := (j - i).val
    have hd_ge2 : 2 ≤ d := by
      have hd0 : d ≠ 0 := fun h ↦ hji (sub_eq_zero.mp (Fin.ext h))
      have hd1 : d ≠ 1 := fun h ↦ hji1 <| eq_add_of_sub_eq' <|
        Fin.ext (h.trans (fin_one_val hg).symm)
      omega
    have hd_lt : d < 4 * g := (j - i).isLt
    have hmod : ((j.val : ℤ) - (i.val : ℤ)) = (d : ℤ) ∨
        ((j.val : ℤ) - (i.val : ℤ)) = (d : ℤ) - (4 * g : ℤ) := by
      have hsub : d = (j.val + (4 * g - i.val)) % (4 * g) := by
        change (j - i).val = _; rw [Fin.val_sub, Nat.add_comm]
      by_cases hle : i.val ≤ j.val
      · left; have : d = j.val - i.val := by
          rw [hsub, show j.val + (4 * g - i.val) = (j.val - i.val) + 4 * g by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · right; have : d = j.val + 4 * g - i.val := by
          rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
        omega
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
          ((hyperbolicCommKleinRadius g : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℝ) / ((4 * g : ℕ) : ℂ))) =
        (hyperbolicCommKleinRadius g : ℂ) *
          Complex.exp (((((2 * (d : ℝ) - 1) * commHalfAngle g : ℝ) : ℂ)) * Complex.I) := by
      rw [← mul_left_comm, ← Complex.exp_add]; congr 1
      rcases hmod with h | h
      · have hC : (j.val : ℂ) = (i.val : ℂ) + (d : ℂ) := by
          have : (j.val : ℂ) - (i.val : ℂ) = (d : ℂ) := by exact_mod_cast h
          linear_combination this
        congr 1; rw [commSideMidHalfAngle, commHalfAngle]; push_cast; rw [hC]; field_simp; ring
      · have hC : (j.val : ℂ) = (i.val : ℂ) + (d : ℂ) - 4 * (g : ℂ) := by
          have : (j.val : ℂ) - (i.val : ℂ) = (d : ℂ) - 4 * (g : ℂ) := by exact_mod_cast h
          linear_combination this
        rw [show 2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I +
          2 * Real.pi * Complex.I * (j.val : ℝ) / ((4 * g : ℕ) : ℂ) =
          ((((2 * (d : ℝ) - 1) * commHalfAngle g : ℝ) : ℂ)) * Complex.I -
            2 * Real.pi * Complex.I by
          rw [commSideMidHalfAngle, commHalfAngle]; push_cast; rw [hC]; field_simp; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hexp, re_mul_exp_ofReal_mul_I, hyperbolicCommApothem]
    refine mul_lt_mul_of_pos_left ?_ (hyperbolicCommKleinRadius_pos hg)
    set θ := (2 * (d : ℝ) - 1) * commHalfAngle g
    have hα := (commHalfAngle_bounds hg).1
    have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
    have hd_le : (d : ℝ) ≤ 4 * (g : ℝ) - 1 := by
      have h1 : (d : ℝ) ≤ ((4 * g - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show d ≤ 4 * g - 1 by omega)
      rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; exact h1
    have h4g : 4 * (g : ℝ) * commHalfAngle g = π := by
      have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
      rw [commHalfAngle]; field_simp [hgpos.ne']
    rcases le_total θ π with hle | hge
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hα.le hle (by dsimp [θ]; nlinarith)
    · rw [← Real.cos_two_pi_sub θ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hα.le (by linarith) (by dsimp [θ]; nlinarith)

@[simp] theorem hyperbolicCommPolygon_vertex (g : ℕ) [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g)) :
    (hyperbolicCommPolygon g hg).vertex k = hyperbolicCommVertex g k := by rfl

/-- Every interior angle of `hyperbolicCommPolygon g hg` equals `π / (2 * g)`. -/
theorem hyperbolicCommPolygon_interiorAngle (g : ℕ) [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g)) :
    (hyperbolicCommPolygon g hg).interiorAngle k = π / (2 * (g : ℝ)) := by
  set P := hyperbolicCommPolygon g hg; set α := commHalfAngle g
  have hrot_k := rotation_smul_hyperbolicCommVertex g 0 k
  have hrot_km1 := rotation_smul_hyperbolicCommVertex g (-1) k
  have hrot_kp1 := rotation_smul_hyperbolicCommVertex g 1 k
  simp only [zero_add, add_comm (-1 : Fin (4 * g)), ← sub_eq_add_neg, add_comm (1 : Fin (4 * g))]
    at hrot_k hrot_km1 hrot_kp1
  have hne01 : hyperbolicCommVertex g 0 ≠ hyperbolicCommVertex g 1 := by
    simpa using hyperbolicCommVertex_ne_succ g hg 0
  have hne0m1 : hyperbolicCommVertex g 0 ≠ hyperbolicCommVertex g (-1) := fun h ↦ by
    have := hyperbolicCommVertex_ne_succ g hg (-1)
    simp only [neg_add_cancel] at this; exact this h.symm
  rw [CompactConvexPolygon.interiorAngle_def, hyperbolicCommPolygon_vertex,
    hyperbolicCommPolygon_vertex, hyperbolicCommPolygon_vertex, ← hrot_k, ← hrot_km1, ← hrot_kp1,
    interiorAngle_smul _ hne0m1 hne01, UpperHalfPlane.interiorAngle_comm]
  set R := hyperbolicCommRadius g; set v0 := hyperbolicCommVertex g 0
  set v1 := hyperbolicCommVertex g 1; set vm1 := hyperbolicCommVertex g (-1)
  have hR0 : 0 < R := hyperbolicCommRadius_pos hg
  have hv0 : v0 = geodesicLine 1 R := by simp [v0, R, hyperbolicCommVertex]
  have hKv1 : (kleinHomeomorph v1 : ℂ) =
      (hyperbolicCommKleinRadius g : ℂ) * Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
    rw [coe_kleinHomeomorph_hyperbolicCommVertex, regularPolyVertex_eq, Complex.real_smul,
      fin_one_val hg]
    congr 2; rw [show α = π / (4 * (g : ℝ)) from rfl]; push_cast; ring
  have hKvm1 : (kleinHomeomorph vm1 : ℂ) =
      (hyperbolicCommKleinRadius g : ℂ) * Complex.exp (((-(2 * α) : ℝ) : ℂ) * Complex.I) := by
    rw [coe_kleinHomeomorph_hyperbolicCommVertex, regularPolyVertex_eq, Complex.real_smul,
      fin_neg_one_val hg, Nat.cast_sub (by omega : 1 ≤ 4 * g)]
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    rw [show 2 * Real.pi * Complex.I * (((4 * g : ℕ) : ℝ) - (1 : ℕ) : ℝ) / ((4 * g : ℕ) : ℂ) =
      ((-(2 * α) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
      rw [show α = π / (4 * (g : ℝ)) from rfl]; push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hvm1_K_re : (kleinHomeomorph vm1 : ℂ).re =
      hyperbolicCommKleinRadius g * Real.cos (2 * α) := by
    rw [hKvm1, re_mul_exp_ofReal_mul_I, Real.cos_neg]
  have hvm1_K_im : (kleinHomeomorph vm1 : ℂ).im =
      -(hyperbolicCommKleinRadius g * Real.sin (2 * α)) := by
    rw [hKvm1, im_mul_exp_ofReal_mul_I, Real.sin_neg, mul_neg]
  have hsin2α : 0 < Real.sin (2 * α) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(commHalfAngle_bounds hg).1])
    (by linarith [(commHalfAngle_bounds hg).2.1, Real.pi_pos])
  have hvm1_re_pos : 0 < vm1.re := by
    have h1 := kleinHomeomorph_im vm1; rw [hvm1_K_im] at h1
    have hns := normSq_add_one_pos vm1
    have hneg : -2 * vm1.re < 0 :=
      (div_neg_iff.mp (by nlinarith [hyperbolicCommKleinRadius_pos hg] :
        -2 * vm1.re / (Complex.normSq (vm1 : ℂ) + 1) < 0)).resolve_left
        (fun ⟨_, h⟩ ↦ hns.not_ge h.le) |>.1
    linarith
  have hv1_eq : v1 = hyperbolicCommVertex g (0 + 1) := by simp [v1]
  have hI_left : UpperHalfPlane.I ∈ leftHalfPlane (geodesicBetween v0 v1) := by
    rw [hv1_eq]
    change UpperHalfPlane.I ∈ leftHalfPlane (geodesicBetween (hyperbolicCommVertex g 0) _)
    rw [mem_leftHalfPlane_hyperbolicCommSide_iff g hg 0, coe_kleinHomeomorph_I, mul_zero,
      Complex.zero_re]
    exact (hyperbolicCommApothem_bounds hg).1
  have hvm1_left_side : vm1 ∈ leftHalfPlane (geodesicBetween v0 v1) := by
    have h := P.vertex_mem_leftHalfPlane 0 (-1)
      (fun h ↦ by
        have := congrArg Fin.val h; rw [fin_neg_one_val hg] at this; change _ = 0 at this; omega)
      (fun h ↦ by
        have := congrArg Fin.val h
        rw [zero_add, fin_neg_one_val hg, fin_one_val hg] at this; omega)
    simpa [P, v0, v1, vm1] using h
  have hI_ne_v0 : UpperHalfPlane.I ≠ v0 := fun h ↦
    hR0.ne (geodesicLine_injective 1
      ((by rw [geodesicLine_zero, one_smul] : geodesicLine 1 0 = _).trans (h.trans hv0)))
  have hvm1_left_axis : vm1 ∈ leftHalfPlane (geodesicBetween v0 UpperHalfPlane.I) := by
    rw [geodesicBetween_swap hI_ne_v0, leftHalfPlane_mul_pslS, rightHalfPlane_mul_dilation, hv0,
      geodesicBetween_I_geodesicLine_one hR0, rightHalfPlane_one]
    exact hvm1_re_pos
  have hadd := interiorAngle_add hI_left hvm1_left_side hvm1_left_axis
  have hrefl_vm1 : geodesicReflection 1 vm1 = v1 := by
    apply kleinHomeomorph.injective; apply Subtype.ext
    have hre : (geodesicReflection 1 vm1).re = -vm1.re := by
      rw [geodesicReflection_one]; exact imaginaryAxisReflection_re vm1
    have him : (geodesicReflection 1 vm1).im = vm1.im := by
      rw [geodesicReflection_one]; exact imaginaryAxisReflection_im vm1
    have hns : Complex.normSq ((geodesicReflection 1 vm1 : ℍ) : ℂ) =
        Complex.normSq (vm1 : ℂ) := by
      rw [Complex.normSq_apply, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
      ring
    apply Complex.ext
    · rw [kleinHomeomorph_re, hns, ← kleinHomeomorph_re, hvm1_K_re, hKv1, re_mul_exp_ofReal_mul_I]
    · rw [kleinHomeomorph_im, hns, hre,
        show -2 * -vm1.re / (Complex.normSq (vm1 : ℂ) + 1) =
          -(-2 * vm1.re / (Complex.normSq (vm1 : ℂ) + 1)) by ring,
        ← kleinHomeomorph_im, hvm1_K_im, neg_neg, hKv1, im_mul_exp_ofReal_mul_I]
  have hsymm : UpperHalfPlane.interiorAngle v0 v1 UpperHalfPlane.I =
      UpperHalfPlane.interiorAngle v0 vm1 UpperHalfPlane.I := by
    have h := vertexAngle_extGeodesicReflection 1 (p := .inl v0) (q := .inl vm1)
      (r := .inl UpperHalfPlane.I) (by simp [hne0m1]) (by simp [hI_ne_v0.symm])
    have hv0f : geodesicReflection 1 v0 = v0 := by
      rw [hv0]; exact geodesicReflection_geodesicLine 1 R
    have hIf : geodesicReflection 1 UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [← (by rw [geodesicLine_zero, one_smul] : geodesicLine 1 0 = UpperHalfPlane.I)]
      exact geodesicReflection_geodesicLine 1 0
    simpa only [extGeodesicReflection_inl, hv0f, hrefl_vm1, hIf, vertexAngle_inl_inl_inl] using h
  have hhalf : UpperHalfPlane.interiorAngle v0 vm1 UpperHalfPlane.I = α := by
    rw [hv0, interiorAngle_geodesicLine_one_I hR0 hvm1_re_pos]
    set t := Real.exp R
    have ht0 : 0 < t := Real.exp_pos R
    have hsin0 : Real.sin α ≠ 0 := (commHalfAngle_bounds hg).2.2.1.ne'
    have hcos0 : Real.cos α ≠ 0 := (commHalfAngle_bounds hg).2.2.2.ne'
    have hRk_t : hyperbolicCommKleinRadius g = (t ^ 2 - 1) / (t ^ 2 + 1) := tanh_eq_exp_sq R
    have hcosh' : (t ^ 2 + 1) * Real.sin α ^ 2 = 2 * t * Real.cos α ^ 2 := by
      have h := (radius_identities hg).1; rw [Real.cosh_eq, Real.exp_neg] at h
      change (t + t⁻¹) / 2 = Real.cos α ^ 2 / Real.sin α ^ 2 at h
      field_simp [ht0.ne', hsin0] at h; linarith
    have hu_lt1 : 1 - (kleinHomeomorph vm1 : ℂ).re ≠ 0 := by
      have : |(kleinHomeomorph vm1 : ℂ).re| < 1 :=
        (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp (kleinHomeomorph vm1).property)
      linarith [(abs_lt.mp this).2]
    have hvm1_ns : Complex.normSq (vm1 : ℂ) =
        (1 + (kleinHomeomorph vm1 : ℂ).re) / (1 - (kleinHomeomorph vm1 : ℂ).re) := by
      have hu := kleinHomeomorph_re vm1; have hns := (normSq_add_one_pos vm1).ne'
      have hden : 1 - (Complex.normSq (vm1 : ℂ) - 1) / (Complex.normSq (vm1 : ℂ) + 1) ≠ 0 := by
        rw [← hu]; exact hu_lt1
      rw [hu]; field_simp; ring
    have hvm1_re_eq : vm1.re =
        -(kleinHomeomorph vm1 : ℂ).im / (1 - (kleinHomeomorph vm1 : ℂ).re) := by
      have hw := kleinHomeomorph_im vm1; have hu := kleinHomeomorph_re vm1
      have hns := (normSq_add_one_pos vm1).ne'
      have hden : 1 - (Complex.normSq (vm1 : ℂ) - 1) / (Complex.normSq (vm1 : ℂ) + 1) ≠ 0 := by
        rw [← hu]; exact hu_lt1
      rw [hw, hu]; field_simp; ring
    have hc_eq : UpperHalfPlane.circleCenter (geodesicLine 1 R) vm1 =
        -(t * Real.cos α / Real.sin α) := by
      rw [UpperHalfPlane.circleCenter_def, hvm1_ns, hvm1_re_eq,
        show Complex.normSq ((geodesicLine 1 R : ℍ) : ℂ) = t ^ 2 by
          rw [geodesicLine_one_apply]; simp [Complex.normSq_apply, t, sq],
        show (geodesicLine 1 R).re = 0 by rw [geodesicLine_one_apply]; rfl, sub_zero]
      have hRk0 : hyperbolicCommKleinRadius g ≠ 0 := (hyperbolicCommKleinRadius_pos hg).ne'
      have h1Rk0 : 1 - hyperbolicCommKleinRadius g ≠ 0 := by
        linarith [hyperbolicCommKleinRadius_lt_one hg]
      have ht2p : t ^ 2 + 1 ≠ 0 := by positivity
      have h1Rk : 1 - hyperbolicCommKleinRadius g = 2 / (t ^ 2 + 1) := by
        rw [hRk_t]; field_simp; ring
      have ht2 : t ^ 2 = (1 + hyperbolicCommKleinRadius g) / (1 - hyperbolicCommKleinRadius g) := by
        rw [hRk_t]; field_simp; ring
      have hstep1 :
          ((1 + (kleinHomeomorph vm1 : ℂ).re) / (1 - (kleinHomeomorph vm1 : ℂ).re) - t ^ 2) /
            (2 * (-(kleinHomeomorph vm1 : ℂ).im / (1 - (kleinHomeomorph vm1 : ℂ).re))) =
          -(Real.sin α / (Real.cos α * (1 - hyperbolicCommKleinRadius g))) := by
        rw [ht2, hvm1_K_re, hvm1_K_im, Real.cos_two_mul', Real.sin_two_mul]
        have h1u : 1 - hyperbolicCommKleinRadius g * (Real.cos α ^ 2 - Real.sin α ^ 2) ≠ 0 := by
          rw [← Real.cos_two_mul', ← hvm1_K_re]; exact hu_lt1
        have hcsq : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq α]
        field_simp; rw [hcsq]; ring
      rw [hstep1, h1Rk]; field_simp; linear_combination -hcosh'
    rw [hc_eq,
      show Complex.normSq ((geodesicLine 1 R : ℍ) - (-(t * Real.cos α / Real.sin α) : ℝ)) =
        (t / Real.sin α) ^ 2 by
        rw [geodesicLine_one_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero, zero_sub, neg_neg]
        field_simp [t]; nlinarith [Real.sin_sq_add_cos_sq α],
      Real.sqrt_sq (div_pos ht0 (commHalfAngle_bounds hg).2.2.1).le,
      show -(t * Real.cos α / Real.sin α) / (t / Real.sin α) = -Real.cos α by field_simp,
      Real.arccos_neg, Real.arccos_cos (commHalfAngle_bounds hg).1.le
        ((commHalfAngle_bounds hg).2.1.trans (by linarith [Real.pi_pos]))]
    ring
  rw [hadd, hsymm, hhalf, UpperHalfPlane.interiorAngle_comm v0 vm1 UpperHalfPlane.I, hhalf]
  change α + α = π / (2 * (g : ℝ)); rw [show α = π / (4 * (g : ℝ)) from rfl]; ring

/-- In Beltrami–Klein coordinates, the carrier of `hyperbolicCommPolygon g hg` is the scaled
Euclidean regular `4g`-gon `(hyperbolicCommKleinRadius g) • regularPolygon (4 * g)`. -/
theorem hyperbolicCommPolygon_carrier_klein (g : ℕ) [NeZero g] (hg : 2 ≤ g) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' (hyperbolicCommPolygon g hg).carrier =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolygon (4 * g) := by
  set P := hyperbolicCommPolygon g hg; set Rk := hyperbolicCommKleinRadius g
  have hRk0 : 0 < Rk := hyperbolicCommKleinRadius_pos hg
  have hRk1 : Rk < 1 := hyperbolicCommKleinRadius_lt_one hg
  have hmem_iff : ∀ z : ℍ, z ∈ P.carrier ↔ ∀ i : Fin (4 * g),
      (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) *
        (kleinHomeomorph z : ℂ)).re ≤ hyperbolicCommApothem g := fun z ↦ by
    rw [CompactConvexPolygon.carrier_def, Set.mem_iInter]
    exact forall_congr' fun i ↦ mem_closure_leftHalfPlane_hyperbolicCommSide_iff g hg i z
  set V : Set ℂ := Set.range fun k : Fin (4 * g) ↦ (Rk : ℝ) • regularPolyVertex (4 * g) k
  have hscale_hull : (Rk : ℝ) • regularPolygon (4 * g) = convexHull ℝ V := by
    rw [regularPolygon_eq]
    exact (LinearMap.image_convexHull (LinearMap.lsmul ℝ ℂ Rk) _).trans
      (by rw [← Set.range_comp]; rfl)
  ext p; constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only; have hle := (hmem_iff z).mp hz; rw [hscale_hull]
    set q : ℂ := (kleinHomeomorph z : ℂ); set H := convexHull ℝ V
    have h0_mem : (0 : ℂ) ∈ H := by
      have h2g : 2 * g < 4 * g := by omega
      have hmid : (1 / 2 : ℝ) • ((Rk : ℝ) • regularPolyVertex (4 * g) 0) +
          (1 / 2 : ℝ) • ((Rk : ℝ) • regularPolyVertex (4 * g) ⟨2 * g, h2g⟩) = 0 := by
        rw [regularPolyVertex_eq, regularPolyVertex_eq]
        have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show 2 * Real.pi * Complex.I * ((2 * g : ℕ) : ℝ) / ((4 * g : ℕ) : ℂ) =
          Real.pi * Complex.I by push_cast; field_simp; ring]
        simp [Complex.exp_pi_mul_I]
      rw [← hmid]
      exact (convex_convexHull ℝ V) (subset_convexHull ℝ V ⟨0, rfl⟩)
        (subset_convexHull ℝ V ⟨⟨2 * g, h2g⟩, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    by_cases hq0 : q = 0
    · rwa [hq0]
    set r := ‖q‖; have hr0 : 0 < r := norm_pos_iff.mpr hq0
    set θ := if 0 ≤ q.arg then q.arg else q.arg + 2 * π
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg q]
    have hθ2pi : θ < 2 * π := by
      dsimp [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi q, Real.pi_pos]
      · linarith
    have hq_polar : q = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I q
      dsimp [θ]; split_ifs with h
      · exact h1.symm
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact h1.symm
    set α := commHalfAngle g; set δ := 2 * α
    obtain ⟨hα0, hα8, hsα, hcα⟩ := commHalfAngle_bounds hg
    have hαs : Real.sin α ≠ 0 := hsα.ne'; have hαc : Real.cos α ≠ 0 := hcα.ne'
    have hδ0 : 0 < δ := by linarith
    set idx := Nat.floor (θ / δ)
    have hidx_lt : idx < 4 * g := by
      rw [Nat.floor_lt (div_nonneg hθ0 hδ0.le), div_lt_iff₀ hδ0]
      have h4g : (4 * g : ℕ) * δ = 2 * π := by
        dsimp [δ, α]; rw [commHalfAngle]
        have : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      linarith
    set i : Fin (4 * g) := ⟨idx, hidx_lt⟩; set β := θ - (idx : ℝ) * δ
    have hβ0 : 0 ≤ β := by
      linarith [(le_div_iff₀ hδ0).mp (Nat.floor_le (div_nonneg hθ0 hδ0.le))]
    have hβδ : β ≤ δ := by
      linarith [(div_le_iff₀ hδ0).mp (Nat.lt_floor_add_one (θ / δ)).le]
    set eRot := Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I)
    set q' := eRot * q
    have hq' : q' = (r : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) := by
      rw [show q' = eRot * q from rfl, hq_polar, ← mul_left_comm, ← Complex.exp_add]
      congr 2; rw [show θ = (idx : ℝ) * δ + β by linarith]; dsimp [i, δ, α]
      rw [commSideMidHalfAngle, commHalfAngle]; push_cast; ring
    have hq'_re : q'.re = r * Real.cos (β - α) := by rw [hq', re_mul_exp_ofReal_mul_I]
    have hq'_im : q'.im = r * Real.sin (β - α) := by rw [hq', im_mul_exp_ofReal_mul_I]
    set x0 := hyperbolicCommApothem g; set y0 := Rk * Real.sin α
    have hx0 : 0 < x0 := (hyperbolicCommApothem_bounds hg).1
    have hy0 : 0 < y0 := mul_pos hRk0 hsα
    set a := (q'.re / x0 - q'.im / y0) / 2; set b := (q'.re / x0 + q'.im / y0) / 2
    have ha0 : 0 ≤ a := by
      dsimp [a]; rw [hq'_re, hq'_im]
      have hsin := Real.sin_sub α (β - α); rw [show α - (β - α) = 2 * α - β by ring] at hsin
      have hdiff : r * Real.cos (β - α) / x0 - r * Real.sin (β - α) / y0 =
          r * Real.sin (2 * α - β) / (Rk * Real.sin α * Real.cos α) := by
        change r * Real.cos (β - α) / (Rk * Real.cos α) -
          r * Real.sin (β - α) / (Rk * Real.sin α) = _
        rw [hsin]; field_simp [hRk0.ne', hαs, hαc]
      rw [hdiff]
      exact div_nonneg (div_nonneg (mul_nonneg hr0.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))
        (by positivity)) (by norm_num)
    have hb0 : 0 ≤ b := by
      dsimp [b]; rw [hq'_re, hq'_im]
      have hsin := Real.sin_add α (β - α); rw [show α + (β - α) = β by ring] at hsin
      have hsum : r * Real.cos (β - α) / x0 + r * Real.sin (β - α) / y0 =
          r * Real.sin β / (Rk * Real.sin α * Real.cos α) := by
        change r * Real.cos (β - α) / (Rk * Real.cos α) +
          r * Real.sin (β - α) / (Rk * Real.sin α) = _
        rw [hsin]; field_simp [hRk0.ne', hαs, hαc]
      rw [hsum]
      exact div_nonneg (div_nonneg (mul_nonneg hr0.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos])))
        (by positivity)) (by norm_num)
    have hab1 : a + b ≤ 1 := by
      rw [show a + b = q'.re / x0 by dsimp [a, b]; ring, div_le_one hx0]; exact hle i
    have hq_comb : q = a • ((Rk : ℝ) • regularPolyVertex (4 * g) i) +
        b • ((Rk : ℝ) • regularPolyVertex (4 * g) (i + 1)) := by
      have hu' : eRot * ((Rk : ℝ) • regularPolyVertex (4 * g) i) = ⟨x0, -y0⟩ := by
        have h := exp_neg_mid_mul_scaled_param g hg i 0
        rw [regularPolyParam_zero] at h; simpa [eRot, x0, y0] using h
      have hv' : eRot * ((Rk : ℝ) • regularPolyVertex (4 * g) (i + 1)) = ⟨x0, y0⟩ := by
        have h := exp_neg_mid_mul_scaled_param g hg i 1
        rw [regularPolyParam_one] at h
        have h1 : (2 * ((1 : I) : ℝ) - 1) = 1 := by norm_num
        rw [h1, one_mul] at h; exact h
      apply mul_left_cancel₀ (Complex.exp_ne_zero _); change q' = eRot * _
      rw [mul_add, mul_smul_comm a eRot, mul_smul_comm b eRot, hu', hv']
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]; dsimp [a, b]
        field_simp [hx0.ne']; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]; dsimp [a, b]
        field_simp [hy0.ne']; ring
    by_cases hab0 : a + b = 0
    · rw [hq_comb, show a = 0 by linarith, show b = 0 by linarith, zero_smul, zero_smul, add_zero]
      exact h0_mem
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
      set m := (a / (a + b)) • ((Rk : ℝ) • regularPolyVertex (4 * g) i) +
          (b / (a + b)) • ((Rk : ℝ) • regularPolyVertex (4 * g) (i + 1))
      have hm : m ∈ H := (convex_convexHull ℝ V) (subset_convexHull ℝ V ⟨i, rfl⟩)
        (subset_convexHull ℝ V ⟨i + 1, rfl⟩) (div_nonneg ha0 hab_pos.le)
        (div_nonneg hb0 hab_pos.le) (by field_simp [hab0])
      rw [show q = (1 - (a + b)) • (0 : ℂ) + (a + b) • m by
        rw [smul_zero, zero_add, hq_comb]; dsimp [m]
        have habC : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hab0
        push_cast; field_simp [habC]]
      exact (convex_convexHull ℝ V) h0_mem hm (by linarith) hab_pos.le (by ring)
  · intro hp; rw [hscale_hull] at hp
    have hp_ball : p ∈ Metric.ball (0 : ℂ) 1 :=
      (convexHull_min (by rintro _ ⟨k, rfl⟩; rw [mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg hRk0.le, norm_regularPolyVertex (4 * g) k, mul_one]; exact hRk1)
        (convex_ball (0 : ℂ) 1)) hp
    refine ⟨kleinHomeomorph.symm ⟨p, hp_ball⟩, (hmem_iff _).mpr fun i ↦ ?_,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨p, hp_ball⟩)⟩
    rw [congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨p, hp_ball⟩)]
    set S : Set ℂ := {q : ℂ |
      (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) * q).re ≤
        hyperbolicCommApothem g}
    refine convexHull_min (s := V) (t := S) ?_ (fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_) hp
    · rintro _ ⟨k, rfl⟩
      change (Complex.exp _ * ((Rk : ℝ) • regularPolyVertex (4 * g) k)).re ≤
        hyperbolicCommApothem g
      rw [← coe_kleinHomeomorph_hyperbolicCommVertex]
      have hk := P.vertex_mem_carrier k; rw [CompactConvexPolygon.carrier_def, Set.mem_iInter] at hk
      exact (mem_closure_leftHalfPlane_hyperbolicCommSide_iff g hg i _).mp (hk i)
    · simp only [S, Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
      rw [mul_add, Complex.add_re, Complex.real_smul, Complex.real_smul,
        mul_left_comm _ (a : ℂ), mul_left_comm _ (b : ℂ), Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      calc a * (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) * q₁).re +
            b * (Complex.exp (2 * ((-commSideMidHalfAngle g i : ℝ) : ℂ) * Complex.I) * q₂).re
          ≤ a * hyperbolicCommApothem g + b * hyperbolicCommApothem g :=
            add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
        _ = hyperbolicCommApothem g := by linear_combination hyperbolicCommApothem g * hab

theorem hyperbolicCommPolygon_side_klein (g : ℕ) [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' (hyperbolicCommPolygon g hg).side i =
      (fun t : I ↦ (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) ''
        Set.univ := by
  rw [CompactConvexPolygon.side_def, hyperbolicCommPolygon_vertex, hyperbolicCommPolygon_vertex,
    kleinHomeomorph_image_geodesicSegment, coe_kleinHomeomorph_hyperbolicCommVertex,
    coe_kleinHomeomorph_hyperbolicCommVertex]
  ext p; simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨⟨b, ⟨hb, by linarith⟩⟩, ?_⟩
    rw [regularPolyParam_eq, smul_add, smul_comm (hyperbolicCommKleinRadius g : ℝ) (1 - b),
      smul_comm (hyperbolicCommKleinRadius g : ℝ) b, show 1 - b = a by linarith]
  · rintro ⟨t, rfl⟩
    refine ⟨1 - t.val, t.val, sub_nonneg.mpr t.property.2, t.property.1, sub_add_cancel 1 t.val, ?_⟩
    rw [regularPolyParam_eq, smul_add, smul_comm (hyperbolicCommKleinRadius g : ℝ) (1 - t.val),
      smul_comm (hyperbolicCommKleinRadius g : ℝ) t.val]

end RegularHyperbolicPolygon

/-! ### Section 3: Commutator side pairing and single vertex cycle -/

section CommutatorSidePairing

/-- Explicit `PSL(2, ℝ)` side-pairing isometry carrying side `i` onto side `commPair g i`. -/
def hyperbolicCommSideMap (g : ℕ) (i : Fin (4 * g)) : PSL(2, ℝ) :=
  ((rotation (commSideMidHalfAngle g (commPair g i) - π / 2) : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((dilation (-(2 * hyperbolicCommHalfShift g)) : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ))

theorem hyperbolicCommSideMap_pair (g : ℕ) (i : Fin (4 * g)) :
    hyperbolicCommSideMap g (commPair g i) = (hyperbolicCommSideMap g i)⁻¹ := by
  rw [hyperbolicCommSideMap, hyperbolicCommSideMap, commPair_commPair,
    mul_inv_rev, mul_inv_rev, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_inv, rotation_inv, rotation_inv, dilation_inv, neg_neg, neg_neg,
    show commSideMidHalfAngle g i = (commSideMidHalfAngle g i - π / 2) + π / 2 by ring,
    show -(commSideMidHalfAngle g (commPair g i) - π / 2) =
      π / 2 + -commSideMidHalfAngle g (commPair g i) by ring,
    rotation_add, rotation_add, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    pslMk_rotation_pi_div_two, ← pslS_mul_dilation_mul_pslS (2 * hyperbolicCommHalfShift g)]
  group

theorem coe_kleinHomeomorph_hyperbolicCommSideMap_param (g : ℕ) [NeZero g] (hg : 2 ≤ g)
    (i : Fin (4 * g)) (t : I) {z : ℍ}
    (hz : (kleinHomeomorph z : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) i t) :
    (kleinHomeomorph (hyperbolicCommSideMap g i • z) : ℂ) =
      (hyperbolicCommKleinRadius g : ℝ) •
        regularPolyParam (4 * g) (commPair g i) (unitInterval.symm t) := by
  set x0 := hyperbolicCommApothem g
  set y0 := hyperbolicCommKleinRadius g * Real.sin (commHalfAngle g)
  set j := commPair g i
  obtain ⟨hx0, hx1⟩ := hyperbolicCommApothem_bounds hg
  obtain ⟨htanh, hcosh⟩ := tanh_and_cosh_neg_two_halfShift hg
  set u := ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) • z
  have hKu : (kleinHomeomorph u : ℂ) = ⟨x0, (2 * (t : ℝ) - 1) * y0⟩ := by
    rw [show u = ((rotation (-commSideMidHalfAngle g i) : SL(2, ℝ)) : PSL(2, ℝ)) • z from rfl,
      coe_kleinHomeomorph_rotation_smul, hz, exp_neg_mid_mul_scaled_param g hg i t]
  set w := ((dilation (-(2 * hyperbolicCommHalfShift g)) : SL(2, ℝ)) : PSL(2, ℝ)) • u
  have hKw : (kleinHomeomorph w : ℂ) = ⟨-x0, (2 * (t : ℝ) - 1) * y0⟩ := by
    have h1p : 1 + hyperbolicCommApothem g ^ 2 ≠ 0 := by positivity
    have h1m : 1 - hyperbolicCommApothem g ^ 2 ≠ 0 := by nlinarith
    have hden : 1 + hyperbolicCommApothem g *
        (-(2 * hyperbolicCommApothem g) / (1 + hyperbolicCommApothem g ^ 2)) =
        (1 - hyperbolicCommApothem g ^ 2) / (1 + hyperbolicCommApothem g ^ 2) := by
      field_simp; ring
    apply Complex.ext
    · rw [show w = _ from rfl, kleinHomeomorph_dilation_smul_re, hKu, htanh]
      dsimp only [x0]; rw [hden]; field_simp; ring
    · rw [show w = _ from rfl, kleinHomeomorph_dilation_smul_im, hKu, htanh, hcosh]
      dsimp only [x0]; rw [hden]; field_simp
  have hmap : hyperbolicCommSideMap g i • z =
      ((rotation (commSideMidHalfAngle g j - π / 2) : SL(2, ℝ)) : PSL(2, ℝ)) • w := by
    rw [hyperbolicCommSideMap, mul_smul, mul_smul]
  rw [hmap, coe_kleinHomeomorph_rotation_smul, hKw]
  have hrot_neg : Complex.exp (2 * ((commSideMidHalfAngle g j - π / 2 : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (2 * ((commSideMidHalfAngle g j : ℝ) : ℂ) * Complex.I) := by
    rw [show 2 * ((commSideMidHalfAngle g j - π / 2 : ℝ) : ℂ) * Complex.I =
      2 * ((commSideMidHalfAngle g j : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hsymm_pt : -⟨-x0, (2 * (t : ℝ) - 1) * y0⟩ =
      Complex.exp (2 * ((-commSideMidHalfAngle g j : ℝ) : ℂ) * Complex.I) *
        ((hyperbolicCommKleinRadius g : ℝ) • regularPolyParam (4 * g) j (unitInterval.symm t)) := by
    rw [exp_neg_mid_mul_scaled_param g hg j (unitInterval.symm t)]
    apply Complex.ext <;> simp [unitInterval.coe_symm_eq] <;> ring
  rw [hrot_neg, neg_mul, ← mul_neg, hsymm_pt, ← mul_assoc, ← Complex.exp_add,
    show 2 * ((commSideMidHalfAngle g j : ℝ) : ℂ) * Complex.I +
      2 * ((-commSideMidHalfAngle g j : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

/-- The commutator side pairing on `(hyperbolicCommPolygon g hg).toConvexPolygon`. -/
def hyperbolicCommPairing (g : ℕ) [NeZero g] (hg : 2 ≤ g) :
    (hyperbolicCommPolygon g hg).toConvexPolygon.SidePairing where
  pair := commPair g
  pair_pair := commPair_commPair g
  map := hyperbolicCommSideMap g
  map_pair := hyperbolicCommSideMap_pair g
  map_smul_vertex i := by
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex,
      Sum.smul_inl, Sum.inl.injEq]
    apply kleinHomeomorph.injective; apply Subtype.ext
    simpa [coe_kleinHomeomorph_hyperbolicCommVertex] using
      coe_kleinHomeomorph_hyperbolicCommSideMap_param g hg i 0 (z := hyperbolicCommVertex g i)
        (by rw [coe_kleinHomeomorph_hyperbolicCommVertex, regularPolyParam_zero])
  map_smul_vertex_add_one i := by
    simp only [CompactConvexPolygon.vertex_toConvexPolygon, hyperbolicCommPolygon_vertex,
      Sum.smul_inl, Sum.inl.injEq]
    apply kleinHomeomorph.injective; apply Subtype.ext
    simpa [coe_kleinHomeomorph_hyperbolicCommVertex] using
      coe_kleinHomeomorph_hyperbolicCommSideMap_param g hg i 1
        (z := hyperbolicCommVertex g (i + 1))
        (by rw [coe_kleinHomeomorph_hyperbolicCommVertex, regularPolyParam_one])

@[simp] theorem hyperbolicCommPairing_pair (g : ℕ) [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).pair i = commPair g i := by rfl

@[simp] theorem hyperbolicCommPairing_map (g : ℕ) [NeZero g] (hg : 2 ≤ g) (i : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).map i = hyperbolicCommSideMap g i := by rfl

private theorem hyperbolicCommPairing_next (g : ℕ) [NeZero g] (hg : 2 ≤ g) (j : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).next j = commNext g j := by
  rw [ConvexPolygon.SidePairing.next_apply, hyperbolicCommPairing_pair]; rfl

private def commOrbitStep (m : ℕ) : ℕ :=
  if m % 4 = 0 then m else if m % 4 = 1 then m + 2 else if m % 4 = 2 then m else m - 2

private theorem commNext_iterate_zero_val {g : ℕ} [NeZero g] {m : ℕ} (hm : m < 4 * g) :
    ((commNext g)^[m] 0).val = commOrbitStep m := by
  induction m with
  | zero => simp [commOrbitStep]
  | succ m ih =>
    rw [Function.iterate_succ_apply', commNext_val, ih (by omega)]
    have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod4 with h | h | h | h
    · have h1 : (m + 1) % 4 = 1 := by omega
      simp [commOrbitStep, h, h1]
    · have h1 : (m + 1) % 4 = 2 := by omega
      have h2 : (m + 2) % 4 = 3 := by omega
      simp [commOrbitStep, h, h1, h2]
    · have h1 : (m + 1) % 4 = 3 := by omega
      simp [commOrbitStep, h, h1]
    · have h1 : (m + 1) % 4 = 0 := by omega
      have h2 : (m - 2) % 4 = 1 := by omega
      simp [commOrbitStep, h, h1, h2, show m - 2 + 3 = m + 1 by omega, Nat.mod_eq_of_lt hm]

/-- All `4 * g` vertices form a single vertex cycle under `hyperbolicCommPairing g hg`. -/
theorem hyperbolicCommPairing_cycle_eq_univ (g : ℕ) [NeZero g] (hg : 2 ≤ g) (j : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).cycle j = Finset.univ := by
  set sp := hyperbolicCommPairing g hg
  have hnext_fn : (sp.next : Fin (4 * g) → Fin (4 * g)) = commNext g :=
    funext (hyperbolicCommPairing_next g hg)
  have hreach0 : ∀ k : Fin (4 * g), k ∈ sp.cycle 0 := fun k ↦ by
    rw [ConvexPolygon.SidePairing.mem_cycle_iff]
    refine ⟨commOrbitStep k.val, ?_⟩
    have hm : commOrbitStep k.val < 4 * g := by dsimp only [commOrbitStep]; split_ifs <;> omega
    apply Fin.ext
    rw [hnext_fn, commNext_iterate_zero_val hm]; dsimp only [commOrbitStep]; split_ifs <;> omega
  ext k; simp only [Finset.mem_univ, iff_true]
  rw [ConvexPolygon.SidePairing.mem_cycle_iff_sameCycle]
  exact ((ConvexPolygon.SidePairing.mem_cycle_iff_sameCycle sp 0 j).mp (hreach0 j)).symm.trans
    ((ConvexPolygon.SidePairing.mem_cycle_iff_sameCycle sp 0 k).mp (hreach0 k))

/-- The single vertex cycle has angle sum `2 * π`. -/
theorem hyperbolicCommPairing_cycleAngleSum (g : ℕ) [NeZero g] (hg : 2 ≤ g) (j : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).cycleAngleSum j = 2 * π := by
  rw [ConvexPolygon.SidePairing.cycleAngleSum_def, hyperbolicCommPairing_cycle_eq_univ g hg j]
  have hsum : ∑ i : Fin (4 * g), (hyperbolicCommPolygon g hg).toConvexPolygon.interiorAngle i =
      ∑ _i : Fin (4 * g), (π / (2 * (g : ℝ))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [CompactConvexPolygon.interiorAngle_toConvexPolygon,
        hyperbolicCommPolygon_interiorAngle g hg i]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp; ring

/-- The cycle transformation at every vertex has order `1`, hence equals `1`. -/
theorem hyperbolicCommPairing_orderOf_cycleMap (g : ℕ) [NeZero g] (hg : 2 ≤ g) (j : Fin (4 * g)) :
    orderOf ((hyperbolicCommPairing g hg).cycleMap j) = 1 :=
  (hyperbolicCommPairing g hg).orderOf_cycleMap_of_cycleAngleSum
    (CompactConvexPolygon.vertex_toConvexPolygon _ j)
    (t := 1) (by simp [hyperbolicCommPairing_cycleAngleSum g hg j])

theorem hyperbolicCommPairing_cycleMap_eq_one (g : ℕ) [NeZero g] (hg : 2 ≤ g) (j : Fin (4 * g)) :
    (hyperbolicCommPairing g hg).cycleMap j = 1 :=
  orderOf_eq_one_iff.mp (hyperbolicCommPairing_orderOf_cycleMap g hg j)

end CommutatorSidePairing

end TopologicalSpace
