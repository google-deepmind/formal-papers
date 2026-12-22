module

public import PaperLib.Dynamics.Teichmuller.MasurVeechVolume.ModularCone
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.NumberTheory.Modular

/-!
# Real Jacobian Determinant, Masur–Veech Torus Volume, and Cusp-Tail Volume

Real `4`-coordinate modular period chart `torusModularRealChart` and its block-triangular
Jacobian matrix `torusModularJacobianMatrix` of determinant `r ^ 3`, the canonical `±1`-fundamental
half-plane `torusUpperRightHalf`, the polar cone characterization of `torusUnitConeFundDomain`,
exact Masur–Veech cone and surface volumes `π ^ 2 / 12` and `π ^ 2 / 3`, the quadratic thin-part
cusp-tail volumes `π / 4 * ε ^ 2` and `π * ε ^ 2`, and concrete positive and negative witnesses.

## Main declarations

* `Dynamics.torusModularRealChart`, `Dynamics.torusModularJacobianMatrix`,
  `Dynamics.det_torusModularJacobianMatrix`, `Dynamics.hasFDerivAt_torusModularRealChart`,
  `Dynamics.det_fderiv_torusModularRealChart`.
* `Dynamics.torusUpperRightHalf`, `Dynamics.mem_torusUpperRightHalf_or_neg`,
  `Dynamics.not_mem_torusUpperRightHalf_and_neg`, `Dynamics.torusUnitConeFundDomain_eq_polarCone`.
* `Dynamics.volume_torusUnitConeFundDomain`, `Dynamics.measurableSet_torusUnitConeFundDomain`,
  `Dynamics.volume_torusUnitConeFundDomain_lt_top`, `Dynamics.torusMasurVeechConeVolume_eq`,
  `Dynamics.torusMasurVeechSurfaceVolume_eq`, `Dynamics.volumeReal_torusUnitConeFundDomain`,
  `Dynamics.four_mul_volumeReal_torusUnitConeFundDomain`.
* `Dynamics.torusCuspCone`, `Dynamics.volume_torusCuspCone`,
  `Dynamics.four_mul_volume_torusCuspCone`, `Dynamics.volumeReal_torusCuspCone`,
  `Dynamics.one_I_mem_torusUnitConeDomain`, `Dynamics.one_neg_I_not_mem_torusPeriodDomain`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Measure Set UpperHalfPlane ModularGroup
open scoped ENNReal NNReal Pointwise

namespace Dynamics

/-! ### Real Jacobian determinant, Masur–Veech torus volume, and cusp-tail volume -/

section VolumeAndCuspTail

/-- Real `4`-coordinate representation `(r, θ, u, v) ↦ (r cos θ, r sin θ, r u cos θ - r v sin θ,
r u sin θ + r v cos θ)` of the modular period chart `Ψ_tor(r, θ, u + i v)`. -/
def torusModularRealChart (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => x 0 * Real.cos (x 1)
  | 1 => x 0 * Real.sin (x 1)
  | 2 => x 0 * Real.cos (x 1) * x 2 - x 0 * Real.sin (x 1) * x 3
  | 3 => x 0 * Real.sin (x 1) * x 2 + x 0 * Real.cos (x 1) * x 3

/-- Definitional unfolding of `Dynamics.torusModularRealChart`. -/
theorem torusModularRealChart_def (x : Fin 4 → ℝ) :
    torusModularRealChart x = fun i ↦ match i with
      | 0 => x 0 * Real.cos (x 1)
      | 1 => x 0 * Real.sin (x 1)
      | 2 => x 0 * Real.cos (x 1) * x 2 - x 0 * Real.sin (x 1) * x 3
      | 3 => x 0 * Real.sin (x 1) * x 2 + x 0 * Real.cos (x 1) * x 3 :=
  rfl

/-- Explicit `4 × 4` real Jacobian matrix of `torusModularRealChart` at `x = (r, θ, u, v)`. -/
def torusModularJacobianMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ match i, j with
  | 0, 0 => Real.cos (x 1)
  | 0, 1 => -(x 0 * Real.sin (x 1))
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => Real.sin (x 1)
  | 1, 1 => x 0 * Real.cos (x 1)
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => Real.cos (x 1) * x 2 - Real.sin (x 1) * x 3
  | 2, 1 => -(x 0 * Real.sin (x 1) * x 2) - x 0 * Real.cos (x 1) * x 3
  | 2, 2 => x 0 * Real.cos (x 1)
  | 2, 3 => -(x 0 * Real.sin (x 1))
  | 3, 0 => Real.sin (x 1) * x 2 + Real.cos (x 1) * x 3
  | 3, 1 => x 0 * Real.cos (x 1) * x 2 - x 0 * Real.sin (x 1) * x 3
  | 3, 2 => x 0 * Real.sin (x 1)
  | 3, 3 => x 0 * Real.cos (x 1)

/-- Definitional unfolding of `Dynamics.torusModularJacobianMatrix`. -/
theorem torusModularJacobianMatrix_def (x : Fin 4 → ℝ) :
    torusModularJacobianMatrix x = fun i j ↦ match i, j with
      | 0, 0 => Real.cos (x 1)
      | 0, 1 => -(x 0 * Real.sin (x 1))
      | 0, 2 => 0
      | 0, 3 => 0
      | 1, 0 => Real.sin (x 1)
      | 1, 1 => x 0 * Real.cos (x 1)
      | 1, 2 => 0
      | 1, 3 => 0
      | 2, 0 => Real.cos (x 1) * x 2 - Real.sin (x 1) * x 3
      | 2, 1 => -(x 0 * Real.sin (x 1) * x 2) - x 0 * Real.cos (x 1) * x 3
      | 2, 2 => x 0 * Real.cos (x 1)
      | 2, 3 => -(x 0 * Real.sin (x 1))
      | 3, 0 => Real.sin (x 1) * x 2 + Real.cos (x 1) * x 3
      | 3, 1 => x 0 * Real.cos (x 1) * x 2 - x 0 * Real.sin (x 1) * x 3
      | 3, 2 => x 0 * Real.sin (x 1)
      | 3, 3 => x 0 * Real.cos (x 1) :=
  rfl

/-- The `4 × 4` block-triangular Jacobian matrix of modular coordinates has determinant `r ^ 3`. -/
@[simp, grind =]
theorem det_torusModularJacobianMatrix (x : Fin 4 → ℝ) :
    (torusModularJacobianMatrix x).det = (x 0) ^ 3 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    torusModularJacobianMatrix x (e (Sum.inl i)) (e (Sum.inl j))
  let C : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    torusModularJacobianMatrix x (e (Sum.inr i)) (e (Sum.inl j))
  let D : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    torusModularJacobianMatrix x (e (Sum.inr i)) (e (Sum.inr j))
  have hsub : (torusModularJacobianMatrix x).submatrix e e = fromBlocks A 0 C D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hA : A.det = x 0 := by
    rw [Matrix.det_fin_two]
    change Real.cos (x 1) * (x 0 * Real.cos (x 1)) -
      (-(x 0 * Real.sin (x 1))) * Real.sin (x 1) = x 0
    linear_combination (x 0) * Real.cos_sq_add_sin_sq (x 1)
  have hD : D.det = (x 0) ^ 2 := by
    rw [Matrix.det_fin_two]
    change (x 0 * Real.cos (x 1)) * (x 0 * Real.cos (x 1)) -
      (-(x 0 * Real.sin (x 1))) * (x 0 * Real.sin (x 1)) = (x 0) ^ 2
    linear_combination (x 0) ^ 2 * Real.cos_sq_add_sin_sq (x 1)
  have hdet : ((torusModularJacobianMatrix x).submatrix e e).det =
      (torusModularJacobianMatrix x).det := Matrix.det_submatrix_equiv_self e _
  rw [← hdet, hsub, Matrix.det_fromBlocks_zero₁₂, hA, hD]
  ring

/-- Fréchet derivative of `torusModularRealChart` at `x = (r, θ, u, v)`. -/
theorem hasFDerivAt_torusModularRealChart (x : Fin 4 → ℝ) :
    HasFDerivAt torusModularRealChart
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (torusModularJacobianMatrix x))) x := by
  let proj : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k
  have hp : ∀ k : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ ↦ y k) (proj k) x :=
    fun k ↦ (proj k).hasFDerivAt
  have hcos : HasFDerivAt (Real.cos ∘ fun y : Fin 4 → ℝ ↦ y 1)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin (x 1))).comp (proj 1)) x :=
    HasFDerivAt.comp x ((Real.hasDerivAt_cos (x 1)).hasFDerivAt) (hp 1)
  have hsin : HasFDerivAt (Real.sin ∘ fun y : Fin 4 → ℝ ↦ y 1)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos (x 1))).comp (proj 1)) x :=
    HasFDerivAt.comp x ((Real.hasDerivAt_sin (x 1)).hasFDerivAt) (hp 1)
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 * Real.cos (y 1))
      (x 0 • (((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin (x 1))).comp (proj 1)) +
        Real.cos (x 1) • proj 0) x := (hp 0).mul hcos
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 * Real.sin (y 1))
      (x 0 • (((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos (x 1))).comp (proj 1)) +
        Real.sin (x 1) • proj 0) x := (hp 0).mul hsin
  let L : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦
    (proj i).comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (torusModularJacobianMatrix x)))
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun y ↦ torusModularRealChart y i) (L i) x := by
    intro i; fin_cases i
    · refine h0.congr_fderiv ?_
      ext v
      simp [L, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_four, torusModularJacobianMatrix]
      ring
    · refine h1.congr_fderiv ?_
      ext v
      simp [L, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_four, torusModularJacobianMatrix]
      ring
    · refine ((h0.mul (hp 2)).sub (h1.mul (hp 3))).congr_fderiv ?_
      ext v
      simp [L, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_four, torusModularJacobianMatrix]
      ring
    · refine ((h1.mul (hp 2)).add (h0.mul (hp 3))).congr_fderiv ?_
      ext v
      simp [L, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_four, torusModularJacobianMatrix]
      ring
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by ext v i; rfl)

/-- The real Fréchet Jacobian determinant of the modular period chart `(r, θ, u, v) ↦ Ψ_tor` equals
`r ^ 3`. -/
@[simp, grind =]
theorem det_fderiv_torusModularRealChart (x : Fin 4 → ℝ) :
    (fderiv ℝ torusModularRealChart x).det = (x 0) ^ 3 := by
  rw [(hasFDerivAt_torusModularRealChart x).fderiv, ContinuousLinearMap.det]
  change (Matrix.toLin' (torusModularJacobianMatrix x)).det = (x 0) ^ 3
  rw [Matrix.toLin'_apply', Matrix.det_mulVecLin, det_torusModularJacobianMatrix]

/-- Upper half-plane plus positive real ray `{w : ℂ | 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)}`,
the canonical `±1`-fundamental domain for the first torus period `z₁ ∈ ℂ \ {0}`. -/
def torusUpperRightHalf : Set ℂ :=
  {w | 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)}

/-- Definitional unfolding of `Dynamics.torusUpperRightHalf`. -/
theorem torusUpperRightHalf_def :
    torusUpperRightHalf = {w : ℂ | 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)} := rfl

/-- Membership characterization of `Dynamics.torusUpperRightHalf`. -/
@[simp, grind =]
theorem mem_torusUpperRightHalf_iff {w : ℂ} :
    w ∈ torusUpperRightHalf ↔ 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re) := Iff.rfl

/-- Every nonzero complex number `w` has either `w` or `-w` in `torusUpperRightHalf`. -/
theorem mem_torusUpperRightHalf_or_neg {w : ℂ} (hw : w ≠ 0) :
    w ∈ torusUpperRightHalf ∨ -w ∈ torusUpperRightHalf := by
  rcases lt_trichotomy w.im 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl (by simp [hlt]))
  · rcases lt_trichotomy w.re 0 with hrlt | hreq | hrgt
    · exact Or.inr (Or.inr ⟨by simp [heq], by simp [hrlt]⟩)
    · exact absurd (Complex.ext hreq heq) hw
    · exact Or.inl (Or.inr ⟨heq, hrgt⟩)
  · exact Or.inl (Or.inl hgt)

/-- No complex number `w` lies in `torusUpperRightHalf` together with `-w`. -/
theorem not_mem_torusUpperRightHalf_and_neg {w : ℂ}
    (h1 : w ∈ torusUpperRightHalf) (h2 : -w ∈ torusUpperRightHalf) : False := by
  rcases h1 with him | ⟨him0, hre⟩
  · rcases h2 with him' | ⟨him0', _⟩ <;> simp at * <;> linarith
  · rcases h2 with him' | ⟨_, hre'⟩ <;> simp [him0] at *
    linarith

private theorem measurableSet_torusUpperRightHalf : MeasurableSet torusUpperRightHalf :=
  (isOpen_lt continuous_const Complex.continuous_im).measurableSet.union
    ((isClosed_eq Complex.continuous_im continuous_const).measurableSet.inter
      (isOpen_lt continuous_const Complex.continuous_re).measurableSet)

private theorem torusUpperRightHalf_ae_eq_im_pos :
    torusUpperRightHalf =ᵐ[volume] {w : ℂ | 0 < w.im} := by
  have hae : ∀ᶠ w : ℂ in ae volume, w.im ≠ 0 := by
    rw [Filter.eventually_iff, mem_ae_iff]
    have hc : {w : ℂ | w.im ≠ 0}ᶜ = {w : ℂ | w.im = 0} := by ext w; simp
    rw [hc]
    exact Complex.volume_setOf_im_eq 0
  filter_upwards [hae] with w hw
  simp [torusUpperRightHalf, hw]

private theorem exp_theta_mem_torusUpperRightHalf {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ico 0 Real.pi) :
    (r : ℂ) * Complex.exp (θ * Complex.I) ∈ torusUpperRightHalf := by
  have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
    rw [Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.exp_mul_I]
    simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · right
    rw [him, hre, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
    exact ⟨rfl, hr⟩
  · left
    rw [him]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ.2)

private theorem exists_polar_of_mem_torusUpperRightHalf {w : ℂ} (hw : w ∈ torusUpperRightHalf) :
    ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Ico 0 Real.pi, (r : ℂ) * Complex.exp (θ * Complex.I) = w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rcases hw with h | ⟨_, h⟩ <;> simp at h
  refine ⟨‖w‖, norm_pos_iff.mpr hw0, w.arg, ⟨?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  · rcases hw with him | ⟨him0, hre⟩
    · exact Complex.arg_nonneg_iff.mpr him.le
    · have hw_eq : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [him0])
      rw [← hw_eq, Complex.arg_ofReal_of_nonneg hre.le]
  · rcases hw with him | ⟨him0, hre⟩
    · exact lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ by
        rw [Complex.arg_eq_pi_iff] at hpi
        linarith [hpi.2]
    · have hw_eq : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [him0])
      rw [← hw_eq, Complex.arg_ofReal_of_nonneg hre.le]
      exact Real.pi_pos

private theorem torusPeriodArea_eq_normSq_mul_div_im {z : ℂ × ℂ} (hz1 : z.1 ≠ 0) :
    torusPeriodArea z = ‖z.1‖ ^ 2 * (z.2 / z.1).im := by
  have hnz : ‖z.1‖ ^ 2 ≠ 0 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.normSq_pos.mpr hz1).ne'
  rw [torusPeriodArea_def, div_eq_mul_inv, Complex.inv_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = ‖z.1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hclear : (z.1.re * z.2.im - z.1.im * z.2.re) * ‖z.1‖ ^ 2 =
      ‖z.1‖ ^ 2 * (z.2.re * (-z.1.im) + z.2.im * z.1.re) := by
    ring
  exact mul_right_cancel₀ hnz (by field_simp [hnz]; linear_combination hclear)

/-- Polar characterization of `torusUnitConeFundDomain` in terms of `torusUpperRightHalf`,
`torusPeriodArea z ≤ 1`, and `z.2 / z.1 ∈ UpperHalfPlane.coe '' fd`. -/
theorem torusUnitConeFundDomain_eq_polarCone :
    torusUnitConeFundDomain =
      {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf ∧ torusPeriodArea z ≤ 1 ∧
        z.2 / z.1 ∈ UpperHalfPlane.coe '' fd} := by
  rw [torusUnitConeFundDomain_def]
  ext z
  constructor
  · rintro ⟨⟨r, θ, τ⟩, ⟨hr, hθ, hτ, harea⟩, rfl⟩
    dsimp only at hr hθ hτ harea
    have hz1 : ((r : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hdiv : ((r : ℂ) * Complex.exp (θ * Complex.I) * (τ : ℂ)) /
        ((r : ℂ) * Complex.exp (θ * Complex.I)) = (τ : ℂ) := mul_div_cancel_left₀ _ hz1
    have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨exp_theta_mem_torusUpperRightHalf hr hθ, ?_, ⟨τ, hτ, hdiv.symm⟩⟩
    change torusPeriodArea (torusModularParam r θ τ) ≤ 1
    rw [torusModularParam_def, torusPeriodArea_eq_normSq_mul_div_im hz1, hdiv, hnorm]
    exact harea
  · rintro ⟨hz1_half, harea, ⟨τ, hτ, hdiv⟩⟩
    obtain ⟨r, hr, θ, hθ, hw⟩ := exists_polar_of_mem_torusUpperRightHalf hz1_half
    have hz1 : z.1 ≠ 0 := by
      rw [← hw]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hz2 : z.2 = z.1 * (τ : ℂ) := by
      rw [hdiv, mul_div_cancel₀ _ hz1]
    have hnorm : ‖z.1‖ = r := by
      rw [← hw, norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨(r, θ, τ), ⟨hr, hθ, hτ, ?_⟩, ?_⟩
    · dsimp only
      rw [torusPeriodArea_eq_normSq_mul_div_im hz1, ← hdiv, hnorm] at harea
      exact harea
    · ext <;> simp [torusModularParam_fst, torusModularParam_snd, hw, hz2]

private theorem setLIntegral_norm_sq_torusUpperRightHalf_closedBall {R : ℝ} (hR : 0 < R) :
    ∫⁻ w in torusUpperRightHalf ∩ Metric.closedBall (0 : ℂ) R, ENNReal.ofReal (‖w‖ ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi / 4 * R ^ 4) := by
  let D : Set ℂ := {w : ℂ | 0 < w.im} ∩ Metric.closedBall (0 : ℂ) R
  have hae : (torusUpperRightHalf ∩ Metric.closedBall (0 : ℂ) R : Set ℂ) =ᵐ[volume] D :=
    torusUpperRightHalf_ae_eq_im_pos.inter .rfl
  have hD_meas : MeasurableSet D :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
      Metric.isClosed_closedBall.measurableSet
  rw [setLIntegral_congr hae, ← lintegral_indicator hD_meas,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hrect : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • D.indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ 2))
        (Complex.polarCoord.symm p) =
      (Ioc (0 : ℝ) R ×ˢ Ioo (0 : ℝ) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 3)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only at hr hθ
    have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
      simp [Complex.polarCoord_symm_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im]
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hcond : Complex.polarCoord.symm (r, θ) ∈ D ↔ (r, θ) ∈ Ioc 0 R ×ˢ Ioo 0 Real.pi := by
      simp only [D, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, him,
        hnorm, mem_prod, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨hsin_pos, hr_le⟩
        have hsin : 0 < Real.sin θ := (mul_pos_iff_of_pos_left hr).mp hsin_pos
        have hθ_pos : 0 < θ := by
          by_contra! hle
          rcases eq_or_lt_of_le hle with rfl | hneg
          · simp at hsin
          · have hneg_sin : Real.sin θ < 0 := by
              have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hθ.1])
              rw [Real.sin_neg] at h
              linarith
            linarith
        exact ⟨⟨hr, hr_le⟩, hθ_pos, hθ.2⟩
      · rintro ⟨⟨_, hr_le⟩, hθ_pos, hθ_lt⟩
        exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt), hr_le⟩
    by_cases hc : (r, θ) ∈ Ioc 0 R ×ˢ Ioo 0 Real.pi
    · rw [indicator_of_mem (hcond.mpr hc), indicator_of_mem hc, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr.le]
      congr 1; ring
    · have hnc : Complex.polarCoord.symm (r, θ) ∉ D := fun h ↦ hc (hcond.mp h)
      rw [indicator_of_notMem hnc, indicator_of_notMem hc, smul_zero]
  have hsub : Ioc (0 : ℝ) R ×ˢ Ioo (0 : ℝ) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioc_subset_Ioi_self (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
  have hm_prod : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Ioo (0 : ℝ) Real.pi) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hrect,
    setLIntegral_indicator hm_prod, inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hint_r : ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ 3) ∂volume =
      ENNReal.ofReal (R ^ 4 / 4) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ 3) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ pow_nonneg hr.1.le 3),
      ← intervalIntegral.integral_of_le hR.le, integral_pow]
    norm_num
  rw [lintegral_mul_const _ (by fun_prop), hint_r, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem volume_cone_over_set {T : Set ℍ} (hT : MeasurableSet T) :
    volume {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf ∧ torusPeriodArea z ≤ 1 ∧
      z.2 / z.1 ∈ UpperHalfPlane.coe '' T} =
      ENNReal.ofReal (Real.pi / 4) * (volume : Measure ℍ) T := by
  let S : Set (ℂ × ℂ) := {z | z.1 ∈ torusUpperRightHalf ∧ torusPeriodArea z ≤ 1 ∧
    z.2 / z.1 ∈ UpperHalfPlane.coe '' T}
  have hT_img : MeasurableSet (UpperHalfPlane.coe '' T) :=
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hT
  have harea_cont : Continuous torusPeriodArea := by
    have h : torusPeriodArea = fun z : ℂ × ℂ ↦ z.1.re * z.2.im - z.1.im * z.2.re := by
      ext ⟨z₁, z₂⟩; exact torusPeriodArea_mk z₁ z₂
    rw [h]; fun_prop
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf} :=
      measurable_fst measurableSet_torusUpperRightHalf
    have h2 : MeasurableSet {z : ℂ × ℂ | torusPeriodArea z ≤ 1} :=
      (isClosed_le harea_cont continuous_const).measurableSet
    have hdiv : Measurable (fun z : ℂ × ℂ ↦ z.2 / z.1) := measurable_snd.div measurable_fst
    exact h1.inter (h2.inter (hdiv hT_img))
  rw [show volume S = (volume.prod volume) S from rfl, Measure.prod_apply hS_meas]
  have hslice : ∀ w : ℂ, volume (Prod.mk w ⁻¹' S) =
      torusUpperRightHalf.indicator
        (fun z₁ : ℂ ↦ ENNReal.ofReal (‖z₁‖ ^ 2) *
          volume ((UpperHalfPlane.coe '' T) ∩ {u : ℂ | u.im ≤ (‖z₁‖ ^ 2)⁻¹})) w := by
    intro w
    by_cases hw : w ∈ torusUpperRightHalf
    · have hw0 : w ≠ 0 := by
        rintro rfl; rcases hw with h | ⟨_, h⟩ <;> simp at h
      have hmul_eq : Prod.mk w ⁻¹' S =
          (fun u : ℂ ↦ w * u) '' ((UpperHalfPlane.coe '' T) ∩ {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹}) := by
        ext z₂
        constructor
        · rintro ⟨_, harea, huT⟩
          refine ⟨z₂ / w, ⟨huT, ?_⟩, mul_div_cancel₀ z₂ hw0⟩
          have ha := torusPeriodArea_eq_normSq_mul_div_im (z := (w, z₂)) hw0
          dsimp only at ha harea
          rw [ha] at harea
          have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
          change (z₂ / w).im ≤ (‖w‖ ^ 2)⁻¹
          have hm := mul_le_mul_of_nonneg_left harea (inv_nonneg.mpr hpos.le)
          rwa [inv_mul_cancel_left₀ hpos.ne', mul_one] at hm
        · rintro ⟨u, ⟨huT, hu_im⟩, rfl⟩
          have hdiv : w * u / w = u := mul_div_cancel_left₀ u hw0
          refine ⟨hw, ?_, by rwa [hdiv]⟩
          change torusPeriodArea (w, w * u) ≤ 1
          rw [torusPeriodArea_eq_normSq_mul_div_im hw0, hdiv]
          have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
          have hu' : u.im ≤ (‖w‖ ^ 2)⁻¹ := hu_im
          have hm := mul_le_mul_of_nonneg_left hu' hpos.le
          rwa [mul_inv_cancel₀ hpos.ne'] at hm
      let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ w).restrictScalars ℝ
      have hdet : L.det = ‖w‖ ^ 2 := by
        rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_mulLeft,
          Complex.normSq_eq_norm_sq]
      have himg := Measure.addHaar_image_linearMap (volume : Measure ℂ) L
        ((UpperHalfPlane.coe '' T) ∩ {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹})
      rw [hdet, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hw0))] at himg
      rw [indicator_of_mem hw, hmul_eq]
      exact himg
    · have hempty : Prod.mk w ⁻¹' S = ∅ := by
        ext z₂; exact ⟨fun hz ↦ absurd hz.1 hw, False.elim⟩
      rw [indicator_of_notMem hw, hempty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_torusUpperRightHalf]
  have hsub_inner : ∀ w ∈ torusUpperRightHalf,
      ENNReal.ofReal (‖w‖ ^ 2) *
        volume ((UpperHalfPlane.coe '' T) ∩ {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹}) =
      ∫⁻ u in UpperHalfPlane.coe '' T,
        (Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹)).indicator
          (fun z₁ : ℂ ↦ ENNReal.ofReal (‖z₁‖ ^ 2)) w ∂volume := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; rcases hw with h | ⟨_, h⟩ <;> simp at h
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hm_im : MeasurableSet {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹} :=
      (isClosed_le Complex.continuous_im continuous_const).measurableSet
    rw [inter_comm, ← Measure.restrict_apply hm_im, ← setLIntegral_one,
      ← lintegral_indicator hm_im, mul_comm, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun hT_img fun u hu ↦ ?_
    obtain ⟨τ, -, rfl⟩ := hu
    have hτ_pos : 0 < (τ : ℂ).im := τ.im_pos
    have hiff : (τ : ℂ).im ≤ (‖w‖ ^ 2)⁻¹ ↔
        w ∈ Metric.closedBall (0 : ℂ) ((Real.sqrt (τ : ℂ).im)⁻¹) := by
      rw [Metric.mem_closedBall, dist_zero_right,
        le_inv_comm₀ hτ_pos (sq_pos_of_pos hw_pos)]
      constructor
      · intro hle
        have hs := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq hw_pos.le, Real.sqrt_inv] at hs
      · intro hle
        have hs := pow_le_pow_left₀ hw_pos.le hle 2
        rwa [inv_pow, Real.sq_sqrt hτ_pos.le] at hs
    by_cases hc : (τ : ℂ).im ≤ (‖w‖ ^ 2)⁻¹
    · have hc' := hiff.mp hc
      have hmem : (τ : ℂ) ∈ {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹} := hc
      rw [indicator_of_mem hmem, indicator_of_mem hc', one_mul]
    · have hc' : w ∉ Metric.closedBall (0 : ℂ) ((Real.sqrt (τ : ℂ).im)⁻¹) :=
        fun h ↦ hc (hiff.mpr h)
      have hmem : (τ : ℂ) ∉ {u : ℂ | u.im ≤ (‖w‖ ^ 2)⁻¹} := hc
      rw [indicator_of_notMem hmem, indicator_of_notMem hc', zero_mul]
  rw [setLIntegral_congr_fun measurableSet_torusUpperRightHalf hsub_inner]
  have hmeas_joint : Measurable (Function.uncurry fun (w : ℂ) (u : ℂ) ↦
      (Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹)).indicator
        (fun z₁ : ℂ ↦ ENNReal.ofReal (‖z₁‖ ^ 2)) w) := by
    have hm_lhs : Measurable (fun p : ℂ × ℂ ↦ ‖p.1‖) := continuous_norm.comp continuous_fst
      |>.measurable
    have hm_rhs : Measurable (fun p : ℂ × ℂ ↦ (Real.sqrt p.2.im)⁻¹) :=
      ((Real.continuous_sqrt.comp (Complex.continuous_im.comp continuous_snd)).measurable).inv
    have hset : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ ≤ (Real.sqrt p.2.im)⁻¹} :=
      measurableSet_le hm_lhs hm_rhs
    have hfn : (Function.uncurry fun (w : ℂ) (u : ℂ) ↦
        (Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹)).indicator
          (fun z₁ : ℂ ↦ ENNReal.ofReal (‖z₁‖ ^ 2)) w) =
        fun p : ℂ × ℂ ↦ if ‖p.1‖ ≤ (Real.sqrt p.2.im)⁻¹ then ENNReal.ofReal (‖p.1‖ ^ 2) else 0 := by
      ext ⟨w, u⟩
      by_cases h : ‖w‖ ≤ (Real.sqrt u.im)⁻¹
      · have hm : w ∈ Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹) := by simpa using h
        simp [Function.uncurry, h, hm]
      · have hm : w ∉ Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹) := by simpa using h
        simp [Function.uncurry, h, hm]
    rw [hfn]
    exact Measurable.ite hset (by fun_prop) measurable_const
  rw [lintegral_lintegral_swap hmeas_joint.aemeasurable]
  have houter : ∀ u ∈ UpperHalfPlane.coe '' T,
      ∫⁻ w in torusUpperRightHalf,
        (Metric.closedBall (0 : ℂ) ((Real.sqrt u.im)⁻¹)).indicator
          (fun z₁ : ℂ ↦ ENNReal.ofReal (‖z₁‖ ^ 2)) w ∂volume =
      ENNReal.ofReal (Real.pi / 4) * (((1 / ‖u.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    intro u hu
    obtain ⟨τ, -, rfl⟩ := hu
    have hR : 0 < (Real.sqrt (τ : ℂ).im)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr τ.im_pos)
    rw [setLIntegral_indicator Metric.isClosed_closedBall.measurableSet, inter_comm,
      setLIntegral_norm_sq_torusUpperRightHalf_closedBall hR,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [UpperHalfPlane.coe_im, Real.norm_of_nonneg τ.im_pos.le]
    have h4 : ((Real.sqrt τ.im)⁻¹) ^ 4 = (τ.im)⁻¹ ^ 2 := by
      have hsq : ((Real.sqrt τ.im)⁻¹) ^ 2 = (τ.im)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt τ.im_pos.le]
      calc ((Real.sqrt τ.im)⁻¹) ^ 4
          = (((Real.sqrt τ.im)⁻¹) ^ 2) ^ 2 := by ring
        _ = (τ.im)⁻¹ ^ 2 := by rw [hsq]
    rw [h4, one_div]
  rw [setLIntegral_congr_fun hT_img houter, lintegral_const_mul _ (by fun_prop),
    ← UpperHalfPlane.volume_eq_lintegral]

/-- Exact Lebesgue volume `π ^ 2 / 12` of the torus unit-cone fundamental region `𝒟₁`. -/
theorem volume_torusUnitConeFundDomain :
    volume torusUnitConeFundDomain = ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  rw [torusUnitConeFundDomain_eq_polarCone, volume_cone_over_set isClosed_fd.measurableSet,
    ModularGroup.volume_fd, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `torusUnitConeFundDomain` is measurable in `ℂ × ℂ`. -/
theorem measurableSet_torusUnitConeFundDomain : MeasurableSet torusUnitConeFundDomain := by
  rw [torusUnitConeFundDomain_eq_polarCone]
  have h1 : MeasurableSet {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf} :=
    measurable_fst measurableSet_torusUpperRightHalf
  have harea_cont : Continuous torusPeriodArea := by
    have h : torusPeriodArea = fun z : ℂ × ℂ ↦ z.1.re * z.2.im - z.1.im * z.2.re := by
      ext ⟨z₁, z₂⟩; exact torusPeriodArea_mk z₁ z₂
    rw [h]; fun_prop
  have h2 : MeasurableSet {z : ℂ × ℂ | torusPeriodArea z ≤ 1} :=
    (isClosed_le harea_cont continuous_const).measurableSet
  have h3 : MeasurableSet (UpperHalfPlane.coe '' fd) :=
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
      isClosed_fd.measurableSet
  exact h1.inter (h2.inter ((measurable_snd.div measurable_fst) h3))

/-- `torusUnitConeFundDomain` has finite Lebesgue measure. -/
theorem volume_torusUnitConeFundDomain_lt_top : volume torusUnitConeFundDomain < ⊤ := by
  rw [volume_torusUnitConeFundDomain]
  exact ENNReal.ofReal_lt_top

/-- Exact Masur–Veech unit-cone volume `μ_MV^{(1)}(ℋ_1(0)) = π ^ 2 / 12`. -/
@[simp, grind =]
theorem torusMasurVeechConeVolume_eq :
    torusMasurVeechConeVolume = ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  rw [torusMasurVeechConeVolume_def, volume_torusUnitConeFundDomain]

/-- Exact Masur–Veech surface volume `ν_MV^{(1)}(ℋ_1(0)) = π ^ 2 / 3`. -/
@[simp, grind =]
theorem torusMasurVeechSurfaceVolume_eq :
    torusMasurVeechSurfaceVolume = ENNReal.ofReal (Real.pi ^ 2 / 3) := by
  rw [torusMasurVeechSurfaceVolume_def, volume_torusUnitConeFundDomain]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Real-valued Masur–Veech unit-cone volume `volume.real 𝒟₁ = π ^ 2 / 12`. -/
theorem volumeReal_torusUnitConeFundDomain :
    volume.real torusUnitConeFundDomain = Real.pi ^ 2 / 12 := by
  rw [Measure.real, volume_torusUnitConeFundDomain, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued Masur–Veech surface volume `4 * volume.real 𝒟₁ = π ^ 2 / 3`. -/
theorem four_mul_volumeReal_torusUnitConeFundDomain :
    4 * volume.real torusUnitConeFundDomain = Real.pi ^ 2 / 3 := by
  rw [volumeReal_torusUnitConeFundDomain]
  ring

/-- Thin-part cusp cone `𝒟₁^{≤ ε} = {z ∈ 𝒟₁ | ℓ̂_min(z) ≤ ε}` in `ℂ × ℂ`. -/
def torusCuspCone (ε : ℝ) : Set (ℂ × ℂ) :=
  {z ∈ torusUnitConeFundDomain | torusNormalizedSystole z ≤ ε}

/-- Definitional unfolding of `Dynamics.torusCuspCone`. -/
theorem torusCuspCone_def (ε : ℝ) :
    torusCuspCone ε = {z ∈ torusUnitConeFundDomain | torusNormalizedSystole z ≤ ε} :=
  rfl

/-- Membership characterization of `Dynamics.torusCuspCone`. -/
@[simp, grind =]
theorem mem_torusCuspCone_iff {ε : ℝ} {z : ℂ × ℂ} :
    z ∈ torusCuspCone ε ↔ z ∈ torusUnitConeFundDomain ∧ torusNormalizedSystole z ≤ ε :=
  Iff.rfl

private theorem volume_fd_cusp {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (volume : Measure ℍ) {τ ∈ fd | (Real.sqrt τ.im)⁻¹ ≤ ε} = ENNReal.ofReal (ε ^ 2) := by
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2
  let A : ℝ := (ε ^ 2)⁻¹
  have hA_gt1 : 1 < A := one_lt_inv₀ (sq_pos_of_pos hε_pos) |>.mpr
    (by nlinarith)
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt1
  have hset : {τ : ℍ | τ ∈ fd ∧ (Real.sqrt τ.im)⁻¹ ≤ ε} =
      {τ : ℍ | τ.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ A ≤ τ.im} := by
    ext τ
    constructor
    · rintro ⟨hτ, hsys⟩
      have hsqrt_pos : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
      have him_ge : A ≤ τ.im := by
        have h1 : ε⁻¹ ≤ Real.sqrt τ.im := (inv_le_comm₀ hsqrt_pos hε_pos).mp hsys
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hε_pos.le) h1 2
        rwa [inv_pow, Real.sq_sqrt τ.im_pos.le] at h2
      exact ⟨abs_le.mp hτ.2, him_ge⟩
    · rintro ⟨hre, him⟩
      have hns : 1 ≤ Complex.normSq (τ : ℂ) := by
        rw [Complex.normSq_apply]
        have h1 : 1 ≤ τ.im ^ 2 := by nlinarith
        have h2 : 0 ≤ τ.re ^ 2 := sq_nonneg _
        change 1 ≤ τ.re * τ.re + τ.im * τ.im
        nlinarith
      have hsys : (Real.sqrt τ.im)⁻¹ ≤ ε := by
        have hsqrt_pos : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
        rw [inv_le_comm₀ hsqrt_pos hε_pos]
        have hs := Real.sqrt_le_sqrt him
        rwa [Real.sqrt_inv, Real.sqrt_sq hε_pos.le] at hs
      exact ⟨⟨hns, abs_le.mpr hre⟩, hsys⟩
  have hae : ({τ : ℍ | τ.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ A ≤ τ.im} : Set ℍ) =ᵐ[volume]
      {τ : ℍ | τ.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ A < τ.im} := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null
      (fun τ hτ ↦ absurd hτ.1.2.le fun h ↦ hτ.2 ⟨hτ.1.1, h⟩)
      (measure_empty (μ := (volume : Measure ℍ)))⟩
    refine measure_mono_null (t := UpperHalfPlane.coe ⁻¹' {w : ℂ | w.im = A}) ?_
      (UpperHalfPlane.volume_preimage_coe_null (Complex.volume_setOf_im_eq A))
    intro τ hτ
    have hle : A ≤ τ.im := hτ.1.2
    have hnlt : ¬ A < τ.im := fun hlt ↦ hτ.2 ⟨hτ.1.1, hlt⟩
    change τ.im = A
    exact le_antisymm (not_lt.mp hnlt) hle
  rw [hset, measure_congr hae, UpperHalfPlane.volume_setOf_re_mem_and_lt_im _ hA_pos,
    Real.volume_Icc]
  have hlen : (1 / 2 : ℝ) - -(1 / 2) = 1 := by ring
  rw [hlen, ENNReal.ofReal_one, one_mul, inv_inv]

/-- For every `ε ∈ (0, 1)`, the thin-part cusp cone `𝒟₁^{≤ ε}` has exact Lebesgue volume
`π / 4 * ε ^ 2`. -/
theorem volume_torusCuspCone {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    volume (torusCuspCone ε) = ENNReal.ofReal (Real.pi / 4 * ε ^ 2) := by
  let Tε : Set ℍ := {τ ∈ fd | (Real.sqrt τ.im)⁻¹ ≤ ε}
  have hTε_meas : MeasurableSet Tε := by
    have hcont : Continuous (fun τ : ℍ ↦ (Real.sqrt τ.im)⁻¹) :=
      (Real.continuous_sqrt.comp (Complex.continuous_im.comp UpperHalfPlane.continuous_coe)).inv₀
        fun τ ↦ (Real.sqrt_pos.mpr τ.im_pos).ne'
    exact isClosed_fd.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
  have hcone : torusCuspCone ε =
      {z : ℂ × ℂ | z.1 ∈ torusUpperRightHalf ∧ torusPeriodArea z ≤ 1 ∧
        z.2 / z.1 ∈ UpperHalfPlane.coe '' Tε} := by
    ext z
    constructor
    · rintro ⟨hz_fd, hsys⟩
      rw [torusUnitConeFundDomain_def] at hz_fd
      obtain ⟨⟨r, θ, τ⟩, ⟨hr, hθ, hτ, harea⟩, rfl⟩ := hz_fd
      dsimp only at hr hθ hτ harea
      rw [torusNormalizedSystole_torusModularParam hr θ hτ] at hsys
      obtain ⟨hz1_half, harea', -⟩ := torusUnitConeFundDomain_eq_polarCone.subset
        ⟨(r, θ, τ), ⟨hr, hθ, hτ, harea⟩, rfl⟩
      have hz1 : ((r : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      exact ⟨hz1_half, harea', ⟨τ, ⟨hτ, hsys⟩, (mul_div_cancel_left₀ _ hz1).symm⟩⟩
    · rintro ⟨hz1_half, harea, ⟨τ, ⟨hτ, hsys⟩, hdiv⟩⟩
      obtain ⟨r, hr, θ, hθ, hw⟩ := exists_polar_of_mem_torusUpperRightHalf hz1_half
      have hz1 : z.1 ≠ 0 := by
        rw [← hw]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      have hz2 : z.2 = z.1 * (τ : ℂ) := by rw [hdiv, mul_div_cancel₀ _ hz1]
      have hz_eq : z = torusModularParam r θ τ := by
        ext <;> simp [torusModularParam_fst, torusModularParam_snd, hw, hz2]
      have hz_fd : z ∈ torusUnitConeFundDomain := by
        rw [torusUnitConeFundDomain_eq_polarCone]
        exact ⟨hz1_half, harea, ⟨τ, hτ, hdiv⟩⟩
      refine ⟨hz_fd, ?_⟩
      rw [hz_eq, torusNormalizedSystole_torusModularParam hr θ hτ]
      exact hsys
  rw [hcone, volume_cone_over_set hTε_meas, volume_fd_cusp hε,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Surface-normalized cusp-tail volume `4 * volume (torusCuspCone ε) = π * ε ^ 2` for
`ε ∈ (0, 1)`. -/
theorem four_mul_volume_torusCuspCone {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    4 * volume (torusCuspCone ε) = ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rw [volume_torusCuspCone hε]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Real-valued cusp-tail cone volume `volume.real (torusCuspCone ε) = π / 4 * ε ^ 2` for
`ε ∈ (0, 1)`. -/
theorem volumeReal_torusCuspCone {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    volume.real (torusCuspCone ε) = Real.pi / 4 * ε ^ 2 := by
  have hpos : 0 ≤ Real.pi / 4 * ε ^ 2 := by
    have := hε.1
    positivity
  rw [Measure.real, volume_torusCuspCone hε, ENNReal.toReal_ofReal hpos]

/-- Concrete positive witness: the square torus `(1, i)` lies in `torusUnitConeDomain`. -/
theorem one_I_mem_torusUnitConeDomain : ((1 : ℂ), Complex.I) ∈ torusUnitConeDomain := by
  simp [torusPeriodArea_mk]

/-- Concrete negative witness: the negatively oriented period pair `(1, -i)` does not lie in
`torusPeriodDomain`. -/
theorem one_neg_I_not_mem_torusPeriodDomain : ((1 : ℂ), -Complex.I) ∉ torusPeriodDomain := by
  simp [torusPeriodArea_mk]

end VolumeAndCuspTail

end Dynamics
