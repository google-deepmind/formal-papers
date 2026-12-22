module

public import PaperLib.Geometry.SymplecticFloer.IsothermalChart
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Preserving

/-!
# Conformal stereographic geometry and `SO(3)` symmetry of `S²`

This module constructs the conformal stereographic parametrizations of the unit two-sphere
`S² ⊂ ℝ³` equipped with its standard symplectic area form and compatible complex structure:

* `TauCeti.stereoSphere` and `TauCeti.stereoSouth`: smooth pseudoholomorphic orientation-preserving
  inverse stereographic parametrizations from the south and north poles related by
  `stereoSouth z = stereoSphere z⁻¹` (`z ≠ 0`).
* `TauCeti.exists_specialOrthogonal_sphere_map`: transitive smooth pseudoholomorphic
  orientation-preserving `SO(3)` diffeomorphisms of `S²`.
* `TauCeti.integralTopForm_sphere_eq_integral_complexAreaDensity`: exact equality between the
  symplectic area of a smooth map `v : S² → M` and the Lebesgue integral of
  `complexAreaDensity σ (v ∘ stereoSphere)` over `ℂ`.
* `TauCeti.exists_sphere_extension_of_inv_contMDiffOn`: smooth pseudoholomorphic gluing of a
  holomorphic plane `w : ℂ → M` with a smooth extension of `z ↦ w z⁻¹` near `0` into `S²`.
-/

public section

noncomputable section

open Bundle Complex Filter Matrix MeasureTheory Metric Module Set Topology WithLp
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold NNReal RealInnerProductSpace
  Topology

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The north pole `(0, 0, 1)` on `S²`. -/
def northPole : S² :=
  ⟨toLp 2 ![0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The south pole `(0, 0, -1)` on `S²`. -/
def southPole : S² :=
  ⟨toLp 2 ![0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The ambient vector of inverse stereographic projection from the south pole:
`z ↦ (2 Re z, 2 Im z, 1 - ‖z‖²) / (1 + ‖z‖²)`. -/
def stereoSphereVec (z : ℂ) : ℝ³ :=
  toLp 2 ![2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2),
    (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)]

theorem stereoSphereVec_mem_sphere (z : ℂ) : stereoSphereVec z ∈ S² := by
  have hD : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [stereoSphereVec, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  field_simp
  nlinarith

/-- Inverse stereographic projection `ℂ → S²` from the south pole, sending `0` to `northPole`. -/
def stereoSphere (z : ℂ) : S² := ⟨stereoSphereVec z, stereoSphereVec_mem_sphere z⟩

@[simp]
theorem coe_stereoSphere (z : ℂ) : (stereoSphere z : ℝ³) = stereoSphereVec z := by rfl

@[simp]
theorem stereoSphere_zero : stereoSphere 0 = northPole := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [stereoSphereVec, northPole]

theorem stereoSphere_ne_southPole (z : ℂ) : stereoSphere z ≠ southPole := by
  intro h
  have h2 := congrArg (fun p : S² ↦ ofLp (p : ℝ³) 2) h
  have hD : 0 < 1 + ‖z‖ ^ 2 := by positivity
  simp only [coe_stereoSphere, stereoSphereVec, southPole, ofLp_toLp, Matrix.cons_val] at h2
  rw [div_eq_iff hD.ne'] at h2
  linarith

/-- Smoothness of `stereoSphereVec : ℂ → ℝ³`. -/
theorem contDiff_stereoSphereVec : ContDiff ℝ ∞ stereoSphereVec := by
  have hD : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hDne : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  have hc0 : ContDiff ℝ ∞ (fun z : ℂ ↦ 2 * z.re / (1 + ‖z‖ ^ 2)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).div hD hDne
  have hc1 : ContDiff ℝ ∞ (fun z : ℂ ↦ 2 * z.im / (1 + ‖z‖ ^ 2)) :=
    (contDiff_const.mul Complex.imCLM.contDiff).div hD hDne
  have hc2 : ContDiff ℝ ∞ (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div hD hDne
  have hpi : ContDiff ℝ ∞ (fun z : ℂ ↦
      ![2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2),
        (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)]) :=
    contDiff_pi.2 fun i ↦ by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

/-- Smoothness of `stereoSphere : ℂ → S²`. -/
theorem contMDiff_stereoSphere : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ stereoSphere :=
  contDiff_stereoSphereVec.contMDiff.codRestrict_sphere _

/-- Explicit partial derivatives of `stereoSphereVec` in directions `1` and `I`. -/
private theorem fderiv_stereoSphereVec_one_and_I (z : ℂ) :
    let D := 1 + ‖z‖ ^ 2
    fderiv ℝ stereoSphereVec z 1 =
      toLp 2 ![2 * (1 - z.re ^ 2 + z.im ^ 2) / D ^ 2, -(4 * z.re * z.im) / D ^ 2,
        -(4 * z.re) / D ^ 2] ∧
    fderiv ℝ stereoSphereVec z Complex.I =
      toLp 2 ![-(4 * z.re * z.im) / D ^ 2, 2 * (1 + z.re ^ 2 - z.im ^ 2) / D ^ 2,
        -(4 * z.im) / D ^ 2] := by
  intro D
  have hDpos : 0 < D := by positivity
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcoord : ∀ (v : ℂ) (i : Fin 3),
      ofLp (fderiv ℝ stereoSphereVec z v) i =
        fderiv ℝ (fun w : ℂ ↦ ofLp (stereoSphereVec w) i) z v := fun v i ↦ by
    have hL : HasFDerivAt (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ)
        (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) (stereoSphereVec z) :=
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt
    have hd := hL.comp z ((contDiff_stereoSphereVec.differentiable (by simp) z).hasFDerivAt)
    have h := DFunLike.congr_fun hd.fderiv v
    exact h.symm
  have h1_deriv : ∀ (f : ℂ → ℝ), DifferentiableAt ℝ f z →
      fderiv ℝ f z 1 = deriv (fun t : ℝ ↦ f (z + (t : ℂ))) 0 := fun f hf ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have hfz : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by
      simpa using hf.hasFDerivAt
    have hc := hfz.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, add_zero] using hc.deriv.symm
  have hI_deriv : ∀ (f : ℂ → ℝ), DifferentiableAt ℝ f z →
      fderiv ℝ f z Complex.I =
        deriv (fun t : ℝ ↦ f (z + (t : ℝ) • Complex.I)) 0 := fun f hf ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℝ) • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z
    have hfz : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • Complex.I) := by
      simpa using hf.hasFDerivAt
    have hc := hfz.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, zero_smul, add_zero] using hc.deriv.symm
  have hDn_one : HasDerivAt (fun t : ℝ ↦ 1 + ‖z + (t : ℂ)‖ ^ 2) (2 * z.re) 0 := by
    have heq : (fun t : ℝ ↦ 1 + ‖z + (t : ℂ)‖ ^ 2) =
        fun t ↦ 1 + ((z.re + t) ^ 2 + z.im ^ 2) := by
      ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [heq]
    have h := (((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2 |>.add_const (z.im ^ 2)).const_add 1
    simpa using h
  have hDn_I : HasDerivAt (fun t : ℝ ↦ 1 + ‖z + (t : ℝ) • Complex.I‖ ^ 2) (2 * z.im) 0 := by
    have heq : (fun t : ℝ ↦ 1 + ‖z + (t : ℝ) • Complex.I‖ ^ 2) =
        fun t ↦ 1 + (z.re ^ 2 + (z.im + t) ^ 2) := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.real_smul]; ring
    rw [heq]
    have h :=
      ((((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2).const_add (z.re ^ 2)).const_add 1
    simpa using h
  have hD0_one : (1 : ℝ) + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2 = D := by simp [D]
  have hD0_I : (1 : ℝ) + ‖z + (0 : ℝ) • Complex.I‖ ^ 2 = D := by simp [D]
  have hdiff_i (i : Fin 3) : DifferentiableAt ℝ (fun w : ℂ ↦ ofLp (stereoSphereVec w) i) z := by
    have hL : DifferentiableAt ℝ (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) (stereoSphereVec z) :=
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).differentiableAt
    exact hL.comp z (contDiff_stereoSphereVec.differentiable (by simp) z)
  constructor
  · ext i
    rw [hcoord 1 i, h1_deriv _ (hdiff_i i)]
    fin_cases i
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 0) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 0
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (z + (t : ℂ)).re) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.re).const_mul 2
      have hq := hnum.div hDn_one (by rw [hD0_one]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 0) 0 =
          (2 * (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) - 2 * (z + ((0 : ℝ) : ℂ)).re * (2 * z.re)) /
            (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_one]
      simp only [Matrix.cons_val_zero, Complex.ofReal_zero, add_zero]
      field_simp; nlinarith
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 1) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 1
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (z + (t : ℂ)).im) 0 0 := by
        simpa using hasDerivAt_const (0 : ℝ) (2 * z.im)
      have hq := hnum.div hDn_one (by rw [hD0_one]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 1) 0 =
          (0 * (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) - 2 * (z + ((0 : ℝ) : ℂ)).im * (2 * z.re)) /
            (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_one]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_zero, add_zero]
      field_simp; ring
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 2) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 2
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 - ‖z + (t : ℂ)‖ ^ 2) (-(2 * z.re)) 0 := by
        have heq : (fun t : ℝ ↦ 1 - ‖z + (t : ℂ)‖ ^ 2) =
            fun t : ℝ ↦ 2 - (1 + ‖z + (t : ℂ)‖ ^ 2) := by ext t; ring
        rw [heq]; simpa using hDn_one.const_sub 2
      have hq := hnum.div hDn_one (by rw [hD0_one]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℂ))).ofLp 2) 0 =
          (-(2 * z.re) * (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) -
            (1 - ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) * (2 * z.re)) /
              (1 + ‖z + ((0 : ℝ) : ℂ)‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_one]
      simp only [Matrix.cons_val, Complex.ofReal_zero, add_zero]
      field_simp; nlinarith
  · ext i
    rw [hcoord Complex.I i, hI_deriv _ (hdiff_i i)]
    fin_cases i
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 0) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 0
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (z + (t : ℝ) • Complex.I).re) 0 0 := by
        have heq : (fun t : ℝ ↦ 2 * (z + (t : ℝ) • Complex.I).re) = fun _ ↦ 2 * z.re := by
          ext t; simp [Complex.real_smul]
        rw [heq]; exact hasDerivAt_const _ _
      have hq := hnum.div hDn_I (by rw [hD0_I]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 0) 0 =
          (0 * (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) -
            2 * (z + (0 : ℝ) • Complex.I).re * (2 * z.im)) /
              (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_I]
      simp only [Matrix.cons_val_zero, zero_smul, add_zero]
      field_simp; ring
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 1) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 1
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (z + (t : ℝ) • Complex.I).im) 2 0 := by
        have heq : (fun t : ℝ ↦ 2 * (z + (t : ℝ) • Complex.I).im) =
            fun t : ℝ ↦ 2 * (z.im + t) := by ext t; simp [Complex.real_smul]
        rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul 2
      have hq := hnum.div hDn_I (by rw [hD0_I]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 1) 0 =
          (2 * (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) -
            2 * (z + (0 : ℝ) • Complex.I).im * (2 * z.im)) /
              (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_I]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul, add_zero]
      field_simp; nlinarith
    · change deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 2) 0 =
        ofLp (toLp 2 ![_, _, _] : ℝ³) 2
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 - ‖z + (t : ℝ) • Complex.I‖ ^ 2) (-(2 * z.im)) 0 := by
        have heq : (fun t : ℝ ↦ 1 - ‖z + (t : ℝ) • Complex.I‖ ^ 2) =
            fun t : ℝ ↦ 2 - (1 + ‖z + (t : ℝ) • Complex.I‖ ^ 2) := by ext t; ring
        rw [heq]; simpa using hDn_I.const_sub 2
      have hq := hnum.div hDn_I (by rw [hD0_I]; exact hDpos.ne')
      have hd : deriv (fun t : ℝ ↦ (stereoSphereVec (z + (t : ℝ) • Complex.I)).ofLp 2) 0 =
          (-(2 * z.im) * (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) -
            (1 - ‖z + (0 : ℝ) • Complex.I‖ ^ 2) * (2 * z.im)) /
              (1 + ‖z + (0 : ℝ) • Complex.I‖ ^ 2) ^ 2 := hq.deriv
      rw [hd, hD0_I]
      simp only [Matrix.cons_val, zero_smul, add_zero]
      field_simp; nlinarith

/-- On `S²`, `isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure` acts on tangent
vectors (read in `ℝ³`) as the cross product with the outward unit normal `x`. -/
theorem mvfderiv_coe_polarComplexStructure_sphere (x : S²) (v : TangentSpace (𝓡 2) x) :
    ofLp (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x
      (isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure x v)) =
      ofLp (x : ℝ³) ⨯₃ ofLp (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v) := by
  let ι : S² → ℝ³ := (↑)
  let D := mvfderiv (𝓡 2) ι x
  have hD_inj : Function.Injective D := injective_mvfderiv_subtypeVal_sphere x
  have hx_norm : (ofLp (x : ℝ³)) ⬝ᵥ (ofLp (x : ℝ³)) = 1 := by
    have h1 : ‖(x : ℝ³)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [dotProduct, Fin.sum_univ_three, sq, Real.norm_eq_abs, sq_abs] using h1
  -- Build the endomorphism `K` of `T_x S²` induced by `w ↦ x × w` on `x^⊥`.
  have hcross_orth : ∀ w : TangentSpace (𝓡 2) x,
      toLp 2 (ofLp (x : ℝ³) ⨯₃ ofLp (D w)) ∈ LinearMap.range D.toLinearMap := fun w ↦ by
    rw [range_mvfderiv_subtypeVal (n := 2) x, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, cross_apply, Fin.sum_univ_three]
    ring
  let K_fun : TangentSpace (𝓡 2) x → TangentSpace (𝓡 2) x := fun w ↦
    Classical.choose (hcross_orth w)
  have hDK (w : TangentSpace (𝓡 2) x) :
      ofLp (D (K_fun w)) = ofLp (x : ℝ³) ⨯₃ ofLp (D w) := by
    have := Classical.choose_spec (hcross_orth w)
    exact congrArg ofLp this
  have hK_lin : ∀ a b, K_fun (a + b) = K_fun a + K_fun b := fun a b ↦ hD_inj <| by
    apply WithLp.ofLp_injective 2
    simp [hDK, map_add]
  have hK_smul : ∀ (c : ℝ) a, K_fun (c • a) = c • K_fun a := fun c a ↦ hD_inj <| by
    apply WithLp.ofLp_injective 2
    simp [hDK, map_smul]
  have hK_sq : ∀ w, K_fun (K_fun w) = -w := fun w ↦ hD_inj <| by
    apply WithLp.ofLp_injective 2
    have hwx : ofLp (x : ℝ³) ⬝ᵥ ofLp (D w) = 0 := by
      have hm : D w ∈ (ℝ ∙ (x : ℝ³))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := 2) x]; exact ⟨w, rfl⟩
      have hi := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hm
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hi
    have hvec : ofLp (x : ℝ³) ⨯₃ (ofLp (x : ℝ³) ⨯₃ ofLp (D w)) =
        (ofLp (x : ℝ³) ⬝ᵥ ofLp (D w)) • ofLp (x : ℝ³) -
          (ofLp (x : ℝ³) ⬝ᵥ ofLp (x : ℝ³)) • ofLp (D w) := by
      ext i
      fin_cases i <;>
        (simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring)
    rw [hDK, hDK, map_neg, ofLp_neg, hvec, hwx, hx_norm]
    simp
  let K : AlmostComplexStructure (TangentSpace (𝓡 2) x) :=
    { toLinearMap := ⟨⟨K_fun, hK_lin⟩, hK_smul⟩
      square_neg := by ext w; exact hK_sq w }
  have hK_eq :
      (isSymplectic_sphereAreaForm.isNondegenerate.symplecticFormAt x).polarComplexStructure =
        K := by
    refine SymplecticForm.polarComplexStructure_eq_of_apply_eq_inner _ fun a b ↦ ?_
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, eval₂_sphereAreaForm,
      inner_tangentSpace_sphere, EuclideanSpace.inner_eq_star_dotProduct]
    change ofLp (x : ℝ³) ⬝ᵥ (ofLp (D a) ⨯₃ ofLp (D (K_fun b))) = _
    have hbx : ofLp (D a) ⬝ᵥ ofLp (x : ℝ³) = 0 := by
      have hm : D a ∈ (ℝ ∙ (x : ℝ³))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := 2) x]; exact ⟨a, rfl⟩
      have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using hi
    have hid : ofLp (x : ℝ³) ⬝ᵥ (ofLp (D a) ⨯₃ (ofLp (x : ℝ³) ⨯₃ ofLp (D b))) =
        (ofLp (x : ℝ³) ⬝ᵥ ofLp (x : ℝ³)) * (ofLp (D a) ⬝ᵥ ofLp (D b)) -
          (ofLp (D a) ⬝ᵥ ofLp (x : ℝ³)) * (ofLp (x : ℝ³) ⬝ᵥ ofLp (D b)) := by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]
      ring
    rw [hDK, hid, hx_norm, hbx]
    simp [dotProduct_comm]
    rfl
  rw [SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply, hK_eq]
  exact hDK v

/-- `stereoSphere : ℂ → S²` is pseudoholomorphic for `sphereAlmostComplexStructure` everywhere. -/
theorem isPseudoholomorphic_stereoSphere :
    IsPseudoholomorphic complexAlmostComplexStructure
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure stereoSphere := by
  rw [isPseudoholomorphic_iff]
  intro z
  have hd := (contMDiff_stereoSphere z).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) ((↑) : S² → ℝ³) (stereoSphere z) :=
    (contMDiff_coe_sphere (m := ∞) (stereoSphere z)).mdifferentiableAt (by simp)
  have hmv (u : ℂ) :
      mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) =
        fderiv ℝ stereoSphereVec z u := by
    have hcomp := mvfderiv_comp_apply z hcoe hd
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    rw [← hcomp]
    have heq : ((↑) : S² → ℝ³) ∘ stereoSphere = stereoSphereVec := rfl
    rw [heq, mvfderiv_eq_fderiv]; rfl
  have h1I := fderiv_stereoSphereVec_one_and_I z
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hDpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hcross : ofLp (stereoSphereVec z) ⨯₃ ofLp (fderiv ℝ stereoSphereVec z 1) =
      ofLp (fderiv ℝ stereoSphereVec z Complex.I) := by
    rw [h1I.1, h1I.2]
    ext i
    fin_cases i <;>
      (simp [stereoSphereVec, cross_apply]; field_simp; rw [← hns]; ring)
  have hcomm_1 :
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I) =
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure (stereoSphere z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))) := by
    apply injective_mvfderiv_subtypeVal_sphere (stereoSphere z)
    apply WithLp.ofLp_injective 2
    rw [mvfderiv_coe_polarComplexStructure_sphere, hmv 1, hmv Complex.I, coe_stereoSphere, hcross]
  refine isPseudoholomorphicAt_of_hasMFDerivAt hd.hasMFDerivAt fun w ↦ ?_
  let wC : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z w
  have hw_eq : w = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm wC :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm_apply_apply w).symm
  have hw : wC = wC.re • (1 : ℂ) + wC.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIw : Complex.I * wC = (-wC.im : ℝ) • (1 : ℂ) + (wC.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hJ_app : complexAlmostComplexStructure z w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Complex.I * wC) := by
    exact complexAlmostComplexStructure_apply z wC
  rw [hJ_app, hw_eq, hIw]
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul]
  dsimp only
  rw [map_add, map_smul, map_smul, hcomm_1]
  dsimp only
  have hJJ := isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure.apply_apply
    (stereoSphere z)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)))
  dsimp only at hJJ
  rw [hJJ, smul_neg, neg_smul, add_comm]

/-- `stereoSphere` has invertible manifold derivative at every `z : ℂ` and preserves orientation. -/
theorem isOrientationPreservingAt_stereoSphere (z : ℂ) :
    Manifold.Orientation.IsOrientationPreservingAt complexManifoldOrientationIsothermalChart
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      stereoSphere z := by
  have hd := (contMDiff_stereoSphere z).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) ((↑) : S² → ℝ³) (stereoSphere z) :=
    (contMDiff_coe_sphere (m := ∞) (stereoSphere z)).mdifferentiableAt (by simp)
  have hmv (u : ℂ) :
      mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) =
        fderiv ℝ stereoSphereVec z u := by
    have hcomp := mvfderiv_comp_apply z hcoe hd
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    rw [← hcomp]
    have heq : ((↑) : S² → ℝ³) ∘ stereoSphere = stereoSphereVec := rfl
    rw [heq, mvfderiv_eq_fderiv]; rfl
  let v1 : TangentSpace (𝓡 2) (stereoSphere z) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))
  let vI : TangentSpace (𝓡 2) (stereoSphere z) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I)
  have h1_ne : v1 ≠ 0 := by
    intro h0
    have hvec : fderiv ℝ stereoSphereVec z 1 = 0 := by
      rw [← hmv 1]
      change mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z) v1 = 0
      rw [h0, map_zero]
    have hnorm : ‖fderiv ℝ stereoSphereVec z 1‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) ^ 2 := by
      have h1I := fderiv_stereoSphereVec_one_and_I z
      have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hDpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [h1I.1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      field_simp; rw [← hns]; ring
    rw [hvec, norm_zero, zero_pow two_ne_zero] at hnorm
    have hpos : (0 : ℝ) < 4 / (1 + ‖z‖ ^ 2) ^ 2 := by positivity
    linarith
  let J := isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure
  have hI_eq : vI = J (stereoSphere z) v1 := by
    have h := (isPseudoholomorphic_stereoSphere.isPseudoholomorphicAt z).mfderiv_apply_commute
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))
    have hJ1 : complexAlmostComplexStructure z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I := by
      change complexAlmostComplexStructure z (1 : ℂ) = Complex.I
      rw [complexAlmostComplexStructure_apply, mul_one]
    rw [hJ1] at h
    exact h
  have hlin : LinearIndependent ℝ ![v1, vI] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hI_eq] at hg
    have hgJ : g 0 • J (stereoSphere z) v1 - g 1 • v1 = 0 := by
      have h := congrArg (J.toEndomorphism (stereoSphere z)) hg
      rw [map_add, map_smul, map_smul, map_zero] at h
      have hJJ : J.toEndomorphism (stereoSphere z) (J.toEndomorphism (stereoSphere z) v1) = -v1 :=
        J.apply_apply (stereoSphere z) v1
      rw [hJJ, smul_neg] at h
      simpa [sub_eq_add_neg] using h
    have hcomb : (g 0 ^ 2 + g 1 ^ 2) • v1 = 0 := by
      calc (g 0 ^ 2 + g 1 ^ 2) • v1
          = g 0 • (g 0 • v1 + g 1 • J (stereoSphere z) v1) -
              g 1 • (g 0 • J (stereoSphere z) v1 - g 1 • v1) := by
            simp only [smul_add, smul_sub, smul_smul]; module
        _ = 0 := by rw [hg, hgJ, smul_zero, smul_zero, sub_self]
    have hsq0 : g 0 ^ 2 + g 1 ^ 2 = 0 := (smul_eq_zero.mp hcomb).resolve_right h1_ne
    have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  let b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (stereoSphere z)) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
  have hb : ⇑b = ![v1, vI] := coe_basisOfLinearIndependentOfCardEqFinrank hlin _
  let eC : ℂ ≃L[ℝ] TangentSpace (𝓡 2) (stereoSphere z) :=
    (Complex.basisOneI.equiv b (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let e : TangentSpace 𝓘(ℝ, ℂ) z ≃L[ℝ] TangentSpace (𝓡 2) (stereoSphere z) := eC
  have he_eq : (e : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace (𝓡 2) (stereoSphere z)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z := by
    ext u
    let uC : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z u
    have hu_eq : u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm uC :=
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm_apply_apply u).symm
    have hu : uC = uC.re • (1 : ℂ) + uC.im • Complex.I := by
      apply Complex.ext <;> simp
    have h0 : eC (1 : ℂ) = v1 := by
      have h10 : (1 : ℂ) = Complex.basisOneI 0 := by simp [Complex.basisOneI]
      rw [h10]
      change (Complex.basisOneI.equiv b (Equiv.refl (Fin 2))) (Complex.basisOneI 0) = v1
      rw [Basis.equiv_apply, Equiv.refl_apply, hb]; rfl
    have h1 : eC Complex.I = vI := by
      have h11 : Complex.I = Complex.basisOneI 1 := by simp [Complex.basisOneI]
      rw [h11]
      change (Complex.basisOneI.equiv b (Equiv.refl (Fin 2))) (Complex.basisOneI 1) = vI
      rw [Basis.equiv_apply, Equiv.refl_apply, hb]; rfl
    rw [hu_eq]
    change eC uC = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm uC)
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      h0, h1]
  rw [Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨e, he_eq, ?_⟩
  rw [orientationAt_complexManifoldOrientation_isothermal_chart]
  have hmap : Orientation.map (Fin 2) eC.toLinearEquiv Complex.orientation = b.orientation := by
    have hbm : Complex.basisOneI.map eC.toLinearEquiv = b := by
      ext i; fin_cases i <;> simp [eC]
    rw [← hbm, Basis.orientation_map]; rfl
  change Orientation.map (Fin 2) eC.toLinearEquiv Complex.orientation = _
  rw [hmap, Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
  have hcons :
      (Fin.cons ((stereoSphere z : S²) : ℝ³) fun i : Fin 2 ↦
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z) (b i)) =
        ![((stereoSphere z : S²) : ℝ³),
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z) (b 0),
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (stereoSphere z) (b 1)] := by
    funext i; fin_cases i <;> rfl
  rw [hcons, EuclideanSpace.volumeForm_basisFun_orientation_three, ← eval₂_sphereAreaForm]
  have hb1 : b 1 = J (stereoSphere z) (b 0) := by rw [hb]; exact hI_eq
  rw [hb1]
  exact SmoothTwoForm.tames_iff.mp
    isSymplectic_sphereAreaForm.isNondegenerate.compatible_polarComplexStructure.tames
    (stereoSphere z) (b 0) (b.ne_zero 0)

/-- The explicit inverse of `stereoSphere` on `S² \ {southPole}`. -/
def stereoSphereInv (p : S²) : ℂ :=
  ⟨ofLp (p : ℝ³) 0 / (1 + ofLp (p : ℝ³) 2), ofLp (p : ℝ³) 1 / (1 + ofLp (p : ℝ³) 2)⟩

theorem stereoSphereInv_stereoSphere (z : ℂ) : stereoSphereInv (stereoSphere z) = z := by
  have hD : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hdenom : 1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
    field_simp; ring
  apply Complex.ext <;> simp only [stereoSphereInv, coe_stereoSphere, stereoSphereVec, ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hdenom] <;> field_simp

theorem stereoSphere_stereoSphereInv {p : S²} (hp : p ≠ southPole) :
    stereoSphere (stereoSphereInv p) = p := by
  have hnorm : ofLp (p : ℝ³) 0 ^ 2 + ofLp (p : ℝ³) 1 ^ 2 + ofLp (p : ℝ³) 2 ^ 2 = 1 := by
    have h1 : ‖(p : ℝ³)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hp2 : 1 + ofLp (p : ℝ³) 2 ≠ 0 := by
    intro h0
    apply hp
    have h2 : ofLp (p : ℝ³) 2 = -1 := by linarith
    have h0' : ofLp (p : ℝ³) 0 = 0 := by nlinarith [sq_nonneg (ofLp (p : ℝ³) 1)]
    have h1' : ofLp (p : ℝ³) 1 = 0 := by nlinarith [sq_nonneg (ofLp (p : ℝ³) 0)]
    apply Subtype.ext; ext i; fin_cases i <;> simp [southPole, h0', h1', h2]
  have hns : ‖stereoSphereInv p‖ ^ 2 =
      (ofLp (p : ℝ³) 0 ^ 2 + ofLp (p : ℝ³) 1 ^ 2) / (1 + ofLp (p : ℝ³) 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [stereoSphereInv]; field_simp
  have hdenom : 1 + ‖stereoSphereInv p‖ ^ 2 = 2 / (1 + ofLp (p : ℝ³) 2) := by
    rw [hns]; field_simp; nlinarith
  apply Subtype.ext; ext i
  fin_cases i
  · change ofLp (stereoSphere (stereoSphereInv p) : ℝ³) 0 = ofLp (p : ℝ³) 0
    rw [coe_stereoSphere, stereoSphereVec, ofLp_toLp, hdenom]
    simp only [Matrix.cons_val_zero, stereoSphereInv]; field_simp
  · change ofLp (stereoSphere (stereoSphereInv p) : ℝ³) 1 = ofLp (p : ℝ³) 1
    rw [coe_stereoSphere, stereoSphereVec, ofLp_toLp, hdenom]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, stereoSphereInv]; field_simp
  · change ofLp (stereoSphere (stereoSphereInv p) : ℝ³) 2 = ofLp (p : ℝ³) 2
    rw [coe_stereoSphere, stereoSphereVec, ofLp_toLp, hdenom, hns]
    simp only [Matrix.cons_val]; field_simp; nlinarith

theorem range_stereoSphere : range stereoSphere = {southPole}ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩; exact stereoSphere_ne_southPole z
  · intro hp; exact ⟨stereoSphereInv p, stereoSphere_stereoSphereInv hp⟩

theorem isOpenEmbedding_stereoSphere : IsOpenEmbedding stereoSphere := by
  have hcont_inv : ContinuousOn stereoSphereInv {southPole}ᶜ := by
    have hne : ∀ p ∈ ({southPole}ᶜ : Set S²), 1 + ofLp (p : ℝ³) 2 ≠ 0 := fun p hp h0 ↦ by
      have hnorm : ofLp (p : ℝ³) 0 ^ 2 + ofLp (p : ℝ³) 1 ^ 2 + ofLp (p : ℝ³) 2 ^ 2 = 1 := by
        have h1 : ‖(p : ℝ³)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have h2 : ofLp (p : ℝ³) 2 = -1 := by linarith
      have h0' : ofLp (p : ℝ³) 0 = 0 := by nlinarith [sq_nonneg (ofLp (p : ℝ³) 1)]
      have h1' : ofLp (p : ℝ³) 1 = 0 := by nlinarith [sq_nonneg (ofLp (p : ℝ³) 0)]
      exact hp (Subtype.ext <| by ext i; fin_cases i <;> simp [southPole, h0', h1', h2])
    have hc (i : Fin 3) : Continuous (fun p : S² ↦ ofLp (p : ℝ³) i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
    refine Complex.continuous_ofReal.comp_continuousOn ((hc 0).continuousOn.div
      (continuousOn_const.add (hc 2).continuousOn) hne) |>.add
        ((Complex.continuous_ofReal.comp_continuousOn ((hc 1).continuousOn.div
          (continuousOn_const.add (hc 2).continuousOn) hne)).mul
            (continuousOn_const (c := Complex.I))) |>.congr ?_
    intro p _
    apply Complex.ext
    · simp only [stereoSphereInv, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Function.comp_apply, Pi.add_apply,
        Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
      ring
    · simp only [stereoSphereInv, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Function.comp_apply, Pi.add_apply,
        Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
      ring
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    contMDiff_stereoSphere.continuous
    (Function.LeftInverse.injective stereoSphereInv_stereoSphere) ?_
  intro U hU
  have heq : stereoSphere '' U = {southPole}ᶜ ∩ stereoSphereInv ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨stereoSphere_ne_southPole z, by rwa [mem_preimage, stereoSphereInv_stereoSphere]⟩
    · rintro ⟨hp, hpu⟩
      exact ⟨stereoSphereInv p, hpu, stereoSphere_stereoSphereInv hp⟩
  rw [heq]
  exact hcont_inv.isOpen_inter_preimage isOpen_compl_singleton hU

/-- The 180° rotation `(a, b, c) ↦ (a, -b, -c)` in `SO(3)` exchanging `northPole` and
`southPole`. -/
def rotXPi : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![ofLp v 0, -ofLp v 1, -ofLp v 2]
  invFun v := toLp 2 ![ofLp v 0, -ofLp v 1, -ofLp v 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(toLp 2 ![ofLp v 0, -ofLp v 1, -ofLp v 2] : ℝ³)‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [norm_neg]

theorem rotXPi_apply (v : ℝ³) :
    rotXPi v = toLp 2 ![ofLp v 0, -ofLp v 1, -ofLp v 2] := by rfl

theorem det_rotXPi : rotXPi.toLinearEquiv.toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis rotXPi.toLinearEquiv.toLinearMap =
      !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, show (rotXPi.toLinearEquiv.toLinearMap _) = rotXPi _
        from rfl, rotXPi_apply]
  rw [hm, Matrix.det_fin_three]
  norm_num

/-- Every orientation-preserving linear isometry `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` (`det R = 1`) induces a
smooth pseudoholomorphic orientation-preserving diffeomorphism of `S²`. -/
theorem specialOrthogonal_sphere_properties (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hdet : R.toLinearEquiv.toLinearMap.det = 1) :
    let f : S² → S² := R.unitSphereEquiv
    ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧
    IsPseudoholomorphic
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure f ∧
    (∀ x : S², Manifold.Orientation.IsOrientationPreservingAt
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation f x) := by
  intro f
  have hcoeD : ⇑(LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) R ∞) = f := by
    rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
  have hsmooth : ContMDiff (𝓡 2) (𝓡 2) ∞ f := by
    rw [← hcoeD]
    exact (LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) R ∞).contMDiff
  have hmv (x : S²) (v : TangentSpace (𝓡 2) x) :
      mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (f x) (mfderiv (𝓡 2) (𝓡 2) f x v) =
        R (mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v) :=
    LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv R x v
  have hg (x : S²) (u v : TangentSpace (𝓡 2) x) :
      ⟪mfderiv (𝓡 2) (𝓡 2) f x u, mfderiv (𝓡 2) (𝓡 2) f x v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [inner_tangentSpace_sphere, inner_tangentSpace_sphere, hmv, hmv, R.inner_map_map]
  have hvol (v : Fin 3 → ℝ³) :
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm (fun i ↦ R (v i)) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm v := by
    let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [B.orientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
      Basis.det_apply, Basis.det_apply]
    have hm : B.toMatrix (fun i ↦ R (v i)) =
        LinearMap.toMatrix B B R.toLinearEquiv.toLinearMap * B.toMatrix v := by
      ext i j
      rw [Basis.toMatrix_apply, Matrix.mul_apply]
      have h1 := LinearMap.toMatrix_mulVec_repr B B R.toLinearEquiv.toLinearMap (v j)
      simpa [Matrix.mulVec, dotProduct, Basis.toMatrix_apply] using (congrFun h1 i).symm
    rw [hm, Matrix.det_mul, LinearMap.det_toMatrix, hdet, one_mul]
  have hσ (x : S²) (u v : TangentSpace (𝓡 2) x) :
      sphereAreaForm.eval₂ (f x) (mfderiv (𝓡 2) (𝓡 2) f x u) (mfderiv (𝓡 2) (𝓡 2) f x v) =
        sphereAreaForm.eval₂ x u v := by
    rw [eval₂_sphereAreaForm, eval₂_sphereAreaForm,
      ← EuclideanSpace.volumeForm_basisFun_orientation_three,
      ← EuclideanSpace.volumeForm_basisFun_orientation_three]
    have harg :
        ![((f x : S²) : ℝ³),
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (f x) (mfderiv (𝓡 2) (𝓡 2) f x u),
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (f x) (mfderiv (𝓡 2) (𝓡 2) f x v)] =
        fun j : Fin 3 ↦ R (![(x : ℝ³),
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x u,
          mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x v] j) := by
      ext j; fin_cases j
      · exact congrArg (fun w : ℝ³ ↦ ofLp w _) (LinearIsometryEquiv.coe_unitSphereEquiv_apply R x)
      · exact congrArg (fun w : ℝ³ ↦ ofLp w _) (hmv x u)
      · exact congrArg (fun w : ℝ³ ↦ ofLp w _) (hmv x v)
    rw [harg, hvol]
  have hhol : IsPseudoholomorphic
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure f := by
    rw [isPseudoholomorphic_iff]
    intro x
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      ((hsmooth x).mdifferentiableAt (by simp)).hasMFDerivAt fun v ↦ ?_
    exact isSymplectic_sphereAreaForm.isNondegenerate.mfderiv_polarComplexStructure_apply
      isSymplectic_sphereAreaForm.isNondegenerate rfl (hg x) (hσ x) v
  refine ⟨hsmooth, hhol, fun x ↦ ?_⟩
  let e : TangentSpace (𝓡 2) x ≃L[ℝ] TangentSpace (𝓡 2) (f x) :=
    ((mfderiv (𝓡 2) (𝓡 2) f x).toLinearMap.isometryOfInner (hg x)).toLinearIsometryEquiv
      rfl |>.toContinuousLinearEquiv
  have he : (e : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) (f x)) =
      mfderiv (𝓡 2) (𝓡 2) f x := by ext v; rfl
  rw [Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨e, he, ?_⟩
  let oS := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  let b0 : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x) := b0.adjustToOrientation (oS.orientationAt x)
  have hb : b.orientation = oS.orientationAt x := Basis.orientation_adjustToOrientation _ _
  rw [← hb, ← Basis.orientation_map, Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
  have hpos := (Orientation.orientation_eq_orientationAt_sphereOrientation_iff _ b).mp hb
  have harg : (Fin.cons ((f x : S²) : ℝ³) fun i : Fin 2 ↦
      mvfderiv (𝓡 2) ((↑) : S² → ℝ³) (f x) ((b.map e.toLinearEquiv) i)) =
    fun j : Fin 3 ↦ R (Fin.cons (α := fun _ ↦ ℝ³) (x : ℝ³) (fun i : Fin 2 ↦
      mvfderiv (𝓡 2) ((↑) : S² → ℝ³) x (b i)) j) := by
    funext j
    refine Fin.cases (LinearIsometryEquiv.coe_unitSphereEquiv_apply R x) (fun i ↦ ?_) j
    simp only [Fin.cons_succ, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
    have hei : e (b i) = mfderiv (𝓡 2) (𝓡 2) f x (b i) := DFunLike.congr_fun he (b i)
    rw [hei]
    exact hmv x (b i)
  rw [harg, hvol]
  exact hpos

/-- Inverse stereographic projection from the north pole:
`stereoSouth z = rotXPi (stereoSphere z)`. It sends `0` to `southPole` and satisfies
`stereoSouth z = stereoSphere z⁻¹` for `z ≠ 0`. -/
def stereoSouth (z : ℂ) : S² := rotXPi.unitSphereEquiv (stereoSphere z)

@[simp]
theorem stereoSouth_zero : stereoSouth 0 = southPole := by
  apply Subtype.ext; ext i
  rw [stereoSouth, stereoSphere_zero, LinearIsometryEquiv.coe_unitSphereEquiv_apply, rotXPi_apply]
  fin_cases i <;> simp [northPole, southPole]

theorem stereoSouth_eq_stereoSphere_inv {z : ℂ} (hz : z ≠ 0) :
    stereoSouth z = stereoSphere z⁻¹ := by
  have hns : 0 < ‖z‖ ^ 2 := by positivity
  have hD1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hinv_re : z⁻¹.re = z.re / ‖z‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hinv_im : z⁻¹.im = -(z.im / ‖z‖ ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
  have hinv_norm : ‖z⁻¹‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by simp [inv_pow]
  apply Subtype.ext; ext i
  rw [stereoSouth, LinearIsometryEquiv.coe_unitSphereEquiv_apply, rotXPi_apply, coe_stereoSphere,
    coe_stereoSphere, stereoSphereVec, stereoSphereVec]
  fin_cases i
  · change 2 * z.re / (1 + ‖z‖ ^ 2) = 2 * z⁻¹.re / (1 + ‖z⁻¹‖ ^ 2)
    rw [hinv_re, hinv_norm]; field_simp; ring
  · change -(2 * z.im / (1 + ‖z‖ ^ 2)) = 2 * z⁻¹.im / (1 + ‖z⁻¹‖ ^ 2)
    rw [hinv_im, hinv_norm]; field_simp; ring
  · change -((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) = (1 - ‖z⁻¹‖ ^ 2) / (1 + ‖z⁻¹‖ ^ 2)
    rw [hinv_norm]; field_simp; ring

theorem contMDiff_stereoSouth : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ stereoSouth :=
  (specialOrthogonal_sphere_properties rotXPi det_rotXPi).1.comp contMDiff_stereoSphere

theorem isPseudoholomorphic_stereoSouth :
    IsPseudoholomorphic complexAlmostComplexStructure
      isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure stereoSouth :=
  (specialOrthogonal_sphere_properties rotXPi det_rotXPi).2.1.comp
    isPseudoholomorphic_stereoSphere

theorem isOpenEmbedding_stereoSouth : IsOpenEmbedding stereoSouth := by
  have hcoe : stereoSouth =
      (LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) rotXPi ∞).toHomeomorph ∘
        stereoSphere := by
    funext z
    simp [stereoSouth, ← Diffeomorph.coe_toEquiv,
      LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
  rw [hcoe]
  exact (LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) rotXPi
    ∞).toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_stereoSphere

/-- **`SO(3)` transitivity on `S²`.** For every `x₀ : S²`, there exists a smooth
pseudoholomorphic orientation-preserving diffeomorphism `R` of `S²` taking `northPole` to `x₀`
that preserves symplectic areas. -/
theorem exists_specialOrthogonal_sphere_map (x₀ : S²) :
    ∃ R : S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²,
      R northPole = x₀ ∧
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure R ∧
      ∀ x : S², Manifold.Orientation.IsOrientationPreservingAt
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation R x := by
  obtain ⟨U, hU⟩ :=
    (LinearIsometryEquiv.isPretransitive_unitSphere (𝕜 := ℝ)).exists_smul_eq northPole x₀
  have hU_apply : U.unitSphereEquiv northPole = x₀ := Subtype.ext <| by
    simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hU
  let reflY : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toFun := fun v ↦ toLp 2 ![ofLp v 0, -ofLp v 1, ofLp v 2]
      invFun := fun v ↦ toLp 2 ![ofLp v 0, -ofLp v 1, ofLp v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun v ↦ by
        change ‖(toLp 2 ![ofLp v 0, -ofLp v 1, ofLp v 2] : ℝ³)‖ = ‖v‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [norm_neg] }
  have hreflY_apply : ∀ v : ℝ³, reflY v = toLp 2 ![ofLp v 0, -ofLp v 1, ofLp v 2] := fun _ ↦ rfl
  have hreflY_np : reflY.unitSphereEquiv northPole = northPole := by
    apply Subtype.ext; ext i
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, hreflY_apply]
    fin_cases i <;> simp [northPole]
  have hreflY_det : reflY.toLinearEquiv.toLinearMap.det = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis reflY.toLinearEquiv.toLinearMap =
        !![1, 0, 0; 0, -1, 0; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, show (reflY.toLinearEquiv.toLinearMap _) = reflY _
          from rfl, hreflY_apply]
    rw [hm, Matrix.det_fin_three]; norm_num
  have hU_det : U.toLinearEquiv.toLinearMap.det = 1 ∨ U.toLinearEquiv.toLinearMap.det = -1 := by
    let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let M := LinearMap.toMatrix B B U.toLinearEquiv.toLinearMap
    have hMtM : Mᵀ * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hM_entry : ∀ k l, M k l = ofLp (U (B l)) k := fun k l ↦ by
        simp [M, B, LinearMap.toMatrix_apply]
      have hsum : ∑ k : Fin 3, Mᵀ i k * M k j = ⟪U (B i), U (B j)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Matrix.transpose_apply, hM_entry, mul_comm]
      rw [hsum, U.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases hij : i = j
      · subst hij; simp [B]
      · simp [B, hij]
    have hsq : M.det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det hMtM
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      linarith [sq M.det]
    have hdetM : U.toLinearEquiv.toLinearMap.det = M.det :=
      (LinearMap.det_toMatrix B U.toLinearEquiv.toLinearMap).symm
    rw [hdetM]
    exact sq_eq_one_iff.mp hsq
  obtain ⟨R, hR_np, hR_det⟩ : ∃ R : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      R.unitSphereEquiv northPole = x₀ ∧ R.toLinearEquiv.toLinearMap.det = 1 := by
    rcases hU_det with h1 | hm1
    · exact ⟨U, hU_apply, h1⟩
    · refine ⟨reflY.trans U, ?_, ?_⟩
      · simp [hreflY_np, hU_apply]
      · change (U.toLinearEquiv.toLinearMap.comp reflY.toLinearEquiv.toLinearMap).det = 1
        rw [LinearMap.det_comp, hm1, hreflY_det]; norm_num
  have hP := specialOrthogonal_sphere_properties R hR_det
  let D : S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S² := LinearIsometryEquiv.unitSphereDiffeomorph (n := 2) (k := 2) R ∞
  have hcoeD : ⇑D = ⇑R.unitSphereEquiv := by
    rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
  refine ⟨D, by rw [hcoeD]; exact hR_np, ?_, ?_⟩
  · rw [hcoeD]; exact hP.2.1
  · intro x; rw [hcoeD]; exact hP.2.2 x

/-- **Exact sphere symplectic area formula.** For any smooth map `v : S² → M` into a manifold
carrying a smooth two-form `σ`, the planar area density `complexAreaDensity σ (v ∘ stereoSphere)`
is integrable on `ℂ` and its Lebesgue integral equals the symplectic area of `v` over `S²`. -/
theorem integralTopForm_sphere_eq_integral_complexAreaDensity {E' H' M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) {v : S² → M} (hv : ContMDiff (𝓡 2) I' ∞ v) :
    Integrable (complexAreaDensity σ (v ∘ stereoSphere)) ∧
      integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        (SmoothForm.mpullback v hv σ).val =
        ∫ z : ℂ, complexAreaDensity σ (v ∘ stereoSphere) z := by
  let oS := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  obtain ⟨l, hl⟩ := oS.exists_lift
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have heℂ_B : ∀ i : Fin 2, eℂ (B i) = Complex.basisOneI i := fun i ↦ by
    fin_cases i <;> simp [eℂ, B, Complex.orthonormalBasisOneI, Complex.basisOneI]
  let Q : EuclideanSpace ℝ (Fin 2) → S² := stereoSphere ∘ eℂ
  have hQ_img : Q '' (univ : Set (EuclideanSpace ℝ (Fin 2))) = ({southPole} : Set S²)ᶜ := by
    rw [image_univ, range_comp, eℂ.surjective.range_eq, image_univ, range_stereoSphere]
  have hQ_inj : InjOn Q univ :=
    ((Function.LeftInverse.injective stereoSphereInv_stereoSphere).comp eℂ.injective).injOn
  have he_exists (z : EuclideanSpace ℝ (Fin 2)) :
      ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace (𝓡 2) (Q z),
        HasMFDerivAt (𝓡 2) (𝓡 2) Q z
          (e.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap) ∧
        Orientation.map (Fin 2) e.toLinearEquiv B.orientation = l.orientationAt (Q z) := by
    obtain ⟨es, hes_eq, hes_or⟩ :=
      (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
        (isOrientationPreservingAt_stereoSphere (eℂ z))
    let es' : ℂ ≃L[ℝ] TangentSpace (𝓡 2) (Q z) := es
    refine ⟨eℂ.toContinuousLinearEquiv.trans es', ?_, ?_⟩
    · have hd1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere (eℂ z) es.toContinuousLinearMap := by
        rw [hes_eq]
        exact ((contMDiff_stereoSphere (eℂ z)).mdifferentiableAt (by simp)).hasMFDerivAt
      have hd2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) eℂ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm.toContinuousLinearMap.comp
            (eℂ.toContinuousLinearMap.comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap)) :=
        eℂ.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
      have hclm : es.toContinuousLinearMap.comp
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm.toContinuousLinearMap.comp
            (eℂ.toContinuousLinearMap.comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap)) =
          (eℂ.toContinuousLinearEquiv.trans es').toContinuousLinearMap.comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap := by
        ext v; rfl
      rw [← hclm]
      exact hd1.comp z hd2
    · have hor : Orientation.map (Fin 2) eℂ.toLinearEquiv B.orientation =
          Complex.orientation := by
        have hBm : B.map eℂ.toLinearEquiv = Complex.basisOneI := by
          ext i; exact heℂ_B i
        rw [← Basis.orientation_map, hBm]; rfl
      have hl_at : l.orientationAt (Q z) = oS.orientationAt (Q z) := by
        rw [← hl, Manifold.Orientation.orientationAt_mk]
      rw [hl_at]
      have htrans : (eℂ.toContinuousLinearEquiv.trans es').toLinearEquiv =
          eℂ.toLinearEquiv.trans es'.toLinearEquiv := rfl
      rw [htrans, Orientation.map_trans, hor]
      have hes'_or : Orientation.map (Fin 2) es'.toLinearEquiv Complex.orientation =
          oS.orientationAt (Q z) := by
        rw [← orientationAt_complexManifoldOrientation_isothermal_chart (eℂ z)]
        exact hes_or
      exact hes'_or
  choose e he_d he_or using he_exists
  have hi : IntegrableTopForm (SmoothForm.mpullback v hv σ).val :=
    ((SmoothForm.mpullback v hv σ).isSmoothForm.of_le (m := 0) (by simp)).integrableTopForm
      (isClosed_tsupport _).isCompact B
  have hparam := integralTopForm_eq_oriented_parametrization l B
    (SmoothForm.mpullback v hv σ).val hi MeasurableSet.univ
        (countable_singleton southPole).isNullSet
    hQ_img hQ_inj e (fun z _ ↦ he_d z) (fun z _ ↦ he_or z)
  rw [hl, integrableOn_univ, Measure.restrict_univ] at hparam
  have hB_haar : B.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume
  rw [hB_haar] at hparam
  have hval (z : EuclideanSpace ℝ (Fin 2)) :
      (SmoothForm.mpullback v hv σ).val (Q z) (fun i ↦ e z (B i)) =
        complexAreaDensity σ (v ∘ stereoSphere) (eℂ z) := by
    have he_mf (w : EuclideanSpace ℝ (Fin 2)) :
        e z w = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere (eℂ z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm (eℂ w)) := by
      have h1 : mfderiv (𝓡 2) (𝓡 2) Q z =
          (e z).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap :=
        (he_d z).mfderiv
      have hd_eℂ : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun u : EuclideanSpace ℝ (Fin 2) ↦ eℂ u) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm.toContinuousLinearMap.comp
            (eℂ.toContinuousLinearMap.comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap)) :=
        eℂ.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
      have h2 := mfderiv_comp z
        ((contMDiff_stereoSphere (eℂ z)).mdifferentiableAt (by simp)) hd_eℂ.mdifferentiableAt
      rw [hd_eℂ.mfderiv] at h2
      have h12 := DFunLike.congr_fun (h1.symm.trans h2)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
      exact h12
    rw [SmoothForm.mpullback_apply, complexAreaDensity_def, SmoothBundleForm.eval₂_apply]
    have hcomp := mfderiv_comp (eℂ z) ((hv (stereoSphere (eℂ z))).mdifferentiableAt (by simp))
      ((contMDiff_stereoSphere (eℂ z)).mdifferentiableAt (by simp))
    have hcomp_app (u : ℂ) :
        mfderiv (𝓡 2) I' v (stereoSphere (eℂ z))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere (eℂ z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm u)) =
        mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSphere) (eℂ z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm u) :=
      (DFunLike.congr_fun hcomp ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm u)).symm
    congr 1
    ext i
    fin_cases i
    · change mfderiv (𝓡 2) I' v (stereoSphere (eℂ z)) (e z (B 0)) =
        mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSphere) (eℂ z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm (1 : ℂ))
      rw [he_mf (B 0), heℂ_B 0, show Complex.basisOneI 0 = 1 by simp [Complex.basisOneI],
        hcomp_app 1]
    · change mfderiv (𝓡 2) I' v (stereoSphere (eℂ z)) (e z (B 1)) =
        mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSphere) (eℂ z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (eℂ z)).symm Complex.I)
      rw [he_mf (B 1), heℂ_B 1, show Complex.basisOneI 1 = Complex.I by simp [Complex.basisOneI],
        hcomp_app Complex.I]
  have hmp : MeasurePreserving eℂ volume volume :=
    eℂ.measurePreserving
  have hint_comp : Integrable (fun z ↦ complexAreaDensity σ (v ∘ stereoSphere) (eℂ z)) volume :=
    hparam.1.congr (ae_of_all _ hval)
  refine ⟨(hmp.integrable_comp_emb eℂ.toHomeomorph.measurableEmbedding).mp hint_comp, ?_⟩
  rw [hparam.2]
  have h1 : (∫ z, (SmoothForm.mpullback v hv σ).val (Q z) (fun i ↦ e z (B i))) =
      ∫ z, complexAreaDensity σ (v ∘ stereoSphere) (eℂ z) :=
    integral_congr_ae (ae_of_all _ hval)
  rw [h1]
  exact hmp.integral_comp eℂ.toHomeomorph.measurableEmbedding _

/-- **Smooth gluing of a holomorphic plane with a smooth inversion across `0` into `S²`.**
If `w : ℂ → M` is smooth and `(complexAlmostComplexStructure, J)`-pseudoholomorphic, and
`w_inv : ℂ → M` is smooth on `ball 0 ρ` (`ρ > 0`) agreeing with `z ↦ w z⁻¹` on `ball 0 ρ \ {0}`,
then there exists a smooth pseudoholomorphic sphere `v : S² → M` with `v ∘ stereoSphere = w` and
`v southPole = w_inv 0`. -/
theorem exists_sphere_extension_of_inv_contMDiffOn {E' H' M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M]
    {J : SmoothAlmostComplexStructure I' M}
    {w w_inv : ℂ → M} {ρ : ℝ} (hρ : 0 < ρ)
    (hw_smooth : ContMDiff 𝓘(ℝ, ℂ) I' ∞ w)
    (hw_hol : IsPseudoholomorphic complexAlmostComplexStructure J w)
    (hinv_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ w_inv (ball (0 : ℂ) ρ))
    (hinv_eq : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → w_inv z = w z⁻¹) :
    ∃ v : S² → M, ContMDiff (𝓡 2) I' ∞ v ∧
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v ∧
      (∀ z : ℂ, v (stereoSphere z) = w z) ∧ v southPole = w_inv 0 := by
  classical
  let v : S² → M := fun x ↦ if x = southPole then w_inv 0 else w (stereoSphereInv x)
  have hv_stereo : ∀ z : ℂ, v (stereoSphere z) = w z := fun z ↦ by
    simp [v, stereoSphere_ne_southPole z, stereoSphereInv_stereoSphere]
  have hv_sp : v southPole = w_inv 0 := by simp [v]
  have hv_south : ∀ z ∈ ball (0 : ℂ) ρ, v (stereoSouth z) = w_inv z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · rw [hz0, stereoSouth_zero, hv_sp]
    · rw [stereoSouth_eq_stereoSphere_inv hz0, hv_stereo, hinv_eq z hz hz0]
  -- `stereoSphere` and `stereoSouth` are smooth local diffeomorphisms onto open covers of `S²`.
  have hst_ld : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ stereoSphere :=
    isLocalDiffeomorph_of_mfderiv_eq contMDiff_stereoSphere (by simp) fun z ↦ by
      obtain ⟨e, he, -⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
        (isOrientationPreservingAt_stereoSphere z)
      exact ⟨e, he⟩
  have hso_ld : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ stereoSouth :=
    isLocalDiffeomorph_of_mfderiv_eq contMDiff_stereoSouth (by simp) fun z ↦ by
      obtain ⟨e1, he1, -⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
        (isOrientationPreservingAt_stereoSphere z)
      obtain ⟨e2, he2, -⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
        ((specialOrthogonal_sphere_properties rotXPi det_rotXPi).2.2 (stereoSphere z))
      refine ⟨e1.trans e2, ?_⟩
      have hcomp := mfderiv_comp z
        (((specialOrthogonal_sphere_properties rotXPi det_rotXPi).1
          (stereoSphere z)).mdifferentiableAt (by simp))
        ((contMDiff_stereoSphere z).mdifferentiableAt (by simp))
      change (e2.toContinuousLinearMap.comp e1.toContinuousLinearMap) = _
      rw [he1, he2]
      exact hcomp.symm
  have hv_smooth : ContMDiff (𝓡 2) I' ∞ v := by
    intro x
    by_cases hx : x = southPole
    · subst hx
      let hld := hso_ld 0
      let Θ := hld.localInverse
      have hsp_src : southPole ∈ Θ.source := by
        simpa only [stereoSouth_zero] using hld.localInverse_mem_source
      have h0 : Θ southPole = 0 := by
        simpa only [stereoSouth_zero] using hld.localInverse_left_inv hld.localInverse_mem_target
      have hV : Θ ⁻¹' ball (0 : ℂ) ρ ∩ Θ.source ∈ 𝓝 southPole := by
        refine Filter.inter_mem ?_ (Θ.open_source.mem_nhds hsp_src)
        have hΘ_cont : ContinuousAt Θ southPole := by
          simpa only [stereoSouth_zero] using hld.continuousAt_localInverse
        refine hΘ_cont.preimage_mem_nhds ?_
        rw [h0]; exact isOpen_ball.mem_nhds (mem_ball_self hρ)
      have hcomp : ContMDiffAt (𝓡 2) I' ∞ (w_inv ∘ Θ) southPole :=
        (hinv_smooth.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).comp_of_eq
          (hld.contMDiffOn_localInverse.contMDiffAt (Θ.open_source.mem_nhds hsp_src)) h0
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hV] with y hy
      rw [Function.comp_apply, ← hv_south (Θ y) hy.1, hld.localInverse_right_inv hy.2]
    · set z := stereoSphereInv x
      have hzx : stereoSphere z = x := stereoSphere_stereoSphereInv hx
      let hld := hst_ld z
      let Θ := hld.localInverse
      have hx_src : x ∈ Θ.source := by
        simpa only [hzx] using hld.localInverse_mem_source
      have hcomp : ContMDiffAt (𝓡 2) I' ∞ (w ∘ Θ) x :=
        (hw_smooth (Θ x)).comp x
          (hld.contMDiffOn_localInverse.contMDiffAt (Θ.open_source.mem_nhds hx_src))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Θ.open_source.mem_nhds hx_src] with y hy
      rw [Function.comp_apply, ← hv_stereo (Θ y), hld.localInverse_right_inv hy]
  -- Verify `IsPseudoholomorphic` everywhere on `S²` using `v ∘ stereoSphere = w` and continuity.
  let JS := isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure
  have hv_hol_ne : ∀ x : S², x ≠ southPole → IsPseudoholomorphicAt JS J v x := fun x hx ↦ by
    set z := stereoSphereInv x
    have hzx : stereoSphere z = x := stereoSphere_stereoSphereInv hx
    obtain ⟨es, hes_eq, -⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
      (isOrientationPreservingAt_stereoSphere z)
    have hvd : MDifferentiableAt (𝓡 2) I' v x := (hv_smooth x).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z :=
      (contMDiff_stereoSphere z).mdifferentiableAt (by simp)
    refine isPseudoholomorphicAt_of_hasMFDerivAt hvd.hasMFDerivAt fun u ↦ ?_
    set a : TangentSpace 𝓘(ℝ, ℂ) z := es.symm (hzx.symm ▸ u)
    have ha : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z a = hzx.symm ▸ u := by
      rw [← hes_eq]; exact es.apply_symm_apply _
    have hcomp : mfderiv 𝓘(ℝ, ℂ) I' w z = (mfderiv (𝓡 2) I' v (stereoSphere z)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z) := by
      have : w = v ∘ stereoSphere := funext fun y ↦ (hv_stereo y).symm
      rw [this]
      exact mfderiv_comp z (hzx.symm ▸ hvd) hsd
    have hstep : mfderiv (𝓡 2) I' v (stereoSphere z) (JS (stereoSphere z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z a)) =
        J (v (stereoSphere z)) (mfderiv (𝓡 2) I' v (stereoSphere z)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z a)) := by
      have h1 := (isPseudoholomorphic_stereoSphere.isPseudoholomorphicAt z).mfderiv_apply_commute a
      have h2 := (hw_hol.isPseudoholomorphicAt z).mfderiv_apply_commute a
      rw [← h1]
      have h3 : mfderiv 𝓘(ℝ, ℂ) I' w z (complexAlmostComplexStructure z a) =
          mfderiv (𝓡 2) I' v (stereoSphere z)
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z (complexAlmostComplexStructure z a)) :=
        DFunLike.congr_fun hcomp (complexAlmostComplexStructure z a)
      have h4 : mfderiv 𝓘(ℝ, ℂ) I' w z a =
          mfderiv (𝓡 2) I' v (stereoSphere z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSphere z a) :=
        DFunLike.congr_fun hcomp a
      rw [← h3, h2, h4, hv_stereo]
    rw [ha] at hstep
    have hgen : ∀ (p : S²) (hp : stereoSphere z = p) (w : TangentSpace (𝓡 2) p),
        mfderiv (𝓡 2) I' v (stereoSphere z) (JS (stereoSphere z) (hp.symm ▸ w)) =
          J (v (stereoSphere z)) (mfderiv (𝓡 2) I' v (stereoSphere z) (hp.symm ▸ w)) →
        mfderiv (𝓡 2) I' v p (JS p w) = J (v p) (mfderiv (𝓡 2) I' v p w) := by
      rintro _ rfl _ h; exact h
    exact hgen x hzx u hstep
  have hv_hol_sp : IsPseudoholomorphicAt JS J v southPole := by
    have hvd : MDifferentiableAt (𝓡 2) I' v southPole :=
      (hv_smooth southPole).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 :=
      (contMDiff_stereoSouth 0).mdifferentiableAt (by simp)
    -- Show `w_inv` is pseudoholomorphic at `0` by continuity of `mfderiv` in a chart at `w_inv 0`.
    have hw_inv_hol0 : IsPseudoholomorphicAt complexAlmostComplexStructure J w_inv 0 := by
      let eM := extChartPartialDiffeomorph I' ∞ (w_inv 0)
      have h0M : w_inv 0 ∈ eM.source :=
        (mem_extChartPartialDiffeomorph_source I' ∞ (w_inv 0)).2
          BoundarylessManifold.isInteriorPoint
      have hU_mem : w_inv ⁻¹' eM.source ∩ ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) :=
        Filter.inter_mem
          (((hinv_smooth.contMDiffAt
            (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt).preimage_mem_nhds
            (eM.open_source.mem_nhds h0M))
          (isOpen_ball.mem_nhds (mem_ball_self hρ))
      obtain ⟨r', hr', hr'_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
      have hg_smooth : ContDiffOn ℝ ∞ (eM ∘ w_inv) (ball (0 : ℂ) r') :=
        contMDiffOn_iff_contDiffOn.mp <| eM.contMDiffOn_toFun.comp
          (hinv_smooth.mono (fun z hz ↦ (hr'_sub hz).2)) (fun z hz ↦ (hr'_sub hz).1)
      have hJ_cont : ContinuousAt
          (fun z ↦ J.inChart (w_inv 0) (eM (w_inv z))) 0 := by
        have hqt : eM (w_inv 0) ∈ interior (extChartAt I' (w_inv 0)).target := by
          rw [← extChartPartialDiffeomorph_target I' ∞ (w_inv 0)]; exact eM.map_source h0M
        have hJc : ContinuousAt (J.inChart (w_inv 0)) ((eM ∘ w_inv) 0) := by
          rw [← SmoothAlmostComplexStructure.toContMDiff_inChart J (w_inv 0) ⊤]
          exact ((J.toContMDiff ⊤).contDiffOn_inChart (w_inv 0)).continuousOn.continuousAt
            (Filter.mem_of_superset (isOpen_interior.mem_nhds hqt) interior_subset)
        exact hJc.comp (f := eM ∘ w_inv)
          ((hg_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).continuousAt)
      have hf_cont : ContinuousAt (fderiv ℝ (eM ∘ w_inv)) 0 :=
        (hg_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).continuousAt_fderiv
          (by simp)
      have heq_ne : ∀ z ∈ ball (0 : ℂ) r', z ≠ 0 →
          fderiv ℝ (eM ∘ w_inv) z Complex.I =
            J.inChart (w_inv 0) (eM (w_inv z)) (fderiv ℝ (eM ∘ w_inv) z 1) := by
        intro z hz hz0
        have hz_b : z ∈ ball (0 : ℂ) ρ := (hr'_sub hz).2
        have hwinv_eq : w_inv =ᶠ[𝓝 z] v ∘ stereoSouth :=
          eventually_of_mem (isOpen_ball.mem_nhds hz_b) fun y hy ↦ (hv_south y hy).symm
        have hv_ne : stereoSouth z ≠ southPole := by
          rw [stereoSouth_eq_stereoSphere_inv hz0]; exact stereoSphere_ne_southPole z⁻¹
        have hhol_z : IsPseudoholomorphicAt complexAlmostComplexStructure J w_inv z := by
          have hc := (hv_hol_ne (stereoSouth z) hv_ne).comp
            (isPseudoholomorphic_stereoSouth.isPseudoholomorphicAt z)
          have hdw : MDifferentiableAt 𝓘(ℝ, ℂ) I' w_inv z :=
            hc.mdifferentiableAt.congr_of_eventuallyEq hwinv_eq
          refine isPseudoholomorphicAt_of_hasMFDerivAt hdw.hasMFDerivAt fun u ↦ ?_
          rw [hwinv_eq.mfderiv_eq]
          have hgen : ∀ (p : M) (hp : (v ∘ stereoSouth) z = p),
              ((tangentSpaceCast I' ((v ∘ stereoSouth) z) p :
                TangentSpace I' ((v ∘ stereoSouth) z) →L[ℝ] TangentSpace I' p).comp
                (mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSouth) z))
                (complexAlmostComplexStructure z u) =
              J p (((tangentSpaceCast I' ((v ∘ stereoSouth) z) p :
                TangentSpace I' ((v ∘ stereoSouth) z) →L[ℝ] TangentSpace I' p).comp
                (mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSouth) z)) u) := by
            rintro _ rfl
            simpa [tangentSpaceCast] using hc.mfderiv_apply_commute u
          exact hgen (w_inv z) hwinv_eq.self_of_nhds.symm
        have hze : w_inv z ∈ eM.source := (hr'_sub hz).1
        have hqt : eM (w_inv z) ∈ (extChartAt I' (w_inv 0)).target :=
          (extChartPartialDiffeomorph_target I' ∞ (w_inv 0) ▸ interior_subset) (eM.map_source hze)
        have heMd : MDifferentiableAt I' 𝓘(ℝ, E') eM (w_inv z) :=
          (eM.contMDiffOn_toFun.contMDiffAt (eM.open_source.mem_nhds hze)).mdifferentiableAt
            (by simp)
        have hfd (u : ℂ) : fderiv ℝ (eM ∘ w_inv) z u =
            mfderiv I' 𝓘(ℝ, E') eM (w_inv z)
              (mfderiv 𝓘(ℝ, ℂ) I' w_inv z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) := by
          have h1 := mfderiv_comp z heMd hhol_z.mdifferentiableAt
          have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E') (eM ∘ w_inv) z = fderiv ℝ (eM ∘ w_inv) z :=
            mfderiv_eq_fderiv
          rw [← h2, h1]; rfl
        have hI := hhol_z.mfderiv_apply_commute
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))
        have hI' : mfderiv 𝓘(ℝ, ℂ) I' w_inv z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I) =
            J (w_inv z) (mfderiv 𝓘(ℝ, ℂ) I' w_inv z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ))) := by
          have hJ1 : complexAlmostComplexStructure z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)) =
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I := by
            change complexAlmostComplexStructure z (1 : ℂ) = Complex.I
            rw [complexAlmostComplexStructure_apply, mul_one]
          rw [hJ1] at hI
          exact hI
        have he_fun : (eM : M → E') = extChartAt I' (w_inv 0) :=
          coe_extChartPartialDiffeomorph I' ∞ (w_inv 0)
        have hsymm_fun : ((extChartAt I' (w_inv 0)).symm : E' → M) = eM.symm :=
          funext fun y ↦ (extChartPartialDiffeomorph_symm_apply I' ∞ (w_inv 0) y).symm
        have hsymm_val : (extChartAt I' (w_inv 0)).symm (eM (w_inv z)) = w_inv z := by
          rw [← extChartPartialDiffeomorph_symm_apply I' ∞ (w_inv 0), eM.left_inv hze]
        have hes_d : MDifferentiableAt 𝓘(ℝ, E') I' eM.symm (eM (w_inv z)) :=
          (eM.contMDiffOn_invFun.contMDiffAt
            (eM.open_target.mem_nhds (eM.map_source hze))).mdifferentiableAt (by simp)
        have hmf_s : mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' (w_inv 0)).symm (Set.range I')
            (eM (w_inv z)) = mfderiv 𝓘(ℝ, E') I' eM.symm (eM (w_inv z)) := by
          have hrg_sub : eM.target ⊆ Set.range I' := fun y hy ↦
            ((extChartAt_target I' (w_inv 0) ▸ (extChartPartialDiffeomorph_target I' ∞ (w_inv 0) ▸
              interior_subset) hy).2)
          have hum : UniqueMDiffWithinAt 𝓘(ℝ, E') (Set.range I') (eM (w_inv z)) :=
            (eM.open_target.uniqueMDiffOn _ (eM.map_source hze)).mono hrg_sub
          rw [hsymm_fun, mfderivWithin_eq_mfderiv hum hes_d]
        rw [J.inChart_apply_eq_mfderiv (w_inv 0) hqt]
        have hleft : mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' (w_inv 0)).symm (Set.range I')
            (eM (w_inv z)) (fderiv ℝ (eM ∘ w_inv) z 1) =
            mfderiv 𝓘(ℝ, ℂ) I' w_inv z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ)) := by
          rw [hmf_s, hfd 1]
          exact eM.toOpenPartialHomeomorph.mfderiv_symm_apply_mfderiv_apply hze heMd hes_d _
        rw [hleft, hsymm_val, ← he_fun, hfd Complex.I, hI']
      -- Pass to the limit along `z_n = r' / (n + 2) → 0`.
      have heq0 : fderiv ℝ (eM ∘ w_inv) 0 Complex.I =
          J.inChart (w_inv 0) (eM (w_inv 0)) (fderiv ℝ (eM ∘ w_inv) 0 1) := by
        let seq : ℕ → ℂ := fun n ↦ ((r' / ((n : ℝ) + 2) : ℝ) : ℂ)
        have hseq_t : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
          have hr : Tendsto (fun n : ℕ ↦ r' / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq, Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        have hL : Tendsto (fun n ↦ fderiv ℝ (eM ∘ w_inv) (seq n) Complex.I) atTop
            (𝓝 (fderiv ℝ (eM ∘ w_inv) 0 Complex.I)) :=
          ((hf_cont.clm_apply continuousAt_const).tendsto).comp hseq_t
        have hR : Tendsto (fun n ↦ J.inChart (w_inv 0) (eM (w_inv (seq n)))
            (fderiv ℝ (eM ∘ w_inv) (seq n) 1)) atTop
            (𝓝 (J.inChart (w_inv 0) (eM (w_inv 0)) (fderiv ℝ (eM ∘ w_inv) 0 1))) :=
          ((hJ_cont.clm_apply (hf_cont.clm_apply continuousAt_const)).tendsto).comp hseq_t
        refine tendsto_nhds_unique hL (hR.congr fun n ↦ (heq_ne (seq n) ?_ ?_).symm)
        · simp only [seq, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < r' / ((n : ℝ) + 2))]
          exact div_lt_self hr' (by linarith)
        · simp only [seq, ne_eq, Complex.ofReal_eq_zero]
          exact (div_pos hr' (by positivity)).ne'
      -- Pull `heq0` back from `eM` to `T_{w_inv 0} M`.
      have hwinv_d0 : MDifferentiableAt 𝓘(ℝ, ℂ) I' w_inv 0 :=
        (hinv_smooth.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).mdifferentiableAt
          (by simp)
      have heMd0 : MDifferentiableAt I' 𝓘(ℝ, E') eM (w_inv 0) :=
        (eM.contMDiffOn_toFun.contMDiffAt (eM.open_source.mem_nhds h0M)).mdifferentiableAt
          (by simp)
      have heM_inj : Function.Injective (mfderiv I' 𝓘(ℝ, E') eM (w_inv 0)) := by
        have hes0 : MDifferentiableAt 𝓘(ℝ, E') I' eM.symm (eM (w_inv 0)) :=
          (eM.contMDiffOn_invFun.contMDiffAt
            (eM.open_target.mem_nhds (eM.map_source h0M))).mdifferentiableAt (by simp)
        exact Function.LeftInverse.injective fun v ↦
          eM.toOpenPartialHomeomorph.mfderiv_symm_apply_mfderiv_apply h0M heMd0 hes0 v
      have hcomm0 : mfderiv 𝓘(ℝ, ℂ) I' w_inv 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm Complex.I) =
          J (w_inv 0) (mfderiv 𝓘(ℝ, ℂ) I' w_inv 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ))) := by
        apply heM_inj
        have hfd0 (u : ℂ) : fderiv ℝ (eM ∘ w_inv) 0 u =
            mfderiv I' 𝓘(ℝ, E') eM (w_inv 0)
              (mfderiv 𝓘(ℝ, ℂ) I' w_inv 0
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm u)) := by
          have h1 := mfderiv_comp 0 heMd0 hwinv_d0
          have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E') (eM ∘ w_inv) 0 = fderiv ℝ (eM ∘ w_inv) 0 :=
            mfderiv_eq_fderiv
          rw [← h2, h1]; rfl
        have h0eq : eM (w_inv 0) = extChartAt I' (w_inv 0) (w_inv 0) :=
          congrFun (coe_extChartPartialDiffeomorph I' ∞ (w_inv 0)) (w_inv 0)
        have he_fun : (eM : M → E') = extChartAt I' (w_inv 0) :=
          coe_extChartPartialDiffeomorph I' ∞ (w_inv 0)
        rw [← hfd0 Complex.I, heq0, h0eq,
          ← SmoothAlmostComplexStructure.toContMDiff_inChart J (w_inv 0) ⊤,
          ContMDiffAlmostComplexStructure.inChart_extChartAt_self, hfd0 1, he_fun,
          mfderiv_extChartAt_self]
        simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
        rfl
      refine isPseudoholomorphicAt_of_hasMFDerivAt hwinv_d0.hasMFDerivAt fun u ↦ ?_
      let uC : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ) u
      have hu_eq : u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm uC :=
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm_apply_apply u).symm
      have hu : uC = uC.re • (1 : ℂ) + uC.im • Complex.I := by
        apply Complex.ext <;> simp
      have hIu : Complex.I * uC = (-uC.im : ℝ) • (1 : ℂ) + (uC.re : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      have hJ_app : complexAlmostComplexStructure (0 : ℂ) u =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (Complex.I * uC) := by
        exact complexAlmostComplexStructure_apply (0 : ℂ) uC
      rw [hJ_app, hu_eq, hIu]
      conv_rhs => rw [hu]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        map_add, map_smul, map_smul]
      dsimp only
      rw [map_add, map_smul, map_smul, hcomm0]
      dsimp only
      have hJJ := J.apply_apply (w_inv 0)
        (mfderiv 𝓘(ℝ, ℂ) I' w_inv 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ)))
      dsimp only at hJJ
      rw [hJJ, smul_neg, neg_smul, add_comm]
    -- Transport pseudoholomorphicity from `w_inv = v ∘ stereoSouth` to `v` at `southPole`.
    obtain ⟨es, hes_eq⟩ := (hso_ld 0).isInvertible_mfderiv (by simp)
    refine isPseudoholomorphicAt_of_hasMFDerivAt hvd.hasMFDerivAt fun u ↦ ?_
    set a : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := es.symm (stereoSouth_zero.symm ▸ u)
    have ha : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a = stereoSouth_zero.symm ▸ u := by
      rw [← hes_eq]; exact es.apply_symm_apply _
    have hcomp_eq : w_inv =ᶠ[𝓝 (0 : ℂ)] v ∘ stereoSouth :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun z hz ↦ (hv_south z hz).symm
    have hstep : mfderiv (𝓡 2) I' v (stereoSouth 0) (JS (stereoSouth 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a)) =
        J (v (stereoSouth 0)) (mfderiv (𝓡 2) I' v (stereoSouth 0)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a)) := by
      have hgen : ∀ (p : M) (hp : (v ∘ stereoSouth) 0 = p)
          (f : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →L[ℝ] TangentSpace I' p),
          f = (tangentSpaceCast I' ((v ∘ stereoSouth) 0) p :
            TangentSpace I' ((v ∘ stereoSouth) 0) →L[ℝ] TangentSpace I' p).comp
            (mfderiv 𝓘(ℝ, ℂ) I' (v ∘ stereoSouth) 0) →
          f (complexAlmostComplexStructure 0 a) = J p (f a) →
          mfderiv (𝓡 2) I' v (stereoSouth 0)
            (JS (stereoSouth 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a)) =
          J (v (stereoSouth 0))
            (mfderiv (𝓡 2) I' v (stereoSouth 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a)) := by
        rintro _ rfl f hf hcomm
        have h1 := (isPseudoholomorphic_stereoSouth.isPseudoholomorphicAt 0).mfderiv_apply_commute a
        have hmc := mfderiv_comp 0 (stereoSouth_zero.symm ▸ hvd) hsd
        have hfeq : f = (mfderiv (𝓡 2) I' v (stereoSouth 0)).comp
            (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0) := by
          ext w
          have hw := DFunLike.congr_fun hf w
          have hm := DFunLike.congr_fun hmc w
          simpa [tangentSpaceCast] using hw.trans hm
        have h3 : f (complexAlmostComplexStructure 0 a) =
            mfderiv (𝓡 2) I' v (stereoSouth 0)
              (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 (complexAlmostComplexStructure 0 a)) :=
          DFunLike.congr_fun hfeq (complexAlmostComplexStructure 0 a)
        have h4 : f a =
            mfderiv (𝓡 2) I' v (stereoSouth 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoSouth 0 a) :=
          DFunLike.congr_fun hfeq a
        rw [← h1, ← h3, hcomm, h4]; rfl
      exact hgen (w_inv 0) (by simp [Function.comp_apply, stereoSouth_zero, hv_sp])
        (mfderiv 𝓘(ℝ, ℂ) I' w_inv 0) hcomp_eq.mfderiv_eq (hw_inv_hol0.mfderiv_apply_commute a)
    rw [ha] at hstep
    have hgen : ∀ (p : S²) (hp : stereoSouth 0 = p) (w : TangentSpace (𝓡 2) p),
        mfderiv (𝓡 2) I' v (stereoSouth 0) (JS (stereoSouth 0) (hp.symm ▸ w)) =
          J (v (stereoSouth 0)) (mfderiv (𝓡 2) I' v (stereoSouth 0) (hp.symm ▸ w)) →
        mfderiv (𝓡 2) I' v p (JS p w) = J (v p) (mfderiv (𝓡 2) I' v p w) := by
      rintro _ rfl _ h; exact h
    exact hgen southPole stereoSouth_zero u hstep
  refine ⟨v, hv_smooth, isPseudoholomorphic_iff.2 fun x ↦ ?_, hv_stereo, hv_sp⟩
  by_cases hx : x = southPole
  · exact hx ▸ hv_hol_sp
  · exact hv_hol_ne x hx

end TauCeti
