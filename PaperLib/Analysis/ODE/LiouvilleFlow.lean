/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Liouville's Theorem for Smooth ODE Flows and Hamiltonian Evolutions

This module develops Liouville's trace-determinant theorem and phase-space volume preservation for
smooth and Lipschitz ODE flows on finite-dimensional real normed spaces, together with autonomous
and time-dependent Hamiltonian evolutions on symplectic vector spaces:

1. **Operator-valued Liouville–Jacobi formula**: transferring
   `Matrix.hasDerivWithinAt_det_of_mul_left` and `Matrix.det_eq_exp_integral_trace_mul` across a
   finite basis yields derivative and exponential determinant identities for `X' = A t ∘L X t`.
2. **Variational equation and Jacobian determinant evolution**: using Schwarz symmetry
   (`ContDiffAt.isSymmSndFDerivAt`), we prove `(d/ds) DΦ_s(x) = Dv_t(Φ_t(x)) ∘L DΦ_t(x)` for
   `C²` flows and deduce Liouville's determinant formula for `C²` flows, `Flow ℝ E`, and `C¹`
   globally Lipschitz autonomous/time-dependent flows.
3. **Volume preservation**: via `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`,
   divergence-free flows are `MeasurePreserving` on Borel additive Haar measures and preserve
   measures of measurable sets.
4. **Hamiltonian Liouville theorem**: every endomorphism skew-adjoint for a nondegenerate bilinear
   form has trace zero, whence `C²` Hamiltonian flows (autonomous, time-dependent, and standard
   `V × V`) preserve Haar and Lebesgue volume.
5. **Planar witnesses**: planar shear, harmonic oscillator, and expansive counterexample on `ℝ × ℝ`.

## Main declarations

* `ODE.hasDerivWithinAt_det_of_comp_left`, `ODE.hasDerivAt_det_of_comp_left`,
  `ODE.det_eq_exp_integral_trace_comp`, `ODE.det_eq_one_of_hasDerivWithinAt_comp_trace_zero`.
* `ODE.hasDerivAt_fderiv_of_contDiffAt`, `ODE.hasDerivAt_fderiv_of_contDiff`,
  `ODE.det_fderiv_eq_exp_integral_trace_of_contDiff`,
  `ODE.det_fderiv_eq_one_of_contDiff_trace_zero`, `ODE.det_fderiv_flow_eq_exp_integral_trace`,
  `ODE.det_fderiv_flow_eq_one_of_trace_zero`,
  `ODE.det_fderiv_flowOfLipschitz_eq_exp_integral_trace`,
  `ODE.det_fderiv_flowOfLipschitz_eq_one_of_trace_zero`,
  `ODE.det_fderiv_timeDependentFlow_eq_exp_integral_trace`,
  `ODE.det_fderiv_timeDependentFlow_eq_one_of_trace_zero`.
* `ODE.addHaar_image_eq_of_abs_det_fderiv_eq_one`,
  `ODE.measurePreserving_of_bijective_abs_det_fderiv_eq_one`,
  `ODE.measurePreserving_of_contDiff_trace_zero`,
  `ODE.measurePreserving_flow_of_contDiff_trace_zero`,
  `ODE.measurePreserving_flowOfLipschitz_of_trace_zero`,
  `ODE.measure_image_flowOfLipschitz_of_trace_zero`,
  `ODE.measurePreserving_timeDependentFlow_of_trace_zero`,
  `ODE.measure_image_timeDependentFlow_of_trace_zero`.
* `ODE.trace_eq_zero_of_nondegenerate_isSkewAdjoint`, `ODE.trace_eq_zero_of_symplectic_skew`,
  `ODE.trace_fderiv_hamiltonianVectorField_eq_zero`, `ODE.det_fderiv_hamiltonianFlow_eq_one`,
  `ODE.measurePreserving_hamiltonianFlow`, `ODE.measure_image_hamiltonianFlow`,
  `ODE.det_fderiv_timeDependentHamiltonianFlow_eq_one`,
  `ODE.measurePreserving_timeDependentHamiltonianFlow`,
  `ODE.measure_image_timeDependentHamiltonianFlow`, `ODE.measurePreserving_stdHamiltonianFlow`,
  `ODE.measure_image_stdHamiltonianFlow`.
* `ODE.planarShearField`, `ODE.planarShearFlow`, `ODE.measurePreserving_planarShearFlow`,
  `ODE.planarHarmonicHamiltonian`, `ODE.measurePreserving_planarHarmonicFlow`,
  `ODE.planarExpansiveField`, `ODE.planarExpansiveFlow`,
  `ODE.not_measurePreserving_planarExpansiveFlow_one`.

## References

* John E. Gray, Andrew Vogt, *The Mean: Axiomatics, Generalizations, Applications*,
  arXiv:1210.3908 (2012) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator NNReal Topology

namespace ODE

/-! ### 1. Operator-Valued Liouville–Jacobi Formula -/

section OperatorLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def basisMatrixCLM :
    (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  let b := Module.finBasis ℝ E
  { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
    cont := ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }

private lemma basisMatrixCLM_comp (T S : E →L[ℝ] E) :
    basisMatrixCLM (T.comp S) = basisMatrixCLM T * basisMatrixCLM S :=
  LinearMap.toMatrix_comp (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (Module.finBasis ℝ E) (T : E →ₗ[ℝ] E) (S : E →ₗ[ℝ] E)

private lemma det_basisMatrixCLM (T : E →L[ℝ] E) : (basisMatrixCLM T).det = T.det :=
  LinearMap.det_toMatrix (Module.finBasis ℝ E) (T : E →ₗ[ℝ] E)

private lemma trace_basisMatrixCLM (T : E →L[ℝ] E) :
    (basisMatrixCLM T).trace = LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) :=
  (LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E) (T : E →ₗ[ℝ] E)).symm

/-- **Pointwise operator Liouville–Jacobi derivative formula (within a set).** -/
theorem hasDerivWithinAt_det_of_comp_left {A X : ℝ → E →L[ℝ] E} {S : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (A t ∘L X t) S t) :
    HasDerivWithinAt (fun s ↦ (X s).det)
      (LinearMap.trace ℝ E (A t : E →ₗ[ℝ] E) * (X t).det) S t := by
  have hM : HasDerivWithinAt (fun s ↦ basisMatrixCLM (X s))
      (basisMatrixCLM (A t) * basisMatrixCLM (X t)) S t :=
    ((basisMatrixCLM (E := E)).hasFDerivAt.comp_hasDerivWithinAt t hX).congr_deriv
      (basisMatrixCLM_comp (A t) (X t))
  have hdet := Matrix.hasDerivWithinAt_det_of_mul_left
    (A := fun s ↦ basisMatrixCLM (A s)) (X := fun s ↦ basisMatrixCLM (X s)) hM
  simp only [det_basisMatrixCLM, trace_basisMatrixCLM] at hdet
  exact hdet

/-- **Pointwise operator Liouville–Jacobi derivative formula.** -/
theorem hasDerivAt_det_of_comp_left {A X : ℝ → E →L[ℝ] E} {t : ℝ}
    (hX : HasDerivAt X (A t ∘L X t) t) :
    HasDerivAt (fun s ↦ (X s).det)
      (LinearMap.trace ℝ E (A t : E →ₗ[ℝ] E) * (X t).det) t := by
  simpa only [hasDerivWithinAt_univ] using
    hasDerivWithinAt_det_of_comp_left (S := univ) hX.hasDerivWithinAt

/-- **Operator Liouville–Abel–Jacobi exponential determinant formula** for `X' = A t ∘L X t`. -/
theorem det_eq_exp_integral_trace_comp {J : Set ℝ} (hJ : J.OrdConnected)
    {A X : ℝ → E →L[ℝ] E} (hA : ContinuousOn A J)
    (hX : ∀ t ∈ J, HasDerivWithinAt X (A t ∘L X t) J t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det =
      Real.exp (∫ s in t₀..t, LinearMap.trace ℝ E (A s : E →ₗ[ℝ] E)) * (X t₀).det := by
  have hM_cont : ContinuousOn (fun s ↦ basisMatrixCLM (A s)) J :=
    (basisMatrixCLM (E := E)).continuous.comp_continuousOn hA
  have hM_deriv : ∀ s ∈ J, HasDerivWithinAt (fun r ↦ basisMatrixCLM (X r))
      (basisMatrixCLM (A s) * basisMatrixCLM (X s)) J s := fun s hs ↦
    ((basisMatrixCLM (E := E)).hasFDerivAt.comp_hasDerivWithinAt s (hX s hs)).congr_deriv
      (basisMatrixCLM_comp (A s) (X s))
  have hdet := Matrix.det_eq_exp_integral_trace_mul hJ hM_cont hM_deriv ht₀ ht
  simp only [det_basisMatrixCLM, trace_basisMatrixCLM] at hdet
  exact hdet

/-- **Traceless preservation of unit determinant** for `X' = A t ∘L X t` on `J ⊆ ℝ`. -/
theorem det_eq_one_of_hasDerivWithinAt_comp_trace_zero {J : Set ℝ} (hJ : J.OrdConnected)
    {A X : ℝ → E →L[ℝ] E} (hA : ContinuousOn A J)
    (hX : ∀ t ∈ J, HasDerivWithinAt X (A t ∘L X t) J t)
    (htr : ∀ s ∈ J, LinearMap.trace ℝ E (A s : E →ₗ[ℝ] E) = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hdet₀ : (X t₀).det = 1) :
    (X t).det = 1 := by
  rw [det_eq_exp_integral_trace_comp hJ hA hX ht₀ ht, hdet₀, mul_one]
  rw [intervalIntegral.integral_congr (fun s hs ↦ htr s (hJ.uIcc_subset ht₀ ht hs)),
    intervalIntegral.integral_zero, Real.exp_zero]

end OperatorLiouville

/-! ### 2. Variational Equation and Jacobian Determinant Evolution -/

section VariationalContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Variational equation for jointly `C²` nonautonomous maps.** -/
theorem hasDerivAt_fderiv_of_contDiffAt {Φ v : ℝ → E → E} {t : ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 (uncurry Φ) (t, x))
    (hode : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ Φ s y) (v t (Φ t y)) t)
    (hv : DifferentiableAt ℝ (v t) (Φ t x)) :
    HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x)
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) t := by
  let F : ℝ × E → E := uncurry Φ
  have hF_ev : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ F p :=
    (hΦ.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hF_s : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ F (s, x) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hF_ev
  have hF_y : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (t, y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hF_ev
  have hΦt_diff : DifferentiableAt ℝ (Φ t) x :=
    (hΦ.differentiableAt two_ne_zero).comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).differentiableAt
  have hι (s : ℝ) : HasFDerivAt (fun y : E ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp)
  have hfderiv_eq : ∀ᶠ s in 𝓝 t,
      fderiv ℝ (Φ s) x = (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [hF_s] with s hs
    exact (hs.hasFDerivAt.comp x (hι s)).fderiv
  have hF_deriv : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD_s : HasDerivAt (fun s ↦ (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    have hcurve : HasDerivAt (fun s ↦ fderiv ℝ F (s, x)) (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) t :=
      hF_deriv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact (hcurve.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))).congr_deriv
      (by simp)
  have htime_eq : ∀ᶠ y in 𝓝 x, v t (Φ t y) = fderiv ℝ F (t, y) (1, 0) := by
    filter_upwards [hF_y, hode] with y hy hy_ode
    exact ((hy.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)) rfl).unique hy_ode).symm
  have hg₁ : HasFDerivAt (fun y ↦ fderiv ℝ F (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ E (1, 0)).comp
        ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
    show HasFDerivAt ((ContinuousLinearMap.apply ℝ E (1, 0)) ∘ fderiv ℝ F ∘ Prod.mk t)
      ((ContinuousLinearMap.apply ℝ E (1, 0)).comp
        ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x from
    (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp x
      (hF_deriv.hasFDerivAt.comp x (hι t))
  have hg₂ : HasFDerivAt (fun y ↦ v t (Φ t y))
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) x :=
    hv.hasFDerivAt.comp x hΦt_diff.hasFDerivAt
  have heq_fderiv := (hg₁.congr_of_eventuallyEq htime_eq).unique hg₂
  have hsymm : IsSymmSndFDerivAt ℝ F (t, x) :=
    hΦ.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
  refine (hD_s.congr_of_eventuallyEq hfderiv_eq).congr_deriv ?_
  ext w
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.apply_apply, hsymm.eq (1, 0) (0, w)] using
    congrArg (fun L : E →L[ℝ] E ↦ L w) heq_fderiv

/-- Global `ContDiff ℝ 2` specialization of `ODE.hasDerivAt_fderiv_of_contDiffAt`. -/
theorem hasDerivAt_fderiv_of_contDiff {Φ v : ℝ → E → E} {t : ℝ} {x : E}
    (hΦ : ContDiff ℝ 2 (uncurry Φ))
    (hode : ∀ y, HasDerivAt (fun s ↦ Φ s y) (v t (Φ t y)) t)
    (hv : DifferentiableAt ℝ (v t) (Φ t x)) :
    HasDerivAt (fun s ↦ fderiv ℝ (Φ s) x)
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) t :=
  hasDerivAt_fderiv_of_contDiffAt hΦ.contDiffAt (Eventually.of_forall hode) hv

end VariationalContDiff

section FlowDeterminants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Liouville's Jacobian determinant formula for jointly `C²` nonautonomous flows.** -/
theorem det_fderiv_eq_exp_integral_trace_of_contDiff {J : Set ℝ} (hJ : J.OrdConnected)
    {Φ v : ℝ → E → E} (hΦ : ContDiff ℝ 2 (uncurry Φ))
    (hode : ∀ s ∈ J, ∀ y, HasDerivAt (fun r ↦ Φ r y) (v s (Φ s y)) s)
    (x : E) (hv_diff : ∀ s ∈ J, DifferentiableAt ℝ (v s) (Φ s x))
    (hv_cont : ContinuousOn (fun s ↦ fderiv ℝ (v s) (Φ s x)) J)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (fderiv ℝ (Φ t) x).det =
      Real.exp (∫ s in t₀..t, LinearMap.trace ℝ E (fderiv ℝ (v s) (Φ s x) : E →ₗ[ℝ] E)) *
        (fderiv ℝ (Φ t₀) x).det :=
  det_eq_exp_integral_trace_comp hJ hv_cont
    (fun s hs ↦ (hasDerivAt_fderiv_of_contDiff hΦ (hode s hs) (hv_diff s hs)).hasDerivWithinAt)
    ht₀ ht

/-- **Divergence-free unit Jacobian determinant for jointly `C²` nonautonomous flows.** -/
theorem det_fderiv_eq_one_of_contDiff_trace_zero {J : Set ℝ} (hJ : J.OrdConnected)
    {Φ v : ℝ → E → E} (hΦ : ContDiff ℝ 2 (uncurry Φ))
    (hode : ∀ s ∈ J, ∀ y, HasDerivAt (fun r ↦ Φ r y) (v s (Φ s y)) s)
    (x : E) (hv_diff : ∀ s ∈ J, DifferentiableAt ℝ (v s) (Φ s x))
    (hv_cont : ContinuousOn (fun s ↦ fderiv ℝ (v s) (Φ s x)) J)
    (htr : ∀ s ∈ J, LinearMap.trace ℝ E (fderiv ℝ (v s) (Φ s x) : E →ₗ[ℝ] E) = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hdet₀ : (fderiv ℝ (Φ t₀) x).det = 1) :
    (fderiv ℝ (Φ t) x).det = 1 :=
  det_eq_one_of_hasDerivWithinAt_comp_trace_zero hJ hv_cont
    (fun s hs ↦ (hasDerivAt_fderiv_of_contDiff hΦ (hode s hs) (hv_diff s hs)).hasDerivWithinAt)
    htr ht₀ ht hdet₀

/-- **Liouville's Jacobian determinant formula for smooth autonomous dynamical `Flow`s.** -/
theorem det_fderiv_flow_eq_exp_integral_trace (ϕ : Flow ℝ E) {v : E → E}
    (hϕ : ContDiff ℝ 2 (uncurry ϕ)) (hv : ContDiff ℝ 1 v)
    (hode : ∀ t y, HasDerivAt (fun s ↦ ϕ s y) (v (ϕ t y)) t) (t : ℝ) (x : E) :
    (fderiv ℝ (ϕ t) x).det =
      Real.exp (∫ s in (0 : ℝ)..t, LinearMap.trace ℝ E (fderiv ℝ v (ϕ s x) : E →ₗ[ℝ] E)) := by
  have hv_cont : Continuous fun s ↦ fderiv ℝ v (ϕ s x) :=
    (hv.continuous_fderiv one_ne_zero).comp (ϕ.continuous continuous_id continuous_const)
  have h := det_fderiv_eq_exp_integral_trace_of_contDiff ordConnected_univ hϕ
    (fun s _ y ↦ hode s y) x (fun s _ ↦ hv.differentiable one_ne_zero _)
    hv_cont.continuousOn (mem_univ 0) (mem_univ t)
  simpa only [Flow.map_zero, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, mul_one] using h

/-- **Unit Jacobian determinant for divergence-free `C²` dynamical `Flow`s.** -/
theorem det_fderiv_flow_eq_one_of_trace_zero (ϕ : Flow ℝ E) {v : E → E}
    (hϕ : ContDiff ℝ 2 (uncurry ϕ)) (hv : ContDiff ℝ 1 v)
    (hode : ∀ t y, HasDerivAt (fun s ↦ ϕ s y) (v (ϕ t y)) t)
    (htr : ∀ y, LinearMap.trace ℝ E (fderiv ℝ v y : E →ₗ[ℝ] E) = 0) (t : ℝ) (x : E) :
    (fderiv ℝ (ϕ t) x).det = 1 := by
  rw [det_fderiv_flow_eq_exp_integral_trace ϕ hϕ hv hode t x]
  simp only [htr, intervalIntegral.integral_zero, Real.exp_zero]

/-- **Liouville's Jacobian determinant formula for globally Lipschitz `C¹` flows.** -/
theorem det_fderiv_flowOfLipschitz_eq_exp_integral_trace {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (t : ℝ) (x : E) :
    (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det =
      Real.exp (∫ s in (0 : ℝ)..t,
        LinearMap.trace ℝ E (fderiv ℝ v (TauCeti.flowOfLipschitz v hv s x) : E →ₗ[ℝ] E)) := by
  have hcont : Continuous fun s ↦ fderiv ℝ v (TauCeti.flowOfLipschitz v hv s x) :=
    (hvs.continuous_fderiv one_ne_zero).comp
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)
  have hderiv : ∀ s ∈ univ, HasDerivWithinAt
      (fun r ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv r) x)
      ((fderiv ℝ v (TauCeti.flowOfLipschitz v hv s x)).comp
        (fderiv ℝ (TauCeti.flowOfLipschitz v hv s) x)) univ s := fun s _ ↦
    (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hvs x s).hasDerivWithinAt
  have h := det_eq_exp_integral_trace_comp ordConnected_univ hcont.continuousOn hderiv
    (mem_univ 0) (mem_univ t)
  simpa only [Flow.map_zero, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, mul_one] using h

/-- **Unit Jacobian determinant for divergence-free globally Lipschitz `C¹` flows.** -/
theorem det_fderiv_flowOfLipschitz_eq_one_of_trace_zero {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (htr : ∀ y, LinearMap.trace ℝ E (fderiv ℝ v y : E →ₗ[ℝ] E) = 0) (t : ℝ) (x : E) :
    (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det = 1 := by
  rw [det_fderiv_flowOfLipschitz_eq_exp_integral_trace hv hvs t x]
  simp only [htr, intervalIntegral.integral_zero, Real.exp_zero]

/-- **Liouville's Jacobian determinant formula for time-dependent Lipschitz `C¹` flows.** -/
theorem det_fderiv_timeDependentFlow_eq_exp_integral_trace {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 (uncurry v)) (s t : ℝ) (x : E) :
    (fderiv ℝ (TauCeti.timeDependentFlow v hv s t) x).det =
      Real.exp (∫ u in s..t, LinearMap.trace ℝ E
        (fderiv ℝ (v u) (TauCeti.timeDependentFlow v hv s u x) : E →ₗ[ℝ] E)) := by
  have hcont : Continuous fun u ↦ fderiv ℝ (v u) (TauCeti.timeDependentFlow v hv s u x) :=
    (hvs.fderiv (contDiff_zero.2 ((TauCeti.continuous_timeDependentFlow v hv).comp
      (by fun_prop : Continuous fun u : ℝ ↦ ((s, u), x)))) le_rfl).continuous
  have hderiv : ∀ u ∈ univ, HasDerivWithinAt
      (fun r ↦ fderiv ℝ (TauCeti.timeDependentFlow v hv s r) x)
      ((fderiv ℝ (v u) (TauCeti.timeDependentFlow v hv s u x)).comp
        (fderiv ℝ (TauCeti.timeDependentFlow v hv s u) x)) univ u := fun u _ ↦
    (TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hvs s u x).hasDerivWithinAt
  have h := det_eq_exp_integral_trace_comp ordConnected_univ hcont.continuousOn hderiv
    (mem_univ s) (mem_univ t)
  have hself : TauCeti.timeDependentFlow v hv s s = id :=
    funext (TauCeti.timeDependentFlow_self v hv s)
  simpa only [hself, fderiv_id,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, mul_one] using h

/-- **Unit Jacobian determinant for divergence-free time-dependent Lipschitz `C¹` flows.** -/
theorem det_fderiv_timeDependentFlow_eq_one_of_trace_zero {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 (uncurry v))
    (htr : ∀ u y, LinearMap.trace ℝ E (fderiv ℝ (v u) y : E →ₗ[ℝ] E) = 0) (s t : ℝ) (x : E) :
    (fderiv ℝ (TauCeti.timeDependentFlow v hv s t) x).det = 1 := by
  rw [det_fderiv_timeDependentFlow_eq_exp_integral_trace hv hvs s t x]
  simp only [htr, intervalIntegral.integral_zero, Real.exp_zero]

end FlowDeterminants

/-! ### 3. Volume Preservation for Divergence-Free Flows -/

section MeasurePreservingFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Image measure invariance under unit-Jacobian maps** on Borel additive Haar measures. -/
theorem addHaar_image_eq_of_abs_det_fderiv_eq_one (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {s : Set E} (hs : MeasurableSet s) (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf_inj : InjOn f s) (hdet : ∀ x ∈ s, |(fderiv ℝ f x).det| = 1) :
    μ (f '' s) = μ s := by
  have hcov := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x hx ↦ (hf_diff x hx).hasFDerivAt.hasFDerivWithinAt) hf_inj
  have hint : ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ =
      ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
    refine setLIntegral_congr_fun hs fun x hx ↦ ?_
    rw [hdet x hx, ENNReal.ofReal_one]
  rw [← hcov, hint]
  simp only [setLIntegral_one]

/-- **Measure preservation for bijective differentiable maps with unit Jacobian determinant.** -/
theorem measurePreserving_of_bijective_abs_det_fderiv_eq_one (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} (hf_bij : Bijective f) (hf_diff : Differentiable ℝ f)
    (hdet : ∀ x, |(fderiv ℝ f x).det| = 1) :
    MeasurePreserving f μ μ := by
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  refine ⟨hf_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf_meas hs]
  have himg := addHaar_image_eq_of_abs_det_fderiv_eq_one μ (hf_meas hs)
    (fun x _ ↦ hf_diff x) hf_bij.injective.injOn (fun x _ ↦ hdet x)
  rw [Set.image_preimage_eq s hf_bij.surjective] at himg
  exact himg.symm

/-- **Measure preservation for divergence-free `C²` nonautonomous flows.** -/
theorem measurePreserving_of_contDiff_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {J : Set ℝ} (hJ : J.OrdConnected) {Φ v : ℝ → E → E} (hΦ : ContDiff ℝ 2 (uncurry Φ))
    (hode : ∀ s ∈ J, ∀ y, HasDerivAt (fun r ↦ Φ r y) (v s (Φ s y)) s)
    (hv_diff : ∀ s ∈ J, ∀ y, DifferentiableAt ℝ (v s) y)
    (hv_cont : ∀ x, ContinuousOn (fun s ↦ fderiv ℝ (v s) (Φ s x)) J)
    (htr : ∀ s ∈ J, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v s) y : E →ₗ[ℝ] E) = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hdet₀ : ∀ x, (fderiv ℝ (Φ t₀) x).det = 1)
    (hbij : Bijective (Φ t)) :
    MeasurePreserving (Φ t) μ μ := by
  have hΦ_diff : Differentiable ℝ (Φ t) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  refine measurePreserving_of_bijective_abs_det_fderiv_eq_one μ hbij hΦ_diff fun x ↦ ?_
  rw [det_fderiv_eq_one_of_contDiff_trace_zero hJ hΦ hode x (fun s hs ↦ hv_diff s hs _)
    (hv_cont x) (fun s hs ↦ htr s hs _) ht₀ ht (hdet₀ x), abs_one]

/-- **Measure preservation for divergence-free `C²` continuous dynamical `Flow`s.** -/
theorem measurePreserving_flow_of_contDiff_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (ϕ : Flow ℝ E) {v : E → E} (hϕ : ContDiff ℝ 2 (uncurry ϕ)) (hv : ContDiff ℝ 1 v)
    (hode : ∀ t y, HasDerivAt (fun s ↦ ϕ s y) (v (ϕ t y)) t)
    (htr : ∀ y, LinearMap.trace ℝ E (fderiv ℝ v y : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    MeasurePreserving (ϕ t) μ μ := by
  have hbij : Bijective (ϕ t) :=
    ⟨LeftInverse.injective (ϕ.map_neg_apply_map t), RightInverse.surjective (ϕ.map_apply_map_neg t)⟩
  have hϕ_diff : Differentiable ℝ (ϕ t) :=
    (hϕ.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  refine measurePreserving_of_bijective_abs_det_fderiv_eq_one μ hbij hϕ_diff fun x ↦ ?_
  rw [det_fderiv_flow_eq_one_of_trace_zero ϕ hϕ hv hode htr t x, abs_one]

/-- **Liouville's measure preservation theorem for globally Lipschitz `C¹` flows.** -/
theorem measurePreserving_flowOfLipschitz_of_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (htr : ∀ y, LinearMap.trace ℝ E (fderiv ℝ v y : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    MeasurePreserving (TauCeti.flowOfLipschitz v hv t) μ μ := by
  have hbij : Bijective (TauCeti.flowOfLipschitz v hv t) :=
    ⟨LeftInverse.injective ((TauCeti.flowOfLipschitz v hv).map_neg_apply_map t),
      RightInverse.surjective ((TauCeti.flowOfLipschitz v hv).map_apply_map_neg t)⟩
  refine measurePreserving_of_bijective_abs_det_fderiv_eq_one μ hbij
    (TauCeti.differentiable_flowOfLipschitz_apply hv hvs t) fun x ↦ ?_
  rw [det_fderiv_flowOfLipschitz_eq_one_of_trace_zero hv hvs htr t x, abs_one]

/-- **Image measure invariance under divergence-free globally Lipschitz `C¹` flows.** -/
theorem measure_image_flowOfLipschitz_of_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (htr : ∀ y, LinearMap.trace ℝ E (fderiv ℝ v y : E →ₗ[ℝ] E) = 0)
    (t : ℝ) {s : Set E} (hs : MeasurableSet s) :
    μ (TauCeti.flowOfLipschitz v hv t '' s) = μ s :=
  addHaar_image_eq_of_abs_det_fderiv_eq_one μ hs
    (fun x _ ↦ TauCeti.differentiable_flowOfLipschitz_apply hv hvs t x)
    (LeftInverse.injective ((TauCeti.flowOfLipschitz v hv).map_neg_apply_map t)).injOn
    (fun x _ ↦ by rw [det_fderiv_flowOfLipschitz_eq_one_of_trace_zero hv hvs htr t x, abs_one])

/-- **Liouville's measure preservation theorem for time-dependent Lipschitz `C¹` flows.** -/
theorem measurePreserving_timeDependentFlow_of_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 (uncurry v))
    (htr : ∀ u y, LinearMap.trace ℝ E (fderiv ℝ (v u) y : E →ₗ[ℝ] E) = 0) (s t : ℝ) :
    MeasurePreserving (TauCeti.timeDependentFlow v hv s t) μ μ := by
  refine measurePreserving_of_bijective_abs_det_fderiv_eq_one μ
    (TauCeti.bijective_timeDependentFlow v hv s t)
    (TauCeti.differentiable_timeDependentFlow hv hvs s t) fun x ↦ ?_
  rw [det_fderiv_timeDependentFlow_eq_one_of_trace_zero hv hvs htr s t x, abs_one]

/-- **Image measure invariance under divergence-free time-dependent Lipschitz `C¹` flows.** -/
theorem measure_image_timeDependentFlow_of_trace_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 (uncurry v))
    (htr : ∀ u y, LinearMap.trace ℝ E (fderiv ℝ (v u) y : E →ₗ[ℝ] E) = 0)
    (s t : ℝ) {A : Set E} (hA : MeasurableSet A) :
    μ (TauCeti.timeDependentFlow v hv s t '' A) = μ A :=
  addHaar_image_eq_of_abs_det_fderiv_eq_one μ hA
    (fun x _ ↦ TauCeti.differentiable_timeDependentFlow hv hvs s t x)
    (TauCeti.bijective_timeDependentFlow v hv s t).injective.injOn
    (fun x _ ↦ by rw [det_fderiv_timeDependentFlow_eq_one_of_trace_zero hv hvs htr s t x, abs_one])

end MeasurePreservingFlows

/-! ### 4. Hamiltonian Divergence-Freeness and Liouville's Theorem -/

section HamiltonianTrace

/-- **Vanishing trace for endomorphisms skew-adjoint with respect to a nondegenerate bilinear
form.** -/
theorem trace_eq_zero_of_nondegenerate_isSkewAdjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.Nondegenerate)
    {T : V →ₗ[ℝ] V} (hT : ∀ u v, B (T u) v + B u (T v) = 0) :
    LinearMap.trace ℝ V T = 0 := by
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V := B.toDual hB
  have hconj : e.conj T = -Module.Dual.transpose T := by
    ext f v
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, LinearMap.neg_apply, Module.Dual.transpose_apply,
      LinearMap.BilinForm.toDual_def, e]
    have hskew := hT (e.symm f) v
    have he : B (e.symm f) (T v) = f (T v) :=
      LinearMap.BilinForm.apply_toDual_symm_apply f (T v)
    linarith
  have htr : LinearMap.trace ℝ V T = -LinearMap.trace ℝ V T := calc
    LinearMap.trace ℝ V T
        = LinearMap.trace ℝ (Module.Dual ℝ V) (e.conj T) :=
            (LinearMap.trace_conj' T e).symm
    _ = LinearMap.trace ℝ (Module.Dual ℝ V) (-Module.Dual.transpose T) := by rw [hconj]
    _ = -LinearMap.trace ℝ (Module.Dual ℝ V) (Module.Dual.transpose T) := map_neg _ _
    _ = -LinearMap.trace ℝ V T := by rw [LinearMap.trace_transpose']
  linarith

end HamiltonianTrace

section HamiltonianLiouville

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Vanishing trace of infinitesimally symplectic operators.** -/
theorem trace_eq_zero_of_symplectic_skew (ω : TauCeti.SymplecticForm V) {T : V →L[ℝ] V}
    (hT : ∀ u v, ω (T u) v + ω u (T v) = 0) :
    LinearMap.trace ℝ V (T : V →ₗ[ℝ] V) = 0 :=
  trace_eq_zero_of_nondegenerate_isSkewAdjoint ω.nondegenerate hT

/-- **Hamiltonian vector fields are divergence-free.** -/
theorem trace_fderiv_hamiltonianVectorField_eq_zero (ω : TauCeti.SymplecticForm V) {H : V → ℝ}
    {x : V} (hH : ContDiffAt ℝ 2 H x) :
    LinearMap.trace ℝ V (fderiv ℝ (ω.hamiltonianVectorField H) x : V →ₗ[ℝ] V) = 0 :=
  trace_eq_zero_of_symplectic_skew ω (ω.apply_fderiv_hamiltonianVectorField_add hH)

/-- **Unit Jacobian determinant for autonomous Hamiltonian flows.** -/
theorem det_fderiv_hamiltonianFlow_eq_one (ω : TauCeti.SymplecticForm V) {H : V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.hamiltonianVectorField H)) (hH : ContDiff ℝ 2 H) (t : ℝ) (x : V) :
    (fderiv ℝ (ω.hamiltonianFlow H hX t) x).det = 1 := by
  rw [ω.hamiltonianFlow_eq H hX]
  exact det_fderiv_flowOfLipschitz_eq_one_of_trace_zero hX
    (ω.contDiff_hamiltonianVectorField hH)
    (fun y ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω hH.contDiffAt) t x

/-- **Liouville's theorem for autonomous Hamiltonian flows.** -/
theorem measurePreserving_hamiltonianFlow [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ω : TauCeti.SymplecticForm V) {H : V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.hamiltonianVectorField H)) (hH : ContDiff ℝ 2 H) (t : ℝ) :
    MeasurePreserving (ω.hamiltonianFlow H hX t) μ μ := by
  rw [ω.hamiltonianFlow_eq H hX]
  exact measurePreserving_flowOfLipschitz_of_trace_zero μ hX
    (ω.contDiff_hamiltonianVectorField hH)
    (fun y ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω hH.contDiffAt) t

/-- **Image measure invariance under autonomous Hamiltonian flows.** -/
theorem measure_image_hamiltonianFlow [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ω : TauCeti.SymplecticForm V) {H : V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.hamiltonianVectorField H)) (hH : ContDiff ℝ 2 H)
    (t : ℝ) {s : Set V} (hs : MeasurableSet s) :
    μ (ω.hamiltonianFlow H hX t '' s) = μ s := by
  rw [ω.hamiltonianFlow_eq H hX]
  exact measure_image_flowOfLipschitz_of_trace_zero μ hX
    (ω.contDiff_hamiltonianVectorField hH)
    (fun y ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω hH.contDiffAt) t hs

/-- **Unit Jacobian determinant for time-dependent Hamiltonian flows.** -/
theorem det_fderiv_timeDependentHamiltonianFlow_eq_one (ω : TauCeti.SymplecticForm V)
    {H : ℝ → V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ) (x : V) :
    (fderiv ℝ (ω.timeDependentHamiltonianFlow H hX s t) x).det = 1 := by
  rw [ω.timeDependentHamiltonianFlow_eq H hX]
  exact det_fderiv_timeDependentFlow_eq_one_of_trace_zero
    (v := fun u y ↦ ω.hamiltonianVectorField (H u) y)
    (ω.timeDependentHamiltonianSuspension_eq H ▸ hX)
    (by simpa only [uncurry_def] using ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)
    (fun u _ ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω
      (hH.comp (contDiff_prodMk_right u)).contDiffAt) s t x

/-- **Liouville's theorem for time-dependent Hamiltonian flows.** -/
theorem measurePreserving_timeDependentHamiltonianFlow [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ω : TauCeti.SymplecticForm V)
    {H : ℝ → V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ) :
    MeasurePreserving (ω.timeDependentHamiltonianFlow H hX s t) μ μ := by
  rw [ω.timeDependentHamiltonianFlow_eq H hX]
  exact measurePreserving_timeDependentFlow_of_trace_zero μ
    (v := fun u y ↦ ω.hamiltonianVectorField (H u) y)
    (ω.timeDependentHamiltonianSuspension_eq H ▸ hX)
    (by simpa only [uncurry_def] using ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)
    (fun u _ ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω
      (hH.comp (contDiff_prodMk_right u)).contDiffAt) s t

/-- **Image measure invariance under time-dependent Hamiltonian flows.** -/
theorem measure_image_timeDependentHamiltonianFlow [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ω : TauCeti.SymplecticForm V)
    {H : ℝ → V → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ) {A : Set V} (hA : MeasurableSet A) :
    μ (ω.timeDependentHamiltonianFlow H hX s t '' A) = μ A := by
  rw [ω.timeDependentHamiltonianFlow_eq H hX]
  exact measure_image_timeDependentFlow_of_trace_zero μ
    (v := fun u y ↦ ω.hamiltonianVectorField (H u) y)
    (ω.timeDependentHamiltonianSuspension_eq H ▸ hX)
    (by simpa only [uncurry_def] using ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)
    (fun u _ ↦ trace_fderiv_hamiltonianVectorField_eq_zero ω
      (hH.comp (contDiff_prodMk_right u)).contDiffAt) s t hA

end HamiltonianLiouville

section StdHamiltonianLiouville

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma isAddHaarMeasure_volume_prod :
    Measure.IsAddHaarMeasure (volume : Measure (V × V)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- **Liouville's theorem on the standard phase space `V × V` with Lebesgue measure.** -/
theorem measurePreserving_stdHamiltonianFlow {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) :
    MeasurePreserving ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t)
      volume volume := by
  have := isAddHaarMeasure_volume_prod (V := V)
  exact measurePreserving_hamiltonianFlow volume (TauCeti.stdSymplecticForm (V := V)) hX hH t

/-- **Image Lebesgue-measure invariance under standard phase-space Hamiltonian flows.** -/
theorem measure_image_stdHamiltonianFlow {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) {s : Set (V × V)} (hs : MeasurableSet s) :
    volume ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t '' s) = volume s := by
  have := isAddHaarMeasure_volume_prod (V := V)
  exact measure_image_hamiltonianFlow volume (TauCeti.stdSymplecticForm (V := V)) hX hH t hs

end StdHamiltonianLiouville

/-! ### 5. Planar Witnesses: Shear, Harmonic Oscillator, and Expansive Sharpness -/

section PlanarWitnesses

/-- The planar shear vector field `(x, y) ↦ (y, 0)` on `ℝ × ℝ`. -/
def planarShearField (p : ℝ × ℝ) : ℝ × ℝ := (p.2, 0)

theorem planarShearField_def (p : ℝ × ℝ) : planarShearField p = (p.2, 0) := by rfl

@[simp, grind =]
theorem planarShearField_apply (x y : ℝ) : planarShearField (x, y) = (y, 0) := by rfl

/-- The explicit planar shear flow `Φ(t, (x, y)) = (x + t * y, y)`. -/
def planarShearFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t * p.2, p.2)

theorem planarShearFlow_def (t : ℝ) (p : ℝ × ℝ) :
    planarShearFlow t p = (p.1 + t * p.2, p.2) := by rfl

@[simp, grind =]
theorem planarShearFlow_apply (t x y : ℝ) :
    planarShearFlow t (x, y) = (x + t * y, y) := by rfl

private lemma fderiv_prod_const_zero_of_linear {a b : ℝ} (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ p, f p = (a * p.1 + b * p.2, 0)) (p : ℝ × ℝ) :
    fderiv ℝ f p =
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 := by
  have hf_eq : f = fun q : ℝ × ℝ ↦ (a * q.1 + b * q.2, 0) := funext hf
  rw [hf_eq]
  exact (((hasFDerivAt_fst.const_mul a).add (hasFDerivAt_snd.const_mul b)).prodMk
    (hasFDerivAt_const (0 : ℝ) p)).congr_fderiv (by ext <;> simp) |>.fderiv

private lemma trace_prod_linear_of_basis (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = (f (1, 0)).1 + (f (0, 1)).2 := by
  let b := Module.Basis.finTwoProd ℝ
  simp [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, b,
    LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr]

/-- The planar shear vector field has zero divergence everywhere on `ℝ × ℝ`. -/
@[simp]
theorem trace_fderiv_planarShearField_eq_zero (p : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ planarShearField p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 := by
  rw [trace_prod_linear_of_basis,
    fderiv_prod_const_zero_of_linear (a := 0) (b := 1) planarShearField
      (fun q ↦ by simp [planarShearField_def]) p]
  simp

/-- The spatial Jacobian determinant of `ODE.planarShearFlow t` is identically `1`. -/
theorem det_fderiv_planarShearFlow_eq_one (t : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (planarShearFlow t) p).det = 1 := by
  have hΦ : ContDiff ℝ 2 (uncurry planarShearFlow) := by
    have : uncurry planarShearFlow = fun q : ℝ × ℝ × ℝ ↦ (q.2.1 + q.1 * q.2.2, q.2.2) := by
      funext ⟨s, x, y⟩; rfl
    rw [this]; fun_prop
  have hv : ContDiff ℝ 1 planarShearField := by
    have : planarShearField = fun q : ℝ × ℝ ↦ (q.2, (0 : ℝ)) := rfl
    rw [this]; fun_prop
  have hode : ∀ s ∈ (univ : Set ℝ), ∀ q,
      HasDerivAt (fun r ↦ planarShearFlow r q) (planarShearField (planarShearFlow s q)) s :=
    fun s _ ⟨x, y⟩ ↦ by simpa [planarShearFlow_apply, planarShearField_apply] using
      (((hasDerivAt_id s).mul_const y).const_add x).prodMk (hasDerivAt_const s y)
  have hcont : ContinuousOn (fun s ↦ fderiv ℝ planarShearField (planarShearFlow s p)) univ :=
    ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).continuousOn
  exact det_fderiv_eq_one_of_contDiff_trace_zero ordConnected_univ hΦ hode p
    (fun s _ ↦ hv.differentiable one_ne_zero _) hcont
    (fun s _ ↦ trace_fderiv_planarShearField_eq_zero _) (mem_univ 0) (mem_univ t)
    (by
      have h0 : planarShearFlow 0 = id := by funext ⟨x, y⟩; simp
      rw [h0, fderiv_id]
      exact LinearMap.det_id)

/-- The planar shear flow preserves Lebesgue measure `volume` on `ℝ × ℝ` for every `t : ℝ`. -/
theorem measurePreserving_planarShearFlow (t : ℝ) :
    MeasurePreserving (planarShearFlow t) volume volume := by
  have := isAddHaarMeasure_volume_prod (V := ℝ)
  have hbij : Bijective (planarShearFlow t) := by
    refine ⟨fun p q h ↦ ?_, fun p ↦ ⟨(p.1 - t * p.2, p.2), ?_⟩⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [planarShearFlow_def] at h1 h2
      rw [h2] at h1
      ext <;> linarith
    · ext <;> simp [planarShearFlow_def]
  have hdiff : Differentiable ℝ (planarShearFlow t) := by
    have : planarShearFlow t = fun q : ℝ × ℝ ↦ (q.1 + t * q.2, q.2) := rfl
    rw [this]; fun_prop
  exact measurePreserving_of_bijective_abs_det_fderiv_eq_one volume hbij hdiff fun p ↦ by
    rw [det_fderiv_planarShearFlow_eq_one t p, abs_one]

/-- The harmonic oscillator Hamiltonian `H(q, p) = (q ^ 2 + p ^ 2) / 2` on `ℝ × ℝ`. -/
noncomputable def planarHarmonicHamiltonian (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) / 2

theorem planarHarmonicHamiltonian_def (p : ℝ × ℝ) :
    planarHarmonicHamiltonian p = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl

@[simp, grind =]
theorem planarHarmonicHamiltonian_apply (q p : ℝ) :
    planarHarmonicHamiltonian (q, p) = (q ^ 2 + p ^ 2) / 2 := by rfl

/-- The harmonic oscillator Hamiltonian vector field on `ℝ × ℝ` is globally `1`-Lipschitz. -/
theorem lipschitzWith_stdSymplecticForm_planarHarmonic :
    LipschitzWith 1 ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      planarHarmonicHamiltonian) := by
  have hfield : ∀ x : ℝ × ℝ,
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        planarHarmonicHamiltonian x = (x.2, -x.1) := by
    intro ⟨q, p⟩
    refine TauCeti.stdSymplecticForm_hamiltonianVectorField ?_
    have hq : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2)
        ((2 * q) • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, p) := by
      simpa [nsmul_eq_mul, smul_smul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q, p))).pow 2
    have hp : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 ^ 2)
        ((2 * p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
      simpa [nsmul_eq_mul, smul_smul] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q, p))).pow 2
    have hsum : HasFDerivAt (fun y : ℝ × ℝ ↦ (1 / 2 : ℝ) * (y.1 ^ 2 + y.2 ^ 2))
        ((1 / 2 : ℝ) • ((2 * q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (q, p) :=
      (hq.add hp).const_mul (1 / 2 : ℝ)
    have hfun : (fun y : ℝ × ℝ ↦ (1 / 2 : ℝ) * (y.1 ^ 2 + y.2 ^ 2)) =
        (fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) / 2) := funext fun y ↦ by ring
    rw [hfun] at hsum
    refine hsum.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_
    simp
    ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [hfield x, hfield y, NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, max_comm]
  simp [Real.dist_eq]

/-- The harmonic oscillator Hamiltonian flow preserves `volume` on `ℝ × ℝ`. -/
theorem measurePreserving_planarHarmonicFlow (t : ℝ) :
    MeasurePreserving
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianFlow planarHarmonicHamiltonian
        lipschitzWith_stdSymplecticForm_planarHarmonic t)
      volume volume := by
  have hH : ContDiff ℝ 2 planarHarmonicHamiltonian := by
    have : planarHarmonicHamiltonian = fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / 2 := rfl
    rw [this]; fun_prop
  exact measurePreserving_stdHamiltonianFlow lipschitzWith_stdSymplecticForm_planarHarmonic hH t

/-- The non-conservative expansive vector field `(x, y) ↦ (x, 0)` on `ℝ × ℝ`. -/
def planarExpansiveField (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

theorem planarExpansiveField_def (p : ℝ × ℝ) : planarExpansiveField p = (p.1, 0) := by rfl

@[simp, grind =]
theorem planarExpansiveField_apply (x y : ℝ) : planarExpansiveField (x, y) = (x, 0) := by rfl

/-- The explicit expansive flow `Φ(t, (x, y)) = (Real.exp t * x, y)`. -/
noncomputable def planarExpansiveFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp t * p.1, p.2)

theorem planarExpansiveFlow_def (t : ℝ) (p : ℝ × ℝ) :
    planarExpansiveFlow t p = (Real.exp t * p.1, p.2) := by rfl

@[simp, grind =]
theorem planarExpansiveFlow_apply (t x y : ℝ) :
    planarExpansiveFlow t (x, y) = (Real.exp t * x, y) := by rfl

/-- The planar expansive vector field has constant nonzero divergence `1`. -/
@[simp]
theorem trace_fderiv_planarExpansiveField_eq_one (p : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ planarExpansiveField p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
  rw [trace_prod_linear_of_basis,
    fderiv_prod_const_zero_of_linear (a := 1) (b := 0) planarExpansiveField
      (fun q ↦ by simp [planarExpansiveField_def]) p]
  simp

/-- The spatial Jacobian determinant of `ODE.planarExpansiveFlow t` equals `Real.exp t`. -/
theorem det_fderiv_planarExpansiveFlow (t : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (planarExpansiveFlow t) p).det = Real.exp t := by
  have hΦ : ContDiff ℝ 2 (uncurry planarExpansiveFlow) := by
    have : uncurry planarExpansiveFlow =
        fun q : ℝ × ℝ × ℝ ↦ (Real.exp q.1 * q.2.1, q.2.2) := by
      funext ⟨s, x, y⟩; rfl
    rw [this]; fun_prop
  have hv : ContDiff ℝ 1 planarExpansiveField := by
    have : planarExpansiveField = fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ)) := rfl
    rw [this]; fun_prop
  have hode : ∀ s ∈ (univ : Set ℝ), ∀ q,
      HasDerivAt (fun r ↦ planarExpansiveFlow r q)
        (planarExpansiveField (planarExpansiveFlow s q)) s := fun s _ ⟨x, y⟩ ↦ by
    simpa [planarExpansiveFlow_apply, planarExpansiveField_apply] using
      (((Real.hasDerivAt_exp s).mul_const x)).prodMk (hasDerivAt_const s y)
  have hcont : ContinuousOn
      (fun s ↦ fderiv ℝ planarExpansiveField (planarExpansiveFlow s p)) univ :=
    ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).continuousOn
  have h := det_fderiv_eq_exp_integral_trace_of_contDiff ordConnected_univ hΦ hode p
    (fun s _ ↦ hv.differentiable one_ne_zero _) hcont (mem_univ 0) (mem_univ t)
  have h0 : planarExpansiveFlow 0 = id := by funext ⟨x, y⟩; simp
  simpa [h0, fderiv_id,
    show (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 from LinearMap.det_id] using h

/-- **Negative sharpness witness:** because `ODE.planarExpansiveField` has divergence `1 ≠ 0`,
its time-`1` map fails to preserve Lebesgue measure `volume` on `ℝ × ℝ`. -/
theorem not_measurePreserving_planarExpansiveFlow_one :
    ¬ MeasurePreserving (planarExpansiveFlow 1) volume volume := by
  intro hmp
  let A : Set (ℝ × ℝ) := Icc 0 (Real.exp 1) ×ˢ Icc 0 1
  have hA_meas : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hpre : planarExpansiveFlow 1 ⁻¹' A = Icc 0 1 ×ˢ Icc 0 1 := by
    ext ⟨x, y⟩
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    simp only [A, mem_preimage, planarExpansiveFlow_apply, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hy⟩
      exact ⟨⟨nonneg_of_mul_nonneg_right hx0 hexp_pos, by nlinarith⟩, hy⟩
    · rintro ⟨⟨hx0, hx1⟩, hy⟩
      exact ⟨⟨mul_nonneg hexp_pos.le hx0, by nlinarith⟩, hy⟩
  have hmeas_eq := hmp.measure_preimage hA_meas.nullMeasurableSet
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod] at hmeas_eq
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hmeas_eq
  have htr : (1 : ℝ) = Real.exp 1 := by
    simpa [ENNReal.toReal_ofReal (Real.exp_pos 1).le] using congrArg ENNReal.toReal hmeas_eq
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

end PlanarWitnesses

end ODE
