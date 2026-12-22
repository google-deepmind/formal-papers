/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylLaw

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Berezin–Li–Yau Lower Bound for Variational Dirichlet Laplacian Eigenvalues

Proves the Berezin–Li–Yau eigenvalue sum lower bound and the resulting individual eigenvalue lower
bound for the Courant–Fischer variational Dirichlet eigenvalues `dirichletVariationalEigenvalue`
on any nonempty bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`), together with concrete non-vacuity and
strictness witnesses on the unit square `(0, 1)²`.

## Main declarations

* `DirichletLaplacian.fourierOn`, `DirichletLaplacian.fourierOn_def`,
  `DirichletLaplacian.fourierOn_apply`: the `L²(Ω)` Fourier transform of a zero-boundary Sobolev
  function `u ∈ W^{1,2}_0(Ω)` on an open domain `Ω ⊆ ℝ^d`.
* `DirichletLaplacian.integrable_norm_sq_fourierOn`,
  `DirichletLaplacian.integral_norm_sq_fourierOn_eq`: Plancherel identity
  `∫ ξ, ‖fourierOn u ξ‖² = dirichletL2NormSq u` for bounded `Ω`.
* `DirichletLaplacian.integrable_mul_norm_sq_fourierOn`,
  `DirichletLaplacian.integral_mul_norm_sq_fourierOn_le`: Fourier kinetic-energy bound
  `∫ ξ, 4π² ‖ξ‖² ‖fourierOn u ξ‖² ≤ dirichletEnergy u` for bounded `Ω`.
* `DirichletLaplacian.sum_norm_sq_fourierOn_le_volume`: pointwise Bessel bound
  `∑ j ∈ s, ‖fourierOn (u j) ξ‖² ≤ volume.real Ω` for any `L²(Ω)`-orthonormal family in
  `W^{1,2}_0(Ω)`.
* `DirichletLaplacian.sum_dirichletVariationalEigenvalue_ge_berezinLiYau`: Berezin–Li–Yau lower
  bound on `∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Ω (j + 1)`.
* `DirichletLaplacian.berezin_li_yau_dirichletVariationalEigenvalue`: Berezin–Li–Yau lower bound
  on each individual eigenvalue `dirichletVariationalEigenvalue Ω k` (`k ≥ 1`).
* `DirichletLaplacian.berezinLiYau_unitSquareDomain_one_eq`,
  `DirichletLaplacian.berezinLiYau_unitSquareDomain_one_lt`,
  `DirichletLaplacian.sum_dirichletVariationalEigenvalue_unitSquareDomain_two_gt`: concrete
  unit-square witnesses (`2π < 2π² = λ₁((0,1)²)` and `8π < 7π² = λ₁((0,1)²) + λ₂((0,1)²)`).

## References

* Kei Funano, *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a
  Euclidean convex domain*, arXiv:2604.11114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletLaplacian

open Bornology Filter Function InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal FourierTransform Gradient InnerProductSpace
open scoped LineDeriv Real SchwartzMap Topology

/-! ### Fourier Transform on `W^{1,2}_0(Ω)` -/

section FourierOnDomain

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Euclidean Fourier transform of a zero-boundary Sobolev function `u ∈ W^{1,2}_0(Ω)`,
computed by integrating `x ↦ u(x) exp(-2πi ⟪x, ξ⟫)` over `Ω`. -/
def fourierOn (u : W1p0 volume Ω 2) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (W1p.value (u : W1p volume Ω 2) x : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))

/-- Definitional function identity for `DirichletLaplacian.fourierOn`. -/
theorem fourierOn_def (u : W1p0 volume Ω 2) :
    fourierOn u = fun ξ ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (u : W1p volume Ω 2) x : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
  funext ξ
  rw [fourierOn]

/-- Pointwise evaluation formula for `DirichletLaplacian.fourierOn`. -/
@[simp, grind =]
theorem fourierOn_apply (u : W1p0 volume Ω 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierOn u ξ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (u : W1p volume Ω 2) x : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
  rw [fourierOn_def]

private def ofTestFunctionW1p0 (φ : 𝓓(Ω, ℝ)) : W1p0 volume Ω 2 :=
  ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

private def toSchwartzComplex (φ : 𝓓(Ω, ℝ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

private theorem toSchwartzComplex_apply (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    toSchwartzComplex φ x = (φ x : ℂ) :=
  rfl

private theorem norm_fourierKernel (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ) =
    ((-(2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem fourierKernel_eq (x ξ : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) =
      (Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
  rw [show -(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ) =
    ((-(2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]

private theorem isFiniteMeasure_restrict_of_isBounded
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.2 hbd.measure_lt_top.ne

private theorem continuous_fourierOn_integrand_kernel (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
  fun_prop

private theorem integrable_fourierLp_integrand
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (f x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbd
  have hf1 : Integrable (fun x ↦ f x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hfC : Integrable (fun x ↦ (f x : ℂ))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Complex.ofRealCLM.integrable_comp hf1
  refine hfC.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact hfC.aestronglyMeasurable.mul
      (continuous_fourierOn_integrand_kernel ξ).aestronglyMeasurable
  · rw [norm_mul, norm_fourierKernel, mul_one, Complex.norm_real]

private theorem integral_norm_Lp_le_sqrt_volume_mul_norm
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖f x‖ ≤
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖f‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbd
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let fNorm : Lp ℝ 2 μΩ := (Lp.memLp f).norm.toLp fun x ↦ ‖f x‖
  let oneLp : Lp ℝ 2 μΩ := Lp.const 2 μΩ (1 : ℝ)
  have hfNorm_norm : ‖fNorm‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp).trans
      (eLpNorm_norm _ (Lp.aestronglyMeasurable f))
  have honeLp_norm : ‖oneLp‖ ≤ Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hle := Lp.norm_const_le (p := (2 : ℝ≥0∞)) (μ := μΩ) (c := (1 : ℝ))
    rw [norm_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at hle
    simpa only [μΩ, measureReal_restrict_apply_univ] using hle
  have hint_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖f x‖ = ⟪oneLp, fNorm⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hae2 : (fNorm : _ → ℝ) =ᵐ[μΩ] fun x ↦ ‖f x‖ := (Lp.memLp f).norm.coeFn_toLp
    filter_upwards [Lp.coeFn_const 2 μΩ (1 : ℝ), hae2] with x hx1 hx2
    rw [hx1, hx2, Function.const_apply]
    simp [inner]
  calc
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖f x‖
        = ⟪oneLp, fNorm⟫_ℝ := hint_eq
    _ ≤ ‖oneLp‖ * ‖fNorm‖ := real_inner_le_norm _ _
    _ ≤ Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖f‖ := by
        rw [hfNorm_norm]
        exact mul_le_mul_of_nonneg_right honeLp_norm (norm_nonneg _)

private theorem norm_fourierOn_sub_le
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p0 volume Ω 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierOn u ξ - fourierOn v ξ‖ ≤
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) *
        ‖W1p.value (u : W1p volume Ω 2) - W1p.value (v : W1p volume Ω 2)‖ := by
  let fu := W1p.value (u : W1p volume Ω 2)
  let fv := W1p.value (v : W1p volume Ω 2)
  rw [fourierOn_apply, fourierOn_apply,
    ← integral_sub (integrable_fourierLp_integrand hbd fu ξ)
      (integrable_fourierLp_integrand hbd fv ξ)]
  have hcongr :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((fu x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) -
            (fv x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((fu - fv) x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fu fv] with x hx
    rw [hx, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  rw [hcongr]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm_eq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖((fu - fv) x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))‖ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖(fu - fv) x‖ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp_rw [norm_mul, norm_fourierKernel, mul_one, Complex.norm_real]
  rw [hnorm_eq]
  exact integral_norm_Lp_le_sqrt_volume_mul_norm hbd (fu - fv)

private theorem fourierOn_ofTestFunctionW1p0 (φ : 𝓓(Ω, ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierOn (ofTestFunctionW1p0 φ) ξ = 𝓕 (toSchwartzComplex φ) ξ := by
  rw [fourierOn_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  have hset :
      ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)) • toSchwartzComplex φ x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [toSchwartzComplex_apply]
      rw [smul_eq_mul, mul_comm]
      congr 2
      push_cast; ring
    · intro x hx
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp_rw [toSchwartzComplex_apply]
      simp [h0]
  rw [hset]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with x hx
  change (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x : ℂ) * _ = _
  rw [hx]

private theorem integral_norm_sq_fourier_toSchwartzComplex (φ : 𝓓(Ω, ℝ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 (toSchwartzComplex φ) ξ‖ ^ 2 =
      dirichletL2NormSq (ofTestFunctionW1p0 φ) := by
  rw [SchwartzMap.integral_norm_sq_fourier, dirichletL2NormSq_eq_setIntegral]
  have hset :
      ∫ x : EuclideanSpace ℝ (Fin d), ‖toSchwartzComplex φ x‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [toSchwartzComplex_apply]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro x hx
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp_rw [toSchwartzComplex_apply]
      simp [h0]
  rw [hset]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with x hx
  change (φ x) ^ 2 = (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2
  rw [hx]

private theorem gradient_eq_zero_of_notMem (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have hnhds : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦ hx (φ.tsupport_subset hmem)
  exact ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hnhds).gradient

private theorem lineDerivOp_toSchwartzComplex_single (φ : 𝓓(Ω, ℝ)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∂_{EuclideanSpace.single i (1 : ℝ)} (toSchwartzComplex φ)) x =
      ((∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i : ℝ) : ℂ) := by
  change fderiv ℝ (fun y ↦ (φ y : ℂ)) x (EuclideanSpace.single i (1 : ℝ)) = _
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    φ.contDiff.differentiable (by simp) x
  have hfd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)) x :=
    (Complex.ofRealCLM.hasFDerivAt (x := φ x)).comp x hdiff.hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  change ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
    (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) = _
  rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

private theorem integrable_norm_sq_fourier_lineDerivOp (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        4 * Real.pi ^ 2 * (ξ i) ^ 2 * ‖𝓕 (toSchwartzComplex φ) ξ‖ ^ 2)
      volume := by
  let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hint :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖𝓕 (∂_{eᵢ} (toSchwartzComplex φ)) ξ‖ ^ 2) volume :=
    ((SchwartzMap.memLp (𝓕 (∂_{eᵢ} (toSchwartzComplex φ))) 2 two_ne_zero volume).norm).integrable_sq
  refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right]
  simp only [one_mul, starRingEnd_apply, star_trivial, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem integral_mul_norm_sq_fourier_toSchwartzComplex (φ : 𝓓(Ω, ℝ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (toSchwartzComplex φ) ξ‖ ^ 2 =
      dirichletEnergy (ofTestFunctionW1p0 φ) := by
  let f := toSchwartzComplex φ
  have hterm (i : Fin d) :
      ∫ ξ : EuclideanSpace ℝ (Fin d),
          4 * Real.pi ^ 2 * (ξ i) ^ 2 * ‖𝓕 f ξ‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 := by
    let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
        4 * Real.pi ^ 2 * (ξ i) ^ 2 * ‖𝓕 f ξ‖ ^ 2 = ‖𝓕 (∂_{eᵢ} f) ξ‖ ^ 2 := by
      rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial, smul_eq_mul, norm_mul, mul_pow,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        mul_one, Real.norm_eq_abs, sq_abs]
      norm_num
    simp_rw [hpt]
    rw [SchwartzMap.integral_norm_sq_fourier]
    have hptx (x : EuclideanSpace ℝ (Fin d)) :
        ‖(∂_{eᵢ} f) x‖ ^ 2 = (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 := by
      rw [lineDerivOp_toSchwartzComplex_single, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hptx]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [gradient_eq_zero_of_notMem φ hx]
  have hgrad_int (i : Fin d) :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 :=
      ((EuclideanSpace.proj i).continuous.comp
        (φ.contDiff.continuous_gradient (by simp))).pow 2
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin d) ↦
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 :=
      HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
        have hnhds : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.1 hx
        have hg0 : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hnhds).gradient
        simp [hg0]
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hsum_lhs :
      ∫ ξ : EuclideanSpace ℝ (Fin d),
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 =
        ∑ i : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
          4 * Real.pi ^ 2 * (ξ i) ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_fourier_lineDerivOp φ i]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [f, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
      Finset.sum_mul]
  have hsum_rhs :
      ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 =
        dirichletEnergy (ofTestFunctionW1p0 φ) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hgrad_int i, dirichletEnergy_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    have hnorm : ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 =
        ∑ i : Fin d, (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    change _ = ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x‖ ^ 2
    rw [W1p.gradient_ofTestFunctionₗ, hx]
  calc
    ∫ ξ : EuclideanSpace ℝ (Fin d), 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
        = ∑ i : Fin d, ∫ ξ : EuclideanSpace ℝ (Fin d),
            4 * Real.pi ^ 2 * (ξ i) ^ 2 * ‖𝓕 f ξ‖ ^ 2 := hsum_lhs
    _ = ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = dirichletEnergy (ofTestFunctionW1p0 φ) := hsum_rhs

private def extZeroC (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (Complex.ofRealCLM.compLpL 2 volume).comp <|
    ((castLpₗᵢ (𝕜 := ℝ) (μ := volume.restrict Set.univ) (ν := volume)
      Measure.restrict_univ).toLinearIsometry.toContinuousLinearMap).comp
      ((extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ _)).toContinuousLinearMap)

private def fourierExtZeroC (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume Ω 2) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
    (extZeroC Ω (W1p.value (u : W1p volume Ω 2)))

private theorem norm_extZeroC (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖extZeroC Ω f‖ = ‖f‖ := by
  let g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    castLpₗᵢ (𝕜 := ℝ) (μ := volume.restrict Set.univ) (ν := volume) Measure.restrict_univ
      (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) f)
  have hsq : ‖extZeroC Ω f‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := volume) g] with x hx
    change ‖(Complex.ofRealCLM.compLpL 2 volume g) x‖ ^ 2 = ‖g x‖ ^ 2
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  have hnorm_g : ‖extZeroC Ω f‖ = ‖g‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_g]
  change ‖castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _‖ = ‖f‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

private theorem extZeroC_ofTestFunction (φ : 𝓓(Ω, ℝ)) :
    extZeroC Ω (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2)) =
      (toSchwartzComplex φ).toLp 2 := by
  apply Lp.ext
  have h1 :
      ⇑(extZeroC Ω (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2))) =ᵐ[volume]
        fun x ↦ ((extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ _) (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2)) x : ℝ) : ℂ) := by
    have hcomp := Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := volume)
      (castLpₗᵢ (𝕜 := ℝ) (μ := volume.restrict Set.univ) (ν := volume) Measure.restrict_univ
        (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
          (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2))))
    filter_upwards [hcomp] with x hx
    dsimp only [extZeroC, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hx, Complex.ofRealCLM_apply, coeFn_castLpₗᵢ]
  have h2 :
      ⇑(extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
          (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2))) =ᵐ[volume]
        (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator
          (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2) : _ → ℝ) := by
    simpa only [Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
        (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2))
  have h3 :
      (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator
          (W1p.value (ofTestFunctionW1p0 φ : W1p volume Ω 2) : _ → ℝ) =ᵐ[volume]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ)
    filter_upwards [hae] with x hx
    by_cases hxO : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hxO]
      exact hx hxO
    · rw [Set.indicator_of_notMem hxO]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hxO (φ.tsupport_subset hmem)).symm
  filter_upwards [h1, h2, h3, (toSchwartzComplex φ).coeFn_toLp (p := 2) two_ne_zero volume] with
    x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4, toSchwartzComplex_apply]

private theorem fourierOn_ae_eq_fourierExtZeroC
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    (fourierOn u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] ⇑(fourierExtZeroC Ω u) := by
  have hu_cl : (u : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]
    exact u.property
  obtain ⟨seq, hseq_mem, hseq⟩ := mem_closure_iff_seq_limit.mp hu_cl
  choose φ hφ using fun m ↦ (Set.mem_range.mp (hseq_mem m) :
    ∃ ψ, W1p.ofTestFunctionₗ volume Ω 2 ψ = seq m)
  have hlim_W1p : Tendsto (fun m ↦ (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2))
      atTop (𝓝 (u : W1p volume Ω 2)) := by
    refine hseq.congr fun m ↦ ?_
    exact (hφ m).symm
  have hlim_val :
      Tendsto (fun m ↦ W1p.value (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2))
        atTop (𝓝 (W1p.value (u : W1p volume Ω 2))) :=
    (W1p.value.continuous.tendsto _).comp hlim_W1p
  have hlim_F :
      Tendsto (fun m ↦ fourierExtZeroC Ω (ofTestFunctionW1p0 (φ m)))
        atTop (𝓝 (fourierExtZeroC Ω u)) :=
    ((Lp.fourierTransformₗᵢ _ ℂ).continuous.comp (extZeroC Ω).continuous).tendsto _ |>.comp
      hlim_val
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_F).exists_seq_tendsto_ae
  have hpt_lim : ∀ ξ, Tendsto (fun j ↦ fourierOn (ofTestFunctionW1p0 (φ (ns j))) ξ)
      atTop (𝓝 (fourierOn u ξ)) := fun ξ ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_fourierOn_sub_le hbd (ofTestFunctionW1p0 (φ (ns j))) u ξ) ?_
    have hsub1 :
        Tendsto (fun j ↦ W1p.value (ofTestFunctionW1p0 (φ (ns j)) : W1p volume Ω 2) -
          W1p.value (u : W1p volume Ω 2)) atTop (𝓝 0) := by
      simpa [sub_self] using (hlim_val.comp hns_mono.tendsto_atTop).sub_const
        (W1p.value (u : W1p volume Ω 2))
    simpa [mul_zero] using hsub1.norm.const_mul
      (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  have heq_subseq : ∀ j,
      ⇑(fourierExtZeroC Ω (ofTestFunctionW1p0 (φ (ns j)))) =ᵐ[volume]
        fourierOn (ofTestFunctionW1p0 (φ (ns j))) := fun j ↦ by
    have htf : fourierExtZeroC Ω (ofTestFunctionW1p0 (φ (ns j))) =
        (𝓕 (toSchwartzComplex (φ (ns j)))).toLp 2 := by
      dsimp only [fourierExtZeroC]
      rw [extZeroC_ofTestFunction]
      exact SchwartzMap.toLp_fourier_eq (toSchwartzComplex (φ (ns j)))
    rw [htf]
    filter_upwards [(𝓕 (toSchwartzComplex (φ (ns j)))).coeFn_toLp (p := 2) two_ne_zero volume]
      with ξ hξ
    rw [hξ, fourierOn_ofTestFunctionW1p0]
  filter_upwards [hns_ae, ae_all_iff.2 heq_subseq] with ξ hξ_lim hξ_eq
  have hlim_sub : Tendsto (fun j ↦ fourierOn (ofTestFunctionW1p0 (φ (ns j))) ξ) atTop
      (𝓝 ((fourierExtZeroC Ω u) ξ)) :=
    hξ_lim.congr fun j ↦ hξ_eq j
  exact tendsto_nhds_unique (hpt_lim ξ) hlim_sub

/-- On a bounded open domain `Ω ⊆ ℝ^d`, `ξ ↦ ‖fourierOn u ξ‖²` is Lebesgue integrable on `ℝ^d`
for every `u ∈ W^{1,2}_0(Ω)`. -/
theorem integrable_norm_sq_fourierOn
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierOn u ξ‖ ^ 2) volume := by
  have hFu_int :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierExtZeroC Ω u ξ‖ ^ 2) volume :=
    (Lp.memLp (fourierExtZeroC Ω u)).norm.integrable_sq
  refine hFu_int.congr ?_
  filter_upwards [fourierOn_ae_eq_fourierExtZeroC hbd u] with ξ hξ
  rw [hξ]

/-- **Plancherel identity on `W^{1,2}_0(Ω)`**: for any bounded open domain `Ω ⊆ ℝ^d` and
`u ∈ W^{1,2}_0(Ω)`, `∫ ξ, ‖fourierOn u ξ‖² = dirichletL2NormSq u`. -/
theorem integral_norm_sq_fourierOn_eq
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierOn u ξ‖ ^ 2 = dirichletL2NormSq u := by
  have h1 : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierOn u ξ‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierExtZeroC Ω u ξ‖ ^ 2 :=
    integral_congr_ae ((fourierOn_ae_eq_fourierExtZeroC hbd u).mono fun ξ hξ ↦ by
      change ‖fourierOn u ξ‖ ^ 2 = ‖fourierExtZeroC Ω u ξ‖ ^ 2
      rw [hξ])
  rw [h1, Lp.integral_norm_sq_eq_norm_sq, fourierExtZeroC,
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).norm_map, norm_extZeroC,
    dirichletL2NormSq_def]

private theorem lintegral_mul_norm_sq_fourierOn_le
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2) ≤
      ENNReal.ofReal (dirichletEnergy u) := by
  have hu_cl : (u : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]
    exact u.property
  obtain ⟨seq, hseq_mem, hseq⟩ := mem_closure_iff_seq_limit.mp hu_cl
  choose φ hφ using fun m ↦ (Set.mem_range.mp (hseq_mem m) :
    ∃ ψ, W1p.ofTestFunctionₗ volume Ω 2 ψ = seq m)
  have hlim_W1p : Tendsto (fun m ↦ (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2))
      atTop (𝓝 (u : W1p volume Ω 2)) := by
    refine hseq.congr fun m ↦ ?_
    exact (hφ m).symm
  have hlim_grad :
      Tendsto (fun m ↦ W1p.gradient (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2))
        atTop (𝓝 (W1p.gradient (u : W1p volume Ω 2))) :=
    (W1p.gradient.continuous.tendsto _).comp hlim_W1p
  have hlim_en :
      Tendsto (fun m ↦ dirichletEnergy (ofTestFunctionW1p0 (φ m))) atTop
        (𝓝 (dirichletEnergy u)) := by
    simpa only [dirichletEnergy_def] using hlim_grad.norm.pow 2
  have hlim_val :
      Tendsto (fun m ↦ W1p.value (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2))
        atTop (𝓝 (W1p.value (u : W1p volume Ω 2))) :=
    (W1p.value.continuous.tendsto _).comp hlim_W1p
  let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun m ξ ↦
    ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn (ofTestFunctionW1p0 (φ m)) ξ‖ ^ 2)
  have hG_meas (m : ℕ) : Measurable (G m) := by
    have hcont : Continuous (fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
        ‖fourierOn (ofTestFunctionW1p0 (φ m)) ξ‖ ^ 2) := by
      simp_rw [fourierOn_ofTestFunctionW1p0]
      exact (continuous_const.mul (continuous_norm.pow 2)).mul
        ((𝓕 (toSchwartzComplex (φ m))).continuous.norm.pow 2)
    exact hcont.measurable.ennreal_ofReal
  have hlim_G : ∀ ξ,
      Tendsto (fun m ↦ G m ξ) atTop
        (𝓝 (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2))) := by
    intro ξ
    have hpt : Tendsto (fun m ↦ fourierOn (ofTestFunctionW1p0 (φ m)) ξ) atTop
        (𝓝 (fourierOn u ξ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_fourierOn_sub_le hbd (ofTestFunctionW1p0 (φ m)) u ξ) ?_
      have hsub1 :
          Tendsto (fun m ↦ W1p.value (ofTestFunctionW1p0 (φ m) : W1p volume Ω 2) -
            W1p.value (u : W1p volume Ω 2)) atTop (𝓝 0) := by
        simpa [sub_self] using hlim_val.sub_const (W1p.value (u : W1p volume Ω 2))
      simpa [mul_zero] using hsub1.norm.const_mul
        (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hpt.norm.pow 2))
  have hfatou :
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2) ≤
        liminf (fun m ↦ ∫⁻ ξ, G m ξ) atTop := by
    have h := lintegral_liminf_le (μ := volume) (u := atTop) hG_meas
    refine le_trans (le_of_eq (lintegral_congr fun ξ ↦ ?_)) h
    exact (Filter.Tendsto.liminf_eq (hlim_G ξ)).symm
  have hGm_int (m : ℕ) :
      ∫⁻ ξ, G m ξ = ENNReal.ofReal (dirichletEnergy (ofTestFunctionW1p0 (φ m))) := by
    have hint :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn (ofTestFunctionW1p0 (φ m)) ξ‖ ^ 2) volume := by
      simp_rw [fourierOn_ofTestFunctionW1p0]
      have hsum :
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ∑ i : Fin d, 4 * Real.pi ^ 2 * (ξ i) ^ 2 *
              ‖𝓕 (toSchwartzComplex (φ m)) ξ‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦ integrable_norm_sq_fourier_lineDerivOp (φ m) i
      refine hsum.congr (ae_of_all _ fun ξ ↦ ?_)
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
        Finset.sum_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    congr 1
    simp_rw [fourierOn_ofTestFunctionW1p0]
    exact integral_mul_norm_sq_fourier_toSchwartzComplex (φ m)
  simp_rw [hGm_int] at hfatou
  have hlim_en_enn :
      Tendsto (fun m ↦ ENNReal.ofReal (dirichletEnergy (ofTestFunctionW1p0 (φ m)))) atTop
        (𝓝 (ENNReal.ofReal (dirichletEnergy u))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_en
  exact hfatou.trans_eq hlim_en_enn.liminf_eq

/-- On a bounded open domain `Ω ⊆ ℝ^d`, `ξ ↦ 4π² ‖ξ‖² ‖fourierOn u ξ‖²` is Lebesgue integrable
on `ℝ^d` for every `u ∈ W^{1,2}_0(Ω)`. -/
theorem integrable_mul_norm_sq_fourierOn
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2)
      volume := by
  have hae : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2)
      volume := by
    have hF := Lp.aestronglyMeasurable (fourierExtZeroC Ω u)
    have hF' : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierExtZeroC Ω u ξ‖ ^ 2) volume :=
      (continuous_const.mul (continuous_norm.pow 2)).aestronglyMeasurable.mul (hF.norm.pow 2)
    refine hF'.congr ?_
    filter_upwards [fourierOn_ae_eq_fourierExtZeroC hbd u] with ξ hξ
    rw [hξ]
  refine ⟨hae, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hle := lintegral_mul_norm_sq_fourierOn_le hbd u
  have hlt : (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2)) < ⊤ :=
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ξ ↦ ?_)) hlt
  rw [Real.norm_of_nonneg (by positivity), ENNReal.ofReal_eq_coe_nnreal (by positivity)]

/-- **Fourier kinetic-energy bound on `W^{1,2}_0(Ω)`**: for any bounded open domain `Ω ⊆ ℝ^d` and
`u ∈ W^{1,2}_0(Ω)`, `∫ ξ, 4π² ‖ξ‖² ‖fourierOn u ξ‖² ≤ dirichletEnergy u`. -/
theorem integral_mul_norm_sq_fourierOn_le
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p0 volume Ω 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn u ξ‖ ^ 2 ≤
      dirichletEnergy u := by
  have hint := integrable_mul_norm_sq_fourierOn hbd u
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_mul_norm_sq_fourierOn_le hbd u)).trans_eq
    (ENNReal.toReal_ofReal (dirichletEnergy_nonneg u))

end FourierOnDomain

/-! ### Pointwise Bessel Bound for Orthonormal Families -/

section BesselBound

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Pointwise Bessel bound for `fourierOn`**: if `{u j | j ∈ s}` has `L²(Ω)`-orthonormal values
on a bounded open domain `Ω ⊆ ℝ^d`, then `∑ j ∈ s, ‖fourierOn (u j) ξ‖² ≤ volume.real Ω` for
every frequency `ξ ∈ ℝ^d`. -/
theorem sum_norm_sq_fourierOn_le_volume
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ι : Type*} (s : Finset ι) (u : ι → W1p0 volume Ω 2)
    (horth : Orthonormal ℝ (fun j ↦ W1p.value (u j : W1p volume Ω 2)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ s, ‖fourierOn (u j) ξ‖ ^ 2 ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbd
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)
  let sn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ)
  have hc_mem : MemLp c 2 μΩ :=
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
      dsimp only [c]
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hsn_mem : MemLp sn 2 μΩ :=
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
      dsimp only [sn]
      simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one _)
  let Cξ : Lp ℝ 2 μΩ := hc_mem.toLp c
  let Sξ : Lp ℝ 2 μΩ := hsn_mem.toLp sn
  have hterm (j : ι) :
      ‖fourierOn (u j) ξ‖ ^ 2 =
        ⟪W1p.value (u j : W1p volume Ω 2), Cξ⟫_ℝ ^ 2 +
          ⟪W1p.value (u j : W1p volume Ω 2), Sξ⟫_ℝ ^ 2 := by
    let vj := W1p.value (u j : W1p volume Ω 2)
    have h_int_c : Integrable (fun x ↦ vj x * c x) μΩ :=
      ((Lp.memLp vj).integrable_mul hc_mem)
    have h_int_s : Integrable (fun x ↦ vj x * sn x) μΩ :=
      ((Lp.memLp vj).integrable_mul hsn_mem)
    have hsplit :
        fourierOn (u j) ξ =
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), vj x * c x : ℝ) : ℂ) +
            ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), vj x * sn x : ℝ) : ℂ) * Complex.I := by
      rw [fourierOn_apply]
      have hpt :
          (fun x ↦ (vj x : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ))) =
          (fun x ↦ ((vj x * c x : ℝ) : ℂ) + ((vj x * sn x : ℝ) : ℂ) * Complex.I) := by
        ext x
        rw [fourierKernel_eq]
        dsimp only [c, sn]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      change ∫ x, _ ∂μΩ = _
      have hic : Integrable (fun x ↦ ((vj x * c x : ℝ) : ℂ)) μΩ :=
        Complex.ofRealCLM.integrable_comp h_int_c
      have his : Integrable (fun x ↦ ((vj x * sn x : ℝ) : ℂ)) μΩ :=
        Complex.ofRealCLM.integrable_comp h_int_s
      rw [hpt, integral_add hic (his.mul_const Complex.I), integral_mul_const]
      exact congrArg₂ (· + · * Complex.I)
        (Complex.ofRealCLM.integral_comp_comm h_int_c)
        (Complex.ofRealCLM.integral_comp_comm h_int_s)
    have hre : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), vj x * c x = ⟪vj, Cξ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hc_mem.coeFn_toLp] with x hx
      dsimp only [Cξ]
      rw [hx]
      simp [inner, mul_comm]
    have him : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), vj x * sn x = ⟪vj, Sξ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsn_mem.coeFn_toLp] with x hx
      dsimp only [Sξ]
      rw [hx]
      simp [inner, mul_comm]
    rw [hsplit, hre, him, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hbesselC := horth.sum_inner_products_le Cξ (s := s)
  have hbesselS := horth.sum_inner_products_le Sξ (s := s)
  simp only [Real.norm_eq_abs, sq_abs] at hbesselC hbesselS
  have hsum_norm :
      ‖Cξ‖ ^ 2 + ‖Sξ‖ ^ 2 = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq Cξ, ← Lp.integral_norm_sq_eq_norm_sq Sξ,
      ← integral_add (Lp.memLp Cξ).norm.integrable_sq (Lp.memLp Sξ).norm.integrable_sq]
    have h_one :
        ∫ x, ‖Cξ x‖ ^ 2 + ‖Sξ x‖ ^ 2 ∂μΩ = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μΩ := by
      refine integral_congr_ae ?_
      filter_upwards [hc_mem.coeFn_toLp, hsn_mem.coeFn_toLp] with x hcx hsx
      dsimp only [Cξ, Sξ]
      rw [hcx, hsx, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      dsimp only [c, sn]
      rw [neg_sq, Real.cos_sq_add_sin_sq]
    rw [h_one, integral_const, smul_eq_mul, mul_one]
    simp [μΩ]
  calc
    ∑ j ∈ s, ‖fourierOn (u j) ξ‖ ^ 2
        = ∑ j ∈ s, (⟪W1p.value (u j : W1p volume Ω 2), Cξ⟫_ℝ ^ 2 +
            ⟪W1p.value (u j : W1p volume Ω 2), Sξ⟫_ℝ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j ∈ s, ⟪W1p.value (u j : W1p volume Ω 2), Cξ⟫_ℝ ^ 2) +
          (∑ j ∈ s, ⟪W1p.value (u j : W1p volume Ω 2), Sξ⟫_ℝ ^ 2) := Finset.sum_add_distrib
    _ ≤ ‖Cξ‖ ^ 2 + ‖Sξ‖ ^ 2 := add_le_add hbesselC hbesselS
    _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := hsum_norm

end BesselBound

/-! ### Bathtub Principle and the Berezin–Li–Yau Inequality -/

section BerezinLiYauMain

private theorem volume_real_ball_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

private theorem volume_real_open_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hbd.measure_lt_top.ne

private theorem volume_real_ball_eq_rpow_mul {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
      R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume 0 hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR d)]

private theorem integral_ball_norm_sq {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖ξ‖ ^ 2 =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        R ^ (d + 2) / ((d : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hf_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2)
      (Metric.ball 0 R) volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [setIntegral_ball_zero_eq_integral_Ioo hf_int, finrank_euclideanSpace_fin]
  let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ
  have hsphere : S = (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have h1 := integral_Ioo_pow_mul_toSphere_real_univ
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := 1)
    rw [finrank_euclideanSpace_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
      Nat.sub_add_cancel hd1, Nat.cast_pred hd1, sub_add_cancel, one_pow,
      zero_pow (NeZero.ne d), sub_zero, one_div_mul_eq_div] at h1
    dsimp only [S]
    exact ((div_eq_iff hd_pos.ne').1 h1).trans (mul_comm _ _)
  have hpolar : (∫ s in Ioo 0 R, s ^ (d - 1) •
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂volume.toSphere) =
      ∫ s in Ioo 0 R, S * s ^ (d + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul]
    have hpow : s ^ (d - 1) * s ^ 2 = s ^ (d + 1) := by
      rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
    dsimp only [S]
    linear_combination S * hpow
  rw [hpolar, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity : d + 1 + 1 ≠ 0),
    sub_zero, hsphere]
  push_cast
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [show d + 1 + 1 = d + 2 by omega]
  field_simp [hd2]
  ring

private theorem integrable_indicator_ball_const {d : ℕ} {R M : ℝ} :
    Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ M)) volume :=
  (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)

private theorem integrable_indicator_ball_norm_sq {d : ℕ} {R M : ℝ} :
    Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun ξ ↦ M * ‖ξ‖ ^ 2)) volume := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

/-- **Berezin–Li–Yau inequality for eigenvalue sums**: for `d ≥ 1`, any nonempty bounded open
domain `Ω ⊆ ℝ^d`, and any `k : ℕ`,
`((2π)² d / (d + 2)) (k / (ω_d vol(Ω)))^{2/d} k ≤ ∑ j ∈ Finset.range k, λ_{j+1}(Ω)`. -/
theorem sum_dirichletVariationalEigenvalue_ge_berezinLiYau
    {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (k : ℕ) :
    ((2 * Real.pi) ^ 2 * (d : ℝ) / ((d : ℝ) + 2)) *
        ((k : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ ((2 : ℝ) / (d : ℝ)) *
        (k : ℝ) ≤
      ∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Ω (j + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  obtain ⟨basis, μ, eigvec, _, _, _, hval, heig, hcf, _⟩ :=
    exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set M : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set volB : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hM_pos : 0 < M := volume_real_open_pos hbd hne
  have hvolB_pos : 0 < volB := volume_real_ball_pos d
  have hBM_pos : 0 < volB * M := mul_pos hvolB_pos hM_pos
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  set R : ℝ := ((k : ℝ) / (volB * M)) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hk_real hBM_pos) _
  have hR_pow_d : R ^ d = (k : ℝ) / (volB * M) := by
    dsimp only [R]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (div_pos hk_real hBM_pos).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hR_sq : R ^ 2 = ((k : ℝ) / (volB * M)) ^ ((2 : ℝ) / (d : ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hk_real hBM_pos).le]
    congr 1; ring
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ ∑ j ∈ Finset.range k, ‖fourierOn (eigvec j) ξ‖ ^ 2
  let h : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ M)
  have horth : Orthonormal ℝ (fun j ↦ W1p.value (eigvec j : W1p volume Ω 2)) := by
    have hfun : (fun j ↦ W1p.value (eigvec j : W1p volume Ω 2)) = basis := funext hval
    rw [hfun]
    exact basis.orthonormal
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_le : ∀ ξ, g ξ ≤ M := fun ξ ↦
    sum_norm_sq_fourierOn_le_volume hbd (Finset.range k) eigvec horth ξ
  have hg_int : Integrable g volume :=
    integrable_finsetSum (Finset.range k) fun j _ ↦ integrable_norm_sq_fourierOn hbd (eigvec j)
  have hh_int : Integrable h volume := integrable_indicator_ball_const
  have hg_integral : ∫ ξ, g ξ = (k : ℝ) := by
    simp only [g]
    rw [integral_finsetSum (Finset.range k) fun j _ ↦
      integrable_norm_sq_fourierOn hbd (eigvec j)]
    have hterm (j : ℕ) : ∫ ξ, ‖fourierOn (eigvec j) ξ‖ ^ 2 = 1 := by
      rw [integral_norm_sq_fourierOn_eq hbd (eigvec j), dirichletL2NormSq_def, hval j,
        basis.orthonormal.1 j, one_pow]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have hh_integral : ∫ ξ, h ξ = (k : ℝ) := by
    simp only [h]
    rw [integral_indicator measurableSet_ball, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, mul_comm, volume_real_ball_eq_rpow_mul hR_pos.le,
      hR_pow_d]
    change M * (((k : ℝ) / (volB * M)) * volB) = (k : ℝ)
    field_simp [hM_pos.ne', hvolB_pos.ne']
  have hg_kin_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * g ξ) volume := by
    have h4pi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
    have hsum :
        Integrable (fun ξ ↦ ∑ j ∈ Finset.range k,
          (4 * Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn (eigvec j) ξ‖ ^ 2))
          volume :=
      integrable_finsetSum (Finset.range k) fun j _ ↦
        (integrable_mul_norm_sq_fourierOn hbd (eigvec j)).const_mul _
    refine hsum.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [h4pi]
  have hh_kin_int : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * h ξ) volume := by
    refine (integrable_indicator_ball_norm_sq (R := R) (M := M)).congr (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · simp only [h, Set.indicator_of_mem hξ, mul_comm]
    · simp only [h, Set.indicator_of_notMem hξ, mul_zero]
  have hbathtub_pt (ξ : EuclideanSpace ℝ (Fin d)) :
      R ^ 2 * (g ξ - h ξ) ≤ ‖ξ‖ ^ 2 * g ξ - ‖ξ‖ ^ 2 * h ξ := by
    have hnonneg : 0 ≤ (‖ξ‖ ^ 2 - R ^ 2) * (g ξ - h ξ) := by
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · have hnorm_lt : ‖ξ‖ < R := mem_ball_zero_iff.mp hξ
        have h1 : ‖ξ‖ ^ 2 - R ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ]
        have h2 : g ξ - h ξ ≤ 0 := by
          simp only [h, Set.indicator_of_mem hξ]
          linarith [hg_le ξ]
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have hR_le : R ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
        have h1 : 0 ≤ ‖ξ‖ ^ 2 - R ^ 2 := by nlinarith
        have h2 : 0 ≤ g ξ - h ξ := by
          simp only [h, Set.indicator_of_notMem hξ, sub_zero]
          exact hg_nn ξ
        exact mul_nonneg h1 h2
    linarith
  have hbathtub : ∫ ξ, ‖ξ‖ ^ 2 * h ξ ≤ ∫ ξ, ‖ξ‖ ^ 2 * g ξ := by
    have hle := integral_mono ((hg_int.sub hh_int).const_mul (R ^ 2))
      (hg_kin_int.sub hh_kin_int) hbathtub_pt
    change ∫ ξ, R ^ 2 * (g ξ - h ξ) ≤ ∫ ξ, (‖ξ‖ ^ 2 * g ξ - ‖ξ‖ ^ 2 * h ξ) at hle
    rw [integral_const_mul, integral_sub hg_int hh_int, hg_integral, hh_integral, sub_self,
      mul_zero, integral_sub hg_kin_int hh_kin_int] at hle
    linarith
  have hh_kin_eq :
      ∫ ξ, ‖ξ‖ ^ 2 * h ξ =
        M * ((d : ℝ) * volB * R ^ (d + 2) / ((d : ℝ) + 2)) := by
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2 * h ξ) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun ξ ↦ M * ‖ξ‖ ^ 2) := by
      ext ξ
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · simp [h, hξ, mul_comm]
      · simp [h, hξ]
    rw [hfun, integral_indicator measurableSet_ball, integral_const_mul,
      integral_ball_norm_sq hR_pos]
  have hg_kin_le :
      4 * Real.pi ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * g ξ ≤
        ∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Ω (j + 1) := by
    have heq_sum :
        4 * Real.pi ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * g ξ =
          ∑ j ∈ Finset.range k,
            ∫ ξ, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourierOn (eigvec j) ξ‖ ^ 2 := by
      rw [← integral_const_mul,
        ← integral_finsetSum (Finset.range k) fun j _ ↦
          integrable_mul_norm_sq_fourierOn hbd (eigvec j)]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only [g, Finset.mul_sum, mul_assoc]
    rw [heq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine (integral_mul_norm_sq_fourierOn_le hbd (eigvec j)).trans_eq ?_
    rw [← dirichletBilin_self, heig j (eigvec j), dirichletL2Inner_self,
      dirichletL2NormSq_def, hval j, basis.orthonormal.1 j, one_pow, mul_one, hcf j]
  have h4pi_pos : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
  have hmul_le := (mul_le_mul_of_nonneg_left hbathtub h4pi_pos).trans hg_kin_le
  rw [hh_kin_eq] at hmul_le
  refine le_of_eq_of_le ?_ hmul_le
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hR_d2 : R ^ (d + 2) = R ^ d * R ^ 2 := by rw [pow_add]
  rw [hR_d2, hR_pow_d, hR_sq]
  have h2pi : 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 := by ring
  rw [h2pi]
  field_simp [hM_pos.ne', hvolB_pos.ne', hd2_ne]

/-- **Berezin–Li–Yau individual eigenvalue lower bound**: for `d ≥ 1`, any nonempty bounded open
domain `Ω ⊆ ℝ^d`, and `k ≥ 1`,
`((2π)² d / (d + 2)) (k / (ω_d vol(Ω)))^{2/d} ≤ λ_k(Ω)`. -/
theorem berezin_li_yau_dirichletVariationalEigenvalue
    {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ((2 * Real.pi) ^ 2 * (d : ℝ) / ((d : ℝ) + 2)) *
        ((k : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ ((2 : ℝ) / (d : ℝ)) ≤
      dirichletVariationalEigenvalue Ω k := by
  have hsum := sum_dirichletVariationalEigenvalue_ge_berezinLiYau hbd hne k
  have hmono : ∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Ω (j + 1) ≤
      (k : ℝ) * dirichletVariationalEigenvalue Ω k := by
    calc
      ∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Ω (j + 1)
          ≤ ∑ _ ∈ Finset.range k, dirichletVariationalEigenvalue Ω k :=
            Finset.sum_le_sum fun j hj ↦
              dirichletVariationalEigenvalue_mono hne (by
                rw [Finset.mem_range] at hj
                omega)
      _ = (k : ℝ) * dirichletVariationalEigenvalue Ω k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hmul :
      ((2 * Real.pi) ^ 2 * (d : ℝ) / ((d : ℝ) + 2)) *
          ((k : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ ((2 : ℝ) / (d : ℝ)) *
          (k : ℝ) ≤
        dirichletVariationalEigenvalue Ω k * (k : ℝ) := by
    linarith [hsum, hmono]
  exact le_of_mul_le_mul_right hmul hk_pos

end BerezinLiYauMain

/-! ### Concrete Non-Vacuity and Strictness Witnesses on the Unit Square -/

section UnitSquareWitnesses

private theorem volume_real_ball_two :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [measureReal_def]
  have hc := dirichletWeylCoeff_two
  rw [dirichletWeylCoeff_def] at hc
  have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos two_pos Real.pi_pos).ne'
  have h := (div_eq_iff h2pi).mp hc
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

private theorem volume_real_unitSquareDomain :
    volume.real (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [measureReal_def, unitSquareDomain_def, volume_real_openBox (fun _ ↦ zero_le_one)]
  norm_num

/-- Exact evaluation of the Berezin–Li–Yau lower bound on the planar unit square `(0, 1)²` at
`k = 1`, giving `2π`. -/
theorem berezinLiYau_unitSquareDomain_one_eq :
    ((2 * Real.pi) ^ 2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2)) *
        (((1 : ℕ) : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
          volume.real (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) ^
          ((2 : ℝ) / ((2 : ℕ) : ℝ)) =
      2 * Real.pi := by
  rw [volume_real_ball_two, volume_real_unitSquareDomain]
  push_cast
  rw [div_self two_ne_zero, Real.rpow_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Concrete non-vacuity and strictness witness on `(0, 1)²` at `k = 1`: the Berezin–Li–Yau bound
evaluates to `2π`, strictly below `λ₁((0, 1)²) = 2π²`. -/
theorem berezinLiYau_unitSquareDomain_one_lt :
    ((2 * Real.pi) ^ 2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2)) *
        (((1 : ℕ) : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
          volume.real (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) ^
          ((2 : ℝ) / ((2 : ℕ) : ℝ)) <
      dirichletVariationalEigenvalue unitSquareDomain 1 := by
  rw [berezinLiYau_unitSquareDomain_one_eq, dirichletVariationalEigenvalue_unitSquareDomain_one]
  nlinarith [Real.two_le_pi]

/-- Concrete witness on `(0, 1)²` at `k = 2`: the Berezin–Li–Yau eigenvalue-sum lower bound
evaluates to `8π`, strictly below `λ₁((0, 1)²) + λ₂((0, 1)²) = 7π²`. -/
theorem sum_dirichletVariationalEigenvalue_unitSquareDomain_two_gt :
    ((2 * Real.pi) ^ 2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2)) *
        (((2 : ℕ) : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
          volume.real (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) ^
          ((2 : ℝ) / ((2 : ℕ) : ℝ)) *
        ((2 : ℕ) : ℝ) <
      ∑ j ∈ Finset.range 2, dirichletVariationalEigenvalue unitSquareDomain (j + 1) := by
  rw [volume_real_ball_two, volume_real_unitSquareDomain, Finset.sum_range_succ,
    Finset.sum_range_one, zero_add, dirichletVariationalEigenvalue_unitSquareDomain_one,
    dirichletVariationalEigenvalue_unitSquareDomain_two]
  push_cast
  rw [div_self two_ne_zero, Real.rpow_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_eq : ((2 * Real.pi) ^ 2 * 2 / (2 + 2)) * (2 / (Real.pi * 1)) * 2 = 8 * Real.pi := by
    field_simp
    ring
  rw [h_eq]
  nlinarith [Real.two_le_pi]

end UnitSquareWitnesses

end DirichletLaplacian
