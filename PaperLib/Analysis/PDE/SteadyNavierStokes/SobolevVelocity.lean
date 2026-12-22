/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.FixedPoint.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Sobolev Velocity Spaces, Poincaré, Compactness, and `L³`/`L⁶` Embeddings

Velocity-space functional analysis for steady incompressible viscous flows directly on
`TauCeti.PDE.SobolevH10Vec Ω = (W^{1,2}_0(Ω))^d`: value/gradient projections, the closed Hilbert
solenoidal subspace `solenoidalH10Submodule Ω = ker(div)` with zero-mean `L²` divergence range and
orthogonal pressure characterization plus nontrivial witnesses, canonical `L²` and gradient
inner-product forms, Dirichlet Poincaré and norm equivalence, Rellich--Kondrachov compactness, and
scalar/vector `W^{1,2}_0(Ω) ↪ L⁶(Ω), L³(Ω)` Sobolev embeddings with `L²`--`L⁶`
Gagliardo--Nirenberg interpolation for `1 ≤ d ≤ 3`.

## Main declarations

* `w1pPartialDerivL_ofTestFunctionₗ_ae`, `sobolevH10VecValueL`, `sobolevH10VecGradL`,
  `solenoidalH10Submodule`, `sobolevDivH10L_mem_l2ZeroMeanSubmodule`,
  `mem_solenoidalH10Submodule_iff_inner_l2ZeroMean`, `norm_sobolevDivH10L_le_sqrt_dim_mul_grad`,
  `velocityL2Form`, `velocityGradForm`, `isInnerProductForm_velocityL2Form`,
  `isInnerProductForm_velocityGradForm`, `zero_mem_solenoidalH10Submodule`,
  `exists_not_mem_solenoidalH10Submodule`, `exists_ne_zero_mem_solenoidalH10Submodule`.
* `poincare_velocityH10_of_subset_ball`, `exists_poincare_velocityH10`,
  `exists_mul_norm_le_formNorm_velocityGradForm`, `isCompactOperator_sobolevH10VecValueL`.
* `exists_w1p0_L6_bound`, `exists_w1p0_L3_interp`, `w1p0_L3_bound`, `velocityValFun`,
  `velocityL3Norm`, `velocityL6Norm`, `component_memLp_six`, `component_memLp_three`,
  `velocityL3Norm_le_sqrt_mul_sqrt`, `exists_velocityL6Norm_le_grad`,
  `exists_velocityL3Norm_le_interp`, `exists_velocityL3Norm_le_grad`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private helpers -/

section Helpers

variable {d : ℕ}

private def piLpSingleCLM {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin d) : Y →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun _ _ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_congr rfl fun j _ ↦ show ‖if j = i then y else (0 : Y)‖ ^ 2 =
        if j = i then ‖y‖ ^ 2 else 0 by split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ i]
      simp

private theorem piLpSingleCLM_apply {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i j : Fin d) (y : Y) : piLpSingleCLM i y j = if j = i then y else 0 := rfl

private theorem norm_euclideanSpace_single_one (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i

private theorem poincare_w1p0_of_subset_ball (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball c R) (w : W1p0 volume Ω 2) :
    ‖W1p.value (w : W1p volume Ω 2)‖ ≤ 2 * R * ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
  cases d with
  | zero => omega
  | succ n =>
    exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hΩ
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)

private theorem eLpNorm_three_le_sqrt_two_mul_sqrt_six
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf2 : MemLp f 2 μ) (hf6 : MemLp f 6 μ) :
    (eLpNorm f 3 μ).toReal ≤
      Real.sqrt (eLpNorm f 2 μ).toReal * Real.sqrt (eLpNorm f 6 μ).toReal := by
  have hexp : (3 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2) * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      ← mul_add, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h31 : (1 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = 4 * (3 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv_cancel (a := (3 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring
    rw [show (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (1 + (3 : ℝ≥0∞)⁻¹) by
        rw [mul_add, mul_one], h31, ← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ← mul_assoc, mul_assoc ((2 : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hle := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
    (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hexp
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf6.eLpNorm_ne_top)) hle
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal

private theorem interp_sqrt_bound {a b c C : ℝ} (hC : 0 ≤ C) (hb : b ≤ C * c) :
    Real.sqrt a * Real.sqrt b ≤ Real.sqrt C * Real.sqrt a * Real.sqrt c :=
  (mul_le_mul_of_nonneg_left (show Real.sqrt b ≤ Real.sqrt C * Real.sqrt c by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem interp_poincare_bound {x a g C3 Cp : ℝ} (hC3 : 0 ≤ C3) (hCp : 0 ≤ Cp)
    (hg : 0 ≤ g) (hx : x ≤ C3 * Real.sqrt a * Real.sqrt g) (ha : a ≤ Cp * g) :
    x ≤ C3 * Real.sqrt Cp * g := by
  have h1 : Real.sqrt a ≤ Real.sqrt Cp * Real.sqrt g := by
    rw [← Real.sqrt_mul hCp]; exact Real.sqrt_le_sqrt ha
  calc x ≤ C3 * (Real.sqrt Cp * Real.sqrt g) * Real.sqrt g :=
      hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC3) (Real.sqrt_nonneg _))
    _ = C3 * Real.sqrt Cp * (Real.sqrt g * Real.sqrt g) := by ring
    _ = C3 * Real.sqrt Cp * g := by rw [Real.mul_self_sqrt hg]

end Helpers

/-! ### Section 1: Value, Gradient, Solenoidal Subspace, and Bilinear Forms -/

section VelocityForms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Almost-everywhere evaluation of the weak partial derivative `w1pPartialDerivL i` on a smooth
compactly supported test function `phi ∈ 𝓓(Ω, ℝ)` embedded in `W^{1,2}(Ω)`. -/
theorem w1pPartialDerivL_ofTestFunctionₗ_ae (i : Fin d) (phi : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 phi) x =
        fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
  filter_upwards [w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 phi),
    gradientTestFunctionLp_apply_ae (mu := volume) 2 phi] with x h1 h2
  rw [h1, W1p.gradient_ofTestFunctionₗ, h2, inner_gradient_left]

private theorem w1pPartialDerivL_ofTestFunctionₗ_ne_zero (i : Fin d) (phi : 𝓓(Ω, ℝ))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : phi x₀ ≠ 0) :
    w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 phi) ≠ 0 := by
  intro h0
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) x e = 0 := by
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i phi,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2
    rw [← h1, h0, h2, Pi.zero_apply]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) x e) :=
    (phi.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero_all (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) x e = 0 := by
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · by_contra hne
      let U := (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
        {y | fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) y e ≠ 0}
      have hUopen : IsOpen U := Ω.isOpen.inter (isOpen_ne.preimage hcont)
      have hUpos : 0 < volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) U := by
        rw [Measure.restrict_apply hUopen.measurableSet, inter_eq_left.mpr inter_subset_left]
        exact hUopen.measure_pos volume ⟨x, hx, hne⟩
      exact hUpos.ne' (measure_mono_null (fun _ hy ↦ hy.2) hae)
    · rw [fderiv_of_notMem_tsupport ℝ (fun hmem ↦ hx (phi.tsupport_subset hmem))]; simp
  let f : ℝ → ℝ := fun t ↦ phi (x₀ + t • e)
  have hhasDeriv (t : ℝ) : HasDerivAt f
      (fderiv ℝ (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ + t • e) e) t :=
    (phi.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const e).const_add x₀)
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isBounded.subset_ball x₀
  let t : ℝ := max R 0 + 1
  have hft : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ (hhasDeriv s).differentiableAt)
    (fun s ↦ by rw [(hhasDeriv s).deriv, hzero_all]) t 0
  have hnotmem : x₀ + t • e ∉ tsupport (phi : EuclideanSpace ℝ (Fin d) → ℝ) := fun hmem ↦ by
    have hlt := Metric.mem_ball.mp (hR hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_euclideanSpace_single_one,
      mul_one, Real.norm_of_nonneg (by positivity)] at hlt
    linarith [le_max_left R 0]
  exact hx₀ ((show f 0 = phi x₀ by simp [f]).symm.trans
    (hft.symm.trans (image_eq_zero_of_notMem_tsupport
      (f := (phi : EuclideanSpace ℝ (Fin d) → ℝ)) hnotmem)))

/-- The continuous linear `L²`-value projection `H¹₀(Ω; ℝ^d) → L²(Ω; ℝ^d)`. -/
def sobolevH10VecValueL :
    SobolevH10Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  sobolevH1VecValueL.comp sobolevH10VecInclL

theorem sobolevH10VecValueL_def :
    sobolevH10VecValueL (Ω := Ω) = sobolevH1VecValueL.comp sobolevH10VecInclL := by rfl

@[simp, grind =]
theorem sobolevH10VecValueL_apply (u : SobolevH10Vec Ω) (i : Fin d) :
    sobolevH10VecValueL u i = W1p.value (u i : W1p volume Ω 2) := by simp [sobolevH10VecValueL_def]

theorem norm_sobolevH10VecValueL_sq_eq (u : SobolevH10Vec Ω) :
    ‖sobolevH10VecValueL u‖ ^ 2 = ∑ i : Fin d, ‖W1p.value (u i : W1p volume Ω 2)‖ ^ 2 := by
  simpa [sobolevH10VecValueL_def] using norm_sobolevH1VecValueL_sq_eq (sobolevH10VecInclL u)

theorem norm_sobolevH10VecValueL_le (u : SobolevH10Vec Ω) : ‖sobolevH10VecValueL u‖ ≤ ‖u‖ := by
  rw [← norm_sobolevH10VecInclL u]; exact norm_sobolevH1VecValueL_le (sobolevH10VecInclL u)

/-- The value projection `H¹₀(Ω; ℝ^d) → L²(Ω; ℝ^d)` is injective. -/
theorem sobolevH10VecValueL_injective : Function.Injective (sobolevH10VecValueL (Ω := Ω)) := by
  intro u v huv; refine PiLp.ext fun i ↦ Subtype.ext (W1p.ext_value ?_)
  simpa only [sobolevH10VecValueL_apply] using congrArg (fun f ↦ f i) huv

/-- The continuous linear weak Jacobian gradient `H¹₀(Ω; ℝ^d) → L²(Ω; ℝ^{d×d})`. -/
def sobolevH10VecGradL :
    SobolevH10Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  sobolevGradL.comp sobolevH10VecInclL

theorem sobolevH10VecGradL_def :
    sobolevH10VecGradL (Ω := Ω) = sobolevGradL.comp sobolevH10VecInclL := by rfl

@[simp, grind =]
theorem sobolevH10VecGradL_apply (u : SobolevH10Vec Ω) (i j : Fin d) :
    sobolevH10VecGradL u i j = w1pPartialDerivL j (u i : W1p volume Ω 2) := by
  simp [sobolevH10VecGradL_def]

theorem norm_sobolevH10VecGradL_sq_eq (u : SobolevH10Vec Ω) :
    ‖sobolevH10VecGradL u‖ ^ 2 = ∑ i : Fin d, ‖W1p.gradient (u i : W1p volume Ω 2)‖ ^ 2 := by
  simpa [sobolevH10VecGradL_def] using norm_sobolevGradL_sq_eq (sobolevH10VecInclL u)

theorem norm_sobolevH10Vec_sq_eq (u : SobolevH10Vec Ω) :
    ‖u‖ ^ 2 = ‖sobolevH10VecValueL u‖ ^ 2 + ‖sobolevH10VecGradL u‖ ^ 2 := by
  rw [← norm_sobolevH10VecInclL u]; exact norm_sobolevH1Vec_sq_eq (sobolevH10VecInclL u)

theorem norm_sobolevH10VecGradL_le (u : SobolevH10Vec Ω) : ‖sobolevH10VecGradL u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sobolevH10Vec_sq_eq]; linarith [sq_nonneg ‖sobolevH10VecValueL u‖])
    (norm_nonneg u)

/-- The solenoidal (divergence-free) velocity subspace `V(Ω) = {u ∈ H¹₀(Ω; ℝ^d) | div u = 0}`. -/
def solenoidalH10Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (SobolevH10Vec Ω) :=
  LinearMap.ker (sobolevDivH10L (Ω := Ω)).toLinearMap

theorem solenoidalH10Submodule_def :
    solenoidalH10Submodule Ω = LinearMap.ker (sobolevDivH10L (Ω := Ω)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_solenoidalH10Submodule_iff (u : SobolevH10Vec Ω) :
    u ∈ solenoidalH10Submodule Ω ↔ sobolevDivH10L u = 0 := by rfl

/-- The solenoidal velocity subspace `V(Ω)` is closed in `H¹₀(Ω; ℝ^d)`. -/
theorem isClosed_solenoidalH10Submodule :
    IsClosed (solenoidalH10Submodule Ω : Set (SobolevH10Vec Ω)) := by
  rw [show (solenoidalH10Submodule Ω : Set (SobolevH10Vec Ω)) = sobolevDivH10L ⁻¹' {0} by
    ext u; simp [mem_solenoidalH10Submodule_iff]]
  exact isClosed_singleton.preimage (sobolevDivH10L (Ω := Ω)).continuous

/-- The solenoidal velocity subspace `V(Ω)` is a complete Hilbert space. -/
theorem completeSpace_solenoidalH10Submodule : CompleteSpace (solenoidalH10Submodule Ω) :=
  isClosed_solenoidalH10Submodule.completeSpace_coe

private theorem w1pPartialDerivL_mem_l2ZeroMeanSubmodule
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i : Fin d) (w : W1p0 volume Ω 2) :
    w1pPartialDerivL i (w : W1p volume Ω 2) ∈ l2ZeroMeanSubmodule Ω := by
  have hcl : IsClosed ((w1pPartialDerivL (Ω := Ω) i) ⁻¹' (l2ZeroMeanSubmodule Ω :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))) :=
    (isClosed_l2ZeroMeanSubmodule hb.measure_lt_top).preimage (w1pPartialDerivL i).continuous
  refine w1p0Submodule_subset_of_isClosed hcl (fun phi ↦ ?_)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)
  rw [Set.mem_preimage, SetLike.mem_coe, mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top
    hb.measure_lt_top, integral_congr_ae (w1pPartialDerivL_ofTestFunctionₗ_ae i phi),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (phi.tsupport_subset h))]; simp]
  exact integral_fderiv_apply_eq_zero_of_hasCompactSupport (phi.contDiff.of_le (by simp))
    phi.hasCompactSupport (EuclideanSpace.single i (1 : ℝ))

/-- On a bounded open set `Ω ⊆ ℝ^d`, the weak divergence of every zero-boundary velocity field
`u ∈ H¹₀(Ω; ℝ^d)` has zero mean over `Ω`: `sobolevDivH10L u ∈ l2ZeroMeanSubmodule Ω`. -/
theorem sobolevDivH10L_mem_l2ZeroMeanSubmodule
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : SobolevH10Vec Ω) :
    sobolevDivH10L u ∈ l2ZeroMeanSubmodule Ω := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  refine (l2ZeroMeanSubmodule Ω).sum_mem fun i _ ↦ ?_
  rw [sobolevH10VecInclL_apply]
  exact w1pPartialDerivL_mem_l2ZeroMeanSubmodule hb i (u i)

/-- On a bounded open set `Ω ⊆ ℝ^d`, a zero-boundary velocity field `u ∈ H¹₀(Ω; ℝ^d)` is
divergence-free (`u ∈ solenoidalH10Submodule Ω`) if and only if its divergence is `L²`-orthogonal
to every zero-mean pressure test function `q ∈ l2ZeroMeanSubmodule Ω`. -/
theorem mem_solenoidalH10Submodule_iff_inner_l2ZeroMean
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : SobolevH10Vec Ω) :
    u ∈ solenoidalH10Submodule Ω ↔
        ∀ q : l2ZeroMeanSubmodule Ω, ⟪sobolevDivH10L u, q.val⟫_ℝ = 0 := by
  rw [mem_solenoidalH10Submodule_iff]
  refine ⟨fun h q ↦ by rw [h, inner_zero_left], fun h ↦ ?_⟩
  exact inner_self_eq_zero.mp (h ⟨sobolevDivH10L u, sobolevDivH10L_mem_l2ZeroMeanSubmodule hb u⟩)

/-- The canonical `L²` velocity inner-product form `(u, v) ↦ ⟪u, v⟫_{L²(Ω)}` on `H¹₀(Ω; ℝ^d)`. -/
def velocityL2Form (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
  (innerₗ _).compl₁₂ (sobolevH10VecValueL (Ω := Ω)).toLinearMap
    (sobolevH10VecValueL (Ω := Ω)).toLinearMap

theorem velocityL2Form_def :
    velocityL2Form Ω = (innerₗ _).compl₁₂ (sobolevH10VecValueL (Ω := Ω)).toLinearMap
      (sobolevH10VecValueL (Ω := Ω)).toLinearMap := by rfl

@[simp, grind =]
theorem velocityL2Form_apply (u v : SobolevH10Vec Ω) :
    velocityL2Form Ω u v = ⟪sobolevH10VecValueL u, sobolevH10VecValueL v⟫_ℝ := by rfl

theorem formNorm_velocityL2Form_eq (u : SobolevH10Vec Ω) :
    formNorm (velocityL2Form Ω) u = ‖sobolevH10VecValueL u‖ := by
  rw [velocityL2Form_def, formNorm_compl₁₂, formNorm_innerₗ]; rfl

/-- `velocityL2Form Ω` is a symmetric positive-definite inner-product form on `H¹₀(Ω; ℝ^d)`. -/
theorem isInnerProductForm_velocityL2Form : IsInnerProductForm (velocityL2Form Ω) :=
  (isInnerProductForm_innerₗ _).compl₁₂ sobolevH10VecValueL_injective

/-- The canonical Dirichlet gradient form `(u, v) ↦ ⟪∇u, ∇v⟫_{L²(Ω)}` on `H¹₀(Ω; ℝ^d)`. -/
def velocityGradForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
  (innerₗ _).compl₁₂ (sobolevH10VecGradL (Ω := Ω)).toLinearMap
    (sobolevH10VecGradL (Ω := Ω)).toLinearMap

theorem velocityGradForm_def :
    velocityGradForm Ω = (innerₗ _).compl₁₂ (sobolevH10VecGradL (Ω := Ω)).toLinearMap
      (sobolevH10VecGradL (Ω := Ω)).toLinearMap := by rfl

@[simp, grind =]
theorem velocityGradForm_apply (u v : SobolevH10Vec Ω) :
    velocityGradForm Ω u v = ⟪sobolevH10VecGradL u, sobolevH10VecGradL v⟫_ℝ := by rfl

theorem formNorm_velocityGradForm_eq (u : SobolevH10Vec Ω) :
    formNorm (velocityGradForm Ω) u = ‖sobolevH10VecGradL u‖ := by
  rw [velocityGradForm_def, formNorm_compl₁₂, formNorm_innerₗ]; rfl

/-- Cauchy--Schwarz divergence bound on `H¹₀(Ω; ℝ^d)`:
`‖div u‖_{L²(Ω)} ≤ √d * formNorm (velocityGradForm Ω) u`. -/
theorem norm_sobolevDivH10L_le_sqrt_dim_mul_grad (u : SobolevH10Vec Ω) :
    ‖sobolevDivH10L u‖ ≤ Real.sqrt (d : ℝ) * formNorm (velocityGradForm Ω) u := by
  rw [formNorm_velocityGradForm_eq, sobolevDivH10L_apply, sobolevDivL_apply]
  have h1 : ‖∑ i : Fin d, w1pPartialDerivL i (sobolevH10VecInclL u i)‖ ≤
      ∑ i : Fin d, ‖W1p.gradient (u i : W1p volume Ω 2)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [sobolevH10VecInclL_apply]; exact norm_w1pPartialDerivL_le i (u i : W1p volume Ω 2))
  refine h1.trans (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun i : Fin d ↦ ‖W1p.gradient (u i : W1p volume Ω 2)‖)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← norm_sobolevH10VecGradL_sq_eq u, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)] using hcs

/-- On a bounded open set `Ω ⊆ ℝ^d`, the weak gradient `sobolevH10VecGradL` is injective. -/
theorem sobolevH10VecGradL_injective (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Function.Injective (sobolevH10VecGradL (Ω := Ω)) := by
  obtain ⟨C, hC, hpoin⟩ := poincare_sobolevH10Vec hb
  intro u v huv
  have hsub : sobolevH10VecGradL (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hp := hpoin (u - v)
  rw [← ContinuousLinearMap.comp_apply, ← sobolevH10VecGradL_def, hsub, norm_zero,
    zero_pow two_ne_zero] at hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hp hC) (sq_nonneg _))))

/-- On a bounded open set `Ω ⊆ ℝ^d`, `velocityGradForm Ω` is an inner-product form. -/
theorem isInnerProductForm_velocityGradForm (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsInnerProductForm (velocityGradForm Ω) :=
  (isInnerProductForm_innerₗ _).compl₁₂ (sobolevH10VecGradL_injective hb)

/-- Positive witness: the zero velocity field lies in `solenoidalH10Submodule Ω`. -/
theorem zero_mem_solenoidalH10Submodule : (0 : SobolevH10Vec Ω) ∈ solenoidalH10Submodule Ω :=
  (solenoidalH10Submodule Ω).zero_mem

/-- Negative witness: on any nonempty open set `Ω ⊆ ℝ^d` with `d > 0`, there exists a velocity
field `u ∈ H¹₀(Ω; ℝ^d)` with nonzero divergence, so `solenoidalH10Submodule Ω ≠ ⊤`. -/
theorem exists_not_mem_solenoidalH10Submodule (hd : 0 < d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ u : SobolevH10Vec Ω, u ∉ solenoidalH10Submodule Ω := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let phi : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩; let i₀ : Fin d := ⟨0, hd⟩
  let w : W1p0 volume Ω 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then w else 0), ?_⟩
  rw [mem_solenoidalH10Submodule_iff, sobolevDivH10L_apply, sobolevDivL_apply]
  have hterm (i : Fin d) : w1pPartialDerivL i (sobolevH10VecInclL
      (WithLp.toLp 2 (fun j ↦ if j = i₀ then w else 0)) i) =
      if i = i₀ then w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 phi) else 0 := by
    rw [sobolevH10VecInclL_apply]
    change w1pPartialDerivL i ((if i = i₀ then w else 0 : W1p0 volume Ω 2) : W1p volume Ω 2) = _
    split_ifs with hi <;> [subst hi; simp]; rfl
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq' Finset.univ i₀, Finset.mem_univ, ↓reduceIte]
  exact w1pPartialDerivL_ofTestFunctionₗ_ne_zero i₀ phi (x₀ := x₀) (by simp [phi, hgx₀])

/-- On any nonempty open set `Ω ⊆ ℝ^d` with `d > 0`, `SobolevH10Vec Ω` is nontrivial. -/
theorem nontrivial_sobolevH10Vec (hd : 0 < d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : Nontrivial (SobolevH10Vec Ω) := by
  obtain ⟨u, hu⟩ := exists_not_mem_solenoidalH10Submodule hd hΩ
  rw [mem_solenoidalH10Submodule_iff] at hu
  exact ⟨⟨u, 0, fun h ↦ hu (by rw [h, map_zero])⟩⟩

/-- Nontrivial positive witness: in dimension `d ≥ 2`, on any nonempty open set `Ω ⊆ ℝ^d`, there
exists a nonzero compactly supported solenoidal velocity field `u ∈ solenoidalH10Submodule Ω`,
constructed as the planar curl `(-∂₁ g, ∂₀ g, 0, ..., 0)` of a smooth bump `g ∈ C_c^∞(Ω)`. -/
theorem exists_ne_zero_mem_solenoidalH10Submodule (hd : 2 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ u : SobolevH10Vec Ω, u ≠ 0 ∧ u ∈ solenoidalH10Submodule Ω := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ); let e₁ := EuclideanSpace.single i₁ (1 : ℝ)
  have hsm (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ g x v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp (v : EuclideanSpace ℝ (Fin d)) : tsupport (fun x ↦ fderiv ℝ g x v) ⊆ tsupport g :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])) isClosed_closure
  have hcs (v : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (fun x ↦ fderiv ℝ g x v) :=
    hgc.of_isClosed_subset isClosed_closure (hsupp v)
  let φ₀ : 𝓓(Ω, ℝ) := ⟨fun x ↦ -(fderiv ℝ g x e₁), (hsm e₁).neg, (hcs e₁).neg,
    (tsupport_neg (fun x ↦ fderiv ℝ g x e₁)).symm ▸ (hsupp e₁).trans hgs⟩
  let φ₁ : 𝓓(Ω, ℝ) := ⟨fun x ↦ fderiv ℝ g x e₀, hsm e₀, hcs e₀, (hsupp e₀).trans hgs⟩
  let w₀ : W1p0 volume Ω 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₀⟩
  let w₁ : W1p0 volume Ω 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩
  let u : SobolevH10Vec Ω := WithLp.toLp 2 (fun i ↦ if i = i₀ then w₀ else if i = i₁ then w₁ else 0)
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    have h1 : w₁ = 0 := by simpa [u, hi01.symm] using congrArg (fun f : SobolevH10Vec Ω ↦ f i₁) hu0
    have hval0 : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ₁) = 0 :=
      show W1p.value (w₁ : W1p volume Ω 2) = 0 by rw [h1]; simp
    have hdiv0 : w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 ⟨g, hg, hgc, hgs⟩) = 0 := by
      refine Lp.ext ?_
      filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i₀ ⟨g, hg, hgc, hgs⟩,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ₁,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2 hz
      rw [hx1, hz, Pi.zero_apply]; exact hx2.symm.trans (by rw [hval0, hz, Pi.zero_apply])
    exact w1pPartialDerivL_ofTestFunctionₗ_ne_zero i₀ ⟨g, hg, hgc, hgs⟩ (x₀ := x₀)
      (by simp [hgx₀]) hdiv0
  · rw [mem_solenoidalH10Submodule_iff, sobolevDivH10L_apply, sobolevDivL_apply]
    have hterm (i : Fin d) : w1pPartialDerivL i (sobolevH10VecInclL u i) =
        (if i = i₀ then w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ₀) else 0) +
        (if i = i₁ then w1pPartialDerivL i₁ (W1p.ofTestFunctionₗ volume Ω 2 φ₁) else 0) := by
      rw [sobolevH10VecInclL_apply]
      change w1pPartialDerivL i ((if i = i₀ then w₀ else if i = i₁ then w₁ else 0 :
        W1p0 volume Ω 2) : W1p volume Ω 2) = _
      by_cases h0 : i = i₀
      · subst h0; simp [hi01, w₀]
      · by_cases h1 : i = i₁ <;> [subst h1; skip] <;> simp [w₁, *]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ↓reduceIte]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ₀))
        (w1pPartialDerivL i₁ (W1p.ofTestFunctionₗ volume Ω 2 φ₁)),
      w1pPartialDerivL_ofTestFunctionₗ_ae i₀ φ₀, w1pPartialDerivL_ofTestFunctionₗ_ae i₁ φ₁,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hadd h0 h1 hz
    rw [hadd, Pi.add_apply, h0, h1, hz, Pi.zero_apply]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable (by simp) x
    have hf0 : fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) x e₀ =
        -(fderiv ℝ (fderiv ℝ g) x e₀ e₁) := by
      change fderiv ℝ (-fun y ↦ fderiv ℝ g y e₁) x e₀ = _
      rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const e₁ x)).neg.fderiv]; simp
    have hf1 : fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin d) → ℝ) x e₁ =
        fderiv ℝ (fderiv ℝ g) x e₁ e₀ := by
      change fderiv ℝ (fun y ↦ fderiv ℝ g y e₀) x e₁ = _
      rw [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const e₀ x)).fderiv]; simp
    change fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) x e₀ +
        fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin d) → ℝ) x e₁ = 0
    rw [hf0, hf1, (hg.contDiffAt.isSymmSndFDerivAt (by simp)) e₀ e₁, neg_add_cancel]

end VelocityForms

/-! ### Section 2: Dirichlet Poincaré Inequality and Norm Equivalence -/

section Poincare

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Explicit Dirichlet Poincaré inequality on a ball-contained domain** in `formNorm` form:
whenever `Ω ⊆ B(c, R)` with `0 ≤ R`, `formNorm (velocityL2Form Ω) u ≤ 2 R * ‖∇u‖_{L²}`. -/
theorem poincare_velocityH10_of_subset_ball {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball c R) (u : SobolevH10Vec Ω) :
    formNorm (velocityL2Form Ω) u ≤ 2 * R * formNorm (velocityGradForm Ω) u := by
  rw [formNorm_velocityL2Form_eq, formNorm_velocityGradForm_eq]
  by_cases hd : d = 0
  · subst hd
    rw [sq_eq_zero_iff.mp (by simp [norm_sobolevH10VecValueL_sq_eq] :
      ‖sobolevH10VecValueL u‖ ^ 2 = 0)]
    positivity
  · refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg zero_le_two hR) (norm_nonneg _))
    rw [norm_sobolevH10VecValueL_sq_eq, mul_pow, norm_sobolevH10VecGradL_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (poincare_w1p0_of_subset_ball (Nat.pos_of_ne_zero hd) hΩ (u i)) 2).trans_eq (mul_pow _ _ 2)

/-- **Dirichlet Poincaré inequality on `H¹₀(Ω; ℝ^d)` in `formNorm` form** on bounded open sets. -/
theorem exists_poincare_velocityH10 (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ Cp > 0, ∀ u : SobolevH10Vec Ω,
      formNorm (velocityL2Form Ω) u ≤ Cp * formNorm (velocityGradForm Ω) u := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  exact ⟨2 * max R₀ 1, mul_pos zero_lt_two hR, fun u ↦ poincare_velocityH10_of_subset_ball hR.le
    (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) u⟩

theorem formNorm_velocityGradForm_le_norm (u : SobolevH10Vec Ω) :
    formNorm (velocityGradForm Ω) u ≤ ‖u‖ := by
  rw [formNorm_velocityGradForm_eq]; exact norm_sobolevH10VecGradL_le u

/-- Lower norm comparison (Poincaré equivalence): on any bounded open set `Ω ⊆ ℝ^d`, there exists
`c > 0` such that `c * ‖u‖ ≤ formNorm (velocityGradForm Ω) u` for all `u ∈ H¹₀(Ω; ℝ^d)`. -/
theorem exists_mul_norm_le_formNorm_velocityGradForm
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ c > 0, ∀ u : SobolevH10Vec Ω, c * ‖u‖ ≤ formNorm (velocityGradForm Ω) u := by
  obtain ⟨C, hC, hpoin⟩ := poincare_sobolevH10Vec hb
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun u ↦ ?_⟩
  rw [formNorm_velocityGradForm_eq]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hC.le]
  have hp := hpoin u; rwa [← ContinuousLinearMap.comp_apply, ← sobolevH10VecGradL_def] at hp

end Poincare

/-! ### Section 3: Rellich--Kondrachov Compactness on `SobolevH10Vec Ω` -/

section RellichKondrachov

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Vector-valued Rellich--Kondrachov compactness**: on any bounded open set `Ω ⊆ ℝ^d`, the
canonical `L²`-value embedding `H¹₀(Ω; ℝ^d) → L²(Ω; ℝ^d)` is a compact operator. -/
theorem isCompactOperator_sobolevH10VecValueL
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (sobolevH10VecValueL (Ω := Ω)) := by
  have hK : IsCompactOperator (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hb
  let term (i : Fin d) : SobolevH10Vec Ω →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (piLpSingleCLM i).comp ((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
      (PiLp.proj 2 (fun _ : Fin d ↦ W1p0 volume Ω 2) i))
  have hsum : (sobolevH10VecValueL (Ω := Ω)) = ∑ i : Fin d, term i := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, term,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, W1p0.valueL_apply, sobolevH10VecValueL_apply]
    change W1p.value (u j : W1p volume Ω 2) =
      ∑ i : Fin d, piLpSingleCLM i (W1p.value (u i : W1p volume Ω 2)) j
    simp [piLpSingleCLM_apply]
  rw [hsum]
  have hmem : ∀ s : Finset (Fin d), IsCompactOperator (fun u : SobolevH10Vec Ω ↦
      (∑ i ∈ s, term i) u) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := SobolevH10Vec Ω) (M₂ := PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) using 1; funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator (fun u : SobolevH10Vec Ω ↦ term a u) :=
        (hK.comp_clm (PiLp.proj 2 (fun _ : Fin d ↦ W1p0 volume Ω 2) a)).clm_comp (piLpSingleCLM a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ

end RellichKondrachov

/-! ### Section 4: `L⁶` and `L³` Sobolev Embeddings and Gagliardo--Nirenberg Interpolation -/

section SobolevEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Scalar `W^{1,2}_0(Ω) ↪ L⁶(Ω)` Sobolev embedding for `1 ≤ d ≤ 3`**: on any bounded open set
`Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3`, every `u ∈ W^{1,2}_0(Ω)` lies in `L⁶(Ω)` with
`‖u‖_{L⁶(Ω)} ≤ C₆ ‖∇u‖_{L²(Ω)}`. -/
theorem exists_w1p0_L6_bound (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C6 > 0, ∀ u : W1p0 volume Ω 2,
      MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C6 * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  by_cases hd2 : d ≤ 2
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) h⟩⟩
    have hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ := hb.measure_lt_top.ne
    set n : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
    have hδn : (1 / 3 : ℝ) < n⁻¹ := by
      simp only [n, finrank_euclideanSpace_fin]
      rw [one_div, inv_lt_inv₀ (by norm_num) (by exact_mod_cast (by omega : 0 < d))]
      linarith [show (d : ℝ) ≤ 2 by exact_mod_cast hd2]
    set Cenn : ℝ≥0∞ := ENNReal.ofReal (n⁻¹ * volume.real (Metric.ball
      (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-n⁻¹) * ((1 - (1 / 3 : ℝ)) / (n⁻¹ - (1 / 3 : ℝ))) ^
      (1 - (1 / 3 : ℝ))) * volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (n⁻¹ - (1 / 3 : ℝ))
    have hCenn : Cenn ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hδn.le) hΩfin)
    refine ⟨Cenn.toReal + 1, by positivity, fun u ↦ ?_⟩
    have hbound : eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        Cenn * ‖W1p.gradient (u : W1p volume Ω 2)‖ₑ := by
      simpa only [ENNReal.coe_ofNat] using
        W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (p := 2) (q := 6)
          hΩfin (by norm_num) (by norm_num) hδn
          ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)
    refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      (lt_of_le_of_lt hbound (ENNReal.mul_lt_top hCenn.lt_top eNorm_lt_top)), ?_⟩
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hCenn eNorm_ne_top) hbound
    rw [ENNReal.toReal_mul, toReal_eNorm] at hreal
    exact hreal.trans (by nlinarith [norm_nonneg (W1p.gradient (u : W1p volume Ω 2))])
  · have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [finrank_euclideanSpace_fin, show d = 3 by omega]; norm_cast
      rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        show (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ =
          ((2 : ℝ≥0∞)⁻¹ + 1) * (3 : ℝ≥0∞)⁻¹ by rw [add_mul, one_mul],
        show (2 : ℝ≥0∞)⁻¹ + 1 = 3 * (2 : ℝ≥0∞)⁻¹ by
          rw [← ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
        mul_comm (3 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    let C0 : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (2 : ℝ≥0∞).toReal
    refine ⟨(C0 : ℝ) + 1, by positivity, fun u ↦
      ⟨W1p0.memLp_value (pstar := 6) (by norm_num) hexp u, ?_⟩⟩
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
      (W1p.eLpNorm_value_le_mul_enorm_gradient (pstar := 6) (by norm_num) hexp
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property))
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal
    exact hreal.trans (by nlinarith [norm_nonneg (W1p.gradient (u : W1p volume Ω 2))])

/-- **Scalar `L³` Gagliardo--Nirenberg interpolation (`1 ≤ d ≤ 3`)**: interpolating `L³` between
`L²` and `L⁶` yields `C₃ > 0` with `‖u‖_{L³(Ω)} ≤ C₃ √‖u‖_{L²(Ω)} √‖∇u‖_{L²(Ω)}`. -/
theorem exists_w1p0_L3_interp (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C3 > 0, ∀ u : W1p0 volume Ω 2,
      MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C3 * Real.sqrt ‖W1p.value (u : W1p volume Ω 2)‖ *
          Real.sqrt ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  obtain ⟨C6, hC6, hL6⟩ := exists_w1p0_L6_bound (Ω := Ω) hd1 hd3 hb
  refine ⟨Real.sqrt C6, Real.sqrt_pos.mpr hC6, fun u ↦ ?_⟩
  obtain ⟨hmem6, hnorm6⟩ := hL6 u
  have hmem2 : MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := Lp.memLp _
  refine ⟨hmem2.of_le_of_le hmem6 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hinterp := eLpNorm_three_le_sqrt_two_mul_sqrt_six hmem2 hmem6
  rw [← Lp.norm_def] at hinterp; exact hinterp.trans (interp_sqrt_bound hC6.le hnorm6)

/-- **Scalar `W^{1,2}_0(Ω) ↪ L³(Ω)` gradient bound (`1 ≤ d ≤ 3`)**: combining `L³` interpolation
with the Dirichlet Poincaré inequality yields `C > 0` such that `‖u‖_{L³(Ω)} ≤ C ‖∇u‖_{L²(Ω)}`. -/
theorem w1p0_L3_bound (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : W1p0 volume Ω 2,
      MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  obtain ⟨C3, hC3, hL3⟩ := exists_w1p0_L3_interp (Ω := Ω) hd1 hd3 hb
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have h2R : 0 < 2 * max R₀ 1 :=
    mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1))
  refine ⟨C3 * Real.sqrt (2 * max R₀ 1), mul_pos hC3 (Real.sqrt_pos.mpr h2R), fun u ↦ ?_⟩
  exact ⟨(hL3 u).1, interp_poincare_bound hC3.le h2R.le (norm_nonneg _) (hL3 u).2
    (poincare_w1p0_of_subset_ball (by omega) (hR₀.trans (Metric.ball_subset_ball
      (le_max_left R₀ 1))) u)⟩

/-- Pointwise vector-valued representative `x ↦ (u_0(x), ..., u_{d-1}(x)) ∈ ℝ^d` of `v`. -/
def velocityValFun (v : SobolevH10Vec Ω) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun i ↦ W1p.value (v i : W1p volume Ω 2) x)

theorem velocityValFun_def (v : SobolevH10Vec Ω) :
    velocityValFun v = fun x ↦ WithLp.toLp 2 (fun i ↦ W1p.value (v i : W1p volume Ω 2) x) := by rfl

@[simp, grind =]
theorem velocityValFun_apply (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    velocityValFun v x i = W1p.value (v i : W1p volume Ω 2) x := by rfl

private theorem velocityValFun_eq_sum (v : SobolevH10Vec Ω) :
    velocityValFun v =
      ∑ i : Fin d, fun x ↦ W1p.value (v i : W1p volume Ω 2) x •
        EuclideanSpace.single i (1 : ℝ) := by
  funext x; rw [Finset.sum_apply]; refine PiLp.ext fun j ↦ ?_
  rw [velocityValFun_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm (i : Fin d) :
      (W1p.value (v i : W1p volume Ω 2) x • EuclideanSpace.single i (1 : ℝ)) j =
        if j = i then W1p.value (v i : W1p volume Ω 2) x else 0 := by
    rw [PiLp.smul_apply, smul_eq_mul,
      show (EuclideanSpace.single i (1 : ℝ)).ofLp j =
        Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j from rfl, Pi.single_apply]
    split_ifs <;> simp
  simp_rw [hterm]; simp [Finset.sum_ite_eq Finset.univ j]

private theorem eLpNorm_velocityValFun_le_sum {p : ℝ≥0∞} (hp : 1 ≤ p) (v : SobolevH10Vec Ω) :
    eLpNorm (velocityValFun v) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ∑ i : Fin d, eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [velocityValFun_eq_sum]
  refine (eLpNorm_sum_le hp).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine eLpNorm_congr_norm_ae
    ((Lp.aestronglyMeasurable (W1p.value (v i : W1p volume Ω 2))).smul_const _)
    (Lp.aestronglyMeasurable _) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, norm_euclideanSpace_single_one, mul_one]

theorem aestronglyMeasurable_velocityValFun (v : SobolevH10Vec Ω) :
    AEStronglyMeasurable (velocityValFun v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [velocityValFun_eq_sum]
  exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ (Lp.aestronglyMeasurable _).smul_const _

theorem velocityValFun_zero_ae :
    velocityValFun (0 : SobolevH10Vec Ω) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    with x hx; ext i; rw [velocityValFun_apply]
  change (W1p.value (0 : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) x = (0 : ℝ)
  rw [map_zero, hx, Pi.zero_apply]

theorem velocityValFun_add_ae (u v : SobolevH10Vec Ω) :
    velocityValFun (u + v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      velocityValFun u + velocityValFun v := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦
    Lp.coeFn_add (W1p.value (u i : W1p volume Ω 2)) (W1p.value (v i : W1p volume Ω 2))] with x hx
  ext i; have hval : W1p.value ((u + v) i : W1p volume Ω 2) =
      W1p.value (u i : W1p volume Ω 2) + W1p.value (v i : W1p volume Ω 2) := by
    simp only [PiLp.add_apply, Submodule.coe_add, map_add]
  rw [velocityValFun_apply, hval]
  simpa only [Pi.add_apply, PiLp.add_apply, velocityValFun_apply] using hx i

theorem velocityValFun_smul_ae (c : ℝ) (v : SobolevH10Vec Ω) :
    velocityValFun (c • v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      c • velocityValFun v := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦
    Lp.coeFn_smul c (W1p.value (v i : W1p volume Ω 2))] with x hx
  ext i; have hval : W1p.value ((c • v) i : W1p volume Ω 2) =
      c • W1p.value (v i : W1p volume Ω 2) := by
    simp only [PiLp.smul_apply, Submodule.coe_smul, map_smul]
  rw [velocityValFun_apply, hval]
  simpa only [Pi.smul_apply, PiLp.smul_apply, velocityValFun_apply] using hx i

theorem velocityValFun_neg_ae (v : SobolevH10Vec Ω) :
    velocityValFun (-v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      -velocityValFun v :=
  (velocityValFun_smul_ae (-1 : ℝ) v).mono fun _ hx ↦ by
    simpa only [neg_one_smul, Pi.neg_apply] using hx

theorem velocityValFun_sub_ae (u v : SobolevH10Vec Ω) :
    velocityValFun (u - v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      velocityValFun u - velocityValFun v := by
  rw [sub_eq_add_neg]; filter_upwards [velocityValFun_add_ae u (-v), velocityValFun_neg_ae v]
    with _ h1 h2; simp [h1, h2, sub_eq_add_neg]

private theorem memLp_velocityValFun_of_components {p : ℝ≥0∞} (hp : 1 ≤ p) {v : SobolevH10Vec Ω}
    (hv : ∀ i : Fin d, MemLp (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (velocityValFun v) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 <|
    lt_of_le_of_lt (eLpNorm_velocityValFun_le_sum hp v)
      (ENNReal.sum_lt_top.mpr fun i _ ↦ (hv i).eLpNorm_lt_top)

theorem memLp_two_velocityValFun (v : SobolevH10Vec Ω) :
    MemLp (velocityValFun v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  memLp_velocityValFun_of_components one_le_two fun i ↦ Lp.memLp (W1p.value (v i : W1p volume Ω 2))

/-- The `L²` norm of `velocityValFun v` coincides with `formNorm (velocityL2Form Ω) v`. -/
theorem eLpNorm_two_velocityValFun_toReal (v : SobolevH10Vec Ω) :
    (eLpNorm (velocityValFun v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal =
      formNorm (velocityL2Form Ω) v := by
  rw [formNorm_velocityL2Form_eq]
  have hsq : (eLpNorm (velocityValFun v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ^ 2 =
      ‖sobolevH10VecValueL v‖ ^ 2 := by
    have hv := memLp_two_velocityValFun v
    have htoLp := Lp.integral_norm_sq_eq_norm_sq (hv.toLp (velocityValFun v))
    rw [Lp.norm_toLp] at htoLp; rw [← htoLp,
      integral_congr_ae (hv.coeFn_toLp.mono fun _ hx ↦ congrArg (fun y ↦ ‖y‖ ^ 2) hx),
      norm_sobolevH10VecValueL_sq_eq]
    simp_rw [show ∀ x, ‖velocityValFun v x‖ ^ 2 =
      ∑ i : Fin d, (W1p.value (v i : W1p volume Ω 2) x) ^ 2 from fun x ↦
      (EuclideanSpace.norm_sq_eq _).trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [velocityValFun_apply, Real.norm_eq_abs, sq_abs])]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((Lp.memLp (W1p.value (v i : W1p volume Ω 2))).norm.integrable_sq).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])]
    exact Finset.sum_congr rfl fun i _ ↦ W1p.integral_value_sq_eq_norm_value_sq _
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge ENNReal.toReal_nonneg)

private theorem eLpNorm_velocityValFun_zero_toReal (p : ℝ≥0∞) :
    (eLpNorm (velocityValFun (0 : SobolevH10Vec Ω)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal = 0 := by
  rw [eLpNorm_congr_ae velocityValFun_zero_ae, eLpNorm_zero, ENNReal.toReal_zero]

private theorem eLpNorm_velocityValFun_smul_toReal (p : ℝ≥0∞) (c : ℝ) (v : SobolevH10Vec Ω) :
    (eLpNorm (velocityValFun (c • v)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal =
      |c| * (eLpNorm (velocityValFun v) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  rw [eLpNorm_congr_ae (velocityValFun_smul_ae c v), eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_eq_abs]

private theorem eLpNorm_velocityValFun_add_le_toReal {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : SobolevH10Vec Ω}
    (hu : MemLp (velocityValFun u) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : MemLp (velocityValFun v) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (eLpNorm (velocityValFun (u + v)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (eLpNorm (velocityValFun u) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal +
      (eLpNorm (velocityValFun v) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  rw [eLpNorm_congr_ae (velocityValFun_add_ae u v),
    ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

/-- The `L³(Ω; ℝ^d)` norm functional on `H¹₀(Ω; ℝ^d)`. -/
def velocityL3Norm (v : SobolevH10Vec Ω) : ℝ :=
  (eLpNorm (velocityValFun v) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal

theorem velocityL3Norm_def (v : SobolevH10Vec Ω) :
    velocityL3Norm v = (eLpNorm (velocityValFun v) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by rfl

theorem velocityL3Norm_nonneg (v : SobolevH10Vec Ω) : 0 ≤ velocityL3Norm v := ENNReal.toReal_nonneg

@[simp, grind =]
theorem velocityL3Norm_zero : velocityL3Norm (0 : SobolevH10Vec Ω) = 0 :=
  eLpNorm_velocityValFun_zero_toReal 3

theorem velocityL3Norm_smul (c : ℝ) (v : SobolevH10Vec Ω) :
    velocityL3Norm (c • v) = |c| * velocityL3Norm v := eLpNorm_velocityValFun_smul_toReal 3 c v

@[simp, grind =]
theorem velocityL3Norm_neg (v : SobolevH10Vec Ω) : velocityL3Norm (-v) = velocityL3Norm v := by
  simpa using velocityL3Norm_smul (-1 : ℝ) v

/-- Triangle inequality for `velocityL3Norm` on `L³`-integrable velocity fields. -/
theorem velocityL3Norm_add_le {u v : SobolevH10Vec Ω}
    (hu : MemLp (velocityValFun u) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : MemLp (velocityValFun v) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    velocityL3Norm (u + v) ≤ velocityL3Norm u + velocityL3Norm v :=
  eLpNorm_velocityValFun_add_le_toReal (by norm_num) hu hv

/-- The `L⁶(Ω; ℝ^d)` norm functional on `H¹₀(Ω; ℝ^d)`. -/
def velocityL6Norm (v : SobolevH10Vec Ω) : ℝ :=
  (eLpNorm (velocityValFun v) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal

theorem velocityL6Norm_def (v : SobolevH10Vec Ω) :
    velocityL6Norm v = (eLpNorm (velocityValFun v) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by rfl

theorem velocityL6Norm_nonneg (v : SobolevH10Vec Ω) : 0 ≤ velocityL6Norm v := ENNReal.toReal_nonneg

@[simp, grind =]
theorem velocityL6Norm_zero : velocityL6Norm (0 : SobolevH10Vec Ω) = 0 :=
  eLpNorm_velocityValFun_zero_toReal 6

theorem velocityL6Norm_smul (c : ℝ) (v : SobolevH10Vec Ω) :
    velocityL6Norm (c • v) = |c| * velocityL6Norm v := eLpNorm_velocityValFun_smul_toReal 6 c v

@[simp, grind =]
theorem velocityL6Norm_neg (v : SobolevH10Vec Ω) : velocityL6Norm (-v) = velocityL6Norm v := by
  simpa using velocityL6Norm_smul (-1 : ℝ) v

/-- Triangle inequality for `velocityL6Norm` on `L⁶`-integrable velocity fields. -/
theorem velocityL6Norm_add_le {u v : SobolevH10Vec Ω}
    (hu : MemLp (velocityValFun u) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hv : MemLp (velocityValFun v) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    velocityL6Norm (u + v) ≤ velocityL6Norm u + velocityL6Norm v :=
  eLpNorm_velocityValFun_add_le_toReal (by norm_num) hu hv

theorem component_memLp_six (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : SobolevH10Vec Ω) (i : Fin d) :
    MemLp (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (exists_w1p0_L6_bound (Ω := Ω) hd1 hd3 hb).choose_spec.2 (v i) |>.1

theorem component_memLp_three (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : SobolevH10Vec Ω) (i : Fin d) :
    MemLp (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (exists_w1p0_L3_interp (Ω := Ω) hd1 hd3 hb).choose_spec.2 (v i) |>.1

theorem memLp_six_velocityValFun (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : SobolevH10Vec Ω) :
    MemLp (velocityValFun v) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  memLp_velocityValFun_of_components (by norm_num) fun i ↦ component_memLp_six hd1 hd3 hb v i

theorem memLp_three_velocityValFun (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : SobolevH10Vec Ω) :
    MemLp (velocityValFun v) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_two_velocityValFun v).of_le_of_le (memLp_six_velocityValFun hd1 hd3 hb v)
    (by norm_num) (by norm_num) (by norm_num)

theorem eLpNorm_component_le_eLpNorm_velocityValFun (q : ℝ≥0∞) (v : SobolevH10Vec Ω) (i : Fin d) :
    eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) q
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      eLpNorm (velocityValFun v) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  eLpNorm_mono (Lp.aestronglyMeasurable _) fun x ↦ by
    simpa only [velocityValFun_apply] using PiLp.norm_apply_le (velocityValFun v x) i

theorem eLpNorm_component_three_le_velocityL3Norm {v : SobolevH10Vec Ω}
    (hv : MemLp (velocityValFun v) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (i : Fin d) :
    (eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ velocityL3Norm v :=
  ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_component_le_eLpNorm_velocityValFun 3 v i)

theorem eLpNorm_component_six_le_velocityL6Norm {v : SobolevH10Vec Ω}
    (hv : MemLp (velocityValFun v) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (i : Fin d) :
    (eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ velocityL6Norm v :=
  ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_component_le_eLpNorm_velocityValFun 6 v i)

/-- **Vector `H¹₀(Ω; ℝ^d) ↪ L⁶(Ω; ℝ^d)` embedding (`1 ≤ d ≤ 3`)**: on any bounded open set
`Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3`, `velocityL6Norm v ≤ C₆ * formNorm (velocityGradForm Ω) v`. -/
theorem exists_velocityL6Norm_le_grad (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C6 > 0, ∀ v : SobolevH10Vec Ω,
      velocityL6Norm v ≤ C6 * formNorm (velocityGradForm Ω) v := by
  obtain ⟨c6, hc6, hL6⟩ := exists_w1p0_L6_bound (Ω := Ω) hd1 hd3 hb
  refine ⟨(d : ℝ) * c6, mul_pos (by exact_mod_cast (by omega : 0 < d)) hc6, fun v ↦ ?_⟩
  rw [velocityL6Norm_def, formNorm_velocityGradForm_eq]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ∞ :=
    fun i _ ↦ (hL6 (v i)).1.eLpNorm_ne_top
  have hreal : (eLpNorm (velocityValFun v) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      ∑ i : Fin d, (eLpNorm (W1p.value (v i : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
    rw [← ENNReal.toReal_sum hne]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne)
      (eLpNorm_velocityValFun_le_sum (by norm_num) v)
  have hcomp_grad (i : Fin d) : ‖W1p.gradient (v i : W1p volume Ω 2)‖ ≤ ‖sobolevH10VecGradL v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [norm_sobolevH10VecGradL_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖W1p.gradient (v j : W1p volume Ω 2)‖)
      (Finset.mem_univ i)
  calc _ ≤ ∑ i : Fin d, c6 * ‖W1p.gradient (v i : W1p volume Ω 2)‖ :=
        hreal.trans (Finset.sum_le_sum fun i _ ↦ (hL6 (v i)).2)
    _ ≤ ∑ _i : Fin d, c6 * ‖sobolevH10VecGradL v‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcomp_grad i) hc6.le
    _ = (d : ℝ) * c6 * ‖sobolevH10VecGradL v‖ := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]

/-- **Vector `L²`--`L⁶` log-convexity inequality in `L³`**: for every `v ∈ H¹₀(Ω; ℝ^d)` whose
representative lies in `L⁶(Ω; ℝ^d)`,
`velocityL3Norm v ≤ √(formNorm (velocityL2Form Ω) v) * √(velocityL6Norm v)`. -/
theorem velocityL3Norm_le_sqrt_mul_sqrt {v : SobolevH10Vec Ω}
    (hv6 : MemLp (velocityValFun v) 6 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    velocityL3Norm v ≤
      Real.sqrt (formNorm (velocityL2Form Ω) v) * Real.sqrt (velocityL6Norm v) := by
  have hinterp := eLpNorm_three_le_sqrt_two_mul_sqrt_six (memLp_two_velocityValFun v) hv6
  rwa [eLpNorm_two_velocityValFun_toReal, ← velocityL3Norm_def, ← velocityL6Norm_def] at hinterp

/-- **Vector `L³` Gagliardo--Nirenberg interpolation (`1 ≤ d ≤ 3`)**: on any bounded open set
`Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3`,
`velocityL3Norm v ≤ C₃ * √(formNorm (velocityL2Form Ω) v) * √(formNorm (velocityGradForm Ω) v)`. -/
theorem exists_velocityL3Norm_le_interp (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C3 > 0, ∀ v : SobolevH10Vec Ω,
      velocityL3Norm v ≤
        C3 * Real.sqrt (formNorm (velocityL2Form Ω) v) *
          Real.sqrt (formNorm (velocityGradForm Ω) v) := by
  obtain ⟨C6, hC6, hL6⟩ := exists_velocityL6Norm_le_grad (Ω := Ω) hd1 hd3 hb
  refine ⟨Real.sqrt C6, Real.sqrt_pos.mpr hC6, fun v ↦ ?_⟩
  exact (velocityL3Norm_le_sqrt_mul_sqrt (memLp_six_velocityValFun hd1 hd3 hb v)).trans
    (interp_sqrt_bound hC6.le (hL6 v))

/-- **Vector `H¹₀(Ω; ℝ^d) ↪ L³(Ω; ℝ^d)` gradient bound (`1 ≤ d ≤ 3`)**: on any bounded open set
`Ω ⊆ ℝ^d` with `1 ≤ d ≤ 3`, `velocityL3Norm v ≤ C * formNorm (velocityGradForm Ω) v`. -/
theorem exists_velocityL3Norm_le_grad (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ v : SobolevH10Vec Ω,
      velocityL3Norm v ≤ C * formNorm (velocityGradForm Ω) v := by
  obtain ⟨C3, hC3, hinterp⟩ := exists_velocityL3Norm_le_interp (Ω := Ω) hd1 hd3 hb
  obtain ⟨Cp, hCp, hpoin⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  exact ⟨C3 * Real.sqrt Cp, mul_pos hC3 (Real.sqrt_pos.mpr hCp), fun v ↦
    interp_poincare_bound hC3.le hCp.le (formNorm_nonneg _ _) (hinterp v) (hpoin v)⟩

end SobolevEmbeddings

end TauCeti.PDE
