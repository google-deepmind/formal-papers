module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.NumericalAnalysis.BoundaryElement.GreenThirdIdentity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import PaperLib.Analysis.PDE.Green.FluxDivergence
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Planar Modified Helmholtz Fundamental Solution and Layer Kernels

This module develops the planar modified Helmholtz fundamental solution
$G(z) = (2\pi)^{-1} K_0(|z|)$ solving $\Delta G - G = -\delta_0$ on $\mathbb{C}$ (under standard
Lean axioms), its Fréchet derivatives and classical PDE $\Delta G = G$ away from the origin, its
Euclidean single- and double-layer boundary-element kernels and boundary Green flux, local
integrability of $G$ and $\mathrm{D}G$, and the distributional fundamental-solution identity
$\int_{\mathbb{C}} (\Delta\varphi - \varphi)(z)\,G(z - a)\,\mathrm{d}z = -\varphi(a)$ for all
$C^2$ compactly supported test functions $\varphi$.

## Main declarations

* **Planar modified Helmholtz fundamental solution**:
  `BoundaryElement.planarModifiedHelmholtzKernel`,
  `BoundaryElement.planarModifiedHelmholtzKernel_def`,
  `BoundaryElement.planarModifiedHelmholtzKernel_apply`,
  `BoundaryElement.planarModifiedHelmholtzKernel_zero`,
  `BoundaryElement.planarModifiedHelmholtzKernel_neg`,
  `BoundaryElement.planarModifiedHelmholtzKernel_sub_comm`,
  `BoundaryElement.planarModifiedHelmholtzKernel_pos`,
  `BoundaryElement.planarModifiedHelmholtzKernel_nonneg`,
  `BoundaryElement.contDiffAt_planarModifiedHelmholtzKernel`,
  `BoundaryElement.contDiffAt_planarModifiedHelmholtzKernel_sub`,
  `BoundaryElement.hasFDerivAt_planarModifiedHelmholtzKernel`,
  `BoundaryElement.not_differentiableAt_planarModifiedHelmholtzKernel_zero`,
  `BoundaryElement.fderiv_planarModifiedHelmholtzKernel`,
  `BoundaryElement.fderiv_planarModifiedHelmholtzKernel_apply`,
  `BoundaryElement.norm_fderiv_planarModifiedHelmholtzKernel`,
  `BoundaryElement.hasFDerivAt_planarModifiedHelmholtzKernel_sub`,
  `BoundaryElement.fderiv_planarModifiedHelmholtzKernel_sub`,
  `BoundaryElement.fderiv_planarModifiedHelmholtzKernel_sub_apply`,
  `BoundaryElement.laplacian_planarModifiedHelmholtzKernel`,
  `BoundaryElement.laplacian_planarModifiedHelmholtzKernel_sub`.
* **Euclidean layer kernels and boundary Green flux**:
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel`,
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel_def`,
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel_apply`,
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel_comm`,
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel_self`,
  `BoundaryElement.modifiedHelmholtzSingleLayerKernel_eq_planar`,
  `BoundaryElement.modifiedHelmholtzDoubleLayerKernel`,
  `BoundaryElement.modifiedHelmholtzDoubleLayerKernel_def`,
  `BoundaryElement.modifiedHelmholtzDoubleLayerKernel_apply`,
  `BoundaryElement.modifiedHelmholtzDoubleLayerKernel_self`,
  `BoundaryElement.modifiedHelmholtzDoubleLayerKernel_eq_fderiv_planar`,
  `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux`,
  `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux_def`,
  `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux_apply`,
  `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux_eq_fderiv_neg_I_mul`,
  `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux_toComplex_eq`.
* **Local integrability and distributional fundamental solution $\Delta G - G = -\delta$**:
  `BoundaryElement.locallyIntegrable_planarModifiedHelmholtzKernel`,
  `BoundaryElement.locallyIntegrable_fderiv_planarModifiedHelmholtzKernel`,
  `BoundaryElement.integrable_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub`,
  `BoundaryElement.integral_laplacian_sub_mul_planarModifiedHelmholtzKernel`,
  `BoundaryElement.integral_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub`.

## References

* Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, Shuwang Li, *Nonlinear simulation of
  vascular tumor growth with chemotaxis and the control of necrosis*, arXiv:2107.11701 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace BoundaryElement

/-! ### Section 1: Planar Modified Helmholtz Fundamental Solution -/

section PlanarModifiedHelmholtz

/-- The planar modified Helmholtz fundamental solution $G(z) = (2\pi)^{-1} K_0(\|z\|)$ for the
operator $\Delta - I$ on $\mathbb{C}$ (satisfying $\Delta G - G = -\delta_0$). At $z = 0$, the
defining Macdonald integral diverges so Lean's Bochner convention gives $K_0(0) = 0$ and hence
$G(0) = 0$. -/
noncomputable def planarModifiedHelmholtzKernel (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.besselK 0 ‖z‖

/-- Definitional expansion of `BoundaryElement.planarModifiedHelmholtzKernel`. -/
theorem planarModifiedHelmholtzKernel_def (z : ℂ) :
    planarModifiedHelmholtzKernel z = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖z‖ := by rfl

@[simp, grind =]
theorem planarModifiedHelmholtzKernel_apply (z : ℂ) :
    planarModifiedHelmholtzKernel z = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖z‖ := by rfl

private lemma besselK_zero_right (ν : ℝ) : Real.besselK ν 0 = 0 := by
  rw [Real.besselK_def]
  exact integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν le_rfl)

/-- At the origin, `planarModifiedHelmholtzKernel 0 = 0`. -/
theorem planarModifiedHelmholtzKernel_zero : planarModifiedHelmholtzKernel 0 = 0 := by
  rw [planarModifiedHelmholtzKernel_def, norm_zero, besselK_zero_right, mul_zero]

/-- Evenness of `planarModifiedHelmholtzKernel`: $G(-z) = G(z)$. -/
theorem planarModifiedHelmholtzKernel_neg (z : ℂ) :
    planarModifiedHelmholtzKernel (-z) = planarModifiedHelmholtzKernel z := by
  rw [planarModifiedHelmholtzKernel_def, planarModifiedHelmholtzKernel_def, norm_neg]

/-- Spatial symmetry of `planarModifiedHelmholtzKernel`: $G(z - w) = G(w - z)$. -/
theorem planarModifiedHelmholtzKernel_sub_comm (z w : ℂ) :
    planarModifiedHelmholtzKernel (z - w) = planarModifiedHelmholtzKernel (w - z) := by
  rw [← neg_sub w z, planarModifiedHelmholtzKernel_neg]

/-- Strict positivity of `planarModifiedHelmholtzKernel` away from the origin. -/
theorem planarModifiedHelmholtzKernel_pos {z : ℂ} (hz : z ≠ 0) :
    0 < planarModifiedHelmholtzKernel z := by
  rw [planarModifiedHelmholtzKernel_def]
  exact mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.besselK_pos 0 (norm_pos_iff.mpr hz))

/-- Nonnegativity of `planarModifiedHelmholtzKernel` everywhere on $\mathbb{C}$. -/
theorem planarModifiedHelmholtzKernel_nonneg (z : ℂ) :
    0 ≤ planarModifiedHelmholtzKernel z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [planarModifiedHelmholtzKernel_zero]
  · exact (planarModifiedHelmholtzKernel_pos hz).le

/-- Away from its pole, `planarModifiedHelmholtzKernel` is $C^n$ for every
$n \in \mathbb{N}_\infty$. -/
theorem contDiffAt_planarModifiedHelmholtzKernel {n : ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n planarModifiedHelmholtzKernel z := by
  have hK : ContDiffAt ℝ n (Real.besselK 0) ‖z‖ :=
    ((Real.contDiffOn_besselK_Ioi 0).contDiffAt
      (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hz))).of_le (by simp)
  have hnorm : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w‖) z := contDiffAt_id.norm ℝ hz
  have hfun : planarModifiedHelmholtzKernel =
      fun w : ℂ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 ‖w‖ :=
    funext planarModifiedHelmholtzKernel_def
  rw [hfun]
  exact contDiffAt_const.mul (hK.comp z hnorm)

/-- Away from its pole `a`, the translated kernel `w ↦ planarModifiedHelmholtzKernel (w - a)` is
$C^n$ for every $n \in \mathbb{N}_\infty$. -/
theorem contDiffAt_planarModifiedHelmholtzKernel_sub {n : ℕ∞} {z a : ℂ} (hza : z ≠ a) :
    ContDiffAt ℝ n (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) z :=
  ContDiffAt.comp (g := planarModifiedHelmholtzKernel) (f := fun w : ℂ ↦ w - a) z
    (contDiffAt_planarModifiedHelmholtzKernel (n := n) (sub_ne_zero.mpr hza))
    (contDiffAt_id.sub contDiffAt_const)

private lemma hasDerivAt_besselK_zero {r : ℝ} (hr : 0 < r) :
    HasDerivAt (Real.besselK 0) (-Real.besselK 1 r) r := by
  refine (Real.hasDerivAt_besselK 0 hr).congr_deriv ?_
  rw [zero_sub, zero_add, Real.besselK_neg_left]
  ring

private lemma hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id z).norm_sq
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hcomp := hsqrt.comp_hasFDerivAt z hsq
  have hfun : (Real.sqrt ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ := by
    funext w
    exact Real.sqrt_sq (norm_nonneg w)
  rw [hfun, Real.sqrt_sq (norm_nonneg z)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hz]

/-- Away from the origin, the Fréchet derivative of `planarModifiedHelmholtzKernel` is
`-(2π ‖z‖)⁻¹ K₁(‖z‖) ⟪z, ·⟫`. -/
theorem hasFDerivAt_planarModifiedHelmholtzKernel {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt planarModifiedHelmholtzKernel
      ((-(2 * Real.pi * ‖z‖)⁻¹ * Real.besselK 1 ‖z‖) • innerSL ℝ z) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcomp := ((hasDerivAt_besselK_zero hr).comp_hasFDerivAt z
    (hasFDerivAt_norm_complex hz)).const_mul (2 * Real.pi)⁻¹
  have hfun : (fun w : ℂ ↦ (2 * Real.pi)⁻¹ * (Real.besselK 0 ∘ fun u : ℂ ↦ ‖u‖) w) =
      planarModifiedHelmholtzKernel := funext fun w ↦ (planarModifiedHelmholtzKernel_def w).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [mul_inv]
  ring

private lemma tendsto_besselK_zero_nhdsGT_zero :
    Tendsto (Real.besselK 0) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set A : ℝ := max 1 (M * Real.exp 1)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcosh_pos : 0 < Real.cosh A := Real.cosh_pos A
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hcosh_pos)] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_le : r * Real.cosh A ≤ 1 := by
    have h1 : r * Real.cosh A ≤ (Real.cosh A)⁻¹ * Real.cosh A :=
      mul_le_mul_of_nonneg_right hr.2.le hcosh_pos.le
    rwa [inv_mul_cancel₀ hcosh_pos.ne'] at h1
  have hsub : Ioo 0 A ⊆ Ioi (0 : ℝ) := fun t ht ↦ ht.1
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * Real.cosh t) * Real.cosh (0 * t))
      (Ioi 0) := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hr_pos
  have hle1 : ∫ t in Ioo (0 : ℝ) A, Real.exp (-1) ≤
      ∫ t in Ioo (0 : ℝ) A, Real.exp (-r * Real.cosh t) * Real.cosh (0 * t) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_pos.mono_set hsub)
      measurableSet_Ioo fun t ht ↦ ?_
    simp only [zero_mul, Real.cosh_zero, mul_one]
    apply Real.exp_le_exp.mpr
    have hct : Real.cosh t ≤ Real.cosh A := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp t ≤ Real.exp A := Real.exp_le_exp.mpr ht.2.le
      have h2 : Real.exp (-A - t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1, hA_pos])
      have h3 : 0 ≤ (Real.exp A - Real.exp t) * (1 - Real.exp (-A - t)) :=
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have h4 : Real.exp A * Real.exp (-A - t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp t * Real.exp (-A - t) = Real.exp (-A) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    nlinarith
  have hle2 : ∫ t in Ioo (0 : ℝ) A, Real.exp (-r * Real.cosh t) * Real.cosh (0 * t) ≤
      Real.besselK 0 r := by
    rw [Real.besselK_def]
    exact setIntegral_mono_set hint_pos
      (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      (Eventually.of_forall hsub)
  have hconst : ∫ _ in Ioo (0 : ℝ) A, Real.exp (-1) = A * Real.exp (-1) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hA_pos.le, smul_eq_mul]
  have hM_le : M ≤ A * Real.exp (-1) := by
    have h1 : M * Real.exp 1 ≤ A := le_max_right _ _
    have h2 : (M * Real.exp 1) * Real.exp (-1) ≤ A * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact h2
  linarith

/-- The planar modified Helmholtz kernel is not differentiable at the origin because $K_0(r) \to
+\infty$ as $r \to 0^+$. -/
theorem not_differentiableAt_planarModifiedHelmholtzKernel_zero :
    ¬ DifferentiableAt ℝ planarModifiedHelmholtzKernel 0 := by
  intro h
  have hc : Tendsto planarModifiedHelmholtzKernel (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    rw [← planarModifiedHelmholtzKernel_zero]
    exact h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hK : Tendsto (fun z : ℂ ↦ Real.besselK 0 ‖z‖) (𝓝[≠] 0) atTop :=
    tendsto_besselK_zero_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hatTop : Tendsto planarModifiedHelmholtzKernel (𝓝[≠] (0 : ℂ)) atTop := by
    rw [funext planarModifiedHelmholtzKernel_def]
    exact Tendsto.const_mul_atTop (inv_pos.mpr Real.two_pi_pos) hK
  exact not_tendsto_nhds_of_tendsto_atTop hatTop _ hc

/-- The Fréchet derivative of `planarModifiedHelmholtzKernel` as a continuous linear functional,
valid unconditionally on all of $\mathbb{C}$ (at $z = 0$, both sides equal `0`). -/
theorem fderiv_planarModifiedHelmholtzKernel (z : ℂ) :
    fderiv ℝ planarModifiedHelmholtzKernel z =
      (-(2 * Real.pi * ‖z‖)⁻¹ * Real.besselK 1 ‖z‖) • innerSL ℝ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [fderiv_zero_of_not_differentiableAt
      not_differentiableAt_planarModifiedHelmholtzKernel_zero]
    simp
  · exact (hasFDerivAt_planarModifiedHelmholtzKernel hz).fderiv

/-- Directional Fréchet derivative evaluation of `planarModifiedHelmholtzKernel` (valid for all
$z, v \in \mathbb{C}$, with both sides vanishing at $z = 0$). -/
theorem fderiv_planarModifiedHelmholtzKernel_apply (z v : ℂ) :
    fderiv ℝ planarModifiedHelmholtzKernel z v =
      -(2 * Real.pi * ‖z‖)⁻¹ * Real.besselK 1 ‖z‖ * ⟪z, v⟫_ℝ := by
  rw [fderiv_planarModifiedHelmholtzKernel]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The operator norm of `fderiv ℝ planarModifiedHelmholtzKernel z` equals
$(2\pi)^{-1} K_1(\|z\|)$ for all $z \in \mathbb{C}$ (both sides vanish at $z = 0$). -/
theorem norm_fderiv_planarModifiedHelmholtzKernel (z : ℂ) :
    ‖fderiv ℝ planarModifiedHelmholtzKernel z‖ = (2 * Real.pi)⁻¹ * Real.besselK 1 ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [fderiv_planarModifiedHelmholtzKernel, norm_zero, besselK_zero_right, mul_zero,
      zero_smul, norm_zero, mul_zero]
  · rw [fderiv_planarModifiedHelmholtzKernel, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_inv, abs_of_pos (mul_pos Real.two_pi_pos (norm_pos_iff.mpr hz)),
      abs_of_pos (Real.besselK_pos 1 (norm_pos_iff.mpr hz))]
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [Real.two_pi_pos.ne', hnz]

/-- Away from its pole `a`, the translated modified Helmholtz kernel has Fréchet derivative
`-(2π ‖z - a‖)⁻¹ K₁(‖z - a‖) ⟪z - a, ·⟫`. -/
theorem hasFDerivAt_planarModifiedHelmholtzKernel_sub {z a : ℂ} (hza : z ≠ a) :
    HasFDerivAt (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a))
      ((-(2 * Real.pi * ‖z - a‖)⁻¹ * Real.besselK 1 ‖z - a‖) • innerSL ℝ (z - a)) z := by
  have hsub : HasFDerivAt (fun w : ℂ ↦ w - a) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const a
  have h := (hasFDerivAt_planarModifiedHelmholtzKernel (sub_ne_zero.mpr hza)).comp z hsub
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h

/-- Unconditional Fréchet derivative of the translated modified Helmholtz kernel. -/
theorem fderiv_planarModifiedHelmholtzKernel_sub (z a : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) z =
      (-(2 * Real.pi * ‖z - a‖)⁻¹ * Real.besselK 1 ‖z - a‖) • innerSL ℝ (z - a) := by
  have hfun : (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) =
      fun w : ℂ ↦ planarModifiedHelmholtzKernel (w + (-a)) := by
    funext w; rw [sub_eq_add_neg]
  rw [hfun, fderiv_comp_add_right, ← sub_eq_add_neg, fderiv_planarModifiedHelmholtzKernel]

/-- Directional Fréchet derivative evaluation of the translated modified Helmholtz kernel
(valid for all $z, a, v \in \mathbb{C}$). -/
theorem fderiv_planarModifiedHelmholtzKernel_sub_apply (z a v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) z v =
      -(2 * Real.pi * ‖z - a‖)⁻¹ * Real.besselK 1 ‖z - a‖ * ⟪z - a, v⟫_ℝ := by
  rw [fderiv_planarModifiedHelmholtzKernel_sub]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

private lemma laplacian_norm_complex {z : ℂ} (hz : z ≠ 0) :
    Δ (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ := by
  have hne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (‖z‖ ^ 2) := Real.contDiffAt_sqrt (n := 2) hne
  have hsq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z :=
    contDiff_norm_sq ℝ |>.contDiffAt
  have hcomp : (Real.sqrt ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ := by
    funext w; exact Real.sqrt_sq (norm_nonneg w)
  have hlap := ContDiffAt.laplacian_comp (F := Real.sqrt) (q := fun w : ℂ ↦ ‖w‖ ^ 2) hsqrt hsq
  rw [hcomp, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex] at hlap
  have hgrad_sq : ‖gradient (fun w : ℂ ↦ ‖w‖ ^ 2) z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    have hfd : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z = innerSL ℝ ((2 : ℝ) • z) := by
      have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
        simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
          (hasFDerivAt_id z).norm_sq
      rw [h1.fderiv]
      ext v
      simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat]
    have hg : gradient (fun w : ℂ ↦ ‖w‖ ^ 2) z = (2 : ℝ) • z := by
      apply (toDual ℝ ℂ).injective
      rw [gradient, hfd, LinearIsometryEquiv.apply_symm_apply]
      ext v
      simp [toDual_apply_apply]
    rw [hg, norm_smul, Real.norm_of_nonneg zero_le_two]
    ring
  have hd1 : deriv Real.sqrt (‖z‖ ^ 2) = (2 * ‖z‖)⁻¹ := by
    rw [(Real.hasDerivAt_sqrt hne).deriv, Real.sqrt_sq (norm_nonneg z), one_div]
  have hd2 : deriv (deriv Real.sqrt) (‖z‖ ^ 2) = -(4 * ‖z‖ ^ 3)⁻¹ := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (‖z‖ ^ 2)] fun t : ℝ ↦ (2 * √t)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (pow_pos hpos 2)] with t (ht : 0 < t)
      rw [(Real.hasDerivAt_sqrt ht.ne').deriv, one_div]
    rw [hev.deriv_eq]
    have h1 := (Real.hasDerivAt_sqrt hne).const_mul 2
    have h2 := h1.fun_inv (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (pow_pos hpos 2)))
    rw [h2.deriv, Real.sqrt_sq (norm_nonneg z)]
    field_simp [hpos.ne']
    ring
  rw [hlap, hgrad_sq, hd1, hd2]
  push_cast
  field_simp [hpos.ne']
  ring

private lemma norm_gradient_norm_complex {z : ℂ} (hz : z ≠ 0) :
    ‖gradient (fun w : ℂ ↦ ‖w‖) z‖ = 1 := by
  have hfd : fderiv ℝ (fun w : ℂ ↦ ‖w‖) z = innerSL ℝ (‖z‖⁻¹ • z) := by
    rw [(hasFDerivAt_norm_complex hz).fderiv]
    ext v
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
  have hg : gradient (fun w : ℂ ↦ ‖w‖) z = ‖z‖⁻¹ • z := by
    apply (toDual ℝ ℂ).injective
    rw [gradient, hfd, LinearIsometryEquiv.apply_symm_apply]
    ext v
    simp [toDual_apply_apply]
  rw [hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- **Modified Helmholtz PDE off the singularity**: for every $z \ne 0$,
$\Delta G(z) = G(z)$, where $G = \text{planarModifiedHelmholtzKernel}$. -/
theorem laplacian_planarModifiedHelmholtzKernel {z : ℂ} (hz : z ≠ 0) :
    Δ planarModifiedHelmholtzKernel z = planarModifiedHelmholtzKernel z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hF : ContDiffAt ℝ 2 (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 r) ‖z‖ :=
    contDiffAt_const.mul
      (((Real.contDiffOn_besselK_Ioi 0).contDiffAt (isOpen_Ioi.mem_nhds hr)).of_le (by simp))
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖) z := contDiffAt_id.norm ℝ hz
  have hfun : planarModifiedHelmholtzKernel =
      (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 r) ∘ (fun w : ℂ ↦ ‖w‖) :=
    funext planarModifiedHelmholtzKernel_def
  rw [hfun, hF.laplacian_comp hq, norm_gradient_norm_complex hz, one_pow, mul_one,
    laplacian_norm_complex hz]
  have hd1 : deriv (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 r) ‖z‖ =
      (2 * Real.pi)⁻¹ * deriv (Real.besselK 0) ‖z‖ := deriv_const_mul_field _
  have hd2 : deriv (deriv fun r : ℝ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 r) ‖z‖ =
      (2 * Real.pi)⁻¹ * deriv (deriv (Real.besselK 0)) ‖z‖ := by
    have hev : (deriv fun r : ℝ ↦ (2 * Real.pi)⁻¹ * Real.besselK 0 r) =
        fun r : ℝ ↦ (2 * Real.pi)⁻¹ * deriv (Real.besselK 0) r :=
      funext fun r ↦ deriv_const_mul_field _
    rw [hev, deriv_const_mul_field]
  have hode := Real.sq_mul_deriv_deriv_besselK_sub 0 hr
  rw [hd1, hd2, Function.comp_apply]
  have hode' : deriv (deriv (Real.besselK 0)) ‖z‖ + deriv (Real.besselK 0) ‖z‖ * ‖z‖⁻¹ =
      Real.besselK 0 ‖z‖ := by
    have hode0 : ‖z‖ ^ 2 * deriv (deriv (Real.besselK 0)) ‖z‖ +
        ‖z‖ * deriv (Real.besselK 0) ‖z‖ = ‖z‖ ^ 2 * Real.besselK 0 ‖z‖ := by
      simpa [sub_eq_zero] using hode
    field_simp [hr.ne']
    apply mul_left_cancel₀ hr.ne'
    linarith
  calc (2 * Real.pi)⁻¹ * deriv (deriv (Real.besselK 0)) ‖z‖ +
        (2 * Real.pi)⁻¹ * deriv (Real.besselK 0) ‖z‖ * ‖z‖⁻¹
      = (2 * Real.pi)⁻¹ *
          (deriv (deriv (Real.besselK 0)) ‖z‖ + deriv (Real.besselK 0) ‖z‖ * ‖z‖⁻¹) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖z‖ := by rw [hode']

/-- The translated modified Helmholtz kernel solves $\Delta_z G(z - a) = G(z - a)$ for
$z \ne a$. -/
theorem laplacian_planarModifiedHelmholtzKernel_sub {z a : ℂ} (hza : z ≠ a) :
    Δ (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) z =
      planarModifiedHelmholtzKernel (z - a) := by
  have hfun : (fun w : ℂ ↦ planarModifiedHelmholtzKernel (w - a)) =
      fun w : ℂ ↦ planarModifiedHelmholtzKernel (w + (-a)) := by
    funext w; rw [sub_eq_add_neg]
  rw [hfun, TauCeti.laplacian_comp_add_right]
  dsimp only
  rw [← sub_eq_add_neg]
  exact laplacian_planarModifiedHelmholtzKernel (sub_ne_zero.mpr hza)

end PlanarModifiedHelmholtz

/-! ### Section 2: Euclidean Modified Helmholtz Layer Kernels and Boundary Green Flux -/

section EuclideanKernelsAndFlux

/-- The 2D modified Helmholtz single-layer kernel
$G_{\mathrm{MH}}(x, y) = (2\pi)^{-1} K_0(\|x - y\|)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def modifiedHelmholtzSingleLayerKernel
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.besselK 0 ‖x - y‖

/-- Definitional expansion of `BoundaryElement.modifiedHelmholtzSingleLayerKernel`. -/
theorem modifiedHelmholtzSingleLayerKernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzSingleLayerKernel x y = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖x - y‖ := by rfl

@[simp, grind =]
theorem modifiedHelmholtzSingleLayerKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzSingleLayerKernel x y = (2 * Real.pi)⁻¹ * Real.besselK 0 ‖x - y‖ := by rfl

/-- Symmetry of the modified Helmholtz single-layer kernel. -/
theorem modifiedHelmholtzSingleLayerKernel_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzSingleLayerKernel x y = modifiedHelmholtzSingleLayerKernel y x := by
  rw [modifiedHelmholtzSingleLayerKernel_def, modifiedHelmholtzSingleLayerKernel_def, norm_sub_rev]

/-- On the diagonal, `modifiedHelmholtzSingleLayerKernel x x = 0`. -/
theorem modifiedHelmholtzSingleLayerKernel_self (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzSingleLayerKernel x x = 0 := by
  rw [modifiedHelmholtzSingleLayerKernel_def, sub_self, norm_zero, besselK_zero_right, mul_zero]

/-- Bridge identifying `modifiedHelmholtzSingleLayerKernel` with
`planarModifiedHelmholtzKernel` under `BoundaryElement.toComplex`. -/
theorem modifiedHelmholtzSingleLayerKernel_eq_planar (x y : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzSingleLayerKernel x y =
      planarModifiedHelmholtzKernel (toComplex x - toComplex y) := by
  rw [modifiedHelmholtzSingleLayerKernel_def, planarModifiedHelmholtzKernel_def,
    norm_toComplex_sub]

/-- The 2D modified Helmholtz double-layer kernel
$K_{\mathrm{MH}}(x, y, \nu_y) = (2\pi)^{-1} K_1(\|x - y\|) \frac{\langle x - y, \nu_y \rangle}
{\|x - y\|}$ on `EuclideanSpace ℝ (Fin 2)`. On the diagonal $x = y$, both $K_1(0) = 0$ and
division by zero give $0$. -/
noncomputable def modifiedHelmholtzDoubleLayerKernel
    (x y νy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * (Real.besselK 1 ‖x - y‖ * (inner ℝ (x - y) νy / ‖x - y‖))

/-- Definitional expansion of `BoundaryElement.modifiedHelmholtzDoubleLayerKernel`. -/
theorem modifiedHelmholtzDoubleLayerKernel_def (x y νy : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzDoubleLayerKernel x y νy =
      (2 * Real.pi)⁻¹ * (Real.besselK 1 ‖x - y‖ * (inner ℝ (x - y) νy / ‖x - y‖)) := by rfl

@[simp, grind =]
theorem modifiedHelmholtzDoubleLayerKernel_apply (x y νy : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzDoubleLayerKernel x y νy =
      (2 * Real.pi)⁻¹ * (Real.besselK 1 ‖x - y‖ * (inner ℝ (x - y) νy / ‖x - y‖)) := by rfl

/-- On the diagonal, `modifiedHelmholtzDoubleLayerKernel x x νy = 0`. -/
theorem modifiedHelmholtzDoubleLayerKernel_self (x νy : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzDoubleLayerKernel x x νy = 0 := by
  simp

/-- Fréchet derivative bridge: the modified Helmholtz double-layer kernel equals the directional
Fréchet derivative of $w \mapsto G(x - w)$ at $y$ in the direction $\nu_y$ (unconditionally for
all $x, y, \nu_y \in \mathbb{R}^2$). -/
theorem modifiedHelmholtzDoubleLayerKernel_eq_fderiv_planar
    (x y νy : EuclideanSpace ℝ (Fin 2)) :
    modifiedHelmholtzDoubleLayerKernel x y νy =
      fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (toComplex x - w))
        (toComplex y) (toComplex νy) := by
  have hfun : (fun w ↦ planarModifiedHelmholtzKernel (toComplex x - w)) =
      fun w ↦ planarModifiedHelmholtzKernel (w - toComplex x) :=
    funext fun w ↦ planarModifiedHelmholtzKernel_sub_comm (toComplex x) w
  rw [hfun, fderiv_planarModifiedHelmholtzKernel_sub_apply, norm_sub_rev, norm_toComplex_sub,
    ← toComplex_sub, real_inner_toComplex, ← neg_sub x y, inner_neg_left,
    modifiedHelmholtzDoubleLayerKernel_def, mul_inv]
  ring

/-- The unnormalized boundary Green flux integrand for the planar modified Helmholtz kernel
`G = planarModifiedHelmholtzKernel`:
`(G(x - γ t) * ∇φ(γ t) - φ(γ t) * ∇_w[G(x - w)](γ t)) · ((deriv γ t).im, -(deriv γ t).re)`. -/
noncomputable def modifiedHelmholtzGreenBoundaryFlux
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) : ℝ :=
  (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
      φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) 1) *
    (deriv γ t).im -
  (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
      φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) Complex.I) *
    (deriv γ t).re

/-- Definitional expansion of `BoundaryElement.modifiedHelmholtzGreenBoundaryFlux`. -/
theorem modifiedHelmholtzGreenBoundaryFlux_def
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    modifiedHelmholtzGreenBoundaryFlux φ γ x t =
      (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := by rfl

@[simp, grind =]
theorem modifiedHelmholtzGreenBoundaryFlux_apply
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    modifiedHelmholtzGreenBoundaryFlux φ γ x t =
      (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (planarModifiedHelmholtzKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := by rfl

private lemma clm_apply_neg_I_mul_mh (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L (-Complex.I * w) = L 1 * w.im - L Complex.I * w.re := by
  have hw : -Complex.I * w = w.im • (1 : ℂ) - w.re • Complex.I := by apply Complex.ext <;> simp
  rw [hw, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Directional Fréchet-derivative form of `modifiedHelmholtzGreenBoundaryFlux` along the
clockwise-rotated tangent `-Complex.I * deriv γ t`. -/
theorem modifiedHelmholtzGreenBoundaryFlux_eq_fderiv_neg_I_mul
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    modifiedHelmholtzGreenBoundaryFlux φ γ x t =
      planarModifiedHelmholtzKernel (x - γ t) *
          fderiv ℝ φ (γ t) (-Complex.I * deriv γ t) -
        φ (γ t) *
          fderiv ℝ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t)
            (-Complex.I * deriv γ t) := by
  rw [modifiedHelmholtzGreenBoundaryFlux_def, clm_apply_neg_I_mul_mh, clm_apply_neg_I_mul_mh]
  ring

/-- Euclidean bridge expressing `modifiedHelmholtzGreenBoundaryFlux` under
`BoundaryElement.toComplex` in terms of `modifiedHelmholtzSingleLayerKernel`,
`modifiedHelmholtzDoubleLayerKernel`, `outerUnitNormalParam`, and `curveSpeed`. -/
theorem modifiedHelmholtzGreenBoundaryFlux_toComplex_eq
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ_E : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    modifiedHelmholtzGreenBoundaryFlux
        (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex ∘ γ_E) (toComplex x) t =
      (modifiedHelmholtzSingleLayerKernel x (γ_E t) *
          fderiv ℝ φ (γ_E t) (outerUnitNormalParam (deriv γ_E) t) -
        φ (γ_E t) *
          modifiedHelmholtzDoubleLayerKernel x (γ_E t) (outerUnitNormalParam (deriv γ_E) t)) *
        curveSpeed (deriv γ_E) t := by
  rw [modifiedHelmholtzGreenBoundaryFlux_eq_fderiv_neg_I_mul]
  have hrot : -Complex.I * deriv (toComplex ∘ γ_E) t =
      curveSpeed (deriv γ_E) t • toComplex (outerUnitNormalParam (deriv γ_E) t) := by
    rw [deriv_toComplex_comp, ← toComplex_clockwiseRot2D, ← curveSpeed_smul_outerUnitNormalParam,
      toComplex_smul]
  rw [hrot, Function.comp_apply, Function.comp_apply, symm_toComplex_apply,
    ← modifiedHelmholtzSingleLayerKernel_eq_planar, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_comp_toComplex_symm, ← modifiedHelmholtzDoubleLayerKernel_eq_fderiv_planar]
  ring

end EuclideanKernelsAndFlux

/-! ### Section 3: Local Integrability and Distributional Identity $\Delta G - G = -\delta$ -/

section DistributionalFundamentalSolution

private lemma aestronglyMeasurable_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {s : Set ℂ} (hcont : ContinuousOn f ({0}ᶜ : Set ℂ)) :
    AEStronglyMeasurable f (volume.restrict s) := by
  have haesm_all : AEStronglyMeasurable (({0}ᶜ : Set ℂ).indicator f) volume := by
    rw [aestronglyMeasurable_indicator_iff isOpen_compl_singleton.measurableSet]
    exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  refine haesm_all.restrict.congr ?_
  have hzero : volume ({0} : Set ℂ) = 0 := measure_singleton 0
  have hae : ∀ᵐ w : ℂ ∂volume, w ∈ ({0}ᶜ : Set ℂ) := by
    rw [ae_iff]; simp [hzero]
  filter_upwards [ae_restrict_of_ae hae] with w hw
  exact Set.indicator_of_mem hw _

private lemma integrableAtFilter_nhds_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hcont : ContinuousOn f ({0}ᶜ : Set ℂ)) {z : ℂ} (hz : z ≠ 0) :
    IntegrableAtFilter f (𝓝 z) volume := by
  have hr : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz)
  have hsub : Metric.closedBall z (‖z‖ / 2) ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw h0
    subst h0
    rw [Metric.mem_closedBall, dist_zero_left] at hw
    linarith [norm_pos_iff.mpr hz]
  exact ⟨Metric.closedBall z (‖z‖ / 2), Metric.closedBall_mem_nhds z hr,
    (hcont.mono hsub).integrableOn_compact (isCompact_closedBall z (‖z‖ / 2))⟩

/-- The planar modified Helmholtz kernel is locally integrable on $\mathbb{C}$. -/
theorem locallyIntegrable_planarModifiedHelmholtzKernel :
    LocallyIntegrable planarModifiedHelmholtzKernel := by
  have hcont : ContinuousOn planarModifiedHelmholtzKernel ({0}ᶜ : Set ℂ) :=
    fun w hw ↦ (contDiffAt_planarModifiedHelmholtzKernel
      (Set.mem_compl_singleton_iff.mp hw) (n := 0)).continuousAt.continuousWithinAt
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨Metric.ball 0 2, Metric.ball_mem_nhds 0 zero_lt_two, ?_⟩
    have hlog_int : IntegrableOn (fun w : ℂ ↦ |Real.log ‖w‖|) (Metric.ball 0 2) :=
      ((TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) 2)).mono_set Metric.ball_subset_closedBall).norm
    have hdom : IntegrableOn
        (fun w : ℂ ↦ (2 * Real.pi)⁻¹ * (|Real.log ‖w‖| + (Real.log 2 + Real.exp (-1))))
        (Metric.ball 0 2) :=
      (hlog_int.add (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul (2 * Real.pi)⁻¹
    refine hdom.mono' (aestronglyMeasurable_of_continuousOn_compl_zero hcont) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    rw [Real.norm_of_nonneg (planarModifiedHelmholtzKernel_nonneg w),
      planarModifiedHelmholtzKernel_def]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [norm_zero, besselK_zero_right, mul_zero]
      have hpos : 0 ≤ Real.log 2 + Real.exp (-1) :=
        add_nonneg (Real.log_nonneg (by norm_num)) (Real.exp_pos _).le
      exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (add_nonneg (abs_nonneg _) hpos)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_le : ‖w‖ ≤ 2 := by
        have hlt : ‖w‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        exact hlt.le
      have hK := Real.besselK_zero_le_log_two_div_add_exp_neg_one hw_pos hw_le
      rw [Real.log_div two_ne_zero hw_pos.ne'] at hK
      have h1 : Real.log 2 - Real.log ‖w‖ + Real.exp (-1) ≤
          |Real.log ‖w‖| + (Real.log 2 + Real.exp (-1)) := by
        linarith [neg_le_abs (Real.log ‖w‖)]
      exact mul_le_mul_of_nonneg_left (hK.trans h1) (inv_nonneg.mpr Real.two_pi_pos.le)
  · exact integrableAtFilter_nhds_of_continuousOn_compl_zero hcont hz

/-- The Fréchet derivative of `planarModifiedHelmholtzKernel` is locally integrable on $\mathbb{C}$:
its operator norm is $(2\pi)^{-1} K_1(\|z\|) = O(\|z\|^{-1})$ near the origin. -/
theorem locallyIntegrable_fderiv_planarModifiedHelmholtzKernel :
    LocallyIntegrable (fderiv ℝ planarModifiedHelmholtzKernel) := by
  have hcont : ContinuousOn (fderiv ℝ planarModifiedHelmholtzKernel) ({0}ᶜ : Set ℂ) := by
    intro w hw
    have hcd : ContDiffAt ℝ 2 planarModifiedHelmholtzKernel w :=
      contDiffAt_planarModifiedHelmholtzKernel (Set.mem_compl_singleton_iff.mp hw)
    exact ((hcd.fderiv_right (m := 1) (by norm_num)).continuousAt).continuousWithinAt
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hlim : Tendsto (fun r : ℝ ↦ r * Real.besselK 1 r) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, Real.Gamma_one, mul_one] using
        Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * Real.besselK 1 r < 2 :=
      hlim.eventually (Iio_mem_nhds (by norm_num))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_bound⟩ := hev
    refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, ?_⟩
    have hdom : IntegrableOn
        (fun w : ℂ ↦ 2 * ‖fderiv ℝ TauCeti.planarNewtonianKernel w‖) (Metric.ball 0 δ) :=
      (((TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) δ)).mono_set Metric.ball_subset_closedBall).norm).const_mul 2
    refine hdom.mono' (aestronglyMeasurable_of_continuousOn_compl_zero hcont) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    rw [norm_fderiv_planarModifiedHelmholtzKernel, TauCeti.norm_fderiv_planarNewtonianKernel]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [besselK_zero_right]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hdist : dist ‖w‖ 0 < δ := by
        simpa [Real.dist_eq, abs_of_pos hw_pos] using hw_lt
      have hb : ‖w‖ * Real.besselK 1 ‖w‖ < 2 := hδ_bound hdist hw_pos
      have hK_le : Real.besselK 1 ‖w‖ ≤ 2 * ‖w‖⁻¹ := by
        rw [le_mul_inv_iff₀ hw_pos]
        linarith [mul_comm ‖w‖ (Real.besselK 1 ‖w‖)]
      have hmul : (2 * Real.pi)⁻¹ * Real.besselK 1 ‖w‖ ≤ (2 * Real.pi)⁻¹ * (2 * ‖w‖⁻¹) :=
        mul_le_mul_of_nonneg_left hK_le (inv_nonneg.mpr Real.two_pi_pos.le)
      calc (2 * Real.pi)⁻¹ * Real.besselK 1 ‖w‖
          ≤ (2 * Real.pi)⁻¹ * (2 * ‖w‖⁻¹) := hmul
        _ = 2 * (2 * Real.pi * ‖w‖)⁻¹ := by rw [mul_inv]; ring
  · exact integrableAtFilter_nhds_of_continuousOn_compl_zero hcont hz

/-- For every $C^2$ compactly supported function $\varphi : \mathbb{C} \to \mathbb{R}$ and every
pole $a \in \mathbb{C}$, the integrand $(\Delta\varphi(z) - \varphi(z))\,G(z - a)$ is integrable
over $\mathbb{C}$. -/
theorem integrable_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable fun z ↦ (Δ φ z - φ z) * planarModifiedHelmholtzKernel (z - a) := by
  have hcont : Continuous (fun z ↦ Δ φ z - φ z) := hφ.continuous_laplacian.sub hφ.continuous
  have hcomp : HasCompactSupport (fun z ↦ Δ φ z - φ z) := hc.laplacian.sub hc
  have hg : Integrable fun z ↦
      planarModifiedHelmholtzKernel z • ((fun w ↦ Δ φ w - φ w) ∘ Homeomorph.addRight a) z :=
    locallyIntegrable_planarModifiedHelmholtzKernel.integrable_smul_right_of_hasCompactSupport
      (hcont.comp (Homeomorph.addRight a).continuous)
      (hcomp.comp_homeomorph (Homeomorph.addRight a))
  simpa only [Function.comp_apply, Homeomorph.coe_addRight, sub_add_cancel, smul_eq_mul,
    mul_comm] using hg.comp_sub_right a

private lemma image_circleMap_uIcc_eq_sphere (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    circleMap c R '' uIcc 0 (2 * Real.pi) = Metric.sphere c R := by
  rw [uIcc_of_le Real.two_pi_pos.le]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere c hR θ
  · intro z hz
    have hnorm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg (z - c))
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg (z - c))
    refine ⟨θ, ⟨hθ_mem.1, hθ_mem.2.le⟩, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = Complex.arg (z - c) + k * (2 * Real.pi) :=
      ⟨-(toIcoDiv Real.two_pi_pos 0 (Complex.arg (z - c))), by
        simp [θ, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, neg_mul]⟩
    have hper : circleMap c R θ = circleMap c R (Complex.arg (z - c)) := by
      rw [hk]
      simpa [mul_comm (k : ℝ)] using (periodic_circleMap c R).int_mul k (Complex.arg (z - c))
    rw [hper, circleMap, ← hnorm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

private lemma injOn_circleMap_Ico (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    InjOn (circleMap c R) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  rw [circleMap, circleMap, add_right_inj, mul_eq_mul_left_iff] at hst
  rcases hst with hexp | hR0
  · rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hreal : s = t + n * (2 * Real.pi) := by
      have h' := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at h'
      linarith
    have hn0 : n = 0 := by
      have h1 : -1 < (n : ℝ) := by nlinarith [hs.1, ht.2, Real.two_pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [hs.2, ht.1, Real.two_pi_pos]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hn0; simpa only [Int.cast_zero, zero_mul, add_zero] using hreal
  · exact absurd (Complex.ofReal_eq_zero.mp hR0) hR

private lemma tendsto_mul_besselK_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r * Real.besselK 0 r) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ ↦ r * (Real.log 2 - Real.log r + Real.exp (-1)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_log_mul_rpow_nhdsGT_zero one_pos).congr fun r ↦ ?_
      rw [Real.rpow_one, mul_comm]
    have h2 : Tendsto (fun r : ℝ ↦ r * (Real.log 2 + Real.exp (-1))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuous_id.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const (Real.log 2 + Real.exp (-1))
    have hsub := h2.sub h1
    rw [sub_zero] at hsub
    refine hsub.congr fun r ↦ ?_
    ring
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_nonneg hr.le (Real.besselK_pos 0 hr).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with r hr
    have hK := Real.besselK_zero_le_log_two_div_add_exp_neg_one hr.1 hr.2.le
    rw [Real.log_div two_ne_zero hr.1.ne'] at hK
    exact mul_le_mul_of_nonneg_left hK hr.1.le

private noncomputable abbrev kernelFluxX (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z 1 - φ z * fderiv ℝ ψ z 1

private noncomputable abbrev kernelFluxY (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z Complex.I - φ z * fderiv ℝ ψ z Complex.I

private lemma contDiffAt_kernelFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ContDiffAt ℝ 1 (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z := by
  have hφ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ φ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hψ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ ψ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hψ.fderiv_right (m := 1) (by norm_num))
  exact ((hψ.of_le (by norm_num)).mul hφ').sub ((hφ.of_le (by norm_num)).mul hψ')

private lemma fderiv_kernelFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z v =
      ψ z * fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v -
        φ z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z v := by
  have hdφ : DifferentiableAt ℝ φ z := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ z := hψ.differentiableAt (by norm_num)
  have hdφ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hdψ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ ψ w v) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h1 := ((hdψ.hasFDerivAt.mul hdφ'.hasFDerivAt).sub
    (hdφ.hasFDerivAt.mul hdψ'.hasFDerivAt)).fderiv
  change fderiv ℝ ((ψ * fun w ↦ fderiv ℝ φ w v) - φ * fun w ↦ fderiv ℝ ψ w v) z v = _
  rw [h1]
  simp only [FunLike.coe_sub, Pi.sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma planarDiv_kernelFlux_eq {φ ψ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    PaperLib.Green.planarDiv (kernelFluxX φ ψ) (kernelFluxY φ ψ) z =
      ψ z * Δ φ z - φ z * Δ ψ z := by
  have hdφ1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [PaperLib.Green.planarDiv_apply,
    fderiv_kernelFlux_coord 1 hφ hψ, fderiv_kernelFlux_coord Complex.I hφ hψ,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdφ1,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdψ1]
  ring

/-- Flux-divergence form of Green's theorem on the concentric annulus
`ball 0 R \ closedBall 0 ε` for a vector field `(X, Y)` that is $C^1$ on `{0}ᶜ`. -/
private lemma green_flux_concentric_annulus {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {X Y : ℂ → ℝ} (hX : ContDiffOn ℝ 1 X ({0}ᶜ : Set ℂ)) (hY : ContDiffOn ℝ 1 Y ({0}ᶜ : Set ℂ)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.fluxFun X Y (circleMap 0 R) θ) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.fluxFun X Y (circleMap 0 ε) θ) =
        ∫ z in Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε,
          PaperLib.Green.planarDiv X Y z := by
  have hR : 0 < R := hε.trans hεR
  have hγR := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hγε := TauCeti.absolutelyContinuousOnInterval_circleMap 0 ε 0 (2 * Real.pi)
  have hclR : circleMap (0 : ℂ) R 0 = circleMap 0 R (2 * Real.pi) := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  have hclε : circleMap (0 : ℂ) ε 0 = circleMap 0 ε (2 * Real.pi) := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  have hinjR : InjOn (circleMap 0 R) (Ico 0 (2 * Real.pi)) := injOn_circleMap_Ico 0 hR.ne'
  have hinjε : InjOn (circleMap 0 ε) (Ico 0 (2 * Real.pi)) := injOn_circleMap_Ico 0 hε.ne'
  have hCR : circleMap 0 R '' uIcc 0 (2 * Real.pi) = Metric.sphere 0 R :=
    image_circleMap_uIcc_eq_sphere 0 hR.le
  have hCε : circleMap 0 ε '' uIcc 0 (2 * Real.pi) = Metric.sphere 0 ε :=
    image_circleMap_uIcc_eq_sphere 0 hε.le
  have hDR : TauCeti.filledHull (circleMap 0 R '' uIcc 0 (2 * Real.pi)) \
      (circleMap 0 R '' uIcc 0 (2 * Real.pi)) = Metric.ball 0 R := by
    rw [hCR, TauCeti.filledHull_sphere 0 hR.le, Metric.closedBall_sdiff_sphere]
  have hDε : TauCeti.filledHull (circleMap 0 ε '' uIcc 0 (2 * Real.pi)) \
      (circleMap 0 ε '' uIcc 0 (2 * Real.pi)) = Metric.ball 0 ε := by
    rw [hCε, TauCeti.filledHull_sphere 0 hε.le, Metric.closedBall_sdiff_sphere]
  let γ : Bool → ℝ → ℂ := fun i ↦ if i then circleMap 0 R else circleMap 0 ε
  let a : Bool → ℝ := fun _ ↦ 0
  let b : Bool → ℝ := fun _ ↦ 2 * Real.pi
  let w : Bool → ℤ := fun i ↦ if i then 1 else -1
  have htrace : ∀ i ∈ (Finset.univ : Finset Bool), γ i '' uIcc (a i) (b i) ⊆ ({0}ᶜ : Set ℂ) := by
    intro i _ z hz h0
    subst h0
    cases i
    · simp only [γ, a, b, Bool.false_eq_true, ↓reduceIte, hCε, Metric.mem_sphere,
        dist_zero_right, norm_zero] at hz
      linarith
    · simp only [γ, a, b, ↓reduceIte, hCR, Metric.mem_sphere, dist_zero_right, norm_zero] at hz
      linarith
  have hindex : ∀ z ∉ ({0}ᶜ : Set ℂ),
      ∑ i ∈ (Finset.univ : Finset Bool),
        (w i : ℂ) * TauCeti.Contour.windingNumber (γ i) (a i) (b i) z = 0 := by
    intro z hz
    have hz0 : z = 0 := by simpa using hz
    subst hz0
    rw [Fintype.sum_bool]
    simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg]
    have h0R : (0 : ℂ) ∈ TauCeti.filledHull (circleMap 0 R '' uIcc 0 (2 * Real.pi)) \
        (circleMap 0 R '' uIcc 0 (2 * Real.pi)) := by rw [hDR]; exact Metric.mem_ball_self hR
    have h0ε : (0 : ℂ) ∈ TauCeti.filledHull (circleMap 0 ε '' uIcc 0 (2 * Real.pi)) \
        (circleMap 0 ε '' uIcc 0 (2 * Real.pi)) := by rw [hDε]; exact Metric.mem_ball_self hε
    rw [hγR.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hclR hinjR h0R,
      hγε.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hclε hinjε h0ε,
      TauCeti.Contour.jordanSign_circleMap 0 hR.ne',
      TauCeti.Contour.jordanSign_circleMap 0 hε.ne']
    norm_num
  have hgreen := PaperLib.Green.green_ac_flux_winding_sum
    (s := (Finset.univ : Finset Bool)) (γ := γ) (a := a) (b := b) (w := w)
    (U := ({0}ᶜ : Set ℂ)) (X := X) (Y := Y)
    (fun _ _ ↦ Real.two_pi_pos) (fun i _ ↦ by cases i <;> assumption)
    (fun i _ ↦ by cases i <;> assumption)
    isOpen_compl_singleton htrace hX hY hindex
  have hW_eq : ∀ z : ℂ,
      (∑ i ∈ (Finset.univ : Finset Bool),
          (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) =
        (Metric.ball (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ)) z -
          (Metric.ball (0 : ℂ) ε).indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    rw [Fintype.sum_bool]
    simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg]
    rw [hγR.windingWeight_eq_indicator_jordanSign Real.two_pi_pos hclR hinjR,
      hγε.windingWeight_eq_indicator_jordanSign Real.two_pi_pos hclε hinjε,
      hDR, hDε, TauCeti.Contour.jordanSign_circleMap 0 hR.ne',
      TauCeti.Contour.jordanSign_circleMap 0 hε.ne']
    by_cases h1 : z ∈ Metric.ball (0 : ℂ) R <;> by_cases h2 : z ∈ Metric.ball (0 : ℂ) ε <;>
      simp [h1, h2]
  have hCε_null : volume (Metric.sphere (0 : ℂ) ε) = 0 := Measure.addHaar_sphere volume 0 ε
  have hΩ_meas : MeasurableSet (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hΩ_sub : Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε ⊆ ({0}ᶜ : Set ℂ) := by
    intro z hz h0
    subst h0
    exact hz.2 (Metric.mem_closedBall_self hε.le)
  have hW_ae :
      (fun z ↦ (∑ i ∈ (Finset.univ : Finset Bool),
          (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) *
        PaperLib.Green.planarDiv X Y z) =ᵐ[volume]
      (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε).indicator
        (PaperLib.Green.planarDiv X Y) := by
    have hae : ∀ᵐ z : ℂ ∂volume, z ∉ Metric.sphere (0 : ℂ) ε := by
      rw [ae_iff]
      change volume {z : ℂ | ¬ z ∉ Metric.sphere (0 : ℂ) ε} = 0
      simpa only [not_not, Set.ofPred_mem_eq] using hCε_null
    filter_upwards [hae] with z hzs
    rw [hW_eq z]
    by_cases hzΩ : z ∈ Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε
    · have hz_nε : z ∉ Metric.ball (0 : ℂ) ε := fun h ↦ hzΩ.2 (Metric.ball_subset_closedBall h)
      rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem hzΩ.1, Set.indicator_of_notMem hz_nε,
        sub_zero, one_mul]
    · rw [Set.indicator_of_notMem hzΩ]
      by_cases hzR : z ∈ Metric.ball (0 : ℂ) R
      · have hzcb : z ∈ Metric.closedBall (0 : ℂ) ε := by
          by_contra hnot; exact hzΩ ⟨hzR, hnot⟩
        have hzε : z ∈ Metric.ball (0 : ℂ) ε := by
          rw [← Metric.closedBall_sdiff_sphere]; exact ⟨hzcb, hzs⟩
        rw [Set.indicator_of_mem hzR, Set.indicator_of_mem hzε, sub_self, zero_mul]
      · have hzε : z ∉ Metric.ball (0 : ℂ) ε := fun h ↦ hzR (Metric.ball_subset_ball hεR.le h)
        rw [Set.indicator_of_notMem hzR, Set.indicator_of_notMem hzε, sub_self, zero_mul]
  have heq := hgreen.2.2
  rw [Fintype.sum_bool] at heq
  simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, ← sub_eq_add_neg] at heq
  rw [heq, setIntegral_congr_ae isOpen_compl_singleton.measurableSet (hW_ae.mono fun z hz _ ↦ hz),
    setIntegral_indicator hΩ_meas, Set.inter_eq_right.mpr hΩ_sub]

/-- **Distributional fundamental solution identity** $\Delta G - G = -\delta_0$: for every
$C^2$ compactly supported function $\varphi : \mathbb{C} \to \mathbb{R}$,
$\int_{\mathbb{C}} (\Delta\varphi(z) - \varphi(z))\,G(z)\,\mathrm{d}z = -\varphi(0)$. -/
theorem integral_laplacian_sub_mul_planarModifiedHelmholtzKernel
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ z, (Δ φ z - φ z) * planarModifiedHelmholtzKernel z = -φ 0 := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hsupp_R : tsupport φ ⊆ Metric.ball (0 : ℂ) R :=
    hR₀.trans (Metric.ball_subset_ball (by linarith [le_max_left R₀ 1]))
  have htsupp_diff : tsupport (fun z ↦ Δ φ z - φ z) ⊆ Metric.ball (0 : ℂ) R := by
    refine (tsupport_sub (f := Δ φ) (g := φ)).trans ?_
    exact Set.union_subset ((TauCeti.tsupport_laplacian_subset φ).trans hsupp_R) hsupp_R
  set G := planarModifiedHelmholtzKernel
  -- For each `0 < ε < R`, apply `green_flux_concentric_annulus` to `ball 0 R \ closedBall 0 ε`.
  have hann : ∀ ε ∈ Ioo (0 : ℝ) R,
      (∫ z in Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε,
          G z * (Δ φ z - φ z)) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi),
          (G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ) +
            (2 * Real.pi)⁻¹ * (ε * Real.besselK 1 ε) * φ (circleMap 0 ε θ))) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < R := hε.2
    have hX_cd : ContDiffOn ℝ 1 (kernelFluxX φ G) ({0}ᶜ : Set ℂ) := fun z hz ↦
      (contDiffAt_kernelFlux_coord 1 hφ.contDiffAt
        (contDiffAt_planarModifiedHelmholtzKernel
          (Set.mem_compl_singleton_iff.mp hz))).contDiffWithinAt
    have hY_cd : ContDiffOn ℝ 1 (kernelFluxY φ G) ({0}ᶜ : Set ℂ) := fun z hz ↦
      (contDiffAt_kernelFlux_coord Complex.I hφ.contDiffAt
        (contDiffAt_planarModifiedHelmholtzKernel
          (Set.mem_compl_singleton_iff.mp hz))).contDiffWithinAt
    have hgreen := green_flux_concentric_annulus hε_pos hε_lt hX_cd hY_cd
    have hdiv : ∀ z ∈ Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε,
        PaperLib.Green.planarDiv (kernelFluxX φ G) (kernelFluxY φ G) z =
          G z * (Δ φ z - φ z) := fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h ↦ by
        subst h
        exact hz.2 (Metric.mem_closedBall_self hε_pos.le)
      rw [planarDiv_kernelFlux_eq hφ.contDiffAt (contDiffAt_planarModifiedHelmholtzKernel hz0),
        laplacian_planarModifiedHelmholtzKernel hz0]
      ring
    have hout_zero : ∀ θ : ℝ,
        PaperLib.Green.fluxFun (kernelFluxX φ G) (kernelFluxY φ G) (circleMap 0 R) θ = 0 := by
      intro θ
      have hnot : circleMap 0 R θ ∉ tsupport φ := fun hm ↦ by
        have hlt : ‖circleMap 0 R θ‖ < R := by
          simpa [Metric.mem_ball, dist_zero_right] using hsupp_R hm
        rw [norm_circleMap_zero, abs_of_pos hR_pos] at hlt
        exact lt_irrefl _ hlt
      have hev : φ =ᶠ[𝓝 (circleMap 0 R θ)] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ φ (circleMap 0 R θ) = 0 := by rw [hev.fderiv_eq]; simp
      simp [PaperLib.Green.fluxFun_apply, kernelFluxX, kernelFluxY, hev.self_of_nhds, hfd0]
    have hin_eq : ∀ θ : ℝ,
        PaperLib.Green.fluxFun (kernelFluxX φ G) (kernelFluxY φ G) (circleMap 0 ε) θ =
        G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ) +
          (2 * Real.pi)⁻¹ * (ε * Real.besselK 1 ε) * φ (circleMap 0 ε θ) := by
      intro θ
      have hderiv : deriv (circleMap 0 ε) θ = circleMap 0 ε θ * Complex.I := by
        rw [(hasDerivAt_circleMap 0 ε θ).deriv, circleMap, zero_add]
      have hrot : -Complex.I * deriv (circleMap 0 ε) θ = circleMap 0 ε θ := by
        rw [hderiv]; ring_nf; simp [Complex.I_sq]
      have hflux : PaperLib.Green.fluxFun (kernelFluxX φ G) (kernelFluxY φ G) (circleMap 0 ε) θ =
        G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ) -
          φ (circleMap 0 ε θ) * fderiv ℝ G (circleMap 0 ε θ) (circleMap 0 ε θ) := by
        have h1 := clm_apply_neg_I_mul_mh (fderiv ℝ φ (circleMap 0 ε θ)) (deriv (circleMap 0 ε) θ)
        have h2 := clm_apply_neg_I_mul_mh (fderiv ℝ G (circleMap 0 ε θ)) (deriv (circleMap 0 ε) θ)
        rw [hrot] at h1 h2
        rw [PaperLib.Green.fluxFun_apply, h1, h2]
        simp only [kernelFluxX, kernelFluxY]
        ring
      rw [hflux, fderiv_planarModifiedHelmholtzKernel_apply, real_inner_self_eq_norm_sq,
        norm_circleMap_zero, abs_of_pos hε_pos]
      field_simp [hε_pos.ne', Real.two_pi_pos.ne']
      ring
    have hmeas : MeasurableSet (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε) :=
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    rw [setIntegral_congr_fun hmeas hdiv] at hgreen
    simp_rw [hout_zero, hin_eq, intervalIntegral.integral_zero, zero_sub] at hgreen
    exact hgreen.symm
  -- Pass to the limit `ε → 0⁺` on both sides.
  have hLHS : Tendsto
      (fun ε : ℝ ↦ ∫ z in Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε,
        G z * (Δ φ z - φ z))
      (𝓝[>] 0) (𝓝 (∫ z, (Δ φ z - φ z) * G z)) := by
    have hint_all : Integrable fun z ↦ G z * (Δ φ z - φ z) := by
      have h := integrable_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub hφ hc 0
      simpa only [sub_zero, mul_comm] using h
    have hlim : Tendsto
        (fun ε : ℝ ↦ ∫ z, (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε).indicator
          (fun w ↦ G w * (Δ φ w - φ w)) z)
        (𝓝[>] 0) (𝓝 (∫ z, G z * (Δ φ z - φ z))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ ‖G z * (Δ φ z - φ z)‖) ?_ ?_ hint_all.norm ?_
      · exact Eventually.of_forall fun ε ↦ hint_all.aestronglyMeasurable.indicator
          (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
      · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε
          · simp [hz]
          · rw [Set.indicator_of_notMem hz, norm_zero]
            exact norm_nonneg _
      · have hzero : volume ({0} : Set ℂ) = 0 := measure_singleton 0
        have hae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
          rw [ae_iff]; simp [hzero]
        filter_upwards [hae] with z hz
        by_cases hzR : z ∈ Metric.ball (0 : ℂ) R
        · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε).indicator
                (fun w ↦ G w * (Δ φ w - φ w)) z = G z * (Δ φ z - φ z) := by
            filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hz)] with ε hε
            apply Set.indicator_of_mem
            exact ⟨hzR, by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hε.2⟩
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hzero' : Δ φ z - φ z = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun w ↦ Δ φ w - φ w)
              fun hm ↦ hzR (htsupp_diff hm)
          have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε).indicator
                (fun w ↦ G w * (Δ φ w - φ w)) z = G z * (Δ φ z - φ z) :=
            Eventually.of_forall fun ε ↦ by
              have hnot : z ∉ Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) ε :=
                fun h ↦ hzR h.1
              rw [Set.indicator_of_notMem hnot, hzero', mul_zero]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hcomm : (∫ z, G z * (Δ φ z - φ z)) = ∫ z, (Δ φ z - φ z) * G z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
    rw [← hcomm]
    refine hlim.congr fun ε ↦ ?_
    exact integral_indicator
      (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
  -- Bound the first boundary term and evaluate the second boundary term as `ε → 0⁺`.
  have hRHS1 : Tendsto
      (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont_fd : Continuous fun z : ℂ ↦ ‖fderiv ℝ φ z‖ :=
      (hφ.continuous_fderiv (by norm_num)).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hcont_fd.continuousOn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self zero_le_one))
    have hbound_lim : Tendsto (fun ε : ℝ ↦ M * (ε * Real.besselK 0 ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_mul_besselK_zero_nhdsGT_zero.const_mul M
    rw [Metric.tendsto_nhds]
    intro η hη
    have hlim' := (Metric.tendsto_nhds.mp hbound_lim) η hη
    filter_upwards [hlim', Ioo_mem_nhdsGT zero_lt_one] with ε hεM hε1
    rw [Real.dist_eq, sub_zero]
    have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ)‖ ≤
          (2 * Real.pi)⁻¹ * (M * (ε * Real.besselK 0 ε)) := by
      intro θ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (planarModifiedHelmholtzKernel_nonneg _),
        planarModifiedHelmholtzKernel_def, norm_circleMap_zero, abs_of_pos hε1.1]
      have hmem : circleMap 0 ε θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hε1.1]
        exact hε1.2.le
      have hfd_le : ‖fderiv ℝ φ (circleMap 0 ε θ)‖ ≤ M := by
        simpa [Real.norm_eq_abs] using hM (circleMap 0 ε θ) hmem
      have happly : |fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ)| ≤ M * ε := by
        calc |fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ)|
            = ‖fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ)‖ := rfl
          _ ≤ ‖fderiv ℝ φ (circleMap 0 ε θ)‖ * ‖circleMap 0 ε θ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ φ (circleMap 0 ε θ)‖ * ε := by
              rw [norm_circleMap_zero, abs_of_pos hε1.1]
          _ ≤ M * ε := mul_le_mul_of_nonneg_right hfd_le hε1.1.le
      have hK_nn : 0 ≤ Real.besselK 0 ε := (Real.besselK_pos 0 hε1.1).le
      calc (2 * Real.pi)⁻¹ * Real.besselK 0 ε *
              |fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ)|
          ≤ (2 * Real.pi)⁻¹ * Real.besselK 0 ε * (M * ε) :=
            mul_le_mul_of_nonneg_left happly (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hK_nn)
        _ = (2 * Real.pi)⁻¹ * (M * (ε * Real.besselK 0 ε)) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    have hsimp : (2 * Real.pi)⁻¹ * (M * (ε * Real.besselK 0 ε)) * (2 * Real.pi) =
        M * (ε * Real.besselK 0 ε) := by
      field_simp [Real.two_pi_pos.ne']
    rw [hsimp] at hint_le
    have hnn : 0 ≤ M * (ε * Real.besselK 0 ε) :=
      mul_nonneg hM_nn (mul_nonneg hε1.1.le (Real.besselK_pos 0 hε1.1).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hεM
    exact lt_of_le_of_lt hint_le hεM
  have hRHS2 : Tendsto
      (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi)⁻¹ * (ε * Real.besselK 1 ε) * φ (circleMap 0 ε θ))
      (𝓝[>] 0) (𝓝 (φ 0)) := by
    have hK1 : Tendsto (fun ε : ℝ ↦ ε * Real.besselK 1 ε) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, Real.Gamma_one, mul_one] using
        Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    have hφ_avg : Tendsto
        (fun ε : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (circleMap 0 ε θ))
        (𝓝[>] 0) (𝓝 (φ 0)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousAt_iff.mp (hφ.continuous.continuousAt (x := 0))
        (η / 2) (half_pos hη)
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      rw [Real.dist_eq]
      have hconst : φ 0 = (2 * Real.pi)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi), φ 0 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [Real.two_pi_pos.ne']
      have hint_φ : IntervalIntegrable (fun θ ↦ φ (circleMap 0 ε θ)) volume 0 (2 * Real.pi) :=
        (hφ.continuous.comp (continuous_circleMap 0 ε)).intervalIntegrable _ _
      rw [hconst, ← mul_sub, ← intervalIntegral.integral_sub hint_φ intervalIntegrable_const,
        abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
          ‖φ (circleMap 0 ε θ) - φ 0‖ ≤ η / 2 := fun θ _ ↦ by
        have hdist : dist (circleMap 0 ε θ) 0 < δ := by
          rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hε.1]
          exact hε.2
        have hlt := hφδ hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
      have hmul : (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), (φ (circleMap 0 ε θ) - φ 0)| ≤
          (2 * Real.pi)⁻¹ * (η / 2 * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      have hsimp : (2 * Real.pi)⁻¹ * (η / 2 * (2 * Real.pi)) = η / 2 := by
        field_simp [Real.two_pi_pos.ne']
      linarith
    have hprod := hK1.mul hφ_avg
    rw [one_mul] at hprod
    refine hprod.congr fun ε ↦ ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  have hRHS : Tendsto
      (fun ε : ℝ ↦ -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        (G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ) +
          (2 * Real.pi)⁻¹ * (ε * Real.besselK 1 ε) * φ (circleMap 0 ε θ))))
      (𝓝[>] 0) (𝓝 (-φ 0)) := by
    have hsum := (hRHS1.add hRHS2).neg
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint1 : IntervalIntegrable
        (fun θ ↦ G (circleMap 0 ε θ) * fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ))
        volume 0 (2 * Real.pi) := by
      have hc1 : Continuous fun θ : ℝ ↦ G (circleMap 0 ε θ) := by
        have hce : Continuous fun θ : ℝ ↦ circleMap 0 ε θ := continuous_circleMap 0 ε
        exact continuous_iff_continuousAt.mpr fun θ ↦
          (contDiffAt_planarModifiedHelmholtzKernel (n := 0)
            (circleMap_ne_center hε.ne')).continuousAt.comp hce.continuousAt
      have hc2 : Continuous fun θ : ℝ ↦ fderiv ℝ φ (circleMap 0 ε θ) (circleMap 0 ε θ) :=
        ((hφ.continuous_fderiv (by norm_num)).comp (continuous_circleMap 0 ε)).clm_apply
          (continuous_circleMap 0 ε)
      exact (hc1.mul hc2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun θ ↦ (2 * Real.pi)⁻¹ * (ε * Real.besselK 1 ε) * φ (circleMap 0 ε θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hφ.continuous.comp (continuous_circleMap 0 ε))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2]
  exact tendsto_nhds_unique (hLHS.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with ε hε
    exact hann ε hε)) hRHS

/-- **Translated distributional fundamental solution identity**: for every $C^2$ compactly
supported function $\varphi : \mathbb{C} \to \mathbb{R}$ and every pole $a \in \mathbb{C}$,
$\int_{\mathbb{C}} (\Delta\varphi(z) - \varphi(z))\,G(z - a)\,\mathrm{d}z = -\varphi(a)$. -/
theorem integral_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (a : ℂ) :
    ∫ z, (Δ φ z - φ z) * planarModifiedHelmholtzKernel (z - a) = -φ a := by
  have h := integral_laplacian_sub_mul_planarModifiedHelmholtzKernel
    (φ := fun y ↦ φ (y + a))
    (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [TauCeti.laplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ a]
  simp

end DistributionalFundamentalSolution

end BoundaryElement
