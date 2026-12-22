/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.NewtonianField
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Higher-Dimensional Newtonian Potentials, $L^2$ Energy, and Antisymmetric Virial Pairing

Under standard Lean axioms, potential-theoretic identities and energy estimates for `U_d[ρ] =
-(G_d ⋆ ρ)`
associated with `newtonianField d ρ` on `EuclideanSpace ℝ (Fin d)`:

1. **Definition & integral representation**: `newtonianPotential` and its integral formula.
2. **Regularity, Poisson equation, and gradient**: `C^k` smoothing, `Δ U_d[ρ] = ρ`, and
   `∇ U_d[ρ] = newtonianField d ρ` for `ρ ∈ C_c^1` and `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1`.
3. **Decay & $L^2$ energy** (`d ≥ 3`): `O(‖x‖^{2-d})` / `O(‖x‖^{1-d})` decay and
   `E_d[ρ] ∈ L^2(ℝ^d)` for `ρ ∈ L^1 ∩ L^∞` via `K_d = K_d 1_{B_1} + K_d 1_{B_1^c}`.
4. **Antisymmetric virial pairing**: `∫ U_d[ρ] ρ = -∫ ‖E_d[ρ]‖²` and
   `∫ ⟪x, E_d[ρ]⟫ ρ = ((2 - d)/2) ∫ U_d[ρ] ρ = ((d - 2)/2) ∫ ‖E_d[ρ]‖² ≥ 0`.
5. **Energy positivity & continuity derivative**: `0 < ∫ ‖E_d[ρ]‖²` for `0 < ∫ ρ` and
   `d/dt (1/2 ∫ ‖E_d[ρ(t)]‖²) = -∫ ⟪E_d[ρ(t)], j(t)⟫`.
6. **Non-vacuity & sharpness witnesses**: radial `C_c^∞` bump and `d = 2` non-`L^2`.

## Main declarations

* `KineticTransport.newtonianPotential`, `KineticTransport.newtonianPotential_eq_integral`,
  `KineticTransport.contDiff_newtonianPotential`, `KineticTransport.laplacian_newtonianPotential_eq`
* `KineticTransport.hasFDerivAt_newtonianPotential_of_integrable`,
  `KineticTransport.gradient_newtonianPotential_eq_of_integrable`,
  `KineticTransport.contDiff_newtonianPotential_of_integrable`,
  `KineticTransport.hasFDerivAt_newtonianPotential`,
  `KineticTransport.gradient_newtonianPotential_eq`
* `KineticTransport.abs_newtonianPotential_le_of_support`,
  `KineticTransport.norm_newtonianField_le_of_support`,
  `KineticTransport.memLp_two_newtonianField`
* `KineticTransport.integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable`,
  `KineticTransport.integral_inner_newtonianField_mul_eq_virial_of_integrable`,
  `KineticTransport.integral_inner_newtonianField_mul_eq_mul_integral_norm_sq`
* `KineticTransport.integral_norm_sq_newtonianField_pos`,
  `KineticTransport.hasDerivWithinAt_fieldEnergy_of_continuity`
* `KineticTransport.newtonianField_bump_energy_pos_witness`,
  `KineticTransport.not_integrableOn_norm_sq_newtonianForceKernel_two`

## References

* Stephen Pankavich, *Scattering and Asymptotic Behavior of Solutions to the Vlasov-Poisson
  System in High Dimension*, arXiv:2201.09464 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open MeasureTheory Metric Set Filter Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace Gradient Laplacian

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma nontrivial_E {d : ℕ} (hd : 1 ≤ d) : Nontrivial (E d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma inv_mul_unitBall_nonneg (d : ℕ) :
    0 ≤ ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ :=
  inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg)

private lemma kernel_const_nonneg {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg)

private lemma measurable_newtonianKernel (d : ℕ) : Measurable (TauCeti.newtonianKernel d) := by
  rw [show TauCeti.newtonianKernel d = fun z : E d ↦ ((d : ℝ) * ((d : ℝ) - 2) *
    volume.real (ball (0 : E d) 1))⁻¹ * ‖z‖ ^ (2 - (d : ℝ)) from
    funext (TauCeti.newtonianKernel_def d)]; fun_prop

/-! ### 1. Newtonian Potential Definition and Integral Representation -/

section NewtonianPotentialDef

/-- The $d$-dimensional Newtonian potential `U_d[ρ](x) = -(G_d ⋆ ρ)(x)`. -/
def newtonianPotential (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -(TauCeti.newtonianKernel d ⋆ ρ) x

/-- Definitional unfolding of `newtonianPotential`. -/
theorem newtonianPotential_def (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianPotential d ρ x = -(TauCeti.newtonianKernel d ⋆ ρ) x := rfl

@[simp, grind =] theorem newtonianPotential_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianPotential d (fun _ ↦ 0) x = 0 := by
  change -(TauCeti.newtonianKernel d ⋆ (0 : E d → ℝ)) x = 0; simp

@[simp] theorem newtonianPotential_const_mul (d : ℕ) (c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianPotential d (fun y ↦ c * ρ y) x = c * newtonianPotential d ρ x := by
  simp only [newtonianPotential_def, convolution_lsmul, smul_eq_mul]
  rw [show (fun t : E d ↦ TauCeti.newtonianKernel d t * (c * ρ (x - t))) =
      fun t ↦ c * (TauCeti.newtonianKernel d t * ρ (x - t)) from funext fun _ ↦ by ring,
    integral_const_mul, mul_neg]

/-- Integral formula `U_d[ρ](x) = ((2 - d) d ω_d)⁻¹ ∫ ‖x - y‖^(2 - d) ρ(y) dy`. -/
theorem newtonianPotential_eq_integral (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : newtonianPotential d ρ x =
      ((2 - (d : ℝ)) * d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫ y, ‖x - y‖ ^ (2 - (d : ℝ)) * ρ y := by
  rw [newtonianPotential_def, convolution_lsmul_swap, show (fun y : E d ↦
      TauCeti.newtonianKernel d (x - y) • ρ y) = fun y ↦ ((d : ℝ) * ((d : ℝ) - 2) *
      volume.real (ball (0 : E d) 1))⁻¹ * (‖x - y‖ ^ (2 - (d : ℝ)) * ρ y) from funext fun y ↦ by
      rw [smul_eq_mul, TauCeti.newtonianKernel_def, mul_assoc], integral_const_mul, ← neg_mul]
  congr 1; rw [← inv_neg]; congr 1; ring

/-- Linearity of `newtonianPotential` under addition of kernel-integrable source densities. -/
theorem newtonianPotential_add {d : ℕ} {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ₁ y))
    (h₂ : Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ₂ y)) :
    newtonianPotential d (fun y ↦ ρ₁ y + ρ₂ y) x =
      newtonianPotential d ρ₁ x + newtonianPotential d ρ₂ x := by
  simp_rw [newtonianPotential_def, convolution_lsmul_swap, smul_eq_mul, mul_add]
  rw [integral_add h₁ h₂, neg_add]

private lemma integrable_and_integral_norm_sub_rpow_split {d : ℕ} {s : ℝ}
    (hs_gt : -(d : ℝ) < s) (hs_le : s ≤ 0) {ρ : E d → ℝ} (hρ_int : Integrable ρ)
    {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    Integrable (fun y ↦ ‖x - y‖ ^ s * |ρ y|) ∧ ∫ y, ‖x - y‖ ^ s * |ρ y| ≤
      (d : ℝ) * volume.real (ball (0 : E d) 1) / ((d : ℝ) + s) * max M 0 + ∫ y, |ρ y| := by
  have hm : AEStronglyMeasurable (fun y : E d ↦ ‖x - y‖ ^ s * |ρ y|) volume :=
    ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _
      ).aestronglyMeasurable.mul hρ_int.norm.aestronglyMeasurable
  have hbr := TauCeti.integrableOn_norm_sub_rpow_ball (E := E d) (mu := volume) (s := s)
    (by rw [finrank_euclideanSpace_fin]; exact hs_gt) x (R := 1)
  have hb_le (y : E d) : ‖x - y‖ ^ s * |ρ y| ≤ max M 0 * ‖x - y‖ ^ s :=
    (mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left _ _))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)
  have hc_le : ∀ y ∈ (ball x 1)ᶜ, ‖x - y‖ ^ s * |ρ y| ≤ |ρ y| := fun y hy ↦
    mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy) hs_le)
  have hball : IntegrableOn (fun y ↦ ‖x - y‖ ^ s * |ρ y|) (ball x 1) :=
    (hbr.const_mul (max M 0)).mono' hm.restrict
      (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hb_le y))
  have hcompl : IntegrableOn (fun y ↦ ‖x - y‖ ^ s * |ρ y|) (ball x 1)ᶜ :=
    hρ_int.norm.integrableOn.mono' hm.restrict (ae_restrict_of_forall_mem measurableSet_ball.compl
      fun y hy ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hc_le y hy))
  refine ⟨by rw [← integrableOn_univ, ← union_compl_self (ball x 1)]; exact hball.union hcompl, ?_⟩
  rw [← setIntegral_univ, ← union_compl_self (ball x 1),
    setIntegral_union disjoint_compl_right measurableSet_ball.compl hball hcompl]
  refine add_le_add ((setIntegral_mono_on hball (hbr.const_mul (max M 0)) measurableSet_ball
    fun y _ ↦ hb_le y).trans_eq ?_) ((setIntegral_mono_on hcompl hρ_int.norm.integrableOn
      measurableSet_ball.compl hc_le).trans (setIntegral_le_integral hρ_int.norm
      (ae_of_all _ fun _ ↦ abs_nonneg _)))
  rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (E := E d) (mu := volume)
    (by rw [finrank_euclideanSpace_fin]; exact hs_gt) zero_le_one x,
    finrank_euclideanSpace_fin, Real.one_rpow]; ring

private lemma integrable_mul_newtonianKernel_sub_of_L1_Linfty {d : ℕ} (hd : 3 ≤ d)
    {ρ : E d → ℝ} (hρ_int : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * ρ y) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ((integrable_and_integral_norm_sub_rpow_split (s := 2 - (d : ℝ))
    (by linarith) (by linarith) hρ_int hM x).1.const_mul _).mono'
    (((measurable_newtonianKernel d).comp (measurable_const.sub measurable_id)
      ).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, TauCeti.newtonianKernel_def, abs_mul,
        abs_of_nonneg (kernel_const_nonneg hd),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc])

private lemma integrable_norm_newtonianKernel_mul {d : ℕ} (hd : 3 ≤ d)
    {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    Integrable (fun y ↦ ‖TauCeti.newtonianKernel d (x - y)‖ * |ρ y|) :=
  (integrable_mul_newtonianKernel_sub_of_L1_Linfty hd hρ hM x).norm.congr
    (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

private lemma integrable_norm_newtonianForceKernel_mul {d : ℕ} (hd : 2 ≤ d)
    {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    Integrable (fun y ↦ ‖newtonianForceKernel d (x - y)‖ * |ρ y|) :=
  (integrable_smul_newtonianForceKernel hd hρ hM x).norm.congr
    (ae_of_all _ fun _ ↦ by simp [norm_smul, mul_comm])

private def rpowConvBound (d : ℕ) (c denom M : ℝ) (ρ : E d → ℝ) : ℝ :=
  c * ((d : ℝ) * volume.real (ball (0 : E d) 1) / denom * max M 0 + ∫ y, |ρ y|)

private lemma rpowConvBound_nonneg (d : ℕ) {c denom : ℝ} (hc : 0 ≤ c) (hdn : 0 ≤ denom)
    (ρ : E d → ℝ) (M : ℝ) : 0 ≤ rpowConvBound d c denom M ρ :=
  mul_nonneg hc (add_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))

private abbrev potBound (d : ℕ) (ρ : E d → ℝ) (M : ℝ) : ℝ :=
  rpowConvBound d ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹ 2 M ρ

private abbrev forceKernelBound (d : ℕ) (ρ : E d → ℝ) (M : ℝ) : ℝ :=
  rpowConvBound d ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ 1 M ρ

private lemma potBound_nonneg {d : ℕ} (hd : 3 ≤ d) (ρ : E d → ℝ) (M : ℝ) :
    0 ≤ potBound d ρ M := rpowConvBound_nonneg d (kernel_const_nonneg hd) two_pos.le ρ M

private lemma integral_norm_rpow_kernel_mul_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {k : E d → F} {c s denom : ℝ} (hc : 0 ≤ c) (hs_gt : -(d : ℝ) < s) (hs_le : s ≤ 0)
    (hdenom : (d : ℝ) + s = denom) (hk : ∀ z, ‖k z‖ = c * ‖z‖ ^ s)
    {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    ∫ y, ‖k (x - y)‖ * |ρ y| ≤ rpowConvBound d c denom M ρ := by
  have hsp := (integrable_and_integral_norm_sub_rpow_split hs_gt hs_le hρ hM x).2
  rw [hdenom] at hsp
  rw [show ∫ y : E d, ‖k (x - y)‖ * |ρ y| = c * ∫ y : E d, ‖x - y‖ ^ s * |ρ y| from
    (integral_congr_ae (ae_of_all _ fun _ ↦ by rw [hk, mul_assoc])).trans (integral_const_mul _ _)]
  exact mul_le_mul_of_nonneg_left hsp hc

private lemma integral_norm_newtonianKernel_mul_le {d : ℕ} (hd : 3 ≤ d)
    {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    ∫ y, ‖TauCeti.newtonianKernel d (x - y)‖ * |ρ y| ≤ potBound d ρ M := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact integral_norm_rpow_kernel_mul_le (s := 2 - (d : ℝ)) (kernel_const_nonneg hd)
    (by linarith) (by linarith) (by ring) (fun z ↦ by
      rw [Real.norm_eq_abs, TauCeti.newtonianKernel_def, abs_mul,
        abs_of_nonneg (kernel_const_nonneg hd), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    hρ hM x

private lemma abs_newtonianPotential_le_potBound {d : ℕ} (hd : 3 ≤ d)
    {ρ : E d → ℝ} (hρ_int : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    |newtonianPotential d ρ x| ≤ potBound d ρ M := by
  rw [newtonianPotential_def, abs_neg, convolution_lsmul_swap]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_mul_newtonianKernel_sub_of_L1_Linfty hd hρ_int hM x).norm
    (integrable_norm_newtonianKernel_mul hd hρ_int hM x) fun _ ↦ by simp [Real.norm_eq_abs]
    ).trans (integral_norm_newtonianKernel_mul_le hd hρ_int hM x))

private lemma integral_norm_newtonianForceKernel_mul_le {d : ℕ} (hd : 2 ≤ d)
    {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x : E d) :
    ∫ y, ‖newtonianForceKernel d (x - y)‖ * |ρ y| ≤ forceKernelBound d ρ M := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact integral_norm_rpow_kernel_mul_le (s := 1 - (d : ℝ)) (inv_mul_unitBall_nonneg d)
    (by linarith) (by linarith) (by ring) (fun z ↦ norm_newtonianForceKernel hd z) hρ hM x

private lemma integrable_prod_of_slice_bound {d : ℕ} {f : E d → E d → ℝ}
    {a : E d → ℝ} {b : E d → E d → ℝ} {C : ℝ}
    (hf_m : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume)) (ha : Integrable a)
    (hb_int : ∀ x, Integrable (b x)) (hb_le : ∀ x, ∫ y, b x y ≤ C)
    (hdom : ∀ x y, ‖f x y‖ ≤ |a x| * b x y) :
    Integrable (Function.uncurry f) (volume.prod volume) := by
  have hslice : ∀ᵐ x ∂volume, Integrable (f x) := hf_m.prodMk_left.mono fun x hx ↦
    ((hb_int x).const_mul |a x|).mono' hx (ae_of_all _ (hdom x))
  refine (integrable_prod_iff hf_m).mpr ⟨hslice,
    (ha.norm.const_mul C).mono' hf_m.norm.integral_prod_right' (hslice.mono fun x hfx ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (integral_mono hfx.norm ((hb_int x).const_mul |a x|) (hdom x)).trans
    ((integral_const_mul _ _).trans_le
      (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hb_le x) (abs_nonneg _)))

private lemma memLp_top_of_abs_le {d : ℕ} {ρ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ}
    (hM : ∀ y, |ρ y| ≤ M) : MemLp ρ ⊤ volume :=
  memLp_top_of_bound hρ.aestronglyMeasurable M (ae_of_all _ fun y ↦ by simpa using hM y)

private lemma integrable_newtonianPotential_mul {d : ℕ} (hd : 3 ≤ d) {σ τ : E d → ℝ}
    (hU : Continuous (newtonianPotential d σ)) (hσ : Integrable σ) {Mσ : ℝ}
    (hMσ : ∀ y, |σ y| ≤ Mσ) (hτ : Integrable τ) :
    Integrable (fun x ↦ newtonianPotential d σ x * τ x) :=
  hτ.bdd_mul hU.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_newtonianPotential_le_potBound hd hσ hMσ x)

private lemma inner_newtonianField_eq_integral {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ}
    (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) (x v : E d) :
    ⟪newtonianField d ρ x, v⟫ = ∫ y, ρ y * ⟪newtonianForceKernel d (x - y), v⟫ := by
  rw [newtonianField_def, real_inner_comm,
    ← integral_inner (integrable_smul_newtonianForceKernel hd hρ hM x) v]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [inner_smul_right, real_inner_comm v])

end NewtonianPotentialDef

/-! ### 2. Regularity, Poisson Equation, and Gradient -/

section RegularityAndGradient

/-- For `ρ ∈ C^k` with compact support, `newtonianPotential d ρ` is `C^k`. -/
theorem contDiff_newtonianPotential {d : ℕ} {k : ℕ∞} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ k ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ k (newtonianPotential d ρ) :=
  (TauCeti.contDiff_newtonianKernel_convolution hρ hc).neg

/-- **Poisson's equation**: for `d ≥ 3` and `ρ ∈ C_c^2`, `Δ (newtonianPotential d ρ) = ρ`. -/
theorem laplacian_newtonianPotential_eq {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 ρ) (hc : HasCompactSupport ρ) :
    Δ (newtonianPotential d ρ) = ρ := by
  rw [show newtonianPotential d ρ = -(TauCeti.newtonianKernel d ⋆ ρ) from rfl,
    InnerProductSpace.laplacian_neg,
    TauCeti.laplacian_newtonianKernel_convolution (by omega) (by omega) hρ hc, neg_neg]

private def potBump (d : ℕ) : ContDiffBump (0 : E d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def potNearKernel (d : ℕ) (z : E d) : ℝ := (potBump d) z * TauCeti.newtonianKernel d z

private def potFarKernel (d : ℕ) (z : E d) : ℝ := (1 - (potBump d) z) * TauCeti.newtonianKernel d z

private lemma potBump_zero_of_notMem {d : ℕ} {z : E d} (hz : z ∉ ball (0 : E d) 1) :
    (potBump d) z = 0 := (potBump d).zero_of_le_dist (by simpa [potBump, mem_ball] using hz)

private lemma potBump_one_nhds_zero (d : ℕ) : (potBump d : E d → ℝ) =ᶠ[𝓝 0] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by norm_num : ‖(0 : E d)‖ < 1 / 2))] with w hw using
      (potBump d).one_of_mem_closedBall
        (mem_closedBall_zero_iff.mpr (by simpa [potBump] using (mem_ball_zero_iff.mp hw).le))

private lemma integrable_potNearKernel {d : ℕ} (hd : 3 ≤ d) : Integrable (potNearKernel d) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let c := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹
  refine ((integrable_indicator_iff measurableSet_ball).mpr
    ((TauCeti.integrableOn_norm_rpow_ball (E := E d) (mu := volume) (s := 2 - (d : ℝ))
      (by rw [finrank_euclideanSpace_fin]; linarith) (R := 1)).const_mul c)).mono'
    ((potBump d).continuous.measurable.mul (measurable_newtonianKernel d)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : E d) 1
  · dsimp only [potNearKernel, c]; rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (potBump d).nonneg, TauCeti.newtonianKernel_def, abs_mul,
      abs_of_nonneg (kernel_const_nonneg hd), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_left (mul_nonneg (kernel_const_nonneg hd)
      (Real.rpow_nonneg (norm_nonneg _) _)) (potBump d).le_one
  · rw [Set.indicator_of_notMem hz]; simp [potNearKernel, potBump_zero_of_notMem hz]

private lemma contDiff_potFarKernel (d : ℕ) : ContDiff ℝ 2 (potFarKernel d) := by
  rw [contDiff_iff_contDiffAt]; intro z; rcases eq_or_ne z 0 with rfl | hz
  · exact contDiffAt_const.congr_of_eventuallyEq
      (by filter_upwards [potBump_one_nhds_zero d] with w hw; simp [potFarKernel, hw]; rfl)
  · exact ((contDiffAt_const (c := (1 : ℝ)).sub ((potBump d).contDiff (n := ⊤)).contDiffAt
      ).of_le (by simp)).mul (TauCeti.contDiffAt_newtonianKernel d hz)

private lemma norm_potFarKernel_bdd {d : ℕ} (hd : 3 ≤ d) :
    ∃ M₀ : ℝ, ∀ z : E d, |potFarKernel d z| ≤ M₀ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
    (contDiff_potFarKernel d).continuous.continuousOn
  refine ⟨max M₁ ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E d) 1; · exact (hM₁ z hz).trans (le_max_left _ _)
  · have hz1 : 1 ≤ ‖z‖ := le_of_not_ge (by simpa [mem_closedBall, dist_zero_right] using hz)
    rw [potFarKernel, potBump_zero_of_notMem (by simp [mem_ball]; linarith), sub_zero, one_mul,
      TauCeti.newtonianKernel_def, abs_mul, abs_of_nonneg (kernel_const_nonneg hd),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (mul_le_of_le_one_right (kernel_const_nonneg hd)
      (Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith))).trans (le_max_right _ _)

private lemma norm_fderiv_potFarKernel_bdd {d : ℕ} (hd : 3 ≤ d) :
    ∃ M₁ : ℝ, ∀ z : E d, ‖fderiv ℝ (potFarKernel d) z‖ ≤ M₁ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
    ((contDiff_potFarKernel d).continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max M₀ ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E d) 1; · exact (hM₀ z hz).trans (le_max_left _ _)
  · have hz1 : 1 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have heq : potFarKernel d =ᶠ[𝓝 z] TauCeti.newtonianKernel d := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
      simp [potFarKernel, potBump_zero_of_notMem (by simp [mem_ball]; linarith)]
    rw [heq.fderiv_eq]
    exact (TauCeti.norm_fderiv_newtonianKernel_le d (by omega) zero_lt_one hz1.le).trans
      (by simp only [Real.one_rpow, mul_one]; exact le_max_right _ _)

private lemma hasFDerivAt_potNear_convolution {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (x : E d) :
    HasFDerivAt (fun x' : E d ↦ ∫ z : E d, potNearKernel d z * ρ (x' - z))
      (∫ z : E d, potNearKernel d z • fderiv ℝ ρ (x - z)) x := by
  have hk := integrable_potNearKernel hd
  have hc (x' : E d) : AEStronglyMeasurable (fun z ↦ ρ (x' - z)) volume :=
    (hρ.continuous.comp (continuous_sub_left x')).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x' z ↦ potNearKernel d z * ρ (x' - z))
    (F' := fun x' z ↦ potNearKernel d z • fderiv ℝ ρ (x' - z))
    (bound := fun z ↦ ‖potNearKernel d z‖ * L) Filter.univ_mem
    (Eventually.of_forall fun x' ↦ hk.aestronglyMeasurable.mul (hc x'))
    ((hk.norm.const_mul (max M_inf 0)).mono' (hk.aestronglyMeasurable.mul (hc x))
      (ae_of_all _ fun _ ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (max M_inf 0)]
        exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (abs_nonneg _)))
    (hk.aestronglyMeasurable.smul ((hρ.continuous_fderiv one_ne_zero).comp
      (continuous_sub_left x)).aestronglyMeasurable)
    (ae_of_all _ fun _ _ _ ↦ (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)))
    (hk.norm.mul_const L) (ae_of_all _ fun z x' _ ↦
      (((hρ.differentiable one_ne_zero) (x' - z)).hasFDerivAt.comp x'
        ((hasFDerivAt_id x').sub_const z) |>.congr_fderiv (by ext v; simp)).const_mul _)

private lemma hasFDerivAt_potFar_convolution {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ_int : Integrable ρ) (x : E d) :
    HasFDerivAt (fun x' : E d ↦ ∫ y : E d, potFarKernel d (x' - y) * ρ y)
      (∫ y : E d, ρ y • fderiv ℝ (potFarKernel d) (x - y)) x := by
  obtain ⟨K₀, hK₀⟩ := norm_potFarKernel_bdd hd; obtain ⟨K₁, hK₁⟩ := norm_fderiv_potFarKernel_bdd hd
  have hd2 := (contDiff_potFarKernel d).differentiable (by norm_num)
  have hmc (x' : E d) : AEStronglyMeasurable (fun y ↦ potFarKernel d (x' - y)) volume :=
    (hd2.continuous.comp (continuous_sub_left x')).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x' y ↦ potFarKernel d (x' - y) * ρ y)
    (F' := fun x' y ↦ ρ y • fderiv ℝ (potFarKernel d) (x' - y))
    (bound := fun y ↦ K₁ * |ρ y|) Filter.univ_mem
    (Eventually.of_forall fun x' ↦ (hmc x').mul hρ_int.aestronglyMeasurable)
    ((hρ_int.norm.const_mul (max K₀ 0)).mono' ((hmc x).mul hρ_int.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hK₀ _).trans (le_max_left _ _)) (abs_nonneg _)))
    (hρ_int.aestronglyMeasurable.smul (((contDiff_potFarKernel d).continuous_fderiv
      (by norm_num)).comp (continuous_sub_left x)).aestronglyMeasurable)
    (ae_of_all _ fun _ _ _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm _ |ρ _|]
      exact mul_le_mul_of_nonneg_left (hK₁ _) (abs_nonneg _))
    (hρ_int.norm.const_mul K₁) (ae_of_all _ fun y x' _ ↦
      ((hd2 (x' - y)).hasFDerivAt.comp x' ((hasFDerivAt_id x').sub_const y) |>.congr_fderiv
        (by ext v; simp)).mul_const _)

private lemma fderiv_potFarKernel_apply (d : ℕ) (z v : E d) :
    fderiv ℝ (potFarKernel d) z v = -fderiv ℝ (potBump d) z v * TauCeti.newtonianKernel d z +
      (1 - (potBump d) z) * fderiv ℝ (TauCeti.newtonianKernel d) z v := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hb1 := potBump_one_nhds_zero d
    have h0 : potFarKernel d =ᶠ[𝓝 0] 0 := by filter_upwards [hb1] with w hw; simp [potFarKernel, hw]
    rw [h0.fderiv_eq, hb1.fderiv_eq, hb1.eq_of_nhds]; simp
  · have h1 := (hasFDerivAt_const (1 : ℝ) z).sub
      (((potBump d).contDiff (n := ⊤)).differentiable (by simp) z).hasFDerivAt
    have h2 :=
      ((TauCeti.contDiffAt_newtonianKernel d hz).differentiableAt (by norm_num)).hasFDerivAt
    rw [show potFarKernel d = ((fun _ ↦ (1 : ℝ)) - (potBump d : E d → ℝ)) *
        TauCeti.newtonianKernel d from rfl, (h1.mul h2).fderiv]; simp [smul_eq_mul]; ring

private lemma pot_fderiv_sum_eq_inner_newtonianField {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ) {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (x v : E d) :
    -((∫ z : E d, potNearKernel d z • fderiv ℝ ρ (x - z)) v +
      (∫ y : E d, ρ y • fderiv ℝ (potFarKernel d) (x - y)) v) = ⟪newtonianField d ρ x, v⟫ := by
  have hnear := integrable_potNearKernel hd; obtain ⟨K₁, hK₁⟩ := norm_fderiv_potFarKernel_bdd hd
  have h_int_near : Integrable (fun z : E d ↦ potNearKernel d z • fderiv ℝ ρ (x - z)) :=
    (hnear.norm.mul_const L).mono' (hnear.aestronglyMeasurable.smul
      ((hρ.continuous_fderiv one_ne_zero).comp (continuous_sub_left x)).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)))
  have h_int_far : Integrable (fun y : E d ↦ ρ y • fderiv ℝ (potFarKernel d) (x - y)) :=
    (hρ_int.norm.const_mul K₁).mono' (hρ_int.aestronglyMeasurable.smul
      (((contDiff_potFarKernel d).continuous_fderiv (by norm_num)).comp
        (continuous_sub_left x)).aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm _ |ρ _|]
      exact mul_le_mul_of_nonneg_left (hK₁ _) (abs_nonneg _))
  rw [ContinuousLinearMap.integral_apply h_int_near v,
    ContinuousLinearMap.integral_apply h_int_far v]
  let g : E d → ℝ := fun z ↦ (potBump d) z * ρ (x - z)
  have hg_cd : ContDiff ℝ 1 g :=
    (((potBump d).contDiff (n := ⊤)).of_le (by simp)).mul (hρ.comp (contDiff_const.sub contDiff_id))
  have hg_fd (z : E d) : fderiv ℝ g z v =
      fderiv ℝ (potBump d) z v * ρ (x - z) - (potBump d) z * fderiv ℝ ρ (x - z) v := by
    have h0 := ((((potBump d).contDiff (n := ⊤)).differentiable (by simp) z).hasFDerivAt.mul
      (((hρ.differentiable one_ne_zero) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z)))).fderiv
    change fderiv ℝ g z = _ at h0; rw [h0]; simp [smul_eq_mul]; ring
  have hibp := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg_cd
    (potBump d).hasCompactSupport.mul_right v
  have h1_int : Integrable (fun z : E d ↦
      TauCeti.newtonianKernel d z * (fderiv ℝ (potBump d) z v * ρ (x - z))) :=
    (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (((((potBump d).contDiff (n := ⊤)).continuous_fderiv (by simp)).clm_apply
        continuous_const).mul (hρ.continuous.comp (continuous_sub_left x)))
      (((potBump d).hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
        (g := fun A : E d →L[ℝ] ℝ ↦ A v) rfl |>.mul_right)
  rw [show (fun z : E d ↦ TauCeti.newtonianKernel d z * fderiv ℝ g z v) = fun z ↦
      TauCeti.newtonianKernel d z * (fderiv ℝ (potBump d) z v * ρ (x - z)) -
        potNearKernel d z * fderiv ℝ ρ (x - z) v from
      funext fun z ↦ by simp only [potNearKernel, hg_fd]; ring,
    integral_sub h1_int (by simpa [smul_apply, smul_eq_mul] using
      h_int_near.apply_continuousLinearMap v)] at hibp
  have hfar1 : Integrable (fun z : E d ↦
      ρ (x - z) * (-fderiv ℝ (potBump d) z v * TauCeti.newtonianKernel d z)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1_int.neg
  have hK : Integrable (fun z : E d ↦ ρ (x - z) * fderiv ℝ (potFarKernel d) z v) := by
    simpa only [smul_apply, smul_eq_mul, sub_sub_cancel] using
      (h_int_far.apply_continuousLinearMap v).comp_sub_left x
  have hfar2 : Integrable (fun z : E d ↦
      ρ (x - z) * ((1 - (potBump d) z) * fderiv ℝ (TauCeti.newtonianKernel d) z v)) :=
    (hK.sub hfar1).congr (ae_of_all _ fun _ ↦ by
      simp only [Pi.sub_apply, fderiv_potFarKernel_apply]; ring)
  have hnear2 : Integrable (fun z : E d ↦
      fderiv ℝ (TauCeti.newtonianKernel d) z v * ((potBump d) z * ρ (x - z))) := by
    simpa [smul_apply, smul_eq_mul, mul_comm] using
      ((TauCeti.locallyIntegrable_fderiv_newtonianKernel
        d).integrable_smul_left_of_hasCompactSupport ((potBump d).continuous.mul
          (hρ.continuous.comp (continuous_sub_left x)))
        (potBump d).hasCompactSupport.mul_right).apply_continuousLinearMap v
  have h_sum_eq : (∫ z : E d, potNearKernel d z * fderiv ℝ ρ (x - z) v) +
      (∫ y : E d, ρ y * fderiv ℝ (potFarKernel d) (x - y) v) =
      ∫ z : E d, fderiv ℝ (TauCeti.newtonianKernel d) z v * ρ (x - z) := by
    have hcancel : ∫ z : E d, ρ (x - z) * (-fderiv ℝ (potBump d) z v *
        TauCeti.newtonianKernel d z) =
        -∫ z : E d, TauCeti.newtonianKernel d z * (fderiv ℝ (potBump d) z v * ρ (x - z)) :=
      (integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans (integral_neg _)
    have hmerge : (∫ a : E d, fderiv ℝ (TauCeti.newtonianKernel d) a v *
          ((potBump d) a * ρ (x - a))) + ∫ a : E d, ρ (x - a) * ((1 - (potBump d) a) *
          fderiv ℝ (TauCeti.newtonianKernel d) a v) =
        ∫ z : E d, fderiv ℝ (TauCeti.newtonianKernel d) z v * ρ (x - z) := by
      rw [← integral_add hnear2 hfar2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    rw [show ∫ y : E d, ρ y * fderiv ℝ (potFarKernel d) (x - y) v =
        ∫ z : E d, ρ (x - z) * fderiv ℝ (potFarKernel d) z v from by
      simpa only [sub_sub_cancel] using (integral_sub_left_eq_self
        (fun y : E d ↦ ρ y * fderiv ℝ (potFarKernel d) (x - y) v) volume x).symm]
    simp_rw [fderiv_potFarKernel_apply, mul_add]; rw [integral_add hfar1 hfar2]
    linarith only [hibp, hcancel, hmerge]
  rw [show -((∫ z : E d, (potNearKernel d z • fderiv ℝ ρ (x - z)) v) +
      ∫ y : E d, (ρ y • fderiv ℝ (potFarKernel d) (x - y)) v) =
      -∫ z : E d, fderiv ℝ (TauCeti.newtonianKernel d) z v * ρ (x - z) from by
    simp only [smul_apply, smul_eq_mul]; rw [h_sum_eq],
    show ∫ z : E d, fderiv ℝ (TauCeti.newtonianKernel d) z v * ρ (x - z) =
      ∫ y : E d, fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v * ρ y from by
    simpa only [sub_sub_cancel] using (integral_sub_left_eq_self
      (fun y : E d ↦ fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v * ρ y) volume x),
    inner_newtonianField_eq_integral (by omega) hρ_int hM x v, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [inner_newtonianForceKernel_eq_neg_fderiv_newtonianKernel (by omega)]; ring)

/-- Fréchet derivative of `newtonianPotential d ρ` (`d ≥ 3`, `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1`). -/
theorem hasFDerivAt_newtonianPotential_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (newtonianPotential d ρ) (innerSL ℝ (newtonianField d ρ x)) x := by
  obtain ⟨K₀, hK₀⟩ := norm_potFarKernel_bdd hd
  have hm := (potBump d).continuous.measurable.mul (measurable_newtonianKernel d)
  have hd2 := (contDiff_potFarKernel d).differentiable (by norm_num)
  have heq (x' : E d) : -((∫ z : E d, potNearKernel d z * ρ (x' - z)) +
      ∫ y : E d, potFarKernel d (x' - y) * ρ y) = newtonianPotential d ρ x' := by
    have h1 : Integrable (fun y : E d ↦ potNearKernel d (x' - y) * ρ y) :=
      (integrable_mul_newtonianKernel_sub_of_L1_Linfty hd hρ_int hM x').mono
        ((hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hρ_int.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
        simp only [Real.norm_eq_abs, abs_mul, potNearKernel, abs_of_nonneg (potBump d).nonneg]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (abs_nonneg _) (potBump d).le_one) (abs_nonneg _))
    have h2 : Integrable (fun y : E d ↦ potFarKernel d (x' - y) * ρ y) :=
      (hρ_int.norm.const_mul (max K₀ 0)).mono' ((hd2.continuous.comp
        (continuous_sub_left x')).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hK₀ _).trans (le_max_left _ _)) (abs_nonneg _))
    rw [newtonianPotential_def, convolution_lsmul_swap, show ∫ z : E d, potNearKernel d z *
        ρ (x' - z) = ∫ y : E d, potNearKernel d (x' - y) * ρ y from by
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : E d ↦ potNearKernel d (x' - y) * ρ y) volume x', ← integral_add h1 h2]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp only [potNearKernel, potFarKernel, smul_eq_mul]; ring)
  refine (((hasFDerivAt_potNear_convolution hd hρ hM hL x).add
    (hasFDerivAt_potFar_convolution hd hρ_int x)).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun x' ↦ (heq x').symm)).congr_fderiv ?_
  ext v; rw [neg_apply, add_apply, innerSL_apply_apply]
  exact pot_fderiv_sum_eq_inner_newtonianField hd hρ hρ_int hM hL x v

/-- Directional derivative `D(newtonianPotential d ρ)(x)(v) = ⟪E_d[ρ](x), v⟫`. -/
theorem fderiv_newtonianPotential_apply_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (newtonianPotential d ρ) x v = ⟪newtonianField d ρ x, v⟫ := by
  rw [(hasFDerivAt_newtonianPotential_of_integrable hd hρ hρ_int hM hL x).fderiv,
    innerSL_apply_apply]

/-- Gradient identity `∇(newtonianPotential d ρ) = E_d[ρ]` (`d ≥ 3`, `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1`). -/
theorem gradient_newtonianPotential_eq_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) :
    ∇ (newtonianPotential d ρ) = newtonianField d ρ := by
  ext1 x; rw [gradient, (hasFDerivAt_newtonianPotential_of_integrable hd hρ hρ_int hM hL x).fderiv,
    (InnerProductSpace.toDual ℝ (E d)).symm_apply_eq]; ext v; simp

/-- `C^1` regularity of `newtonianPotential d ρ` (`d ≥ 3`, `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1`). -/
theorem contDiff_newtonianPotential_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) :
    ContDiff ℝ 1 (newtonianPotential d ρ) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦
    (hasFDerivAt_newtonianPotential_of_integrable hd hρ hρ_int hM hL x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (newtonianPotential d ρ) = fun x ↦ innerSL ℝ (newtonianField d ρ x) from
    funext fun x ↦ (hasFDerivAt_newtonianPotential_of_integrable hd hρ hρ_int hM hL x).fderiv]
  exact (innerSL ℝ (E := E d)).continuous.comp (differentiable_newtonianField (by omega)
    (hρ.differentiable one_ne_zero) hρ_int hM hL).continuous

private lemma integrable_and_bounds_of_contDiff_hasCompactSupport {d : ℕ} {ρ : E d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    Integrable ρ ∧ (∃ M_inf, ∀ y, |ρ y| ≤ M_inf) ∧ (∃ L, ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) := by
  obtain ⟨M, hM⟩ := hρ.continuous.bounded_above_of_compact_support hc
  exact ⟨hρ.continuous.integrable_of_hasCompactSupport hc,
    ⟨M, fun y ↦ by simpa [Real.norm_eq_abs] using hM y⟩,
    (hρ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv ℝ)⟩

/-- Fréchet derivative of `newtonianPotential d ρ` for `d ≥ 3` and `ρ ∈ C_c^1(ℝ^d)`. -/
theorem hasFDerivAt_newtonianPotential {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (newtonianPotential d ρ) (innerSL ℝ (newtonianField d ρ x)) x := by
  obtain ⟨h1, ⟨M, hM⟩, ⟨L, hL⟩⟩ := integrable_and_bounds_of_contDiff_hasCompactSupport hρ hc
  exact hasFDerivAt_newtonianPotential_of_integrable hd hρ h1 hM hL x

/-- Directional derivative `D(newtonianPotential d ρ)(x)(v) = ⟪E_d[ρ](x), v⟫` for `d ≥ 3`,
`ρ ∈ C_c^1`. -/
theorem fderiv_newtonianPotential_apply {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (newtonianPotential d ρ) x v = ⟪newtonianField d ρ x, v⟫ := by
  rw [(hasFDerivAt_newtonianPotential hd hρ hc x).fderiv, innerSL_apply_apply]

/-- Gradient identity `∇(newtonianPotential d ρ) = newtonianField d ρ` (`d ≥ 3`, `ρ ∈ C_c^1`). -/
theorem gradient_newtonianPotential_eq {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    ∇ (newtonianPotential d ρ) = newtonianField d ρ := by
  obtain ⟨h1, ⟨M, hM⟩, ⟨L, hL⟩⟩ := integrable_and_bounds_of_contDiff_hasCompactSupport hρ hc
  exact gradient_newtonianPotential_eq_of_integrable hd hρ h1 hM hL

end RegularityAndGradient

/-! ### 3. Decay Bounds and $L^2$ Energy -/

section DecayAndEnergy

/-- Decay of `newtonianPotential d ρ` off `closedBall 0 R` (`d ≥ 3`). -/
theorem abs_newtonianPotential_le_of_support {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ) {R : ℝ}
    (hR : Function.support ρ ⊆ closedBall 0 R) {x : EuclideanSpace ℝ (Fin d)} (hx : R < ‖x‖) :
    |newtonianPotential d ρ x| ≤
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (‖x‖ - R) ^ (2 - (d : ℝ)) * ∫ t, |ρ t| := by
  let _ := hρ; rw [newtonianPotential_def, abs_neg]
  simpa only [Real.norm_eq_abs] using TauCeti.norm_newtonianKernel_convolution_le hd hR hx

/-- Decay of `newtonianField d ρ` off `closedBall 0 R` (`d ≥ 2`). -/
theorem norm_newtonianField_le_of_support {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ) {R : ℝ}
    (hR : Function.support ρ ⊆ closedBall 0 R) {x : EuclideanSpace ℝ (Fin d)} (hx : R < ‖x‖) :
    ‖newtonianField d ρ x‖ ≤
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (‖x‖ - R) ^ (1 - (d : ℝ)) * ∫ t, |ρ t| := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdom (y : E d) : |ρ y| * ‖x - y‖ ^ (1 - (d : ℝ)) ≤ (‖x‖ - R) ^ (1 - (d : ℝ)) * |ρ y| := by
    by_cases hy : ρ y = 0; · simp [hy]
    · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy); rw [mul_comm |ρ y|]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx)
        (by linarith [norm_sub_norm_le x y]) (by linarith : 1 - (d : ℝ) ≤ 0)) (abs_nonneg _)
  have hint : Integrable (fun y ↦ |ρ y| * ‖x - y‖ ^ (1 - (d : ℝ))) :=
    (hρ.norm.const_mul _).mono' (hρ.norm.aestronglyMeasurable.mul
      ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _
        ).aestronglyMeasurable) (ae_of_all _ fun y ↦
      (Real.norm_of_nonneg (by positivity)).trans_le (hdom y))
  refine (norm_newtonianField_le_integral hd hint).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((integral_mono hint (hρ.norm.const_mul _)
    hdom).trans_eq (integral_const_mul _ _)) (inv_mul_unitBall_nonneg d)

private lemma ae_norm_le_of_memLp_top {d : ℕ} {ρ : E d → ℝ} (hρinf : MemLp ρ ⊤ volume) :
    ∀ᵐ y ∂volume, |ρ y| ≤ (eLpNorm ρ ⊤ volume).toReal := by
  have hle := ae_le_eLpNormEssSup (f := ρ) (μ := volume)
  rw [← eLpNorm_exponent_top hρinf.aestronglyMeasurable] at hle; exact hle.mono fun _ hy ↦ by
    simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hρinf.eLpNorm_ne_top hy

private lemma exists_bdd_integrable_ae_eq {d : ℕ} {ρ : E d → ℝ}
    (hρ1 : MemLp ρ 1 volume) (hρinf : MemLp ρ ⊤ volume) :
    ∃ ρ₀ : E d → ℝ, ∃ M ≥ 0, ρ =ᵐ[volume] ρ₀ ∧ Integrable ρ₀ ∧ ∀ y, |ρ₀ y| ≤ M := by
  let M := (eLpNorm ρ ⊤ volume).toReal; let ρ₀ : E d → ℝ := fun y ↦ if |ρ y| ≤ M then ρ y else 0
  have hρ_ae : ρ =ᵐ[volume] ρ₀ := (ae_norm_le_of_memLp_top hρinf).mono fun y hy ↦ by
    dsimp only [ρ₀]; split_ifs with h <;> simp_all
  refine ⟨ρ₀, max M 0, le_max_right _ _, hρ_ae, (memLp_one_iff_integrable.mp hρ1).congr hρ_ae,
    fun y ↦ by dsimp only [ρ₀]; split_ifs with h; exacts [h.trans (le_max_left _ _), by simp]⟩

private lemma memLp_rpow_kernel_convolution {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {k : E d → F} (hk_m : Measurable k) {c s p : ℝ} (hc : 0 ≤ c)
    (hp1 : 1 ≤ p) (hs1 : -(d : ℝ) < s) (hs2 : s * p < -(d : ℝ))
    (hk_norm : ∀ z, ‖k z‖ = c * ‖z‖ ^ s) {ρ : E d → ℝ} (hρ1 : MemLp ρ 1 volume)
    (hρinf : MemLp ρ ⊤ volume) (hint : ∀ {σ : E d → ℝ} {Mσ : ℝ}, Integrable σ →
      (∀ y, |σ y| ≤ Mσ) → ∀ x, Integrable (fun y ↦ ‖k (x - y)‖ * |σ y|)) :
    MemLp (fun x : E d ↦ ∫ y : E d, ρ y • k (x - y)) (ENNReal.ofReal p) volume := by
  have := nontrivial_E hd; have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let S : Set (E d) := closedBall 0 1; let k₁ := S.indicator k; let k₂ := Sᶜ.indicator k
  have hk₁_int : Integrable k₁ := ((integrable_indicator_iff measurableSet_ball).mpr
    ((TauCeti.integrableOn_norm_rpow_ball (E := E d) (mu := volume) (s := s)
      (by rw [finrank_euclideanSpace_fin]; exact hs1) (R := 2)).const_mul c)).mono'
    (hk_m.indicator measurableSet_closedBall).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      dsimp only [k₁]; by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem
          (closedBall_subset_ball (by norm_num) hz), hk_norm z]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by
          positivity) z)
  have hk₂_mem : MemLp k₂ (ENNReal.ofReal p) volume :=
    (integrable_norm_rpow_iff (hk_m.indicator measurableSet_closedBall.compl).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp <| by
    rw [ENNReal.toReal_ofReal hp_pos.le]
    exact (((integrable_indicator_iff measurableSet_closedBall.compl).mpr
      (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E d) (mu := volume)
        zero_lt_one).mpr (by rw [finrank_euclideanSpace_fin]; exact hs2)).const_mul (c ^ p))).mono'
      ((hk_m.indicator measurableSet_closedBall.compl).norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hz : z ∈ Sᶜ
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hk_norm z,
            Real.mul_rpow hc (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero,
            Real.zero_rpow hp_pos.ne']))
  obtain ⟨ρ₀, M, _, hρ_ae, hρ₀_int, hρ₀_bdd⟩ := exists_bdd_integrable_ae_eq hρ1 hρinf
  have hρ₀_p :=
    (hρ1.of_le_of_le hρinf one_ne_zero (ENNReal.one_le_ofReal.mpr hp1) le_top).ae_eq hρ_ae
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hconv1 := (Lp.memLp (TauCeti.convolutionLp ENNReal.ofReal_ne_top (fun z ↦ ‖k₁ z‖) volume
    (hρ₀_p.norm.toLp (fun y ↦ |ρ₀ y|)))).ae_eq
    (TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofReal_ne_top hk₁_int.norm hρ₀_p.norm)
  have hconv2 := (Lp.memLp (TauCeti.convolutionLp ENNReal.ofReal_ne_top ρ₀ volume
    (hk₂_mem.toLp k₂))).ae_eq
    (TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofReal_ne_top hρ₀_int hk₂_mem)
  have h_ind_int (T : Set (E d)) (hT : MeasurableSet T) (x : E d) :
      Integrable (fun y ↦ ρ₀ y • T.indicator k (x - y)) :=
    (hint hρ₀_int hρ₀_bdd x).mono' (hρ₀_int.aestronglyMeasurable.smul ((hk_m.indicator hT).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm |ρ₀ y|]
      exact mul_le_mul_of_nonneg_right (by by_cases hz : x - y ∈ T <;> simp [hz, norm_nonneg])
        (abs_nonneg _))
  have h1 : MemLp (fun x : E d ↦ ∫ y : E d, ρ₀ y • k₁ (x - y)) (ENNReal.ofReal p) volume :=
    hconv1.mono' (AEStronglyMeasurable.integral_prod_right'
      (f := fun z : E d × E d ↦ ρ₀ z.2 • k₁ (z.1 - z.2)) (hρ₀_int.aestronglyMeasurable.comp_snd.smul
        ((hk_m.indicator measurableSet_closedBall).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable)) (ae_of_all _ fun x ↦ by
      rw [convolution_lsmul]; simp_rw [smul_eq_mul, Real.norm_eq_abs]
      rw [show ∫ z : E d, ‖k₁ z‖ * |ρ₀ (x - z)| = ∫ y : E d, |ρ₀ y| * ‖k₁ (x - y)‖ from by
        rw [← integral_sub_left_eq_self (fun y : E d ↦ |ρ₀ y| * ‖k₁ (x - y)‖) volume x]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [sub_sub_cancel, mul_comm])]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [norm_smul, Real.norm_eq_abs])))
  have h2 : MemLp (fun x : E d ↦ ∫ y : E d, ρ₀ y • k₂ (x - y)) (ENNReal.ofReal p) volume := by
    rwa [show (ρ₀ ⋆ k₂) = fun x : E d ↦ ∫ y : E d, ρ₀ y • k₂ (x - y) from
      funext fun _ ↦ convolution_lsmul] at hconv2
  rw [show (fun x : E d ↦ ∫ y : E d, ρ y • k (x - y)) = (fun x ↦ ∫ y : E d, ρ₀ y • k₁ (x - y)) +
      fun x ↦ ∫ y : E d, ρ₀ y • k₂ (x - y) from funext fun x ↦
    (integral_congr_ae (hρ_ae.mono fun y hy ↦ congrArg (· • k (x - y)) hy)).trans (by
      simp_rw [show ∀ z, k z = k₁ z + k₂ z from fun z ↦ by
        dsimp only [k₁, k₂]; by_cases hz : z ∈ S <;> simp [hz], smul_add]
      exact integral_add (h_ind_int S measurableSet_closedBall x)
        (h_ind_int Sᶜ measurableSet_closedBall.compl x))]
  exact h1.add h2

/-- **$L^2$ energy finiteness** (`d ≥ 3`): `newtonianField d ρ ∈ L^2` for `ρ ∈ L^1 ∩ L^∞`. -/
theorem memLp_two_newtonianField {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ1 : MemLp ρ 1 volume) (hρinf : MemLp ρ ⊤ volume) : MemLp (newtonianField d ρ) 2 volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [show newtonianField d ρ = fun x ↦ ∫ y, ρ y • newtonianForceKernel d (x - y) from
    funext (newtonianField_def d ρ)]
  simpa only [ENNReal.ofReal_ofNat] using memLp_rpow_kernel_convolution (by omega)
    (measurable_newtonianForceKernel d) (inv_mul_unitBall_nonneg d) (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith) (by linarith) (norm_newtonianForceKernel (by omega)) hρ1 hρinf
    (fun hσ hM x ↦ integrable_norm_newtonianForceKernel_mul (by omega) hσ hM x)

/-- Specialization of `memLp_two_newtonianField` to compactly supported continuous densities. -/
theorem memLp_two_newtonianField_of_hasCompactSupport {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    MemLp (newtonianField d ρ) 2 volume := by
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hc
  exact memLp_two_newtonianField hd (memLp_one_iff_integrable.mpr
    (hρ.integrable_of_hasCompactSupport hc))
    (memLp_top_of_bound hρ.aestronglyMeasurable M (ae_of_all _ hM))

private lemma memLp_newtonianPotential {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ_int : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M) :
    MemLp (newtonianPotential d ρ) (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  let p : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have hk_norm (z : E d) : ‖TauCeti.newtonianKernel d z‖ =
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : E d) 1))⁻¹ * ‖z‖ ^ (2 - (d : ℝ)) := by
    rw [Real.norm_eq_abs, TauCeti.newtonianKernel_def, abs_mul,
      abs_of_nonneg (kernel_const_nonneg hd), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hconv := memLp_rpow_kernel_convolution (p := p) (by omega) (measurable_newtonianKernel d)
    (kernel_const_nonneg hd) (by rw [le_div_iff₀ hd2_pos]; linarith) (by linarith) (by
      rw [show (2 - (d : ℝ)) * p = -(2 * (d : ℝ)) by dsimp only [p]; field_simp [hd2_pos.ne']; ring]
      linarith) hk_norm (memLp_one_iff_integrable.mpr hρ_int) (memLp_top_of_abs_le hρ_int hM)
    (fun hσ hMσ x ↦ integrable_norm_newtonianKernel_mul hd hσ hMσ x)
  rw [show newtonianPotential d ρ = -fun x : E d ↦ ∫ y, ρ y • TauCeti.newtonianKernel d (x - y)
    from funext fun x ↦ by simp [newtonianPotential_def, convolution_lsmul_swap, mul_comm (ρ _)]]
  exact hconv.neg

end DecayAndEnergy

/-! ### 4. Antisymmetric Virial Pairing and Energy Symmetry -/

section VirialPairing

private def virialBump (d : ℕ) : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def virialCutoff (d n : ℕ) (x : E d) : ℝ := (virialBump d) (((n : ℝ) + 1)⁻¹ • x)

private lemma contDiff_virialCutoff (d n : ℕ) : ContDiff ℝ 2 (virialCutoff d n) :=
  (((virialBump d).contDiff (n := ⊤)).of_le (by simp)).comp (contDiff_id.const_smul _)

private lemma hasCompactSupport_virialCutoff (d n : ℕ) : HasCompactSupport (virialCutoff d n) :=
  (virialBump d).hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

private lemma virialCutoff_eq_one_nhds {d : ℕ} {R : ℝ} (hR : 0 < R) {x : E d} (hx : ‖x‖ < R) :
    (fun y : E d ↦ (virialBump d) (R⁻¹ • y)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
  refine (virialBump d).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR]
  simpa [virialBump] using (mem_ball_zero_iff.mp hy).le

private lemma tendsto_virialCutoff_one {d : ℕ} (x : E d) :
    Tendsto (fun n : ℕ ↦ virialCutoff d n x) atTop (𝓝 1) := by
  obtain ⟨N, _⟩ := exists_nat_gt ‖x‖
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
    (virialCutoff_eq_one_nhds (by positivity)
      (by linarith [show (N : ℝ) ≤ n from by exact_mod_cast hn])).eq_of_nhds

private lemma tendsto_integral_virialCutoff_mul {d : ℕ} {f : E d → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ ↦ ∫ x : E d, virialCutoff d n x * f x) atTop (𝓝 (∫ x : E d, f x)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ (contDiff_virialCutoff d n).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hf.norm (fun n ↦ ae_of_all _ fun x ↦ by
      dsimp only [virialCutoff]; rw [norm_mul, Real.norm_of_nonneg (virialBump d).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (virialBump d).le_one)
    (ae_of_all _ fun x ↦ by simpa only [one_mul] using (tendsto_virialCutoff_one x).mul_const _)

private lemma tendsto_setLIntegral_compl_ball_sq {d : ℕ} {f : E d → E d} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x in (ball (0 : E d) ((n : ℝ) + 1))ᶜ, ‖f x‖ₑ ^ (2 : ℝ))
      atTop (𝓝 0) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
    (F := fun n (x : E d) ↦ ((ball (0 : E d) ((n : ℝ) + 1))ᶜ).indicator (fun x ↦ ‖f x‖ ^ 2) x)
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ hsq.aestronglyMeasurable.indicator measurableSet_ball.compl)
    hsq (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      by_cases hx : x ∈ (ball (0 : E d) ((n : ℝ) + 1))ᶜ <;> simp [hx]) (ae_of_all _ fun x ↦ by
      obtain ⟨N, _⟩ := exists_nat_gt ‖x‖
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        simp [show x ∈ ball (0 : E d) ((n : ℝ) + 1) from by
          rw [mem_ball_zero_iff]; linarith [show (N : ℝ) ≤ n from by exact_mod_cast hn]])
  rw [integral_zero] at hlim
  simp_rw [show ∀ n : ℕ, ∫⁻ x in (ball (0 : E d) ((n : ℝ) + 1))ᶜ, ‖f x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ((ball (0 : E d) ((n : ℝ) + 1))ᶜ).indicator (fun x ↦ ‖f x‖ ^ 2) x)
      from fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hsq.indicator measurableSet_ball.compl)
        (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
      ← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ (ball (0 : E d) ((n : ℝ) + 1))ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · simp [hx]]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hlim

private lemma lintegral_gradient_virialCutoff_rpow {d n : ℕ} (hd : 1 ≤ d) :
    ∫⁻ x : E d, ‖gradient (virialCutoff d n) x‖ₑ ^ (d : ℝ) =
      ∫⁻ y : E d, ‖gradient (virialBump d) y‖ₑ ^ (d : ℝ) := by
  let R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
  have hb_cd := (virialBump d).contDiff (n := ⊤)
  have hint_b : Integrable (fun y : E d ↦ ‖fderiv ℝ (virialBump d) y‖ ^ d) :=
    ((hb_cd.continuous_fderiv (by simp)).norm.pow d).integrable_of_hasCompactSupport
      (((virialBump d).hasCompactSupport.fderiv ℝ).norm.comp_left (zero_pow (by omega)))
  simp_rw [show ∀ x : E d, ‖gradient (virialCutoff d n) x‖ₑ ^ (d : ℝ) =
      ENNReal.ofReal ((R⁻¹) ^ d * ‖fderiv ℝ (virialBump d) (R⁻¹ • x)‖ ^ d) from fun x ↦ by
    have hfd : HasFDerivAt (virialCutoff d n) (R⁻¹ • fderiv ℝ (virialBump d) (R⁻¹ • x)) x :=
      ((hb_cd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)).congr_fderiv (by ext v; simp)
    rw [gradient, ← ofReal_norm, LinearIsometryEquiv.norm_map, hfd.fderiv, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hR, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (Nat.cast_nonneg d), Real.rpow_natCast, mul_pow],
    show ∀ y : E d, ‖gradient (virialBump d) y‖ₑ ^ (d : ℝ) =
      ENNReal.ofReal (‖fderiv ℝ (virialBump d) y‖ ^ d) from fun y ↦ by
    rw [gradient, ← ofReal_norm, LinearIsometryEquiv.norm_map,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg d), Real.rpow_natCast]]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hint_b.comp_smul (inv_ne_zero hR.ne')).const_mul _)
      (ae_of_all _ fun _ ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ by positivity)]
  congr 1; rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun y : E d ↦ ‖fderiv ℝ (virialBump d) y‖ ^ d) R⁻¹, finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (inv_ne_zero hR.ne')), one_mul]; positivity

private lemma tendsto_virialCutoff_remainder_zero {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ) {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (hE_L2 : MemLp (newtonianField d ρ) 2 volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : E d, newtonianPotential d ρ x *
      ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫) atTop (𝓝 0) := by
  have := nontrivial_E (d := d) (by omega); have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  have hU_cd := contDiff_newtonianPotential_of_integrable hd hρ_cd hρ_int hM hL
  let B (n : ℕ) : Set (E d) := (ball 0 ((n : ℝ) + 1))ᶜ
  let G_const : ℝ≥0∞ := ((∫⁻ x : E d, ‖newtonianPotential d ρ x‖ₑ ^
    (2 * (d : ℝ) / ((d : ℝ) - 2))) ^ (((d : ℝ) - 2) / (2 * (d : ℝ)))) ^ (2 : ℝ) *
    ((∫⁻ y : E d, ‖gradient (virialBump d) y‖ₑ ^ (d : ℝ)) ^ (2 / (d : ℝ)))
  have hU_lt : ∫⁻ x : E d, ‖newtonianPotential d ρ x‖ₑ ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) < ⊤ := by
    have hne := (memLp_newtonianPotential hd hρ_int hM).eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top hU_cd.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity)] at hne
    exact lt_top_iff_ne_top.mpr fun ht ↦ hne (by rw [ht, ENNReal.top_rpow_of_pos (by positivity)])
  have hG_lt : ∫⁻ y : E d, ‖gradient (virialBump d) y‖ₑ ^ (d : ℝ) < ⊤ := by
    have hcs : Integrable (fun y : E d ↦ ‖gradient (virialBump d) y‖ ^ d) :=
      ((((virialBump d).contDiff (n := ⊤)).continuous_gradient (by simp)).norm.pow d
        ).integrable_of_hasCompactSupport
          ((virialBump d).hasCompactSupport.gradient.norm.comp_left (zero_pow (by omega)))
    rw [show (fun y : E d ↦ ‖gradient (virialBump d) y‖ₑ ^ (d : ℝ)) =
        fun y ↦ ENNReal.ofReal (‖gradient (virialBump d) y‖ ^ d) from funext fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg d),
        Real.rpow_natCast]]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mp
      hcs.hasFiniteIntegral
  have hG_ne_top : G_const ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg two_pos.le (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) hU_lt.ne)) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hG_lt.ne))
  have hbound (n : ℕ) : ‖∫ x : E d, newtonianPotential d ρ x *
      ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫‖ₑ ≤
      (∫⁻ x in B n, ‖newtonianField d ρ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        G_const ^ (1 / (2 : ℝ)) := by
    have h1 : ‖∫ x : E d, newtonianPotential d ρ x *
        ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫‖ₑ ≤
        ∫⁻ x : E d, ((B n).indicator (fun y ↦ ‖newtonianField d ρ y‖ₑ) x) *
          (‖newtonianPotential d ρ x‖ₑ * ‖gradient (virialCutoff d n) x‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
      by_cases hx : ‖x‖ < (n : ℝ) + 1
      · simp [show gradient (virialCutoff d n) x = 0 from by
          rw [gradient, show virialCutoff d n = fun y : E d ↦ (virialBump d) (((n : ℝ) + 1)⁻¹ • y)
            from rfl, (virialCutoff_eq_one_nhds (by positivity) hx).fderiv_eq]; simp]
      · rw [Set.indicator_of_mem (by simpa [B, mem_ball_zero_iff] using hx), eNorm_mul,
          ← ofReal_norm, Real.norm_eq_abs, ← mul_assoc, mul_comm ‖newtonianField d ρ x‖ₑ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le; rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)).trans_eq
          (by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm])
    have hg_m := ((contDiff_virialCutoff d n).continuous_gradient
      (by norm_num)).aestronglyMeasurable (μ := volume)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
      (hE_L2.aestronglyMeasurable.eNorm.indicator
        (measurableSet_ball : MeasurableSet (ball (0 : E d) ((n : ℝ) + 1))).compl)
      (hU_cd.continuous.aestronglyMeasurable.eNorm.mul hg_m.eNorm)
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.holderConjugate_iff.mpr
        ⟨by rw [one_lt_div hd2_pos]; linarith, by field_simp [hd2_pos.ne']; ring⟩ :
        ((d : ℝ) / ((d : ℝ) - 2)).HolderConjugate ((d : ℝ) / 2))
      (hU_cd.continuous.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)) (hg_m.eNorm.pow_const (2 : ℝ))
    refine h1.trans (h2.trans ?_)
    rw [show ∫⁻ x : E d, ((B n).indicator (fun y ↦ ‖newtonianField d ρ y‖ₑ) x) ^ (2 : ℝ) =
        ∫⁻ x in B n, ‖newtonianField d ρ x‖ₑ ^ (2 : ℝ) from by
      rw [← lintegral_indicator measurableSet_ball.compl]
      exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ B n <;> simp [B, hx, ENNReal.zero_rpow_of_pos two_pos]),
      show (∫⁻ a : E d, ((fun x ↦ ‖newtonianPotential d ρ x‖ₑ) *
        fun x ↦ ‖gradient (virialCutoff d n) x‖ₑ) a ^ (2 : ℝ)) =
        ∫⁻ a : E d, ((fun x ↦ ‖newtonianPotential d ρ x‖ₑ ^ (2 : ℝ)) *
          fun x ↦ ‖gradient (virialCutoff d n) x‖ₑ ^ (2 : ℝ)) a from
      lintegral_congr_ae (ae_of_all _ fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ two_pos.le)]
    gcongr; refine h3.trans_eq ?_; dsimp only [G_const]; simp_rw [← ENNReal.rpow_mul, one_div_div]
    rw [show (2 : ℝ) * ((d : ℝ) / 2) = d by ring,
      lintegral_gradient_virialCutoff_rpow (d := d) (by omega),
      show ((d : ℝ) - 2) / (d : ℝ) = ((d : ℝ) - 2) / (2 * (d : ℝ)) * 2 by
        field_simp [show (d : ℝ) ≠ 0 by linarith],
      show (2 : ℝ) * ((d : ℝ) / ((d : ℝ) - 2)) = 2 * d / (d - 2) by ring]
  have htl := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp
    (tendsto_setLIntegral_compl_ball_sq hE_L2)
  rw [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity)] at htl
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa only [zero_mul] using
          ENNReal.Tendsto.mul_const htl (Or.inr hG_ne_top)) (fun _ ↦ zero_le) hbound))

/-- **Newtonian energy symmetry** (`d ≥ 3`) for `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1`. -/
theorem integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable {d : ℕ}
    (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρ_int : Integrable ρ) {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) :
    ∫ x, newtonianPotential d ρ x * ρ x = -∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  have := nontrivial_E (d := d) (by omega)
  have hE_L2 := memLp_two_newtonianField hd (memLp_one_iff_integrable.mpr hρ_int)
    (memLp_top_of_abs_le hρ_int hM)
  have hE_sq := (memLp_two_iff_integrable_sq_norm hE_L2.aestronglyMeasurable).mp hE_L2
  have hU_cd := contDiff_newtonianPotential_of_integrable hd hρ hρ_int hM hL
  have hibp (n : ℕ) : (∫ x : E d, virialCutoff d n x * ‖newtonianField d ρ x‖ ^ 2) +
      ∫ x : E d, newtonianPotential d ρ x * ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫ =
      -∫ x : E d, ρ x * (virialCutoff d n x * newtonianPotential d ρ x) := by
    let φ : E d → ℝ := fun x ↦ virialCutoff d n x * newtonianPotential d ρ x
    have hφ_cd : ContDiff ℝ 1 φ := ((contDiff_virialCutoff d n).of_le (by simp)).mul hU_cd
    have hφ_cs : HasCompactSupport φ := (hasCompactSupport_virialCutoff d n).mul_right
    have hgreen := integral_inner_newtonianField_gradient_eq_neg_integral_mul (by omega)
      (hρ.differentiable one_ne_zero) hρ_int hM hL (hφ_cd.differentiable one_ne_zero)
      (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs)
      ((hφ_cd.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
        (hφ_cs.fderiv ℝ).norm)
    have hgrad_φ (x : E d) : gradient φ x = virialCutoff d n x • newtonianField d ρ x +
        newtonianPotential d ρ x • gradient (virialCutoff d n) x := by
      change gradient (virialCutoff d n * newtonianPotential d ρ) x = _
      rw [((((contDiff_virialCutoff d n).differentiable (by norm_num) x).hasFDerivAt.mul
        (hU_cd.differentiable one_ne_zero x).hasFDerivAt)).hasGradientAt.gradient]
      simp only [gradient, map_add, map_smul, show (InnerProductSpace.toDual ℝ (E d)).symm
        (fderiv ℝ (newtonianPotential d ρ) x) = newtonianField d ρ x from by
        simpa [gradient] using congrFun (gradient_newtonianPotential_eq_of_integrable hd hρ hρ_int
          hM hL) x, add_comm]
    have h_int1 := hE_sq.bdd_mul (contDiff_virialCutoff d n).continuous.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by dsimp only [virialCutoff]; rw [Real.norm_of_nonneg
        (virialBump d).nonneg]; exact (virialBump d).le_one)
    have h_int2 : Integrable (fun x : E d ↦
        newtonianPotential d ρ x * ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫) :=
      (hU_cd.continuous.mul ((differentiable_newtonianField (by omega)
        (hρ.differentiable one_ne_zero) hρ_int hM hL).continuous.inner
        ((contDiff_virialCutoff d n).continuous_gradient (by norm_num)))
        ).integrable_of_hasCompactSupport ((hasCompactSupport_virialCutoff d n
        ).mono_of_forall_gradient fun _ _ hx ↦ by
          dsimp only [Pi.mul_apply]; rw [hx, inner_zero_right, mul_zero])
    rw [show (fun x : E d ↦ ⟪newtonianField d ρ x, gradient φ x⟫) = fun x ↦
        virialCutoff d n x * ‖newtonianField d ρ x‖ ^ 2 +
          newtonianPotential d ρ x * ⟪newtonianField d ρ x, gradient (virialCutoff d n) x⟫ from
        funext fun x ↦ by rw [hgrad_φ x, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, mul_comm (virialCutoff d n x)],
      integral_add h_int1 h_int2] at hgreen; exact hgreen
  have hlim3 : Tendsto (fun n : ℕ ↦ -∫ x : E d, ρ x * (virialCutoff d n x *
      newtonianPotential d ρ x)) atTop (𝓝 (-∫ x : E d, newtonianPotential d ρ x * ρ x)) :=
    (tendsto_integral_virialCutoff_mul (integrable_newtonianPotential_mul hd hU_cd.continuous
      hρ_int hM hρ_int)).neg.congr fun _ ↦
        congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
  have hsum := (tendsto_integral_virialCutoff_mul hE_sq).add
    (tendsto_virialCutoff_remainder_zero hd hρ hρ_int hM hL hE_L2)
  rw [add_zero] at hsum; linarith [tendsto_nhds_unique hsum (hlim3.congr (fun n ↦ (hibp n).symm))]

/-- **Newtonian energy symmetry** (`d ≥ 3`) for `ρ ∈ C_c^1(ℝ^d)`. -/
theorem integral_newtonianPotential_mul_eq_neg_integral_norm_sq {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    ∫ x, newtonianPotential d ρ x * ρ x = -∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  obtain ⟨h1, ⟨M, hM⟩, ⟨L, hL⟩⟩ := integrable_and_bounds_of_contDiff_hasCompactSupport hρ hc
  exact integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable hd hρ h1 hM hL

private lemma inner_self_newtonianForceKernel {d : ℕ} (hd : 3 ≤ d) (z : E d) :
    ⟪z, newtonianForceKernel d z⟫ = ((d : ℝ) - 2) * TauCeti.newtonianKernel d z := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hω := (TauCeti.volume_real_unitBall_pos d).ne'
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by linarith : (2 : ℝ) - d ≠ 0), TauCeti.newtonianKernel_def]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [newtonianForceKernel_def, TauCeti.newtonianKernel_def, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, ← Real.rpow_two, ← Real.rpow_add hzn,
      show -(d : ℝ) + 2 = 2 - d by ring]; field_simp [hd2]

/-- **Antisymmetric virial pairing** (`d ≥ 3`) for decaying `ρ ∈ L^1 ∩ L^∞` with
`∫ ‖x‖ |ρ(x)| < ∞`. -/
theorem integral_inner_newtonianField_mul_eq_virial_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_int : Integrable ρ) {M_inf : ℝ}
    (hM : ∀ y, |ρ y| ≤ M_inf) (hρ_mom : Integrable (fun x ↦ ‖x‖ * |ρ x|)) :
    ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x =
      ((2 - (d : ℝ)) / 2) * ∫ x, newtonianPotential d ρ x * ρ x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let f : E d → E d → ℝ := fun x y ↦ ⟪x, newtonianForceKernel d (x - y)⟫ * (ρ x * ρ y)
  let g : E d → E d → ℝ := fun x y ↦ -⟪y, newtonianForceKernel d (x - y)⟫ * (ρ x * ρ y)
  have hf_prod : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_prod_of_slice_bound (a := fun x ↦ ‖x‖ * |ρ x|)
      (b := fun x y ↦ ‖newtonianForceKernel d (x - y)‖ * |ρ y|) (C := forceKernelBound d ρ M_inf)
      ((continuous_fst.aestronglyMeasurable.inner ((measurable_newtonianForceKernel d).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        (hρ_int.aestronglyMeasurable.comp_fst.mul hρ_int.aestronglyMeasurable.comp_snd))
      hρ_mom (integrable_norm_newtonianForceKernel_mul (by omega) hρ_int hM)
      (integral_norm_newtonianForceKernel_mul_le (by omega) hρ_int hM) fun x y ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (norm_nonneg x) (abs_nonneg (ρ x)))]
        exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)).trans_eq
          (by ring)
  have hg_eq : Function.uncurry g = Function.uncurry f ∘ Prod.swap := by
    ext ⟨x, y⟩; dsimp only [Function.uncurry, Function.comp_def, Prod.swap, f, g]
    rw [show y - x = -(x - y) by abel, newtonianForceKernel_neg, inner_neg_right, mul_comm (ρ y)]
  have hg_prod : Integrable (Function.uncurry g) (volume.prod volume) :=
    hg_eq ▸ Measure.measurePreserving_swap.integrable_comp_of_integrable hf_prod
  have hI1 : ∫ x : E d, ⟪x, newtonianField d ρ x⟫ * ρ x =
      ∫ p : E d × E d, Function.uncurry f p ∂(volume.prod volume) := by
    rw [integral_prod (Function.uncurry f) hf_prod]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [real_inner_comm, inner_newtonianField_eq_integral (by omega) hρ_int hM x x,
      ← integral_mul_const (ρ x)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only [Function.uncurry, f]; rw [real_inner_comm x]; ring)
  have hI2 : ∫ x : E d, ⟪x, newtonianField d ρ x⟫ * ρ x =
      ∫ p : E d × E d, Function.uncurry g p ∂(volume.prod volume) := by
    rw [hI1, integral_prod_symm (Function.uncurry f) hf_prod,
      integral_prod (Function.uncurry g) hg_prod]
    exact integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      simpa only [Function.comp_def, Prod.swap] using (congrFun hg_eq (y, x)).symm))
  have hfg_sum (x y : E d) : Function.uncurry f (x, y) + Function.uncurry g (x, y) =
      ((d : ℝ) - 2) * (TauCeti.newtonianKernel d (x - y) * (ρ x * ρ y)) := by
    dsimp only [Function.uncurry, f, g]
    rw [← add_mul, show ⟪x, newtonianForceKernel d (x - y)⟫ +
        -⟪y, newtonianForceKernel d (x - y)⟫ = ⟪x - y, newtonianForceKernel d (x - y)⟫ by
        rw [inner_sub_left]; ring, inner_self_newtonianForceKernel hd]; ring
  have hsum : 2 * ∫ x : E d, ⟪x, newtonianField d ρ x⟫ * ρ x = ((d : ℝ) - 2) * ∫ p : E d × E d,
      TauCeti.newtonianKernel d (p.1 - p.2) * (ρ p.1 * ρ p.2) ∂(volume.prod volume) := by
    rw [two_mul]; nth_rw 1 [hI1]; nth_rw 1 [hI2]
    rw [← integral_add hf_prod hg_prod, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ hfg_sum x y)
  have hk_prod : Integrable (fun p : E d × E d ↦
      TauCeti.newtonianKernel d (p.1 - p.2) * (ρ p.1 * ρ p.2)) (volume.prod volume) :=
    ((hf_prod.add hg_prod).const_mul ((d : ℝ) - 2)⁻¹).congr (ae_of_all _ fun ⟨x, y⟩ ↦ by
      dsimp only [Pi.add_apply]; rw [hfg_sum x y]; field_simp [show (d : ℝ) - 2 ≠ 0 by linarith])
  have hpot_int : ∫ p : E d × E d, TauCeti.newtonianKernel d (p.1 - p.2) *
      (ρ p.1 * ρ p.2) ∂(volume.prod volume) = -∫ x : E d, newtonianPotential d ρ x * ρ x := by
    rw [integral_prod _ hk_prod, ← integral_neg]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
    dsimp only; rw [newtonianPotential_def, convolution_lsmul_swap, neg_mul, neg_neg,
      ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [smul_eq_mul]; ring)
  rw [hpot_int] at hsum; linarith

/-- **Virial-energy equality** (`d ≥ 3`) for `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1` with `∫ ‖x‖ |ρ| < ∞`. -/
theorem integral_inner_newtonianField_mul_eq_mul_integral_norm_sq_of_integrable {d : ℕ}
    (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρ_int : Integrable ρ) {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (hρ_mom : Integrable (fun x ↦ ‖x‖ * |ρ x|)) :
    ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x =
      (((d : ℝ) - 2) / 2) * ∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  rw [integral_inner_newtonianField_mul_eq_virial_of_integrable hd hρ_int hM hρ_mom,
    integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable hd hρ hρ_int hM hL]; ring

/-- **Virial nonnegativity** (`d ≥ 3`) for `ρ ∈ C^1 ∩ W^{1,∞} ∩ L^1` with `∫ ‖x‖ |ρ| < ∞`. -/
theorem integral_inner_newtonianField_mul_nonneg_of_integrable {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (hρ_mom : Integrable (fun x ↦ ‖x‖ * |ρ x|)) :
    0 ≤ ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x := by
  rw [integral_inner_newtonianField_mul_eq_mul_integral_norm_sq_of_integrable
    hd hρ hρ_int hM hL hρ_mom]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Antisymmetric virial pairing** (`d ≥ 3`) for `ρ ∈ C_c^1(ℝ^d)`. -/
theorem integral_inner_newtonianField_mul_eq_virial {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x =
      ((2 - (d : ℝ)) / 2) * ∫ x, newtonianPotential d ρ x * ρ x := by
  obtain ⟨h1, ⟨M, hM⟩, _⟩ := integrable_and_bounds_of_contDiff_hasCompactSupport hρ hc
  exact integral_inner_newtonianField_mul_eq_virial_of_integrable hd h1 hM
    ((continuous_norm.mul hρ.continuous.abs).integrable_of_hasCompactSupport hc.norm.mul_left)

/-- **Virial-energy equality** (`d ≥ 3`) for `ρ ∈ C_c^1(ℝ^d)`. -/
theorem integral_inner_newtonianField_mul_eq_mul_integral_norm_sq {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x =
      (((d : ℝ) - 2) / 2) * ∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  rw [integral_inner_newtonianField_mul_eq_virial hd hρ hc,
    integral_newtonianPotential_mul_eq_neg_integral_norm_sq hd hρ hc]; ring

/-- **Virial nonnegativity** (`d ≥ 3`) for `ρ ∈ C_c^1(ℝ^d)`. -/
theorem integral_inner_newtonianField_mul_nonneg {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) :
    0 ≤ ∫ x, ⟪x, newtonianField d ρ x⟫ * ρ x := by
  rw [integral_inner_newtonianField_mul_eq_mul_integral_norm_sq hd hρ hc]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)

end VirialPairing

/-! ### 5. Strict Energy Positivity and Continuity-Equation Energy Derivative -/

section PositivityAndContinuity

private lemma integral_inner_field_grad_eq_neg_of_L1_Linfty {d : ℕ} (hd : 3 ≤ d)
    {ρ φ : E d → ℝ} (hρ : Integrable ρ) {M : ℝ} (hM : ∀ y, |ρ y| ≤ M)
    (hφ : ContDiff ℝ 2 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x : E d, ⟪newtonianField d ρ x, gradient φ x⟫ = -∫ y : E d, ρ y * φ y := by
  have := nontrivial_E (d := d) (by omega); have hgc := hφ.continuous_gradient (by norm_num)
  let K := newtonianForceKernel d; let G := TauCeti.newtonianKernel d; let gφ := gradient φ
  let f : E d → E d → ℝ := fun x y ↦ ρ y * ⟪K (x - y), gφ x⟫
  have hf_prod : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_prod_of_slice_bound (a := fun x ↦ ‖gφ x‖) (b := fun x y ↦ ‖K (x - y)‖ * |ρ y|)
      (C := forceKernelBound d ρ M) (hρ.aestronglyMeasurable.comp_snd.mul
        (((measurable_newtonianForceKernel d).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable.inner
          (hgc.comp continuous_fst).aestronglyMeasurable))
      (hgc.norm.integrable_of_hasCompactSupport hφ_cs.gradient.norm)
      (integrable_norm_newtonianForceKernel_mul (by omega) hρ hM)
      (integral_norm_newtonianForceKernel_mul_le (by omega) hρ hM) fun x y ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq
          (by ring)
  have hL : ∫ x, ⟪newtonianField d ρ x, gφ x⟫ = ∫ y, ρ y * ∫ x, ⟪K (x - y), gφ x⟫ := by
    rw [show ∫ x, ⟪newtonianField d ρ x, gφ x⟫ = ∫ x, ∫ y, f x y from integral_congr_ae
      (ae_of_all _ fun x ↦ inner_newtonianField_eq_integral (by omega) hρ hM x (gφ x)),
      integral_integral_swap hf_prod]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_const_mul _ _)
  have hker (y : E d) : ∫ x, ⟪K (x - y), gφ x⟫ = -φ y := by
    let ψ : E d → ℝ := fun z ↦ φ (z + y); let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.add contDiff_const)
    have htr : ∫ x, ⟪K (x - y), gφ x⟫ = -∫ z, ∑ i, fderiv ℝ G z (b i) * fderiv ℝ ψ z (b i) := by
      rw [← integral_add_right_eq_self _ y, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [add_sub_cancel_right, ← b.sum_inner_mul_inner (K z) (gφ (z + y)),
        ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show fderiv ℝ ψ z = fderiv ℝ φ (z + y) ∘L ContinuousLinearMap.id ℝ (E d) from
          ((hφ.differentiable (by norm_num) (z + y)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).add_const y)).fderiv,
        inner_newtonianForceKernel_eq_neg_fderiv_newtonianKernel (by omega),
        real_inner_comm (gφ (z + y)) (b i), show gφ (z + y) = gradient φ (z + y) from rfl,
        gradient, InnerProductSpace.toDual_symm_apply]
      dsimp only [G]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; ring
    rw [htr, ← (TauCeti.locallyIntegrable_newtonianKernel d
        ).integral_laplacian_mul_eq_neg_integral_sum
      (TauCeti.locallyIntegrable_fderiv_newtonianKernel d)
      (fun _ ↦ TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul) hψ
      (hφ_cs.comp_homeomorph (Homeomorph.addRight y)) b,
      show (fun z ↦ Δ ψ z * G z) = fun z ↦ Δ φ (z + y) * G ((z + y) - y) from funext fun z ↦ by
        rw [congrFun (TauCeti.laplacian_comp_add_right φ y) z, add_sub_cancel_right],
      integral_add_right_eq_self (fun x ↦ Δ φ x * G (x - y)) y]
    exact TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega) hφ hφ_cs y
  rw [hL, ← integral_neg]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [hker y]; ring)

/-- **Strict $L^2$ energy positivity** (`d ≥ 3`): `0 < ∫ ‖E_d[ρ]‖²` for `ρ ∈ L^1 ∩ L^∞`,
`0 < ∫ ρ`. -/
theorem integral_norm_sq_newtonianField_pos {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ1 : MemLp ρ 1 volume) (hρinf : MemLp ρ ⊤ volume)
    (hρ_pos : 0 < ∫ x, ρ x) : 0 < ∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  have hE2 := memLp_two_newtonianField hd hρ1 hρinf
  have hE_sq := (memLp_two_iff_integrable_sq_norm hE2.aestronglyMeasurable).mp hE2
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hE_ae : (fun x : E d ↦ newtonianField d ρ x) =ᵐ[volume] 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hE_sq).mp h0.symm).mono
      fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  obtain ⟨ρ₀, M, _, hρ_ae, hρ₀_int, hρ₀_bdd⟩ := exists_bdd_integrable_ae_eq hρ1 hρinf
  have hlim : Tendsto (fun n : ℕ ↦ ∫ y, ρ₀ y * virialCutoff d n y) atTop (𝓝 (∫ y, ρ₀ y)) :=
    (tendsto_integral_virialCutoff_mul hρ₀_int).congr fun _ ↦
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [← integral_congr_ae hρ_ae] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hρ_pos)).exists
  have hibp := integral_inner_field_grad_eq_neg_of_L1_Linfty hd hρ₀_int hρ₀_bdd
    (contDiff_virialCutoff d n) (hasCompactSupport_virialCutoff d n)
  have hzero : ∫ x : E d, ⟪newtonianField d ρ₀ x, gradient (virialCutoff d n) x⟫ = 0 :=
    integral_eq_zero_of_ae (hE_ae.mono fun x hx ↦ by
      simp only [Pi.zero_apply] at hx; dsimp only
      rw [show newtonianField d ρ₀ x = newtonianField d ρ x from
        integral_congr_ae (hρ_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy]), hx, inner_zero_left]
      rfl)
  linarith only [hibp, hzero, hn]

/-- Specialization of `integral_norm_sq_newtonianField_pos` for continuous `ρ ≥ 0`, `ρ ≠ 0`. -/
theorem integral_norm_sq_newtonianField_pos_of_continuous {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cont : Continuous ρ)
    (hρ1 : MemLp ρ 1 volume) (hρinf : MemLp ρ ⊤ volume)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hne : ∃ x₀, ρ x₀ ≠ 0) : 0 < ∫ x, ‖newtonianField d ρ x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hne; refine integral_norm_sq_newtonianField_pos hd hρ1 hρinf
    ((integral_pos_iff_support_of_nonneg hρ_nn (memLp_one_iff_integrable.mp hρ1)).mpr ?_)
  exact ((isOpen_lt continuous_const hρ_cont).measure_pos volume
    ⟨x₀, lt_of_le_of_ne (hρ_nn x₀) (Ne.symm hx₀)⟩).trans_le (measure_mono fun _ h ↦ ne_of_gt h)

private lemma integral_newtonianPotential_mul_symm {d : ℕ} (hd : 3 ≤ d)
    {σ τ : E d → ℝ} (hσ_int : Integrable σ) {M_σ : ℝ} (hMσ : ∀ y, |σ y| ≤ M_σ)
    (hτ_int : Integrable τ) :
    ∫ x : E d, newtonianPotential d σ x * τ x = ∫ y : E d, newtonianPotential d τ y * σ y := by
  let G := TauCeti.newtonianKernel d; let f : E d → E d → ℝ := fun x y ↦ G (x - y) * (σ y * τ x)
  have hf_prod : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_prod_of_slice_bound (a := τ) (b := fun x y ↦ ‖G (x - y)‖ * |σ y|)
      (C := potBound d σ M_σ) (((measurable_newtonianKernel d).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        (hσ_int.aestronglyMeasurable.comp_snd.mul hτ_int.aestronglyMeasurable.comp_fst))
      hτ_int (integrable_norm_newtonianKernel_mul hd hσ_int hMσ)
      (integral_norm_newtonianKernel_mul_le hd hσ_int hMσ) fun x y ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]; ring_nf; rfl
  have hconv (a b : E d → ℝ)
      (hI : ∫ p, Function.uncurry f p ∂(volume.prod volume) = ∫ x, ∫ y, G (x - y) * (a y * b x)) :
      ∫ x, newtonianPotential d a x * b x = -∫ p, Function.uncurry f p ∂(volume.prod volume) := by
    rw [hI, ← integral_neg]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
    dsimp only; rw [newtonianPotential_def, convolution_lsmul_swap, neg_mul, ← integral_mul_const]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [smul_eq_mul]; ring)
  rw [hconv σ τ (integral_prod _ hf_prod), hconv τ σ ((integral_prod_symm _ hf_prod).trans
    (integral_congr_ae (ae_of_all _ fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only [Function.uncurry, f, G]; rw [TauCeti.newtonianKernel_sub_comm]; ring))))]

private lemma integral_potential_mul_continuity_eq {d : ℕ} (hd : 3 ≤ d) {ρ : E d → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ) {M_t L_t : ℝ} (hMt : ∀ y, |ρ y| ≤ M_t)
    (hLt : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L_t) {ρ' : E d → ℝ} {j : E d → E d}
    (hj_diff : Differentiable ℝ j) (hj_int : Integrable j)
    (hj'_int : Integrable (fun x ↦ ‖fderiv ℝ j x‖)) (hcont : ∀ x, ρ' x + ∑ i : Fin d,
      ⟪fderiv ℝ j x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ = 0) :
    -∫ x : E d, newtonianPotential d ρ x * ρ' x = -∫ x : E d, ⟪newtonianField d ρ x, j x⟫ := by
  have := nontrivial_E (d := d) (by omega); have hMU0 := potBound_nonneg hd ρ M_t
  let U := newtonianPotential d ρ; let F := newtonianField d ρ
  have hU_cd := contDiff_newtonianPotential_of_integrable hd hρ_cd hρ_int hMt hLt
  have hU_bdd := abs_newtonianPotential_le_potBound hd hρ_int hMt
  obtain ⟨B_E, hE_bdd⟩ : ∃ B_E, ∀ x : E d, ‖F x‖ ≤ B_E :=
    ⟨_, norm_newtonianField_le_L1_mul_Linfty (by omega) (memLp_one_iff_integrable.mpr hρ_int)
      (memLp_top_of_abs_le hρ_int hMt)⟩
  have hBE0 : 0 ≤ B_E := (norm_nonneg _).trans (hE_bdd 0)
  let b := EuclideanSpace.basisFun (Fin d) ℝ; have hbn (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.1 i
  have hfd_j (i : Fin d) (x : E d) :
      fderiv ℝ (fun y ↦ ⟪j y, b i⟫) x (b i) = ⟪fderiv ℝ j x (b i), b i⟫ := by
    rw [show (fun y ↦ ⟪j y, b i⟫) = (innerSL ℝ (b i)) ∘ j from funext fun _ ↦ real_inner_comm _ _,
      ((innerSL ℝ (b i)).hasFDerivAt.comp x (hj_diff x).hasFDerivAt).fderiv]; simp [real_inner_comm]
  have h_fg (i : Fin d) : Integrable (fun x ↦ U x * ⟪j x, b i⟫) :=
    (hj_int.norm.const_mul (potBound d ρ M_t)).mono' (hU_cd.continuous.aestronglyMeasurable.mul
      (hj_diff.continuous.inner continuous_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hU_bdd x)
        ((abs_real_inner_le_norm _ _).trans (by rw [hbn i, mul_one])) (abs_nonneg _) hMU0)
  have h_f'g (i : Fin d) : Integrable (fun x ↦ fderiv ℝ U x (b i) * ⟪j x, b i⟫) :=
    (hj_int.norm.const_mul B_E).mono' ((((hU_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).aestronglyMeasurable).mul (hj_diff.continuous.inner
      continuous_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        fderiv_newtonianPotential_apply_of_integrable hd hρ_cd hρ_int hMt hLt x (b i)]
      exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by rw [hbn i, mul_one]; exact hE_bdd x))
        ((abs_real_inner_le_norm _ _).trans (by rw [hbn i, mul_one])) (abs_nonneg _) hBE0)
  have h_fg' (i : Fin d) : Integrable (fun x ↦ U x * fderiv ℝ (fun y ↦ ⟪j y, b i⟫) x (b i)) :=
    (hj'_int.const_mul (potBound d ρ M_t)).mono' (hU_cd.continuous.aestronglyMeasurable.mul
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).measurable.comp (measurable_fderiv ℝ
        (fun y ↦ ⟪j y, b i⟫))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, hfd_j i x]
      exact mul_le_mul (hU_bdd x) ((abs_real_inner_le_norm _ _).trans (by
        rw [hbn i, mul_one]; exact ((fderiv ℝ j x).le_opNorm (b i)).trans
          (by rw [hbn i, mul_one]))) (abs_nonneg _) hMU0)
  rw [← integral_neg, show (fun x : E d ↦ -(U x * ρ' x)) =
      fun x ↦ ∑ i : Fin d, U x * fderiv ℝ (fun y ↦ ⟪j y, b i⟫) x (b i) from funext fun x ↦ by
    have hs : ∑ i : Fin d, ⟪fderiv ℝ j x (b i), b i⟫ = ∑ i : Fin d,
        ⟪fderiv ℝ j x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ :=
      Finset.sum_congr rfl fun i _ ↦ by simp [b, EuclideanSpace.basisFun_apply]
    rw [show ρ' x = -∑ i : Fin d, ⟪fderiv ℝ j x (b i), b i⟫ by linarith [hcont x],
      mul_neg, neg_neg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hfd_j],
    integral_finsetSum Finset.univ (fun i _ ↦ h_fg' i)]
  simp_rw [fun i ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h_f'g i) (h_fg' i) (h_fg i)
    (fun x _ ↦ hU_cd.differentiable one_ne_zero x)
    (fun x _ ↦ (hj_diff x).inner ℝ (differentiableAt_const (b i))), Finset.sum_neg_distrib]
  congr 1; rw [show (fun x : E d ↦ ⟪F x, j x⟫) = fun x ↦ ∑ i : Fin d, fderiv ℝ U x (b i) *
      ⟪j x, b i⟫ from funext fun x ↦ (b.sum_inner_mul_inner (F x) (j x)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [fderiv_newtonianPotential_apply_of_integrable hd hρ_cd hρ_int hMt hLt x (b i),
          real_inner_comm (j x)]), integral_finsetSum Finset.univ (fun i _ ↦ h_f'g i)]

/-- **Time-derivative of Newtonian field energy under continuity** (`d ≥ 3`):
`d/dt ((1/2) ∫ ‖E_d[ρ(t)]‖²) = -∫ ⟪E_d[ρ(t)], j(t)⟫`. -/
theorem hasDerivWithinAt_fieldEnergy_of_continuity {d : ℕ} (hd : 3 ≤ d)
    {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : t ∈ I) {ρ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {M' : ℝ}
    (hρ_cd : ∀ s ∈ I, ContDiff ℝ 1 (ρ s)) (hρ_int : ∀ s ∈ I, Integrable (ρ s))
    (hρ_bdd : ∀ s ∈ I, ∃ M_s L_s, (∀ y, |ρ s y| ≤ M_s) ∧ (∀ y, ‖fderiv ℝ (ρ s) y‖ ≤ L_s))
    (hρ_deriv : ∀ r ∈ I, ∀ x, HasDerivWithinAt (fun s ↦ ρ s x) (ρ' r x) I r)
    (hg_int : Integrable g) (hρ'_dom : ∀ r ∈ I, ∀ x, |ρ' r x| ≤ g x)
    (hρ'_bdd : ∀ r ∈ I, ∀ x, |ρ' r x| ≤ M')
    (hj_diff : Differentiable ℝ (j t)) (hj_int : Integrable (j t))
    (hj'_int : Integrable (fun x ↦ ‖fderiv ℝ (j t) x‖)) (hcont : ∀ x, ρ' t x + ∑ i : Fin d,
      ⟪fderiv ℝ (j t) x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ = 0) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∫ x, ‖newtonianField d (ρ s) x‖ ^ 2)
      (-∫ x, ⟪newtonianField d (ρ t) x, j t x⟫) I t := by
  obtain ⟨M_t, L_t, hMt, hLt⟩ := hρ_bdd t ht; have hρt_int := hρ_int t ht
  let U := newtonianPotential d; let δ : ℝ → E d → ℝ := fun s x ↦ (s - t)⁻¹ * (ρ s x - ρ t x)
  have hU_cd := contDiff_newtonianPotential_of_integrable hd (hρ_cd t ht) hρt_int hMt hLt
  have hU_bdd := abs_newtonianPotential_le_potBound hd hρt_int hMt
  have hMU0 := potBound_nonneg hd (ρ t) M_t
  have hδ_mvt {C : E d → ℝ} (hC : ∀ r ∈ I, ∀ x, |ρ' r x| ≤ C x) {s : ℝ} (hs : s ∈ I)
      (hst : s ≠ t) (x : E d) : |δ s x| ≤ C x := by
    have hmvt := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr ↦ hρ_deriv r hr x)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r hr x) ht hs
    simp only [Real.norm_eq_abs] at hmvt; dsimp only [δ]; rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq
      (by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hst)), mul_one])
  have hδ_int (s : ℝ) (hs : s ∈ I) : Integrable (δ s) := ((hρ_int s hs).sub hρt_int).const_mul _
  have hslope_eq : ∀ᶠ s in 𝓝[I \ {t}] t,
      slope (fun s ↦ (1 / 2 : ℝ) * ∫ x, ‖newtonianField d (ρ s) x‖ ^ 2) t s =
        (-∫ x, U (ρ t) x * δ s x) - (1 / 2 : ℝ) * (s - t) * ∫ x, U (δ s) x * δ s x := by
    filter_upwards [eventually_mem_nhdsWithin] with s ⟨hs, hst⟩
    obtain ⟨M_s, L_s, hMs, hLs⟩ := hρ_bdd s hs; have hρs_int := hρ_int s hs
    have hEs := integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable
      hd (hρ_cd s hs) hρs_int hMs hLs
    have hEt := integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable
      hd (hρ_cd t ht) hρt_int hMt hLt
    have h_δ_pot (x : E d) : U (δ s) x = (s - t)⁻¹ * (U (ρ s) x - U (ρ t) x) := by
      have h2 : Integrable (fun y ↦ TauCeti.newtonianKernel d (x - y) * (-1 * ρ t y)) := by
        simpa [mul_left_comm] using
          (integrable_mul_newtonianKernel_sub_of_L1_Linfty hd hρt_int hMt x).const_mul (-1)
      have hdp := newtonianPotential_add
        (integrable_mul_newtonianKernel_sub_of_L1_Linfty hd hρs_int hMs x) h2
      rw [newtonianPotential_const_mul] at hdp; simp only [neg_one_mul, ← sub_eq_add_neg] at hdp
      dsimp only [U, δ]; rw [newtonianPotential_const_mul, hdp]
    have hUs_c :=
      (contDiff_newtonianPotential_of_integrable hd (hρ_cd s hs) hρs_int hMs hLs).continuous
    have hst' := integrable_newtonianPotential_mul hd hUs_c hρs_int hMs hρt_int
    have hss' := integrable_newtonianPotential_mul hd hUs_c hρs_int hMs hρs_int
    have hts' := integrable_newtonianPotential_mul hd hU_cd.continuous hρt_int hMt hρs_int
    have htt' := integrable_newtonianPotential_mul hd hU_cd.continuous hρt_int hMt hρt_int
    have h_bilin : ∫ x, U (δ s) x * δ s x = (s - t)⁻¹ ^ 2 *
        (((∫ x, U (ρ s) x * ρ s x) - 2 * ∫ x, U (ρ t) x * ρ s x) + ∫ x, U (ρ t) x * ρ t x) := by
      have h1 := integral_add ((hss'.sub hst').sub hts') htt'
      have h2 := integral_sub (hss'.sub hst') hts'; have h3 := integral_sub hss' hst'
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [show ∫ x, U (δ s) x * δ s x = (s - t)⁻¹ ^ 2 * ∫ x, ((U (ρ s) x * ρ s x -
            U (ρ s) x * ρ t x - U (ρ t) x * ρ s x) + U (ρ t) x * ρ t x) by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [δ]; rw [h_δ_pot x]; ring),
        h1, h2, h3, integral_newtonianPotential_mul_symm hd hρs_int hMs hρt_int]; ring
    have h_lin : ∫ x, U (ρ t) x * δ s x =
        (s - t)⁻¹ * ((∫ x, U (ρ t) x * ρ s x) - ∫ x, U (ρ t) x * ρ t x) := by
      rw [← integral_sub hts' htt', ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [δ, Pi.sub_apply]; ring)
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
    rw [slope_def_field, show ∫ x, ‖newtonianField d (ρ s) x‖ ^ 2 = -∫ x, U (ρ s) x * ρ s x from
        by linarith only [hEs], show ∫ x, ‖newtonianField d (ρ t) x‖ ^ 2 =
        -∫ x, U (ρ t) x * ρ t x from by linarith only [hEt], h_bilin, h_lin]; field_simp; ring
  have hlim1 : Tendsto (fun s ↦ -∫ x : E d, U (ρ t) x * δ s x) (𝓝[I \ {t}] t)
      (𝓝 (-∫ x : E d, U (ρ t) x * ρ' t x)) :=
    Tendsto.neg (tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ potBound d (ρ t) M_t * g x)
      (eventually_mem_nhdsWithin.mono fun s ⟨hs, _⟩ ↦
        hU_cd.continuous.aestronglyMeasurable.mul (hδ_int s hs).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun s ⟨hs, hst⟩ ↦ ae_of_all _ fun x ↦
        (Real.norm_eq_abs _).trans_le ((abs_mul _ _).trans_le
          (mul_le_mul (hU_bdd x) (hδ_mvt hρ'_dom hs hst x) (abs_nonneg _) hMU0)))
      (hg_int.const_mul _) (ae_of_all _ fun x ↦ by
        simpa [δ, slope_def_field, div_eq_inv_mul] using
          tendsto_const_nhds.mul (hasDerivWithinAt_iff_tendsto_slope.mp (hρ_deriv t ht x))))
  have hlim2 : Tendsto (fun s ↦ (1 / 2 : ℝ) * (s - t) * ∫ x, U (δ s) x * δ s x)
      (𝓝[I \ {t}] t) (𝓝 0) := by
    let C_U' := potBound d g M'; have hCU0 : 0 ≤ C_U' := potBound_nonneg hd g M'
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun s ⟨hs, hst⟩ ↦ ?_) (by
      simpa [mul_zero] using ((by simpa [sub_self] using
        ((continuousAt_id (x := t)).tendsto.sub_const t).mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ ↦ s - t) (𝓝[I \ {t}] t) (𝓝 0))).norm.const_mul
        ((1 / 2 : ℝ) * (C_U' * ∫ x, g x)))
    have hU_s (x : E d) : |U (δ s) x| ≤ C_U' :=
      (abs_newtonianPotential_le_potBound hd (hδ_int s hs) (hδ_mvt hρ'_bdd hs hst) x).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (integral_mono (hδ_int s hs).norm
          hg_int.abs fun y ↦ by
            simpa only [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hρ'_dom t ht y))]
              using hδ_mvt hρ'_dom hs hst y)) (kernel_const_nonneg hd))
    have h_quad : |∫ x, U (δ s) x * δ s x| ≤ C_U' * ∫ x, g x :=
      (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hg_int.const_mul C_U') (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hU_s x) (hδ_mvt hρ'_dom hs hst x) (abs_nonneg _) hCU0)).trans_eq
        (integral_const_mul C_U' g))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h_quad (by positivity : 0 ≤ (1 / 2 : ℝ) * |s - t|)]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim := (hlim1.sub hlim2).congr' (hslope_eq.mono fun s hs ↦ hs.symm)
  rwa [sub_zero, integral_potential_mul_continuity_eq hd (hρ_cd t ht) hρt_int hMt hLt
    hj_diff hj_int hj'_int hcont] at hlim

end PositivityAndContinuity

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness** (`d ≥ 3`): smooth radial bump with `0 < ∫ ‖E_d[ρ₀]‖²`. -/
theorem newtonianField_bump_energy_pos_witness {d : ℕ} (hd : 3 ≤ d) :
    ∃ ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ₀ ∧ HasCompactSupport ρ₀ ∧
      (∀ x, 0 ≤ ρ₀ x) ∧ ρ₀ ≠ 0 ∧ 0 < ∫ x, ‖newtonianField d ρ₀ x‖ ^ 2 := by
  let ρ₀ : E d → ℝ := (virialBump d); have hcd : ContDiff ℝ (⊤ : ℕ∞) ρ₀ := (virialBump d).contDiff
  have hcs := (virialBump d).hasCompactSupport; have h0 : ρ₀ 0 = 1 :=
    (virialBump d).one_of_mem_closedBall (by simp [virialBump])
  obtain ⟨M, hM⟩ := hcd.continuous.bounded_above_of_compact_support hcs
  refine ⟨ρ₀, hcd, hcs, fun _ ↦ (virialBump d).nonneg, fun heq ↦ by
    have := congrFun heq 0; simp [h0] at this,
    integral_norm_sq_newtonianField_pos_of_continuous hd hcd.continuous
      (memLp_one_iff_integrable.mpr (hcd.continuous.integrable_of_hasCompactSupport hcs))
      (memLp_top_of_bound hcd.continuous.aestronglyMeasurable M (ae_of_all _ hM))
      (fun _ ↦ (virialBump d).nonneg) ⟨0, by simp [h0]⟩⟩

/-- **Sharpness witness at `d = 2`**: `‖K_2(z)‖²` fails to be integrable on `{z | 1 ≤ ‖z‖}`. -/
theorem not_integrableOn_norm_sq_newtonianForceKernel_two :
    ¬ IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖newtonianForceKernel 2 z‖ ^ 2)
      {z | 1 ≤ ‖z‖} volume := by
  intro hint; let c₂ : ℝ := ((2 : ℝ) * volume.real (ball (0 : E 2) 1))⁻¹
  have hω : volume.real (ball (0 : E 2) 1) ≠ 0 := (TauCeti.volume_real_unitBall_pos 2).ne'
  have h_rpow : IntegrableOn (fun z : E 2 ↦ ‖z‖ ^ (-2 : ℝ)) (closedBall (0 : E 2) 1)ᶜ volume := by
    rw [show (fun z : E 2 ↦ ‖z‖ ^ (-2 : ℝ)) =
        fun z ↦ (c₂ ^ 2)⁻¹ * ‖newtonianForceKernel 2 z‖ ^ 2 from funext fun z ↦ by
      rw [norm_newtonianForceKernel (by omega), show (1 : ℝ) - (2 : ℕ) = -1 by norm_num, mul_pow,
        ← Real.rpow_two (‖z‖ ^ (-1 : ℝ)), ← Real.rpow_mul (norm_nonneg z),
        show (-1 : ℝ) * 2 = -2 by ring]; dsimp only [c₂]; field_simp [hω]; ring]
    exact (hint.mono_set fun z hz ↦ le_of_lt (by simpa [mem_closedBall, dist_zero_right] using hz)
      ).const_mul (c₂ ^ 2)⁻¹
  have hiff := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E 2) (mu := volume)
    zero_lt_one (s := -2)).mp h_rpow
  rw [finrank_euclideanSpace_fin] at hiff; norm_num at hiff

end Witnesses

end KineticTransport

end
