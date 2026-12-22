/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.CircleMultiplier
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# High-Frequency Resolvent Estimate for the Damped Half-Wave Operator on the Circle

For a smooth nonnegative real damping function `χ : AddCircle (2 * Real.pi) → ℝ` that does not
vanish identically, we study the damped half-wave operator
`Q_σ := |D| - σ² + i σ M_χ : H¹(𝕋; ℂ) → H⁰(𝕋; ℂ)` on `AddCircle (2 * Real.pi)`, where `|D|` is
`absDeriv (2 * Real.pi)` and `M_χ` is pointwise multiplication via `mulFourierSeries`.

We prove under standard Lean axioms:
1. A uniform high-frequency `L^2`-resolvent estimate: there exist `C > 0` and `σ₀ > 0` such that
   `‖inclusion _ w‖ ≤ C * ‖halfWaveDampedOp χ σ w‖` for all `|σ| ≥ σ₀` and `w ∈ H¹`.
2. Fredholm bijectivity: for any smooth real `χ` and any `σ : ℝ`, injectivity of
   `halfWaveDampedOp χ σ` implies bijectivity, upgrading `halfWaveDampedOp χ σ` to a continuous
   linear equivalence `CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ`.
3. Uniform high-frequency invertibility and `L^2 → L^2` resolvent bound: for `|σ| ≥ σ₀`,
   `halfWaveDampedOp χ σ` is invertible with `‖inclusion _ ∘L e.symm‖ ≤ C`.
4. Concrete witnesses: positive witness `χ(x) = 1 + (fourier 1 x).re` satisfying all hypotheses
   and admitting the uniform resolvent bound, and sharpness witness `χ = 0` where
   `halfWaveDampedOp 0 n (single (n ^ 2 : ℤ) 1) = 0` for every `n : ℕ`.

## Main declarations

* `TauCeti.CircleSobolev.halfWaveDampedOp`, `TauCeti.CircleSobolev.halfWaveDampedOp_def`,
  `TauCeti.CircleSobolev.halfWaveDampedOp_apply`: the damped half-wave operator
  `|D| - σ² + i σ M_χ : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ`.
* `TauCeti.CircleSobolev.exists_norm_le_halfWaveDampedOp`: high-frequency uniform `L^2` a priori
  estimate for smooth nonnegative non-identically-zero `χ`.
* `TauCeti.CircleSobolev.bijective_halfWaveDampedOp_of_injective`: Fredholm alternative showing
  injectivity implies bijectivity for any smooth real `χ` and `σ : ℝ`.
* `TauCeti.CircleSobolev.halfWaveDampedOpEquiv`,
  `TauCeti.CircleSobolev.halfWaveDampedOpEquiv_apply`,
  `TauCeti.CircleSobolev.norm_inclusion_comp_halfWaveDampedOpEquiv_symm_le`: continuous linear
  equivalence and bounded `L^2 → L^2` inverse.
* `TauCeti.CircleSobolev.exists_halfWaveDampedOpEquiv_norm_le`: uniform high-frequency
  invertibility and `L^2 → L^2` resolvent bound.
* `TauCeti.CircleSobolev.witness_halfWaveDampedOp_pos`,
  `TauCeti.CircleSobolev.witness_halfWaveDampedOp_zero_not_injective`: nontrivial positive and
  sharpness witnesses on `AddCircle (2 * Real.pi)`.

## References

* Roberto de A. Capistrano-Filho, William Artiles Roqueta, *Optimal Polynomial Stabilization of
  the Linearized Periodic Whitham--Boussinesq System*, arXiv:2608.25226 (2026) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace TauCeti.CircleSobolev

/-! ### 1. The Damped Half-Wave Operator -/

/-- The damped half-wave operator `|D| - σ² + i σ M_χ : H¹(𝕋; ℂ) → H⁰(𝕋; ℂ)` on
`AddCircle (2 * Real.pi)`. -/
def halfWaveDampedOp (χ : AddCircle (2 * Real.pi) → ℝ) (σ : ℝ) :
    CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) -
    ((σ ^ 2 : ℝ) : ℂ) • inclusion (show (0 : ℝ) ≤ 1 by norm_num) +
    ((σ : ℂ) * Complex.I) •
      (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))).comp
        (inclusion (show (0 : ℝ) ≤ 1 by norm_num))

/-- Definitional expansion of `halfWaveDampedOp`. -/
theorem halfWaveDampedOp_def (χ : AddCircle (2 * Real.pi) → ℝ) (σ : ℝ) :
    halfWaveDampedOp χ σ =
      absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) -
        ((σ ^ 2 : ℝ) : ℂ) • inclusion (show (0 : ℝ) ≤ 1 by norm_num) +
        ((σ : ℂ) * Complex.I) •
          (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))).comp
            (inclusion (show (0 : ℝ) ≤ 1 by norm_num)) := (rfl)

/-- Evaluation of `halfWaveDampedOp χ σ` on `w : CircleSobolev 1 ℂ`. -/
@[simp]
theorem halfWaveDampedOp_apply (χ : AddCircle (2 * Real.pi) → ℝ) (σ : ℝ)
    (w : CircleSobolev 1 ℂ) :
    halfWaveDampedOp χ σ w =
      absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
        ((σ ^ 2 : ℝ) : ℂ) • inclusion (show (0 : ℝ) ≤ 1 by norm_num) w +
        ((σ : ℂ) * Complex.I) •
          mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
            (inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := (rfl)

/-! ### 2. Smooth Periodic Antiderivative and Commutator Identity -/

section AntiderivativeAndCommutator

private theorem continuous_of_contDiff_circle {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) : Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hf.continuous

private theorem contDiff_ofReal_circle {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) : ContDiff ℝ ∞ fun x : ℝ ↦ (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem mean_pos_of_nonneg_exists_ne_zero {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x) (hχne : ∃ x, χ x ≠ 0) :
    0 < ∫ x, χ x ∂AddCircle.haarAddCircle := by
  obtain ⟨x₀, hx₀⟩ := hχne
  exact (continuous_of_contDiff_circle hχ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace χ) hχ0 hx₀

private theorem exists_bound_of_contDiff_circle {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) : ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_of_contDiff_circle hf).abs.continuousOn
  exact ⟨|f x₀| + 1, by positivity,
    fun x ↦ by linarith [show |f x| ≤ |f x₀| from hx₀ (Set.mem_univ x)]⟩

private theorem exists_smooth_antiderivative_circle {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) :
    ∃ m : AddCircle (2 * Real.pi) → ℝ, ContDiff ℝ ∞ (fun x : ℝ ↦ m x) ∧
      ∀ k : ℤ, (Complex.I * k) * AddCircle.fourierCoeff (fun x ↦ (m x : ℂ)) k =
        AddCircle.fourierCoeff (fun x ↦ (χ x - ∫ y, χ y ∂AddCircle.haarAddCircle : ℂ)) k := by
  set cbar : ℝ := ∫ y, χ y ∂AddCircle.haarAddCircle
  set g : AddCircle (2 * Real.pi) → ℝ := fun x ↦ χ x - cbar
  have hg_cd : ContDiff ℝ ∞ fun x : ℝ ↦ g x := hχ.sub contDiff_const
  have hg_cont : Continuous g := continuous_of_contDiff_circle hg_cd
  have hg_rcont : Continuous fun x : ℝ ↦ g x := hg_cd.continuous
  set F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hF_deriv (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg_rcont.intervalIntegrable 0 x)
      (hg_rcont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_rcont.continuousAt
  have hF_diff : Differentiable ℝ F := fun x ↦ (hF_deriv x).differentiableAt
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨hF_diff, ?_⟩
    rw [show deriv F = fun x : ℝ ↦ g x from funext fun x ↦ (hF_deriv x).deriv]
    exact hg_cd
  have hper_g : Function.Periodic (fun x : ℝ ↦ g x) (2 * Real.pi) := fun x ↦ by
    simp [g, QuotientAddGroup.mk_add_of_mem]
  have hint_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
    have h1 := AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) (0 : ℝ) g
    simp only [zero_add] at h1
    rw [h1, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
    have hintχ : Integrable χ AddCircle.haarAddCircle :=
      (continuous_of_contDiff_circle hχ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace χ)
    have hsub : ∫ x, g x ∂AddCircle.haarAddCircle = 0 := by
      rw [integral_sub hintχ (integrable_const cbar), integral_const, smul_eq_mul]; simp [cbar]
    rw [hsub, mul_zero]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun x ↦ by
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_rcont.intervalIntegrable 0 x)
      (hg_rcont.intervalIntegrable x (x + 2 * Real.pi)),
      hper_g.intervalIntegral_add_eq x 0, zero_add, hint_zero, add_zero]
  set m : AddCircle (2 * Real.pi) → ℝ := hF_per.lift
  have hm_coe (x : ℝ) : m (x : AddCircle (2 * Real.pi)) = F x := Function.Periodic.lift_coe hF_per x
  refine ⟨m, by simpa only [hm_coe] using hF_cd, fun k ↦ ?_⟩
  have hmc_deriv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ (Complex.ofReal ∘ m) (y : AddCircle (2 * Real.pi)))
        ((Complex.ofReal ∘ g) (x : AddCircle (2 * Real.pi))) x := by
    simpa only [Function.comp_apply, hm_coe] using (hF_deriv x).ofReal_comp
  have hfc := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * Real.pi) hmc_deriv
    (Complex.continuous_ofReal.comp hg_cont) k
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcoeff : (2 * Real.pi * Complex.I * k / ((2 * Real.pi : ℝ) : ℂ)) = Complex.I * k := by
    push_cast; field_simp [hpi]
  rw [smul_eq_mul, hcoeff] at hfc
  simpa [Function.comp_def, g, cbar] using hfc.symm

private theorem coeff_derivative_two_pi {s t : ℝ} (h : s + 1 ≤ t) (a : CircleSobolev t ℂ)
    (n : ℤ) : (derivative (2 * Real.pi) h a).coeff n = (Complex.I * n) • a.coeff n := by
  rw [coeff_derivative]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  push_cast; field_simp [hpi]

private theorem derivative_mulFourierSeries_comm {m g : AddCircle (2 * Real.pi) → ℝ}
    (hm : ContDiff ℝ ∞ fun x : ℝ ↦ m x) (hg : ContDiff ℝ ∞ fun x : ℝ ↦ g x)
    (hfc : ∀ k : ℤ, (Complex.I * k) * AddCircle.fourierCoeff (fun x ↦ (m x : ℂ)) k =
      AddCircle.fourierCoeff (fun x ↦ (g x : ℂ)) k) (u : CircleSobolev 1 ℂ) :
    derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (m x : ℂ)) u) -
      mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (m x : ℂ))
        (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u) =
      mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (g x : ℂ))
        (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u) := by
  set mc : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (m x : ℂ)
  set gc : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (g x : ℂ)
  have hm1 : Summable fun k : ℤ ↦ weight |(1 : ℝ)| k * ‖AddCircle.fourierCoeff mc k‖ :=
    summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hm) _
  have hm0 : Summable fun k : ℤ ↦ weight |(0 : ℝ)| k * ‖AddCircle.fourierCoeff mc k‖ :=
    summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hm) _
  have hg0 : Summable fun k : ℤ ↦ weight |(0 : ℝ)| k * ‖AddCircle.fourierCoeff gc k‖ :=
    summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hg) _
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  rw [coeff_sub, Pi.sub_apply, coeff_derivative_two_pi, coeff_mulFourierSeries hm1,
    coeff_mulFourierSeries hm0, coeff_mulFourierSeries hg0]
  have hs1 : Summable fun k : ℤ ↦
      AddCircle.fourierCoeff gc k • (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u).coeff (n - k) :=
    ((hasSum_mulFourierSeries_apply (s := 0) hg0
        (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)).mapL (coeffCLM n)).summable.congr
      fun k ↦ by simp [coeff_shift]
  have hs2 : Summable fun k : ℤ ↦
      AddCircle.fourierCoeff mc k •
        (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u).coeff (n - k) :=
    ((hasSum_mulFourierSeries_apply (s := 0) hm0
        (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)).mapL
      (coeffCLM n)).summable.congr fun k ↦ by simp [coeff_shift]
  rw [sub_eq_iff_eq_add, ← hs1.tsum_add hs2, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_inclusion, coeff_derivative_two_pi]
  simp only [smul_eq_mul, ← hfc k]; push_cast; ring

private theorem mulFourierSeries_const (c : ℂ) (u : CircleSobolev 0 ℂ) :
    mulFourierSeries (AddCircle.fourierCoeff fun _ : AddCircle (2 * Real.pi) ↦ c) u = c • u := by
  have hfc : AddCircle.fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ c) =
      c • AddCircle.fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) := by
    ext n
    rw [show (fun _ : AddCircle (2 * Real.pi) ↦ c) =
        c • (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) from funext fun _ ↦ by simp,
      AddCircle.fourierCoeff_const_smul]
    rfl
  rw [hfc, mulFourierSeries_smul, smul_apply,
    mulFourierSeries_fourierCoeff_one, ContinuousLinearMap.id_apply]

end AntiderivativeAndCommutator

/-! ### 3. One-Dimensional Periodic ODE Multiplier Estimate -/

section PeriodicODEEstimate

private theorem toLpₗᵢ_mulFourierSeries_real_ae {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) (u : CircleSobolev 0 ℂ) :
    toLpₗᵢ (2 * Real.pi) (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (f x : ℂ)) u)
      =ᵐ[AddCircle.haarAddCircle] fun x ↦ (f x : ℂ) * toLpₗᵢ (2 * Real.pi) u x := by
  let fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp (continuous_of_contDiff_circle hf)⟩
  have hm := mulFourierSeries_fourierCoeff_eq_multiplicationOperator (T := 2 * Real.pi)
    (f := fc) (contDiff_ofReal_circle hf)
  change (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (f x : ℂ)) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ) = _ at hm
  rw [hm]
  filter_upwards [toLpₗᵢ_multiplicationOperator_ae
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ fc) u,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle fc] with x hx₁ hx₂
  rw [hx₁, hx₂]; rfl

private theorem abs_re_inner_mulFourierSeries_mulFourierSeries_le
    {m χ : AddCircle (2 * Real.pi) → ℝ}
    (hm : ContDiff ℝ ∞ fun x : ℝ ↦ m x) (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x)
    (hχ0 : ∀ x, 0 ≤ χ x) {Mm : ℝ} (hMm : ∀ x, |m x| ≤ Mm) (u : CircleSobolev 0 ℂ) :
    |(inner ℂ (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (m x : ℂ)) u)
        (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u)).re| ≤
      Mm * (inner ℂ u (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u)).re := by
  set Mu := mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (m x : ℂ)) u
  set Xu := mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ)) u
  have hL : (inner ℂ Mu Xu).re =
      ∫ x, m x * (χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2) ∂AddCircle.haarAddCircle := by
    have hinner : inner ℂ Mu Xu =
        ∫ x, algebraMap ℝ ℂ (m x * (χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2))
          ∂AddCircle.haarAddCircle := by
      rw [← (toLpₗᵢ (2 * Real.pi)).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toLpₗᵢ_mulFourierSeries_real_ae hm u,
        toLpₗᵢ_mulFourierSeries_real_ae hχ u] with x hxm hxχ
      rw [hxm, hxχ, show (m x : ℂ) * toLpₗᵢ (2 * Real.pi) u x =
          (m x : ℂ) • toLpₗᵢ (2 * Real.pi) u x from rfl,
        show (χ x : ℂ) * toLpₗᵢ (2 * Real.pi) u x =
          (χ x : ℂ) • toLpₗᵢ (2 * Real.pi) u x from rfl,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hinner, integral_ofReal]; rfl
  have hR : (inner ℂ u Xu).re =
      ∫ x, χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have hinner : inner ℂ u Xu =
        ∫ x, algebraMap ℝ ℂ (χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2)
          ∂AddCircle.haarAddCircle := by
      rw [← (toLpₗᵢ (2 * Real.pi)).inner_map_map, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toLpₗᵢ_mulFourierSeries_real_ae hχ u] with x hxχ
      rw [hxχ, show (χ x : ℂ) * toLpₗᵢ (2 * Real.pi) u x =
          (χ x : ℂ) • toLpₗᵢ (2 * Real.pi) u x from rfl,
        inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      push_cast; rfl
    rw [hinner, integral_ofReal]; rfl
  have hint_u : Integrable (fun x ↦ χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2)
      AddCircle.haarAddCircle := by
    refine (L2.integrable_inner (𝕜 := ℂ) (toLpₗᵢ (2 * Real.pi) u)
      (toLpₗᵢ (2 * Real.pi) Xu)).re.congr ?_
    filter_upwards [toLpₗᵢ_mulFourierSeries_real_ae hχ u] with x hxχ
    rw [hxχ, show (χ x : ℂ) * toLpₗᵢ (2 * Real.pi) u x = (χ x : ℂ) • toLpₗᵢ (2 * Real.pi) u x
      from rfl, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    simp [← Complex.ofReal_pow]
  have hint_m : Integrable (fun x ↦ m x * (χ x * ‖toLpₗᵢ (2 * Real.pi) u x‖ ^ 2))
      AddCircle.haarAddCircle := by
    refine (L2.integrable_inner (𝕜 := ℂ) (toLpₗᵢ (2 * Real.pi) Mu)
      (toLpₗᵢ (2 * Real.pi) Xu)).re.congr ?_
    filter_upwards [toLpₗᵢ_mulFourierSeries_real_ae hm u,
      toLpₗᵢ_mulFourierSeries_real_ae hχ u] with x hxm hxχ
    rw [hxm, hxχ, show (m x : ℂ) * toLpₗᵢ (2 * Real.pi) u x = (m x : ℂ) • toLpₗᵢ (2 * Real.pi) u x
      from rfl, show (χ x : ℂ) * toLpₗᵢ (2 * Real.pi) u x = (χ x : ℂ) • toLpₗᵢ (2 * Real.pi) u x
      from rfl, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    simp [← Complex.ofReal_pow]
  rw [hL, hR, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hint_m.abs (hint_u.const_mul Mm) fun x ↦ ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hχ0 x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hMm x) (mul_nonneg (hχ0 x) (sq_nonneg _))

private theorem inner_I_smul_derivative_inclusion (a b : CircleSobolev 1 ℂ) :
    inner ℂ (Complex.I • derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) a)
        (inclusion (show (0 : ℝ) ≤ 1 by norm_num) b) =
      inner ℂ (inclusion (show (0 : ℝ) ≤ 1 by norm_num) a)
        (Complex.I • derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) b) := by
  rw [inner_eq_tsum, inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [coeff_smul, coeff_derivative_two_pi, coeff_inclusion, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, map_mul,
    Complex.conj_I]
  rw [show (starRingEnd ℂ) (n : ℂ) = (n : ℂ) by rw [← Complex.ofReal_intCast, Complex.conj_ofReal]]
  ring

private theorem im_eq_zero_of_conj_eq {z : ℂ} (h : starRingEnd ℂ z = z) : z.im = 0 := by
  have hi := congr_arg Complex.im (show z - starRingEnd ℂ z = 0 by rw [h, sub_self])
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at hi
  linarith

private theorem im_inner_sI_smul_derivative_self (s : ℝ) (u : CircleSobolev 1 ℂ) :
    (inner ℂ (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
      (((s : ℂ) * Complex.I) •
        derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)).im = 0 :=
  im_eq_zero_of_conj_eq <| by
    rw [inner_conj_symm, mul_smul, inner_smul_left, inner_smul_right,
      inner_I_smul_derivative_inclusion, Complex.conj_ofReal]

private theorem im_inner_mulFourierSeries_sI_deriv {χ m : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hm : ContDiff ℝ ∞ fun x : ℝ ↦ m x)
    (hfc : ∀ k : ℤ, (Complex.I * k) * AddCircle.fourierCoeff (fun x ↦ (m x : ℂ)) k =
      AddCircle.fourierCoeff (fun x ↦ (χ x - ∫ y, χ y ∂AddCircle.haarAddCircle : ℂ)) k)
    (s : ℝ) (u : CircleSobolev 1 ℂ) :
    (inner ℂ (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (m x : ℂ))
        (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u))
      (((s : ℂ) * Complex.I) •
        derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)).im =
      (s * (∫ y, χ y ∂AddCircle.haarAddCircle) / 2) *
          ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖ ^ 2 -
        (s / 2) * (inner ℂ (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
          (mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
            (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u))).re := by
  set cbar : ℝ := ∫ y, χ y ∂AddCircle.haarAddCircle
  set ι : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := inclusion (show (0 : ℝ) ≤ 1 by norm_num)
  set D : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set mc : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (m x : ℂ)
  set χc : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (χ x : ℂ)
  set gc : AddCircle (2 * Real.pi) → ℂ := fun x ↦ ((χ x - cbar : ℝ) : ℂ)
  set M_m0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    mulFourierSeries (AddCircle.fourierCoeff mc)
  set M_m1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    mulFourierSeries (AddCircle.fourierCoeff mc)
  set M_χ : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    mulFourierSeries (AddCircle.fourierCoeff χc)
  have hm1 : Summable fun k : ℤ ↦ weight |(1 : ℝ)| k * ‖AddCircle.fourierCoeff mc k‖ :=
    summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hm) _
  have hm0 : Summable fun k : ℤ ↦ weight |(0 : ℝ)| k * ‖AddCircle.fourierCoeff mc k‖ :=
    summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hm) _
  have hιMm : ι (M_m1 u) = M_m0 (ι u) := inclusion_mulFourierSeries _ hm1 hm0 u
  set z : ℂ := inner ℂ (M_m0 (ι u)) (((s : ℂ) * Complex.I) • D u)
  have hcomm : D (M_m1 u) - M_m0 (D u) = mulFourierSeries (AddCircle.fourierCoeff gc) (ι u) :=
    derivative_mulFourierSeries_comm hm (hχ.sub contDiff_const)
      (fun k ↦ by simpa only [Complex.ofReal_sub] using hfc k) u
  have hMg_eq :
      mulFourierSeries (AddCircle.fourierCoeff gc) (ι u) = M_χ (ι u) - (cbar : ℂ) • ι u := by
    have hfc_eq : AddCircle.fourierCoeff gc = AddCircle.fourierCoeff χc +
        AddCircle.fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (-(cbar : ℂ))) := by
      have hint1 : Integrable χc AddCircle.haarAddCircle :=
        (Complex.continuous_ofReal.comp
          (continuous_of_contDiff_circle hχ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      ext n
      rw [show gc = χc + fun _ ↦ (-(cbar : ℂ)) from
            funext fun x ↦ by simp [gc, χc, sub_eq_add_neg],
        AddCircle.fourierCoeff_add hint1 (integrable_const _)]
    have hsχ : Summable fun k : ℤ ↦ weight |(0 : ℝ)| k * ‖AddCircle.fourierCoeff χc k‖ :=
      summable_weight_mul_norm_fourierCoeff_of_contDiff (contDiff_ofReal_circle hχ) _
    have hsc : Summable fun k : ℤ ↦ weight |(0 : ℝ)| k *
        ‖AddCircle.fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (-(cbar : ℂ))) k‖ :=
      summable_weight_mul_norm_fourierCoeff_of_contDiff contDiff_const _
    rw [hfc_eq, mulFourierSeries_add hsχ hsc, add_apply, mulFourierSeries_const,
      neg_smul, sub_eq_add_neg]
  have hconj : starRingEnd ℂ z = inner ℂ (ι u) (((s : ℂ) * Complex.I) • D (M_m1 u)) := by
    dsimp only [z]
    rw [inner_conj_symm, ← hιMm, mul_smul, inner_smul_left, inner_smul_right,
      inner_I_smul_derivative_inclusion, Complex.conj_ofReal, inner_smul_right, mul_assoc]
  have hsym : z = inner ℂ (ι u) (((s : ℂ) * Complex.I) • M_m0 (D u)) := by
    dsimp only [z]; rw [inner_mulFourierSeries_of_real hm, map_smul]
  have hdiff : z - starRingEnd ℂ z =
      ((-(s : ℂ)) * Complex.I) * (inner ℂ (ι u) (M_χ (ι u)) - (cbar : ℂ) * ‖ι u‖ ^ 2) := by
    rw [hconj, hsym, ← inner_sub_right, ← smul_sub,
      show M_m0 (D u) - D (M_m1 u) = -(D (M_m1 u) - M_m0 (D u)) by abel,
      hcomm, hMg_eq, smul_neg, inner_neg_right, inner_smul_right, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]; ring
  have heq := congr_arg Complex.im hdiff
  simp only [← Complex.ofReal_pow, Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_re] at heq
  linarith

private theorem ode_multiplier_estimate {χ m : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x)
    (hm : ContDiff ℝ ∞ fun x : ℝ ↦ m x)
    (hfc : ∀ k : ℤ, (Complex.I * k) * AddCircle.fourierCoeff (fun x ↦ (m x : ℂ)) k =
      AddCircle.fourierCoeff (fun x ↦ (χ x - ∫ y, χ y ∂AddCircle.haarAddCircle : ℂ)) k)
    {Mm : ℝ} (hMm0 : 0 < Mm) (hMm : ∀ x, |m x| ≤ Mm)
    (hcbar : 0 < ∫ y, χ y ∂AddCircle.haarAddCircle)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {σ : ℝ} (hσ : 1 ≤ |σ|) (u : CircleSobolev 1 ℂ) :
    ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) u‖ ≤
      ((1 + 4 * Mm) / ∫ y, χ y ∂AddCircle.haarAddCircle) *
        ‖((s : ℂ) * Complex.I) • derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u -
          ((σ ^ 2 : ℝ) : ℂ) • inclusion (show (0 : ℝ) ≤ 1 by norm_num) u +
          ((σ : ℂ) * Complex.I) •
            mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
              (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)‖ := by
  set cbar : ℝ := ∫ y, χ y ∂AddCircle.haarAddCircle
  set ι := inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set D := derivative (E := ℂ) (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set M_χ := mulFourierSeries (s := 0) (E := ℂ) (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
  set M_m := mulFourierSeries (s := 0) (E := ℂ) (AddCircle.fourierCoeff fun x ↦ (m x : ℂ))
  set g := ((s : ℂ) * Complex.I) • D u - ((σ ^ 2 : ℝ) : ℂ) • ι u + ((σ : ℂ) * Complex.I) • M_χ (ι u)
  have hE_nonneg : 0 ≤ (inner ℂ (ι u) (M_χ (ι u))).re :=
    re_inner_mulFourierSeries_nonneg hχ hχ0 (ι u)
  have henergy : |σ| * (inner ℂ (ι u) (M_χ (ι u))).re ≤ ‖ι u‖ * ‖g‖ := by
    have him_g : (inner ℂ (ι u) g).im = σ * (inner ℂ (ι u) (M_χ (ι u))).re := by
      dsimp only [g]
      rw [inner_add_right, inner_sub_right, Complex.add_im, Complex.sub_im,
        im_inner_sI_smul_derivative_self s u, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_smul_right]
      simp [Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow]
    have hcs : |(inner ℂ (ι u) g).im| ≤ ‖ι u‖ * ‖g‖ :=
      (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (ι u) g)
    rwa [him_g, abs_mul, abs_of_nonneg hE_nonneg] at hcs
  have him_m : (inner ℂ (M_m (ι u)) g).im =
      (s * cbar / 2) * ‖ι u‖ ^ 2 - (s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re +
        σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re := by
    dsimp only [g]
    rw [inner_add_right, inner_sub_right, Complex.add_im, Complex.sub_im,
      im_inner_mulFourierSeries_sI_deriv hχ hm hfc s u, inner_smul_right, inner_smul_right]
    have him_sym : (inner ℂ (M_m (ι u)) (ι u)).im = 0 := by
      rw [inner_mulFourierSeries_of_real hm]; exact im_inner_mulFourierSeries_eq_zero hm (ι u)
    have him_mχ : (inner ℂ (M_m (ι u)) (M_χ (ι u))).im = 0 := im_eq_zero_of_conj_eq <| by
      rw [inner_conj_symm, inner_mulFourierSeries_of_real hχ]
      have hcomm_mχ : M_χ (M_m (ι u)) = M_m (M_χ (ι u)) := by
        have h1 := congr_arg (fun L ↦ L (ι u))
          (mulFourierSeries_fourierCoeff_comp (T := 2 * Real.pi) (s := 0) (E := ℂ)
            (f := fun x ↦ (χ x : ℂ)) (g := fun x ↦ (m x : ℂ))
            (contDiff_ofReal_circle hχ) (contDiff_ofReal_circle hm))
        have h2 := congr_arg (fun L ↦ L (ι u))
          (mulFourierSeries_fourierCoeff_comp (T := 2 * Real.pi) (s := 0) (E := ℂ)
            (f := fun x ↦ (m x : ℂ)) (g := fun x ↦ (χ x : ℂ))
            (contDiff_ofReal_circle hm) (contDiff_ofReal_circle hχ))
        simp only [ContinuousLinearMap.comp_apply] at h1 h2
        rw [h1, h2]
        rw [show (fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ) * (m x : ℂ)) =
          fun x ↦ (m x : ℂ) * (χ x : ℂ) from funext fun x ↦ mul_comm _ _]
      change inner ℂ (ι u) (M_χ (M_m (ι u))) = inner ℂ (M_m (ι u)) (M_χ (ι u))
      rw [hcomm_mχ]
      exact (inner_mulFourierSeries_of_real hm (ι u) (M_χ (ι u))).symm
    simp only [Complex.mul_im, Complex.mul_re, him_sym, him_mχ, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, cbar, ι, M_χ]
    ring
  have hcs_m : |(inner ℂ (M_m (ι u)) g).im| ≤ Mm * ‖ι u‖ * ‖g‖ := by
    have hMm_norm : ‖M_m (ι u)‖ ≤ Mm * ‖ι u‖ :=
      norm_mulFourierSeries_le_of_norm_le (contDiff_ofReal_circle hm)
        (fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hMm x) (ι u)
    exact ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hMm_norm (norm_nonneg _))
  have hmχ_le : |σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re| ≤
      Mm * (|σ| * (inner ℂ (ι u) (M_χ (ι u))).re) := by
    rw [abs_mul]
    calc |σ| * |(inner ℂ (M_m (ι u)) (M_χ (ι u))).re|
        ≤ |σ| * (Mm * (inner ℂ (ι u) (M_χ (ι u))).re) :=
          mul_le_mul_of_nonneg_left
            (abs_re_inner_mulFourierSeries_mulFourierSeries_le hm hχ hχ0 hMm (ι u)) (abs_nonneg _)
      _ = Mm * (|σ| * (inner ℂ (ι u) (M_χ (ι u))).re) := by ring
  have hE_le : (inner ℂ (ι u) (M_χ (ι u))).re ≤ ‖ι u‖ * ‖g‖ :=
    (le_mul_of_one_le_left hE_nonneg hσ).trans henergy
  have hsq : (cbar / 2) * ‖ι u‖ ^ 2 ≤ (1 / 2 + 2 * Mm) * (‖ι u‖ * ‖g‖) := by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heq : s * cbar / 2 * ‖ι u‖ ^ 2 = (inner ℂ (M_m (ι u)) g).im +
        (s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re -
        σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re := by linarith [him_m]
    have htri : (cbar / 2) * ‖ι u‖ ^ 2 ≤
        |(inner ℂ (M_m (ι u)) g).im| + (1 / 2) * (inner ℂ (ι u) (M_χ (ι u))).re +
          |σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re| := by
      calc (cbar / 2) * ‖ι u‖ ^ 2 = |s * cbar / 2 * ‖ι u‖ ^ 2| := by
            rw [abs_mul, abs_div, abs_mul, hsabs, one_mul, abs_of_pos hcbar, abs_of_pos two_pos,
              abs_of_nonneg (sq_nonneg _)]
        _ ≤ |(inner ℂ (M_m (ι u)) g).im + (s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re| +
              |σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re| := by rw [heq]; exact abs_sub _ _
        _ ≤ |(inner ℂ (M_m (ι u)) g).im| + |(s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re| +
              |σ * (inner ℂ (M_m (ι u)) (M_χ (ι u))).re| := by
            linarith [abs_add_le (inner ℂ (M_m (ι u)) g).im
              ((s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re)]
        _ = _ := by
            have h2 : |(s / 2) * (inner ℂ (ι u) (M_χ (ι u))).re| =
                (1 / 2) * (inner ℂ (ι u) (M_χ (ι u))).re := by
              rw [abs_mul, abs_div, hsabs, abs_of_pos two_pos, abs_of_nonneg hE_nonneg]
            rw [h2]
    nlinarith [hcs_m, hmχ_le, henergy, hE_le, hMm0]
  by_cases hu : ‖ι u‖ = 0
  · rw [hu]; exact mul_nonneg (div_nonneg (by positivity) hcbar.le) (norm_nonneg _)
  · have hlin : (cbar / 2) * ‖ι u‖ ≤ (1 / 2 + 2 * Mm) * ‖g‖ :=
      by nlinarith [hsq, lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcbar]; linarith

end PeriodicODEEstimate

/-! ### 4. High-Frequency Uniform `L^2`-Resolvent Estimate -/

section ResolventBound

private theorem norm_freqCutoffProj_le (R : ℝ) (a : CircleSobolev 0 ℂ) :
    ‖freqCutoffProj R a‖ ≤ ‖a‖ := by
  rw [freqCutoffProj_def]; exact norm_freqProj_le _ a

private theorem low_freq_estimate {χ : AddCircle (2 * Real.pi) → ℝ}
    {σ : ℝ} (hσ : 1 ≤ |σ|) (w : CircleSobolev 1 ℂ) :
    (σ ^ 2 / 2) * ‖freqCutoffProj (σ ^ 2 / 2) (inclusion (show (0 : ℝ) ≤ 1 by norm_num) w)‖ ≤
      ‖halfWaveDampedOp χ σ w‖ +
        |σ| * ‖mulFourierSeries (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
          (inclusion (show (0 : ℝ) ≤ 1 by norm_num) w)‖ := by
  set ι := inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set M_χ := mulFourierSeries (s := 0) (E := ℂ) (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
  set R : ℝ := σ ^ 2 / 2
  set f := halfWaveDampedOp χ σ w
  set w_low := freqCutoffProj R (ι w)
  have hσ2 : 0 < σ ^ 2 := by nlinarith [sq_abs σ, lt_of_lt_of_le zero_lt_one hσ]
  have hRpos : 0 < R := by dsimp only [R]; linarith
  have hRHS_eq : freqCutoffProj R f - ((σ : ℂ) * Complex.I) • freqCutoffProj R (M_χ (ι w)) =
      freqCutoffProj R (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
        ((σ ^ 2 : ℝ) : ℂ) • ι w) := by
    dsimp only [f]; rw [halfWaveDampedOp_apply, map_add, map_smul, add_sub_cancel_right]
  have hnorm_low : R * ‖w_low‖ ≤
      ‖freqCutoffProj R (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
        ((σ ^ 2 : ℝ) : ℂ) • ι w)‖ := by
    have hle : ∀ n : ℤ, weight 0 n * ‖w_low.coeff n‖ ≤
        R⁻¹ * (weight 0 n *
          ‖(freqCutoffProj R (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
            ((σ ^ 2 : ℝ) : ℂ) • ι w)).coeff n‖) := by
      intro n
      rw [weight_zero_left, one_mul, one_mul]
      by_cases hn : |(n : ℝ)| ≤ R
      · have hmem : n ∈ {k : ℤ | |(k : ℝ)| ≤ R} := hn
        have hw_c : w_low.coeff n = w.coeff n := by
          dsimp only [w_low]; rw [coeff_freqCutoffProj, Set.indicator_of_mem hmem, coeff_inclusion]
        have hrhs_c :
            (freqCutoffProj R (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
              ((σ ^ 2 : ℝ) : ℂ) • ι w)).coeff n =
              ((|(n : ℝ)| - σ ^ 2 : ℝ) : ℂ) * w.coeff n := by
          rw [coeff_freqCutoffProj, Set.indicator_of_mem hmem, coeff_sub, Pi.sub_apply,
            coeff_absDeriv_two_pi, coeff_smul, Pi.smul_apply, coeff_inclusion]
          simp only [smul_eq_mul]; push_cast; ring
        rw [hw_c, hrhs_c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hgap : R ≤ abs (|(n : ℝ)| - σ ^ 2) := by
          have hle_R : |(n : ℝ)| ≤ σ ^ 2 / 2 := hn
          rw [abs_of_nonpos (by linarith)]; dsimp only [R]; linarith
        rw [← div_eq_inv_mul, le_div_iff₀' hRpos]
        exact mul_le_mul_of_nonneg_right hgap (norm_nonneg _)
      · have hnot : n ∉ {k : ℤ | |(k : ℝ)| ≤ R} := hn
        have hw_c : w_low.coeff n = 0 := by
          dsimp only [w_low]; rw [coeff_freqCutoffProj, Set.indicator_of_notMem hnot]
        rw [hw_c, norm_zero]; positivity
    have hmul := mul_le_mul_of_nonneg_left (norm_le_of_forall_le hle) hRpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul] at hmul
  have h1 : ‖freqCutoffProj R f‖ ≤ ‖f‖ := norm_freqCutoffProj_le R f
  have h2 : ‖((σ : ℂ) * Complex.I) • freqCutoffProj R (M_χ (ι w))‖ ≤ |σ| * ‖M_χ (ι w)‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_freqCutoffProj_le R _) (abs_nonneg _)
  calc R * ‖w_low‖
      ≤ ‖freqCutoffProj R f - ((σ : ℂ) * Complex.I) • freqCutoffProj R (M_χ (ι w))‖ := by
        rw [hRHS_eq]; exact hnorm_low
    _ ≤ ‖freqCutoffProj R f‖ + ‖((σ : ℂ) * Complex.I) • freqCutoffProj R (M_χ (ι w))‖ :=
        norm_sub_le _ _
    _ ≤ ‖f‖ + |σ| * ‖M_χ (ι w)‖ := add_le_add h1 h2

/-- **High-frequency uniform `L^2`-resolvent estimate for the damped half-wave operator.**
For any smooth nonnegative real damping function `χ : AddCircle (2 * Real.pi) → ℝ` that does not
vanish identically, there exist constants `C > 0` and `σ₀ > 0` such that for all `σ : ℝ` with
`σ₀ ≤ |σ|` and all `w ∈ H¹(𝕋; ℂ)`,
`‖inclusion _ w‖ ≤ C * ‖halfWaveDampedOp χ σ w‖`. -/
theorem exists_norm_le_halfWaveDampedOp {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x) (hχne : ∃ x, χ x ≠ 0) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ σ : ℝ, σ₀ ≤ |σ| → ∀ w : CircleSobolev 1 ℂ,
      ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤ C * ‖halfWaveDampedOp χ σ w‖ := by
  set ι := inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set D := derivative (E := ℂ) (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  set M_χ := mulFourierSeries (s := 0) (E := ℂ) (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
  have hcbar : 0 < ∫ y, χ y ∂AddCircle.haarAddCircle :=
    mean_pos_of_nonneg_exists_ne_zero hχ hχ0 hχne
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_contDiff_circle hχ
  have hχM : ∀ x, χ x ≤ M := fun x ↦ (le_abs_self _).trans (hM x)
  obtain ⟨m, hm, hfc⟩ := exists_smooth_antiderivative_circle hχ
  obtain ⟨Mm, hMm0, hMm⟩ := exists_bound_of_contDiff_circle hm
  set K₀ : ℝ := (1 + 4 * Mm) / ∫ y, χ y ∂AddCircle.haarAddCircle
  have hK₀ : 0 < K₀ := div_pos (by positivity) hcbar
  obtain ⟨Ccomm, hCcomm0, hcomm_est⟩ :=
    exists_norm_comm_hardyPosProj_mulFourierSeries_of_cutoff (E := ℂ) (T := 2 * Real.pi)
      (χ := fun x ↦ (χ x : ℂ)) (contDiff_ofReal_circle hχ) (k := 1) zero_le_one
  set A : ℝ := 2 * K₀ * (2 * M * √M + 2 * Ccomm)
  have hA0 : 0 ≤ A := by positivity
  set σ₀ : ℝ := max 1 (16 * (A + 1) ^ 2)
  set B : ℝ := 2 * K₀ * (1 + 4 * M + 2 * M * √M)
  have hB0 : 0 < B := mul_pos (by positivity) (by positivity)
  refine ⟨2 * B, by positivity, σ₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun σ hσ w ↦ ?_⟩
  have hσ1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have hσ_pos : 0 < |σ| := lt_of_lt_of_le zero_lt_one hσ1
  set f := halfWaveDampedOp χ σ w
  have hE_nonneg : 0 ≤ (inner ℂ (ι w) (M_χ (ι w))).re :=
    re_inner_mulFourierSeries_nonneg hχ hχ0 (ι w)
  have hglobal_energy : |σ| * (inner ℂ (ι w) (M_χ (ι w))).re ≤ ‖ι w‖ * ‖f‖ := by
    have him_f : (inner ℂ (ι w) f).im = σ * (inner ℂ (ι w) (M_χ (ι w))).re := by
      dsimp only [f]
      rw [halfWaveDampedOp_apply, inner_add_right, inner_sub_right, Complex.add_im,
        Complex.sub_im, im_inner_inclusion_absDeriv_eq_zero, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_smul_right]
      change (0 - (((σ ^ 2 : ℝ) : ℂ) * (‖ι w‖ ^ 2 : ℂ)).im) +
          (((σ : ℂ) * Complex.I) * inner ℂ (ι w) (M_χ (ι w))).im = _
      simp [Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow]
    have hcs : |(inner ℂ (ι w) f).im| ≤ ‖ι w‖ * ‖f‖ :=
      (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (ι w) f)
    rwa [him_f, abs_mul, abs_of_nonneg hE_nonneg] at hcs
  have hMχ_norm : ‖M_χ (ι w)‖ ≤ (√M / √|σ|) * ((‖ι w‖ + ‖f‖) / 2) := by
    have hsq1 := norm_mulFourierSeries_sq_le_mul_re_inner hχ hχ0 hχM (ι w)
    have hsq2 : (inner ℂ (ι w) (M_χ (ι w))).re ≤ (‖ι w‖ * ‖f‖) / |σ| :=
      (le_div_iff₀' hσ_pos).2 hglobal_energy
    have hamgm : ‖ι w‖ * ‖f‖ ≤ ((‖ι w‖ + ‖f‖) / 2) ^ 2 := by nlinarith [sq_nonneg (‖ι w‖ - ‖f‖)]
    have hsq3 : ‖M_χ (ι w)‖ ^ 2 ≤ ((√M / √|σ|) * ((‖ι w‖ + ‖f‖) / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hM0.le, Real.sq_sqrt hσ_pos.le]
      calc ‖M_χ (ι w)‖ ^ 2
          ≤ M * (inner ℂ (ι w) (M_χ (ι w))).re := hsq1
        _ ≤ M * ((‖ι w‖ * ‖f‖) / |σ|) := mul_le_mul_of_nonneg_left hsq2 hM0.le
        _ = (M / |σ|) * (‖ι w‖ * ‖f‖) := by ring
        _ ≤ (M / |σ|) * ((‖ι w‖ + ‖f‖) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hamgm (div_nonneg hM0.le hσ_pos.le)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq3
  set R : ℝ := σ ^ 2 / 2
  set w_low := freqCutoffProj R (ι w)
  set w_high := ι w - w_low
  have hσ2_eq : σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
  have hlow_scaled : |σ| * ‖w_low‖ ≤ (2 / |σ|) * ‖f‖ + 2 * ‖M_χ (ι w)‖ := by
    have hlow := low_freq_estimate (χ := χ) hσ1 w
    have hmul : |σ| * ((|σ| / 2) * ‖w_low‖) ≤ ‖f‖ + |σ| * ‖M_χ (ι w)‖ := by
      rwa [show |σ| * ((|σ| / 2) * ‖w_low‖) = (σ ^ 2 / 2) * ‖w_low‖ by rw [hσ2_eq]; ring]
    have hdiv := (le_div_iff₀' hσ_pos).2 hmul
    rw [add_div, mul_div_cancel_left₀ _ hσ_pos.ne'] at hdiv
    linarith [show 2 * (‖f‖ / |σ|) = (2 / |σ|) * ‖f‖ by ring]
  set comm_w := hardyPosProj (M_χ (ι w)) - M_χ (hardyPosProj (ι w))
  have hcomm_split : comm_w =
      (hardyPosProj (M_χ w_low) - M_χ (hardyPosProj w_low)) +
      (hardyPosProj (M_χ w_high) - M_χ (hardyPosProj w_high)) := by
    have hsplit : ι w = w_low + w_high := by simp [w_high]
    dsimp only [comm_w]; conv_lhs => rw [hsplit, map_add, map_add, map_add, map_add]
    abel
  have hMχ_op (v : CircleSobolev 0 ℂ) : ‖M_χ v‖ ≤ M * ‖v‖ :=
    norm_mulFourierSeries_le_of_norm_le (contDiff_ofReal_circle hχ)
      (fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x) v
  have hcomm_low : ‖hardyPosProj (M_χ w_low) - M_χ (hardyPosProj w_low)‖ ≤ 2 * M * ‖w_low‖ := by
    calc ‖hardyPosProj (M_χ w_low) - M_χ (hardyPosProj w_low)‖
        ≤ ‖hardyPosProj (M_χ w_low)‖ + ‖M_χ (hardyPosProj w_low)‖ := norm_sub_le _ _
      _ ≤ ‖M_χ w_low‖ + M * ‖hardyPosProj w_low‖ :=
          add_le_add (norm_hardyPosProj_le _) (hMχ_op _)
      _ ≤ M * ‖w_low‖ + M * ‖w_low‖ :=
          add_le_add (hMχ_op _) (mul_le_mul_of_nonneg_left (norm_hardyPosProj_le _) hM0.le)
      _ = 2 * M * ‖w_low‖ := by ring
  have hwh_cut : freqCutoffProj R w_high = 0 := by
    dsimp only [w_high, w_low]
    rw [map_sub, freqCutoffProj_def, freqProj_freqProj, Set.inter_self, sub_self]
  have hwh_norm : ‖w_high‖ ≤ ‖ι w‖ := by
    have hsum := congr_arg (fun L ↦ L (ι w))
      (freqProj_add_compl (s := 0) (E := ℂ) {n : ℤ | |(n : ℝ)| ≤ R})
    simp only [add_apply, one_apply_eq_self] at hsum
    have hcompl : w_high = freqProj ({n : ℤ | |(n : ℝ)| ≤ R}ᶜ) (ι w) := by
      dsimp only [w_high, w_low]; rw [freqCutoffProj_def]; exact (eq_sub_of_add_eq' hsum).symm
    rw [hcompl]; exact norm_freqProj_le _ _
  have hcomm_high : ‖hardyPosProj (M_χ w_high) - M_χ (hardyPosProj w_high)‖ ≤
      (2 * Ccomm / σ ^ 2) * ‖ι w‖ := by
    have hc := hcomm_est R (by positivity) w_high hwh_cut
    have hrpow : (1 + R) ^ (-(1 : ℝ)) ≤ 2 / σ ^ 2 := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + R), Real.rpow_one]
      calc (1 + R)⁻¹ ≤ (σ ^ 2 / 2)⁻¹ := inv_anti₀ (by rw [hσ2_eq]; positivity)
              (by dsimp only [R]; linarith)
        _ = 2 / σ ^ 2 := by field_simp
    calc ‖hardyPosProj (M_χ w_high) - M_χ (hardyPosProj w_high)‖
        ≤ Ccomm * (1 + R) ^ (-(1 : ℝ)) * ‖w_high‖ := hc
      _ ≤ Ccomm * (2 / σ ^ 2) * ‖ι w‖ := by gcongr
      _ = (2 * Ccomm / σ ^ 2) * ‖ι w‖ := by ring
  have hcomm_total : |σ| * ‖comm_w‖ ≤
      (4 * M + 2 * M * √M) * ‖f‖ + (2 * M * √M + 2 * Ccomm) / √|σ| * ‖ι w‖ := by
    have htri : ‖comm_w‖ ≤ 2 * M * ‖w_low‖ + (2 * Ccomm / σ ^ 2) * ‖ι w‖ := by
      rw [hcomm_split]; exact (norm_add_le _ _).trans (add_le_add hcomm_low hcomm_high)
    have hmul : |σ| * ‖comm_w‖ ≤ 2 * M * (|σ| * ‖w_low‖) + (2 * Ccomm / |σ|) * ‖ι w‖ := by
      have heq : |σ| * ((2 * Ccomm / σ ^ 2) * ‖ι w‖) = (2 * Ccomm / |σ|) * ‖ι w‖ := by
        rw [hσ2_eq]; field_simp [hσ_pos.ne']
      calc |σ| * ‖comm_w‖
          ≤ |σ| * (2 * M * ‖w_low‖ + (2 * Ccomm / σ ^ 2) * ‖ι w‖) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = 2 * M * (|σ| * ‖w_low‖) + (2 * Ccomm / |σ|) * ‖ι w‖ := by linarith
    have hsqrt_ge : 1 ≤ √|σ| := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hσ1
    have hsqrt_le : √|σ| ≤ |σ| := by nlinarith [Real.sq_sqrt hσ_pos.le, hsqrt_ge]
    have hlow_bound : 2 * M * (|σ| * ‖w_low‖) ≤
        (4 * M + 2 * M * √M) * ‖f‖ + (2 * M * √M / √|σ|) * ‖ι w‖ := by
      have h1 : 2 * M * ((2 / |σ|) * ‖f‖) ≤ 4 * M * ‖f‖ := by
        calc 2 * M * ((2 / |σ|) * ‖f‖) = (2 / |σ|) * (2 * M * ‖f‖) := by ring
          _ ≤ 2 * (2 * M * ‖f‖) :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ_pos).2 (by linarith)) (by positivity)
          _ = 4 * M * ‖f‖ := by ring
      have hm1 : 4 * M * ‖M_χ (ι w)‖ ≤
          (2 * M * √M / √|σ|) * ‖f‖ + (2 * M * √M / √|σ|) * ‖ι w‖ := by
        calc 4 * M * ‖M_χ (ι w)‖
            ≤ 4 * M * ((√M / √|σ|) * ((‖ι w‖ + ‖f‖) / 2)) :=
              mul_le_mul_of_nonneg_left hMχ_norm (by positivity)
          _ = (2 * M * √M / √|σ|) * ‖f‖ + (2 * M * √M / √|σ|) * ‖ι w‖ := by ring
      have hm2 : (2 * M * √M / √|σ|) * ‖f‖ ≤ 2 * M * √M * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right (by positivity) hsqrt_ge))
          (norm_nonneg f)
      have h3 := mul_le_mul_of_nonneg_left hlow_scaled (by positivity : (0 : ℝ) ≤ 2 * M)
      linarith
    have hhigh_bound : (2 * Ccomm / |σ|) * ‖ι w‖ ≤ (2 * Ccomm / √|σ|) * ‖ι w‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_le) (norm_nonneg _)
    calc |σ| * ‖comm_w‖
        ≤ 2 * M * (|σ| * ‖w_low‖) + (2 * Ccomm / |σ|) * ‖ι w‖ := hmul
      _ ≤ ((4 * M + 2 * M * √M) * ‖f‖ + (2 * M * √M / √|σ|) * ‖ι w‖) +
            (2 * Ccomm / √|σ|) * ‖ι w‖ := add_le_add hlow_bound hhigh_bound
      _ = (4 * M + 2 * M * √M) * ‖f‖ + (2 * M * √M + 2 * Ccomm) / √|σ| * ‖ι w‖ := by ring
  set u_pos : CircleSobolev 1 ℂ := hardyPosProj w
  set u_neg : CircleSobolev 1 ℂ := hardyNegProj w
  have hι_pos : ι u_pos = hardyPosProj (ι w) := by ext n; simp [u_pos, ι, coeff_hardyPosProj]
  have hι_neg : ι u_neg = hardyNegProj (ι w) := by ext n; simp [u_neg, ι, coeff_hardyNegProj]
  have hP_pos_abs : hardyPosProj (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w) =
      (((-1 : ℝ) : ℂ) * Complex.I) • D u_pos := by
    have hcomm_abs :
        hardyPosProj (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w) =
          absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u_pos := by
      ext n; simp only [u_pos, coeff_hardyPosProj, coeff_absDeriv_two_pi]
      by_cases hn : 0 ≤ n <;> simp [hn]
    rw [hcomm_abs]
    have hpol := congr_arg (fun L ↦ L w)
      (absDeriv_comp_hardyPosProj (E := ℂ) (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num))
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hpol
    simpa [u_pos, D] using hpol
  have hP_neg_abs : hardyNegProj (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w) =
      (((1 : ℝ) : ℂ) * Complex.I) • D u_neg := by
    have hcomm_abs :
        hardyNegProj (absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w) =
          absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) u_neg := by
      ext n; simp only [u_neg, coeff_hardyNegProj, coeff_absDeriv_two_pi]
      by_cases hn : n < 0 <;> simp [hn]
    rw [hcomm_abs]
    have hpol := congr_arg (fun L ↦ L w)
      (absDeriv_comp_hardyNegProj (E := ℂ) (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num))
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hpol
    simpa [u_neg, D] using hpol
  have hg_pos_eq :
      (((-1 : ℝ) : ℂ) * Complex.I) • D u_pos - ((σ ^ 2 : ℝ) : ℂ) • ι u_pos +
        ((σ : ℂ) * Complex.I) • M_χ (ι u_pos) =
      hardyPosProj f - ((σ : ℂ) * Complex.I) • comm_w := by
    dsimp only [f, comm_w]
    rw [halfWaveDampedOp_apply, map_add, map_sub, map_smul, map_smul, hP_pos_abs, hι_pos, smul_sub]
    abel
  have hcomm_neg : hardyNegProj (M_χ (ι w)) - M_χ (hardyNegProj (ι w)) = -comm_w := by
    have h1 := congr_arg (fun L ↦ L (M_χ (ι w))) (hardyPosProj_add_hardyNegProj (s := 0) (E := ℂ))
    have h2 := congr_arg (fun L ↦ L (ι w)) (hardyPosProj_add_hardyNegProj (s := 0) (E := ℂ))
    simp only [add_apply, one_apply_eq_self] at h1 h2
    have h3 : M_χ (ι w) = M_χ (hardyPosProj (ι w)) + M_χ (hardyNegProj (ι w)) := by
      conv_lhs => rw [← h2, map_add]
    dsimp only [comm_w]; rw [eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h3.symm]; abel
  have hg_neg_eq :
      (((1 : ℝ) : ℂ) * Complex.I) • D u_neg - ((σ ^ 2 : ℝ) : ℂ) • ι u_neg +
        ((σ : ℂ) * Complex.I) • M_χ (ι u_neg) =
      hardyNegProj f + ((σ : ℂ) * Complex.I) • comm_w := by
    dsimp only [f]
    rw [halfWaveDampedOp_apply, map_add, map_sub, map_smul, map_smul, hP_neg_abs, hι_neg,
      show hardyNegProj (M_χ (ι w)) = M_χ (hardyNegProj (ι w)) - comm_w by
        rw [sub_eq_iff_eq_add.1 hcomm_neg]; abel, smul_sub]
    abel
  have hnorm_smul_comm : ‖((σ : ℂ) * Complex.I) • comm_w‖ = |σ| * ‖comm_w‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have h_pos' : ‖ι u_pos‖ ≤ K₀ * (‖f‖ + |σ| * ‖comm_w‖) :=
    (ode_multiplier_estimate hχ hχ0 hm hfc hMm0 hMm hcbar (Or.inr rfl) hσ1 u_pos).trans <| by
      rw [hg_pos_eq]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by rw [hnorm_smul_comm]; linarith [norm_hardyPosProj_le f]))
        hK₀.le
  have h_neg' : ‖ι u_neg‖ ≤ K₀ * (‖f‖ + |σ| * ‖comm_w‖) :=
    (ode_multiplier_estimate hχ hχ0 hm hfc hMm0 hMm hcbar (Or.inl rfl) hσ1 u_neg).trans <| by
      rw [hg_neg_eq]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (by rw [hnorm_smul_comm]; linarith [norm_hardyNegProj_le f]))
        hK₀.le
  have hsum_w : ‖ι w‖ ≤ ‖ι u_pos‖ + ‖ι u_neg‖ := by
    have hadd := congr_arg (fun L ↦ L (ι w)) (hardyPosProj_add_hardyNegProj (s := 0) (E := ℂ))
    simp only [add_apply, one_apply_eq_self] at hadd
    rw [← hadd, ← hι_pos, ← hι_neg]; exact norm_add_le _ _
  have hcomb : ‖ι w‖ ≤ B * ‖f‖ + (A / √|σ|) * ‖ι w‖ := by
    calc ‖ι w‖ ≤ 2 * K₀ * (‖f‖ + |σ| * ‖comm_w‖) := by linarith
      _ ≤ 2 * K₀ * (‖f‖ + ((4 * M + 2 * M * √M) * ‖f‖ +
            (2 * M * √M + 2 * Ccomm) / √|σ| * ‖ι w‖)) := by gcongr
      _ = B * ‖f‖ + (A / √|σ|) * ‖ι w‖ := by dsimp only [A, B]; ring
  have habsorb : A / √|σ| ≤ 1 / 2 := by
    have hsq_rt : 4 * (A + 1) ≤ √|σ| := by
      have h1 := Real.sqrt_le_sqrt ((le_max_right _ _).trans hσ)
      rwa [show 16 * (A + 1) ^ 2 = (4 * (A + 1)) ^ 2 by ring,
        Real.sqrt_sq (by positivity : 0 ≤ 4 * (A + 1))] at h1
    rw [div_le_iff₀ (by positivity : 0 < √|σ|)]; linarith
  have hfinal : (A / √|σ|) * ‖ι w‖ ≤ (1 / 2) * ‖ι w‖ :=
    mul_le_mul_of_nonneg_right habsorb (norm_nonneg _)
  linarith

end ResolventBound

/-! ### 5. Fredholm Alternative and Uniform Resolvent Invertibility -/

section FredholmAndEquiv

private def shiftedAbsDerivEquiv : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
  fourierMultiplierEquiv (s := 1) (t := 0) (E := ℂ)
    (fun n ↦ ((1 + |(n : ℝ)| : ℝ) : ℂ)) (c := 1) (C := 1) zero_lt_one
    (fun n ↦ by
      rw [weight_zero_left, one_mul, one_mul, weight_def, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
    (fun n ↦ by
      rw [weight_zero_left, one_mul, one_mul, weight_def, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])

private theorem shiftedAbsDerivEquiv_apply (w : CircleSobolev 1 ℂ) :
    shiftedAbsDerivEquiv w =
      absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w +
        inclusion (show (0 : ℝ) ≤ 1 by norm_num) w := by
  ext n
  rw [shiftedAbsDerivEquiv, coeff_fourierMultiplierEquiv, coeff_add, Pi.add_apply,
    coeff_absDeriv_two_pi, coeff_inclusion]
  simp only [smul_eq_mul]; push_cast; ring

/-- **Fredholm bijectivity for the damped half-wave operator.**
For any real function `χ : AddCircle (2 * Real.pi) → ℝ` and any `σ : ℝ`, if
`halfWaveDampedOp χ σ` is injective, then it is bijective. -/
theorem bijective_halfWaveDampedOp_of_injective {χ : AddCircle (2 * Real.pi) → ℝ} {σ : ℝ}
    (hinj : Function.Injective (halfWaveDampedOp χ σ)) :
    Function.Bijective (halfWaveDampedOp χ σ) := by
  set ι := inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set M_χ := mulFourierSeries (s := 0) (E := ℂ) (AddCircle.fourierCoeff fun x ↦ (χ x : ℂ))
  set B_op : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (-(((σ ^ 2 + 1 : ℝ) : ℂ))) • ContinuousLinearMap.id ℂ _ + ((σ : ℂ) * Complex.I) • M_χ
  set K : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := B_op.comp ι
  have hdecomp : halfWaveDampedOp χ σ = shiftedAbsDerivEquiv.toContinuousLinearMap + K := by
    ext w n
    simp only [halfWaveDampedOp_apply, add_apply, ContinuousLinearEquiv.coe_coe,
      shiftedAbsDerivEquiv_apply, K, B_op, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, coeff_add, coeff_sub, coeff_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  set A : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    -(shiftedAbsDerivEquiv.symm.toContinuousLinearMap.comp K)
  have hA_comp : IsCompactOperator A := by
    have hK : IsCompactOperator K :=
      (isCompactOperator_inclusion (E := ℂ) (show (0 : ℝ) < 1 by norm_num)).clm_comp B_op
    have h1 : IsCompactOperator
        (fun w ↦ -((shiftedAbsDerivEquiv.symm.toContinuousLinearMap.comp K) w)) :=
      (hK.clm_comp shiftedAbsDerivEquiv.symm.toContinuousLinearMap).neg
    convert h1 using 1
  have hfactor : shiftedAbsDerivEquiv.toContinuousLinearMap.comp
      ((1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) - A) = halfWaveDampedOp χ σ := by
    ext w n
    have h1 : shiftedAbsDerivEquiv (((1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) - A) w) =
        halfWaveDampedOp χ σ w := by
      rw [sub_apply, one_apply_eq_self, hdecomp, add_apply]
      simp only [A, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        sub_neg_eq_add, map_add, ContinuousLinearEquiv.apply_symm_apply]
    exact congr_arg (fun c : CircleSobolev 0 ℂ ↦ c.coeff n) h1
  have hno_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℂ (CircleSobolev 1 ℂ)) 1 := by
    intro heig
    rw [Module.End.hasEigenvalue_iff] at heig
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem
    have hAv : A v = v := hv_mem
    have h0 : halfWaveDampedOp χ σ v = 0 := by
      rw [← hfactor, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
      change shiftedAbsDerivEquiv (v - A v) = 0
      rw [hAv, sub_self, map_zero]
    exact hv_ne (hinj (h0.trans (map_zero _).symm))
  have hres : (1 : ℂ) ∈ resolventSet ℂ A :=
    (hA_comp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hno_eig
  rw [spectrum.mem_resolventSet_iff] at hres
  have hbij_1A : Function.Bijective ((1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) - A) :=
    ContinuousLinearMap.isUnit_iff_bijective.1 (by simpa using hres)
  rw [← hfactor]
  exact shiftedAbsDerivEquiv.bijective.comp hbij_1A

/-- The damped half-wave operator upgraded to a continuous linear equivalence
`CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ` whenever it is injective. -/
def halfWaveDampedOpEquiv {χ : AddCircle (2 * Real.pi) → ℝ} {σ : ℝ}
    (hinj : Function.Injective (halfWaveDampedOp χ σ)) :
    CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
  ContinuousLinearEquiv.ofBijective (halfWaveDampedOp χ σ)
    (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (bijective_halfWaveDampedOp_of_injective hinj).2)

/-- Evaluation of `halfWaveDampedOpEquiv`. -/
@[simp]
theorem halfWaveDampedOpEquiv_apply {χ : AddCircle (2 * Real.pi) → ℝ} {σ : ℝ}
    (hinj : Function.Injective (halfWaveDampedOp χ σ)) (w : CircleSobolev 1 ℂ) :
    halfWaveDampedOpEquiv hinj w = halfWaveDampedOp χ σ w := (rfl)

/-- `L^2 → L^2` operator norm bound on the inverse of `halfWaveDampedOpEquiv` from an a priori
`L^2` bound `‖inclusion _ w‖ ≤ C * ‖halfWaveDampedOp χ σ w‖`. -/
theorem norm_inclusion_comp_halfWaveDampedOpEquiv_symm_le
    {χ : AddCircle (2 * Real.pi) → ℝ} {σ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : CircleSobolev 1 ℂ,
      ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤ C * ‖halfWaveDampedOp χ σ w‖)
    (hinj : Function.Injective (halfWaveDampedOp χ σ)) :
    ‖(inclusion (show (0 : ℝ) ≤ 1 by norm_num)).comp
        (halfWaveDampedOpEquiv hinj).symm.toContinuousLinearMap‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have h1 := hbound ((halfWaveDampedOpEquiv hinj).symm f)
  rwa [← halfWaveDampedOpEquiv_apply hinj, ContinuousLinearEquiv.apply_symm_apply] at h1

/-- **High-frequency uniform invertibility and `L^2 → L^2` resolvent bound.**
Under `χ ∈ C^∞`, `χ ≥ 0`, and `∃ x, χ x ≠ 0`, there exist `C > 0` and `σ₀ > 0` such that for
every `σ : ℝ` with `σ₀ ≤ |σ|`, `halfWaveDampedOp χ σ` extends to a continuous linear equivalence
`e : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ` with `‖inclusion _ ∘L e.symm‖ ≤ C`. -/
theorem exists_halfWaveDampedOpEquiv_norm_le {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχ0 : ∀ x, 0 ≤ χ x) (hχne : ∃ x, χ x ≠ 0) :
    ∃ C > 0, ∃ σ₀ > 0, ∀ σ : ℝ, σ₀ ≤ |σ| →
      ∃ e : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ,
        (∀ w, e w = halfWaveDampedOp χ σ w) ∧
        ‖(inclusion (show (0 : ℝ) ≤ 1 by norm_num)).comp e.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C, hC, σ₀, hσ₀, hbound⟩ := exists_norm_le_halfWaveDampedOp hχ hχ0 hχne
  refine ⟨C, hC, σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hinj : Function.Injective (halfWaveDampedOp χ σ) := by
    intro w₁ w₂ h
    have hsub : halfWaveDampedOp χ σ (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hι0 : inclusion (show (0 : ℝ) ≤ 1 by norm_num) (w₁ - w₂) = 0 :=
      norm_le_zero_iff.1 (by simpa [hsub] using hbound σ hσ (w₁ - w₂))
    exact sub_eq_zero.1
      (inclusion_injective (show (0 : ℝ) ≤ 1 by norm_num) (hι0.trans (map_zero _).symm))
  exact ⟨halfWaveDampedOpEquiv hinj, halfWaveDampedOpEquiv_apply hinj,
    norm_inclusion_comp_halfWaveDampedOpEquiv_symm_le hC.le (hbound σ hσ) hinj⟩

end FredholmAndEquiv

/-! ### 6. Concrete Nontrivial Witnesses on `AddCircle (2 * Real.pi)` -/

section Witnesses

private theorem contDiff_fourier_one_two_pi :
    ContDiff ℝ ∞ fun x : ℝ ↦
      AddCircle.fourier (T := 2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) := by
  have hfun : (fun x : ℝ ↦ AddCircle.fourier (T := 2 * Real.pi) 1 (x : AddCircle (2 * Real.pi))) =
      fun x : ℝ ↦ Complex.exp
        (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) := by
    ext x; rw [AddCircle.fourier_coe_apply]
  rw [hfun]
  have hof : ContDiff ℝ ∞ fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

/-- **Positive damping witness:** `χ(x) = 1 + (fourier 1 x).re` on `AddCircle (2 * Real.pi)` is
smooth, nonnegative, nonzero at `0` (`χ 0 = 2`), and satisfies the uniform high-frequency
resolvent bound `exists_halfWaveDampedOpEquiv_norm_le`. -/
theorem witness_halfWaveDampedOp_pos :
    let χ : AddCircle (2 * Real.pi) → ℝ := fun x ↦ 1 + (AddCircle.fourier 1 x).re
    ContDiff ℝ ∞ (fun x : ℝ ↦ χ x) ∧ (∀ x, 0 ≤ χ x) ∧ (∃ x, χ x ≠ 0) ∧
      ∃ C > 0, ∃ σ₀ > 0, ∀ σ : ℝ, σ₀ ≤ |σ| →
        ∃ e : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ,
          (∀ w, e w = halfWaveDampedOp χ σ w) ∧
          ‖(inclusion (show (0 : ℝ) ≤ 1 by norm_num)).comp e.symm.toContinuousLinearMap‖ ≤ C := by
  intro χ
  have hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x :=
    contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_fourier_one_two_pi)
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ by
    have hre : |(AddCircle.fourier (T := 2 * Real.pi) 1 x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by simp [AddCircle.fourier_apply])
    have ⟨h1, _⟩ := abs_le.1 hre
    dsimp only [χ]; linarith
  have hχne : ∃ x, χ x ≠ 0 := ⟨0, by dsimp only [χ]; simp⟩
  exact ⟨hχ, hχ0, hχne, exists_halfWaveDampedOpEquiv_norm_le hχ hχ0 hχne⟩

/-- **Sharpness witness (`χ = 0`):** without damping, `halfWaveDampedOp 0 n` kills the nonzero
Fourier mode `single (n ^ 2 : ℤ) 1` for every `n : ℕ`, so it fails to be injective at arbitrarily
large frequencies `σ = n`. -/
theorem witness_halfWaveDampedOp_zero_not_injective (n : ℕ) :
    halfWaveDampedOp 0 (n : ℝ) (single ((n : ℤ) ^ 2) (1 : ℂ)) = 0 ∧
      (single (s := 1) ((n : ℤ) ^ 2) (1 : ℂ)) ≠ 0 := by
  constructor
  · ext k
    rw [halfWaveDampedOp_apply, coeff_add, Pi.add_apply, coeff_sub, Pi.sub_apply,
      coeff_absDeriv_two_pi, coeff_smul, coeff_smul, Pi.smul_apply, Pi.smul_apply,
      coeff_inclusion, coeff_zero]
    have hM0 : mulFourierSeries (s := 0) (E := ℂ)
        (AddCircle.fourierCoeff fun x : AddCircle (2 * Real.pi) ↦
          (((0 : AddCircle (2 * Real.pi) → ℝ) x) : ℂ)) = 0 := by
      have hfc0 : AddCircle.fourierCoeff
          (fun x : AddCircle (2 * Real.pi) ↦ (((0 : AddCircle (2 * Real.pi) → ℝ) x) : ℂ)) = 0 := by
        ext m; simp [AddCircle.fourierCoeff]
      have h0 := mulFourierSeries_smul (s := 0) (E := ℂ) (g := 0) (0 : ℂ)
      rw [hfc0]; simpa using h0
    simp only [hM0, zero_apply, coeff_zero, smul_eq_mul, coeff_single]
    by_cases hk : k = (n : ℤ) ^ 2
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · intro h0
    have hc := congr_arg (fun c : CircleSobolev 1 ℂ ↦ c.coeff ((n : ℤ) ^ 2)) h0
    simp at hc

end Witnesses

end TauCeti.CircleSobolev
