/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.DelayDifferential.LinearStability
public import PaperLib.Analysis.ODE.DelayDifferential.Quasipolynomial

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Bromwich Exponential Decay and Principle of Linearized Exponential Stability

Spectral-gap exponential decay of the fundamental matrix solution (via Laplace transforms,
analytic continuation of the regularized resolvent, Fourier inversion, and Cauchy rectangle
contour shifting), together with the nonlinear principle of linearized exponential stability for
discrete-delay differential equations $\dot{x}(t) = J_0 x(t) + J_1 x(t - \tau) +
g(x(t), x(t - \tau))$ ($\tau \ge 0$).

## Main declarations

* `ODE.exists_bromwich_exp_decay_discreteDelay`: spectral gap `γ₀ > 0` and exponential decay
  `‖fundamentalOp A₀ A₁ τ t‖ ≤ K * exp (-β * t)` and `‖fundamentalMatrix J₀ J₁ τ t *ᵥ v‖ ≤
  K * exp (-β * t) * ‖v‖` for every `β ∈ (0, γ₀)`.
* `ODE.exists_origin_tangency_of_hasFDerivAt_zero`: superlinear origin-tangency condition from
  `g (0, 0) = 0` and `HasFDerivAt g 0 (0, 0)`.
* `ODE.exists_linearized_exp_stability_discreteDelay`: finite-horizon nonlinear principle of
  linearized exponential stability on `[-τ, T]` for arbitrary `T ≥ 0`.
* `ODE.exists_linearized_exp_stability_discreteDelay_Ici`: global nonlinear principle of linearized
  exponential stability on `[-τ, ∞)`.
* `ODE.delayed_cubic_local_exp_stability_witness` & `ODE.sharpness_nondecaying_at_pi_div_two`:
  local exponential stability of `x'(t) = -x(t - τ) - x(t)^3` on `[0, π / 2)` and sharpness at
  `τ = π / 2`.

## References

* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped FourierTransform Interval Matrix Real RealInnerProductSpace

namespace ODE

/-! ### Measure-Theoretic Helpers and Complex Operator Laplace Inversion -/

section BromwichInternal

private lemma ae_ne_real' (a : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp

private lemma intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero' {F : Type*}
    [NormedAddCommGroup F] {X : ℝ → F}
    (hcont : ContinuousOn X (Ici 0)) (hneg : ∀ t < 0, X t = 0) (a b : ℝ) :
    IntervalIntegrable X volume a b := by
  suffices ∀ u v : ℝ, u ≤ v → IntervalIntegrable X volume u v from
    (le_total a b).elim (this a b) fun hba ↦ (this b a hba).symm
  intro u v huv
  have hnp : ∀ c d : ℝ, c ≤ d → d ≤ 0 → IntervalIntegrable X volume c d := fun c d hcd hd0 ↦
    (intervalIntegrable_const (c := (0 : F))).congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae (ae_ne_real' 0)] with s hs hs0
      rw [uIoc_of_le hcd] at hs; exact (hneg s (lt_of_le_of_ne (hs.2.trans hd0) hs0)).symm)
  by_cases hv0 : v ≤ 0
  · exact hnp u v huv hv0
  · by_cases hu0 : 0 ≤ u
    · exact (hcont.mono (uIcc_of_le huv ▸ Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hu0))).intervalIntegrable
    · exact (hnp u 0 (lt_of_not_ge hu0).le le_rfl).trans
        ((hcont.mono (uIcc_of_le (lt_of_not_ge hv0).le ▸ Icc_subset_Ici_self)).intervalIntegrable)

private lemma aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero' {F : Type*}
    [NormedAddCommGroup F] {X : ℝ → F}
    (hcont : ContinuousOn X (Ici 0)) (hneg : ∀ t < 0, X t = 0) :
    AEStronglyMeasurable X volume := by
  refine ((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
    (hcont.aestronglyMeasurable measurableSet_Ici)).congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (mem_Ici.mpr ht)]
  · simp [Set.indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge ht)), hneg t (lt_of_not_ge ht)]

private noncomputable def linOpC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := A.mulVecLin.toContinuousLinearMap

private lemma linOpC_one {d : ℕ} : linOpC (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext v i; simp [linOpC]

private lemma linOpC_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    linOpC (A - B) = linOpC A - linOpC B := by ext v i; simp [linOpC]

private lemma linOpC_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    linOpC (c • A) = c • linOpC A := by ext v i; simp [linOpC]

private lemma linOpC_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    linOpC (A * B) = linOpC A * linOpC B := by ext v i; simp [linOpC, Matrix.mulVec_mulVec]

private noncomputable def charMatC {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  z • (1 : Matrix (Fin d) (Fin d) ℂ) - J₀.map Complex.ofReal -
    Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal

private noncomputable def charOpC {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  z • (1 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) - linOpC (J₀.map Complex.ofReal) -
    Complex.exp (-z * (τ : ℂ)) • linOpC (J₁.map Complex.ofReal)

private lemma charOpC_eq_linOpC {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (z : ℂ) :
    charOpC J₀ J₁ τ z = linOpC (charMatC J₀ J₁ τ z) := by
  rw [charOpC, charMatC, linOpC_sub, linOpC_sub, linOpC_smul, linOpC_smul, linOpC_one]

private lemma differentiable_charOpC {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    Differentiable ℂ (charOpC J₀ J₁ τ) :=
  ((differentiable_id.smul_const (1 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).sub
    (differentiable_const _)).sub (((differentiable_id.neg.mul_const (τ : ℂ)).cexp).smul_const _)

private lemma isUnit_charOpC_of_det_ne_zero {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) (hdet : discreteDelayCharFun J₀ J₁ τ z ≠ 0) :
    IsUnit (charOpC J₀ J₁ τ z) ∧
      Ring.inverse (charOpC J₀ J₁ τ z) = linOpC (charMatC J₀ J₁ τ z)⁻¹ := by
  have hdet' : (charMatC J₀ J₁ τ z).det ≠ 0 := by
    simpa [charMatC, discreteDelayCharFun_def] using hdet
  have hm1 : charOpC J₀ J₁ τ z * linOpC (charMatC J₀ J₁ τ z)⁻¹ = 1 := by
    rw [charOpC_eq_linOpC, ← linOpC_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'),
      linOpC_one]
  have hm2 : linOpC (charMatC J₀ J₁ τ z)⁻¹ * charOpC J₀ J₁ τ z = 1 := by
    rw [charOpC_eq_linOpC, ← linOpC_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      linOpC_one]
  let u : ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))ˣ :=
    ⟨charOpC J₀ J₁ τ z, linOpC (charMatC J₀ J₁ τ z)⁻¹, hm1, hm2⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private lemma norm_linOpC_map_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖linOpC (A.map Complex.ofReal)‖ = ‖A.mulVecLin.toContinuousLinearMap‖ := by
  open Matrix.Norms.Operator in
  calc ‖linOpC (A.map Complex.ofReal)‖ = ‖A.map Complex.ofReal‖ :=
        (Matrix.linfty_opNorm_eq_opNorm _).symm
    _ = ‖A‖ := by simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]
    _ = ‖A.mulVecLin.toContinuousLinearMap‖ := Matrix.linfty_opNorm_eq_opNorm A

private lemma norm_fundamentalOp_real_eq_complex {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fundamentalOp J₀.mulVecLin.toContinuousLinearMap
        J₁.mulVecLin.toContinuousLinearMap τ t‖ =
      ‖fundamentalOp (linOpC (J₀.map Complex.ofReal)) (linOpC (J₁.map Complex.ofReal)) τ t‖ := by
  let A₀ := J₀.mulVecLin.toContinuousLinearMap; let A₁ := J₁.mulVecLin.toContinuousLinearMap
  let M₀ := linOpC (J₀.map Complex.ofReal); let M₁ := linOpC (J₁.map Complex.ofReal)
  let Φₗ : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →ₗ[ℝ] ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :=
    { toFun := fun T ↦ linOpC ((LinearMap.toMatrix' T.toLinearMap).map Complex.ofReal)
      map_add' := fun T₁ T₂ ↦ by
        ext v i; simp [linOpC, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r T ↦ by
        ext v i
        simp [linOpC, Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc] }
  have hΦ_norm : ∀ T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), ‖Φₗ T‖ = ‖T‖ := fun T ↦ by
    change ‖linOpC ((LinearMap.toMatrix' T.toLinearMap).map Complex.ofReal)‖ = ‖T‖
    rw [norm_linOpC_map_ofReal]
    have heq : (LinearMap.toMatrix' T.toLinearMap).mulVecLin.toContinuousLinearMap = T := by
      ext v i; simp
    rw [heq]
  let Φ : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :=
    Φₗ.mkContinuous 1 fun T ↦ by rw [one_mul, hΦ_norm]
  have hΦ_mul : ∀ T₁ T₂, Φ (T₁ * T₂) = Φ T₁ * Φ T₂ := fun T₁ T₂ ↦ by
    change linOpC ((LinearMap.toMatrix' (T₁ * T₂).toLinearMap).map Complex.ofReal) =
      linOpC ((LinearMap.toMatrix' T₁.toLinearMap).map Complex.ofReal) *
        linOpC ((LinearMap.toMatrix' T₂.toLinearMap).map Complex.ofReal)
    rw [← linOpC_mul]; congr 1
    have hcomp : (T₁ * T₂).toLinearMap = T₁.toLinearMap.comp T₂.toLinearMap := rfl
    rw [hcomp, LinearMap.toMatrix'_comp]
    ext i j; simp [Matrix.mul_apply]
  have hΦ_one : Φ 1 = 1 := by
    change linOpC ((LinearMap.toMatrix' LinearMap.id).map Complex.ofReal) = 1
    rw [LinearMap.toMatrix'_id]; ext v i; simp [linOpC]
  have htoMat_mulVec : ∀ A : Matrix (Fin d) (Fin d) ℝ, LinearMap.toMatrix' A.mulVecLin = A :=
    fun A ↦ by ext i j; simp [LinearMap.toMatrix'_apply]
  have hΦ_A₀ : Φ A₀ = M₀ := by
    change linOpC ((LinearMap.toMatrix' J₀.mulVecLin).map Complex.ofReal) = M₀
    rw [htoMat_mulVec]
  have hΦ_A₁ : Φ A₁ = M₁ := by
    change linOpC ((LinearMap.toMatrix' J₁.mulVecLin).map Complex.ofReal) = M₁
    rw [htoMat_mulVec]
  let Y : ℝ → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fun r ↦ Φ (fundamentalOp A₀ A₁ τ r)
  let X : ℝ → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fundamentalOp M₀ M₁ τ
  have hY_cont : ContinuousOn Y (Ici 0) :=
    Φ.continuous.comp_continuousOn (continuousOn_fundamentalOp A₀ A₁ τ)
  have hX_cont : ContinuousOn X (Ici 0) := continuousOn_fundamentalOp M₀ M₁ τ
  have hY_neg : ∀ s < 0, Y s = 0 := fun s hs ↦ by
    dsimp [Y]; rw [fundamentalOp_of_neg A₀ A₁ τ hs, map_zero]
  have hX_neg : ∀ s < 0, X s = 0 := fun s hs ↦ fundamentalOp_of_neg M₀ M₁ τ hs
  have hYX_eq : ∀ r : ℝ, 0 ≤ r → Y r = X r := by
    intro r hr
    have hD_cont : ContinuousOn (fun s ↦ ‖Y s - X s‖) (Icc 0 r) :=
      ((hY_cont.sub hX_cont).norm).mono Icc_subset_Ici_self
    have hA_ii := intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero'
      (continuousOn_fundamentalOp A₀ A₁ τ) fun s hs ↦ fundamentalOp_of_neg A₀ A₁ τ hs
    have hY_ii := intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero' hY_cont hY_neg
    have hX_ii := intervalIntegrable_of_continuousOn_Ici_of_neg_eq_zero' hX_cont hX_neg
    have hzero_neg : ∀ c d : ℝ, c ≤ d → d ≤ 0 → ∫ v in c..d, ‖Y v - X v‖ = 0 := fun c d hcd hd0 ↦ by
      rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
        rw [hY_neg v (lt_of_lt_of_le hv.2 hd0), hX_neg v (lt_of_lt_of_le hv.2 hd0), sub_zero,
          norm_zero]
    have hgron : ∀ u ∈ Icc 0 r,
        ‖Y u - X u‖ ≤ 0 + (‖M₀‖ + ‖M₁‖) * ∫ s in (0 : ℝ)..u, ‖Y s - X s‖ := fun u hu ↦ by
      rw [zero_add]
      have hA_sh : IntervalIntegrable (fun s ↦ fundamentalOp A₀ A₁ τ (s - τ)) volume 0 u := by
        simpa using (hA_ii (0 - τ) (u - τ)).comp_sub_right τ
      have hY_int : Y u = 1 + ∫ s in (0 : ℝ)..u, (M₀ * Y s + M₁ * Y (s - τ)) := by
        calc Φ (fundamentalOp A₀ A₁ τ u) =
              Φ (1 + ∫ s in (0 : ℝ)..u, (A₀ * fundamentalOp A₀ A₁ τ s +
                A₁ * fundamentalOp A₀ A₁ τ (s - τ))) :=
            congrArg Φ (fundamentalOp_integral_left A₀ A₁ hτ hu.1)
          _ = 1 + Φ (∫ s in (0 : ℝ)..u, (A₀ * fundamentalOp A₀ A₁ τ s +
                A₁ * fundamentalOp A₀ A₁ τ (s - τ))) := by rw [map_add, hΦ_one]
          _ = 1 + ∫ s in (0 : ℝ)..u, Φ (A₀ * fundamentalOp A₀ A₁ τ s +
                A₁ * fundamentalOp A₀ A₁ τ (s - τ)) := by
              rw [← Φ.intervalIntegral_comp_comm (((hA_ii 0 u).const_mul A₀).add
                (hA_sh.const_mul A₁))]
          _ = 1 + ∫ s in (0 : ℝ)..u, (M₀ * Y s + M₁ * Y (s - τ)) := by
              congr 1; refine intervalIntegral.integral_congr fun s _ ↦ by
                simp only [map_add, hΦ_mul, hΦ_A₀, hΦ_A₁, Y]
      have hX_int : X u = 1 + ∫ s in (0 : ℝ)..u, (M₀ * X s + M₁ * X (s - τ)) :=
        fundamentalOp_integral_left M₀ M₁ hτ hu.1
      have hY_sh : IntervalIntegrable (fun s ↦ Y (s - τ)) volume 0 u := by
        simpa using (hY_ii (0 - τ) (u - τ)).comp_sub_right τ
      have hX_sh : IntervalIntegrable (fun s ↦ X (s - τ)) volume 0 u := by
        simpa using (hX_ii (0 - τ) (u - τ)).comp_sub_right τ
      have hsub_int : IntervalIntegrable (fun s ↦ M₀ * (Y s - X s) +
          M₁ * (Y (s - τ) - X (s - τ))) volume 0 u :=
        (((hY_ii 0 u).sub (hX_ii 0 u)).const_mul M₀).add ((hY_sh.sub hX_sh).const_mul M₁)
      have hnorm0 : IntervalIntegrable (fun s ↦ ‖Y s - X s‖) volume 0 u :=
        ((hY_ii 0 u).sub (hX_ii 0 u)).norm
      have hnorm_sh : IntervalIntegrable (fun s ↦ ‖Y (s - τ) - X (s - τ)‖) volume 0 u :=
        (hY_sh.sub hX_sh).norm
      have hdiff_eq : Y u - X u =
          ∫ s in (0 : ℝ)..u, (M₀ * (Y s - X s) + M₁ * (Y (s - τ) - X (s - τ))) := by
        rw [hY_int, hX_int, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (((hY_ii 0 u).const_mul M₀).add (hY_sh.const_mul M₁))
            (((hX_ii 0 u).const_mul M₀).add (hX_sh.const_mul M₁))]
        refine intervalIntegral.integral_congr fun s _ ↦ by rw [mul_sub, mul_sub]; abel
      have hdelay_le : ∫ s in (0 : ℝ)..u, ‖Y (s - τ) - X (s - τ)‖ ≤
          ∫ s in (0 : ℝ)..u, ‖Y s - X s‖ := by
        have hcov : ∫ s in (0 : ℝ)..u, ‖Y (s - τ) - X (s - τ)‖ =
            ∫ v in (-τ)..(u - τ), ‖Y v - X v‖ := by
          simpa using intervalIntegral.integral_comp_sub_right
            (fun v ↦ ‖Y v - X v‖) τ (a := (0 : ℝ)) (b := u)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hY_ii (-τ) 0).sub (hX_ii (-τ) 0)).norm ((hY_ii 0 (u - τ)).sub (hX_ii 0 (u - τ))).norm
        rw [hcov, ← hsplit, hzero_neg (-τ) 0 (neg_nonpos.mpr hτ) le_rfl, zero_add]
        by_cases huτ : u ≤ τ
        · rw [intervalIntegral.integral_symm, hzero_neg (u - τ) 0 (sub_nonpos.mpr huτ) le_rfl,
            neg_zero]
          exact intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ norm_nonneg _
        · exact intervalIntegral.integral_mono_interval le_rfl
            (sub_nonneg.mpr (lt_of_not_ge huτ).le) (by linarith [hτ])
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm0
      calc ‖Y u - X u‖
          ≤ ∫ s in (0 : ℝ)..u, ‖M₀ * (Y s - X s) + M₁ * (Y (s - τ) - X (s - τ))‖ := by
            rw [hdiff_eq]; exact intervalIntegral.norm_integral_le_integral_norm hu.1
        _ ≤ ∫ s in (0 : ℝ)..u, (‖M₀‖ * ‖Y s - X s‖ + ‖M₁‖ * ‖Y (s - τ) - X (s - τ)‖) :=
            intervalIntegral.integral_mono_on hu.1 hsub_int.norm
              ((hnorm0.const_mul ‖M₀‖).add (hnorm_sh.const_mul ‖M₁‖)) fun s _ ↦
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = ‖M₀‖ * (∫ s in (0 : ℝ)..u, ‖Y s - X s‖) +
              ‖M₁‖ * (∫ s in (0 : ℝ)..u, ‖Y (s - τ) - X (s - τ)‖) := by
            rw [intervalIntegral.integral_add (hnorm0.const_mul ‖M₀‖) (hnorm_sh.const_mul ‖M₁‖),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (‖M₀‖ + ‖M₁‖) * ∫ s in (0 : ℝ)..u, ‖Y s - X s‖ := by nlinarith [norm_nonneg M₁]
    have h0 := TauCeti.le_mul_exp_of_le_add_mul_integral hD_cont.integrableOn_Icc (by positivity)
      (ae_restrict_of_forall_mem measurableSet_Icc hgron) ⟨hr, le_rfl⟩ (hgron r ⟨hr, le_rfl⟩)
    rw [zero_mul] at h0; exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  rw [← hΦ_norm (fundamentalOp A₀ A₁ τ t), show Φₗ (fundamentalOp A₀ A₁ τ t) = Y t from rfl,
    hYX_eq t ht]

private lemma norm_fundamentalOpC_le_exp {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    ‖fundamentalOp (linOpC (J₀.map Complex.ofReal)) (linOpC (J₁.map Complex.ofReal)) τ t‖ ≤
      Real.exp ((‖linOpC (J₀.map Complex.ofReal)‖ + ‖linOpC (J₁.map Complex.ofReal)‖) *
        max t 0) := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
    simpa only [norm_one, one_mul] using norm_fundamentalOp_le_exp
      (linOpC (J₀.map Complex.ofReal)) (linOpC (J₁.map Complex.ofReal)) hτ ht
  · rw [fundamentalOp_of_neg _ _ _ (lt_of_not_ge ht), norm_zero]
    exact (Real.exp_pos _).le

private lemma integrableOn_exp_neg_fundamentalOpC {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {z : ℂ} (hz : ‖linOpC (J₀.map Complex.ofReal)‖ + ‖linOpC (J₁.map Complex.ofReal)‖ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) •
      fundamentalOp (linOpC (J₀.map Complex.ofReal)) (linOpC (J₁.map Complex.ofReal)) τ t)
      (Ioi (0 : ℝ)) := by
  let M₀ := linOpC (J₀.map Complex.ofReal); let M₁ := linOpC (J₁.map Complex.ofReal)
  refine (integrableOn_exp_mul_Ioi (a := -(z.re - (‖M₀‖ + ‖M₁‖))) (by linarith) 0).mono'
    (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict).smul
      (aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero'
        (continuousOn_fundamentalOp M₀ M₁ τ) (fun s hs ↦ fundamentalOp_of_neg M₀ M₁ τ hs)).restrict)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  calc Real.exp (-z.re * t) * ‖fundamentalOp M₀ M₁ τ t‖
      ≤ Real.exp (-z.re * t) * Real.exp ((‖M₀‖ + ‖M₁‖) * t) := by
        gcongr; simpa [max_eq_left ht.le] using norm_fundamentalOpC_le_exp J₀ J₁ hτ t
    _ = Real.exp (-(z.re - (‖M₀‖ + ‖M₁‖)) * t) := by rw [← Real.exp_add]; ring_nf

private lemma laplace_fundamentalOp_eq_ringInverse {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {z : ℂ} (hz : ‖linOpC (J₀.map Complex.ofReal)‖ + ‖linOpC (J₁.map Complex.ofReal)‖ < z.re)
    (hdet : discreteDelayCharFun J₀ J₁ τ z ≠ 0) :
    (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) •
        fundamentalOp (linOpC (J₀.map Complex.ofReal))
          (linOpC (J₁.map Complex.ofReal)) τ t) =
      Ring.inverse (charOpC J₀ J₁ τ z) := by
  let M₀ := linOpC (J₀.map Complex.ofReal); let M₁ := linOpC (J₁.map Complex.ofReal)
  let M : ℝ := ‖M₀‖ + ‖M₁‖
  let X : ℝ → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fundamentalOp M₀ M₁ τ
  have hM_nn : 0 ≤ M := by positivity
  have hz_pos : 0 < z.re := lt_of_le_of_lt hM_nn hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
  have hX_meas : AEStronglyMeasurable X volume :=
    aestronglyMeasurable_of_continuousOn_Ici_of_neg_eq_zero'
      (continuousOn_fundamentalOp M₀ M₁ τ) (fun s hs ↦ fundamentalOp_of_neg M₀ M₁ τ hs)
  have hX_norm_le : ∀ s : ℝ, ‖X s‖ ≤ Real.exp (M * max s 0) := norm_fundamentalOpC_le_exp J₀ J₁ hτ
  have hX_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) • X t) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_fundamentalOpC J₀ J₁ hτ hz
  let K : ℝ → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fun s ↦ M₀ * X s + M₁ * X (s - τ)
  have hK_meas : AEStronglyMeasurable K volume :=
    ((ContinuousLinearMap.mul ℂ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
        M₀).continuous.comp_aestronglyMeasurable hX_meas).add
      ((ContinuousLinearMap.mul ℂ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
        M₁).continuous.comp_aestronglyMeasurable
        (hX_meas.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume τ).quasiMeasurePreserving))
  have hK_norm : ∀ s : ℝ, 0 ≤ s → ‖K s‖ ≤ M * Real.exp (M * s) := fun s hs ↦ by
    have h1 : ‖X s‖ ≤ Real.exp (M * s) := by simpa [max_eq_left hs] using hX_norm_le s
    have h2 : ‖X (s - τ)‖ ≤ Real.exp (M * s) :=
      (hX_norm_le (s - τ)).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (max_le (by linarith) hs) hM_nn))
    calc ‖K s‖ ≤ ‖M₀ * X s‖ + ‖M₁ * X (s - τ)‖ := norm_add_le _ _
      _ ≤ ‖M₀‖ * ‖X s‖ + ‖M₁‖ * ‖X (s - τ)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖M₀‖ * Real.exp (M * s) + ‖M₁‖ * Real.exp (M * s) := by gcongr
      _ = M * Real.exp (M * s) := by dsimp [M]; ring
  let μ₀ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ × ℝ → ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := fun p ↦
    if p.2 < p.1 then Complex.exp (-z * (p.1 : ℂ)) • K p.2 else 0
  have hH_meas : AEStronglyMeasurable H (μ₀.prod μ₀) := by
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.1 : ℂ)) • K p.2) (μ₀.prod μ₀) :=
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).comp
          continuous_fst)).aestronglyMeasurable).smul
        (hK_meas.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact (hbase.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet).congr
      (ae_of_all _ fun p ↦ by
        change (if p.2 < p.1 then _ else 0) = _
        by_cases h : p.2 < p.1 <;> simp [H, h])
  have hH_int : Integrable H (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have heq : (fun t ↦ H (t, s)) = (Ioi s).indicator
          (fun t ↦ Complex.exp (-z * (t : ℂ)) • K s) := by
        ext t; by_cases h : s < t <;> simp [H, h]
      rw [heq, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hs.le]
      exact (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) s).smul_const (K s)
    · have hbd : Integrable (fun s : ℝ ↦ (M / z.re) * Real.exp (-(z.re - M) * s)) μ₀ :=
        (integrableOn_exp_mul_Ioi (a := -(z.re - M)) (by linarith) 0).const_mul (M / z.re)
      have hmeas_int : AEStronglyMeasurable (fun s ↦ ∫ t, ‖H (t, s)‖ ∂μ₀) μ₀ :=
        hH_meas.norm.prod_swap.integral_prod_right'
      refine hbd.mono' hmeas_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnorm_eq : (fun t ↦ ‖H (t, s)‖) =
          (Ioi s).indicator (fun t ↦ Real.exp (-z.re * t) * ‖K s‖) := by
        ext t; by_cases h : s < t <;> simp [H, h, norm_smul, Complex.norm_exp]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
        setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hs.le,
        integral_mul_const, integral_exp_mul_Ioi (a := -z.re) (by linarith) s]
      calc (-Real.exp (-z.re * s) / -z.re) * ‖K s‖
          ≤ (Real.exp (-z.re * s) / z.re) * (M * Real.exp (M * s)) := by
            rw [neg_div_neg_eq]; gcongr; exact hK_norm s hs.le
        _ = (M / z.re) * (Real.exp (-z.re * s) * Real.exp (M * s)) := by ring
        _ = (M / z.re) * Real.exp (-(z.re - M) * s) := by rw [← Real.exp_add]; congr 2; ring
  have hXhat_split : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • X t) =
      z⁻¹ • (1 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) +
        ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H (t, s) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) •
        (1 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).smul_const _
    have h2_int : Integrable (fun t ↦ ∫ s in Ioi (0 : ℝ), H (t, s)) μ₀ :=
      hH_int.integral_prod_left
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • X t =
        Complex.exp (-z * (t : ℂ)) • (1 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) +
          ∫ s in Ioi (0 : ℝ), H (t, s) := fun t ht ↦ by
      rw [show X t = 1 + ∫ s in (0 : ℝ)..t, K s from fundamentalOp_integral_left M₀ M₁ hτ ht.le,
        smul_add]
      congr 1
      have hswap_smul : Complex.exp (-z * (t : ℂ)) • ∫ s in (0 : ℝ)..t, K s =
          ∫ s in (0 : ℝ)..t, Complex.exp (-z * (t : ℂ)) • K s :=
        (intervalIntegral.integral_smul (Complex.exp (-z * (t : ℂ))) K).symm
      rw [hswap_smul, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
      have h_ind : (fun s ↦ H (t, s)) =
          (Iio t).indicator (fun s ↦ Complex.exp (-z * (t : ℂ)) • K s) := by
        ext s; by_cases h : s < t <;> simp [H, h]
      rw [h_ind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2_int,
      integral_smul_const, integral_exp_mul_complex_Ioi (a := -z) (by simpa) 0]
    simp [div_eq_inv_mul]
  let subτ : ℝ ≃ᵐ ℝ :=
    ⟨Equiv.subRight τ, (continuous_sub_right τ).measurable,
      (continuous_id.add continuous_const).measurable⟩
  have hmp_τ : MeasurePreserving subτ volume volume := measurePreserving_sub_right volume τ
  have h0_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) • X (s - τ)) (Ioc 0 τ) := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_ne_real' τ)] with s hs hsτ
    change 0 = Complex.exp (-z * (s : ℂ)) • fundamentalOp M₀ M₁ τ (s - τ)
    rw [fundamentalOp_of_neg M₀ M₁ τ (sub_neg.mpr (lt_of_le_of_ne hs.2 hsτ)), smul_zero]
  have hcongr_tail : ∀ s : ℝ, Complex.exp (-z * (s : ℂ)) • X (s - τ) =
      Complex.exp (-z * (τ : ℂ)) • (Complex.exp (-z * ((s - τ : ℝ) : ℂ)) • X (s - τ)) :=
    fun s ↦ by rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hpre : (subτ : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Ioi τ := by
    ext s; change 0 < s - τ ↔ τ < s; rw [sub_pos]
  have hcomp_int : IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-z * ((s - τ : ℝ) : ℂ)) • X (s - τ)) (Ioi τ) := by
    have h1 := (hmp_τ.integrableOn_comp_preimage subτ.measurableEmbedding
      (f := fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) • X u) (s := Ioi 0)).mpr hX_int
    rw [hpre] at h1
    exact h1
  have h1_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) • X (s - τ)) (Ioi τ) :=
    (hcomp_int.smul (Complex.exp (-z * (τ : ℂ)))).congr (ae_of_all _ fun s ↦ (hcongr_tail s).symm)
  have hsh_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) • X (s - τ))
      (Ioi (0 : ℝ)) := by
    rw [(Ioc_union_Ioi_eq_Ioi hτ).symm]; exact h0_int.union h1_int
  have hsh_eq : (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) • X (s - τ)) =
      Complex.exp (-z * (τ : ℂ)) •
        ∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) • X u := by
    have h0_zero : ∫ s in Ioc 0 τ, Complex.exp (-z * (s : ℂ)) • X (s - τ) = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_ne_real' τ] with s hsτ hs
      dsimp [X]; rw [fundamentalOp_of_neg M₀ M₁ τ (sub_neg.mpr (lt_of_le_of_ne hs.2 hsτ)),
        smul_zero]
    conv_lhs => rw [(Ioc_union_Ioi_eq_Ioi hτ).symm]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0_int h1_int, h0_zero, zero_add]
    simp_rw [hcongr_tail, integral_smul]
    congr 1
    have hint := hmp_τ.setIntegral_preimage_emb subτ.measurableEmbedding
      (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) • X u) (Ioi 0)
    rw [hpre] at hint
    exact hint
  have hswap := integral_integral_swap (f := fun t s ↦ H (t, s)) hH_int
  have hrhs_eq : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H (t, s) =
      z⁻¹ • (M₀ * (∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) • X s) +
        Complex.exp (-z * (τ : ℂ)) •
          (M₁ * ∫ s in Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ)) • X s)) := by
    have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H (t, s) =
        z⁻¹ • (Complex.exp (-z * (s : ℂ)) • K s) := fun s hs ↦ by
      have hind : (fun t ↦ H (t, s)) = (Ioi s).indicator
          (fun t ↦ Complex.exp (-z * (t : ℂ)) • K s) := by
        ext t; by_cases h : s < t <;> simp [H, h]
      rw [hind, setIntegral_indicator measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_right hs.le,
        integral_smul_const, integral_exp_mul_complex_Ioi (a := -z) (by simpa) s,
        show -Complex.exp (-z * (s : ℂ)) / -z = z⁻¹ * Complex.exp (-z * (s : ℂ)) by
          field_simp [hz_ne], smul_smul]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_smul]
    congr 1
    have hM₀_int : IntegrableOn (fun s : ℝ ↦ M₀ * (Complex.exp (-z * (s : ℂ)) • X s))
        (Ioi (0 : ℝ)) :=
      (ContinuousLinearMap.mul ℝ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) M₀).integrable_comp hX_int
    have hM₁_int : IntegrableOn (fun s : ℝ ↦ M₁ * (Complex.exp (-z * (s : ℂ)) • X (s - τ)))
        (Ioi (0 : ℝ)) :=
      (ContinuousLinearMap.mul ℝ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) M₁).integrable_comp hsh_int
    have hcongrK : ∀ s : ℝ, Complex.exp (-z * (s : ℂ)) • K s =
        M₀ * (Complex.exp (-z * (s : ℂ)) • X s) + M₁ * (Complex.exp (-z * (s : ℂ)) • X (s - τ)) :=
      fun s ↦ by simp only [K, smul_add, Algebra.mul_smul_comm]
    simp_rw [hcongrK]
    have hc₀ := (ContinuousLinearMap.mul ℝ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) M₀).integral_comp_comm
      hX_int
    have hc₁ := (ContinuousLinearMap.mul ℝ ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) M₁).integral_comp_comm
      hsh_int
    dsimp only [ContinuousLinearMap.mul_apply'] at hc₀ hc₁
    rw [integral_add hM₀_int hM₁_int, hc₀, hc₁, hsh_eq, Algebra.mul_smul_comm]
  set Xhat := ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • X t
  have hmul : z • Xhat = 1 + M₀ * Xhat + Complex.exp (-z * (τ : ℂ)) • (M₁ * Xhat) := by
    have hzEq := congrArg (z • ·) (hXhat_split.trans (by rw [hswap, hrhs_eq]))
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hz_ne, one_smul, one_smul] at hzEq
    rw [hzEq]; abel
  have hright_inv : charOpC J₀ J₁ τ z * Xhat = 1 := by
    rw [charOpC, sub_mul, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hmul]
    simp only [M₀, M₁]; abel
  obtain ⟨hunit, _⟩ := isUnit_charOpC_of_det_ne_zero J₀ J₁ τ z hdet
  calc Xhat = (Ring.inverse (charOpC J₀ J₁ τ z) * charOpC J₀ J₁ τ z) * Xhat := by
        rw [Ring.inverse_mul_cancel _ hunit, one_mul]
    _ = Ring.inverse (charOpC J₀ J₁ τ z) := by rw [mul_assoc, hright_inv, mul_one]

private noncomputable def regKernel {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ α t : ℝ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  if 0 ≤ t then
    fundamentalOp (linOpC (J₀.map Complex.ofReal)) (linOpC (J₁.map Complex.ofReal)) τ t -
      (Real.exp (-α * t) : ℂ) • 1
  else 0

private noncomputable def regRes {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ α : ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (z + (α : ℂ))⁻¹ • Ring.inverse (charOpC J₀ J₁ τ z) *
    ((α : ℂ) • 1 + linOpC (J₀.map Complex.ofReal) +
      Complex.exp (-z * (τ : ℂ)) • linOpC (J₁.map Complex.ofReal))

private lemma regRes_differentiableOn {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ α γ₀ : ℝ)
    (hgap : ∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0) :
    DifferentiableOn ℂ (regRes J₀ J₁ τ α) {z : ℂ | -min γ₀ α < z.re} := by
  intro z hz
  have hz' : -min γ₀ α < z.re := hz
  have hzα : z + (α : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hz', min_le_right γ₀ α]
  have hunit : IsUnit (charOpC J₀ J₁ τ z) :=
    (isUnit_charOpC_of_det_ne_zero J₀ J₁ τ z (hgap z (by linarith [hz', min_le_left γ₀ α]))).1
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w + (α : ℂ))⁻¹) z :=
    (differentiableAt_id.add (differentiableAt_const _)).inv hzα
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Ring.inverse (charOpC J₀ J₁ τ w)) z :=
    (differentiableAt_inverse hunit).comp z (differentiable_charOpC J₀ J₁ τ).differentiableAt
  have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ (α : ℂ) • 1 +
      linOpC (J₀.map Complex.ofReal) +
      Complex.exp (-w * (τ : ℂ)) • linOpC (J₁.map Complex.ofReal)) z :=
    (differentiableAt_const _).add
      (((differentiableAt_id.neg.mul_const (τ : ℂ)).cexp).smul_const _)
  exact ((hd1.smul hd2).mul hd3).differentiableWithinAt

private lemma laplace_regKernel_eq_regRes {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α)
    (hgap : ∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0)
    {z : ℂ} (hzM : ‖linOpC (J₀.map Complex.ofReal)‖ + ‖linOpC (J₁.map Complex.ofReal)‖ < z.re) :
    (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • regKernel J₀ J₁ τ α t) =
      regRes J₀ J₁ τ α z := by
  let B₀ := ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
  let M₀ := linOpC (J₀.map Complex.ofReal)
  let M₁ := linOpC (J₁.map Complex.ofReal)
  have hM_nn : 0 ≤ ‖M₀‖ + ‖M₁‖ := by positivity
  have hgap_z : -γ₀ ≤ z.re := by linarith [hM_nn, hγ₀]
  have hzα_ne : z + (α : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hM_nn, hzM, hα]
  have hX_int := integrableOn_exp_neg_fundamentalOpC J₀ J₁ hτ hzM
  have hExp_eq : (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) • ((Real.exp (-α * t) : ℂ) • (1 : B₀))) =
      fun t : ℝ ↦ Complex.exp (-(z + (α : ℂ)) * (t : ℂ)) • (1 : B₀) := by
    funext t; rw [smul_smul]; congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hExp_int : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) • ((Real.exp (-α * t) : ℂ) • (1 : B₀))) (Ioi (0 : ℝ)) :=
    hExp_eq ▸ (integrableOn_exp_mul_complex_Ioi (a := -(z + (α : ℂ)))
      (by simp; linarith [hM_nn, hα]) 0).smul_const _
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • regKernel J₀ J₁ τ α t =
      Complex.exp (-z * (t : ℂ)) • fundamentalOp M₀ M₁ τ t -
        Complex.exp (-z * (t : ℂ)) • ((Real.exp (-α * t) : ℂ) • (1 : B₀)) := fun t ht ↦ by
    simp [regKernel, M₀, M₁, ht.le, smul_sub]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hX_int hExp_int,
    laplace_fundamentalOp_eq_ringInverse J₀ J₁ hτ hzM (hgap z hgap_z)]
  have hExp_eval : (∫ t in Ioi (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) • ((Real.exp (-α * t) : ℂ) • (1 : B₀))) =
      (z + (α : ℂ))⁻¹ • (1 : B₀) := by
    rw [hExp_eq, integral_smul_const, integral_exp_mul_complex_Ioi (a := -(z + (α : ℂ)))
      (by simp; linarith [hM_nn, hα]) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  rw [hExp_eval]
  have hunit := (isUnit_charOpC_of_det_ne_zero J₀ J₁ τ z (hgap z hgap_z)).1
  have hres_id : (z + (α : ℂ)) • (1 : B₀) - charOpC J₀ J₁ τ z =
      (α : ℂ) • 1 + M₀ + Complex.exp (-z * (τ : ℂ)) • M₁ := by
    rw [charOpC]; ext v i; simp [M₀, M₁]; ring
  calc Ring.inverse (charOpC J₀ J₁ τ z) - (z + (α : ℂ))⁻¹ • (1 : B₀)
      = (z + (α : ℂ))⁻¹ • ((z + (α : ℂ)) • Ring.inverse (charOpC J₀ J₁ τ z) - 1) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hzα_ne, one_smul]
    _ = (z + (α : ℂ))⁻¹ • (Ring.inverse (charOpC J₀ J₁ τ z) *
          ((z + (α : ℂ)) • (1 : B₀) - charOpC J₀ J₁ τ z)) := by
        congr 1; rw [mul_sub, mul_smul_comm, mul_one, Ring.inverse_mul_cancel _ hunit]
    _ = regRes J₀ J₁ τ α z := by rw [hres_id, ← smul_mul_assoc, regRes]

private lemma regRes_quad_vertical_bound {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ₀ β c α : ℝ} (hβ₀ : 0 < β) (hβγ : β < γ₀) (hα_gt_β : β < α)
    (hgap : ∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0) :
    ∃ C₁ > 0, ∀ σ ∈ Icc (-β) c, ∀ ω : ℝ,
      ‖regRes J₀ J₁ τ α ((σ : ℂ) + (ω : ℂ) * Complex.I)‖ ≤ C₁ / (1 + ω ^ 2) := by
  let B₀ := ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
  let M₀ := linOpC (J₀.map Complex.ofReal)
  let M₁ := linOpC (J₁.map Complex.ofReal)
  have hα_pos : 0 < α := hβ₀.trans hα_gt_β
  have hRhat_diff := regRes_differentiableOn J₀ J₁ τ α γ₀ hgap
  let B : ℝ := ‖M₀‖ + Real.exp (β * τ) * ‖M₁‖
  have hB_nn : 0 ≤ B := by positivity
  let R₁ : ℝ := max (2 * B) (max (2 * α) 1)
  have hR₁_ge1 : 1 ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  let K₀ : Set ℂ := {z : ℂ | -β ≤ z.re ∧ z.re ≤ c ∧ ‖z‖ ≤ R₁}
  have hK₀_closed : IsClosed K₀ :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_norm continuous_const))
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedBall (0 : ℂ) R₁).of_isClosed_subset hK₀_closed fun z hz ↦ by
      simpa [mem_closedBall_zero_iff] using hz.2.2
  have hRhat_cont_K₀ : ContinuousOn (regRes J₀ J₁ τ α) K₀ :=
    (hRhat_diff.continuousOn).mono fun z hz ↦ by
      change -min γ₀ α < z.re; linarith [hz.1, lt_min hβγ hα_gt_β]
  obtain ⟨C₀, -, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ z ∈ K₀, ‖regRes J₀ J₁ τ α z‖ ≤ C₀ := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨z₀, _, hz₀max⟩ := hK₀_compact.exists_isMaxOn hne hRhat_cont_K₀.norm
      exact ⟨max ‖regRes J₀ J₁ τ α z₀‖ 0, le_max_right _ _,
        fun z hz ↦ (hz₀max hz).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩
  let C₁ : ℝ := max (8 * (α + B)) (C₀ * (1 + R₁ ^ 2)) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ max (8 * (α + B)) (C₀ * (1 + R₁ ^ 2)) := le_max_of_le_left (by positivity)
    linarith
  refine ⟨C₁, hC₁_pos, fun σ hσ ω ↦ ?_⟩
  let z : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hω_le_norm : ω ^ 2 ≤ ‖z‖ ^ 2 := by
    have : |ω| ≤ ‖z‖ := (by simp [z] : z.im = ω) ▸ Complex.abs_im_le_norm z
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ω) this 2
  by_cases hsmall : ‖z‖ ≤ R₁
  · have hzK : z ∈ K₀ := ⟨by simp [z, hσ.1], by simp [z, hσ.2], hsmall⟩
    have h1ω : 1 + ω ^ 2 ≤ 1 + R₁ ^ 2 := by
      nlinarith [hω_le_norm, pow_le_pow_left₀ (norm_nonneg z) hsmall 2]
    have hden1 : (0 : ℝ) < 1 + R₁ ^ 2 := by positivity
    calc ‖regRes J₀ J₁ τ α z‖ ≤ C₀ := hC₀ z hzK
      _ = (C₀ * (1 + R₁ ^ 2)) / (1 + R₁ ^ 2) := by field_simp [hden1.ne']
      _ ≤ C₁ / (1 + R₁ ^ 2) := by gcongr; exact (le_max_right _ _).trans (by linarith)
      _ ≤ C₁ / (1 + ω ^ 2) := div_le_div_of_nonneg_left hC₁_pos.le (by positivity) h1ω
  · have hbig : R₁ ≤ ‖z‖ := le_of_not_ge hsmall
    have hz_ge1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hbig
    have hz_pos_norm : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz_ge1
    have hzre : z.re = σ := by simp [z]
    have hunit : IsUnit (charOpC J₀ J₁ τ z) :=
      (isUnit_charOpC_of_det_ne_zero J₀ J₁ τ z (hgap z (by linarith [hσ.1, hβγ, hzre]))).1
    have hexp_le : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ Real.exp (β * τ) := by
      rw [Complex.norm_exp, show (-z * (τ : ℂ)).re = -z.re * τ by simp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simp [z]; linarith [hσ.1]) hτ)
    have htail_bd : ‖M₀ + Complex.exp (-z * (τ : ℂ)) • M₁‖ ≤ B :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))))
    have hinv_bd : ‖Ring.inverse (charOpC J₀ J₁ τ z)‖ ≤ 2 / ‖z‖ := by
      have hid : z • Ring.inverse (charOpC J₀ J₁ τ z) =
          1 + Ring.inverse (charOpC J₀ J₁ τ z) * (M₀ + Complex.exp (-z * (τ : ℂ)) • M₁) := by
        calc z • Ring.inverse (charOpC J₀ J₁ τ z)
            = Ring.inverse (charOpC J₀ J₁ τ z) * (z • 1) := by rw [mul_smul_comm, mul_one]
          _ = Ring.inverse (charOpC J₀ J₁ τ z) *
                (charOpC J₀ J₁ τ z + (M₀ + Complex.exp (-z * (τ : ℂ)) • M₁)) := by
              congr 1; rw [charOpC]; abel
          _ = 1 + Ring.inverse (charOpC J₀ J₁ τ z) * (M₀ + Complex.exp (-z * (τ : ℂ)) • M₁) := by
              rw [mul_add, Ring.inverse_mul_cancel _ hunit]
      have hnorm_id : ‖z‖ * ‖Ring.inverse (charOpC J₀ J₁ τ z)‖ ≤
          1 + ‖Ring.inverse (charOpC J₀ J₁ τ z)‖ * B := by
        calc ‖z‖ * ‖Ring.inverse (charOpC J₀ J₁ τ z)‖
            = ‖z • Ring.inverse (charOpC J₀ J₁ τ z)‖ := (norm_smul z _).symm
          _ ≤ ‖(1 : B₀)‖ + ‖Ring.inverse (charOpC J₀ J₁ τ z) *
                (M₀ + Complex.exp (-z * (τ : ℂ)) • M₁)‖ := by rw [hid]; exact norm_add_le _ _
          _ ≤ 1 + ‖Ring.inverse (charOpC J₀ J₁ τ z)‖ * B := by
              rw [norm_one]
              exact add_le_add le_rfl ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_left htail_bd (norm_nonneg _)))
      have h2B : 2 * B ≤ ‖z‖ := (le_max_left _ _).trans hbig
      rw [le_div_iff₀ hz_pos_norm]
      nlinarith [norm_nonneg (Ring.inverse (charOpC J₀ J₁ τ z))]
    have h2α : 2 * α ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
    have hzα_bd : ‖(z + (α : ℂ))⁻¹‖ ≤ 2 / ‖z‖ := by
      have htri : ‖z‖ - α ≤ ‖z + (α : ℂ)‖ := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hα_pos.le] using norm_sub_norm_le z (-(α : ℂ))
      have hzα_pos : 0 < ‖z + (α : ℂ)‖ := by linarith
      rw [norm_inv, ← one_div, div_le_div_iff₀ hzα_pos hz_pos_norm]; nlinarith
    have hnum_bd : ‖(α : ℂ) • 1 + M₀ + Complex.exp (-z * (τ : ℂ)) • M₁‖ ≤ α + B := by
      rw [add_assoc]; refine (norm_add_le _ _).trans (add_le_add ?_ htail_bd)
      rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    have h1ω_sq : 1 + ω ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith [hz_ge1, hω_le_norm]
    calc ‖regRes J₀ J₁ τ α z‖
        ≤ ‖(z + (α : ℂ))⁻¹‖ * ‖Ring.inverse (charOpC J₀ J₁ τ z)‖ *
            ‖(α : ℂ) • 1 + M₀ + Complex.exp (-z * (τ : ℂ)) • M₁‖ := by
          dsimp [regRes]; exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_smul _ _).le (norm_nonneg _))
      _ ≤ (2 / ‖z‖) * (2 / ‖z‖) * (α + B) := by gcongr
      _ = (4 * (α + B)) / ‖z‖ ^ 2 := by ring
      _ ≤ (8 * (α + B)) / (1 + ω ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 4 * (α + B) * (1 + ω ^ 2) ≤ 4 * (α + B) * (2 * ‖z‖ ^ 2) := by gcongr
            _ = 8 * (α + B) * ‖z‖ ^ 2 := by ring
      _ ≤ C₁ / (1 + ω ^ 2) := by gcongr; exact (le_max_left _ _).trans (by linarith)

private lemma cauchy_rect_shift_vertical_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {a b C t σ₀ : ℝ}
    (hab : a ≤ b) (ht : 0 ≤ t) (hσ₀ : σ₀ < a)
    (hdiff : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re})
    (hquad : ∀ σ ∈ Icc a b, ∀ ω : ℝ, ‖F ((σ : ℂ) + (ω : ℂ) * Complex.I)‖ ≤ C / (1 + ω ^ 2)) :
    ‖∫ ω : ℝ, Complex.exp (((b : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
        F ((b : ℂ) + (ω : ℂ) * Complex.I)‖ ≤ Real.exp (a * t) * C * π := by
  let f : ℂ → E := fun z ↦ Complex.exp (z * (t : ℂ)) • F z
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | σ₀ < z.re} :=
    ((Complex.differentiable_exp.comp
      (differentiable_id.mul_const (t : ℂ))).differentiableOn.mono (subset_univ _)).smul hdiff
  have hvert_int : ∀ σ ∈ Icc a b, Integrable (fun ω : ℝ ↦ f ((σ : ℂ) + (ω : ℂ) * Complex.I)) :=
    fun σ hσ ↦ by
      have hf_cont : Continuous (fun ω : ℝ ↦ f ((σ : ℂ) + (ω : ℂ) * Complex.I)) :=
        hf_diff.continuousOn.comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun ω ↦ by
          change σ₀ < ((σ : ℂ) + (ω : ℂ) * Complex.I).re; simp; linarith [hσ.1]
      refine (integrable_inv_one_add_sq.const_mul (Real.exp (σ * t) * C)).mono'
        hf_cont.aestronglyMeasurable ?_
      filter_upwards with ω; dsimp [f]
      rw [norm_smul, Complex.norm_exp,
        show (((σ : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)).re = σ * t by simp]
      exact (mul_le_mul_of_nonneg_left (hquad σ hσ ω) (Real.exp_pos _).le).trans_eq
        (by rw [div_eq_mul_inv]; ring)
  have h_diff_rect : ∀ T : ℝ, 0 < T →
      ‖(∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
        (∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I))‖ ≤
        2 * (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)) := fun T hT ↦ by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
      (hf_diff.mono fun z hz ↦ by
        change σ₀ < z.re; have hz_re : a ≤ z.re := (Set.uIcc_of_le hab ▸ hz.1).1; linarith)
    have hbal : Complex.I • ((∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
          (∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I))) =
        (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I))) := by
      have h1 : (((∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I))) -
            (∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I))) +
          (Complex.I • ∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I))) -
          (Complex.I • ∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I)) = 0 := by
        simpa using hrect
      rw [smul_sub]; exact eq_of_sub_eq_zero (by rw [← h1]; abel)
    have hhoriz : ∀ y : ℝ, |y| = T →
        ‖∫ σ in a..b, f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)) := fun y hy ↦ by
      have hbd : ∀ σ ∈ uIoc a b,
          ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (b * t) * C / (1 + T ^ 2) := fun σ hσ ↦ by
        have hσ' := uIoc_subset_uIcc hσ; rw [uIcc_of_le hab] at hσ'
        dsimp [f]; rw [norm_smul, Complex.norm_exp,
          show (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = σ * t by simp]
        have hexp_b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ'.2 ht)
        have hq := hquad σ hσ' y
        rw [show y ^ 2 = T ^ 2 from (by rw [← sq_abs y, hy])] at hq
        exact (mul_le_mul hexp_b hq (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    calc ‖(∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
            (∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I))‖
        = ‖Complex.I • ((∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
            (∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I)))‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
      _ = ‖(∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I)))‖ := by rw [hbal]
      _ ≤ ‖∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ +
            ‖∫ σ in a..b, f ((σ : ℂ) + -((T : ℂ) * Complex.I))‖ := norm_sub_le _ _
      _ ≤ (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)) +
            (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)) :=
          add_le_add (hhoriz T (abs_of_pos hT))
            (by simpa [Complex.ofReal_neg, neg_mul] using
              hhoriz (-T) (by rw [abs_neg, abs_of_pos hT]))
      _ = 2 * (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)) := by ring
  have htend_lhs : Tendsto (fun T : ℝ ↦
      ‖(∫ ω in (-T)..T, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
        ∫ ω in (-T)..T, f ((a : ℂ) + (ω : ℂ) * Complex.I)‖) atTop
      (𝓝 ‖(∫ ω : ℝ, f ((b : ℂ) + (ω : ℂ) * Complex.I)) -
        ∫ ω : ℝ, f ((a : ℂ) + (ω : ℂ) * Complex.I)‖) :=
    ((intervalIntegral_tendsto_integral (hvert_int b (right_mem_Icc.mpr hab))
      tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hvert_int a (left_mem_Icc.mpr hab))
      tendsto_neg_atTop_atBot tendsto_id)).norm
  have htend_rhs : Tendsto (fun T : ℝ ↦ 2 * (b - a) * (Real.exp (b * t) * C / (1 + T ^ 2)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
    simpa using ((tendsto_const_nhds (x := Real.exp (b * t) * C)).div_atTop hden).const_mul
      (2 * (b - a))
  have hcontour : ∫ ω : ℝ, f ((b : ℂ) + (ω : ℂ) * Complex.I) =
      ∫ ω : ℝ, f ((a : ℂ) + (ω : ℂ) * Complex.I) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto htend_lhs htend_rhs
      ((eventually_gt_atTop 0).mono fun T hT ↦ h_diff_rect T hT)))
  rw [show (∫ ω : ℝ, Complex.exp (((b : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
      F ((b : ℂ) + (ω : ℂ) * Complex.I)) = ∫ ω : ℝ, f ((b : ℂ) + (ω : ℂ) * Complex.I) from rfl,
    hcontour]
  calc ‖∫ ω : ℝ, f ((a : ℂ) + (ω : ℂ) * Complex.I)‖
      ≤ ∫ ω : ℝ, ‖f ((a : ℂ) + (ω : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω : ℝ, (Real.exp (a * t) * C) * (1 + ω ^ 2)⁻¹ := by
        refine integral_mono (hvert_int a (left_mem_Icc.mpr hab)).norm
          (integrable_inv_one_add_sq.const_mul _) fun ω ↦ ?_
        dsimp [f]; rw [norm_smul, Complex.norm_exp,
          show (((a : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)).re = a * t by simp]
        exact (mul_le_mul_of_nonneg_left (hquad a (left_mem_Icc.mpr hab) ω)
          (Real.exp_pos _).le).trans_eq (by rw [div_eq_mul_inv]; ring)
    _ = Real.exp (a * t) * C * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

private lemma regKernel_fourier_inversion {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ₀ β c α C₁ : ℝ} (hβ₀ : 0 < β) (hβγ : β < γ₀) (hα_gt_β : β < α)
    (hc_gt : ‖linOpC (J₀.map Complex.ofReal)‖ + ‖linOpC (J₁.map Complex.ofReal)‖ < c)
    (hc_ge : -β ≤ c)
    (hgap : ∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0)
    (hquad : ∀ σ ∈ Icc (-β) c, ∀ ω : ℝ,
      ‖regRes J₀ J₁ τ α ((σ : ℂ) + (ω : ℂ) * Complex.I)‖ ≤ C₁ / (1 + ω ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    regKernel J₀ J₁ τ α t =
      (2 * π)⁻¹ • ∫ ω : ℝ, Complex.exp (((c : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
        regRes J₀ J₁ τ α ((c : ℂ) + (ω : ℂ) * Complex.I) := by
  let B₀ := ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
  let M₀ := linOpC (J₀.map Complex.ofReal)
  let M₁ := linOpC (J₁.map Complex.ofReal)
  let M : ℝ := ‖M₀‖ + ‖M₁‖
  have hM_nn : 0 ≤ M := by positivity
  have hγ₀ : 0 < γ₀ := hβ₀.trans hβγ
  have hα_pos : 0 < α := hβ₀.trans hα_gt_β
  let g : ℝ → B₀ := fun s ↦ if 0 ≤ s then Real.exp (-c * s) • regKernel J₀ J₁ τ α s else 0
  have hg_cont : Continuous g := by
    have hg_Ici : ContinuousOn g (Ici 0) := by
      have hcont_pos : ContinuousOn (fun s : ℝ ↦
          Real.exp (-c * s) • (fundamentalOp M₀ M₁ τ s - (Real.exp (-α * s) : ℂ) • 1)) (Ici 0) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
          ((continuousOn_fundamentalOp M₀ M₁ τ).sub
            ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousOn.smul continuousOn_const))
      exact hcont_pos.congr fun s hs ↦ by simp [g, regKernel, M₀, M₁, mem_Ici.mp hs]
    have hg_Iic : ContinuousOn g (Iic 0) :=
      (continuousOn_const (c := (0 : B₀))).congr fun s hs ↦ by
        rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
        · simp [g, hlt.not_ge]
        · simp [g, regKernel, fundamentalOp_zero]
    exact continuousOn_univ.mp ((Ici_union_Iic (a := (0 : ℝ))) ▸
      hg_Ici.union_of_isClosed hg_Iic isClosed_Ici isClosed_Iic)
  have hg_Iic_int : IntegrableOn g (Iic 0) := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (ae_ne_real' 0)] with s hs hs0
    simp [g, (lt_of_le_of_ne hs hs0).not_ge]
  have hg_Ioi_int : IntegrableOn g (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(c - M)) (by linarith) 0).const_mul 2).mono'
      hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hR_norm : ‖regKernel J₀ J₁ τ α s‖ ≤ 2 * Real.exp (M * s) := by
      simp only [regKernel, hs.le, ↓reduceIte]
      calc ‖fundamentalOp M₀ M₁ τ s - (Real.exp (-α * s) : ℂ) • 1‖
          ≤ ‖fundamentalOp M₀ M₁ τ s‖ + ‖(Real.exp (-α * s) : ℂ) • (1 : B₀)‖ := norm_sub_le _ _
        _ ≤ Real.exp (M * s) + Real.exp (-α * s) := by
            refine add_le_add (by simpa [max_eq_left hs.le] using
              norm_fundamentalOpC_le_exp J₀ J₁ hτ s) ?_
            rw [norm_smul, norm_one, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (M * s) + Real.exp (M * s) :=
            add_le_add le_rfl (Real.exp_le_exp.mpr (by nlinarith [hs.le, hM_nn, hα_pos]))
        _ = 2 * Real.exp (M * s) := by ring
    simp only [g, hs.le, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-c * s) * ‖regKernel J₀ J₁ τ α s‖
        ≤ Real.exp (-c * s) * (2 * Real.exp (M * s)) := by gcongr
      _ = 2 * Real.exp (-(c - M) * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hg_int : Integrable g :=
    integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hg_Iic_int.union hg_Ioi_int)
  have hFg_eq : ∀ ξ : ℝ,
      𝓕 g ξ = regRes J₀ J₁ τ α ((c : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    let Φ : ℝ → B₀ := fun s ↦ Complex.exp (↑(-2 * π * s * ξ) * Complex.I) • g s
    have hΦ_meas : AEStronglyMeasurable Φ volume :=
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).smul
        hg_cont).aestronglyMeasurable
    have hΦ_int : Integrable Φ := by
      refine hg_int.norm.mono' hΦ_meas ?_
      filter_upwards with s; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hIic_zero : ∫ s in Iic (0 : ℝ), Φ s = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_ne_real' 0] with s hs0 hs
      simp [Φ, g, (lt_of_le_of_ne hs hs0).not_ge]
    rw [← intervalIntegral.integral_Iic_add_Ioi hΦ_int.integrableOn hΦ_int.integrableOn,
      hIic_zero, zero_add]
    have hcongr : ∀ s ∈ Ioi (0 : ℝ), Φ s =
        Complex.exp (-((c : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * (s : ℂ)) •
          regKernel J₀ J₁ τ α s := fun s hs ↦ by
      simp only [Φ, g, hs.le, ↓reduceIte]
      rw [← Complex.coe_smul (Real.exp (-c * s)), smul_smul, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      laplace_regKernel_eq_regRes J₀ J₁ hτ hγ₀ hα_pos hgap (by simp [hc_gt])]
  have hFg_int : Integrable (𝓕 g) := by
    have hFg_cont : Continuous (fun ξ : ℝ ↦
        regRes J₀ J₁ τ α ((c : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I)) :=
      (regRes_differentiableOn J₀ J₁ τ α γ₀ hgap).continuousOn.comp_continuous
        (continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)) fun ξ ↦ by
        change -min γ₀ α < ((c : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I).re
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        linarith [hc_ge, lt_min hβγ hα_gt_β]
    have hmeas : AEStronglyMeasurable (𝓕 g) volume := by
      rw [show 𝓕 g = fun ξ : ℝ ↦ regRes J₀ J₁ τ α
        ((c : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * Complex.I) from funext hFg_eq]
      exact hFg_cont.aestronglyMeasurable
    refine ((integrable_inv_one_add_mul_sq (b := 2 * π) (by positivity)).const_mul C₁).mono'
      hmeas ?_
    filter_upwards with ξ
    rw [hFg_eq ξ]; simpa [div_eq_mul_inv] using hquad c ⟨hc_ge, le_rfl⟩ (2 * π * ξ)
  have hg_rec := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) t
  rw [Real.fourierInv_eq'] at hg_rec
  have hRHS_eq : (∫ ξ : ℝ, Complex.exp (↑(2 * π * ⟪ξ, t⟫) * Complex.I) • 𝓕 g ξ) =
      (2 * π)⁻¹ • ∫ ω : ℝ, Complex.exp (-((c : ℂ) * (t : ℂ))) •
        (Complex.exp (((c : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
          regRes J₀ J₁ τ α ((c : ℂ) + (ω : ℂ) * Complex.I)) := by
    have hcomp' : (fun ξ : ℝ ↦ Complex.exp (↑(2 * π * ⟪ξ, t⟫) * Complex.I) • 𝓕 g ξ) =
        fun ξ ↦ (fun ω : ℝ ↦ Complex.exp (-((c : ℂ) * (t : ℂ))) •
          (Complex.exp (((c : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
            regRes J₀ J₁ τ α ((c : ℂ) + (ω : ℂ) * Complex.I))) (2 * π * ξ) := by
      ext ξ; dsimp only; rw [hFg_eq ξ, smul_smul, ← Complex.exp_add]
      rw [(show ⟪ξ, t⟫ = ξ * t by simp [mul_comm])]; push_cast; ring_nf
    rw [hcomp', Measure.integral_comp_mul_left (fun ω : ℝ ↦
      Complex.exp (-((c : ℂ) * (t : ℂ))) •
        (Complex.exp (((c : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
          regRes J₀ J₁ τ α ((c : ℂ) + (ω : ℂ) * Complex.I))) (2 * π),
      abs_of_pos (inv_pos.mpr (by positivity))]
  have hgt : g t = (Real.exp (-c * t) : ℂ) • regKernel J₀ J₁ τ α t := by
    simp only [g, ht, ↓reduceIte, Complex.coe_smul]
  rw [hRHS_eq, hgt] at hg_rec
  have heq' := congrArg (Complex.exp ((c : ℂ) * (t : ℂ)) • ·) hg_rec
  rw [smul_smul, Complex.ofReal_exp, ← Complex.exp_add,
    show (c : ℂ) * (t : ℂ) + ((-c * t : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_smul] at heq'
  rw [← heq', smul_comm, ← integral_smul]
  refine congrArg ((2 * π)⁻¹ • ·) (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  dsimp only
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

private lemma bromwich_decay_of_neZero {d : ℕ} [NeZero d]
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ₀ β : ℝ} (hβ₀ : 0 < β) (hβγ : β < γ₀)
    (hgap : ∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      ‖fundamentalOp (linOpC (J₀.map Complex.ofReal))
          (linOpC (J₁.map Complex.ofReal)) τ t‖ ≤ K * Real.exp (-β * t) := by
  let B₀ := ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
  let M₀ := linOpC (J₀.map Complex.ofReal); let M₁ := linOpC (J₁.map Complex.ofReal)
  let M : ℝ := ‖M₀‖ + ‖M₁‖; let c : ℝ := M + 1; let α : ℝ := max c β + 1
  have hM_nn : 0 ≤ M := by positivity
  have hc_gt : M < c := by dsimp [c]; linarith
  have hbc : -β ≤ c := by dsimp [c]; linarith
  have hα_gt_β : β < α := by dsimp [α]; linarith [le_max_right c β]
  obtain ⟨C₁, hC₁_pos, hquad⟩ := regRes_quad_vertical_bound J₀ J₁ hτ hβ₀ hβγ hα_gt_β hgap
  refine ⟨C₁ / 2 + 1, by linarith, fun t ht ↦ ?_⟩
  have hinv := regKernel_fourier_inversion J₀ J₁ hτ hβ₀ hβγ hα_gt_β hc_gt hbc hgap hquad ht
  have hshift_norm := cauchy_rect_shift_vertical_norm_le hbc ht
    (show -min γ₀ α < -β by linarith [lt_min hβγ hα_gt_β])
    (regRes_differentiableOn J₀ J₁ τ α γ₀ hgap) hquad
  have hR_bound : ‖regKernel J₀ J₁ τ α t‖ ≤ (C₁ / 2) * Real.exp (-β * t) := by
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc (2 * π)⁻¹ * ‖∫ ω : ℝ, Complex.exp (((c : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) •
            regRes J₀ J₁ τ α ((c : ℂ) + (ω : ℂ) * Complex.I)‖
        ≤ (2 * π)⁻¹ * (Real.exp (-β * t) * C₁ * π) := by gcongr
      _ = (C₁ / 2) * Real.exp (-β * t) := by field_simp [Real.pi_ne_zero]
  have hX_split : fundamentalOp M₀ M₁ τ t =
      regKernel J₀ J₁ τ α t + (Real.exp (-α * t) : ℂ) • (1 : B₀) := by
    simp only [regKernel, ht, ↓reduceIte, sub_add_cancel, M₀, M₁]
  have hα_exp : Real.exp (-α * t) ≤ Real.exp (-β * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hα_gt_β, ht])
  calc ‖fundamentalOp M₀ M₁ τ t‖
      ≤ ‖regKernel J₀ J₁ τ α t‖ + ‖(Real.exp (-α * t) : ℂ) • (1 : B₀)‖ := by
        rw [hX_split]; exact norm_add_le _ _
    _ ≤ (C₁ / 2) * Real.exp (-β * t) + Real.exp (-α * t) := by
        refine add_le_add hR_bound ?_
        rw [norm_smul, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ (C₁ / 2) * Real.exp (-β * t) + Real.exp (-β * t) := add_le_add le_rfl hα_exp
    _ = (C₁ / 2 + 1) * Real.exp (-β * t) := by ring

end BromwichInternal

/-! ### Bromwich Exponential Decay and Linearized Exponential Stability -/

section PublicTheorems

/-- **Spectral Gap and Bromwich Exponential Decay of the Fundamental Matrix Solution.**
If `discreteDelayCharFun J₀ J₁ τ` (`τ ≥ 0`) is spectrally stable (`z.re < 0` at every root), then
there exists `γ₀ > 0` with `discreteDelayCharFun J₀ J₁ τ z ≠ 0` for `z.re ≥ -γ₀`, and for every
`β ∈ (0, γ₀)` there exists `K ≥ 1` such that `‖fundamentalOp A₀ A₁ τ t‖ ≤ K * Real.exp (-β * t)`
and `‖fundamentalMatrix J₀ J₁ τ t *ᵥ v‖ ≤ K * Real.exp (-β * t) * ‖v‖` for `t ≥ 0`. -/
theorem exists_bromwich_exp_decay_discreteDelay {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hstab : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0) :
    ∃ γ₀ > 0, (∀ z : ℂ, -γ₀ ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0) ∧
      ∀ {β : ℝ}, 0 < β → β < γ₀ → ∃ K : ℝ, 1 ≤ K ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖fundamentalOp J₀.mulVecLin.toContinuousLinearMap
              J₁.mulVecLin.toContinuousLinearMap τ t‖ ≤ K * Real.exp (-β * t)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : Fin d → ℝ,
          ‖fundamentalMatrix J₀ J₁ τ t *ᵥ v‖ ≤ K * Real.exp (-β * t) * ‖v‖) := by
  obtain ⟨γ₀, hγ₀, -, hgap⟩ := exists_spectral_gap_of_discreteDelayCharFun J₀ J₁ hτ hstab
  refine ⟨γ₀, hγ₀, hgap, fun {β} hβ₀ hβγ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, le_rfl, fun t _ ↦ ?_, fun t _ v ↦ ?_⟩
    · rw [show fundamentalOp J₀.mulVecLin.toContinuousLinearMap
          J₁.mulVecLin.toContinuousLinearMap τ t = 0 from by ext v i; exact Fin.elim0 i,
        norm_zero, one_mul]; exact (Real.exp_pos _).le
    · rw [show fundamentalMatrix J₀ J₁ τ t *ᵥ v = 0 from by ext i; exact Fin.elim0 i,
        norm_zero, one_mul]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg v)
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨K, hK1, hKbd⟩ := bromwich_decay_of_neZero J₀ J₁ hτ hβ₀ hβγ hgap
    refine ⟨K, hK1, fun t ht ↦ ?_, fun t ht v ↦ ?_⟩
    · rw [norm_fundamentalOp_real_eq_complex J₀ J₁ hτ ht]; exact hKbd t ht
    · rw [fundamentalMatrix_mulVec]
      exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
        (by rw [norm_fundamentalOp_real_eq_complex J₀ J₁ hτ ht]; exact hKbd t ht) (norm_nonneg v))

/-- **Origin-tangency from vanishing Fréchet derivative.**
If `g (0, 0) = 0` and `HasFDerivAt g 0 (0, 0)`, then `g` satisfies the superlinear origin-tangency
estimate `∀ ε > 0, ∃ r > 0, max ‖u₀‖ ‖u₁‖ ≤ r → ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖`. -/
theorem exists_origin_tangency_of_hasFDerivAt_zero {d : ℕ}
    {g : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)} (hg0 : g (0, 0) = 0)
    (hd : HasFDerivAt g (0 : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ)) (0, 0)) :
    ∀ ε > 0, ∃ r > 0, ∀ u₀ u₁ : Fin d → ℝ, max ‖u₀‖ ‖u₁‖ ≤ r →
      ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖ := by
  intro ε hε
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := Metric.eventually_nhds_iff.mp (hd hε)
  refine ⟨r₀ / 2, half_pos hr₀, fun u₀ u₁ hmax ↦ ?_⟩
  have hdist : dist (u₀, u₁) 0 < r₀ := by rw [dist_zero_right, Prod.norm_def]; linarith
  simpa [hg0] using hr₀_bd hdist

private lemma intervalIntegrable_fundamentalMatrix_comp_sub {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ c a b : ℝ) (hab : a ≤ b)
    {h : ℝ → Fin d → ℝ} (hh : ContinuousOn h (Icc a b)) :
    IntervalIntegrable (fun s ↦ fundamentalMatrix J₀ J₁ τ (c - s) *ᵥ h s) volume a b := by
  have hcont_piece : ∀ u v : ℝ, u ≤ v → (∀ s ∈ Icc u v, 0 ≤ c - s) →
      ContinuousOn h (Icc u v) →
      IntervalIntegrable (fun s ↦ fundamentalMatrix J₀ J₁ τ (c - s) *ᵥ h s) volume u v := by
    intro u v huv hnonneg hh_uv
    have hX : ContinuousOn (fun s ↦ fundamentalMatrix J₀ J₁ τ (c - s)) (Icc u v) :=
      (continuousOn_fundamentalMatrix J₀ J₁ τ).comp
        (continuousOn_const.sub continuousOn_id) fun s hs ↦ hnonneg s hs
    have hcont : ContinuousOn (fun s ↦ fundamentalMatrix J₀ J₁ τ (c - s) *ᵥ h s) (Icc u v) := by
      rw [continuousOn_pi]; intro i
      exact continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hX)).mul
          ((continuous_apply j).comp_continuousOn hh_uv)
    exact (uIcc_of_le huv ▸ hcont).intervalIntegrable
  have hzero_piece : ∀ u v : ℝ, u ≤ v → (∀ s ∈ Ioo u v, c - s < 0) →
      IntervalIntegrable (fun s ↦ fundamentalMatrix J₀ J₁ τ (c - s) *ᵥ h s) volume u v := by
    intro u v huv hneg
    refine (intervalIntegrable_const (c := (0 : Fin d → ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (ae_ne_real' v)] with s hs hsv
    rw [uIoc_of_le huv] at hs
    rw [fundamentalMatrix_of_neg J₀ J₁ τ (hneg s ⟨hs.1, lt_of_le_of_ne hs.2 hsv⟩),
      Matrix.zero_mulVec]
  rcases le_total c a with hca | hac
  · exact hzero_piece a b hab fun s hs ↦ by linarith [hs.1, hca]
  · rcases le_total b c with hbc | hcb
    · exact hcont_piece a b hab (fun s hs ↦ by linarith [hs.2, hbc]) hh
    · exact (hcont_piece a c hac (fun s hs ↦ by linarith [hs.2])
        (hh.mono (Icc_subset_Icc_right hcb))).trans
        (hzero_piece c b hcb fun s hs ↦ by linarith [hs.1])

/-- **Principle of Linearized Exponential Stability (finite-horizon form).**
If `discreteDelayCharFun J₀ J₁ τ` (`τ ≥ 0`) is spectrally stable with spectral gap `γ₀ > 0`, and
`g` is continuous and superlinearly tangent at `(0, 0)`, then for every `μ ∈ (0, γ₀)` there exist
`δ > 0` and `C ≥ 1` such that every solution `x` on `[-τ, T]` (`T ≥ 0`) with initial history norm
at most `M₀ < δ` satisfies `‖x t‖ ≤ C * M₀ * Real.exp (-μ * t)` for all `t ∈ [0, T]`. -/
theorem exists_linearized_exp_stability_discreteDelay {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstab : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0)
    (g : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)) (hg_cont : Continuous g)
    (hg_tan : ∀ ε > 0, ∃ r > 0, ∀ u₀ u₁ : Fin d → ℝ, max ‖u₀‖ ‖u₁‖ ≤ r →
      ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖) :
    ∃ γ₀ > 0, ∀ {μ : ℝ}, 0 < μ → μ < γ₀ → ∃ δ > 0, ∃ C ≥ 1,
      ∀ {T : ℝ}, 0 ≤ T → ∀ {x : ℝ → Fin d → ℝ} {M₀ : ℝ},
        ContinuousOn x (Icc (-τ) T) →
        (∀ t ∈ Ioo 0 T, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + g (x t, x (t - τ))) t) →
        0 ≤ M₀ → M₀ < δ → (∀ s ∈ Icc (-τ) 0, ‖x s‖ ≤ M₀) →
        ∀ t ∈ Icc 0 T, ‖x t‖ ≤ C * M₀ * Real.exp (-μ * t) := by
  obtain ⟨γ₀, hγ₀, -, hdecay⟩ := exists_bromwich_exp_decay_discreteDelay J₀ J₁ hτ hstab
  refine ⟨γ₀, hγ₀, fun {μ} hμ₀ hμγ ↦ ?_⟩
  let β : ℝ := (μ + γ₀) / 2
  have hμβ : μ < β := by dsimp [β]; linarith
  have hβγ : β < γ₀ := by dsimp [β]; linarith
  have hβ₀ : 0 < β := hμ₀.trans hμβ
  obtain ⟨K, hK1, -, hKmat⟩ := hdecay hβ₀ hβγ
  have hK0 : 0 ≤ K := by linarith
  let C₀ : ℝ := K * (1 + τ * Real.exp (β * τ) * ‖J₁.mulVecLin.toContinuousLinearMap‖)
  let C : ℝ := C₀ + 1
  have hC1 : 1 ≤ C := by have : 0 ≤ C₀ := mul_nonneg hK0 (by positivity); dsimp [C]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let denom : ℝ := K * ((1 + Real.exp (β * τ)) + τ * Real.exp (β * τ)) + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let ε : ℝ := min (β - μ) 1 / denom
  have hε_pos : 0 < ε := div_pos (lt_min (by linarith) zero_lt_one) hdenom_pos
  obtain ⟨r, hr_pos, hr_bd⟩ := hg_tan ε hε_pos
  let θ : ℝ := K * ε * (1 + Real.exp (β * τ))
  have hθ_nn : 0 ≤ θ := mul_nonneg (mul_nonneg hK0 hε_pos.le) (by positivity)
  have hθ_le : θ ≤ β - μ := by
    have h1 : K * (1 + Real.exp (β * τ)) ≤ denom := by
      have : 0 ≤ K * (τ * Real.exp (β * τ)) := mul_nonneg hK0 (by positivity)
      dsimp [denom]; nlinarith
    calc θ = (K * (1 + Real.exp (β * τ))) * (min (β - μ) 1 / denom) := by dsimp [θ, ε]; ring
      _ ≤ denom * (min (β - μ) 1 / denom) := by gcongr
      _ ≤ β - μ := by rw [mul_div_cancel₀ _ hdenom_pos.ne']; exact min_le_left _ _
  have hKετ_le : K * ε * τ * Real.exp (β * τ) ≤ 1 := by
    have h1 : K * (τ * Real.exp (β * τ)) ≤ denom := by
      have : 0 ≤ K * (1 + Real.exp (β * τ)) := mul_nonneg hK0 (by positivity)
      dsimp [denom]; nlinarith
    calc K * ε * τ * Real.exp (β * τ)
        = (K * (τ * Real.exp (β * τ))) * (min (β - μ) 1 / denom) := by dsimp [ε]; ring
      _ ≤ denom * (min (β - μ) 1 / denom) := by gcongr
      _ ≤ 1 := by rw [mul_div_cancel₀ _ hdenom_pos.ne']; exact min_le_right _ _
  let δ : ℝ := r / (2 * C)
  refine ⟨δ, div_pos hr_pos (by positivity), C, hC1, fun {T} hT {x} {M₀} hx_cont hx_deriv hM₀_nn
      hM₀_lt hx_init ↦ ?_⟩
  have hstep1 : ∀ T₀ ∈ Icc 0 T, (∀ s ∈ Icc (-τ) T₀, ‖x s‖ ≤ r) →
      ∀ t ∈ Icc 0 T₀, ‖x t‖ ≤ C * M₀ * Real.exp (-μ * t) := by
    intro T₀ hT₀ hr_ball
    let f : ℝ → Fin d → ℝ := fun s ↦ g (x s, x (s - τ))
    have hf_cont : ContinuousOn f (Icc 0 T₀) :=
      hg_cont.comp_continuousOn ((hx_cont.mono (Icc_subset_Icc (neg_nonpos.mpr hτ)
        hT₀.2)).prodMk (hx_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2, hT₀.2, hτ]⟩))
    have hvoc := variationOfConstants_matrix J₀ J₁ hτ hT₀.1
      (hx_cont.mono (Icc_subset_Icc_right hT₀.2)) hf_cont
      fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le hT₀.2⟩
    let w : ℝ → ℝ := fun s ↦ Real.exp (β * s) * ‖x s‖
    have hw_cont : ContinuousOn w (Icc (-τ) T₀) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hx_cont.mono (Icc_subset_Icc_right hT₀.2)).norm
    have hw_id : ∀ u : ℝ, ‖x u‖ = Real.exp (-β * u) * w u := fun u ↦ by
      dsimp [w]; rw [← mul_assoc, ← Real.exp_add]; simp
    have hw_init : ∀ u ∈ Icc (-τ) 0, w u ≤ M₀ := fun u hu ↦ by
      simpa using mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ₀.le hu.2))
        (hx_init u hu) (norm_nonneg _) zero_le_one
    have hw_gron : ∀ t ∈ Icc 0 T₀, w t ≤ C * M₀ + θ * ∫ s in (0 : ℝ)..t, w s := fun t ht ↦ by
      have hXf_int : IntervalIntegrable
          (fun s ↦ fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s) volume 0 t :=
        intervalIntegrable_fundamentalMatrix_comp_sub J₀ J₁ τ t 0 t ht.1
          (hf_cont.mono (Icc_subset_Icc_right ht.2))
      have h_hist_bd : Real.exp (β * t) *
          ‖∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖ ≤
          K * τ * Real.exp (β * τ) * ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ := by
        have hpt : ∀ s ∈ uIcc (-τ) 0,
            ‖fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖ ≤
              K * Real.exp (-β * t) * Real.exp (β * τ) *
                ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ := fun s hs ↦ by
          rw [uIcc_of_le (neg_nonpos.mpr hτ)] at hs
          have hJ₁ : ‖J₁ *ᵥ x s‖ ≤ ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ :=
            (J₁.mulVecLin.toContinuousLinearMap.le_opNorm (x s)).trans
              (mul_le_mul_of_nonneg_left (hx_init s hs) (norm_nonneg _))
          by_cases hneg : t - s - τ < 0
          · rw [fundamentalMatrix_of_neg J₀ J₁ τ hneg, Matrix.zero_mulVec, norm_zero]; positivity
          · have hKbd := hKmat (t - s - τ) (not_lt.mp hneg) (J₁ *ᵥ x s)
            have hexp_s : Real.exp (-β * (t - s - τ)) ≤ Real.exp (-β * t) * Real.exp (β * τ) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hβ₀.le, hs.2])
            exact hKbd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hexp_s hK0) hJ₁
              (norm_nonneg _) (mul_nonneg hK0 (by positivity))).trans_eq (by ring))
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun s hs ↦ hpt s (uIoc_subset_uIcc hs))
        rw [show |(0 : ℝ) - -τ| = τ from (by simp [abs_of_nonneg hτ])] at hnorm_le
        calc Real.exp (β * t) *
              ‖∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖
            ≤ Real.exp (β * t) * (K * Real.exp (-β * t) * Real.exp (β * τ) *
                ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ * τ) := by gcongr
          _ = (Real.exp (β * t) * Real.exp (-β * t)) * (K * τ * Real.exp (β * τ) *
                ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀) := by ring
          _ = K * τ * Real.exp (β * τ) * ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ := by
              rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      have hw_int0 : IntervalIntegrable w volume 0 t :=
        (uIcc_of_le ht.1 ▸ hw_cont.mono
          (Icc_subset_Icc (neg_nonpos.mpr hτ) ht.2)).intervalIntegrable
      have hw_sh_int : IntervalIntegrable (fun s ↦ w (s - τ)) volume 0 t := by
        have hw_sub_cont : ContinuousOn w (uIcc (0 - τ) (t - τ)) := by
          rw [uIcc_of_le (by linarith [ht.1])]
          exact hw_cont.mono (Icc_subset_Icc (by linarith) (by linarith [ht.2, hτ]))
        simpa using hw_sub_cont.intervalIntegrable.comp_sub_right τ
      have hnl_bd : Real.exp (β * t) *
          ‖∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖ ≤
          K * ε * ∫ s in (0 : ℝ)..t, (w s + Real.exp (β * τ) * w (s - τ)) := by
        have hpt : ∀ s ∈ Icc 0 t,
            ‖fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖ ≤
              Real.exp (-β * t) * (K * ε * (w s + Real.exp (β * τ) * w (s - τ))) := fun s hs ↦ by
          have hf_bd : ‖f s‖ ≤ ε * max ‖x s‖ ‖x (s - τ)‖ := hr_bd (x s) (x (s - τ))
            (max_le (hr_ball s ⟨by linarith [hs.1, hτ], hs.2.trans ht.2⟩)
              (hr_ball (s - τ) ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hτ]⟩))
          have h2 : ‖x (s - τ)‖ = Real.exp (-β * s) * (Real.exp (β * τ) * w (s - τ)) := by
            have hexp : Real.exp (-β * (s - τ)) = Real.exp (-β * s) * Real.exp (β * τ) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hw_id (s - τ), hexp, mul_assoc]
          have hmax_w : max ‖x s‖ ‖x (s - τ)‖ ≤
              Real.exp (-β * s) * (w s + Real.exp (β * τ) * w (s - τ)) := by
            rw [hw_id s, h2, mul_add]
            exact max_le (le_add_of_nonneg_right (by positivity))
              (le_add_of_nonneg_left (by positivity))
          have hexp_split : Real.exp (-β * (t - s)) * Real.exp (-β * s) = Real.exp (-β * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc ‖fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖
              ≤ K * Real.exp (-β * (t - s)) * ‖f s‖ := hKmat (t - s) (sub_nonneg.mpr hs.2) (f s)
            _ ≤ K * Real.exp (-β * (t - s)) * (ε * max ‖x s‖ ‖x (s - τ)‖) := by gcongr
            _ ≤ K * Real.exp (-β * (t - s)) *
                  (ε * (Real.exp (-β * s) * (w s + Real.exp (β * τ) * w (s - τ)))) := by gcongr
            _ = (Real.exp (-β * (t - s)) * Real.exp (-β * s)) *
                  (K * ε * (w s + Real.exp (β * τ) * w (s - τ))) := by ring
            _ = Real.exp (-β * t) * (K * ε * (w s + Real.exp (β * τ) * w (s - τ))) := by
                rw [hexp_split]
        have hmono := intervalIntegral.integral_mono_on ht.1 hXf_int.norm
          ((hw_int0.add (hw_sh_int.const_mul (Real.exp (β * τ)))).const_mul
            (Real.exp (-β * t) * (K * ε)))
          fun s hs ↦ (hpt s hs).trans_eq (by ring)
        have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm ht.1).trans hmono
        rw [intervalIntegral.integral_const_mul] at hnorm_le
        calc Real.exp (β * t) * ‖∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖
            ≤ (Real.exp (β * t) * Real.exp (-β * t)) * (K * ε *
                ∫ s in (0 : ℝ)..t, (w s + Real.exp (β * τ) * w (s - τ))) := by
              nlinarith [mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos (β * t)).le]
          _ = K * ε * ∫ s in (0 : ℝ)..t, (w s + Real.exp (β * τ) * w (s - τ)) := by
              rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      have hsh_bound : ∫ s in (0 : ℝ)..t, w (s - τ) ≤ τ * M₀ + ∫ s in (0 : ℝ)..t, w s := by
        have hw_sub : ∀ a b : ℝ, a ∈ Icc (-τ) T₀ → b ∈ Icc (-τ) T₀ →
            IntervalIntegrable w volume a b := fun a b ha hb ↦
          (hw_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
        have hcov : ∫ s in (0 : ℝ)..t, w (s - τ) = ∫ u in (-τ)..(t - τ), w u :=
          (intervalIntegral.integral_comp_sub_right w τ (a := 0) (b := t)).trans (by simp)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hw_sub (-τ) 0 ⟨le_rfl, (neg_nonpos.mpr hτ).trans hT₀.1⟩ ⟨neg_nonpos.mpr hτ, hT₀.1⟩)
          (hw_sub 0 (t - τ) ⟨neg_nonpos.mpr hτ, hT₀.1⟩ ⟨by linarith [ht.1], by linarith [ht.2, hτ]⟩)
        have h1 : ∫ u in (-τ)..0, w u ≤ τ * M₀ := by
          simpa [sub_neg_eq_add, mul_comm] using intervalIntegral.integral_mono_on
            (neg_nonpos.mpr hτ)
            (hw_sub (-τ) 0 ⟨le_rfl, (neg_nonpos.mpr hτ).trans hT₀.1⟩ ⟨neg_nonpos.mpr hτ, hT₀.1⟩)
            (intervalIntegrable_const (c := M₀)) fun u hu ↦ hw_init u hu
        have h2 : ∫ u in (0 : ℝ)..(t - τ), w u ≤ ∫ s in (0 : ℝ)..t, w s := by
          by_cases htτ : t ≤ τ
          · have hnonpos : ∫ u in (0 : ℝ)..(t - τ), w u ≤ 0 := by
              rw [intervalIntegral.integral_symm, neg_nonpos]
              exact intervalIntegral.integral_nonneg (sub_nonpos.mpr htτ) fun u _ ↦
                mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
            exact hnonpos.trans (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
              mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          · exact intervalIntegral.integral_mono_interval le_rfl
              (sub_nonneg.mpr (lt_of_not_ge htτ).le) (by linarith [hτ])
              (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hw_int0
        rw [hcov, ← hsplit]; linarith
      have hx0_bd : Real.exp (β * t) * ‖fundamentalMatrix J₀ J₁ τ t *ᵥ x 0‖ ≤ K * M₀ := by
        have hx0_norm : ‖x 0‖ ≤ M₀ := hx_init 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
        calc Real.exp (β * t) * ‖fundamentalMatrix J₀ J₁ τ t *ᵥ x 0‖
            ≤ Real.exp (β * t) * (K * Real.exp (-β * t) * M₀) := by
              gcongr; exact (hKmat t ht.1 (x 0)).trans (by gcongr)
          _ = K * ((Real.exp (β * t) * Real.exp (-β * t)) * M₀) := by ring
          _ = K * M₀ := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      have hvoc_t : w t ≤ Real.exp (β * t) * (‖fundamentalMatrix J₀ J₁ τ t *ᵥ x 0‖ +
          ‖∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖ +
          ‖∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖) := by
        dsimp [w]
        have htri : ‖x t‖ ≤ ‖fundamentalMatrix J₀ J₁ τ t *ᵥ x 0‖ +
            ‖∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖ +
            ‖∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖ := by
          rw [hvoc t ht]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      have hadd_nl : K * ε * ∫ s in (0 : ℝ)..t, (w s + Real.exp (β * τ) * w (s - τ)) ≤
          M₀ + θ * ∫ s in (0 : ℝ)..t, w s := by
        rw [intervalIntegral.integral_add hw_int0 (hw_sh_int.const_mul _),
          intervalIntegral.integral_const_mul]
        calc K * ε * ((∫ s in (0 : ℝ)..t, w s) + Real.exp (β * τ) * ∫ s in (0 : ℝ)..t, w (s - τ))
            ≤ K * ε * ((∫ s in (0 : ℝ)..t, w s) +
                Real.exp (β * τ) * (τ * M₀ + ∫ s in (0 : ℝ)..t, w s)) := by
              have : 0 ≤ K * ε := mul_nonneg hK0 hε_pos.le; gcongr
          _ = (K * ε * τ * Real.exp (β * τ)) * M₀ + θ * ∫ s in (0 : ℝ)..t, w s := by
              dsimp [θ]; ring
          _ ≤ 1 * M₀ + θ * ∫ s in (0 : ℝ)..t, w s := by gcongr
          _ = M₀ + θ * ∫ s in (0 : ℝ)..t, w s := by rw [one_mul]
      calc w t ≤ Real.exp (β * t) * ‖fundamentalMatrix J₀ J₁ τ t *ᵥ x 0‖ +
              Real.exp (β * t) *
                ‖∫ s in (-τ)..0, fundamentalMatrix J₀ J₁ τ (t - s - τ) *ᵥ (J₁ *ᵥ x s)‖ +
              Real.exp (β * t) *
                ‖∫ s in (0 : ℝ)..t, fundamentalMatrix J₀ J₁ τ (t - s) *ᵥ f s‖ := by
            linarith [hvoc_t]
        _ ≤ K * M₀ + K * τ * Real.exp (β * τ) * ‖J₁.mulVecLin.toContinuousLinearMap‖ * M₀ +
              (M₀ + θ * ∫ s in (0 : ℝ)..t, w s) :=
            add_le_add (add_le_add hx0_bd h_hist_bd) (hnl_bd.trans hadd_nl)
        _ = C * M₀ + θ * ∫ s in (0 : ℝ)..t, w s := by dsimp [C, C₀]; ring
    intro t ht
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
      (hw_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))).integrableOn_Icc hθ_nn
      (ae_restrict_of_forall_mem measurableSet_Icc hw_gron) ht (hw_gron t ht)
    have hexp_mul : Real.exp (-β * t) * Real.exp (θ * t) ≤ Real.exp (-μ * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hθ_le, ht.1])
    calc ‖x t‖ = Real.exp (-β * t) * w t := hw_id t
      _ ≤ Real.exp (-β * t) * (C * M₀ * Real.exp (θ * t)) :=
          mul_le_mul_of_nonneg_left (by simpa [sub_zero] using hgr) (Real.exp_pos _).le
      _ = C * M₀ * (Real.exp (-β * t) * Real.exp (θ * t)) := by ring
      _ ≤ C * M₀ * Real.exp (-μ * t) := by gcongr
  have hM₀_lt_r : M₀ < r := hM₀_lt.trans_le (by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith [hC1, hr_pos])
  have hall_ball : ∀ t ∈ Icc 0 T, ‖x t‖ < r := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := Icc 0 T ∩ x ⁻¹' {v : Fin d → ℝ | r ≤ ‖v‖}
    have hS_closed : IsClosed S :=
      (hx_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_le continuous_const continuous_norm)
    obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left).exists_isMinOn
        (by obtain ⟨t₀, ht₀, hle⟩ := hnot; exact ⟨t₀, ht₀, hle⟩) continuousOn_id
    have h0_lt_Tstar : 0 < Tstar := by
      rcases eq_or_lt_of_le hTstar_mem.1.1 with rfl | hpos
      · linarith [hx_init 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩, show r ≤ ‖x 0‖ from hTstar_mem.2]
      · exact hpos
    have h_lt_on : ∀ s ∈ Ico 0 Tstar, ‖x s‖ < r := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact absurd (hTstar_min ⟨⟨hs.1, hs.2.le.trans hTstar_mem.1.2⟩, hle⟩) (not_le.mpr hs.2)
    have hTstar_le : ‖x Tstar‖ ≤ r := by
      by_contra hgt; push Not at hgt
      have hcont_at := (hx_cont.norm.mono
        (Icc_subset_Icc (neg_nonpos.mpr hτ) hTstar_mem.1.2)).continuousWithinAt
        ⟨h0_lt_Tstar.le, le_rfl⟩ |>.mono Ico_subset_Icc_self
      obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont_at ((‖x Tstar‖ - r) / 2)
        (by linarith)
      let s : ℝ := max 0 (Tstar - min (Tstar / 2) (δ₁ / 2))
      have hs_mem : s ∈ Ico 0 Tstar := ⟨le_max_left _ _, max_lt h0_lt_Tstar
        (by linarith [lt_min (half_pos h0_lt_Tstar) (half_pos hδ₁)])⟩
      have hdist : dist s Tstar < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
        linarith [le_max_right 0 (Tstar - min (Tstar / 2) (δ₁ / 2)),
          min_le_right (Tstar / 2) (δ₁ / 2)]
      have hle := hclose hs_mem hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hle
      linarith [h_lt_on s hs_mem, hle.2]
    have hbd_Tstar := hstep1 Tstar hTstar_mem.1 (fun s hs ↦ by
      by_cases hs0 : s ≤ 0
      · exact (hx_init s ⟨hs.1, hs0⟩).trans hM₀_lt_r.le
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hTstar_le
        · exact (h_lt_on s ⟨(lt_of_not_ge hs0).le, hlt⟩).le) Tstar ⟨h0_lt_Tstar.le, le_rfl⟩
    have hexp1 : Real.exp (-μ * Tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hμ₀, h0_lt_Tstar])
    have hcontra : r ≤ C * M₀ := (show r ≤ ‖x Tstar‖ from hTstar_mem.2).trans (hbd_Tstar.trans
      ((mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hC_pos.le hM₀_nn)).trans_eq (mul_one _)))
    have hCM₀ : C * M₀ < r / 2 := by
      have := mul_lt_mul_of_pos_left hM₀_lt hC_pos
      dsimp [δ] at this; field_simp [hC_pos.ne'] at this ⊢; linarith
    linarith
  exact hstep1 T ⟨hT, le_rfl⟩ fun s hs ↦ by
    by_cases hs0 : s ≤ 0
    · exact (hx_init s ⟨hs.1, hs0⟩).trans hM₀_lt_r.le
    · exact (hall_ball s ⟨(lt_of_not_ge hs0).le, hs.2⟩).le

/-- **Principle of Linearized Exponential Stability (global `[0, ∞)` form).** -/
theorem exists_linearized_exp_stability_discreteDelay_Ici {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstab : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0)
    (g : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)) (hg_cont : Continuous g)
    (hg_tan : ∀ ε > 0, ∃ r > 0, ∀ u₀ u₁ : Fin d → ℝ, max ‖u₀‖ ‖u₁‖ ≤ r →
      ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖) :
    ∃ γ₀ > 0, ∀ {μ : ℝ}, 0 < μ → μ < γ₀ → ∃ δ > 0, ∃ C ≥ 1,
      ∀ {x : ℝ → Fin d → ℝ} {M₀ : ℝ},
        ContinuousOn x (Ici (-τ)) →
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + g (x t, x (t - τ))) t) →
        0 ≤ M₀ → M₀ < δ → (∀ s ∈ Icc (-τ) 0, ‖x s‖ ≤ M₀) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C * M₀ * Real.exp (-μ * t) := by
  obtain ⟨γ₀, hγ₀, hfin⟩ :=
    exists_linearized_exp_stability_discreteDelay J₀ J₁ hτ hstab g hg_cont hg_tan
  exact ⟨γ₀, hγ₀, fun {μ} hμ₀ hμγ ↦ let ⟨δ, hδ, C, hC, hbd⟩ := hfin hμ₀ hμγ
    ⟨δ, hδ, C, hC, fun hx_cont hx_deriv hM₀_nn hM₀_lt hx_init t ht ↦ hbd ht
      (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1)
      hM₀_nn hM₀_lt hx_init t ⟨ht, le_rfl⟩⟩⟩

end PublicTheorems

/-! ### Linearized Stability and Sharpness Witnesses -/

section Witnesses

private lemma exp_neg_mul_charFun_eq_zero_imp_re_lt_zero {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : τ < Real.pi / 2) {z : ℂ}
    (hz : discreteDelayCharFun (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun _ _ ↦ (-1 : ℝ)) τ z = 0) : z.re < 0 := by
  rw [discreteDelayCharFun_def] at hz; dsimp only at hz; rw [Matrix.det_fin_one] at hz
  have hz' : z + Complex.exp (-z * (τ : ℂ)) = 0 := by
    simpa [Matrix.one_apply, sub_eq_add_neg] using hz
  by_contra hre; push Not at hre
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hz'
    have hre0 := congrArg Complex.re hz'; simp at hre0; linarith
  · have hnorm : ‖z‖ ≤ 1 := by
      rw [eq_neg_of_add_eq_zero_left hz', norm_neg, Complex.norm_exp,
        show (-z * (τ : ℂ)).re = -z.re * τ by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hy_abs : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hnorm
    have hcos_pos : 0 < Real.cos (z.im * τ) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [neg_abs_le z.im], by nlinarith [le_abs_self z.im]⟩
    have hre_eq := congrArg Complex.re hz'
    rw [Complex.add_re, Complex.exp_re, show (-z * (τ : ℂ)).re = -z.re * τ by simp,
      show (-z * (τ : ℂ)).im = -(z.im * τ) by simp, Real.cos_neg, Complex.zero_re] at hre_eq
    linarith [Real.exp_pos (-z.re * τ), mul_pos (Real.exp_pos (-z.re * τ)) hcos_pos]

/-- **Local exponential stability witness: delayed cubic oscillator `x'(t) = -x(t - τ) - x(t)^3`.**
For every `τ ∈ [0, π / 2)`, the origin is locally exponentially stable. -/
theorem delayed_cubic_local_exp_stability_witness {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_lt : τ < Real.pi / 2) :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let g : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ ↦ -(p.1 0) ^ 3
    ∃ μ > 0, ∃ δ > 0, ∃ C ≥ 1, ∀ {x : ℝ → Fin 1 → ℝ} {M₀ : ℝ},
      ContinuousOn x (Ici (-τ)) →
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + g (x t, x (t - τ))) t) →
      0 ≤ M₀ → M₀ < δ → (∀ s ∈ Icc (-τ) 0, ‖x s‖ ≤ M₀) →
      ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ C * M₀ * Real.exp (-μ * t) := by
  intro J₀ J₁ g
  have hg_cont : Continuous g :=
    continuous_pi fun _ ↦ (((continuous_apply 0).comp continuous_fst).pow 3).neg
  have hg_tan : ∀ ε > 0, ∃ r > 0, ∀ u₀ u₁ : Fin 1 → ℝ, max ‖u₀‖ ‖u₁‖ ≤ r →
      ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖ := fun ε hε ↦ by
    refine ⟨Real.sqrt ε, Real.sqrt_pos.mpr hε, fun u₀ u₁ hmax ↦ ?_⟩
    have hu₀_bd : |u₀ 0| ≤ max ‖u₀‖ ‖u₁‖ := (norm_le_pi_norm u₀ 0).trans (le_max_left _ _)
    have hsq : (u₀ 0) ^ 2 ≤ ε := by
      simpa [Real.sq_sqrt hε.le] using pow_le_pow_left₀ (abs_nonneg _) (hu₀_bd.trans hmax) 2
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (le_trans (norm_nonneg _) (le_max_left _ _)))]
    intro _; dsimp [g]; rw [abs_neg, abs_pow, pow_succ, sq_abs]
    exact mul_le_mul hsq hu₀_bd (abs_nonneg _) hε.le
  obtain ⟨γ₀, hγ₀, hstab_exp⟩ := exists_linearized_exp_stability_discreteDelay_Ici J₀ J₁ hτ0
    (fun z hz ↦ exp_neg_mul_charFun_eq_zero_imp_re_lt_zero hτ0 hτ_lt hz) g hg_cont hg_tan
  exact ⟨γ₀ / 2, half_pos hγ₀, hstab_exp (μ := γ₀ / 2) (half_pos hγ₀) (half_lt_self hγ₀)⟩

/-- **Sharpness of strict spectral stability at `τ = π / 2`.**
At `τ = π / 2`, all characteristic roots of `x'(t) = -x(t - π / 2)` satisfy `z.re ≤ 0` (with
`I` on the imaginary axis), yet `x_ε(t) = ε cos t` is a non-decaying solution for every `ε > 0`. -/
theorem sharpness_nondecaying_at_pi_div_two :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let τ : ℝ := Real.pi / 2
    (∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re ≤ 0) ∧
      discreteDelayCharFun J₀ J₁ τ Complex.I = 0 ∧
      ∀ ε : ℝ, 0 < ε →
        let x : ℝ → Fin 1 → ℝ := fun t _ ↦ ε * Real.cos t
        (∀ s ∈ Icc (-τ) 0, ‖x s‖ ≤ ε) ∧
        (∀ t : ℝ, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ)) t) ∧
        (∀ n : ℕ, x (2 * Real.pi * (n : ℝ)) 0 = ε) := by
  intro J₀ J₁ τ
  have hchar (z : ℂ) : discreteDelayCharFun J₀ J₁ τ z = z + Complex.exp (-z * (τ : ℂ)) := by
    rw [discreteDelayCharFun_def]; dsimp only; rw [Matrix.det_fin_one]
    simp [J₀, J₁, sub_eq_add_neg]
  refine ⟨fun z hz ↦ ?_, ?_, fun ε hε ↦ ?_⟩
  · rw [hchar] at hz; by_contra hre; push Not at hre
    have hnorm : ‖z‖ < 1 := by
      rw [eq_neg_of_add_eq_zero_left hz, norm_neg, Complex.norm_exp,
        show (-z * (τ : ℂ)).re = -z.re * τ by simp]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hre) (by positivity))
    have hy_lt := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hnorm)
    have hcos_pos : 0 < Real.cos (z.im * τ) := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [τ]; nlinarith [hy_lt.1, Real.pi_pos],
       by dsimp [τ]; nlinarith [hy_lt.2, Real.pi_pos]⟩
    have hre_eq := congrArg Complex.re hz
    rw [Complex.add_re, Complex.exp_re, show (-z * (τ : ℂ)).re = -z.re * τ by simp,
      show (-z * (τ : ℂ)).im = -(z.im * τ) by simp, Real.cos_neg, Complex.zero_re] at hre_eq
    linarith [Real.exp_pos (-z.re * τ), mul_pos (Real.exp_pos (-z.re * τ)) hcos_pos]
  · rw [hchar, show -Complex.I * (τ : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
        dsimp [τ]; push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, add_neg_cancel]
  · intro x; refine ⟨fun s _ ↦ ?_, fun t ↦ ?_, fun n ↦ ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hε.le]; intro _; dsimp [x]; rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (Real.abs_cos_le_one s)
    · refine hasDerivAt_pi.mpr fun i ↦ ((Real.hasDerivAt_cos t).const_mul ε).congr_deriv ?_
      simp [J₀, J₁, x, Matrix.mulVec, dotProduct, Real.cos_sub_pi_div_two, τ]
    · dsimp [x]; rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi, mul_one]

end Witnesses

end ODE
