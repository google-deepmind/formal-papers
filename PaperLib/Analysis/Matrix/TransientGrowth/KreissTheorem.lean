/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The General Continuous-Time Kreiss Matrix Theorem

For finite-dimensional square complex matrices `A : Matrix ι ι ℂ`, this module proves the full
$N \times N$ continuous-time **Kreiss Matrix Theorem**:

- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz`: for every Hurwitz-stable
  matrix `A` and `t ≥ 0`, `‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`.
- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`: extension to arbitrary matrices `A`
  with bounded Kreiss ratio (`BddAbove`).
- `Matrix.sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`: global supremum upper bound
  `sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤ Real.exp 1 * |ι| * A.kreissConst`.
- `Matrix.exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst`: strict transient amplification
  criterion `1 < A.kreissConst → ∃ t > 0, 1 < ‖exp ((t : ℂ) • A)‖`.

## Main declarations

- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz`,
  `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`,
  `Matrix.sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`,
  `Matrix.exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst`.

## References

* Bikashkali Midya, *Topological directed amplification*, arXiv:2206.11879 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped FourierTransform InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_le_of_forall_norm_inner_le (M : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 → ‖v‖ = 1 → ‖⟪u, M.toEuclideanLin v⟫_ℂ‖ ≤ C) :
    ‖M‖ ≤ C := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  change ‖M.toEuclideanLin v‖ ≤ C * ‖v‖
  set w := M.toEuclideanLin v
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [w]
  rcases eq_or_ne w 0 with hw0 | hw0
  · rw [hw0, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v₁ : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
  let u₁ : EuclideanSpace ℂ ι := (‖w‖ : ℂ)⁻¹ • w
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      inv_mul_cancel₀ hw_pos.ne']
  have hin : ⟪u₁, M.toEuclideanLin v₁⟫_ℂ = ((‖w‖ / ‖v‖ : ℝ) : ℂ) := by
    change ⟪(‖w‖ : ℂ)⁻¹ • w, M.toEuclideanLin ((‖v‖ : ℂ)⁻¹ • v)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      show M.toEuclideanLin v = w from rfl, inner_self_eq_norm_sq_to_K]
    apply Complex.ext <;> simp [sq]; field_simp [hw_pos.ne', hv_pos.ne']
  have hbd := h u₁ v₁ hu₁ hv₁
  rw [hin, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw_pos.le hv_pos.le)] at hbd
  exact (div_le_iff₀ hv_pos).mp hbd

private lemma exp_neg_mul_quadratic_bound {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) :
    (σ * s / 2) ^ 2 * Real.exp (-σ * s) ≤ 1 := by
  have h1 : σ * s / 2 ≤ Real.exp (σ * s / 2) := by
    linarith [Real.add_one_le_exp (σ * s / 2)]
  have hsq : (σ * s / 2) ^ 2 ≤ Real.exp (σ * s) := by
    have h2 : (σ * s / 2) ^ 2 ≤ (Real.exp (σ * s / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_natCast_mul, show (2 : ℕ) * (σ * s / 2) = σ * s by push_cast; ring] at h2
  rw [show -σ * s = -(σ * s) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hsq

private lemma tendsto_linear_mul_exp_neg_atTop {σ a b : ℝ} (hσ : 0 < σ) :
    Tendsto (fun s : ℝ ↦ (s * a + b) * Real.exp (-σ * s)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ s : ℝ in atTop,
      ‖(s * a + b) * Real.exp (-σ * s)‖ ≤
        (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hq := exp_neg_mul_quadratic_bound hσ hs_pos.le
    have hexp_le : Real.exp (-σ * s) ≤ 4 / (σ ^ 2 * s ^ 2) := by
      have hpos : 0 < (σ * s / 2) ^ 2 := by positivity
      have h1 := (le_div_iff₀' hpos).mpr hq
      refine h1.trans_eq ?_
      field_simp [hσ.ne', hs_pos.ne']
      norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |s * a + b| * Real.exp (-σ * s)
      _ ≤ (s * |a| + |b|) * Real.exp (-σ * s) := by
          gcongr
          calc |s * a + b| ≤ |s * a| + |b| := abs_add_le _ _
            _ = s * |a| + |b| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ (s * |a| + |b|) * (4 / (σ ^ 2 * s ^ 2)) := by gcongr
      _ = (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2 := by
          field_simp [hσ.ne', hs_pos.ne']
  have hlim : Tendsto (fun s : ℝ ↦ (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
      (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma integrableOn_Ioi_mul_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-σ * s)) (Set.Ioi 0) volume := by
  let H : ℝ → ℝ := fun s ↦ -(s / σ + 1 / σ ^ 2) * Real.exp (-σ * s)
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (s * Real.exp (-σ * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / σ + 1 / σ ^ 2)) (-(1 / σ)) s := by
      have hlin := ((hasDerivAt_id s).div_const σ).add_const (1 / σ ^ 2)
      exact hlin.neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ * x)) (-σ * Real.exp (-σ * s)) s := by
      have hd := (hasDerivAt_id s).const_mul (-σ)
      simpa [mul_comm (-σ)] using hd.exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hσ.ne']
    ring
  have hfi : ∀ b : ℝ, IntegrableOn (fun s : ℝ ↦ s * Real.exp (-σ * s)) (Set.Ioc 0 b) volume :=
    fun b ↦ ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := b))).mono_set Set.Ioc_subset_Icc_self
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / σ ^ 2) 0 hfi tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hcongr : ∫ s in (0 : ℝ)..b, ‖s * Real.exp (-σ * s)‖ =
      ∫ s in (0 : ℝ)..b, s * Real.exp (-σ * s) := by
    rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg hs.1.le (Real.exp_pos _).le)]
  have hftc : ∫ s in (0 : ℝ)..b, s * Real.exp (-σ * s) = H b - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH_deriv s)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 b)
  rw [hcongr, hftc]
  have hHb : H b ≤ 0 := by
    dsimp only [H]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hH0 : H 0 = -(1 / σ ^ 2) := by
    simp [H]
  linarith [hHb, hH0]

private lemma continuous_resolvent_sq_vertical (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun w : ℝ ↦
      ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) •
        (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2)).toEuclideanLin v⟫_ℂ := by
  let path : ℝ → ℂ := fun w ↦ (σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have hpath_cont : Continuous path :=
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)
  have hpath_nz : ∀ w : ℝ, (path w • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := fun w h0 ↦ by
    have hmem : path w ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      exact h0
    have hlt := hspec (path w) hmem
    have hre : (path w).re = σ := by simp [path]
    linarith
  have hR_cont : Continuous fun w : ℝ ↦ (path w • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
    have heq : (fun w : ℝ ↦ (path w • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        fun w : ℝ ↦ ((path w • (1 : Matrix ι ι ℂ) - A).det)⁻¹ •
          (path w • (1 : Matrix ι ι ℂ) - A).adjugate := by
      ext w i j
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hmat_cont : Continuous fun w : ℝ ↦ path w • (1 : Matrix ι ι ℂ) - A :=
      (hpath_cont.smul continuous_const).sub continuous_const
    exact (hmat_cont.matrix_det.inv₀ hpath_nz).smul hmat_cont.matrix_adjugate
  have hRsq_cont : Continuous fun w : ℝ ↦ ((path w • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2 :=
    hR_cont.pow 2
  have hclm : Continuous fun w : ℝ ↦
      (toEuclideanCLM (𝕜 := ℂ) (((path w • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2)) v :=
    ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ)).comp hRsq_cont).clm_apply
      continuous_const
  exact continuous_const.inner hclm

private lemma hasDerivAt_toEuclideanCLM_exp (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))
      (toEuclideanCLM (𝕜 := ℂ) A * toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))) s := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have hfn : (fun x : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))) =
      fun x : ℝ ↦ exp ((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) A) := by
    funext x
    rw [Matrix.toEuclideanCLM_exp, map_smul]
  rw [hfn]
  have hdf := ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (toEuclideanCLM (𝕜 := ℂ) A)
    (s : ℂ)).hasFDerivAt).restrictScalars ℝ
  have hreal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt (x := s)
  have hc := hdf.comp_hasDerivAt s hreal
  refine hc.congr_deriv ?_
  change ContinuousLinearMap.toSpanSingleton ℂ _ 1 = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Matrix.toEuclideanCLM_exp, map_smul]

private lemma hasDerivAt_resolvent_antideriv (A : Matrix ι ι ℂ)
    {z : ℂ} (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A)) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        -((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((x : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))))
      ((s : ℂ) • (Complex.exp (-((s : ℂ) * z)) •
        toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))) s := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) A
  let R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := z • 1 - T
  have hRB : R * B = 1 := by
    have hB_eq : B = toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A) := by
      simp [B, T, map_sub, map_smul, map_one]
    rw [hB_eq, ← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      map_one]
  let E : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    fun x ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))
  have hE_deriv : HasDerivAt E (T * E s) s := hasDerivAt_toEuclideanCLM_exp A s
  have hP_deriv : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) * z)) • E x)
      (Complex.exp (-((s : ℂ) * z)) • (-B * E s)) s := by
    have hc : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) * z)))
        (-z * Complex.exp (-((s : ℂ) * z))) s := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * z)) (-z) s := by
        have hf_eq : (fun x : ℝ ↦ -((x : ℂ) * z)) = fun x : ℝ ↦ (-z) * (x : ℂ) :=
          funext fun x ↦ by ring
        rw [hf_eq]
        exact ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-z)).congr_deriv (mul_one _)
      exact ((Complex.hasDerivAt_exp _).comp s hd1).congr_deriv (by ring)
    refine (hc.smul hE_deriv).congr_deriv ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [B, add_apply, smul_apply, mul_apply_eq_comp, neg_apply, sub_apply,
      one_apply_eq_self]
    rw [neg_sub, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul,
      show -z * Complex.exp (-((s : ℂ) * z)) = -(Complex.exp (-((s : ℂ) * z)) * z) by ring]
  have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) • R + R ^ 2)) (-R) s := by
    have hf_eq : (fun x : ℝ ↦ -((x : ℂ) • R + R ^ 2)) = fun x : ℝ ↦ (x : ℂ) • (-R) - R ^ 2 :=
      funext fun x ↦ by rw [smul_neg, sub_eq_add_neg, neg_add]
    rw [hf_eq]
    have hs := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const (-R)).sub_const (R ^ 2)
    exact hs.congr_deriv (one_smul ℂ (-R))
  refine (hlin.mul hP_deriv).congr_deriv ?_
  have hRB_sq : R ^ 2 * B = R := by rw [pow_two, mul_assoc, hRB, mul_one]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hRBy : R (B (E s x)) = E s x := by
    change (R * B) (E s x) = E s x
    rw [hRB, one_apply_eq_self]
  have hR2By : (R ^ 2) (B (E s x)) = R (E s x) := by
    change (R ^ 2 * B) (E s x) = R (E s x)
    rw [hRB_sq]
  simp only [add_apply, mul_apply_eq_comp, neg_apply, smul_apply, map_neg, map_smul,
    neg_neg, hRBy, hR2By, smul_add, smul_neg]
  rw [smul_comm (Complex.exp _) (s : ℂ) (E s x)]
  abel

private lemma hasDerivAt_resolvent_antideriv_inner (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {z : ℂ} (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A)) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((x : ℂ) * z)) •
            toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ)
      (Complex.exp (-((s : ℂ) * z)) *
        ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) s := by
  let Φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] ℂ :=
    ((innerSL ℂ u).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).restrictScalars ℝ)
  have hΦ (M : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : Φ M = ⟪u, M v⟫_ℂ := rfl
  have h1 := Φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_resolvent_antideriv A hunit s)
  have h1' : HasDerivAt (fun x : ℝ ↦ Φ
      (-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-((x : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))))
      (Φ ((s : ℂ) • (Complex.exp (-((s : ℂ) * z)) •
        toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))))) s := h1
  simp_rw [hΦ] at h1'
  refine h1'.congr_deriv ?_
  rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right, toEuclideanCLM_apply]
  ring

private lemma tendsto_resolvent_antideriv (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    Tendsto (fun s : ℝ ↦
        ⟪u, ((-((s : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((s : ℂ) * z)) •
            toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))) v)⟫_ℂ)
      atTop (𝓝 0) := by
  let R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let Φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] ℂ :=
    ((innerSL ℂ u).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).restrictScalars ℝ)
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  have hlim : Tendsto (fun s : ℝ ↦
      (s * (‖Φ‖ * ‖R‖ * M₀) + ‖Φ‖ * ‖R ^ 2‖ * M₀) * Real.exp (-z.re * s)) atTop (𝓝 0) :=
    tendsto_linear_mul_exp_neg_atTop hzre
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  let G := -((s : ℂ) • R + R ^ 2) *
    (Complex.exp (-((s : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))
  calc ‖⟪u, G v⟫_ℂ‖
    _ = ‖Φ G‖ := rfl
    _ ≤ ‖Φ‖ * ‖G‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * (‖-((s : ℂ) • R + R ^ 2)‖ *
        ‖Complex.exp (-((s : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Φ‖ * ((s * ‖R‖ + ‖R ^ 2‖) * (Real.exp (-z.re * s) * M₀)) := by
        gcongr
        · rw [norm_neg]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
        · rw [norm_smul, Complex.norm_exp,
            show (-((s : ℂ) * z)).re = -z.re * s by simp [mul_comm]]
          gcongr
          rw [l2_opNorm_toEuclideanCLM]
          exact hM₀ s hs
    _ = (s * (‖Φ‖ * ‖R‖ * M₀) + ‖Φ‖ * ‖R ^ 2‖ * M₀) * Real.exp (-z.re * s) := by ring

private lemma integrableOn_resolvent_laplace (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * z)) *
        ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) (Set.Ioi 0) volume := by
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  let C : ℝ := ‖u‖ * M₀ * ‖v‖
  have hdom : IntegrableOn (fun s : ℝ ↦ C * (s * Real.exp (-z.re * s))) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_mul_exp_neg hzre).const_mul C
  have hE_cont : Continuous fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_toEuclideanCLM_exp A s).continuousAt
  refine hdom.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun s : ℝ ↦ Complex.exp (-((s : ℂ) * z)) :=
      Complex.continuous_exp.comp (continuous_neg.comp
        (Complex.continuous_ofReal.mul continuous_const))
    have h2 : Continuous fun s : ℝ ↦ (exp ((s : ℂ) • A)).toEuclideanLin v := by
      simpa only [toEuclideanCLM_apply] using hE_cont.clm_apply continuous_const
    exact h1.mul (Complex.continuous_ofReal.mul (continuous_const.inner h2))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (-((s : ℂ) * z)).re = -z.re * s by simp [mul_comm], Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    have hin_le : ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤ C := by
      calc ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
        _ ≤ ‖u‖ * ‖(exp ((s : ℂ) • A)).toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖exp ((s : ℂ) • A)‖ * ‖v‖) := by
            gcongr
            simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
              (toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))).le_opNorm v
        _ ≤ ‖u‖ * (M₀ * ‖v‖) := by gcongr; exact hM₀ s hs.le
        _ = C := by ring
    calc Real.exp (-z.re * s) * (s * ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖)
      _ ≤ Real.exp (-z.re * s) * (s * C) := by gcongr
      _ = C * (s * Real.exp (-z.re * s)) := by ring

private lemma laplace_resolvent_sq_eq (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) =
      ⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := by
  have hz_not : z ∉ spectrum ℂ A := fun hmem ↦ by linarith [hspec z hmem]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦
          ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
            (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
            (Complex.exp (-((x : ℂ) * z)) •
              toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ)
        (Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) s :=
    fun s _ ↦ hasDerivAt_resolvent_antideriv_inner A u v hunit s
  have hcont : ContinuousWithinAt (fun x : ℝ ↦
      ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-((x : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ) (Set.Ici 0) 0 :=
    (hasDerivAt_resolvent_antideriv_inner A u v hunit 0).continuousAt.continuousWithinAt
  have htend := tendsto_resolvent_antideriv A u v hM₀ hzre
  have hint := integrableOn_resolvent_laplace A u v hM₀ hzre
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hg0 :
      ⟪u, ((-(((0 : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-(((0 : ℝ) : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp (((0 : ℝ) : ℂ) • A)))) v)⟫_ℂ =
      -⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := by
    have h0a : (((0 : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) = 0 := by
      rw [Complex.ofReal_zero, zero_smul]
    have h0b : (((0 : ℝ) : ℂ) • A) = 0 := by
      rw [Complex.ofReal_zero, zero_smul]
    rw [h0a, h0b, zero_add, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, exp_zero,
      map_one, one_smul, mul_one, neg_apply, inner_neg_right, ← map_pow, toEuclideanCLM_apply]
  rw [hftc, hg0, zero_sub, neg_neg]

section SpijkerAux

open scoped Polynomial

private lemma kreissConst_sub_ofReal_smul_one_le_local (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ μ ∈ spectrum ℂ (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)), μ.re < 0) ∧
      (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).kreissConst ≤ A.kreissConst := by
  have hspec_res := (forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
    fun ε hε ↦ by rw [kreissConst_def]; exact le_csSup hbdd ⟨ε, hε, rfl⟩
  let Aδ : Matrix ι ι ℂ := A - (δ : ℂ) • (1 : Matrix ι ι ℂ)
  have hspec_δ : ∀ μ ∈ spectrum ℂ Aδ, μ.re < 0 := fun μ hμ ↦ by
    have hmem : μ + (δ : ℂ) ∈ spectrum ℂ A := by
      have heq : (μ + (δ : ℂ)) • (1 : Matrix ι ι ℂ) - A = μ • 1 - Aδ := by
        simp only [Aδ]; rw [add_smul]; abel
      rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
    have hre := hspec_res.1 (μ + (δ : ℂ)) hmem
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  refine ⟨hspec_δ, ?_⟩
  rw [kreissConst_def]
  refine csSup_le ⟨Aδ.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  refine (forall_pseudospectralAbscissa_div_le_iff Aδ A.kreissConst_nonneg).mpr
    ⟨fun μ hμ ↦ (hspec_δ μ hμ).le, fun z hzre ↦ ?_⟩ ε hε
  have hzeq : z • (1 : Matrix ι ι ℂ) - Aδ = (z + (δ : ℂ)) • (1 : Matrix ι ι ℂ) - A := by
    simp only [Aδ]; rw [add_smul]; abel
  have hzδ_re : 0 < (z + (δ : ℂ)).re := by simp; linarith
  have hres := hspec_res.2 (z + (δ : ℂ)) hzδ_re
  rw [hzeq]
  calc z.re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖
    _ ≤ (z + (δ : ℂ)).re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (by simp; linarith) (norm_nonneg _)
    _ ≤ A.kreissConst := hres

private lemma integral_zero_two_pi_abs_cos_sub (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - θ)| = 4 := by
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - θ)| =
      ∫ u in (α - 2 * Real.pi)..α, |Real.cos u| := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ |Real.cos u|) α (a := 0) (b := 2 * Real.pi)
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) Real.pi := fun u ↦ by
    simp only [Real.cos_add_pi, abs_neg]
  have hper2 : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) (2 * Real.pi) := fun u ↦ by
    simp only [Real.cos_add_two_pi]
  have h1 : ∫ u in (α - 2 * Real.pi)..α, |Real.cos u| =
      ∫ u in (-(Real.pi / 2))..(3 * Real.pi / 2), |Real.cos u| := by
    have hp := hper2.intervalIntegral_add_eq (α - 2 * Real.pi) (-(Real.pi / 2))
    rw [sub_add_cancel, show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] at hp
    exact hp
  have hhalf : ∫ u in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos u| = 2 := by
    have heq : Set.EqOn (fun u : ℝ ↦ |Real.cos u|) Real.cos
        (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hu)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    norm_num
  have hsecond : ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos u| = 2 := by
    have hp := hper.intervalIntegral_add_eq (Real.pi / 2) (-(Real.pi / 2))
    rw [show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring,
      show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hp
    exact hp.trans hhalf
  have hc : Continuous (fun u : ℝ ↦ |Real.cos u|) := Real.continuous_cos.abs
  rw [hsub, h1, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hhalf, hsecond]
  norm_num

private lemma crofton_complex_norm (w : ℂ) :
    4 * ‖w‖ = ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Complex.exp (-Complex.I * θ) * w).re| := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let α : ℝ := Complex.arg w
    have hw_eq : w = (‖w‖ : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) := by
      have hnorm := Complex.norm_mul_exp_arg_mul_I w
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hnorm
      exact hnorm.symm
    have hre : ∀ θ : ℝ, (Complex.exp (-Complex.I * θ) * w).re = ‖w‖ * Real.cos (α - θ) := by
      intro θ
      have hexp : Complex.exp (-Complex.I * θ) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      conv_lhs => rw [hw_eq, hexp]
      simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, zero_add]
      nlinarith [Real.cos_sub α θ]
    simp_rw [hre, abs_mul, abs_of_nonneg hwpos.le, intervalIntegral.integral_const_mul,
      integral_zero_two_pi_abs_cos_sub α, mul_comm ‖w‖ 4]

private lemma adjugate_poly_natDegree_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hk : 0 < Fintype.card κ) (A : Matrix κ κ ℂ) (i j : κ) :
    ((Matrix.scalar κ Polynomial.X - A.map Polynomial.C).adjugate i j).natDegree <
      Fintype.card κ := by
  let B : Matrix κ κ ℂ[X] := Matrix.scalar κ Polynomial.X - A.map Polynomial.C
  change (B.adjugate i j).natDegree < Fintype.card κ
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Fintype.card κ - 1)
    fun σ _ ↦ ?_).trans_lt (by omega)
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  have hsplit : (∏ k : κ, (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k) =
      ((Pi.single i (1 : ℂ[X]) : κ → ℂ[X]) (σ.symm j)) *
        ∏ k ∈ Finset.univ.erase (σ.symm j),
          (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm j)),
      σ.apply_symm_apply, Matrix.updateRow_self]
  rw [hsplit]
  have hsingle : ((Pi.single i (1 : ℂ[X]) : κ → ℂ[X]) (σ.symm j)).natDegree = 0 := by
    by_cases h : i = σ.symm j <;> simp [h]
  have hprod_le : (∏ k ∈ Finset.univ.erase (σ.symm j),
      (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k).natDegree ≤ Fintype.card κ - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Finset.univ.erase (σ.symm j),
          ((B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k).natDegree
      _ ≤ ∑ _k ∈ Finset.univ.erase (σ.symm j), (1 : ℕ) := by
          refine Finset.sum_le_sum fun k hk' ↦ ?_
          have hkj : k ≠ σ.symm j := (Finset.mem_erase.mp hk').1
          have hsk : σ k ≠ j := fun h ↦ hkj (by rw [← h, σ.symm_apply_apply])
          rw [Matrix.updateRow_ne hsk]
          simp only [B, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            Matrix.map_apply]
          exact (Polynomial.natDegree_sub_le _ _).trans (by split_ifs <;> simp)
      _ = Fintype.card κ - 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hm := (Polynomial.natDegree_mul_le).trans (add_le_add hsingle.le hprod_le)
  omega

private lemma exists_poly_rat_of_resolvent (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ∃ P : ℂ[X], (Fintype.card ι = 0 → P = 0) ∧
      (0 < Fintype.card ι → P.natDegree < Fintype.card ι) ∧
      ∀ z : ℂ, A.charpoly.eval z ≠ 0 →
        ⟪u, ((z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ =
          P.eval z / A.charpoly.eval z := by
  let B : Matrix ι ι ℂ[X] := Matrix.scalar ι Polynomial.X - A.map Polynomial.C
  let P : ℂ[X] := ∑ i : ι, ∑ j : ι,
    Polynomial.C (starRingEnd ℂ (u.ofLp i) * v.ofLp j) * B.adjugate i j
  refine ⟨P, fun h0 ↦ by have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp [P], ?_, ?_⟩
  · intro hpos
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Fintype.card ι - 1)
      fun i _ ↦ ?_).trans_lt (by omega)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact Nat.le_pred_of_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt (adjugate_poly_natDegree_lt hpos A i j))
  · intro z _
    have hdet : (z • (1 : Matrix ι ι ℂ) - A).det = A.charpoly.eval z := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    have hB_map : B.map (Polynomial.evalRingHom z) = z • (1 : Matrix ι ι ℂ) - A := by
      ext i j; by_cases hij : i = j <;> simp [B, hij]
    have hadj_map : (B.adjugate).map (Polynomial.evalRingHom z) =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [← hB_map]; exact RingHom.map_adjugate (Polynomial.evalRingHom z) B
    have hinv_entry : ∀ i j : ι,
        ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) i j =
          (B.adjugate i j).eval z / A.charpoly.eval z := fun i j ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        hdet, div_eq_inv_mul, ← hadj_map]; rfl
    have hinner : ⟪u, ((z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ =
        ∑ i : ι, ∑ j : ι, (starRingEnd ℂ (u.ofLp i) * v.ofLp j) *
          ((z • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) := by
      simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
        RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hP_eval : P.eval z =
        ∑ i : ι, ∑ j : ι,
          (starRingEnd ℂ (u.ofLp i) * v.ofLp j) * (B.adjugate i j).eval z := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom z, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RingHom.map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hinner, hP_eval, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hinv_entry, mul_div_assoc']

private noncomputable def realPartPoly (f : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.C ((f.coeff k).re) * Polynomial.X ^ k

private lemma realPartPoly_natDegree_le (f : ℂ[X]) :
    (realPartPoly f).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk

private lemma realPartPoly_coeff (f : ℂ[X]) (k : ℕ) :
    (realPartPoly f).coeff k = (f.coeff k).re := by
  rw [realPartPoly, ← Polynomial.lcoeff_apply k, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k
      (fun b _ hbk ↦ by split_ifs with h <;> [exact absurd h.symm hbk; rfl])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    simp
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]
    · intro b hb
      have hbk : b ≠ k := by rw [Finset.mem_range] at hb; omega
      split_ifs with h
      · exact absurd h.symm hbk
      · rfl

private lemma realPartPoly_eval (f : ℂ[X]) (y : ℝ) :
    (realPartPoly f).eval y = (f.eval (y : ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (realPartPoly_natDegree_le f)),
    Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realPartPoly_coeff, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private lemma eval_map_conj_real (q : ℂ[X]) (y : ℝ) :
    (q.map (starRingEnd ℂ)).eval (y : ℂ) = starRingEnd ℂ (q.eval (y : ℂ)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [map_mul, map_pow, Complex.conj_ofReal]

private lemma intervalIntegral_abs_deriv_rat_le_of_fin_roots {n : ℕ} (hn : 0 < n)
    (N D : ℝ[X]) (hN_deg : N.natDegree < 2 * n) (hD_deg : D.natDegree = 2 * n)
    (hD_pos : ∀ y : ℝ, 0 < D.eval y) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ y : ℝ, |N.eval y / D.eval y| ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (-R)..R, |deriv (fun t : ℝ ↦ N.eval t / D.eval t) y| ≤ 4 * (n : ℝ) * M := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp only [neg_zero, intervalIntegral.integral_same]; positivity
  let φ : ℝ → ℝ := fun y ↦ N.eval y / D.eval y
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ
      ((N.derivative.eval y * D.eval y - N.eval y * D.derivative.eval y) / D.eval y ^ 2) y :=
    fun y ↦ (N.hasDerivAt y).div (D.hasDerivAt y) (hD_pos y).ne'
  have hφ_cont : Continuous φ := N.continuous.div D.continuous fun y ↦ (hD_pos y).ne'
  let W : ℝ[X] := N.derivative * D - N * D.derivative
  have hderiv_eq : ∀ y : ℝ, deriv φ y = W.eval y / D.eval y ^ 2 := fun y ↦ by
    rw [(hφ_deriv y).deriv]; simp [W]
  have hcont_d : Continuous (deriv φ) := by
    rw [show deriv φ = fun y ↦ W.eval y / D.eval y ^ 2 from funext hderiv_eq]
    exact W.continuous.div (D.continuous.pow 2) fun y ↦ pow_ne_zero 2 (hD_pos y).ne'
  by_cases hW0 : W = 0
  · have hzero : ∫ y in (-R)..R, |deriv φ y| = 0 :=
      intervalIntegral.integral_zero_ae (.of_forall fun y _ ↦ by simp [hderiv_eq, hW0])
    rw [hzero]; positivity
  let S : Finset ℝ := (W.roots.toFinset.filter (fun y ↦ y ∈ Set.Ioo (-R) R)) ∪ {-R, R}
  let t : List ℝ := S.sort (· ≤ ·)
  have ht_mem : ∀ x, x ∈ t ↔ x ∈ S := fun x ↦ Finset.mem_sort _
  have ht_sorted : t.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij)
        (fun h ↦ absurd ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.mp h) hij.ne)
  have ht_le_get : ∀ i j (hi : i < t.length) (hj : j < t.length), i ≤ j → t[i] ≤ t[j] :=
    fun i j hi hj hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ le_of_eq (by subst h; rfl))
      (fun h ↦ (List.pairwise_iff_getElem.mp ht_sorted i j hi hj h).le)
  have h_mR : -R ∈ t := (ht_mem _).mpr (Finset.mem_union_right _ (by simp))
  have h_pR : R ∈ t := (ht_mem _).mpr (Finset.mem_union_right _ (by simp))
  have ht_len : 2 ≤ t.length := by
    by_contra! hlt
    have h1 : t.length = 1 := by
      have : t ≠ [] := fun h ↦ by rw [h] at h_pR; simp at h_pR
      have := List.length_pos_of_ne_nil this; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx, List.mem_singleton] at h_mR h_pR; linarith
  let k : ℕ := t.length - 1
  have ht_head : t[0]'(by omega) = -R := by
    have hle : -R ≤ t[0]'(by omega) := by
      have hm := (ht_mem _).mp (List.getElem_mem (by omega : 0 < t.length))
      simp only [S, Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ⟨_, hI⟩ | h | h
      · exact hI.1.le
      · linarith
      · linarith
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp h_mR
    linarith [ht_le_get 0 j (by omega) hj (Nat.zero_le j)]
  have ht_last : t[k]'(by omega) = R := by
    have hle : t[k]'(by omega) ≤ R := by
      have hm := (ht_mem _).mp (List.getElem_mem (by omega : k < t.length))
      simp only [S, Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ⟨_, hI⟩ | h | h
      · exact hI.2.le
      · linarith
      · linarith
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp h_pR
    linarith [ht_le_get j k hj (by omega) (by omega)]
  let pts : Fin (k + 1) → ℝ := fun j ↦ t[j.val]'(by omega)
  have hpts_lt : ∀ j : Fin k, pts j.castSucc < pts j.succ := fun j ↦
    List.pairwise_iff_getElem.mp ht_sorted j.val (j.val + 1)
      (by omega) (by omega) (Nat.lt_succ_self _)
  have hW_nz : ∀ j : Fin k, ∀ y ∈ Set.Ioo (pts j.castSucc) (pts j.succ), W.eval y ≠ 0 := by
    intro j y hy hWy
    have hyR : y ∈ Set.Ioo (-R) R :=
      ⟨(ht_head ▸ ht_le_get 0 j.val (by omega) (by omega) (Nat.zero_le _)).trans_lt hy.1,
        hy.2.trans_le (ht_last ▸ ht_le_get (j.val + 1) k (by omega) (by omega) (by omega))⟩
    have hyS : y ∈ S := Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW0).mpr hWy), hyR⟩)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((ht_mem y).mpr hyS)
    have h1 : j.val < m := lt_of_not_ge fun h ↦
      (hy.1.trans_le (ht_le_get m j.val hm (by omega) h)).false
    have h2 : m < j.val + 1 := lt_of_not_ge fun h ↦
      (hy.2.trans_le (ht_le_get (j.val + 1) m (by omega) hm h)).false
    omega
  have hpiece : ∀ j : Fin k, ∫ y in (pts j.castSucc)..(pts j.succ), |deriv φ y| =
      |φ (pts j.succ) - φ (pts j.castSucc)| := fun j ↦ by
    let a := pts j.castSucc; let b := pts j.succ
    have hab : a < b := hpts_lt j
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hno_flip : ∀ x₁ ∈ Set.Ioo a b, ∀ x₂ ∈ Set.Ioo a b,
        W.eval x₁ < 0 → 0 < W.eval x₂ → False := fun x₁ hx₁ x₂ hx₂ h1 h2 ↦ by
      rcases le_total x₁ x₂ with hle | hle
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hle W.continuous.continuousOn ⟨h1, h2⟩
        exact hW_nz j c ⟨hx₁.1.trans_le hc.1.le, hc.2.le.trans_lt hx₂.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hle W.continuous.continuousOn ⟨h1, h2⟩
        exact hW_nz j c ⟨hx₂.1.trans_le hc.1.le, hc.2.le.trans_lt hx₁.2⟩ hc0
    have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y ∈ Set.Ioo a b, |deriv φ y| = s * deriv φ y := by
      rcases lt_or_gt_of_ne (hW_nz j mid hmid) with hneg | hpos
      · refine ⟨-1, Or.inr rfl, fun y hy ↦ ?_⟩
        have hWy : W.eval y < 0 :=
          lt_of_le_of_ne (not_lt.mp fun h ↦ hno_flip mid hmid y hy hneg h) (hW_nz j y hy)
        have hdn : deriv φ y < 0 := by
          rw [hderiv_eq]; exact div_neg_of_neg_of_pos hWy (pow_pos (hD_pos y) 2)
        rw [neg_one_mul, abs_of_neg hdn]
      · refine ⟨1, Or.inl rfl, fun y hy ↦ ?_⟩
        have hWy : 0 < W.eval y :=
          lt_of_le_of_ne (not_lt.mp fun h ↦ hno_flip y hy mid hmid h hpos) (hW_nz j y hy).symm
        have hdp : 0 < deriv φ y := by
          rw [hderiv_eq]; exact div_pos hWy (pow_pos (hD_pos y) 2)
        rw [one_mul, abs_of_pos hdp]
    obtain ⟨s, hs, hse⟩ := hsign
    have hne_b : ∀ᵐ y : ℝ ∂volume, y ≠ b :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → |deriv φ y| = s * deriv φ y := by
      filter_upwards [hne_b] with y hyb hy
      rw [Set.uIoc_of_le hab.le] at hy
      exact hse y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩
    have hint_eq : ∫ y in a..b, |deriv φ y| = s * (φ b - φ a) := by
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hφ_deriv y).congr_deriv (hφ_deriv y).deriv.symm)
          (hcont_d.intervalIntegrable a b)]
    have hint_nn : 0 ≤ s * (φ b - φ a) := hint_eq ▸
      intervalIntegral.integral_nonneg hab.le fun y _ ↦ abs_nonneg _
    rw [hint_eq, ← abs_of_nonneg hint_nn, abs_mul,
      show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
  let pts' : ℕ → ℝ := fun j ↦ if hj : j < t.length then t[j] else R
  have hsum_val : ∫ y in (-R)..R, |deriv φ y| =
      ∑ j : Fin k, |φ (pts j.succ) - φ (pts j.castSucc)| := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals
      (a := pts') (n := k) (f := fun y ↦ |deriv φ y|)
      (fun _ _ ↦ hcont_d.abs.intervalIntegrable (μ := volume) _ _)
    rw [show pts' 0 = -R by simp [pts', show 0 < t.length by omega, ht_head],
      show pts' k = R by simp [pts', show k < t.length by omega, ht_last]] at hsplit
    rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show pts' j.val = pts j.castSucc from dite_eq_left (by omega),
      show pts' (j.val + 1) = pts j.succ from dite_eq_left (by omega)]
    exact hpiece j
  rw [hsum_val]
  let lo : Fin k → ℝ := fun j ↦ min (φ (pts j.castSucc)) (φ (pts j.succ))
  let hi : Fin k → ℝ := fun j ↦ max (φ (pts j.castSucc)) (φ (pts j.succ))
  have hind_eq : ∀ j : Fin k, |φ (pts j.succ) - φ (pts j.castSucc)| =
      ∫ c in (-M)..M, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c := fun j ↦ by
    have habs : |φ (pts j.succ) - φ (pts j.castSucc)| = hi j - lo j := by
      rcases le_total (φ (pts j.castSucc)) (φ (pts j.succ)) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; simp [hi, lo, hle]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; simp [hi, lo, hle]
    have hsupp : Set.Ioo (lo j) (hi j) ⊆ Set.Ioc (-M) M := fun c hc ↦
      ⟨(le_min (abs_le.mp (hbound _)).1 (abs_le.mp (hbound _)).1).trans_lt hc.1,
        hc.2.le.trans (max_le (abs_le.mp (hbound _)).2 (abs_le.mp (hbound _)).2)⟩
    rw [habs, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.Measure.real_def, Set.inter_eq_right.mpr hsupp,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
  simp_rw [hind_eq]
  have hint_ind : ∀ j : Fin k,
      IntervalIntegrable (Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)))
        volume (-M) M := fun j ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint_ind j]
  have hae_count :
      (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) ≤ᵐ[
        volume.restrict (Set.Icc (-M) M)] fun _ ↦ 2 * (n : ℝ) := by
    refine ae_restrict_of_ae ?_
    have h0_ae : ∀ᵐ c : ℝ ∂volume, c ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    filter_upwards [h0_ae] with c hc0
    have hsubset : ∀ j : Fin k, c ∈ Set.Ioo (lo j) (hi j) →
        ∃ y ∈ Set.Ioo (pts j.castSucc) (pts j.succ), (N - Polynomial.C c * D).eval y = 0 := by
      intro j hc
      have hroot : ∃ y ∈ Set.Ioo (pts j.castSucc) (pts j.succ), φ y = c := by
        rcases le_total (φ (pts j.castSucc)) (φ (pts j.succ)) with hle | hle
        · rw [show lo j = φ (pts j.castSucc) from min_eq_left hle,
            show hi j = φ (pts j.succ) from max_eq_right hle] at hc
          exact intermediate_value_Ioo (hpts_lt j).le hφ_cont.continuousOn hc
        · rw [show lo j = φ (pts j.succ) from min_eq_right hle,
            show hi j = φ (pts j.castSucc) from max_eq_left hle] at hc
          exact intermediate_value_Ioo' (hpts_lt j).le hφ_cont.continuousOn hc
      obtain ⟨y, hyI, hyc⟩ := hroot
      refine ⟨y, hyI, ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      exact sub_eq_zero.mpr ((div_eq_iff (hD_pos y).ne').mp hyc)
    let Jc : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ c ∈ Set.Ioo (lo j) (hi j))
    have hsum_Jc : (∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) =
        (Jc.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : c ∈ Set.Ioo (lo j) (hi j) <;> simp [hj]
    rw [hsum_Jc]
    have hpoly_ne : N - Polynomial.C c * D ≠ 0 := by
      intro h0
      have heval := congrArg (fun p : ℝ[X] ↦ p.coeff (2 * n)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hN_deg, zero_sub, neg_eq_zero,
        mul_eq_zero] at heval
      rcases heval with rfl | hDc
      · exact hc0 rfl
      · have hD_ne : D ≠ 0 := fun h ↦ by simp [h] at hD_deg; omega
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
        rw [Polynomial.leadingCoeff, hD_deg] at hlead; exact hlead hDc
    have hpoly_deg : (N - Polynomial.C c * D).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hN_deg.le ((Polynomial.natDegree_C_mul_le _ _).trans hD_deg.le))
    choose witness hwitness using fun j (hj : j ∈ Jc) ↦
      hsubset j (Finset.mem_filter.mp hj).2
    have hcard_le : Jc.card ≤ (N - Polynomial.C c * D).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j ∈ Jc then witness j hj else 0) ?_ ?_
      · intro j hj
        have hj' : j ∈ Jc := hj
        simp only [hj', ↓reduceDIte, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hpoly_ne]
        exact (hwitness j hj').2
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe] at hj₁ hj₂
        simp only [hj₁, hj₂, ↓reduceDIte] at heq
        have h1 := (hwitness j₁ hj₁).1; have h2 := (hwitness j₂ hj₂).1
        rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
        · have hle := ht_le_get (j₁.val + 1) j₂.val (by omega) (by omega) (by omega)
          exact False.elim (((h1.2.trans_le hle).trans h2.1).ne heq)
        · exact Fin.ext heqj
        · have hle := ht_le_get (j₂.val + 1) j₁.val (by omega) (by omega) (by omega)
          exact False.elim (((h2.2.trans_le hle).trans h1.1).ne heq.symm)
    exact_mod_cast (hcard_le.trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hpoly_deg)))
  have hint_sum : IntervalIntegrable
      (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c)
      volume (-M) M := by
    rw [show (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) =
        ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) from
      funext fun c ↦ (Finset.sum_apply c Finset.univ _).symm]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ind j
  have hint_mono := intervalIntegral.integral_mono_ae_restrict (by linarith)
    hint_sum intervalIntegrable_const hae_count
  exact hint_mono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

private lemma spijker_rational_integral_le {n : ℕ} (hn : 0 < n) (p q : ℂ[X])
    (hp : p.natDegree < n) (hq : q.natDegree = n) (hq_nz : ∀ y : ℝ, q.eval (y : ℂ) ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ y : ℝ, ‖p.eval (y : ℂ) / q.eval (y : ℂ)‖ ≤ M)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (-R)..R,
        ‖(p.derivative.eval (y : ℂ) * q.eval (y : ℂ) -
            p.eval (y : ℂ) * q.derivative.eval (y : ℂ)) / (q.eval (y : ℂ)) ^ 2‖ ≤
      2 * Real.pi * (n : ℝ) * M := by
  let D_C : ℂ[X] := q * q.map (starRingEnd ℂ)
  let D : ℝ[X] := realPartPoly D_C
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hq; omega
  have hqc_ne : q.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hq_ne
  have hqc_deg : (q.map (starRingEnd ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hq]
  have hD_C_deg : D_C.natDegree = 2 * n := by
    rw [Polynomial.natDegree_mul hq_ne hqc_ne, hq, hqc_deg, two_mul]
  have hD_C_lead : D_C.leadingCoeff = ((‖q.leadingCoeff‖ ^ 2 : ℝ) : ℂ) := by
    have hqc_lead : (q.map (starRingEnd ℂ)).leadingCoeff = starRingEnd ℂ q.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective q
    have hprod_nz : q.leadingCoeff * (q.map (starRingEnd ℂ)).leadingCoeff ≠ 0 := by
      rw [hqc_lead, Complex.mul_conj', ← Complex.ofReal_pow]
      have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_lead)
    rw [Polynomial.leadingCoeff_mul' hprod_nz, hqc_lead, Complex.mul_conj', ← Complex.ofReal_pow]
  have hD_deg : D.natDegree = 2 * n := by
    refine le_antisymm ((realPartPoly_natDegree_le D_C).trans hD_C_deg.le) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [realPartPoly_coeff, ← hD_C_deg, ← Polynomial.leadingCoeff, hD_C_lead, Complex.ofReal_re]
    have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    positivity
  have hD_eval : ∀ y : ℝ, D.eval y = ‖q.eval (y : ℂ)‖ ^ 2 := fun y ↦ by
    rw [realPartPoly_eval, show D_C.eval (y : ℂ) = ((‖q.eval (y : ℂ)‖ ^ 2 : ℝ) : ℂ) by
      simp only [D_C, Polynomial.eval_mul, eval_map_conj_real]
      rw [Complex.mul_conj', ← Complex.ofReal_pow], Complex.ofReal_re]
  have hD_pos : ∀ y : ℝ, 0 < D.eval y := fun y ↦ by
    rw [hD_eval]; have hnz := hq_nz y; positivity
  let g' : ℝ → ℂ := fun y ↦
    (p.derivative.eval (y : ℂ) * q.eval (y : ℂ) -
      p.eval (y : ℂ) * q.derivative.eval (y : ℂ)) / (q.eval (y : ℂ)) ^ 2
  have hg'_cont : Continuous g' := by
    refine Continuous.div ?_ ((q.continuous.comp Complex.continuous_ofReal).pow 2)
      fun y ↦ pow_ne_zero 2 (hq_nz y)
    exact ((p.derivative.continuous.comp Complex.continuous_ofReal).mul
      (q.continuous.comp Complex.continuous_ofReal)).sub
      ((p.continuous.comp Complex.continuous_ofReal).mul
        (q.derivative.continuous.comp Complex.continuous_ofReal))
  have hcont_uncurry : Continuous fun p : ℝ × ℝ ↦
      |(Complex.exp (-Complex.I * p.1) * g' p.2).re| := by
    have hc1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.1 : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))
    exact (Complex.continuous_re.comp (hc1.mul (hg'_cont.comp continuous_snd))).abs
  have hcrofton : ∫ y in (-R)..R, ‖g' y‖ =
      4⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| := by
    have h4 : 4 * ∫ y in (-R)..R, ‖g' y‖ =
        ∫ y in (-R)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |(Complex.exp (-Complex.I * θ) * g' y).re| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ crofton_complex_norm (g' y)
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦
        |(Complex.exp (-Complex.I * p.2) * g' p.1).re|)
        (Set.uIcc (-R) R ×ˢ Set.uIcc 0 (2 * Real.pi)) volume :=
      (hcont_uncurry.comp continuous_swap).continuousOn.integrableOn_compact
        (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)
    have hswap : ∫ y in (-R)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |(Complex.exp (-Complex.I * θ) * g' y).re| =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in (-R)..R,
          |(Complex.exp (-Complex.I * θ) * g' y).re| :=
      MeasureTheory.intervalIntegral_intervalIntegral_swap
        (hint_on.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    linarith [h4, hswap]
  have hθ_bound : ∀ θ : ℝ,
      ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| ≤ 4 * (n : ℝ) * M := by
    intro θ
    let pθ : ℂ[X] := Polynomial.C (Complex.exp (-Complex.I * θ)) * p
    let N_C : ℂ[X] := pθ * q.map (starRingEnd ℂ)
    let Nθ : ℝ[X] := realPartPoly N_C
    have hN_deg : Nθ.natDegree < 2 * n := by
      refine (realPartPoly_natDegree_le N_C).trans_lt ?_
      by_cases hp0 : pθ = 0
      · simp [N_C, hp0]; omega
      · have hpθ_deg : pθ.natDegree < n := (Polynomial.natDegree_C_mul_le _ _).trans_lt hp
        rw [Polynomial.natDegree_mul hp0 hqc_ne, hqc_deg]; omega
    have hN_eq : ∀ y : ℝ, Nθ.eval y / D.eval y =
        (Complex.exp (-Complex.I * θ) * (p.eval (y : ℂ) / q.eval (y : ℂ))).re := fun y ↦ by
      rw [realPartPoly_eval, hD_eval, show N_C.eval (y : ℂ) =
        Complex.exp (-Complex.I * θ) * p.eval (y : ℂ) * starRingEnd ℂ (q.eval (y : ℂ)) by
          simp [N_C, pθ, eval_map_conj_real], ← Complex.div_ofReal_re]
      congr 1
      have hqnorm : ((‖q.eval (y : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          q.eval (y : ℂ) * starRingEnd ℂ (q.eval (y : ℂ)) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hqnorm]
      have hnz := hq_nz y
      have hcnz : starRingEnd ℂ (q.eval (y : ℂ)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hnz
      field_simp [hnz, hcnz]
    have hN_bound : ∀ y : ℝ, |Nθ.eval y / D.eval y| ≤ M := fun y ↦ by
      rw [hN_eq]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hbound y
    have hderiv_match : ∀ y : ℝ,
        deriv (fun t : ℝ ↦ Nθ.eval t / D.eval t) y =
          (Complex.exp (-Complex.I * θ) * g' y).re := fun y ↦ by
      rw [show (fun t : ℝ ↦ Nθ.eval t / D.eval t) =
        fun t : ℝ ↦ (Complex.exp (-Complex.I * θ) * (p.eval (t : ℂ) / q.eval (t : ℂ))).re from
          funext hN_eq]
      have hd_p : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ)) (p.derivative.eval (y : ℂ)) y := by
        simpa using (p.hasDerivAt (y : ℂ)).comp_ofReal
      have hd_q : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) (q.derivative.eval (y : ℂ)) y := by
        simpa using (q.hasDerivAt (y : ℂ)).comp_ofReal
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
        ((hd_p.div hd_q (hq_nz y)).const_mul _)).deriv
    simpa only [hderiv_match] using
      intervalIntegral_abs_deriv_rat_le_of_fin_roots hn Nθ D hN_deg hD_deg hD_pos M hM hN_bound hR
  rw [hcrofton]
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), (4 * (n : ℝ) * M) :=
    intervalIntegral.integral_mono (by linarith [Real.pi_pos])
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_uncurry _ _).intervalIntegrable _ _)
      intervalIntegrable_const hθ_bound
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  calc 4⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re|
    _ ≤ 4⁻¹ * (2 * Real.pi * (4 * (n : ℝ) * M)) := by gcongr
    _ = 2 * Real.pi * (n : ℝ) * M := by ring

private lemma hasDerivAt_resolvent_inner (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ ⟪u, ((w • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ)
      (-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) z := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) A
  have hmap (w : ℂ) : toEuclideanCLM (𝕜 := ℂ) (w • (1 : Matrix ι ι ℂ) - A) = w • 1 - T := by
    simp [T, map_sub, map_smul, map_one]
  have hring_eq (w : ℂ) :
      toEuclideanCLM (𝕜 := ℂ) (w • (1 : Matrix ι ι ℂ) - A)⁻¹ = Ring.inverse (w • 1 - T) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hmap w]
    by_cases h : IsUnit (w • (1 : Matrix ι ι ℂ) - A)
    · obtain ⟨u₀, hu₀⟩ := h
      rw [← hu₀, Ring.inverse_unit]
      let f := (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toMonoidHom
      rw [show toEuclideanCLM (𝕜 := ℂ) (u₀ : Matrix ι ι ℂ) = ↑(Units.map f u₀) from rfl,
        Ring.inverse_unit]
      rfl
    · have h' : ¬ IsUnit (toEuclideanCLM (𝕜 := ℂ) (w • (1 : Matrix ι ι ℂ) - A)) := fun hu ↦ by
        have hu' := hu.map (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toMonoidHom
        change IsUnit ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
          (toEuclideanCLM (𝕜 := ℂ) (w • (1 : Matrix ι ι ℂ) - A))) at hu'
        rw [StarAlgEquiv.symm_apply_apply] at hu'
        exact h hu'
      rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]
  have hz_not : z ∉ spectrum ℂ A := fun hm ↦ by linarith [hspec z hm]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not
  obtain ⟨U, hU⟩ : IsUnit (z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) - T) :=
    hmap z ▸ hunit.map (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toRingHom
  have hd : HasDerivAt (fun w : ℂ ↦ w • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) - T)
      1 z := by
    simpa only [one_smul] using! ((hasDerivAt_id z).smul_const
      (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).sub_const T
  have hinv : HasDerivAt (fun w : ℂ ↦ Ring.inverse (w • 1 - T))
      (-(Ring.inverse (z • 1 - T) ^ 2)) z := by
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) U).comp_hasDerivAt_of_eq z hd hU
    rw [← hU, Ring.inverse_unit]
    simpa [ContinuousLinearMap.mulLeftRight_apply, pow_two, Function.comp_def] using! hi
  let Φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v)
  have hΦ (M : Matrix ι ι ℂ) : Φ (toEuclideanCLM (𝕜 := ℂ) M) = ⟪u, M.toEuclideanLin v⟫_ℂ := by
    simp [Φ, toEuclideanCLM_apply]
  have hc : HasDerivAt (fun w : ℂ ↦ Φ (Ring.inverse (w • 1 - T)))
      (Φ (-(Ring.inverse (z • 1 - T) ^ 2))) z := Φ.hasFDerivAt.comp_hasDerivAt z hinv
  simp_rw [← hring_eq, ← map_pow, map_neg, hΦ] at hc
  exact hc

private lemma spijker_resolvent_integral_le_local [Nonempty ι] (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∫ y in (-R)..R,
        ‖⟪u, ((((σ + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ ≤
      2 * Real.pi * (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
  obtain ⟨P, _, hPdeg, hPrat⟩ := exists_poly_rat_of_resolvent A u v
  let shift : ℂ[X] := Polynomial.C (σ : ℂ) + Polynomial.C Complex.I * Polynomial.X
  let p : ℂ[X] := P.comp shift
  let q : ℂ[X] := A.charpoly.comp shift
  have hshift_deg : shift.natDegree = 1 := by
    have hI : (Polynomial.C Complex.I * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X Complex.I Complex.I_ne_zero
    have hlt : (Polynomial.C (σ : ℂ)).natDegree <
        (Polynomial.C Complex.I * Polynomial.X).natDegree := by
      rw [hI, Polynomial.natDegree_C]; exact zero_lt_one
    dsimp only [shift]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hI]
  have hp_deg : p.natDegree < Fintype.card ι := by
    by_cases hP0 : P = 0
    · simp [p, hP0, Fintype.card_pos]
    · rw [Polynomial.natDegree_comp, hshift_deg, mul_one]; exact hPdeg Fintype.card_pos
  have hq_deg : q.natDegree = Fintype.card ι := by
    rw [Polynomial.natDegree_comp, hshift_deg, mul_one, Matrix.charpoly_natDegree_eq_dim]
  have hq_nz : ∀ y : ℝ, q.eval (y : ℂ) ≠ 0 := fun y ↦ by
    rw [Polynomial.eval_comp, show shift.eval (y : ℂ) = (σ : ℂ) + Complex.I * (y : ℂ) by
      simp [shift]]
    intro h0
    have hlt := hspec _ ((Matrix.mem_spectrum_iff_charpoly_eval_eq_zero A _).mpr h0)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, one_mul, sub_zero, add_zero] at hlt
    linarith
  let M : ℝ := A.kreissConst / σ
  have hM : 0 ≤ M := div_nonneg A.kreissConst_nonneg hσ.le
  have hbound : ∀ y : ℝ, ‖p.eval (y : ℂ) / q.eval (y : ℂ)‖ ≤ M := fun y ↦ by
    have hz_eval : shift.eval (y : ℂ) = (σ : ℂ) + Complex.I * (y : ℂ) := by simp [shift]
    have hchar_nz : A.charpoly.eval ((σ : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
      simpa [q, Polynomial.eval_comp, hz_eval] using hq_nz y
    rw [show p.eval (y : ℂ) / q.eval (y : ℂ) =
      ⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v)⟫_ℂ by
        simp only [p, q, Polynomial.eval_comp, hz_eval]; exact (hPrat _ hchar_nz).symm]
    have hzre : 0 < ((σ : ℂ) + Complex.I * (y : ℂ)).re := by simp [hσ]
    have hk := re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz A hspec hzre
    rw [show ((σ : ℂ) + Complex.I * (y : ℂ)).re = σ by simp] at hk
    have hinner :
        ‖⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin
          v)⟫_ℂ‖ ≤ ‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc ‖⟪u, _⟫_ℂ‖
        _ ≤ ‖u‖ * ‖((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) -
            A)⁻¹).toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖v‖) := by
            gcongr
            simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
              (toEuclideanCLM (𝕜 := ℂ) _).le_opNorm v
        _ = ‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
            rw [hu, hv, one_mul, mul_one]
    exact hinner.trans ((le_div_iff₀ hσ).mpr (by linarith))
  have hsp := spijker_rational_integral_le Fintype.card_pos p q hp_deg hq_deg hq_nz M hM hbound hR
  refine (le_of_eq ?_).trans hsp
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  let z : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  let g : ℂ → ℂ := fun w ↦ ⟪u, ((w • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ
  have hd_res := hasDerivAt_resolvent_inner A hspec u v (z := z) (by simp [z, hσ])
  let path : ℝ → ℂ := fun t ↦ (σ : ℂ) + Complex.I * (t : ℂ)
  have hd_path : HasDerivAt path Complex.I y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa [path] using (h1.const_mul Complex.I).const_add (σ : ℂ)
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ g (path t))
      ((-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) * Complex.I) y := by
    change HasDerivAt (g ∘ path) _ y
    exact hd_res.comp y hd_path
  have hd_p : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ)) (p.derivative.eval (y : ℂ)) y := by
    simpa using (p.hasDerivAt (y : ℂ)).comp_ofReal
  have hd_q : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) (q.derivative.eval (y : ℂ)) y := by
    simpa using (q.hasDerivAt (y : ℂ)).comp_ofReal
  have hd_rhs := hd_p.div hd_q (hq_nz y)
  have hfun_eq : (fun t : ℝ ↦ g (path t)) = fun t : ℝ ↦ p.eval (t : ℂ) / q.eval (t : ℂ) := by
    ext t
    have hz_eval : shift.eval (t : ℂ) = (σ : ℂ) + Complex.I * (t : ℂ) := by simp [shift]
    have hchar_nz : A.charpoly.eval ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
      simpa [q, Polynomial.eval_comp, hz_eval] using hq_nz t
    simp only [p, q, Polynomial.eval_comp, hz_eval, g, path]
    exact hPrat _ hchar_nz
  rw [hfun_eq] at hd_lhs
  have hnorm_eq : ‖(-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) * Complex.I‖ =
      ‖⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  rw [← hnorm_eq, hd_lhs.unique hd_rhs]

end SpijkerAux

/-- **General continuous-time Kreiss Matrix Theorem (Hurwitz-stable case)**: for any Hurwitz-stable
square complex matrix `A : Matrix ι ι ℂ` (`∀ μ ∈ spectrum ℂ A, μ.re < 0`) and every `t ≥ 0`,
`‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · rw [Subsingleton.elim (exp ((t : ℂ) • A)) 0, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) A.kreissConst_nonneg
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [Complex.ofReal_zero, zero_smul, exp_zero]
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hK : 1 ≤ A.kreissConst := one_le_kreissConst_of_hurwitz A hspec
    nlinarith [mul_le_mul he1 hcard zero_le_one (Real.exp_pos 1).le]
  have hC_nonneg : 0 ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst :=
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) A.kreissConst_nonneg
  refine l2_opNorm_le_of_forall_norm_inner_le _ hC_nonneg fun u v hu hv ↦ ?_
  obtain ⟨hbdd_exp, _⟩ := kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz A hspec
  let M₀ : ℝ := sSup ((fun s : ℝ ↦ ‖exp ((s : ℂ) • A)‖) '' Set.Ici 0)
  have hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀ :=
    fun s hs ↦ le_csSup hbdd_exp ⟨s, hs, rfl⟩
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  let σ : ℝ := t⁻¹
  have hσ : 0 < σ := inv_pos.mpr htpos
  let f : ℝ → ℂ := fun s ↦
    ((max s 0 : ℝ) : ℂ) * ((Real.exp (-σ * max s 0) : ℝ) : ℂ) *
      ⟪u, (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v⟫_ℂ
  have hf_cont : Continuous f := by
    let T := toEuclideanCLM (𝕜 := ℂ) A
    have hm : Continuous fun s : ℝ ↦ max s 0 := continuous_id.max continuous_const
    have hE_cont : Continuous fun s : ℝ ↦ exp (((max s 0 : ℝ) : ℂ) • T) :=
      ((differentiable_exp_smul_const ℂ T).continuous.comp Complex.continuous_ofReal).comp hm
    have hclm : Continuous fun s : ℝ ↦
        (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v := by
      have heq : (fun s : ℝ ↦ (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v) =
          fun s : ℝ ↦ (exp (((max s 0 : ℝ) : ℂ) • T)) v := funext fun s ↦ by
        rw [← toEuclideanCLM_apply, Matrix.toEuclideanCLM_exp, map_smul]
      rw [heq]
      exact hE_cont.clm_apply continuous_const
    exact ((Complex.continuous_ofReal.comp hm).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hm)))).mul
      (continuous_const.inner hclm)
  have hf_int : Integrable f volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖u‖ * M₀ * ‖v‖) * (s * Real.exp (-σ * s)))
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_mul_exp_neg hσ).const_mul _
    have hf_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
      refine hdom.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hms : max s 0 = s := max_eq_left hs.le
      simp only [f, hms, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hin_le : ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤ ‖u‖ * M₀ * ‖v‖ := by
        calc ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
          _ ≤ ‖u‖ * ‖(exp ((s : ℂ) • A)).toEuclideanLin v‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖exp ((s : ℂ) • A)‖ * ‖v‖) := by
              gcongr
              simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
                (toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))).le_opNorm v
          _ ≤ ‖u‖ * (M₀ * ‖v‖) := by gcongr; exact hM₀ s hs.le
          _ = ‖u‖ * M₀ * ‖v‖ := by ring
      calc s * Real.exp (-σ * s) * ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
        _ ≤ s * Real.exp (-σ * s) * (‖u‖ * M₀ * ‖v‖) := by gcongr
        _ = (‖u‖ * M₀ * ‖v‖) * (s * Real.exp (-σ * s)) := by ring
    have hf_Iic : IntegrableOn f (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun ?_ measurableSet_Iic
      intro s hs
      have hms : max s 0 = 0 := max_eq_right hs
      simp [f, hms]
    have huni : IntegrableOn f (Set.Iic 0 ∪ Set.Ioi 0) volume := hf_Iic.union hf_Ioi
    rw [Set.Iic_union_Ioi] at huni
    exact integrableOn_univ.mp huni
  have hf_fourier : ∀ w : ℝ, 𝓕 f w =
      ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) -
        A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := fun w ↦ by
    let z : ℂ := (σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
    have hzre : 0 < z.re := by simp [z, hσ]
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s) =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s := by
      have hint_all : Integrable (fun s : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s) volume := by
        refine hf_int.norm.mono' ?_ ?_
        · refine ((Complex.continuous_exp.comp ?_).smul hf_cont).aestronglyMeasurable
          exact (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const
        · refine .of_forall fun s ↦ ?_
          rw [norm_smul, Complex.norm_exp,
            show (↑(-2 * Real.pi * s * w) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
      have hadd := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_all
      have hcompl : ∫ s in (Set.Ioi (0 : ℝ))ᶜ,
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs0 : s ≤ 0 := not_lt.mp hs
        simp [f, max_eq_right hs0]
      rw [hcompl, add_zero] at hadd
      exact hadd.symm
    rw [hsplit]
    have hcongr : ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hms : max s 0 = s := max_eq_left hs.le
      simp only [f, hms, smul_eq_mul]
      have hexp_eq : Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
          ((Real.exp (-σ * s) : ℝ) : ℂ) = Complex.exp (-((s : ℂ) * z)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast [z]
        ring
      calc Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
            ((s : ℂ) * ((Real.exp (-σ * s) : ℝ) : ℂ) *
              ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)
        _ = (Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
              ((Real.exp (-σ * s) : ℝ) : ℂ)) *
              ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by ring
        _ = Complex.exp (-((s : ℂ) * z)) *
              ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by rw [hexp_eq]
    rw [hcongr]
    exact laplace_resolvent_sq_eq A hspec u v hM₀ hzre
  have hf_fourier_bound : ∀ L : ℝ, 0 ≤ L →
      ∫ w in (-L)..L, ‖𝓕 f w‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := fun L hL ↦ by
    have heq_int : ∫ w in (-L)..L, ‖𝓕 f w‖ =
        ∫ w in (-L)..L,
          ‖⟪u, (((((σ : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)) •
            (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ := by
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [hf_fourier w, mul_comm Complex.I _]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦
        ‖⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin
          v)⟫_ℂ‖)
      (a := -L) (b := L) (c := 2 * Real.pi) (by positivity)
    have hsp := spijker_resolvent_integral_le_local A hspec u v hu hv hσ
      (by positivity : 0 ≤ 2 * Real.pi * L)
    rw [heq_int, hcomp, smul_eq_mul, show 2 * Real.pi * (-L) = -(2 * Real.pi * L) by ring]
    calc (2 * Real.pi)⁻¹ *
          ∫ y in (-(2 * Real.pi * L))..(2 * Real.pi * L),
            ‖⟪u, ((((σ + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin
              v)⟫_ℂ‖
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (Fintype.card ι : ℝ) * (A.kreissConst / σ)) := by
          gcongr
      _ = (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
          field_simp [Real.pi_ne_zero]
  have hFf_int : Integrable (𝓕 f) volume := by
    have hcont : Continuous (𝓕 f) := by
      have heq : 𝓕 f = fun w : ℝ ↦
          ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) -
            A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := funext hf_fourier
      rw [heq]
      exact continuous_resolvent_sq_vertical A hspec u v hσ
    refine integrable_of_intervalIntegral_norm_bounded ((Fintype.card ι : ℝ) * (A.kreissConst / σ))
      (a := fun L : ℝ ↦ -L) (b := fun L : ℝ ↦ L) (l := atTop)
      (fun L ↦ (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc (a := -L) (b := L))).mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact hf_fourier_bound L hL
  have hFf_L1 : ∫ w : ℝ, ‖𝓕 f w‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
    have htend := intervalIntegral_tendsto_integral hFf_int.norm tendsto_neg_atTop_atBot tendsto_id
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact hf_fourier_bound L hL
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  have hft_norm : ‖f t‖ = t * Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ := by
    have hmt : max t 0 = t := max_eq_left htpos.le
    have hst : -σ * t = -1 := by
      dsimp only [σ]
      field_simp [htpos.ne']
    simp only [f, hmt, hst, norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_inv : ‖𝓕⁻ (𝓕 f) t‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact (Real.norm_fourier_le_integral_norm (𝓕 f) (-t)).trans hFf_L1
  rw [hinv, hft_norm, show A.kreissConst / σ = t * A.kreissConst by
    dsimp only [σ]; rw [div_inv_eq_mul, mul_comm]] at hnorm_inv
  have hcancel : Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤
      (Fintype.card ι : ℝ) * A.kreissConst := by
    nlinarith [htpos]
  have he1 : (Real.exp (-1))⁻¹ = Real.exp 1 := by
    rw [Real.exp_neg, inv_inv]
  calc ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
    _ = Real.exp 1 * (Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖) := by
        rw [← he1, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ Real.exp 1 * ((Fintype.card ι : ℝ) * A.kreissConst) :=
        mul_le_mul_of_nonneg_left hcancel (Real.exp_pos 1).le
    _ = Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by ring

private lemma exp_complex_smul_one_local (z : ℂ) :
    exp (z • (1 : Matrix ι ι ℂ)) = Complex.exp z • (1 : Matrix ι ι ℂ) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · exact Subsingleton.elim _ _
  · obtain ⟨i₀⟩ := hne
    have : Nontrivial (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      ⟨⟨0, 1, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) <| by
        simpa using congrArg (fun T ↦ (T (EuclideanSpace.single i₀ 1)).ofLp i₀) h.symm⟩⟩
    exact (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective <|
      show toEuclideanCLM (n := ι) (𝕜 := ℂ) _ = toEuclideanCLM (n := ι) (𝕜 := ℂ) _ by
        rw [Matrix.toEuclideanCLM_exp, map_smul, map_one,
          ← Algebra.algebraMap_eq_smul_one (R := ℂ),
          ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ), Complex.exp_eq_exp_ℂ,
          Algebra.algebraMap_eq_smul_one, map_smul, map_one]

/-- **General continuous-time Kreiss Matrix Theorem**: for every square complex matrix
`A : Matrix ι ι ℂ` with bounded Kreiss ratio (`BddAbove`) and every `t ≥ 0`,
`‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ‖exp ((t : ℂ) • A)‖ ≤
        Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst) := fun δ hδ ↦ by
    let Aδ : Matrix ι ι ℂ := A - (δ : ℂ) • (1 : Matrix ι ι ℂ)
    obtain ⟨hspec_δ, hK_δ⟩ := kreissConst_sub_ofReal_smul_one_le_local A hbdd hδ
    have hexp_δ : ‖exp ((t : ℂ) • Aδ)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * Aδ.kreissConst :=
      l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz Aδ hspec_δ ht
    have hsplit : (t : ℂ) • A = ((t * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (t : ℂ) • Aδ := by
      simp only [Aδ, smul_sub, smul_smul, ← Complex.ofReal_mul, add_sub_cancel]
    have hcomm : Commute (((t * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ((t : ℂ) • Aδ) :=
      ((Commute.one_left _).smul_left _).smul_right _
    have hfactor : ‖exp ((t : ℂ) • A)‖ = Real.exp (t * δ) * ‖exp ((t : ℂ) • Aδ)‖ := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_complex_smul_one_local,
        show Complex.exp ((t * δ : ℝ) : ℂ) = ((Real.exp (t * δ) : ℝ) : ℂ) from
          (Complex.ofReal_exp (t * δ)).symm,
        smul_mul_assoc, Matrix.one_mul, ← l2_opNorm_toEuclideanCLM, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, l2_opNorm_toEuclideanCLM]
    rw [hfactor]
    have hexp_le : ‖exp ((t : ℂ) • Aδ)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst :=
      hexp_δ.trans (mul_le_mul_of_nonneg_left hK_δ (by positivity))
    exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have htend : Tendsto
      (fun δ : ℝ ↦ Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst))
      (𝓝[>] 0) (𝓝 (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst)) := by
    have hc : Continuous fun δ : ℝ ↦
        Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa [mul_zero, Real.exp_zero, one_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hδ_bound δ hδ)

/-- Global semigroup supremum bound in the continuous-time Kreiss Matrix Theorem:
`sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤`
`Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)) :
    sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤
      Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  refine csSup_le ⟨‖exp ((0 : ℂ) • A)‖, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst A hbdd ht

/-- **Kreiss amplification criterion**: if `A : Matrix ι ι ℂ` satisfies `1 < A.kreissConst`,
then there exists `t > 0` such that `1 < ‖exp ((t : ℂ) • A)‖`. -/
theorem exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst (A : Matrix ι ι ℂ)
    (hK : 1 < A.kreissConst) :
    ∃ t : ℝ, 0 < t ∧ 1 < ‖exp ((t : ℂ) • A)‖ := by
  by_contra! hle
  have h0 : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • A)‖ ≤ 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp only [Complex.ofReal_zero, zero_smul, exp_zero]
      exact Matrix.l2_opNorm_one_le
    · exact hle t htpos
  have hK_le := kreissConst_le_of_forall_norm_exp_le A h0
  linarith

end Matrix
