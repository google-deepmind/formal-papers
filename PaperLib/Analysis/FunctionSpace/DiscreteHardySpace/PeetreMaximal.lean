/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.AtomUniformBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Tangential Peetre Maximal Function Bound via Radial Poisson Maximal Function

Defines the continuous Poisson extension `contPoissonExt`, the radial Poisson maximal function
`contPoissonMaximalENorm`, the tangential Peetre maximal function `peetreMaximalENorm`, and the
continuous grand maximal function `grandMaximalENorm` on `ℝ^n`, and proves the radial-to-Peetre
`L^p` maximal inequality for `0 < p ≤ 1` and `λ = n / p + 1`: for every continuous, bounded
function `F : ℝ^n → ℂ`,
```
  ∫⁻ x, peetreMaximalENorm (n / p + 1) F x ^ p ≤ C * ∫⁻ x, contPoissonMaximalENorm F x ^ p.
```
The proof uses harmonicity of `P_t F` on `ℝ^n × (0, ∞)`, an interior harmonic oscillation estimate,
and pointwise absorption into the Hardy–Littlewood maximal function `M((P_* F)^r)` for
`r ∈ (n / λ, p)`.

## Main definitions

- `PaperLib.IsGrandMaxTestFunc`: smoothness and support class `𝓕_N` for test functions on `ℝ^n`.
- `PaperLib.contPoissonExt`: continuous Poisson extension `(P_t F)(x)`.
- `PaperLib.contPoissonMaximalENorm`: radial Poisson maximal function `(P_* F)(x)`.
- `PaperLib.peetreMaximalENorm`: tangential Peetre maximal function `U^{**}_λ(x)`.
- `PaperLib.grandMaximalENorm`: continuous grand maximal function `𝓜_N F(x)`.

## Main results

- `PaperLib.norm_contPoissonExt_le_peetre`: pointwise bound of `‖P_t F(y)‖` by `U^{**}_λ(x)`.
- `PaperLib.lintegral_peetreMaximalENorm_rpow_le`: `L^p` bound of `peetreMaximalENorm` by
  `contPoissonMaximalENorm` for `0 < p ≤ 1` and `λ = n / p + 1`.
-/

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace
open MeasureTheory Metric Set Filter InnerProductSpace

namespace PaperLib

public section

/-- Smoothness and support class `𝓕_N` for the continuous grand maximal operator on `ℝ^n`. -/
def IsGrandMaxTestFunc (n N : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ N φ ∧
  (∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → φ x = 0) ∧
  (∀ k : ℕ, k ≤ N → ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k φ x‖ ≤ 1)

theorem isGrandMaxTestFunc_iff {n N : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGrandMaxTestFunc n N φ ↔
      ContDiff ℝ N φ ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → φ x = 0) ∧
      (∀ k : ℕ, k ≤ N → ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k φ x‖ ≤ 1) := by
  unfold IsGrandMaxTestFunc; rfl

/-- Continuous Poisson extension `(P_t F)(x) = ∫ y, P_t(x - y) F(y) dy` on `ℝ^n`. -/
noncomputable def contPoissonExt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), (contPoissonKernel n t (x - y) : ℂ) * F y

/-- Continuous radial Poisson maximal function `(P_* F)(x) = sup_{t > 0} ‖P_t F(x)‖ₑ`. -/
noncomputable def contPoissonMaximalENorm {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ‖contPoissonExt F t.val x‖ₑ

/-- Tangential Peetre maximal function `U^{**}_λ(x)` of the Poisson extension `P_t F`. -/
noncomputable def peetreMaximalENorm {n : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ⨆ y : EuclideanSpace ℝ (Fin n),
    ‖contPoissonExt F t.val y‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / t.val) ^ (-lam))

/-- Continuous grand maximal function `𝓜_N F(x)` over test functions `φ ∈ 𝓕_N`. -/
noncomputable def grandMaximalENorm {n : ℕ} (N : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsGrandMaxTestFunc n N φ},
    ⨆ t : {t : ℝ // 0 < t},
      ‖∫ y : EuclideanSpace ℝ (Fin n),
        ((t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • (x - y)) : ℝ) : ℂ) * F y‖ₑ

theorem contPoissonExt_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonExt F t x =
      ∫ y : EuclideanSpace ℝ (Fin n), (contPoissonKernel n t (x - y) : ℂ) * F y := by
  unfold contPoissonExt; rfl

@[simp]
theorem contPoissonExt_zero {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonExt (0 : EuclideanSpace ℝ (Fin n) → ℂ) t x = 0 := by
  simp [contPoissonExt_def]

theorem contPoissonMaximalENorm_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonMaximalENorm F x =
      ⨆ t : {t : ℝ // 0 < t}, ‖contPoissonExt F t.val x‖ₑ := by
  unfold contPoissonMaximalENorm; rfl

theorem peetreMaximalENorm_def {n : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    peetreMaximalENorm lam F x =
      ⨆ t : {t : ℝ // 0 < t}, ⨆ y : EuclideanSpace ℝ (Fin n),
        ‖contPoissonExt F t.val y‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / t.val) ^ (-lam)) := by
  unfold peetreMaximalENorm; rfl

theorem grandMaximalENorm_def {n : ℕ} (N : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    grandMaximalENorm N F x =
      ⨆ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsGrandMaxTestFunc n N φ},
        ⨆ t : {t : ℝ // 0 < t},
          ‖∫ y : EuclideanSpace ℝ (Fin n),
            ((t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • (x - y)) : ℝ) : ℂ) * F y‖ₑ := by
  unfold grandMaximalENorm; rfl

end

/-! ### 1. Harmonicity and Bounds for `contPoissonExt` -/

section PoissonExtension

/-- Linear isometry equivalence `ℝ^n ≃ₗᵢ (ℝ ∙ e_n)ᗮ` inside `ℝ^{n+1}`. -/
private noncomputable def euclidHorizEquivOrth (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      (ℝ ∙ (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        (euclidHorizCLM n).toLinearMap.codRestrict _ fun x ↦ by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_euclidLastUnit]
          exact euclidHorizCLM_apply_last x
      norm_map' := fun x ↦ norm_euclidHorizCLM x }
    fun ⟨z, hz⟩ ↦ ?_
  refine ⟨euclidInit z, Subtype.ext ?_⟩
  have hlast : z.ofLp (Fin.last n) = 0 := by
    have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hz
    rwa [inner_euclidLastUnit] at h0
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change (euclidHorizCLM n (euclidInit z)).ofLp (Fin.last n) = z.ofLp (Fin.last n)
    rw [euclidHorizCLM_apply_last, hlast]
  · change (euclidHorizCLM n (euclidInit z)).ofLp j.castSucc = z.ofLp j.castSucc
    rw [euclidHorizCLM_apply_castSucc, euclidInit_apply]

private lemma euclidHorizEquivOrth_coe {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (euclidHorizEquivOrth n y : EuclideanSpace ℝ (Fin (n + 1))) = euclidHorizCLM n y := rfl

private lemma contPoissonExt_real_eq_halfSpacePoissonIntegral {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (_hz : 0 < z.ofLp (Fin.last n)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) * g y) =
      TauCeti.halfSpacePoissonIntegral (euclidLastUnit n)
        (g ∘ (euclidHorizEquivOrth n).symm) z := by
  let e := euclidHorizEquivOrth n
  rw [TauCeti.halfSpacePoissonIntegral_def]
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hsymm : (euclidHorizEquivOrth n).symm (e y) = y := e.symm_apply_apply y
  have hkern : contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) =
      TauCeti.halfSpacePoissonKernel (n + 1) (euclidLastUnit n) z
        (e y : EuclideanSpace ℝ (Fin (n + 1))) := by
    have hsub : z - (e y : EuclideanSpace ℝ (Fin (n + 1))) =
        euclidSnoc (euclidInit z - y) (z.ofLp (Fin.last n)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e, euclidHorizEquivOrth_coe, euclidHorizCLM_apply_last, euclidSnoc_apply_last]
      · simp [e, euclidHorizEquivOrth_coe, euclidHorizCLM_apply_castSucc,
          euclidSnoc_apply_castSucc, euclidInit_apply]
    have h1 := contPoissonKernel_eq_halfSpacePoissonKernel n
      (z - (e y : EuclideanSpace ℝ (Fin (n + 1))))
    have hinit : euclidInit (z - (e y : EuclideanSpace ℝ (Fin (n + 1)))) = euclidInit z - y := by
      rw [hsub, euclidInit_euclidSnoc]
    have hlast : (z - (e y : EuclideanSpace ℝ (Fin (n + 1)))).ofLp (Fin.last n) =
        z.ofLp (Fin.last n) := by
      rw [hsub, euclidSnoc_apply_last]
    rw [hinit, hlast] at h1
    rw [h1, TauCeti.halfSpacePoissonKernel_def, TauCeti.halfSpacePoissonKernel_def]
    have hinner : ⟪(euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))),
        z - (e y : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
        ⟪(euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))), z⟫ := by
      rw [inner_sub_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e y).property,
        sub_zero]
    rw [hinner, zero_sub, norm_neg, norm_sub_rev]
  simp only [Function.comp_apply, hsymm, hkern]

/-- For bounded measurable `F`, the real and imaginary parts of `(x, t) ↦ P_t F(x)` are harmonic
on the open upper half-space `{z | 0 < z_n}`. -/
private lemma harmonicOnNhd_contPoissonExt_re_im {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℂ} {B : ℝ}
    (hF_meas : AEStronglyMeasurable F volume) (hF_bdd : ∀ y, ‖F y‖ ≤ B) :
    HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (contPoissonExt F (z.ofLp (Fin.last n)) (euclidInit z)).re)
      {z | 0 < z.ofLp (Fin.last n)} ∧
    HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (contPoissonExt F (z.ofLp (Fin.last n)) (euclidInit z)).im)
      {z | 0 < z.ofLp (Fin.last n)} := by
  let e := euclidHorizEquivOrth n
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z.ofLp (Fin.last n)} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last n))
  have hinner_eq : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z.ofLp (Fin.last n)} =
      {z | 0 < ⟪(euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))), z⟫} := by
    ext z; simp [inner_euclidLastUnit]
  have hint : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), 0 < z.ofLp (Fin.last n) →
      Integrable (fun y ↦
        (contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) : ℂ) * F y) := by
    intro z hz
    have hk_int : Integrable (fun y ↦
        contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y)) :=
      (integrable_contPoissonKernel n hz).comp_sub_left (euclidInit z)
    refine Integrable.mono' (hk_int.const_mul B)
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hk_int.aestronglyMeasurable).mul
        hF_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (contPoissonKernel_nonneg n hz.le _)]
    calc
      contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) * ‖F y‖
        ≤ contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) * B :=
          mul_le_mul_of_nonneg_left (hF_bdd y) (contPoissonKernel_nonneg n hz.le _)
      _ = B * contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z - y) := mul_comm _ _
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), (∀ c : ℂ, |L c| ≤ ‖c‖) →
      HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        L (contPoissonExt F (z.ofLp (Fin.last n)) (euclidInit z)))
        {z | 0 < z.ofLp (Fin.last n)} := by
    intro L hL
    have hcomp_meas : AEStronglyMeasurable ((L ∘ F) ∘ e.symm) volume :=
      ((L.continuous.comp_aestronglyMeasurable hF_meas).comp_measurePreserving
        e.symm.measurePreserving)
    have hcomp_bdd : ∀ w, |((L ∘ F) ∘ e.symm) w| ≤ B := fun w ↦
      (hL _).trans (hF_bdd _)
    have hharm := TauCeti.harmonicOnNhd_halfSpacePoissonIntegral (euclidLastUnit n)
      hcomp_meas hcomp_bdd
    rw [← hinner_eq] at hharm
    intro z hz
    refine (harmonicAt_congr_nhds ?_).mpr (hharm z hz)
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [contPoissonExt_def, ← L.integral_comp_comm (hint w hw),
      ← contPoissonExt_real_eq_halfSpacePoissonIntegral (L ∘ F) hw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change L (((contPoissonKernel n (w.ofLp (Fin.last n)) (euclidInit w - y) : ℝ) : ℂ) * F y) = _
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
    rfl
  exact ⟨hpart Complex.reCLM (fun c ↦ Complex.abs_re_le_norm c),
    hpart Complex.imCLM (fun c ↦ Complex.abs_im_le_norm c)⟩

/-- Uniform supremum bound `‖P_t F(y)‖ ≤ B` whenever `‖F‖ ≤ B`. -/
private lemma norm_contPoissonExt_le {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ} {B : ℝ}
    (hF_bdd : ∀ y, ‖F y‖ ≤ B) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖contPoissonExt F t x‖ ≤ B := by
  rw [contPoissonExt_def]
  have hk_int : Integrable (fun y ↦ contPoissonKernel n t (x - y)) :=
    (integrable_contPoissonKernel n ht).comp_sub_left x
  calc
    ‖∫ y, (contPoissonKernel n t (x - y) : ℂ) * F y‖
      ≤ ∫ y, ‖(contPoissonKernel n t (x - y) : ℂ) * F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, contPoissonKernel n t (x - y) * B := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hk_int.mul_const B) (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (contPoissonKernel_nonneg n ht.le _)]
        exact mul_le_mul_of_nonneg_left (hF_bdd y) (contPoissonKernel_nonneg n ht.le _)
    _ = B := by
        rw [integral_mul_const, integral_sub_left_eq_self (contPoissonKernel n t) volume x,
          integral_contPoissonKernel n ht, one_mul]

/-- The radial Poisson maximal function is measurable for continuous bounded `F`. -/
private lemma measurable_contPoissonMaximalENorm {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℂ} {B : ℝ}
    (hF_cont : Continuous F) (hF_bdd : ∀ y, ‖F y‖ ≤ B) :
    Measurable (contPoissonMaximalENorm F) := by
  have hcont_t : ∀ t : ℝ, 0 < t → Continuous (fun x ↦ contPoissonExt F t x) := by
    intro t ht
    have hharm := harmonicOnNhd_contPoissonExt_re_im hF_cont.aestronglyMeasurable hF_bdd
    have hsnoc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc x t) := by
      have hsnoc : (fun x : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc x t) =
          fun x ↦ euclidHorizCLM n x +
            t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))) :=
        funext fun x ↦ euclidSnoc_eq x t
      rw [hsnoc]
      exact (euclidHorizCLM n).continuous.add continuous_const
    have hre : Continuous (fun x ↦ (contPoissonExt F t x).re) := by
      have hcomp := hharm.1.contDiffOn.continuousOn.comp_continuous hsnoc_cont fun x ↦ by
        simp [euclidSnoc_apply_last, ht]
      convert hcomp using 1
      funext x
      simp [euclidInit_euclidSnoc, euclidSnoc_apply_last]
    have him : Continuous (fun x ↦ (contPoissonExt F t x).im) := by
      have hcomp := hharm.2.contDiffOn.continuousOn.comp_continuous hsnoc_cont fun x ↦ by
        simp [euclidSnoc_apply_last, ht]
      convert hcomp using 1
      funext x
      simp [euclidInit_euclidSnoc, euclidSnoc_apply_last]
    have hsum : (fun x ↦ contPoissonExt F t x) =
        fun x ↦ ((contPoissonExt F t x).re : ℂ) + ((contPoissonExt F t x).im : ℂ) * Complex.I :=
      funext fun x ↦ (Complex.re_add_im _).symm
    rw [hsum]
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  have hlsc : LowerSemicontinuous (contPoissonMaximalENorm F) := by
    rw [show contPoissonMaximalENorm F =
        fun x ↦ ⨆ t : {t : ℝ // 0 < t}, ‖contPoissonExt F t.val x‖ₑ from
      funext (contPoissonMaximalENorm_def F)]
    exact lowerSemicontinuous_iSup fun ⟨t, ht⟩ ↦
      (continuous_eNorm.comp (hcont_t t ht)).lowerSemicontinuous
  exact hlsc.measurable

end PoissonExtension

/-! ### 2. Radial to Tangential Peetre Maximal Inequality -/

section RadialToPeetre

private lemma peetreMaximalENorm_le_ofReal {n : ℕ} {lam B : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin n) → ℂ} (hF_bdd : ∀ y, ‖F y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) :
    peetreMaximalENorm lam F x ≤ ENNReal.ofReal B := by
  rw [peetreMaximalENorm_def]
  refine iSup_le fun ⟨t, ht⟩ ↦ iSup_le fun y ↦ ?_
  have hw_le : (1 + ‖x - y‖ / t) ^ (-lam) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg (norm_nonneg (x - y)) ht.le])
      (neg_nonpos.mpr hlam)
  calc
    ‖contPoissonExt F t y‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / t) ^ (-lam))
      ≤ ENNReal.ofReal B * ENNReal.ofReal 1 := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_contPoissonExt_le hF_bdd ht y)
    _ = ENNReal.ofReal B := by simp

public theorem norm_contPoissonExt_le_peetre {n : ℕ} {lam B : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin n) → ℂ} (hF_bdd : ∀ y, ‖F y‖ ≤ B)
    (x y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖contPoissonExt F t y‖ ≤
      (1 + ‖x - y‖ / t) ^ lam * (peetreMaximalENorm lam F x).toReal := by
  have hfin : peetreMaximalENorm lam F x ≠ ⊤ :=
    ((peetreMaximalENorm_le_ofReal hlam hF_bdd x).trans_lt ENNReal.ofReal_lt_top).ne
  have hle : ‖contPoissonExt F t y‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / t) ^ (-lam)) ≤
      peetreMaximalENorm lam F x := by
    rw [peetreMaximalENorm_def]
    exact le_iSup_of_le ⟨t, ht⟩ (le_iSup_of_le y le_rfl)
  have hbase_pos : 0 < 1 + ‖x - y‖ / t := by
    have := div_nonneg (norm_nonneg (x - y)) ht.le; linarith
  have hreal : ‖contPoissonExt F t y‖ * (1 + ‖x - y‖ / t) ^ (-lam) ≤
      (peetreMaximalENorm lam F x).toReal := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_toReal hfin] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  calc
    ‖contPoissonExt F t y‖
      = (‖contPoissonExt F t y‖ * (1 + ‖x - y‖ / t) ^ (-lam)) * (1 + ‖x - y‖ / t) ^ lam := by
        rw [mul_assoc, ← Real.rpow_add hbase_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (peetreMaximalENorm lam F x).toReal * (1 + ‖x - y‖ / t) ^ lam :=
        mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg hbase_pos.le _)
    _ = (1 + ‖x - y‖ / t) ^ lam * (peetreMaximalENorm lam F x).toReal := mul_comm _ _

/-- Harmonic oscillation bound for `P_t F` on `B(y, δ t)` (`0 < δ ≤ 1/4`). -/
private lemma norm_contPoissonExt_sub_le {n : ℕ} {lam B δ : ℝ} (hlam : 0 ≤ lam)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 4)
    {F : EuclideanSpace ℝ (Fin n) → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_bdd : ∀ y, ‖F y‖ ≤ B)
    (x y z : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (hz : z ∈ ball y (δ * t)) :
    ‖contPoissonExt F t y - contPoissonExt F t z‖ ≤
      (2 * (2 ^ (n + 2) * ((n + 1 : ℕ) : ℝ) * 2) * (4 : ℝ) ^ lam) * δ *
        (1 + ‖x - y‖ / t) ^ lam * (peetreMaximalENorm lam F x).toReal := by
  set M₀ : ℝ := (peetreMaximalENorm lam F x).toReal
  have hM₀ : 0 ≤ M₀ := ENNReal.toReal_nonneg
  set Cgrad : ℝ := 2 ^ (n + 2) * ((n + 1 : ℕ) : ℝ) * 2
  set Mball : ℝ := (4 : ℝ) ^ lam * (1 + ‖x - y‖ / t) ^ lam * M₀
  have hbase_pos : 0 < 1 + ‖x - y‖ / t := by
    have := div_nonneg (norm_nonneg (x - y)) ht.le; linarith
  have hharm := harmonicOnNhd_contPoissonExt_re_im hF_meas hF_bdd
  -- Bound `‖U(q', s)‖ ≤ Mball` for `q ∈ ball (euclidSnoc w t) (t / 2)` and `w ∈ ball y (δ t)`.
  have hball_sub : ∀ w ∈ ball y (δ * t), ∀ q ∈ ball (euclidSnoc w t) (t / 2),
      0 < q.ofLp (Fin.last n) ∧
        ‖contPoissonExt F (q.ofLp (Fin.last n)) (euclidInit q)‖ ≤ Mball := by
    intro w hw q hq
    rw [mem_ball, dist_eq_norm] at hw hq
    have hdiff_sq := norm_sq_eq_euclidInit_add_last (q - euclidSnoc w t)
    have hinit_diff : euclidInit (q - euclidSnoc w t) = euclidInit q - w := by
      ext j; simp [euclidInit_apply, euclidSnoc_apply_castSucc]
    have hlast_diff : (q - euclidSnoc w t).ofLp (Fin.last n) = q.ofLp (Fin.last n) - t := by
      simp [euclidSnoc_apply_last]
    have hinit_le : ‖euclidInit q - w‖ ≤ ‖q - euclidSnoc w t‖ := by
      have : ‖euclidInit q - w‖ ^ 2 ≤ ‖q - euclidSnoc w t‖ ^ 2 := by
        rw [hdiff_sq, hinit_diff]; nlinarith [sq_nonneg ((q - euclidSnoc w t).ofLp (Fin.last n))]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hlast_le : |q.ofLp (Fin.last n) - t| ≤ ‖q - euclidSnoc w t‖ := by
      have : |q.ofLp (Fin.last n) - t| ^ 2 ≤ ‖q - euclidSnoc w t‖ ^ 2 := by
        rw [sq_abs, hdiff_sq, hlast_diff]; nlinarith [sq_nonneg ‖euclidInit (q - euclidSnoc w t)‖]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp this
    have hs_gt : t / 2 < q.ofLp (Fin.last n) := by
      linarith [(abs_le.mp hlast_le).1]
    have hs_pos : 0 < q.ofLp (Fin.last n) := by linarith
    refine ⟨hs_pos, ?_⟩
    have hq_y : ‖euclidInit q - y‖ < t := by
      calc
        ‖euclidInit q - y‖ = ‖(euclidInit q - w) + (w - y)‖ := by abel_nf
        _ ≤ ‖euclidInit q - w‖ + ‖w - y‖ := norm_add_le _ _
        _ < t / 2 + δ * t := by linarith
        _ ≤ t / 2 + (1 / 4) * t := by nlinarith
        _ < t := by linarith
    have hx_q : ‖x - euclidInit q‖ ≤ ‖x - y‖ + t := by
      calc
        ‖x - euclidInit q‖ = ‖(x - y) - (euclidInit q - y)‖ := by abel_nf
        _ ≤ ‖x - y‖ + ‖euclidInit q - y‖ := norm_sub_le _ _
        _ ≤ ‖x - y‖ + t := by linarith
    have hratio : 1 + ‖x - euclidInit q‖ / q.ofLp (Fin.last n) ≤ 4 * (1 + ‖x - y‖ / t) := by
      have hdiv : ‖x - euclidInit q‖ / q.ofLp (Fin.last n) ≤ (‖x - y‖ + t) / (t / 2) :=
        div_le_div₀ (by positivity) hx_q (by positivity) hs_gt.le
      have hcalc : (‖x - y‖ + t) / (t / 2) = 2 * (‖x - y‖ / t) + 2 := by
        field_simp [ht.ne']
      linarith [div_nonneg (norm_nonneg (x - y)) ht.le]
    calc
      ‖contPoissonExt F (q.ofLp (Fin.last n)) (euclidInit q)‖
        ≤ (1 + ‖x - euclidInit q‖ / q.ofLp (Fin.last n)) ^ lam * M₀ :=
          norm_contPoissonExt_le_peetre hlam hF_bdd x (euclidInit q) hs_pos
      _ ≤ (4 * (1 + ‖x - y‖ / t)) ^ lam * M₀ := by
          gcongr
      _ = Mball := by
          rw [Real.mul_rpow (by norm_num) hbase_pos.le]
  -- Mean value estimate for a real harmonic component `u` on `{z | 0 < z_n}`.
  have hcomp_bound : ∀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      HarmonicOnNhd u {q | 0 < q.ofLp (Fin.last n)} →
      (∀ q, 0 < q.ofLp (Fin.last n) →
        |u q| ≤ ‖contPoissonExt F (q.ofLp (Fin.last n)) (euclidInit q)‖) →
      |u (euclidSnoc y t) - u (euclidSnoc z t)| ≤ Cgrad * Mball * δ := by
    intro u hu hu_le
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ u (euclidSnoc w t)
    have hf_diff : ∀ w ∈ ball y (δ * t), DifferentiableAt ℝ f w := by
      intro w _hw
      have hpos : 0 < (euclidSnoc w t).ofLp (Fin.last n) := by simp [euclidSnoc_apply_last, ht]
      have hu_diff : DifferentiableAt ℝ u (euclidSnoc w t) :=
        (hu (euclidSnoc w t) hpos).analyticAt.differentiableAt
      have hsnoc_diff :
          DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc v t) w := by
        have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc v t) =
            fun v ↦ euclidHorizCLM n v +
              t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))) :=
          funext fun v ↦ euclidSnoc_eq v t
        rw [heq]
        exact (euclidHorizCLM n).differentiableAt.add (differentiableAt_const _)
      exact hu_diff.comp w hsnoc_diff
    have hf_grad : ∀ w ∈ ball y (δ * t), ‖fderiv ℝ f w‖ ≤ Cgrad * Mball / t := by
      intro w hw
      have hu_ball : HarmonicOnNhd u (ball (euclidSnoc w t) (t / 2)) :=
        hu.mono fun q hq ↦ (hball_sub w hw q hq).1
      have hu_bdd : ∀ q ∈ ball (euclidSnoc w t) (t / 2), ‖u q‖ ≤ Mball := fun q hq ↦ by
        rw [Real.norm_eq_abs]
        exact (hu_le q (hball_sub w hw q hq).1).trans (hball_sub w hw q hq).2
      have h1 := hu_ball.norm_iteratedFDeriv_le_of_norm_le (k := 1) hu_bdd (half_pos ht)
      rw [norm_iteratedFDeriv_one, finrank_euclideanSpace_fin, pow_one, Nat.cast_one, mul_one] at h1
      have hconst : (2 ^ (n + 1 + 1) * ((n + 1 : ℕ) : ℝ) / (t / 2)) * Mball =
          Cgrad * Mball / t := by
        simp only [Cgrad]; field_simp [ht.ne']
      rw [hconst] at h1
      have hpos : 0 < (euclidSnoc w t).ofLp (Fin.last n) := by simp [euclidSnoc_apply_last, ht]
      have hu_diff : DifferentiableAt ℝ u (euclidSnoc w t) :=
        (hu (euclidSnoc w t) hpos).analyticAt.differentiableAt
      have hsnoc_eq : (fun v : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc v t) =
          fun v ↦ euclidHorizCLM n v +
            t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))) :=
        funext fun v ↦ euclidSnoc_eq v t
      have hsnoc_fderiv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ euclidSnoc v t)
          (euclidHorizCLM n) w := by
        rw [hsnoc_eq]
        exact (euclidHorizCLM n).hasFDerivAt.add_const
          (t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))))
      have hf_has := hu_diff.hasFDerivAt.comp w hsnoc_fderiv
      change ‖fderiv ℝ (u ∘ fun v ↦ euclidSnoc v t) w‖ ≤ Cgrad * Mball / t
      rw [hf_has.fderiv]
      have hop : ‖euclidHorizCLM n‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [norm_euclidHorizCLM]
      calc
        ‖(fderiv ℝ u (euclidSnoc w t)).comp (euclidHorizCLM n)‖
          ≤ ‖fderiv ℝ u (euclidSnoc w t)‖ * ‖euclidHorizCLM n‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Cgrad * Mball / t) * 1 := by
            gcongr
        _ = Cgrad * Mball / t := mul_one _
    have hmvt := (convex_ball y (δ * t)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hf_diff w hw) (fun w hw ↦ hf_grad w hw) hz (mem_ball_self (mul_pos hδ₀ ht))
    rw [Real.norm_eq_abs] at hmvt
    have hdist : ‖y - z‖ ≤ δ * t := by
      rw [norm_sub_rev]
      exact (mem_ball_iff_norm.mp hz).le
    have hCgrad_nonneg : 0 ≤ Cgrad * Mball / t := by positivity
    calc
      |f y - f z| ≤ (Cgrad * Mball / t) * ‖y - z‖ := hmvt
      _ ≤ (Cgrad * Mball / t) * (δ * t) :=
          mul_le_mul_of_nonneg_left hdist hCgrad_nonneg
      _ = Cgrad * Mball * δ := by field_simp [ht.ne']
  have hre := hcomp_bound _ hharm.1 fun q _ ↦ Complex.abs_re_le_norm _
  have him := hcomp_bound _ hharm.2 fun q _ ↦ Complex.abs_im_le_norm _
  have hinit_y : euclidInit (euclidSnoc y t) = y := euclidInit_euclidSnoc y t
  have hinit_z : euclidInit (euclidSnoc z t) = z := euclidInit_euclidSnoc z t
  have hlast_y : (euclidSnoc y t).ofLp (Fin.last n) = t := euclidSnoc_apply_last y t
  have hlast_z : (euclidSnoc z t).ofLp (Fin.last n) = t := euclidSnoc_apply_last z t
  simp only [hinit_y, hinit_z, hlast_y, hlast_z] at hre him
  have hnorm_sub : ‖contPoissonExt F t y - contPoissonExt F t z‖ ≤
      |(contPoissonExt F t y - contPoissonExt F t z).re| +
        |(contPoissonExt F t y - contPoissonExt F t z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  simp only [Complex.sub_re, Complex.sub_im] at hnorm_sub
  calc
    ‖contPoissonExt F t y - contPoissonExt F t z‖
      ≤ |(contPoissonExt F t y).re - (contPoissonExt F t z).re| +
          |(contPoissonExt F t y).im - (contPoissonExt F t z).im| := hnorm_sub
    _ ≤ Cgrad * Mball * δ + Cgrad * Mball * δ := add_le_add hre him
    _ = (2 * Cgrad * (4 : ℝ) ^ lam) * δ * (1 + ‖x - y‖ / t) ^ lam * M₀ := by
        simp only [Mball]; ring

/-- Pointwise absorption of `(U^{**}_λ(x))^r` into `M((P_* F)^r)(x)` for `n / λ < r ≤ 1`. -/
private lemma peetreMaximalENorm_rpow_le_maximalFunction (n : ℕ) {lam r : ℝ}
    (hlam : 0 < lam) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hlamr : (n : ℝ) < lam * r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ),
      AEStronglyMeasurable F volume → (∀ y, ‖F y‖ ≤ B) →
      ∀ x : EuclideanSpace ℝ (Fin n),
        peetreMaximalENorm lam F x ^ r ≤
          C * TauCeti.maximalFunction volume
            (fun z ↦ contPoissonMaximalENorm F z ^ r) x := by
  set K : ℝ := 2 * (2 ^ (n + 2) * ((n + 1 : ℕ) : ℝ) * 2) * (4 : ℝ) ^ lam
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min (1 / 4) ((1 / 2 : ℝ) ^ (1 / r) / K)
  have hδ₀ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 4 := min_le_left _ _
  have hKδ_pow : (K * δ) ^ r ≤ 1 / 2 := by
    have hle : K * δ ≤ (1 / 2 : ℝ) ^ (1 / r) := by
      calc
        K * δ ≤ K * ((1 / 2 : ℝ) ^ (1 / r) / K) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = (1 / 2 : ℝ) ^ (1 / r) := mul_div_cancel₀ _ hK_pos.ne'
    calc
      (K * δ) ^ r ≤ ((1 / 2 : ℝ) ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (by positivity) hle hr₀.le
      _ = (1 / 2 : ℝ) ^ (1 / r * r) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 1 / 2 := by rw [one_div_mul_cancel hr₀.ne', Real.rpow_one]
  refine ⟨2 * ENNReal.ofReal (δ ^ (-(n : ℝ))),
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top, fun F B hF_meas hF_bdd x ↦ ?_⟩
  set U : ℝ≥0∞ := peetreMaximalENorm lam F x
  have hU_fin : U ≠ ⊤ :=
    ((peetreMaximalENorm_le_ofReal hlam.le hF_bdd x).trans_lt ENNReal.ofReal_lt_top).ne
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ contPoissonMaximalENorm F z ^ r
  set RHS : ℝ≥0∞ :=
    ENNReal.ofReal (δ ^ (-(n : ℝ))) * TauCeti.maximalFunction volume g x +
      ENNReal.ofReal (1 / 2) * U ^ r
  -- Show `U^r ≤ RHS` by bounding each term of the supremum `U`.
  have habsorb : U ^ r ≤ RHS := by
    have hU_le : U ≤ RHS ^ r⁻¹ := by
      rw [show U = ⨆ t : {t : ℝ // 0 < t}, ⨆ y : EuclideanSpace ℝ (Fin n),
          ‖contPoissonExt F t.val y‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / t.val) ^ (-lam)) from
        peetreMaximalENorm_def lam F x]
      refine iSup_le fun ⟨t, ht⟩ ↦ iSup_le fun y ↦ ?_
      rw [← ENNReal.rpow_le_rpow_iff hr₀, ENNReal.rpow_inv_rpow hr₀.ne']
      set w : ℝ := 1 + ‖x - y‖ / t
      have hw_ge1 : 1 ≤ w := by linarith [div_nonneg (norm_nonneg (x - y)) ht.le]
      have hw_pos : 0 < w := by linarith
      set A : ℝ≥0∞ := (‖contPoissonExt F t y‖ₑ * ENNReal.ofReal (w ^ (-lam))) ^ r
      -- Pointwise bound on `ball y (δ * t)`.
      have hpt : ∀ z ∈ ball y (δ * t),
          A ≤ ENNReal.ofReal (w ^ (-lam * r)) * g z + ENNReal.ofReal (1 / 2) * U ^ r := by
        intro z hz
        have hosc := norm_contPoissonExt_sub_le hlam.le hδ₀ hδ₁ hF_meas hF_bdd x y z ht hz
        have htri : ‖contPoissonExt F t y‖ ≤
            ‖contPoissonExt F t z‖ + K * δ * w ^ lam * U.toReal := by
          have h1 : ‖contPoissonExt F t y‖ ≤
              ‖contPoissonExt F t z‖ + ‖contPoissonExt F t y - contPoissonExt F t z‖ := by
            calc
              ‖contPoissonExt F t y‖
                = ‖contPoissonExt F t z + (contPoissonExt F t y - contPoissonExt F t z)‖ := by
                  abel_nf
              _ ≤ ‖contPoissonExt F t z‖ + ‖contPoissonExt F t y - contPoissonExt F t z‖ :=
                  norm_add_le _ _
          exact h1.trans (by gcongr)
        have hscaled : ‖contPoissonExt F t y‖ * w ^ (-lam) ≤
            ‖contPoissonExt F t z‖ * w ^ (-lam) + (K * δ) * U.toReal := by
          have hw_cancel : w ^ lam * w ^ (-lam) = 1 := by
            rw [← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero]
          calc
            ‖contPoissonExt F t y‖ * w ^ (-lam)
              ≤ (‖contPoissonExt F t z‖ + K * δ * w ^ lam * U.toReal) * w ^ (-lam) :=
                mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hw_pos.le _)
            _ = ‖contPoissonExt F t z‖ * w ^ (-lam) +
                  K * δ * (w ^ lam * w ^ (-lam)) * U.toReal := by ring
            _ = ‖contPoissonExt F t z‖ * w ^ (-lam) + (K * δ) * U.toReal := by
                rw [hw_cancel, mul_one]
        have hrpow_add : (‖contPoissonExt F t y‖ * w ^ (-lam)) ^ r ≤
            (‖contPoissonExt F t z‖ * w ^ (-lam)) ^ r + ((K * δ) * U.toReal) ^ r := by
          calc
            (‖contPoissonExt F t y‖ * w ^ (-lam)) ^ r
              ≤ (‖contPoissonExt F t z‖ * w ^ (-lam) + (K * δ) * U.toReal) ^ r :=
                Real.rpow_le_rpow (by positivity) hscaled hr₀.le
            _ ≤ (‖contPoissonExt F t z‖ * w ^ (-lam)) ^ r + ((K * δ) * U.toReal) ^ r :=
                Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr₀.le hr₁
        have hA_eq : A = ENNReal.ofReal ((‖contPoissonExt F t y‖ * w ^ (-lam)) ^ r) := by
          simp only [A]
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀.le]
        rw [hA_eq]
        calc
          ENNReal.ofReal ((‖contPoissonExt F t y‖ * w ^ (-lam)) ^ r)
            ≤ ENNReal.ofReal ((‖contPoissonExt F t z‖ * w ^ (-lam)) ^ r +
                ((K * δ) * U.toReal) ^ r) := ENNReal.ofReal_le_ofReal hrpow_add
          _ = ENNReal.ofReal ((‖contPoissonExt F t z‖ * w ^ (-lam)) ^ r) +
                ENNReal.ofReal (((K * δ) * U.toReal) ^ r) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
          _ ≤ ENNReal.ofReal (w ^ (-lam * r)) * g z + ENNReal.ofReal (1 / 2) * U ^ r := by
              gcongr
              · rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hw_pos.le _),
                  ← Real.rpow_mul hw_pos.le, mul_comm (‖contPoissonExt F t z‖ ^ r),
                  ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₀.le, ofReal_norm]
                gcongr
                change ‖contPoissonExt F t z‖ₑ ^ r ≤ contPoissonMaximalENorm F z ^ r
                gcongr
                rw [contPoissonMaximalENorm_def]
                exact le_iSup_of_le ⟨t, ht⟩ le_rfl
              · rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
                  ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr₀.le,
                  ENNReal.ofReal_toReal hU_fin]
                gcongr
      -- Average over `ball y (δ * t)` and enlarge to `ball x (‖x - y‖ + t)`.
      set R : ℝ := ‖x - y‖ + t
      have hR_pos : 0 < R := by linarith [norm_nonneg (x - y)]
      have hball_inc : ball y (δ * t) ⊆ ball x R := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc
          ‖z - x‖ = ‖(z - y) + (y - x)‖ := by abel_nf
          _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
          _ < δ * t + ‖x - y‖ := by rw [norm_sub_rev y x]; linarith
          _ ≤ t + ‖x - y‖ := by nlinarith
          _ = R := by ring
      have hμ_pos : volume (ball y (δ * t)) ≠ 0 :=
        (measure_ball_pos volume y (mul_pos hδ₀ ht)).ne'
      have hμ_top : volume (ball y (δ * t)) ≠ ⊤ := measure_ball_lt_top.ne
      have hμR_top : volume (ball x R) ≠ ⊤ := measure_ball_lt_top.ne
      have hvol_ratio : volume (ball x R) / volume (ball y (δ * t)) =
          ENNReal.ofReal ((R / (δ * t)) ^ n) := by
        rw [Measure.addHaar_ball_of_pos volume x hR_pos,
          Measure.addHaar_ball_of_pos volume y (mul_pos hδ₀ ht), finrank_euclideanSpace_fin]
        have hB1_pos : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
          (measure_ball_pos volume 0 zero_lt_one).ne'
        have hB1_top : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
        rw [ENNReal.mul_div_mul_right _ _ hB1_pos hB1_top,
          ← ENNReal.ofReal_div_of_pos (pow_pos (mul_pos hδ₀ ht) n), ← div_pow]
      have hR_eq : R / (δ * t) = w / δ := by
        simp only [R, w]; field_simp [ht.ne', hδ₀.ne']; ring
      have hfactor : ENNReal.ofReal (w ^ (-lam * r)) * ENNReal.ofReal ((R / (δ * t)) ^ n) ≤
          ENNReal.ofReal (δ ^ (-(n : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hR_eq, div_pow, ← Real.rpow_natCast w n, ← Real.rpow_natCast δ n, div_eq_mul_inv,
          ← Real.rpow_neg hδ₀.le, ← mul_assoc, ← Real.rpow_add hw_pos]
        have hpow_le : w ^ (-lam * r + (n : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hw_ge1 (by linarith)
        calc
          w ^ (-lam * r + (n : ℝ)) * δ ^ (-(n : ℝ))
            ≤ 1 * δ ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = δ ^ (-(n : ℝ)) := one_mul _
      have hint_le : A * volume (ball y (δ * t)) ≤
          ENNReal.ofReal (w ^ (-lam * r)) * (∫⁻ z in ball y (δ * t), g z) +
            ENNReal.ofReal (1 / 2) * U ^ r * volume (ball y (δ * t)) := by
        calc
          A * volume (ball y (δ * t))
            = ∫⁻ _ in ball y (δ * t), A := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ z in ball y (δ * t),
                (ENNReal.ofReal (w ^ (-lam * r)) * g z + ENNReal.ofReal (1 / 2) * U ^ r) :=
              setLIntegral_mono' measurableSet_ball hpt
          _ = (∫⁻ z in ball y (δ * t), ENNReal.ofReal (w ^ (-lam * r)) * g z) +
                ∫⁻ _ in ball y (δ * t), ENNReal.ofReal (1 / 2) * U ^ r :=
              lintegral_add_right _ measurable_const
          _ = ENNReal.ofReal (w ^ (-lam * r)) * (∫⁻ z in ball y (δ * t), g z) +
                ENNReal.ofReal (1 / 2) * U ^ r * volume (ball y (δ * t)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      have hball_int : ∫⁻ z in ball y (δ * t), g z ≤
          volume (ball x R) * TauCeti.maximalFunction volume g x := by
        calc
          ∫⁻ z in ball y (δ * t), g z
            ≤ ∫⁻ z in ball x R, g z := lintegral_mono_set hball_inc
          _ = ∫⁻ z in ball x R, ‖g z‖ₑ := by simp
          _ ≤ volume (ball x R) * TauCeti.maximalFunction volume g x :=
              TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hμR_top
      have hdiv_le : A ≤ (ENNReal.ofReal (w ^ (-lam * r)) *
          (volume (ball x R) * TauCeti.maximalFunction volume g x) +
          ENNReal.ofReal (1 / 2) * U ^ r * volume (ball y (δ * t))) / volume (ball y (δ * t)) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hμ_pos) (Or.inl hμ_top)]
        exact hint_le.trans (by gcongr)
      calc
        A ≤ (ENNReal.ofReal (w ^ (-lam * r)) *
              (volume (ball x R) * TauCeti.maximalFunction volume g x)) / volume (ball y (δ * t)) +
              (ENNReal.ofReal (1 / 2) * U ^ r * volume (ball y (δ * t))) /
                volume (ball y (δ * t)) := by
            simpa [ENNReal.add_div] using hdiv_le
        _ = ENNReal.ofReal (w ^ (-lam * r)) * (volume (ball x R) / volume (ball y (δ * t))) *
              TauCeti.maximalFunction volume g x + ENNReal.ofReal (1 / 2) * U ^ r := by
            rw [ENNReal.mul_div_cancel_right hμ_pos hμ_top, mul_div_assoc,
              mul_comm (volume (ball x R)), mul_div_assoc, mul_left_comm, mul_assoc,
              mul_comm (TauCeti.maximalFunction volume g x), mul_assoc]
        _ = (ENNReal.ofReal (w ^ (-lam * r)) * ENNReal.ofReal ((R / (δ * t)) ^ n)) *
              TauCeti.maximalFunction volume g x + ENNReal.ofReal (1 / 2) * U ^ r := by
            rw [hvol_ratio]
        _ ≤ RHS := by
            simp only [RHS]; gcongr
    calc
      U ^ r ≤ (RHS ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow hU_le hr₀.le
      _ = RHS := ENNReal.rpow_inv_rpow hr₀.ne' RHS
  -- Absorb `(1 / 2) * U^r` since `U^r ≠ ⊤`.
  have hUr_fin : U ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr₀.le hU_fin
  have hhalf_fin : ENNReal.ofReal (1 / 2) * U ^ r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUr_fin
  have hsplit : ENNReal.ofReal (1 / 2) * U ^ r + ENNReal.ofReal (1 / 2) * U ^ r = U ^ r := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hhalf_le : ENNReal.ofReal (1 / 2) * U ^ r ≤
      ENNReal.ofReal (δ ^ (-(n : ℝ))) * TauCeti.maximalFunction volume g x :=
    ENNReal.le_of_add_le_add_right hhalf_fin (hsplit.symm ▸ habsorb)
  calc
    U ^ r = 2 * (ENNReal.ofReal (1 / 2) * U ^ r) := by
      rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul]
    _ ≤ 2 * (ENNReal.ofReal (δ ^ (-(n : ℝ))) * TauCeti.maximalFunction volume g x) := by
        gcongr
    _ = 2 * ENNReal.ofReal (δ ^ (-(n : ℝ))) * TauCeti.maximalFunction volume g x :=
        (mul_assoc _ _ _).symm

/-- **Radial-to-Peetre `L^p` maximal inequality**: for `0 < p ≤ 1` and `λ = n / p + 1`,
`∫⁻ (U^{**}_λ)^p ≤ C(n, p) * ∫⁻ (P_* F)^p` for every continuous bounded `F : ℝ^n → ℂ`. -/
public theorem lintegral_peetreMaximalENorm_rpow_le (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ),
      Continuous F → (∀ y, ‖F y‖ ≤ B) →
      ∫⁻ x, peetreMaximalENorm ((n : ℝ) / p + 1) F x ^ p ≤
        C * ∫⁻ x, contPoissonMaximalENorm F x ^ p := by
  set lam : ℝ := (n : ℝ) / p + 1
  have hlam : 0 < lam := by positivity
  have hn_lt : (n : ℝ) / lam < p := by
    rw [div_lt_iff₀ hlam]
    have : p * lam = (n : ℝ) + p := by simp only [lam]; field_simp [hp₀.ne']
    linarith
  set r : ℝ := ((n : ℝ) / lam + p) / 2
  have hr₀ : 0 < r := by positivity
  have hr_lt_p : r < p := by simp only [r]; linarith
  have hr₁ : r ≤ 1 := hr_lt_p.le.trans hp₁
  have hlamr : (n : ℝ) < lam * r := by
    have hgt : (n : ℝ) / lam < r := by simp only [r]; linarith
    have := (div_lt_iff₀ hlam).mp hgt
    linarith
  have hpr_gt1 : 1 < p / r := (one_lt_div hr₀).mpr hr_lt_p
  obtain ⟨C₀, hC₀_fin, hpt⟩ := peetreMaximalENorm_rpow_le_maximalFunction n hlam hr₀ hr₁ hlamr
  refine ⟨C₀ ^ (p / r) * TauCeti.maximalFunctionConst n (p / r),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₀_fin)
      (TauCeti.maximalFunctionConst_ne_top n (p / r)),
    fun F B hF_cont hF_bdd ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ contPoissonMaximalENorm F z ^ r
  have hg_meas : AEMeasurable (fun x ↦ ‖g x‖ₑ) volume := by
    simpa using ((measurable_contPoissonMaximalENorm hF_cont hF_bdd).pow_const r).aemeasurable
  have hM := TauCeti.lintegral_rpow_maximalFunction_le volume hg_meas hpr_gt1
  rw [finrank_euclideanSpace_fin] at hM
  have hg_rpow : (fun x ↦ ‖g x‖ₑ ^ (p / r)) = fun x ↦ contPoissonMaximalENorm F x ^ p := by
    funext x
    simp only [g, eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ p hr₀.ne']
  rw [hg_rpow] at hM
  calc
    ∫⁻ x, peetreMaximalENorm lam F x ^ p
      = ∫⁻ x, (peetreMaximalENorm lam F x ^ r) ^ (p / r) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ p hr₀.ne']
    _ ≤ ∫⁻ x, (C₀ * TauCeti.maximalFunction volume g x) ^ (p / r) := by
          refine lintegral_mono fun x ↦
            ENNReal.rpow_le_rpow (hpt F B hF_cont.aestronglyMeasurable hF_bdd x) (by positivity)
    _ = ∫⁻ x, C₀ ^ (p / r) * TauCeti.maximalFunction volume g x ^ (p / r) := by
          refine lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = C₀ ^ (p / r) * ∫⁻ x, TauCeti.maximalFunction volume g x ^ (p / r) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₀_fin)
    _ ≤ C₀ ^ (p / r) * (TauCeti.maximalFunctionConst n (p / r) *
          ∫⁻ x, contPoissonMaximalENorm F x ^ p) := by
          gcongr
    _ = (C₀ ^ (p / r) * TauCeti.maximalFunctionConst n (p / r)) *
          ∫⁻ x, contPoissonMaximalENorm F x ^ p := (mul_assoc _ _ _).symm

end RadialToPeetre

end PaperLib
