/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLine
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Line $W^{1,\infty}(\mathbb{R})$ Multiplier Action and FTC Constructors

Extends `TauCeti.W1p` on the whole real line $\mathbb{R}$ with:
1. Lipschitz representative `exists_lipschitz_ae_eq_of_w1Infty` and the bounded linear multiplier
   operator `w1InftyMulH1L : W1p volume ⊤ ⊤ → W1p volume ⊤ 2 →L[ℝ] W1p volume ⊤ 2` with
   `‖w1InftyMulH1L V‖ ≤ 2 * (‖W1p.value V‖ + ‖W1p.gradient V‖)` and faithfulness for `V ≠ 0`.
2. Explicit whole-line FTC constructors `ofRealLineW11` and `ofRealLineW1Infty`.

## Main declarations

* `TauCeti.W1p.exists_lipschitz_ae_eq_of_w1Infty`, `TauCeti.W1p.w1InftyMulH1L`,
  `TauCeti.W1p.w1InftyMulH1L_zero`, `TauCeti.W1p.h1ValueL_w1InftyMulH1L_ae`,
  `TauCeti.W1p.h1DerivL_w1InftyMulH1L_ae`, `TauCeti.W1p.norm_w1InftyMulH1L_le`,
  `TauCeti.W1p.w1InftyMulH1L_ne_zero_of_ne_zero`
* `TauCeti.W1p.ofRealLineW11`, `TauCeti.W1p.value_ofRealLineW11_ae`,
  `TauCeti.W1p.gradient_ofRealLineW11_ae`, `TauCeti.W1p.ofRealLineW1Infty`,
  `TauCeti.W1p.value_ofRealLineW1Infty_ae`, `TauCeti.W1p.gradient_ofRealLineW1Infty_ae`

## References

* Yuming Chen, Vitali Vougalter, *Solvability of a class of systems of quadratic integral
  equations*, arXiv:2403.07119 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval NNReal Topology

namespace TauCeti.W1p

local instance instFactOneLeNNRealTwoRealLineMultiplier : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Section 1: Whole-Line $W^{1,\infty}(\mathbb{R})$ Multiplier Action on $H^1(\mathbb{R})$ -/

private lemma abs_integral_lp_infty_le (g : Lp ℝ ∞ (volume.restrict (⊤ : Opens ℝ)))
    (a b : ℝ) :
    |∫ s in a..b, (g : ℝ → ℝ) s| ≤ ‖g‖ * |b - a| := by
  have hg_ae : ∀ᵐ s ∂volume, |(g : ℝ → ℝ) s| ≤ ‖g‖ := by
    have h := (Lp.ae_norm_le_norm_top g).filter_mono (ae_mono restrict_top_volume_eq.ge)
    simpa [Real.norm_eq_abs] using h
  have hint_g : IntervalIntegrable (g : ℝ → ℝ) volume a b := by
    have hmem : MemLp (g : ℝ → ℝ) ∞ volume :=
      (Lp.memLp g).mono_measure restrict_top_volume_eq.ge
    exact ((hmem.locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  rw [← Real.norm_eq_abs]
  calc ‖∫ s in a..b, (g : ℝ → ℝ) s‖
      ≤ ∫ s in Ι a b, ‖(g : ℝ → ℝ) s‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ _ in Ι a b, ‖g‖ := by
        refine setIntegral_mono_ae_restrict (intervalIntegrable_iff.mp hint_g.norm)
          (integrableOn_const (hs := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)) ?_
        filter_upwards [ae_restrict_of_ae hg_ae] with s hs
        simpa [Real.norm_eq_abs] using hs
    _ = ‖g‖ * |b - a| := by
        rw [setIntegral_const, Measure.real, Real.volume_uIoc,
          ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, mul_comm]

/-- Every $V \in W^{1,\infty}(\mathbb{R})$ admits a globally
$\|V'\|_{L^\infty(\mathbb{R})}$-Lipschitz representative $V_0 \colon \mathbb{R} \to \mathbb{R}$
bounded everywhere by $\|V\|_{L^\infty(\mathbb{R})}$. -/
theorem exists_lipschitz_ae_eq_of_w1Infty (V : W1p (volume : Measure ℝ) ⊤ ⊤) :
    ∃ V₀ : ℝ → ℝ, LipschitzWith ⟨‖W1p.gradient V‖, norm_nonneg _⟩ V₀ ∧
      (W1p.value V : ℝ → ℝ) =ᵐ[volume] V₀ ∧
      (∀ x : ℝ, |V₀ x| ≤ ‖W1p.value V‖) := by
  have hline : HasWeakLineDerivOn volume ⊤ (W1p.value V : ℝ → ℝ) (W1p.gradient V : ℝ → ℝ) 1 := by
    refine ((W1p.hasWeakFDerivOn V).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply]
  obtain ⟨c, hc⟩ := hline.exists_ae_eq_add_intervalIntegral_top 0
  let V₀ : ℝ → ℝ := fun x ↦ c + ∫ s in (0 : ℝ)..x, (W1p.gradient V : ℝ → ℝ) s
  have hg_int : ∀ a b : ℝ, IntervalIntegrable (W1p.gradient V : ℝ → ℝ) volume a b := by
    intro a b
    have hmem : MemLp (W1p.gradient V : ℝ → ℝ) ∞ volume :=
      (Lp.memLp (W1p.gradient V)).mono_measure restrict_top_volume_eq.ge
    exact ((hmem.locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  have hlip : LipschitzWith ⟨‖W1p.gradient V‖, norm_nonneg _⟩ V₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : V₀ x - V₀ y = ∫ s in y..x, (W1p.gradient V : ℝ → ℝ) s := by
      dsimp [V₀]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 y) (hg_int y x)]
      ring
    rw [hdiff]
    exact abs_integral_lp_infty_le (W1p.gradient V) y x
  have hval_ae : ∀ᵐ x ∂volume, |V₀ x| ≤ ‖W1p.value V‖ := by
    have h1 : ∀ᵐ x ∂volume, ‖(W1p.value V : ℝ → ℝ) x‖ ≤ ‖W1p.value V‖ :=
      (Lp.ae_norm_le_norm_top (W1p.value V)).filter_mono (ae_mono restrict_top_volume_eq.ge)
    filter_upwards [hc, h1] with x hx hle
    dsimp only [V₀]
    rw [← hx]
    simpa [Real.norm_eq_abs] using hle
  have hval_all : ∀ x : ℝ, |V₀ x| ≤ ‖W1p.value V‖ := by
    intro x
    by_contra! hgt
    have hopen : IsOpen {y : ℝ | ‖W1p.value V‖ < |V₀ y|} :=
      isOpen_lt continuous_const hlip.continuous.abs
    have hne : ({y : ℝ | ‖W1p.value V‖ < |V₀ y|}).Nonempty := ⟨x, hgt⟩
    have hpos : 0 < volume {y : ℝ | ‖W1p.value V‖ < |V₀ y|} := hopen.measure_pos volume hne
    have hnull : volume {y : ℝ | ‖W1p.value V‖ < |V₀ y|} = 0 := by
      rw [ae_iff] at hval_ae
      simpa [not_le] using hval_ae
    exact hpos.ne' hnull
  exact ⟨V₀, hlip, hc, hval_all⟩

private lemma differentiableAt_of_lineDifferentiableAt_one {f : ℝ → ℝ} {x : ℝ}
    (hld : LineDifferentiableAt ℝ f x 1) :
    DifferentiableAt ℝ f x := by
  rcases hld with ⟨f', hf'⟩
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t)) (f' 1) 0 := by
    simpa using hf'.hasDerivAt
  have hsub : HasDerivAt (fun y : ℝ ↦ y - x) 1 (x : ℝ) := by
    simpa using (hasDerivAt_id x).sub_const x
  have hcomp : HasDerivAt ((fun t : ℝ ↦ f (x + t)) ∘ (fun y : ℝ ↦ y - x)) (f' 1 * 1) x :=
    HasDerivAt.comp x (by simpa [sub_self] using hd0) hsub
  simpa [Function.comp_def] using hcomp.differentiableAt

private lemma abs_lineDeriv_le_of_lipschitzWith {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (x : ℝ) :
    |lineDeriv ℝ f x 1| ≤ K := by
  by_cases hld : LineDifferentiableAt ℝ f x 1
  · have hdx : DifferentiableAt ℝ f x := differentiableAt_of_lineDifferentiableAt_one hld
    rw [hdx.lineDeriv_eq_fderiv, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ f x 1‖
        ≤ ‖fderiv ℝ f x‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * 1 := by
          rw [norm_one]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) zero_le_one
      _ = K := mul_one _
  · simp [lineDeriv_zero_of_not_lineDifferentiableAt hld, K.coe_nonneg]

private noncomputable def w1InftyRep (V : W1p (volume : Measure ℝ) ⊤ ⊤) : ℝ → ℝ :=
  (exists_lipschitz_ae_eq_of_w1Infty V).choose

private lemma w1InftyRep_lip (V : W1p (volume : Measure ℝ) ⊤ ⊤) :
    LipschitzWith ⟨‖W1p.gradient V‖, norm_nonneg _⟩ (w1InftyRep V) :=
  (exists_lipschitz_ae_eq_of_w1Infty V).choose_spec.1

private lemma w1InftyRep_ae (V : W1p (volume : Measure ℝ) ⊤ ⊤) :
    (W1p.value V : ℝ → ℝ) =ᵐ[volume] w1InftyRep V :=
  (exists_lipschitz_ae_eq_of_w1Infty V).choose_spec.2.1

private lemma abs_w1InftyRep_le (V : W1p (volume : Measure ℝ) ⊤ ⊤) (x : ℝ) :
    |w1InftyRep V x| ≤ ‖W1p.value V‖ :=
  (exists_lipschitz_ae_eq_of_w1Infty V).choose_spec.2.2 x

private lemma memLp_w1Infty_mul_value (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x) 2 volume ∧
    eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x) 2 volume ≤
      ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.value u‖) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x) volume :=
    (w1InftyRep_lip V).continuous.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure restrict_top_volume_eq.ge)
  have hpt : ∀ᵐ x ∂volume,
      ‖w1InftyRep V x * W1p.value u x‖ ≤ ‖(‖W1p.value V‖ • (W1p.value u : ℝ → ℝ)) x‖ := by
    refine Eventually.of_forall fun x ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_norm]
    exact mul_le_mul_of_nonneg_right (abs_w1InftyRep_le V x) (abs_nonneg _)
  have he := eLpNorm_mono_ae (p := 2) hm hpt
  rw [eLpNorm_const_smul ‖W1p.value V‖ (W1p.value u : ℝ → ℝ) 2 volume,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] at he
  have hu_enorm : eLpNorm (W1p.value u : ℝ → ℝ) 2 volume = ENNReal.ofReal ‖W1p.value u‖ := by
    calc eLpNorm (W1p.value u : ℝ → ℝ) 2 volume
        = eLpNorm (W1p.value u : ℝ → ℝ) 2 (volume.restrict (⊤ : Opens ℝ)) :=
          congrArg (fun μ : Measure ℝ ↦ eLpNorm (W1p.value u : ℝ → ℝ) 2 μ)
            restrict_top_volume_eq.symm
      _ = ‖W1p.value u‖ₑ := (Lp.eNorm_def _).symm
      _ = ENNReal.ofReal ‖W1p.value u‖ := (ofReal_norm _).symm
  rw [hu_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)] at he
  exact ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_of_le_of_lt he ENNReal.ofReal_lt_top), he⟩

private lemma memLp_w1Infty_mul_deriv (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
        lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume ∧
    eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
        lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume ≤
      ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖ + ‖W1p.gradient V‖ * ‖W1p.value u‖) := by
  have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x) volume :=
    (w1InftyRep_lip V).continuous.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure restrict_top_volume_eq.ge)
  have hld_meas : AEStronglyMeasurable (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1) volume := by
    have heq : (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1) =
        fun x : ℝ ↦ fderiv ℝ (w1InftyRep V) x 1 := by
      ext x
      by_cases hld : LineDifferentiableAt ℝ (w1InftyRep V) x 1
      · exact (differentiableAt_of_lineDifferentiableAt_one hld).lineDeriv_eq_fderiv
      · have hnd : ¬ DifferentiableAt ℝ (w1InftyRep V) x :=
          fun hd ↦ hld (hd.lineDifferentiableAt)
        rw [lineDeriv_zero_of_not_lineDifferentiableAt hld, fderiv_zero_of_not_differentiableAt hnd]
        simp
    rw [heq]
    exact ((ContinuousLinearMap.measurable_apply (1 : ℝ)).comp
      (measurable_fderiv ℝ (w1InftyRep V))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) volume :=
    hld_meas.mul ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure restrict_top_volume_eq.ge)
  have he1 : eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x) 2 volume ≤
      ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖) := by
    have hpt : ∀ᵐ x ∂volume,
        ‖w1InftyRep V x * W1p.gradient u x‖ ≤ ‖(‖W1p.value V‖ • (W1p.gradient u : ℝ → ℝ)) x‖ := by
      refine Eventually.of_forall fun x ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_norm]
      exact mul_le_mul_of_nonneg_right (abs_w1InftyRep_le V x) (abs_nonneg _)
    have he := eLpNorm_mono_ae (p := 2) hm1 hpt
    rw [eLpNorm_const_smul ‖W1p.value V‖ (W1p.gradient u : ℝ → ℝ) 2 volume,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] at he
    have hu_enorm : eLpNorm (W1p.gradient u : ℝ → ℝ) 2 volume =
        ENNReal.ofReal ‖W1p.gradient u‖ := by
      calc eLpNorm (W1p.gradient u : ℝ → ℝ) 2 volume
          = eLpNorm (W1p.gradient u : ℝ → ℝ) 2 (volume.restrict (⊤ : Opens ℝ)) :=
            congrArg (fun μ : Measure ℝ ↦ eLpNorm (W1p.gradient u : ℝ → ℝ) 2 μ)
              restrict_top_volume_eq.symm
        _ = ‖W1p.gradient u‖ₑ := (Lp.eNorm_def _).symm
        _ = ENNReal.ofReal ‖W1p.gradient u‖ := (ofReal_norm _).symm
    rwa [hu_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)] at he
  have he2 : eLpNorm (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume ≤
      ENNReal.ofReal (‖W1p.gradient V‖ * ‖W1p.value u‖) := by
    have hpt : ∀ᵐ x ∂volume,
        ‖lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x‖ ≤
          ‖(‖W1p.gradient V‖ • (W1p.value u : ℝ → ℝ)) x‖ := by
      refine Eventually.of_forall fun x ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_norm]
      exact mul_le_mul_of_nonneg_right
        (abs_lineDeriv_le_of_lipschitzWith (w1InftyRep_lip V) x) (abs_nonneg _)
    have he := eLpNorm_mono_ae (p := 2) hm2 hpt
    rw [eLpNorm_const_smul ‖W1p.gradient V‖ (W1p.value u : ℝ → ℝ) 2 volume,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] at he
    have hu_enorm : eLpNorm (W1p.value u : ℝ → ℝ) 2 volume = ENNReal.ofReal ‖W1p.value u‖ := by
      calc eLpNorm (W1p.value u : ℝ → ℝ) 2 volume
          = eLpNorm (W1p.value u : ℝ → ℝ) 2 (volume.restrict (⊤ : Opens ℝ)) :=
            congrArg (fun μ : Measure ℝ ↦ eLpNorm (W1p.value u : ℝ → ℝ) 2 μ)
              restrict_top_volume_eq.symm
        _ = ‖W1p.value u‖ₑ := (Lp.eNorm_def _).symm
        _ = ENNReal.ofReal ‖W1p.value u‖ := (ofReal_norm _).symm
    rwa [hu_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)] at he
  have he_sum : eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
      lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume ≤
      ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖ + ‖W1p.gradient V‖ * ‖W1p.value u‖) := by
    calc eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
            lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume
        ≤ eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x) 2 volume +
            eLpNorm (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖) +
            ENNReal.ofReal (‖W1p.gradient V‖ * ‖W1p.value u‖) := add_le_add he1 he2
      _ = ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖ +
            ‖W1p.gradient V‖ * ‖W1p.value u‖) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_of_le_of_lt he_sum ENNReal.ofReal_lt_top),
    he_sum⟩

private def w1InftyMulH1 (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) : W1p (volume : Measure ℝ) ⊤ 2 :=
  let hv := (memLp_w1Infty_mul_value V u).1.mono_measure restrict_top_volume_eq.le
  let hg := (memLp_w1Infty_mul_deriv V u).1.mono_measure restrict_top_volume_eq.le
  have hu_line : HasWeakLineDerivOn volume ⊤ (W1p.value u : ℝ → ℝ) (W1p.gradient u : ℝ → ℝ) 1 := by
    refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply]
  have hprod_line := hu_line.lipschitzWith_smul (w1InftyRep_lip V)
  have hprod_fderiv : HasWeakFDerivOn volume ⊤
      (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x)
      (fun x : ℝ ↦ innerSL ℝ (w1InftyRep V x * W1p.gradient u x +
        lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x)) := by
    refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hv_eq : v = v • (1 : ℝ) := by simp
    rw [hv_eq]
    refine (hprod_line.smul_direction v).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [innerSL_apply_apply, smul_eq_mul]
    ring
  W1p.mk (hv.toLp _) (hg.toLp _)
    ((hprod_fderiv.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))

private lemma value_w1InftyMulH1 (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    W1p.value (w1InftyMulH1 V u) =
      ((memLp_w1Infty_mul_value V u).1.mono_measure restrict_top_volume_eq.le).toLp _ :=
  W1p.value_mk _ _ _

private lemma gradient_w1InftyMulH1 (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    W1p.gradient (w1InftyMulH1 V u) =
      ((memLp_w1Infty_mul_deriv V u).1.mono_measure restrict_top_volume_eq.le).toLp _ :=
  W1p.gradient_mk _ _ _

private lemma value_w1InftyMulH1_ae (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (W1p.value (w1InftyMulH1 V u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ w1InftyRep V x * W1p.value u x := by
  rw [value_w1InftyMulH1]
  exact (((memLp_w1Infty_mul_value V u).1.mono_measure
    restrict_top_volume_eq.le).coeFn_toLp).filter_mono (ae_mono restrict_top_volume_eq.ge)

private lemma gradient_w1InftyMulH1_ae (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (W1p.gradient (w1InftyMulH1 V u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
        lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x := by
  rw [gradient_w1InftyMulH1]
  exact (((memLp_w1Infty_mul_deriv V u).1.mono_measure
    restrict_top_volume_eq.le).coeFn_toLp).filter_mono (ae_mono restrict_top_volume_eq.ge)

private lemma norm_w1InftyMulH1_le (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖w1InftyMulH1 V u‖ ≤ 2 * (‖W1p.value V‖ + ‖W1p.gradient V‖) * ‖u‖ := by
  have hv : ‖W1p.value (w1InftyMulH1 V u)‖ ≤ ‖W1p.value V‖ * ‖W1p.value u‖ := by
    let hm := (memLp_w1Infty_mul_value V u).1.mono_measure restrict_top_volume_eq.le
    rw [value_w1InftyMulH1, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]
    have he : eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x) 2
        (volume.restrict (⊤ : Opens ℝ)) ≤ ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.value u‖) := by
      convert (memLp_w1Infty_mul_value V u).2 using 1
      exact congrArg
        (fun μ : Measure ℝ ↦ eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.value u x) 2 μ)
        restrict_top_volume_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hg : ‖W1p.gradient (w1InftyMulH1 V u)‖ ≤
      ‖W1p.value V‖ * ‖W1p.gradient u‖ + ‖W1p.gradient V‖ * ‖W1p.value u‖ := by
    let hm := (memLp_w1Infty_mul_deriv V u).1.mono_measure restrict_top_volume_eq.le
    rw [gradient_w1InftyMulH1, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]
    have he : eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
          lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2
        (volume.restrict (⊤ : Opens ℝ)) ≤
        ENNReal.ofReal (‖W1p.value V‖ * ‖W1p.gradient u‖ + ‖W1p.gradient V‖ * ‖W1p.value u‖) := by
      convert (memLp_w1Infty_mul_deriv V u).2 using 1
      exact congrArg
        (fun μ : Measure ℝ ↦
          eLpNorm (fun x : ℝ ↦ w1InftyRep V x * W1p.gradient u x +
            lineDeriv ℝ (w1InftyRep V) x 1 * W1p.value u x) 2 μ)
        restrict_top_volume_eq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsum := W1p.norm_le_norm_value_add_norm_gradient (w1InftyMulH1 V u)
  have hu1 := W1p.norm_value_le u
  have hu2 := W1p.norm_gradient_le u
  have hv_nn : 0 ≤ ‖W1p.value V‖ := norm_nonneg _
  have hg_nn : 0 ≤ ‖W1p.gradient V‖ := norm_nonneg _
  have h1 : ‖W1p.value V‖ * ‖W1p.value u‖ ≤ ‖W1p.value V‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hu1 hv_nn
  have h2 : ‖W1p.value V‖ * ‖W1p.gradient u‖ ≤ ‖W1p.value V‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hu2 hv_nn
  have h3 : ‖W1p.gradient V‖ * ‖W1p.value u‖ ≤ ‖W1p.gradient V‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hu1 hg_nn
  have h4 : ‖W1p.value V‖ * ‖u‖ + (‖W1p.value V‖ * ‖u‖ + ‖W1p.gradient V‖ * ‖u‖) ≤
      2 * (‖W1p.value V‖ + ‖W1p.gradient V‖) * ‖u‖ := by
    nlinarith [norm_nonneg (W1p.gradient V), norm_nonneg u]
  linarith

private lemma w1InftyMulH1_add (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u₁ u₂ : W1p (volume : Measure ℝ) ⊤ 2) :
    w1InftyMulH1 V (u₁ + u₂) = w1InftyMulH1 V u₁ + w1InftyMulH1 V u₂ := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w1InftyMulH1_ae V (u₁ + u₂)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w1InftyMulH1_ae V u₁).filter_mono (ae_mono restrict_top_volume_eq.le),
      (value_w1InftyMulH1_ae V u₂).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_add_ae (w1InftyMulH1 V u₁) (w1InftyMulH1 V u₂),
      W1p.value_add_ae u₁ u₂] with x h12 h1 h2 hadd hvadd
    rw [h12, hadd, Pi.add_apply, h1, h2, hvadd, Pi.add_apply]
    ring
  · have hg_add_12 : (W1p.gradient (u₁ + u₂) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        (W1p.gradient u₁ + W1p.gradient u₂ : ℝ → ℝ) := by
      rw [map_add]
      exact Lp.coeFn_add (W1p.gradient u₁) (W1p.gradient u₂)
    have hg_add_mul :
        (W1p.gradient (w1InftyMulH1 V u₁ + w1InftyMulH1 V u₂) : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)]
        (W1p.gradient (w1InftyMulH1 V u₁) + W1p.gradient (w1InftyMulH1 V u₂) : ℝ → ℝ) := by
      rw [map_add]
      exact Lp.coeFn_add (W1p.gradient (w1InftyMulH1 V u₁)) (W1p.gradient (w1InftyMulH1 V u₂))
    filter_upwards [(gradient_w1InftyMulH1_ae V (u₁ + u₂)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w1InftyMulH1_ae V u₁).filter_mono (ae_mono restrict_top_volume_eq.le),
      (gradient_w1InftyMulH1_ae V u₂).filter_mono (ae_mono restrict_top_volume_eq.le),
      hg_add_mul, W1p.value_add_ae u₁ u₂, hg_add_12] with x h12 h1 h2 hadd hvadd hgadd
    rw [h12, hadd, Pi.add_apply, h1, h2, hvadd, hgadd, Pi.add_apply, Pi.add_apply]
    ring

private lemma w1InftyMulH1_smul (V : W1p (volume : Measure ℝ) ⊤ ⊤) (c : ℝ)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    w1InftyMulH1 V (c • u) = c • w1InftyMulH1 V u := by
  apply W1p.ext <;> ext1
  · filter_upwards [(value_w1InftyMulH1_ae V (c • u)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (value_w1InftyMulH1_ae V u).filter_mono (ae_mono restrict_top_volume_eq.le),
      W1p.value_smul_ae c (w1InftyMulH1 V u),
      W1p.value_smul_ae c u] with x hc h1 hsmul hvsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1, hvsmul, Pi.smul_apply, smul_eq_mul]
    ring
  · have hg_smul_cu : (W1p.gradient (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        (c • W1p.gradient u : ℝ → ℝ) := by
      have heq : W1p.gradient (c • u) = c • W1p.gradient u := map_smul W1p.gradient c u
      rw [heq]
      exact Lp.coeFn_smul c (W1p.gradient u)
    have hg_smul_mul :
        (W1p.gradient (c • w1InftyMulH1 V u) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        (c • W1p.gradient (w1InftyMulH1 V u) : ℝ → ℝ) := by
      have heq : W1p.gradient (c • w1InftyMulH1 V u) = c • W1p.gradient (w1InftyMulH1 V u) :=
        map_smul W1p.gradient c (w1InftyMulH1 V u)
      rw [heq]
      exact Lp.coeFn_smul c (W1p.gradient (w1InftyMulH1 V u))
    filter_upwards [(gradient_w1InftyMulH1_ae V (c • u)).filter_mono
        (ae_mono restrict_top_volume_eq.le),
      (gradient_w1InftyMulH1_ae V u).filter_mono (ae_mono restrict_top_volume_eq.le),
      hg_smul_mul, W1p.value_smul_ae c u, hg_smul_cu] with x hc h1 hsmul hvsmul hgsmul
    rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1, hvsmul, hgsmul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

/-- Bounded linear multiplier operator $u \mapsto V u$ on $H^1(\mathbb{R})$ for
$V \in W^{1,\infty}(\mathbb{R})$. -/
def w1InftyMulH1L (V : W1p (volume : Measure ℝ) ⊤ ⊤) :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
  LinearMap.mkContinuous
    { toFun := w1InftyMulH1 V
      map_add' := w1InftyMulH1_add V
      map_smul' := w1InftyMulH1_smul V }
    (2 * (‖W1p.value V‖ + ‖W1p.gradient V‖))
    (norm_w1InftyMulH1_le V)

/-- Multiplication by the zero potential $V = 0$ is the zero operator on $H^1(\mathbb{R})$. -/
@[simp]
theorem w1InftyMulH1L_zero :
    w1InftyMulH1L (0 : W1p (volume : Measure ℝ) ⊤ ⊤) = 0 := by
  ext u : 2
  have hv0 : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ ⊤) = 0 := map_zero W1p.value
  have hg0 : W1p.gradient (0 : W1p (volume : Measure ℝ) ⊤ ⊤) = 0 := map_zero W1p.gradient
  have hnorm : ‖w1InftyMulH1L (0 : W1p (volume : Measure ℝ) ⊤ ⊤) u‖ ≤ 0 := by
    simp only [w1InftyMulH1L, LinearMap.mkContinuous_apply]
    refine (norm_w1InftyMulH1_le 0 u).trans_eq ?_
    simp [hv0, hg0]
  exact congrArg W1p.value (norm_le_zero_iff.mp hnorm)

/-- Almost-everywhere $L^2(\mathbb{R})$ value of `w1InftyMulH1L V u`. -/
theorem h1ValueL_w1InftyMulH1L_ae (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (TauCeti.h1ValueL (w1InftyMulH1L V u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ W1p.value V x * TauCeti.h1ValueL u x := by
  filter_upwards [value_w1InftyMulH1_ae V u, w1InftyRep_ae V] with x hx hV
  rw [coeFn_h1ValueL, coeFn_h1ValueL]
  simp only [w1InftyMulH1L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx, hV]

/-- Almost-everywhere weak derivative of `w1InftyMulH1L V u`. -/
theorem h1DerivL_w1InftyMulH1L_ae (V : W1p (volume : Measure ℝ) ⊤ ⊤)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (TauCeti.h1DerivL (w1InftyMulH1L V u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦
        W1p.value V x * TauCeti.h1DerivL u x + W1p.gradient V x * TauCeti.h1ValueL u x := by
  have hline_V : HasWeakLineDerivOn volume ⊤ (W1p.value V : ℝ → ℝ) (W1p.gradient V : ℝ → ℝ) 1 := by
    refine ((W1p.hasWeakFDerivOn V).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply]
  have hline_rep : HasWeakLineDerivOn volume ⊤ (w1InftyRep V) (W1p.gradient V : ℝ → ℝ) 1 :=
    hline_V.congr_ae ((w1InftyRep_ae V).filter_mono (ae_mono restrict_top_volume_eq.le))
  have hweak : HasWeakLineDerivOn volume ⊤ (w1InftyRep V)
      (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1) 1 := by
    refine (w1InftyRep_lip V).locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn ?_
    filter_upwards [(w1InftyRep_lip V).ae_lineDifferentiableAt (μ := volume) 1] with x hx _
    exact hx.hasLineDerivAt
  have hld_ae : (fun x : ℝ ↦ lineDeriv ℝ (w1InftyRep V) x 1) =ᵐ[volume]
      (W1p.gradient V : ℝ → ℝ) :=
    (hweak.ae_eq hline_rep).filter_mono (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [gradient_w1InftyMulH1_ae V u, w1InftyRep_ae V, hld_ae] with x hx hV hld
  rw [coeFn_h1DerivL, coeFn_h1DerivL, coeFn_h1ValueL]
  simp only [w1InftyMulH1L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx, hV, hld]

/-- Operator norm bound $\|u \mapsto V u\|_{\mathcal{L}(H^1(\mathbb{R}))} \le
2(\|V\|_{L^\infty(\mathbb{R})} + \|V'\|_{L^\infty(\mathbb{R})})$. -/
theorem norm_w1InftyMulH1L_le (V : W1p (volume : Measure ℝ) ⊤ ⊤) :
    ‖w1InftyMulH1L V‖ ≤ 2 * (‖W1p.value V‖ + ‖W1p.gradient V‖) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ norm_w1InftyMulH1_le V u

/-- Faithfulness of the $W^{1,\infty}(\mathbb{R})$ multiplier action on $H^1(\mathbb{R})$:
if $V \ne 0$, then the multiplication operator $u \mapsto V u$ is nonzero (and hence has strictly
positive operator norm). -/
theorem w1InftyMulH1L_ne_zero_of_ne_zero {V : W1p (volume : Measure ℝ) ⊤ ⊤} (hV : V ≠ 0) :
    w1InftyMulH1L V ≠ 0 := by
  intro hop
  have hrep_zero : ∀ x : ℝ, w1InftyRep V x = 0 := by
    intro a
    by_contra ha
    obtain ⟨e, he_eval⟩ :
        ∃ e : W1p (volume : Measure ℝ) ⊤ 2, ∀ x : ℝ, realLineEval e x = Real.exp (-|x - a|) :=
      ⟨realLineExp a 1 zero_lt_one, fun x ↦ by
        simpa using realLineEval_realLineExp a 1 zero_lt_one x⟩
    have he0 : w1InftyMulH1L V e = 0 := by
      rw [hop]
      exact zero_apply e
    have hmul_eq : w1InftyMulH1 V e = 0 := by
      simpa only [w1InftyMulH1L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        using he0
    have hval_e : W1p.value (w1InftyMulH1 V e) = 0 := by
      rw [hmul_eq, map_zero]
    have hae : (fun x : ℝ ↦ w1InftyRep V x * W1p.value e x) =ᵐ[volume] 0 := by
      have hz_top : (W1p.value (w1InftyMulH1 V e) : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)] 0 := by
        rw [hval_e]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
      filter_upwards [value_w1InftyMulH1_ae V e,
        hz_top.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx hz
      rw [← hx]
      exact hz
    have hmul_zero : ∀ᵐ x ∂volume, w1InftyRep V x * Real.exp (-|x - a|) = 0 := by
      filter_upwards [hae, value_ae_eq_realLineEval e] with x hx hev
      rw [← he_eval x, ← hev]
      exact hx
    have hV_ae : ∀ᵐ x ∂volume, w1InftyRep V x = 0 := by
      filter_upwards [hmul_zero] with x hx
      exact (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'
    have hopen : IsOpen {x : ℝ | w1InftyRep V x ≠ 0} :=
      isOpen_ne_fun (w1InftyRep_lip V).continuous continuous_const
    have hpos : 0 < volume {x : ℝ | w1InftyRep V x ≠ 0} := hopen.measure_pos volume ⟨a, ha⟩
    have hnull : volume {x : ℝ | w1InftyRep V x ≠ 0} = 0 := by
      rw [ae_iff] at hV_ae
      simpa using hV_ae
    exact hpos.ne' hnull
  have hval_zero : W1p.value V = W1p.value 0 := by
    ext1
    have hz0 : (W1p.value (0 : W1p (volume : Measure ℝ) ⊤ ⊤) : ℝ → ℝ) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)] 0 := by
      have hv0 : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ ⊤) = 0 := map_zero W1p.value
      rw [hv0]
      exact Lp.coeFn_zero ℝ ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
    filter_upwards [(w1InftyRep_ae V).filter_mono (ae_mono restrict_top_volume_eq.le), hz0]
      with x hx hz
    rw [hx, hrep_zero x, hz]
    rfl
  exact hV (W1p.ext_value hval_zero)

/-! ### Section 2: Explicit Whole-Line FTC Constructors for $W^{1,1}$ and $W^{1,\infty}$ -/

private lemma hasWeakFDerivOn_of_realLineFTC_locallyIntegrable {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_loc : LocallyIntegrable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    HasWeakFDerivOn volume ⊤ f (fun x : ℝ ↦ innerSL ℝ (g x)) := by
  have hline : HasWeakLineDerivOn volume ⊤ f g 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hf_cont.locallyIntegrable.locallyIntegrableOn _,
        hg_loc.locallyIntegrableOn _, fun φ ↦ ?_⟩
    obtain ⟨m, hm⟩ := φ.hasCompactSupport.bddBelow
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    let A : ℝ := m - 1
    let B : ℝ := M + 1
    have hweakAB : HasWeakLineDerivOn volume ⟨Ioo A B, isOpen_Ioo⟩ f g 1 := by
      have hg_int : IntegrableOn g (Ioo A B) volume :=
        (hg_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
      refine (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo A B, isOpen_Ioo⟩) (v := 1)
          (f A)).add (hasWeakLineDerivOn_intervalIntegral_left hg_int)).congr_ae ?_).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add g))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [Pi.add_apply]; linarith [hftc A t ht.1.le]
    exact hweakAB.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x hx ↦
        ⟨by dsimp only [A]; linarith [hm hx], by dsimp only [B]; linarith [hM hx]⟩⟩
  refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v

/-- Whole-line fundamental theorem of calculus constructor for $W^{1,1}(\mathbb{R})$: given
continuous $f \in L^1(\mathbb{R})$ and $g \in L^1(\mathbb{R})$ with
$f(b) - f(a) = \int_a^b g(t)\,dt$ for all $a \le b$, construct the corresponding element of
$W^{1,1}(\mathbb{R})$. -/
def ofRealLineW11 {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    W1p (volume : Measure ℝ) ⊤ 1 :=
  have hf_lp : MemLp f 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    exact memLp_one_iff_integrable.mpr hf_int
  have hg_lp : MemLp g 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    exact memLp_one_iff_integrable.mpr hg_int
  W1p.mk (hf_lp.toLp f) (hg_lp.toLp g)
    (((hasWeakFDerivOn_of_realLineFTC_locallyIntegrable hf_cont
        hg_int.locallyIntegrable hftc).congr_ae
      hf_lp.coeFn_toLp.symm).congr_ae_deriv (hg_lp.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

/-- Almost-everywhere value of `ofRealLineW11`. -/
theorem value_ofRealLineW11_ae {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (W1p.value (ofRealLineW11 hf_cont hf_int hg_int hftc) : ℝ → ℝ) =ᵐ[volume] f := by
  have hf_lp : MemLp f 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    exact memLp_one_iff_integrable.mpr hf_int
  dsimp only [ofRealLineW11]
  rw [W1p.value_mk]
  exact hf_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Almost-everywhere weak derivative of `ofRealLineW11`. -/
theorem gradient_ofRealLineW11_ae {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (W1p.gradient (ofRealLineW11 hf_cont hf_int hg_int hftc) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg_lp : MemLp g 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    exact memLp_one_iff_integrable.mpr hg_int
  dsimp only [ofRealLineW11]
  rw [W1p.gradient_mk]
  exact hg_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Whole-line fundamental theorem of calculus constructor for $W^{1,\infty}(\mathbb{R})$: given
continuous bounded $f$ and measurable bounded $g$ with $f(b) - f(a) = \int_a^b g(t)\,dt$ for all
$a \le b$, construct the corresponding element of $W^{1,\infty}(\mathbb{R})$. -/
def ofRealLineW1Infty {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ A : ℝ, ∀ x : ℝ, |f x| ≤ A) (hg_bdd : ∃ B : ℝ, ∀ x : ℝ, |g x| ≤ B)
    (hg_meas : AEStronglyMeasurable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    W1p (volume : Measure ℝ) ⊤ ⊤ :=
  have hf_lp : MemLp f ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    rcases hf_bdd with ⟨A, hA⟩
    exact memLp_top_of_bound hf_cont.aestronglyMeasurable A
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hA x)
  have hg_lp : MemLp g ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    rcases hg_bdd with ⟨B, hB⟩
    exact memLp_top_of_bound hg_meas B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hg_loc : LocallyIntegrable g volume := by
    have hg_top : MemLp g ∞ volume := by rwa [restrict_top_volume_eq] at hg_lp
    exact hg_top.locallyIntegrable (by norm_num)
  W1p.mk (hf_lp.toLp f) (hg_lp.toLp g)
    (((hasWeakFDerivOn_of_realLineFTC_locallyIntegrable hf_cont hg_loc hftc).congr_ae
      hf_lp.coeFn_toLp.symm).congr_ae_deriv (hg_lp.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only; rw [hx]))

/-- Almost-everywhere value of `ofRealLineW1Infty`. -/
theorem value_ofRealLineW1Infty_ae {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ A : ℝ, ∀ x : ℝ, |f x| ≤ A) (hg_bdd : ∃ B : ℝ, ∀ x : ℝ, |g x| ≤ B)
    (hg_meas : AEStronglyMeasurable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (W1p.value (ofRealLineW1Infty hf_cont hf_bdd hg_bdd hg_meas hftc) : ℝ → ℝ) =ᵐ[volume] f := by
  have hf_lp : MemLp f ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    rcases hf_bdd with ⟨A, hA⟩
    exact memLp_top_of_bound hf_cont.aestronglyMeasurable A
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hA x)
  dsimp only [ofRealLineW1Infty]
  rw [W1p.value_mk]
  exact hf_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

/-- Almost-everywhere weak derivative of `ofRealLineW1Infty`. -/
theorem gradient_ofRealLineW1Infty_ae {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ A : ℝ, ∀ x : ℝ, |f x| ≤ A) (hg_bdd : ∃ B : ℝ, ∀ x : ℝ, |g x| ≤ B)
    (hg_meas : AEStronglyMeasurable g volume)
    (hftc : ∀ a b : ℝ, a ≤ b → f b - f a = ∫ t in a..b, g t) :
    (W1p.gradient (ofRealLineW1Infty hf_cont hf_bdd hg_bdd hg_meas hftc) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg_lp : MemLp g ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [restrict_top_volume_eq]
    rcases hg_bdd with ⟨B, hB⟩
    exact memLp_top_of_bound hg_meas B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  dsimp only [ofRealLineW1Infty]
  rw [W1p.gradient_mk]
  exact hg_lp.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)

end TauCeti.W1p
