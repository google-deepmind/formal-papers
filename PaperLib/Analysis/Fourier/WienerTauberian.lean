/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Wiener's $L^1(\mathbb{R})$ Tauberian Theorem and Ideal Density

This module establishes Wiener's $L^1(\mathbb{R})$ ideal-density theorem and Tauberian uniqueness
theorems for $K \in L^1(\mathbb{R}, \mathbb{C})$ with nowhere-vanishing Fourier transform
$\widehat{K}(\xi) \neq 0$, proved under standard Lean axioms.

* Ideal density (`Integrable.exists_integral_norm_convolution_sub_lt_of_fourier_ne_zero`,
  `Integrable.exists_integral_norm_sum_translate_sub_lt_of_fourier_ne_zero`): $\{K \star g\}$ and
  finite linear combinations of translates of $K$ are dense in $L^1(\mathbb{R})$.
* Tauberian uniqueness (`Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_of_fourier_ne_zero`,
  `Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_of_norm_le`,
  `Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero`,
  `Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_real`), Gaussian witness
  (`gaussian_ae_eq_zero_of_integral_sub_mul_eq_zero`), and vanishing-transform counterexample
  (`exists_integrable_fourier_zero_and_const_one_convolution_zero`).

References: N. Wiener, Ann. of Math. **33** (1932), 1–100, doi:10.2307/1968102; H. R. Pitt, Proc.
London Math. Soc. **44** (1938), 243–288, doi:10.1112/plms/s2-44.4.243; J. Korevaar, *Tauberian
Theory*, Springer, 2004, doi:10.1007/978-3-662-10225-1; Y. Katznelson, CUP, 2004,
doi:10.1017/cbo9781139165372; W. Rudin, Wiley, 1990, doi:10.1002/9781118165621.

## References

* Benito J. González, Emilio R. Negrín, *A new equivalence to the Riemann Hypothesis by means of
  the Salem integral equation*, arXiv:2604.15396 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ContDiff Convolution FourierTransform SchwartzMap

namespace MeasureTheory

private lemma real_inner_eq (x y : ℝ) : inner ℝ x y = x * y := by
  simp [RCLike.inner_apply, mul_comm]

private lemma bddAbove_norm_of_bdd {f : ℝ → ℂ} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    BddAbove (Set.range fun x ↦ ‖f x‖) := ⟨M, Set.forall_mem_range.mpr hM⟩

private lemma integrable_fun_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integral_fun_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (by simp)) (integrable_fun_sum s fun i hi ↦ hf i (by simp [hi])),
        ih fun i hi ↦ hf i (by simp [hi])]

private lemma continuous_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

section SmoothBumps

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩

private def unitBumpComplex (x : ℝ) : ℂ := (unitBump x : ℂ)

private lemma contDiff_unitBumpComplex : ContDiff ℝ ∞ unitBumpComplex :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

private lemma hasCompactSupport_unitBumpComplex : HasCompactSupport unitBumpComplex :=
  unitBump.hasCompactSupport.comp_left Complex.ofReal_zero

private def unitBumpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_unitBumpComplex.toSchwartzMap contDiff_unitBumpComplex

private lemma unitBumpSchwartz_eq_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    unitBumpSchwartz x = 1 := by
  have hx' : x ∈ Metric.closedBall (0 : ℝ) unitBump.rIn := by
    simpa [unitBump, Real.dist_eq] using hx
  simp [unitBumpSchwartz, HasCompactSupport.toSchwartzMap_toFun, unitBumpComplex,
    unitBump.one_of_mem_closedBall hx']

private lemma fourier_fourierInv_schwartz (f : 𝓢(ℝ, ℂ)) : 𝓕 (𝓕⁻ (f : ℝ → ℂ)) = (f : ℝ → ℂ) :=
  Continuous.fourier_fourierInv_eq f.continuous f.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)

private lemma fourierInv_fourier_schwartz (f : 𝓢(ℝ, ℂ)) : 𝓕⁻ (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) :=
  Continuous.fourierInv_fourier_eq f.continuous f.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)

private def tauSchwartz : 𝓢(ℝ, ℂ) := 𝓕⁻ unitBumpSchwartz

private lemma fourier_tauSchwartz : 𝓕 (tauSchwartz : ℝ → ℂ) = (unitBumpSchwartz : ℝ → ℂ) := by
  simpa only [tauSchwartz, SchwartzMap.fourierInv_coe] using fourier_fourierInv_schwartz _

private lemma integral_tauSchwartz : ∫ x : ℝ, (tauSchwartz x : ℂ) = 1 := by
  have h0 : 𝓕 (tauSchwartz : ℝ → ℂ) 0 = ∫ x : ℝ, (tauSchwartz x : ℂ) := by simp [Real.fourier_eq]
  rw [← h0, fourier_tauSchwartz]; exact unitBumpSchwartz_eq_one_of_abs_le_one (by norm_num)

private lemma integral_unitBump_pos : 0 < ∫ x : ℝ, unitBump x := by
  have hle : ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) ≤ ∫ x in Icc (0 : ℝ) 1, unitBump x :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      unitBump.continuous.integrableOn_Icc measurableSet_Icc fun x hx ↦
        (unitBump.one_of_mem_closedBall (by
          simpa [Metric.mem_closedBall, dist_zero_right, unitBump, abs_of_nonneg hx.1] using
            hx.2)).symm.le
  have hsub : ∫ x in Icc (0 : ℝ) 1, unitBump x ≤ ∫ x : ℝ, unitBump x := setIntegral_le_integral
    (unitBump.continuous.integrable_of_hasCompactSupport unitBump.hasCompactSupport)
    (.of_forall unitBump.nonneg')
  linarith [hle, hsub, show ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) = 1 from by simp]

private def unitBumpNormed (x : ℝ) : ℂ := ((∫ t : ℝ, unitBump t)⁻¹ : ℝ) • unitBumpComplex x

private lemma contDiff_unitBumpNormed : ContDiff ℝ ∞ unitBumpNormed :=
  contDiff_unitBumpComplex.const_smul _

private lemma integrable_unitBumpNormed : Integrable unitBumpNormed volume :=
  contDiff_unitBumpNormed.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_unitBumpComplex.comp_left (smul_zero _))

private lemma integral_unitBumpNormed : ∫ x : ℝ, unitBumpNormed x = 1 := by
  have hreal : ∫ x : ℝ, (unitBump x : ℂ) = ((∫ x : ℝ, unitBump x : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm
      (unitBump.continuous.integrable_of_hasCompactSupport unitBump.hasCompactSupport)
  rw [show ∫ x : ℝ, unitBumpNormed x = ((∫ t : ℝ, unitBump t)⁻¹ : ℝ) •
      ∫ x : ℝ, (unitBump x : ℂ) by
    simpa [unitBumpNormed, unitBumpComplex] using
      integral_smul ((∫ t : ℝ, unitBump t)⁻¹ : ℝ) unitBumpComplex,
    hreal, Complex.real_smul]
  norm_cast; exact inv_mul_cancel₀ integral_unitBump_pos.ne'

private lemma bdd_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M :=
  ⟨‖f.toBoundedContinuousFunction‖, fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x⟩

private lemma norm_unitBumpComplex_le_one (x : ℝ) : ‖unitBumpComplex x‖ ≤ 1 := by
  simpa [unitBumpComplex, Complex.norm_real, Real.norm_of_nonneg (unitBump.nonneg' x)] using
    unitBump.le_one (x := x)

private lemma hasCompactSupport_unitBump_div {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun x : ℝ ↦ unitBumpComplex (x / r)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2 * r) (b := 2 * r)) fun x hx ↦ ?_
  have hlt : |x / r| < 2 := by
    by_contra hge; rw [not_lt] at hge
    have h0 : unitBump (x / r) = 0 :=
      unitBump.zero_of_le_dist (by simpa [unitBump, Real.dist_eq, abs_div] using hge)
    exact Function.mem_support.mp hx (by simp [unitBumpComplex, h0])
  have habs : |x| ≤ 2 * r := (div_le_iff₀ hr).mp (by simpa [abs_div, abs_of_pos hr] using hlt.le)
  exact abs_le.mp habs |>.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)

end SmoothBumps

section ConvolutionToolbox

private lemma integrable_mul_convolution {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) volume :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg

private lemma integral_norm_convolution_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x : ℝ, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖ ≤
      (∫ y : ℝ, ‖f y‖) * (∫ z : ℝ, ‖g z‖) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  calc ∫ x : ℝ, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖
      ≤ ∫ x : ℝ, ∫ y : ℝ, ‖f y‖ * ‖g (x - y)‖ :=
        integral_mono (integrable_mul_convolution hf hg).norm hprod.integral_prod_left fun x ↦ by
          simpa only [convolution, ContinuousLinearMap.mul_apply', norm_mul] using
            norm_integral_le_integral_norm fun y ↦ (ContinuousLinearMap.mul ℂ ℂ) (f y) (g (x - y))
    _ = ∫ y : ℝ, ∫ x : ℝ, ‖f y‖ * ‖g (x - y)‖ := integral_integral_swap hprod
    _ = ∫ y : ℝ, ‖f y‖ * ∫ z : ℝ, ‖g z‖ := integral_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ ‖g z‖) y])
    _ = (∫ y : ℝ, ‖f y‖) * (∫ z : ℝ, ‖g z‖) := integral_mul_const _ _

private lemma convolution_exists_of_integrable_of_bdd {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) : ConvolutionExists f g (ContinuousLinearMap.mul ℂ ℂ) volume := fun x ↦
  Integrable.mono' (hf.norm.const_mul M) (hf.aestronglyMeasurable.mul
    (hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)))
    (.of_forall fun t ↦ by
      dsimp only [ContinuousLinearMap.mul_apply']; rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (x - t)) (norm_nonneg _))

private lemma norm_convolution_le_of_bdd {f g : ℝ → ℂ} (hf : Integrable f volume) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (x : ℝ) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖ ≤ M * ∫ y : ℝ, ‖f y‖ := by
  simp only [convolution, ContinuousLinearMap.mul_apply']
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hf.norm.const_mul M)
      (.of_forall fun y ↦ by
        dsimp only; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM (x - y)) (norm_nonneg _))).trans_eq
      (integral_const_mul _ _)

private lemma convolution_mul_symm (f g : ℝ → ℂ) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g = g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f :=
  MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ mul_comm _ _)

private lemma convolution_mul_sub_right {f g₁ g₂ : ℝ → ℂ}
    (h₁ : ConvolutionExists f g₁ (ContinuousLinearMap.mul ℂ ℂ) volume)
    (h₂ : ConvolutionExists f g₂ (ContinuousLinearMap.mul ℂ ℂ) volume) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g₁ - g₂) =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₁ -
        f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₂ := by
  ext x; simp only [convolution, ContinuousLinearMap.mul_apply', Pi.sub_apply, mul_sub]
  exact integral_sub (h₁ x) (h₂ x)

private lemma convolution_mul_finset_sum_right {ι : Type*} (s : Finset ι) (f : ℝ → ℂ)
    (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, ConvolutionExists f (g i) (ContinuousLinearMap.mul ℂ ℂ) volume) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun x : ℝ ↦ ∑ i ∈ s, g i x) =
      fun x : ℝ ↦ ∑ i ∈ s, (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g i) x := by
  ext x; simp only [convolution, ContinuousLinearMap.mul_apply', Finset.mul_sum]
  exact integral_fun_sum s (fun i t ↦ f t * g i (x - t)) fun i hi ↦ hg i hi x

private lemma convolution_mul_smul_right (c : ℂ) (f g : ℝ → ℂ) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (c • g) =
      c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) := by
  ext x; simp only [convolution, ContinuousLinearMap.mul_apply', Pi.smul_apply, smul_eq_mul]
  rw [show (fun t : ℝ ↦ f t * (c * g (x - t))) = fun t : ℝ ↦ c * (f t * g (x - t)) from
    funext fun _ ↦ by ring, integral_const_mul]

private lemma convolution_mul_assoc_of_bdd {f g h : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume)
    {Mg Mh : ℝ} (hgM : ∀ x, ‖g x‖ ≤ Mg) (hhM : ∀ x, ‖h x‖ ≤ Mh) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) := by
  ext x₀
  have hfg : ∀ᵐ y ∂volume, ConvolutionExistsAt f g y (ContinuousLinearMap.mul ℂ ℂ) volume :=
    .of_forall (convolution_exists_of_integrable_of_bdd hf hg.aestronglyMeasurable hgM)
  have hgk : ∀ᵐ x ∂volume, ConvolutionExistsAt (fun t ↦ ‖g t‖) (fun t ↦ ‖h t‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    .of_forall fun x ↦ Integrable.mono' (hg.norm.const_mul Mh)
      (hg.norm.aestronglyMeasurable.mul (hh.norm.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x))) (.of_forall fun t ↦ by
        dsimp only [ContinuousLinearMap.mul_apply']
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hhM (x - t)) (norm_nonneg _))
  have hconv_int := hg.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hh.norm
  have hconv_bdd : ∀ x, ‖((fun t ↦ ‖g t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun t ↦ ‖h t‖)) x‖ ≤ Mh * ∫ y : ℝ, ‖g y‖ := fun x ↦ by
    simp only [convolution, ContinuousLinearMap.mul_apply']
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hg.norm.const_mul Mh) (.of_forall fun y ↦ by
        dsimp only; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hhM (x - y)) (norm_nonneg _))).trans_eq
      (integral_const_mul _ _)
  have hfgk : ConvolutionExistsAt (fun t ↦ ‖f t‖)
      ((fun t ↦ ‖g t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t ↦ ‖h t‖)) x₀
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Integrable.mono' (hf.norm.const_mul (Mh * ∫ y : ℝ, ‖g y‖))
      (hf.norm.aestronglyMeasurable.mul (hconv_int.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x₀))) (.of_forall fun t ↦ by
        dsimp only [ContinuousLinearMap.mul_apply']; rw [norm_mul, norm_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (hconv_bdd (x₀ - t)) (norm_nonneg _))
  exact MeasureTheory.convolution_assoc (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
    (fun _ _ _ ↦ mul_assoc _ _ _) hf.aestronglyMeasurable hg.aestronglyMeasurable
    hh.aestronglyMeasurable hfg hgk hfgk

private lemma integral_convolution_mul_eq_zero {G K ϕ : ℝ → ℂ}
    (hG : Integrable G volume) (hK : Integrable K volume)
    (hϕ_meas : AEStronglyMeasurable ϕ volume) {M : ℝ} (hϕ_ae : ∀ᵐ u ∂volume, ‖ϕ u‖ ≤ M)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, K (u - v) * ϕ u = 0) :
    ∫ u : ℝ, (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) u * ϕ u = 0 := by
  have hshear : Integrable (fun p : ℝ × ℝ ↦ G p.2 * K (p.1 - p.2)) (volume.prod volume) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      hG.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK
  have hbd : Integrable (fun p : ℝ × ℝ ↦ M * (‖G p.2‖ * ‖K (p.1 - p.2)‖))
      (volume.prod volume) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      (hG.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK.norm).const_mul M
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ G p.2 * K (p.1 - p.2) * ϕ p.1)
      (volume.prod volume) := by
    refine Integrable.mono' hbd (hshear.aestronglyMeasurable.mul
      (hϕ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hϕ_ae] with p hp
    rw [norm_mul, norm_mul, mul_comm (‖G p.2‖ * ‖K (p.1 - p.2)‖)]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc ∫ u : ℝ, (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) u * ϕ u
      = ∫ u : ℝ, (∫ w : ℝ, G w * K (u - w)) * ϕ u := by simp [MeasureTheory.convolution_def]
    _ = ∫ u : ℝ, ∫ w : ℝ, G w * K (u - w) * ϕ u :=
        integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [← integral_mul_const])
    _ = ∫ w : ℝ, ∫ u : ℝ, G w * K (u - w) * ϕ u := integral_integral_swap hprod_int
    _ = ∫ w : ℝ, G w * ∫ u : ℝ, K (u - w) * ϕ u := integral_congr_ae (.of_forall fun w ↦ by
        simp_rw [mul_assoc]; rw [integral_const_mul])
    _ = 0 := by simp [hconv]

end ConvolutionToolbox

section ApproximateIdentity

private lemma integral_norm_translate_sub_le {f : ℝ → ℂ} (hf : Integrable f volume) (u : ℝ) :
    ∫ x : ℝ, ‖f (x - u) - f x‖ ≤ 2 * ∫ x : ℝ, ‖f x‖ := by
  calc ∫ x : ℝ, ‖f (x - u) - f x‖
      ≤ ∫ x : ℝ, (‖f (x - u)‖ + ‖f x‖) :=
        integral_mono ((hf.comp_sub_right u).sub hf).norm
          ((hf.comp_sub_right u).norm.add hf.norm) fun _ ↦ norm_sub_le _ _
    _ = (∫ x : ℝ, ‖f (x - u)‖) + ∫ x : ℝ, ‖f x‖ := integral_add (hf.comp_sub_right u).norm hf.norm
    _ = 2 * ∫ x : ℝ, ‖f x‖ := by rw [integral_sub_right_eq_self (fun z ↦ ‖f z‖) u]; ring

private lemma tendsto_integral_norm_dilate_convolution_sub {k : ℝ → ℂ}
    (hk_int : Integrable k volume) (hk_one : ∫ x : ℝ, k x = 1) {f : ℝ → ℂ}
    (hf : Integrable f volume) :
    Tendsto (fun R : ℝ ↦
        ∫ x : ℝ, ‖((fun y ↦ (R : ℂ) * k (R * y)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x -
          f x‖) atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun R ↦ ∫ u : ℝ, ‖k u‖ * ∫ x : ℝ, ‖f (x - u / R) - f x‖
  have hbound_le : ∀ᶠ R : ℝ in atTop,
      ∫ x : ℝ, ‖((fun y ↦ (R : ℂ) * k (R * y)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x -
        f x‖ ≤ bound R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    let kR : ℝ → ℂ := fun y ↦ (R : ℂ) * k (R * y)
    have hkR_int : Integrable kR volume := (hk_int.comp_mul_left' hR.ne').const_mul (R : ℂ)
    have hkR_one : ∫ y : ℝ, kR y = 1 := by
      have hsub : ∫ y : ℝ, k (R * y) = R⁻¹ • ∫ u : ℝ, k u := by
        simpa [abs_of_pos (inv_pos.mpr hR)] using Measure.integral_comp_mul_left k R
      rw [integral_const_mul, hsub, Complex.real_smul, hk_one, mul_one]
      norm_cast; exact mul_inv_cancel₀ hR.ne'
    have hpt_ae : ∀ᵐ x ∂volume, ‖(kR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x - f x‖ ≤
        ∫ y : ℝ, ‖kR y‖ * ‖f (x - y) - f x‖ := by
      filter_upwards
        [(hkR_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).prod_right_ae] with x hx
      have hsub_eq : (kR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x - f x =
          ∫ y : ℝ, kR y * (f (x - y) - f x) := by
        simp only [convolution, ContinuousLinearMap.mul_apply'] at hx ⊢
        conv_lhs => rhs; rw [show f x = ∫ y : ℝ, kR y * f x from by
          rw [integral_mul_const, hkR_one, one_mul]]
        rw [← integral_sub hx (hkR_int.mul_const (f x))]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hsub_eq]
      simpa [norm_mul] using norm_integral_le_integral_norm fun y ↦ kR y * (f (x - y) - f x)
    have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ ‖kR p.2‖ * ‖f (p.1 - p.2) - f p.1‖)
        (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ ‖kR p.2‖ * ‖f (p.1 - p.2)‖) (volume.prod volume) := by
        simpa [ContinuousLinearMap.mul_apply'] using
          hkR_int.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.norm
      have h2 : Integrable (fun p : ℝ × ℝ ↦ ‖kR p.2‖ * ‖f p.1‖) (volume.prod volume) := by
        simpa [mul_comm] using hf.norm.mul_prod hkR_int.norm
      have haes1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2)) (volume.prod volume) := by
        simpa [ContinuousLinearMap.mul_apply', one_mul] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℂ))
            volume).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable
      have hmeas := (hkR_int.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        (haes1.sub (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).norm
      refine Integrable.mono' (h1.add h2) hmeas (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      dsimp only [Pi.add_apply]
      nlinarith [norm_sub_le (f (p.1 - p.2)) (f p.1), norm_nonneg (kR p.2)]
    have hcalc : ∫ x : ℝ, ‖(kR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x - f x‖ ≤
        ∫ y : ℝ, ‖kR y‖ * ∫ x : ℝ, ‖f (x - y) - f x‖ := by
      calc ∫ x : ℝ, ‖(kR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x - f x‖
          ≤ ∫ x : ℝ, ∫ y : ℝ, ‖kR y‖ * ‖f (x - y) - f x‖ :=
            integral_mono_ae ((integrable_mul_convolution hkR_int hf).sub hf).norm
              hprod_bound.integral_prod_left hpt_ae
        _ = ∫ y : ℝ, ∫ x : ℝ, ‖kR y‖ * ‖f (x - y) - f x‖ := integral_integral_swap hprod_bound
        _ = ∫ y : ℝ, ‖kR y‖ * ∫ x : ℝ, ‖f (x - y) - f x‖ :=
            integral_congr_ae (.of_forall fun y ↦ integral_const_mul _ _)
    refine hcalc.trans_eq ?_
    simp_rw [show ∀ y : ℝ, ‖kR y‖ = R * ‖k (R * y)‖ from fun y ↦ by
      simp [kR, Complex.norm_real, Real.norm_of_nonneg hR.le]]
    let g : ℝ → ℝ := fun u ↦ ‖k u‖ * ∫ x : ℝ, ‖f (x - u / R) - f x‖
    simp_rw [show ∀ y : ℝ, R * ‖k (R * y)‖ * ∫ x : ℝ, ‖f (x - y) - f x‖ = R * g (R * y) from
      fun y ↦ by simp only [g, mul_div_cancel_left₀ _ hR.ne']; ring, integral_const_mul]
    rw [Measure.integral_comp_mul_left g R, abs_of_pos (inv_pos.mpr hR), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    let F : ℝ → ℝ → ℝ := fun R u ↦ ‖k u‖ * ∫ x : ℝ, ‖f (x - u / R) - f x‖
    have hcont : Continuous (fun u : ℝ ↦ ∫ x : ℝ, ‖f (x - u) - f x‖) := by
      simpa using hf.continuous_integral_norm_translate_sub 0
    have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) volume :=
      .of_forall fun R ↦ hk_int.norm.aestronglyMeasurable.mul
        (hcont.comp (continuous_id.div_const R)).aestronglyMeasurable
    have hF_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ u ∂volume, ‖F R u‖ ≤ (2 * ∫ x : ℝ, ‖f x‖) * ‖k u‖ :=
      .of_forall fun R ↦ .of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (integral_nonneg fun _ ↦ norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (integral_norm_translate_sub_le hf (u / R)) (norm_nonneg _)
    have hF_lim : ∀ᵐ u ∂volume, Tendsto (fun R : ℝ ↦ F R u) atTop (𝓝 0) := .of_forall fun u ↦ by
      have hsub_lim : Tendsto (fun R : ℝ ↦ ∫ x : ℝ, ‖f (x - u / R) - f x‖) atTop (𝓝 0) := by
        simpa using hf.tendsto_integral_norm_translate_sub
          (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop atTop))
      simpa [F, mul_zero] using tendsto_const_nhds.mul hsub_lim
    simpa [bound, F] using tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (2 * ∫ x : ℝ, ‖f x‖) * ‖k u‖) hF_meas hF_bound (hk_int.norm.const_mul _) hF_lim
  exact squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    hbound_le hbound_lim

private def modDilTau (ξ₀ r x : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * (x * ξ₀)) * Complex.I) * ((r : ℂ) * tauSchwartz (r * x))

private lemma continuous_modDilTau (ξ₀ r : ℝ) : Continuous (modDilTau ξ₀ r) := by
  unfold modDilTau; fun_prop

private lemma integrable_modDilTau (ξ₀ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Integrable (modDilTau ξ₀ r) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (r : ℂ) * tauSchwartz (r * x)) volume :=
    ((tauSchwartz.integrable : Integrable (tauSchwartz : ℝ → ℂ) volume).comp_mul_left' hr).const_mul
      _
  refine Integrable.mono' h1.norm (continuous_modDilTau ξ₀ r).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  simp only [modDilTau, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]

private lemma bdd_modDilTau (ξ₀ r : ℝ) : ∃ M : ℝ, ∀ x : ℝ, ‖modDilTau ξ₀ r x‖ ≤ M := by
  obtain ⟨C, hC⟩ := bdd_schwartz tauSchwartz
  refine ⟨|r| * C, fun x ↦ ?_⟩
  simp only [modDilTau, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC (r * x)) (abs_nonneg r)

private lemma fourier_modDilTau (ξ₀ : ℝ) {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (modDilTau ξ₀ r) ξ = unitBumpSchwartz ((ξ - ξ₀) / r) := by
  rw [Real.fourier_eq']
  have heq : (fun x : ℝ ↦
      Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) • modDilTau ξ₀ r x) =
      fun x : ℝ ↦ (r : ℂ) *
        (Complex.exp (↑(-2 * π * ((r * x) * ((ξ - ξ₀) / r))) * Complex.I) *
          tauSchwartz (r * x)) := by
    ext x; simp only [smul_eq_mul, real_inner_eq, modDilTau]
    have hexp : Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) *
        Complex.exp (↑(2 * π * (x * ξ₀)) * Complex.I) =
        Complex.exp (↑(-2 * π * ((r * x) * ((ξ - ξ₀) / r))) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]; congr 3; field_simp [hr.ne']; ring
    linear_combination ((r : ℂ) * tauSchwartz (r * x)) * hexp
  rw [heq, integral_const_mul]
  let g : ℝ → ℂ := fun u : ℝ ↦
    Complex.exp (↑(-2 * π * (u * ((ξ - ξ₀) / r))) * Complex.I) * tauSchwartz u
  change (r : ℂ) * ∫ x : ℝ, g (r * x) = unitBumpSchwartz ((ξ - ξ₀) / r)
  rw [Measure.integral_comp_mul_left g r, abs_of_pos (inv_pos.mpr hr),
    Complex.real_smul, ← mul_assoc, show (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 from by
      norm_cast; exact mul_inv_cancel₀ hr.ne', one_mul,
    show ∫ u : ℝ, g u = 𝓕 (tauSchwartz : ℝ → ℂ) ((ξ - ξ₀) / r) from by
      rw [Real.fourier_eq']; simp only [g, real_inner_eq, smul_eq_mul], fourier_tauSchwartz]

private lemma exists_modDilTau_sub_convolution_lt {K : ℝ → ℂ} (hK : Integrable K volume)
    (ξ₀ : ℝ) (hK_ne : 𝓕 K ξ₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ∫ x : ℝ, ‖modDilTau ξ₀ r x -
        (((𝓕 K ξ₀)⁻¹ • K) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modDilTau ξ₀ r) x‖ < 1 / 2 := by
  let K₀ : ℝ → ℂ := (𝓕 K ξ₀)⁻¹ • K
  have hK₀ : Integrable K₀ volume := hK.smul (𝓕 K ξ₀)⁻¹
  have hFK₀ : 𝓕 K₀ ξ₀ = 1 := by
    have hF_def : 𝓕 K ξ₀ = ∫ v : ℝ, Complex.exp (↑(-2 * π * (v * ξ₀)) * Complex.I) * K v := by
      rw [Real.fourier_eq']; simp_rw [real_inner_eq, smul_eq_mul]
    rw [Real.fourier_eq']; simp_rw [real_inner_eq, smul_eq_mul, K₀, Pi.smul_apply, smul_eq_mul]
    rw [show (fun v : ℝ ↦ Complex.exp (↑(-2 * π * (v * ξ₀)) * Complex.I) * ((𝓕 K ξ₀)⁻¹ * K v)) =
        fun v : ℝ ↦ (𝓕 K ξ₀)⁻¹ * (Complex.exp (↑(-2 * π * (v * ξ₀)) * Complex.I) * K v) from
      funext fun _ ↦ by ring, integral_const_mul, ← hF_def, inv_mul_cancel₀ hK_ne]
  let bound : ℝ → ℝ := fun r ↦
    ∫ y : ℝ, ‖K₀ y‖ * ∫ u : ℝ, ‖tauSchwartz (u - r * y) - tauSchwartz u‖
  have hbound_le : ∀ r : ℝ, 0 < r →
      ∫ x : ℝ, ‖modDilTau ξ₀ r x - (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modDilTau ξ₀ r) x‖ ≤
        bound r := by
    intro r hr
    have hm_int : Integrable (modDilTau ξ₀ r) volume := integrable_modDilTau ξ₀ hr.ne'
    obtain ⟨M, hM⟩ := bdd_modDilTau ξ₀ r
    have hpt : ∀ x : ℝ,
        ‖modDilTau ξ₀ r x - (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modDilTau ξ₀ r) x‖ ≤
          ∫ y : ℝ, ‖K₀ y‖ * (r * ‖tauSchwartz (r * x) - tauSchwartz (r * (x - y))‖) := fun x ↦ by
      let E : ℝ → ℂ := fun t ↦ Complex.exp (↑(2 * π * (t * ξ₀)) * Complex.I)
      have hE_mul : ∀ a b : ℝ, E a * E (-b) = E (a - b) := fun a b ↦ by
        simp only [E, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]; congr 3; ring
      have h1_int : Integrable (fun y : ℝ ↦ (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * x)))
          volume :=
        (hK₀.bdd_mul (c := 1) (by fun_prop : Continuous fun y : ℝ ↦ E (-y)).aestronglyMeasurable
          (.of_forall fun y ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_const _
      have hm_eq : modDilTau ξ₀ r x = E x *
          ∫ y : ℝ, (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * x)) := by
        rw [integral_mul_const, show ∫ y : ℝ, E (-y) * K₀ y = 1 from by
          rw [← hFK₀, Real.fourier_eq']; refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simp only [E, real_inner_eq, smul_eq_mul]
          rw [show 2 * π * (-y * ξ₀) = -2 * π * (y * ξ₀) by ring], one_mul, modDilTau]
      have hconv_eq : (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modDilTau ξ₀ r) x =
          E x * ∫ y : ℝ, (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * (x - y))) := by
        rw [← integral_const_mul]; simp only [convolution, ContinuousLinearMap.mul_apply']
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only [modDilTau]
        change K₀ y * (E (x - y) * ((r : ℂ) * tauSchwartz (r * (x - y)))) =
          E x * ((E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * (x - y))))
        rw [← hE_mul x y]; ring
      have hi2 : Integrable (fun y : ℝ ↦ (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * (x - y))))
          volume := by
        have hi_conv := convolution_exists_of_integrable_of_bdd hK₀
          (continuous_modDilTau ξ₀ r).aestronglyMeasurable hM x
        rw [show (fun y : ℝ ↦ (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * (x - y)))) =
            fun y : ℝ ↦ E (-x) * (K₀ y * modDilTau ξ₀ r (x - y)) from funext fun y ↦ by
          change (E (-y) * K₀ y) * ((r : ℂ) * tauSchwartz (r * (x - y))) =
            E (-x) * (K₀ y * (E (x - y) * ((r : ℂ) * tauSchwartz (r * (x - y)))))
          rw [show E (-x) * (K₀ y * (E (x - y) * ((r : ℂ) * tauSchwartz (r * (x - y))))) =
              (E (x - y) * E (-x)) * (K₀ y * ((r : ℂ) * tauSchwartz (r * (x - y)))) by ring,
            hE_mul (x - y) x, show x - y - x = -y from by ring]; ring]
        exact hi_conv.const_mul _
      rw [hm_eq, hconv_eq, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← integral_sub h1_int hi2]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
      dsimp only
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    let τr : ℝ → ℝ := fun z ↦ r * ‖tauSchwartz (r * z)‖
    have hτr_int : Integrable τr volume :=
      (((tauSchwartz.integrable : Integrable (tauSchwartz : ℝ → ℂ) volume).comp_mul_left'
        hr.ne').norm).const_mul r
    have hprod_bound : Integrable (fun p : ℝ × ℝ ↦
        ‖K₀ p.2‖ * (r * ‖tauSchwartz (r * p.1) - tauSchwartz (r * (p.1 - p.2))‖))
        (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ ‖K₀ p.2‖ * τr p.1) (volume.prod volume) := by
        simpa [mul_comm] using hτr_int.mul_prod hK₀.norm
      have h2 : Integrable (fun p : ℝ × ℝ ↦ ‖K₀ p.2‖ * τr (p.1 - p.2)) (volume.prod volume) := by
        simpa [ContinuousLinearMap.mul_apply'] using
          hK₀.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hτr_int
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          ‖K₀ p.2‖ * (r * ‖tauSchwartz (r * p.1) - tauSchwartz (r * (p.1 - p.2))‖))
          (volume.prod volume) :=
        (hK₀.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul (aestronglyMeasurable_const.mul
            (((tauSchwartz.continuous.comp (continuous_const.mul continuous_fst)).sub
              (tauSchwartz.continuous.comp
                (continuous_const.mul (continuous_fst.sub continuous_snd)))).norm
              |>.aestronglyMeasurable))
      refine Integrable.mono' (h1.add h2) hmeas (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _)))]
      dsimp only [Pi.add_apply]
      have hsub_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_sub_le (tauSchwartz (r * p.1)) (tauSchwartz (r * (p.1 - p.2)))) hr.le)
        (norm_nonneg (K₀ p.2))
      nlinarith [show ‖K₀ p.2‖ * (r * (‖tauSchwartz (r * p.1)‖ + ‖tauSchwartz (r * (p.1 - p.2))‖)) =
        ‖K₀ p.2‖ * τr p.1 + ‖K₀ p.2‖ * τr (p.1 - p.2) from by simp only [τr]; ring]
    calc ∫ x : ℝ,
          ‖modDilTau ξ₀ r x - (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modDilTau ξ₀ r) x‖
        ≤ ∫ x : ℝ, ∫ y : ℝ, ‖K₀ y‖ * (r * ‖tauSchwartz (r * x) - tauSchwartz (r * (x - y))‖) :=
          integral_mono (hm_int.sub (integrable_mul_convolution hK₀ hm_int)).norm
            hprod_bound.integral_prod_left hpt
      _ = ∫ y : ℝ, ∫ x : ℝ, ‖K₀ y‖ * (r * ‖tauSchwartz (r * x) - tauSchwartz (r * (x - y))‖) :=
          integral_integral_swap hprod_bound
      _ = ∫ y : ℝ, ‖K₀ y‖ * ∫ x : ℝ, r * ‖tauSchwartz (r * x) - tauSchwartz (r * (x - y))‖ :=
          integral_congr_ae (.of_forall fun y ↦ integral_const_mul _ _)
      _ = bound r := integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; congr 1
          let g : ℝ → ℝ := fun u ↦ ‖tauSchwartz (u - r * y) - tauSchwartz u‖
          rw [show (fun x : ℝ ↦ r * ‖tauSchwartz (r * x) - tauSchwartz (r * (x - y))‖) =
              fun x : ℝ ↦ r * g (r * x) from funext fun _ ↦ by simp [g, mul_sub, norm_sub_rev],
            integral_const_mul, Measure.integral_comp_mul_left g r, abs_of_pos (inv_pos.mpr hr),
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul])
  have hbound_lim : Tendsto bound (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hτ_int : Integrable (tauSchwartz : ℝ → ℂ) volume := tauSchwartz.integrable
    have hcont : Continuous (fun u : ℝ ↦ ∫ x : ℝ, ‖tauSchwartz (x - u) - tauSchwartz x‖) := by
      simpa using hτ_int.continuous_integral_norm_translate_sub 0
    let F : ℝ → ℝ → ℝ := fun r y ↦ ‖K₀ y‖ * ∫ u : ℝ, ‖tauSchwartz (u - r * y) - tauSchwartz u‖
    have hF_meas : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) volume :=
      .of_forall fun r ↦ hK₀.norm.aestronglyMeasurable.mul
        (hcont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hF_bound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂volume,
        ‖F r y‖ ≤ (2 * ∫ u : ℝ, ‖tauSchwartz u‖) * ‖K₀ y‖ :=
      .of_forall fun r ↦ .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (integral_nonneg fun _ ↦ norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (integral_norm_translate_sub_le hτ_int (r * y))
          (norm_nonneg _)
    have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun r : ℝ ↦ F r y) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      .of_forall fun y ↦ by
        have hmul : Tendsto (fun r : ℝ ↦ r * y) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          (show Tendsto (fun r : ℝ ↦ r * y) (𝓝 (0 : ℝ)) (𝓝 0) by
            simpa [zero_mul] using (continuous_id.mul_const y).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have hsub : Tendsto (fun r : ℝ ↦ ∫ u : ℝ, ‖tauSchwartz (u - r * y) - tauSchwartz u‖)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hτ_int.tendsto_integral_norm_translate_sub hmul
        simpa [F, mul_zero] using tendsto_const_nhds.mul hsub
    simpa [bound, F] using tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (2 * ∫ u : ℝ, ‖tauSchwartz u‖) * ‖K₀ y‖) hF_meas hF_bound
      (hK₀.norm.const_mul _) hF_lim
  obtain ⟨r, hr_pos, hr_lt⟩ := (Filter.Eventually.and
    (show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin)
    (hbound_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  exact ⟨r, hr_pos, (hbound_le r hr_pos).trans_lt hr_lt⟩

end ApproximateIdentity

section LocalAndGlobalDensity

private lemma eq_of_fourier_eq {f g : ℝ → ℂ} (hf_c : Continuous f) (hf_i : Integrable f volume)
    (hg_c : Continuous g) (hg_i : Integrable g volume) (hFg_i : Integrable (𝓕 g) volume)
    (hF : 𝓕 f = 𝓕 g) : f = g := by
  have h1 := hf_c.fourierInv_fourier_eq hf_i (by rwa [hF])
  have h2 := hg_c.fourierInv_fourier_eq hg_i hFg_i
  rw [← h1, hF, h2]

private lemma modDilTau_convolution_eq_of_support_subset {ξ₀ r : ℝ} (hr : 0 < r)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ ξ : ℝ, ξ ∉ Metric.closedBall ξ₀ r → 𝓕 (ψ : ℝ → ℂ) ξ = 0) :
    modDilTau ξ₀ r ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (ψ : ℝ → ℂ) = (ψ : ℝ → ℂ) := by
  have hm_int : Integrable (modDilTau ξ₀ r) volume := integrable_modDilTau ξ₀ hr.ne'
  obtain ⟨Mψ, hMψ⟩ := bdd_schwartz ψ
  refine eq_of_fourier_eq
    ((bddAbove_norm_of_bdd hMψ).continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) hm_int ψ.continuous)
    (integrable_mul_convolution hm_int ψ.integrable) ψ.continuous ψ.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable) ?_
  ext ξ; rw [Real.fourier_mul_convolution_eq hm_int ψ.integrable ξ]
  by_cases hξ : ξ ∈ Metric.closedBall ξ₀ r
  · rw [fourier_modDilTau ξ₀ hr ξ, unitBumpSchwartz_eq_one_of_abs_le_one (by
        rw [abs_div, abs_of_pos hr, div_le_one hr]; simpa [Real.dist_eq] using hξ), one_mul]
  · rw [hψ ξ hξ, mul_zero]

private lemma exists_integral_norm_convolution_sub_lt_of_local {K : ℝ → ℂ}
    (hK : Integrable K volume) (ξ₀ : ℝ) (hK_ne : 𝓕 K ξ₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (ψ : 𝓢(ℝ, ℂ)),
      (∀ ξ : ℝ, ξ ∉ Metric.closedBall ξ₀ r → 𝓕 (ψ : ℝ → ℂ) ξ = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℂ, Integrable g volume ∧ Continuous g ∧ (∃ M, ∀ x, ‖g x‖ ≤ M) ∧
        ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x - ψ x‖ < ε := by
  obtain ⟨r, hr, hd_lt⟩ := exists_modDilTau_sub_convolution_lt hK ξ₀ hK_ne
  refine ⟨r, hr, fun ψ hψ ε hε ↦ ?_⟩
  let K₀ : ℝ → ℂ := (𝓕 K ξ₀)⁻¹ • K
  have hK₀ : Integrable K₀ volume := hK.smul (𝓕 K ξ₀)⁻¹
  let m : ℝ → ℂ := modDilTau ξ₀ r
  have hm_int : Integrable m volume := integrable_modDilTau ξ₀ hr.ne'
  have hm_cont : Continuous m := continuous_modDilTau ξ₀ r
  obtain ⟨Mm, hMm⟩ := bdd_modDilTau ξ₀ r
  let d : ℝ → ℂ := m - (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] m)
  have hd_int : Integrable d volume := hm_int.sub (integrable_mul_convolution hK₀ hm_int)
  have hd_cont : Continuous d := hm_cont.sub
    ((bddAbove_norm_of_bdd hMm).continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) hK₀ hm_cont)
  let Md : ℝ := Mm + Mm * ∫ y : ℝ, ‖K₀ y‖
  have hMd : ∀ x : ℝ, ‖d x‖ ≤ Md := fun x ↦
    (norm_sub_le _ _).trans (add_le_add (hMm x) (norm_convolution_le_of_bdd hK₀ hMm x))
  let u : ℕ → ℝ → ℂ := Nat.rec (ψ : ℝ → ℂ)
    (fun _ prev ↦ prev ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d)
  have hu_props : ∀ k : ℕ, Integrable (u k) volume ∧ Continuous (u k) ∧
      (∃ M : ℝ, ∀ x : ℝ, ‖u k x‖ ≤ M) ∧ m ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u k = u k ∧
      ∫ x : ℝ, ‖u k x‖ ≤ (∫ x : ℝ, ‖ψ x‖) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        refine ⟨ψ.integrable, ψ.continuous, bdd_schwartz ψ,
          modDilTau_convolution_eq_of_support_subset hr ψ hψ, by simp [u]⟩
    | succ k ih =>
        obtain ⟨hk_int, _, ⟨Mk, hMk⟩, hk_m, hk_norm⟩ := ih
        refine ⟨integrable_mul_convolution hk_int hd_int,
          (bddAbove_norm_of_bdd hMd).continuous_convolution_right_of_integrable
            (ContinuousLinearMap.mul ℂ ℂ) hk_int hd_cont,
          ⟨Md * ∫ y : ℝ, ‖u k y‖, norm_convolution_le_of_bdd hk_int hMd⟩, ?_, ?_⟩
        · change m ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            (u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d) =
            u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] d
          rw [← convolution_mul_assoc_of_bdd hm_int hk_int hd_int hMk hMd, hk_m]
        · calc ∫ x : ℝ, ‖u (k + 1) x‖
              ≤ (∫ x : ℝ, ‖u k x‖) * ∫ z : ℝ, ‖d z‖ := integral_norm_convolution_le hk_int hd_int
            _ ≤ ((∫ x : ℝ, ‖ψ x‖) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
                mul_le_mul hk_norm hd_lt.le (integral_nonneg fun _ ↦ norm_nonneg _)
                  (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
            _ = (∫ x : ℝ, ‖ψ x‖) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hK₀_u : ∀ k : ℕ, K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u k = u k - u (k + 1) := by
    intro k
    obtain ⟨hk_int, _, ⟨Mk, hMk⟩, hk_m, _⟩ := hu_props k
    have hex1 := convolution_exists_of_integrable_of_bdd hk_int hm_cont.aestronglyMeasurable hMm
    have hex2 := convolution_exists_of_integrable_of_bdd hk_int
      (integrable_mul_convolution hK₀ hm_int).aestronglyMeasurable
      (norm_convolution_le_of_bdd hK₀ hMm)
    have h1 : u (k + 1) = u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] m -
        u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] m) := convolution_mul_sub_right hex1 hex2
    have h2 : u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] m = u k := by
      rw [convolution_mul_symm, hk_m]
    have h3 : u k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] m) =
        K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u k := by
      rw [convolution_mul_symm (u k),
        convolution_mul_assoc_of_bdd hK₀ hm_int hk_int hMm hMk, hk_m]
    rw [h1, h2, h3]; ext x; simp only [Pi.sub_apply]; ring
  have hlim : Tendsto (fun N : ℕ ↦ (∫ x : ℝ, ‖ψ x‖) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let s_N : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.range N, u k x
  let g : ℝ → ℂ := (𝓕 K ξ₀)⁻¹ • s_N
  choose Mi hMi using fun k ↦ (hu_props k).2.2.1
  refine ⟨g, (integrable_fun_sum _ fun k _ ↦ (hu_props k).1).smul _,
    (continuous_fun_sum _ fun k _ ↦ (hu_props k).2.1).const_smul _,
    ⟨‖(𝓕 K ξ₀)⁻¹‖ * ∑ k ∈ Finset.range N, Mi k, fun x ↦ by
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_mul, s_N]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hMi k x)) (norm_nonneg _)⟩, ?_⟩
  have hconv_g : K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g =
      K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] s_N := by
    rw [show g = (𝓕 K ξ₀)⁻¹ • s_N from rfl, convolution_mul_smul_right,
      convolution_mul_symm K s_N, ← convolution_mul_smul_right, convolution_mul_symm]
  have hconv_s : K₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] s_N = (ψ : ℝ → ℂ) - u N := by
    have hex : ∀ k ∈ Finset.range N,
        ConvolutionExists K₀ (u k) (ContinuousLinearMap.mul ℂ ℂ) volume := fun k _ ↦
      convolution_exists_of_integrable_of_bdd hK₀ (hu_props k).2.1.aestronglyMeasurable (hMi k)
    rw [show s_N = fun x ↦ ∑ k ∈ Finset.range N, u k x from rfl,
      convolution_mul_finset_sum_right _ _ _ hex]
    ext x; simp_rw [hK₀_u, Pi.sub_apply]
    simpa [u] using Finset.sum_range_sub' (fun k ↦ u k x) N
  rw [hconv_g, hconv_s, show ∫ x : ℝ, ‖((ψ : ℝ → ℂ) - u N) x - ψ x‖ = ∫ x : ℝ, ‖u N x‖ from
    integral_congr_ae (.of_forall fun x ↦ by simp)]
  exact ((hu_props N).2.2.2.2).trans_lt hN

private lemma sum_range_prod_one_sub_mul (n : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, (1 - a j)) * a i =
      1 - ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]; ring

private lemma contDiff_finset_range_prod (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i : ℕ, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∏ i ∈ Finset.range n, f i x) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact contDiff_const
  | succ n ih => simp_rw [Finset.prod_range_succ]; exact ih.mul (hf n)

private lemma exists_integral_norm_convolution_sub_lt_of_compactFourier {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0)
    (ψ : 𝓢(ℝ, ℂ)) {R : ℝ}
    (hψ : ∀ ξ : ℝ, ξ ∉ Metric.closedBall (0 : ℝ) R → 𝓕 (ψ : ℝ → ℂ) ξ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, Integrable g volume ∧ Continuous g ∧ (∃ M : ℝ, ∀ x : ℝ, ‖g x‖ ≤ M) ∧
      ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x - ψ x‖ < ε := by
  choose r hr_pos hr_approx using
    fun ξ : ℝ ↦ exists_integral_norm_convolution_sub_lt_of_local hK ξ (hK_ne ξ)
  have hK_cpt : IsCompact (Metric.closedBall (0 : ℝ) R) := by
    rw [Real.closedBall_eq_Icc]; exact isCompact_Icc
  obtain ⟨t, ht_cov⟩ := hK_cpt.elim_finite_subcover (fun ξ : ℝ ↦ Metric.ball ξ (r ξ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun ξ _ ↦ Set.mem_iUnion.mpr ⟨ξ, Metric.mem_ball_self (half_pos (hr_pos ξ))⟩)
  let n : ℕ := t.toList.length
  let ξf : ℕ → ℝ := fun i ↦ if h : i < n then t.toList[i] else 0
  have hcov_range : ∀ ξ ∈ Metric.closedBall (0 : ℝ) R,
      ∃ i : ℕ, i < n ∧ ξ ∈ Metric.ball (ξf i) (r (ξf i) / 2) := by
    intro ξ hξ
    obtain ⟨ζ, hζt, hζb⟩ := Set.mem_iUnion₂.mp (ht_cov hξ)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hζt)
    exact ⟨i, hi, by dsimp only [ξf]; split_ifs with h; { exact hζb }; exact absurd hi h⟩
  let bBump : ∀ i : ℕ, ContDiffBump (ξf i) := fun i ↦
    ⟨r (ξf i) / 2, r (ξf i), half_pos (hr_pos (ξf i)), half_lt_self (hr_pos (ξf i))⟩
  let bi : ℕ → ℝ → ℝ := fun i x ↦ (bBump i) x
  let χ : ℕ → ℝ → ℂ := fun i x ↦ (((∏ j ∈ Finset.range i, (1 - bi j x)) * bi i x : ℝ) : ℂ)
  have hχ_cd : ∀ i : ℕ, ContDiff ℝ ∞ (χ i) := fun i ↦ Complex.ofRealCLM.contDiff.comp
    ((contDiff_finset_range_prod i (fun j x ↦ 1 - bi j x)
      fun j ↦ contDiff_const.sub (bBump j).contDiff).mul (bBump i).contDiff)
  have hχ_cs : ∀ i : ℕ, HasCompactSupport (χ i) := fun i ↦
    ((bBump i).hasCompactSupport.mul_left).comp_left Complex.ofReal_zero
  have hFψ_cd : ContDiff ℝ ∞ (𝓕 (ψ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).smooth ⊤
  let η : ℕ → 𝓢(ℝ, ℂ) := fun i ↦ ((hχ_cs i).mul_right).toSchwartzMap ((hχ_cd i).mul hFψ_cd)
  let ψi : ℕ → 𝓢(ℝ, ℂ) := fun i ↦ 𝓕⁻ (η i)
  have hFψi : ∀ i : ℕ, 𝓕 (ψi i : ℝ → ℂ) = (η i : ℝ → ℂ) := fun i ↦ by
    simpa only [ψi, SchwartzMap.fourierInv_coe] using fourier_fourierInv_schwartz _
  have hψi_supp : ∀ i : ℕ, ∀ ζ : ℝ,
      ζ ∉ Metric.closedBall (ξf i) (r (ξf i)) → 𝓕 (ψi i : ℝ → ℂ) ζ = 0 := fun i ζ hζ ↦ by
    rw [hFψi i]
    have hbi : bi i ζ = 0 := (bBump i).zero_of_le_dist
      (not_le.mp (by simpa [Metric.mem_closedBall] using hζ)).le
    simp [η, HasCompactSupport.toSchwartzMap_toFun, χ, hbi]
  have hsum_ψi : ∀ x : ℝ, ∑ i ∈ Finset.range n, (ψi i x : ℂ) = ψ x := fun x ↦ by
    simp_rw [show ∀ i : ℕ, (ψi i x : ℂ) =
        ∫ ζ : ℝ, Complex.exp (↑(2 * π * inner ℝ ζ x) * Complex.I) * (η i : ℝ → ℂ) ζ from fun i ↦ by
      dsimp only [ψi]; rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']; simp_rw [smul_eq_mul]]
    rw [← integral_fun_sum (Finset.range n) _ fun i _ ↦ (η i).integrable.bdd_mul (c := 1)
      (by fun_prop : Continuous fun ζ : ℝ ↦
        Complex.exp (↑(2 * π * inner ℝ ζ x) * Complex.I)).aestronglyMeasurable
      (.of_forall fun ζ ↦ (Complex.norm_exp_ofReal_mul_I _).le)]
    have hsum_eq : (fun ζ : ℝ ↦ ∑ i ∈ Finset.range n,
        Complex.exp (↑(2 * π * inner ℝ ζ x) * Complex.I) * (η i : ℝ → ℂ) ζ) =
        fun ζ : ℝ ↦ Complex.exp (↑(2 * π * inner ℝ ζ x) * Complex.I) * 𝓕 (ψ : ℝ → ℂ) ζ := by
      ext ζ; rw [← Finset.mul_sum]; congr 1
      simp_rw [show ∀ i : ℕ, (η i : ℝ → ℂ) ζ = χ i ζ * 𝓕 (ψ : ℝ → ℂ) ζ from fun i ↦ by
        simp [η, HasCompactSupport.toSchwartzMap_toFun], ← Finset.sum_mul]
      by_cases hζ : ζ ∈ Metric.closedBall (0 : ℝ) R
      · obtain ⟨i₀, hi₀_lt, hi₀_ball⟩ := hcov_range ζ hζ
        have hbi₀ : bi i₀ ζ = 1 :=
          (bBump i₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hi₀_ball)
        have hsum_real : ∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range i, (1 - bi j ζ)) * bi i ζ = 1 := by
          rw [sum_range_prod_one_sub_mul n (fun i ↦ bi i ζ),
            Finset.prod_eq_zero (Finset.mem_range.mpr hi₀_lt) (by simp [hbi₀]), sub_zero]
        have hsum_complex : ∑ i ∈ Finset.range n, χ i ζ = 1 := by dsimp only [χ]; norm_cast
        rw [hsum_complex, one_mul]
      · rw [hψ ζ hζ, mul_zero]
    rw [hsum_eq, show ∫ ζ : ℝ, Complex.exp (↑(2 * π * inner ℝ ζ x) * Complex.I) *
        𝓕 (ψ : ℝ → ℂ) ζ = 𝓕⁻ (𝓕 (ψ : ℝ → ℂ)) x from by
      rw [Real.fourierInv_eq']; simp_rw [smul_eq_mul]]
    exact congr_fun (fourierInv_fourier_schwartz ψ) x
  choose gi hgi_int hgi_cont hgi_bdd hgi_lt using fun i : ℕ ↦
    hr_approx (ξf i) (ψi i) (hψi_supp i) (ε / ((n : ℝ) + 1)) (div_pos hε (by positivity))
  let g : ℝ → ℂ := fun x ↦ ∑ i ∈ Finset.range n, gi i x
  have hg_int : Integrable g volume := integrable_fun_sum _ fun i _ ↦ hgi_int i
  choose Mi hMi using hgi_bdd
  refine ⟨g, hg_int, continuous_fun_sum _ fun i _ ↦ hgi_cont i,
    ⟨∑ i ∈ Finset.range n, Mi i, fun x ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hMi i x)⟩, ?_⟩
  have hconv_g : K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g =
      fun x ↦ ∑ i ∈ Finset.range n, (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gi i) x :=
    convolution_mul_finset_sum_right (Finset.range n) K gi fun i _ ↦
      convolution_exists_of_integrable_of_bdd hK (hgi_cont i).aestronglyMeasurable (hMi i)
  have hterm_int : ∀ i ∈ Finset.range n, Integrable (fun x : ℝ ↦
      ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gi i) x - ψi i x‖) volume := fun i _ ↦
    ((integrable_mul_convolution hK (hgi_int i)).sub (ψi i).integrable).norm
  calc ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x - ψ x‖
      ≤ ∫ x : ℝ, ∑ i ∈ Finset.range n,
          ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gi i) x - ψi i x‖ :=
        integral_mono ((integrable_mul_convolution hK hg_int).sub ψ.integrable).norm
          (integrable_fun_sum _ hterm_int) fun x ↦ by
            rw [hconv_g, ← hsum_ψi x, ← Finset.sum_sub_distrib]; exact norm_sum_le _ _
    _ = ∑ i ∈ Finset.range n,
          ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gi i) x - ψi i x‖ :=
        integral_fun_sum _ _ hterm_int
    _ < ε := by
        by_cases hn : n = 0
        · simp [hn, hε]
        · refine (Finset.sum_lt_sum_of_nonempty
            ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩ fun i _ ↦ hgi_lt i).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc',
            div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          nlinarith [hε]

private lemma exists_compactSupport_mul_integral_norm_sub_lt {f : ℝ → ℂ}
    (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (f₁ : ℝ → ℂ), 0 < M ∧ Integrable f₁ volume ∧ HasCompactSupport f₁ ∧
      (∀ x : ℝ, f₁ x = unitBumpComplex (x / M) * f x) ∧ ∫ x : ℝ, ‖f₁ x - f x‖ < ε := by
  let F : ℝ → ℝ → ℂ := fun M x ↦ unitBumpComplex (x / M) * f x
  have hF_meas : ∀ᶠ M : ℝ in atTop, AEStronglyMeasurable (fun x : ℝ ↦ ‖F M x - f x‖) volume :=
    .of_forall fun M ↦ (((contDiff_unitBumpComplex.continuous.comp
      (continuous_id.div_const M)).aestronglyMeasurable.mul hf.aestronglyMeasurable).sub
      hf.aestronglyMeasurable).norm
  have hF_bound : ∀ᶠ M : ℝ in atTop, ∀ᵐ x ∂volume, ‖‖F M x - f x‖‖ ≤ 2 * ‖f x‖ :=
    .of_forall fun M ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitBumpComplex_le_one _)
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun M : ℝ ↦ ‖F M x - f x‖) atTop (𝓝 0) :=
    .of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [(tendsto_const_nhds.div_atTop tendsto_id).eventually
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with M hM
      have hx' : x / M ∈ Metric.closedBall (0 : ℝ) unitBump.rIn := by
        simpa [unitBump, Real.dist_eq] using hM.le
      simp [F, unitBumpComplex, unitBump.one_of_mem_closedBall hx'])
  have hdom : Tendsto (fun M : ℝ ↦ ∫ x : ℝ, ‖F M x - f x‖) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ 2 * ‖f x‖)
      hF_meas hF_bound (hf.norm.const_mul 2) hF_lim
  obtain ⟨M, hMpos, hMlt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hdom.eventually (gt_mem_nhds hε))).exists
  exact ⟨M, F M, hMpos, hf.bdd_mul (c := 1)
    (contDiff_unitBumpComplex.continuous.comp (continuous_id.div_const M)).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_unitBumpComplex_le_one _),
    (hasCompactSupport_unitBump_div hMpos).mul_right, fun _ ↦ rfl, hMlt⟩

private lemma integral_norm_sub_le_three_add {a b c d : ℝ → ℂ} (ha : Integrable a volume)
    (hb : Integrable b volume) (hc : Integrable c volume) (hd : Integrable d volume) :
    ∫ x : ℝ, ‖a x - d x‖ ≤
      (∫ x : ℝ, ‖a x - b x‖) + (∫ x : ℝ, ‖b x - c x‖) + ∫ x : ℝ, ‖c x - d x‖ := by
  have h1 := (ha.sub hb).norm; have h2 := (hb.sub hc).norm; have h3 := (hc.sub hd).norm
  have h12 := integral_add h1 h2; have h123 := integral_add (h1.add h2) h3
  simp only [Pi.sub_apply] at h12; simp only [Pi.add_apply, Pi.sub_apply] at h123
  rw [← h12, ← h123]
  refine integral_mono (ha.sub hd).norm ((h1.add h2).add h3) fun x ↦ ?_
  dsimp only [Pi.add_apply]
  linarith [norm_sub_le_norm_sub_add_norm_sub (a x) (b x) (d x),
    norm_sub_le_norm_sub_add_norm_sub (b x) (c x) (d x)]

private lemma exists_contDiff_compactSupport_integral_norm_sub_lt {f : ℝ → ℂ}
    (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ Integrable φ volume ∧
      ∫ x : ℝ, ‖φ x - f x‖ < ε := by
  obtain ⟨M, f₁, _, hf₁_int, hf₁_cs, _, hf₁_lt⟩ :=
    exists_compactSupport_mul_integral_norm_sub_lt hf (half_pos hε)
  have hlim := tendsto_integral_norm_dilate_convolution_sub integrable_unitBumpNormed
    integral_unitBumpNormed hf₁_int
  obtain ⟨N, hNpos, hNlt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  let kN : ℝ → ℂ := fun y : ℝ ↦ (N : ℂ) * unitBumpNormed (N * y)
  let φ : ℝ → ℂ := kN ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f₁
  have hkN_cd : ContDiff ℝ ∞ kN :=
    contDiff_const.mul (contDiff_unitBumpNormed.comp (contDiff_const.mul contDiff_id))
  have hkN_cs : HasCompactSupport kN := by
    rw [show kN = fun y : ℝ ↦ ((N : ℂ) * (((∫ t : ℝ, unitBump t)⁻¹ : ℝ) : ℂ)) *
        unitBumpComplex (y / N⁻¹) from funext fun y ↦ by
      simp [kN, unitBumpNormed, Complex.real_smul, div_eq_mul_inv, mul_comm y, mul_assoc]]
    exact (hasCompactSupport_unitBump_div (inv_pos.mpr hNpos)).mul_left
  have hkN_int : Integrable kN volume := hkN_cd.continuous.integrable_of_hasCompactSupport hkN_cs
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [show φ = kN ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f₁ from by
      ext x; simp [φ, convolution, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply]]
    exact HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℂ) (n := ⊤)
      hkN_cs hkN_cd hf₁_int.locallyIntegrable
  have hφ_int : Integrable φ volume := integrable_mul_convolution hkN_int hf₁_int
  have htri : ∫ x : ℝ, ‖φ x - f x‖ ≤ (∫ x : ℝ, ‖φ x - f₁ x‖) + ∫ x : ℝ, ‖f₁ x - f x‖ := by
    simpa [Pi.sub_apply] using (integral_mono (hφ_int.sub hf).norm
      ((hφ_int.sub hf₁_int).norm.add (hf₁_int.sub hf).norm)
      fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq
      (integral_add (hφ_int.sub hf₁_int).norm (hf₁_int.sub hf).norm)
  exact ⟨φ, hφ_cd, HasCompactSupport.convolution (ContinuousLinearMap.mul ℂ ℂ) hkN_cs hf₁_cs,
    hφ_int, htri.trans_lt (by linarith [hNlt, hf₁_lt])⟩

/-- **Wiener's $L^1$ Ideal Density Theorem** (convolution form): if $K \in L^1(\mathbb{R})$ has
nowhere-vanishing Fourier transform, then $\{K \star g : g \in L^1(\mathbb{R})\}$ is dense in
$L^1(\mathbb{R})$. -/
theorem Integrable.exists_integral_norm_convolution_sub_lt_of_fourier_ne_zero {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0) {f : ℝ → ℂ}
    (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, Integrable g volume ∧
      ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x - f x‖ < ε := by
  obtain ⟨φ₀, hφ₀_cd, hφ₀_cs, _, hφ₀_lt⟩ :=
    exists_contDiff_compactSupport_integral_norm_sub_lt hf (half_pos hε)
  let φ₀S : 𝓢(ℝ, ℂ) := hφ₀_cs.toSchwartzMap hφ₀_cd
  have hφ₀_eq : (φ₀S : ℝ → ℂ) = φ₀ := by ext x; simp [φ₀S, HasCompactSupport.toSchwartzMap_toFun]
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨R, hRpos, hRlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_integral_norm_dilate_convolution_sub tauSchwartz.integrable integral_tauSchwartz
      φ₀S.integrable).eventually (gt_mem_nhds hε4))).exists
  let ηR : ℝ → ℂ := fun ξ ↦ unitBumpComplex (ξ / R) * 𝓕 (φ₀S : ℝ → ℂ) ξ
  have hηR_cd : ContDiff ℝ ∞ ηR := (contDiff_unitBumpComplex.comp (contDiff_id.div_const R)).mul
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ₀S).smooth ⊤)
  let ηS : 𝓢(ℝ, ℂ) := (hasCompactSupport_unitBump_div hRpos).mul_right.toSchwartzMap hηR_cd
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ ηS
  have hFψ : 𝓕 (ψ : ℝ → ℂ) = ηR := by
    have hη_eq : (ηS : ℝ → ℂ) = ηR := by
      ext ξ; dsimp only [ηS, ηR]; simp [HasCompactSupport.toSchwartzMap_toFun]
    simpa only [ψ, SchwartzMap.fourierInv_coe, hη_eq] using fourier_fourierInv_schwartz ηS
  have hm_eq : (fun y : ℝ ↦ (R : ℂ) * tauSchwartz (R * y)) = modDilTau 0 R := by
    ext y; simp [modDilTau]
  have hm_int : Integrable (modDilTau 0 R) volume := integrable_modDilTau 0 hRpos.ne'
  have hψ_conv : (ψ : ℝ → ℂ) =
      modDilTau 0 R ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ₀S : ℝ → ℂ) := by
    obtain ⟨Mφ, hMφ⟩ := bdd_schwartz φ₀S
    refine (eq_of_fourier_eq
      ((bddAbove_norm_of_bdd hMφ).continuous_convolution_right_of_integrable
        (ContinuousLinearMap.mul ℂ ℂ) hm_int φ₀S.continuous)
      (integrable_mul_convolution hm_int φ₀S.integrable) ψ.continuous ψ.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable) ?_).symm
    ext ξ
    rw [Real.fourier_mul_convolution_eq hm_int φ₀S.integrable ξ, fourier_modDilTau 0 hRpos ξ, hFψ]
    simp [ηR, unitBumpSchwartz, HasCompactSupport.toSchwartzMap_toFun]
  have hψ_supp : ∀ ξ : ℝ, ξ ∉ Metric.closedBall (0 : ℝ) (2 * R) → 𝓕 (ψ : ℝ → ℂ) ξ = 0 := by
    intro ξ hξ; rw [hFψ]
    have hle : (unitBump.rOut : ℝ) ≤ dist (ξ / R) 0 := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos,
        show unitBump.rOut = 2 from rfl]
      linarith [not_le.mp (by simpa [Real.dist_eq] using hξ : ¬(|ξ| ≤ 2 * R))]
    simp [ηR, unitBumpComplex, unitBump.zero_of_le_dist hle]
  obtain ⟨g, hg_int, _, _, hg_lt⟩ := exists_integral_norm_convolution_sub_lt_of_compactFourier
    hK hK_ne ψ hψ_supp hε4
  refine ⟨g, hg_int, ?_⟩
  have htri := integral_norm_sub_le_three_add
    (integrable_mul_convolution hK hg_int) ψ.integrable φ₀S.integrable hf
  have hψ_lt' : ∫ x : ℝ, ‖(ψ x : ℂ) - φ₀S x‖ < ε / 4 := by simpa [hψ_conv, hm_eq] using hRlt
  have hφ₀_lt' : ∫ x : ℝ, ‖φ₀S x - f x‖ < ε / 2 := by simpa [hφ₀_eq] using hφ₀_lt
  linarith [htri, hg_lt, hψ_lt', hφ₀_lt']

private lemma sum_range_indicator_Ico {E : Type*} [AddCommMonoid E]
    (a h : ℝ) (hh : 0 ≤ h) (f : ℝ → E) (n : ℕ) (z : ℝ) :
    ∑ j ∈ Finset.range n, (Ico (a + j * h) (a + (j + 1) * h)).indicator f z =
      (Ico a (a + n * h)).indicator f z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : a ≤ a + (n : ℝ) * h := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : a + (n : ℝ) * h ≤ a + ((n : ℝ) + 1) * h := by nlinarith
      rw [show a + ((n + 1 : ℕ) : ℝ) * h = a + ((n : ℝ) + 1) * h from by push_cast; ring]
      by_cases hz1 : z ∈ Ico a (a + (n : ℝ) * h) <;>
        by_cases hz2 : z ∈ Ico (a + (n : ℝ) * h) (a + ((n : ℝ) + 1) * h)
      · exfalso; linarith [hz1.2, hz2.1]
      · simp only [Set.indicator_of_mem hz1, Set.indicator_of_notMem hz2, add_zero]
        rw [Set.indicator_of_mem (s := Ico a (a + ((n : ℝ) + 1) * h)) ⟨hz1.1, hz1.2.trans_le h2⟩]
      · simp only [Set.indicator_of_notMem hz1, Set.indicator_of_mem hz2, zero_add]
        rw [Set.indicator_of_mem (s := Ico a (a + ((n : ℝ) + 1) * h)) ⟨h1.trans hz2.1, hz2.2⟩]
      · have hz_not : z ∉ Ico a (a + ((n : ℝ) + 1) * h) := fun ⟨hla, hrb⟩ ↦
          if hlt : z < a + (n : ℝ) * h then hz1 ⟨hla, hlt⟩ else hz2 ⟨not_lt.mp hlt, hrb⟩
        simp only [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2,
          Set.indicator_of_notMem hz_not, add_zero]

/-- **Wiener's $L^1$ Ideal Density Theorem** (finite linear combinations of translates): if
$K \in L^1(\mathbb{R})$ has nowhere-vanishing Fourier transform, then finite linear combinations
of translates of $K$ are dense in $L^1(\mathbb{R})$. -/
theorem Integrable.exists_integral_norm_sum_translate_sub_lt_of_fourier_ne_zero {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0) {f : ℝ → ℂ}
    (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (y : Fin n → ℝ),
      ∫ x : ℝ, ‖(∑ i : Fin n, c i * K (x - y i)) - f x‖ < ε := by
  obtain ⟨g, hg_int, hg_lt⟩ :=
    hK.exists_integral_norm_convolution_sub_lt_of_fourier_ne_zero hK_ne hf (half_pos hε)
  have hε4 : 0 < ε / 4 := by positivity
  let C_K : ℝ := ∫ x : ℝ, ‖K x‖
  have hC_K : 0 ≤ C_K := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_int, hφ_lt⟩ :=
    exists_contDiff_compactSupport_integral_norm_sub_lt hg_int
      (div_pos hε4 (add_pos_of_nonneg_of_pos hC_K one_pos))
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall 0
  let A : ℝ := max R 0 + 1
  have hA_pos : 0 < A := by positivity
  have hφ_supp : ∀ z : ℝ, z ∉ Set.Ico (-A) A → φ z = 0 := fun z hz ↦ by
    by_contra hne
    have hz_cb : |z| ≤ R := by simpa [Real.dist_eq] using hR (subset_tsupport φ hne)
    exact hz ⟨by linarith [(abs_le.mp hz_cb).1, le_max_left R 0],
      by linarith [(abs_le.mp hz_cb).2, le_max_left R 0]⟩
  obtain ⟨Mφ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cd.continuous.continuousOn : ContinuousOn φ (Icc (-A) A))
  let Mφ : ℝ := max Mφ0 0
  have hMφ : ∀ z : ℝ, ‖φ z‖ ≤ Mφ := fun z ↦
    if hz : z ∈ Ico (-A) A then (hMφ0 z ⟨hz.1, hz.2.le⟩).trans (le_max_left _ _)
    else by rw [hφ_supp z hz, norm_zero]; exact le_max_right _ _
  let δ : ℝ := (ε / 4) / (2 * A * (C_K + Mφ + 1))
  have hδ_pos : 0 < δ := div_pos hε4 (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hφ_cd.continuous.continuousOn : ContinuousOn φ (Icc (-A) A))) δ hδ_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((hK.continuous_integral_norm_translate_sub 0).continuousAt (x := 0)) δ hδ_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * A / min δ₁ δ₂)
  have hN_pos : 0 < N := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN_gt
    linarith [div_pos (by positivity : 0 < 2 * A) (lt_min hδ₁_pos hδ₂_pos)]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := 2 * A / N
  have hh_pos : 0 < h := div_pos (by positivity) hN_real
  have hh_lt : h < min δ₁ δ₂ := by
    rw [div_lt_iff₀ hN_real]; linarith [(div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp hN_gt]
  let y : ℕ → ℝ := fun j ↦ -A + (j : ℝ) * h
  let c : ℕ → ℂ := fun j ↦ (h : ℂ) * φ (y j)
  have hNh : -A + (N : ℝ) * h = A := by simp [h, mul_div_cancel₀ _ hN_real.ne']; ring
  have hsub_Ico : ∀ j ∈ Finset.range N, Ico (y j) (y j + h) ⊆ Icc (-A) A := fun j hj w hw ↦ by
    have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
    have hy0 : -A ≤ y j := by dsimp [y]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    dsimp [y] at hw
    exact ⟨by linarith [hy0, hw.1],
      by linarith [hw.2, mul_le_mul_of_nonneg_right hj1 hh_pos.le, hNh]⟩
  have hpart : ∀ z : ℝ, φ z = ∑ j ∈ Finset.range N, (Ico (y j) (y j + h)).indicator φ z := by
    intro z
    rw [show ∑ j ∈ Finset.range N, (Ico (y j) (y j + h)).indicator φ z =
        (Ico (-A) (-A + (N : ℝ) * h)).indicator φ z by
      simpa only [y, add_assoc, ← add_one_mul] using
        sum_range_indicator_Ico (-A) h hh_pos.le φ N z, hNh]
    by_cases hz : z ∈ Ico (-A) A
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hφ_supp z hz]
  let D : ℕ → ℝ → ℝ → ℝ := fun j x z ↦
    (Ico (y j) (y j + h)).indicator (fun w ↦ ‖φ w * K (x - w) - φ (y j) * K (x - y j)‖) z
  have hD_int : ∀ j : ℕ, Integrable (fun p : ℝ × ℝ ↦ D j p.1 p.2) (volume.prod volume) := fun j ↦ by
    let ind : ℝ → ℝ := (Ico (y j) (y j + h)).indicator (fun _ ↦ Mφ)
    have hind_int : Integrable ind volume :=
      (integrableOn_const (C := Mφ) (hs := (measure_Ico_lt_top (a := y j)
        (b := y j + h)).ne)).integrable_indicator measurableSet_Ico
    have h1 : Integrable (fun p : ℝ × ℝ ↦ ind p.2 * ‖K (p.1 - p.2)‖) (volume.prod volume) := by
      simpa [ContinuousLinearMap.mul_apply'] using
        hind_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK.norm
    have h2 : Integrable (fun p : ℝ × ℝ ↦ ind p.2 * ‖K (p.1 - y j)‖) (volume.prod volume) := by
      simpa [mul_comm] using (hK.comp_sub_right (y j)).norm.mul_prod hind_int
    have haes1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.1 - p.2)) (volume.prod volume) := by
      simpa [ContinuousLinearMap.mul_apply', one_mul] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℂ))
          volume).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK.aestronglyMeasurable
    have hD_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ D j p.1 p.2) (volume.prod volume) := by
      rw [show (fun p : ℝ × ℝ ↦ D j p.1 p.2) = (Prod.snd ⁻¹' Ico (y j) (y j + h)).indicator
          (fun p : ℝ × ℝ ↦ ‖φ p.2 * K (p.1 - p.2) - φ (y j) * K (p.1 - y j)‖) from
        funext fun p ↦ by by_cases hp : p.2 ∈ Ico (y j) (y j + h) <;> simp [D, hp]]
      exact ((((hφ_cd.continuous.comp continuous_snd).aestronglyMeasurable.mul haes1).sub
        (aestronglyMeasurable_const.mul ((hK.comp_sub_right (y j)).aestronglyMeasurable
          |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).norm).indicator
          (measurableSet_Ico.preimage measurable_snd)
    refine Integrable.mono' (h1.add h2) hD_meas (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
    by_cases hp : p.2 ∈ Ico (y j) (y j + h)
    · simp only [ind, Pi.add_apply, Set.indicator_of_mem hp]
      refine (norm_sub_le _ _).trans ?_; simp_rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hMφ p.2) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hMφ (y j)) (norm_nonneg _))
    · simp [ind, hp]
  have hpt_err : ∀ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x -
      ∑ j ∈ Finset.range N, c j * K (x - y j)‖ ≤
      ∑ j ∈ Finset.range N, ∫ z : ℝ, D j x z := fun x ↦ by
    have hi_term : ∀ j : ℕ, Integrable
        ((Ico (y j) (y j + h)).indicator (fun w ↦ φ w * K (x - w))) volume := fun j ↦
      ((hK.comp_sub_left x).bdd_mul (c := Mφ) hφ_cd.continuous.aestronglyMeasurable
        (.of_forall hMφ)).indicator measurableSet_Ico
    have hi_const : ∀ j : ℕ, Integrable
        ((Ico (y j) (y j + h)).indicator (fun _ ↦ φ (y j) * K (x - y j))) volume := fun j ↦
      (integrableOn_const (C := φ (y j) * K (x - y j))
        (hs := (measure_Ico_lt_top (a := y j) (b := y j + h)).ne)).integrable_indicator
        measurableSet_Ico
    have hconv_sum : (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x = ∑ j ∈ Finset.range N,
        ∫ z : ℝ, (Ico (y j) (y j + h)).indicator (fun w ↦ φ w * K (x - w)) z := by
      have heq_f : (fun z : ℝ ↦ φ z * K (x - z)) = fun z : ℝ ↦
          ∑ j ∈ Finset.range N, (Ico (y j) (y j + h)).indicator (fun w ↦ φ w * K (x - w)) z := by
        ext z; conv_lhs => rw [hpart z, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hz : z ∈ Ico (y j) (y j + h) <;> simp [hz]
      conv_lhs =>
        rw [show (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x = ∫ z : ℝ, φ z * K (x - z) from
          by rw [convolution_mul_symm]; simp [convolution, ContinuousLinearMap.mul_apply'], heq_f]
      exact integral_fun_sum (Finset.range N) _ fun j _ ↦ hi_term j
    have hc_int : ∀ j : ℕ, c j * K (x - y j) =
        ∫ z : ℝ, (Ico (y j) (y j + h)).indicator (fun _ ↦ φ (y j) * K (x - y j)) z := fun j ↦ by
      rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
        add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le, Complex.real_smul]
      simp [c, mul_assoc]
    rw [hconv_sum]; simp_rw [hc_int, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← integral_sub (hi_term j) (hi_const j)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
    by_cases hz : z ∈ Ico (y j) (y j + h) <;> simp [D, hz]
  have hDj_bound : ∀ j ∈ Finset.range N, ∫ x : ℝ, ∫ z : ℝ, D j x z ≤ h * ((C_K + Mφ) * δ) := by
    intro j hj; rw [integral_integral_swap (hD_int j)]
    have hyj_mem : y j ∈ Icc (-A) A := hsub_Ico j hj ⟨le_rfl, lt_add_of_pos_right _ hh_pos⟩
    have hinner_le : ∀ z : ℝ, ∫ x : ℝ, D j x z ≤
        (Ico (y j) (y j + h)).indicator (fun _ ↦ (C_K + Mφ) * δ) z := fun z ↦ by
      by_cases hz : z ∈ Ico (y j) (y j + h)
      · rw [Set.indicator_of_mem hz]
        have hlt_h : z - y j < min δ₁ δ₂ :=
          (sub_lt_iff_lt_add'.mpr hz.2).trans hh_lt
        have hφ_lt' : ‖φ z - φ (y j)‖ < δ := by
          simpa [dist_eq_norm] using hδ₁ z (hsub_Ico j hj hz) (y j) hyj_mem (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
            exact hlt_h.trans_le (min_le_left _ _))
        have hK_lt' : ∫ x : ℝ, ‖K (x - (z - y j)) - K x‖ < δ := by
          have hd := hδ₂ (by
            rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.1)]
            exact hlt_h.trans_le (min_le_right _ _))
          simp only [sub_zero, sub_self, norm_zero, integral_zero, dist_zero_right,
            Real.norm_eq_abs] at hd
          exact (le_abs_self _).trans_lt hd
        have hi1 := (hK.comp_sub_right z).norm.const_mul ‖φ z - φ (y j)‖
        have hi2 := ((hK.comp_sub_right z).sub (hK.comp_sub_right (y j))).norm.const_mul ‖φ (y j)‖
        have hle_pt : ∫ x : ℝ, D j x z ≤ (∫ x : ℝ, ‖φ z - φ (y j)‖ * ‖K (x - z)‖) +
            ∫ x : ℝ, ‖φ (y j)‖ * ‖K (x - z) - K (x - y j)‖ := by
          refine (integral_mono (by
            simp_rw [D, Set.indicator_of_mem hz]
            exact (((hK.comp_sub_right z).const_mul _).sub
              ((hK.comp_sub_right (y j)).const_mul _)).norm) (hi1.add hi2) fun x ↦ ?_).trans_eq
            (integral_add hi1 hi2)
          simp only [D, Set.indicator_of_mem hz]
          calc ‖φ z * K (x - z) - φ (y j) * K (x - y j)‖
              = ‖(φ z - φ (y j)) * K (x - z) + φ (y j) * (K (x - z) - K (x - y j))‖ := by
                congr 1; ring
            _ ≤ ‖φ z - φ (y j)‖ * ‖K (x - z)‖ + ‖φ (y j)‖ * ‖K (x - z) - K (x - y j)‖ := by
                rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        rw [integral_const_mul, integral_const_mul, integral_sub_right_eq_self (fun u ↦ ‖K u‖) z,
          show (fun x : ℝ ↦ ‖K (x - z) - K (x - y j)‖) =
            fun x : ℝ ↦ ‖K ((x - y j) - (z - y j)) - K (x - y j)‖ from funext fun _ ↦ by ring_nf,
          integral_sub_right_eq_self (fun u ↦ ‖K (u - (z - y j)) - K u‖) (y j)] at hle_pt
        have h1 : ‖φ z - φ (y j)‖ * C_K ≤ δ * C_K := mul_le_mul_of_nonneg_right hφ_lt'.le hC_K
        have h2 : ‖φ (y j)‖ * ∫ x : ℝ, ‖K (x - (z - y j)) - K x‖ ≤ Mφ * δ :=
          mul_le_mul (hMφ (y j)) hK_lt'.le (integral_nonneg fun _ ↦ norm_nonneg _)
            (le_trans (norm_nonneg _) (hMφ (y j)))
        linarith
      · rw [Set.indicator_of_notMem hz]; simp [D, hz]
    refine (integral_mono (hD_int j).integral_prod_right
      ((integrableOn_const (C := (C_K + Mφ) * δ)
        (hs := (measure_Ico_lt_top (a := y j) (b := y j + h)).ne)).integrable_indicator
        measurableSet_Ico) hinner_le).trans_eq ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real, Real.volume_Ico,
      add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul]
  let S : ℝ → ℂ := fun x ↦ ∑ j ∈ Finset.range N, c j * K (x - y j)
  have hS_int : Integrable S volume :=
    integrable_fun_sum (Finset.range N) fun j _ ↦ (hK.comp_sub_right (y j)).const_mul (c j)
  have hS_conv : ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x - S x‖ < ε / 4 := by
    have hDj_x_int : ∀ j ∈ Finset.range N, Integrable (fun x : ℝ ↦ ∫ z : ℝ, D j x z) volume :=
      fun j _ ↦ (hD_int j).integral_prod_left
    calc ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x - S x‖
        ≤ ∫ x : ℝ, ∑ j ∈ Finset.range N, ∫ z : ℝ, D j x z :=
          integral_mono ((integrable_mul_convolution hK hφ_int).sub hS_int).norm
            (integrable_fun_sum (Finset.range N) hDj_x_int) hpt_err
      _ = ∑ j ∈ Finset.range N, ∫ x : ℝ, ∫ z : ℝ, D j x z :=
          integral_fun_sum (Finset.range N) _ hDj_x_int
      _ ≤ ∑ _j ∈ Finset.range N, h * ((C_K + Mφ) * δ) := Finset.sum_le_sum hDj_bound
      _ = 2 * A * (C_K + Mφ) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            show (N : ℝ) * h = 2 * A from by simp [h, mul_div_cancel₀ _ hN_real.ne']]; ring
      _ < ε / 4 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * A * (C_K + Mφ + 1))]
          nlinarith [hA_pos, hε4, hC_K]
  have hconv_diff : ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x -
      (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖ < ε / 4 := by
    have hKg_ae : ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ K y * g (x - y)) volume := by
      simpa [ContinuousLinearMap.mul_apply'] using
        (hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg_int).prod_right_ae
    have heq : (fun x : ℝ ↦ ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x -
        (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖) =ᵐ[volume]
        fun x : ℝ ↦ ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ - g)) x‖ := by
      filter_upwards [hKg_ae] with x hgx
      have hKφ_int : Integrable (fun y : ℝ ↦ K y * φ (x - y)) volume := by
        rw [show (fun y : ℝ ↦ K y * φ (x - y)) = fun y ↦ φ (x - y) * K y from
          funext fun _ ↦ mul_comm _ _]
        exact hK.bdd_mul (c := Mφ)
          (hφ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (.of_forall fun y ↦ hMφ (x - y))
      simp only [convolution, ContinuousLinearMap.mul_apply', Pi.sub_apply, mul_sub]
      rw [← integral_sub hKφ_int hgx]
    rw [integral_congr_ae heq]
    calc ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ - g)) x‖
        ≤ C_K * ∫ x : ℝ, ‖(φ - g) x‖ := integral_norm_convolution_le hK (hφ_int.sub hg_int)
      _ ≤ C_K * ((ε / 4) / (C_K + 1)) := mul_le_mul_of_nonneg_left (by simpa using hφ_lt.le) hC_K
      _ < ε / 4 := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [hε4, hC_K]
  have htri := integral_norm_sub_le_three_add hS_int (integrable_mul_convolution hK hφ_int)
    (integrable_mul_convolution hK hg_int) hf
  have hS_conv' : ∫ x : ℝ, ‖S x - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ) x‖ < ε / 4 := by
    simpa only [norm_sub_rev] using hS_conv
  refine ⟨N, fun i ↦ c i, fun i ↦ y i, ?_⟩; dsimp only
  have hS_eq : ∀ x : ℝ, ∑ i : Fin N, c ↑i * K (x - y ↑i) = S x := fun x ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ c j * K (x - y j)) N
  simp_rw [hS_eq]; exact htri.trans_lt (by linarith [hS_conv', hconv_diff, hg_lt])

section TauberianAndWitnesses

/-- **Wiener's $L^1$ Tauberian Theorem**: if $K \in L^1(\mathbb{R})$ has nowhere-vanishing Fourier
transform and $\phi \in L^\infty(\mathbb{R})$ satisfies
$\int_{\mathbb{R}} K(v - u)\,\phi(u)\,du = 0$ for all $v \in \mathbb{R}$, then $\phi = 0$
almost everywhere. -/
theorem Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_of_fourier_ne_zero {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0) {φ : ℝ → ℂ}
    (hφ : MemLp φ ⊤ volume) (hconv : ∀ v : ℝ, ∫ u : ℝ, K (v - u) * φ u = 0) :
    φ =ᵐ[volume] 0 := by
  have hlt : eLpNormEssSup φ volume < ⊤ := by
    rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable]; exact hφ.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup φ volume).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hφ_ae : ∀ᵐ u ∂volume, ‖φ u‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with u hu
    simpa [toReal_eNorm] using ENNReal.toReal_mono hlt.ne hu
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hφ.locallyIntegrable le_top)
    fun η hη_cd hη_cs ↦ norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      (norm_nonneg _))
  rw [zero_add]
  let f : ℝ → ℂ := fun x ↦ (η (-x) : ℂ)
  have hf_int : Integrable f volume := by
    have hη_int := (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs (μ := volume)).comp_neg
    simpa [Complex.ofRealCLM_apply, f] using Complex.ofRealCLM.integrable_comp hη_int
  let ε : ℝ := δ / (M + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨g, hg_int, hg_lt⟩ :=
    hK.exists_integral_norm_convolution_sub_lt_of_fourier_ne_zero hK_ne hf_int hε
  have hconv_zero : ∫ u : ℝ, (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u) * φ u = 0 := by
    have hconv_u : ∀ u : ℝ, (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u) =
        ((fun t ↦ g (-t)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun t ↦ K (-t)) u := fun u ↦ by
      rw [convolution_mul_symm]; simp only [convolution, ContinuousLinearMap.mul_apply']
      rw [← integral_neg_eq_self (fun w : ℝ ↦ g w * K (-u - w)) volume]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf)
    simp_rw [hconv_u]
    refine integral_convolution_mul_eq_zero hg_int.comp_neg hK.comp_neg hφ.aestronglyMeasurable
      hφ_ae fun w ↦ by simpa [neg_sub] using hconv w
  have hmul_bdd : ∀ {h : ℝ → ℂ}, Integrable h volume → Integrable (fun u ↦ h u * φ u) volume :=
    fun {h} hh ↦ Integrable.mono' (hh.norm.const_mul M)
      (hh.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (by
        filter_upwards [hφ_ae] with u hu
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hη_eq : ∫ u : ℝ, η u • φ u =
      ∫ u : ℝ, (f (-u) - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u)) * φ u := by
    rw [show (fun u : ℝ ↦ η u • φ u) = fun u : ℝ ↦ f (-u) * φ u from funext fun _ ↦ by
      simp [f, Complex.real_smul], ← sub_zero (∫ u : ℝ, f (-u) * φ u), ← hconv_zero,
      ← integral_sub (hmul_bdd hf_int.comp_neg)
        (hmul_bdd (integrable_mul_convolution hK hg_int).comp_neg)]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hη_eq]
  calc ‖∫ u : ℝ, (f (-u) - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u)) * φ u‖
      ≤ ∫ u : ℝ, ‖(f (-u) - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u)) * φ u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, M * ‖f (-u) - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (-u)‖ := by
        refine integral_mono_ae
          (hmul_bdd ((hf_int.comp_neg).sub (integrable_mul_convolution hK hg_int).comp_neg)).norm
          (((hf_int.comp_neg).sub
            (integrable_mul_convolution hK hg_int).comp_neg).norm.const_mul M) ?_
        filter_upwards [hφ_ae] with u hu
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = M * ∫ x : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x - f x‖ := by
        rw [integral_const_mul, integral_neg_eq_self
          (fun x : ℝ ↦ ‖f x - (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖) volume]
        simp_rw [norm_sub_rev]
    _ ≤ M * ε := mul_le_mul_of_nonneg_left hg_lt.le hM
    _ ≤ δ := by dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [hδ]

/-- Pointwise-bounded variant of Wiener's $L^1$ Tauberian theorem. -/
theorem Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_of_norm_le {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0) {φ : ℝ → ℂ}
    (hφ_meas : AEStronglyMeasurable φ volume) {M : ℝ} (hφ_bdd : ∀ x : ℝ, ‖φ x‖ ≤ M)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, K (v - u) * φ u = 0) : φ =ᵐ[volume] 0 :=
  hK.ae_eq_zero_of_integral_sub_mul_eq_zero_of_fourier_ne_zero hK_ne
    (memLp_top_of_bound hφ_meas M (.of_forall hφ_bdd)) hconv

/-- **Wiener's $L^1(\mathbb{R})$ Tauberian uniqueness theorem** (smooth-transform form).
Preserves the `Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero` signature assuming
`ContDiff ℝ ∞ (𝓕 K)`; proved directly by kernel reflection from
`Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_of_norm_le` without requiring smoothness. -/
theorem Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero {K ϕ : ℝ → ℂ}
    (hK : Integrable K volume) (hK_smooth : ContDiff ℝ ∞ (𝓕 K))
    (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0)
    (hϕ_meas : AEStronglyMeasurable ϕ volume)
    (hϕ_bdd : ∃ M : ℝ, ∀ u : ℝ, ‖ϕ u‖ ≤ M)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, K (u - v) * ϕ u = 0) :
    ϕ =ᵐ[volume] 0 := by
  let _ := hK_smooth
  obtain ⟨M, hM⟩ := hϕ_bdd
  have hK'_ne : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ K (-x)) ξ ≠ 0 := fun ξ ↦ by
    have heq : 𝓕 (fun x : ℝ ↦ K (-x)) ξ = 𝓕 K (-ξ) := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg_eq_self _ volume]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [real_inner_eq, smul_eq_mul, neg_neg]
      rw [show -2 * π * (-v * ξ) = -2 * π * (v * -ξ) by ring]
    rw [heq]; exact hK_ne (-ξ)
  exact hK.comp_neg.ae_eq_zero_of_integral_sub_mul_eq_zero_of_norm_le
    hK'_ne hϕ_meas hM fun v ↦ by simpa [neg_sub] using hconv v

/-- Real-valued version of Wiener's $L^1$ Tauberian theorem. -/
theorem Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero_real {K : ℝ → ℝ}
    (hK : Integrable K volume) (hK_ne : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (K x : ℂ)) ξ ≠ 0)
    {φ : ℝ → ℝ} (hφ : MemLp φ ⊤ volume) (hconv : ∀ v : ℝ, ∫ u : ℝ, K (v - u) * φ u = 0) :
    φ =ᵐ[volume] 0 := by
  have hlt : eLpNormEssSup φ volume < ⊤ := by
    rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable]; exact hφ.eLpNorm_lt_top
  have hφ_ae : ∀ᵐ u ∂volume, ‖φ u‖ ≤ (eLpNormEssSup φ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with u hu
    simpa [toReal_eNorm] using ENNReal.toReal_mono hlt.ne hu
  have hconv_c : ∀ v : ℝ, ∫ u : ℝ, (K (v - u) : ℂ) * (φ u : ℂ) = 0 := fun v ↦ by
    have hint : Integrable (fun u : ℝ ↦ K (v - u) * φ u) volume :=
      Integrable.mono' ((hK.comp_sub_left v).norm.const_mul (eLpNormEssSup φ volume).toReal)
        ((hK.comp_sub_left v).aestronglyMeasurable.mul hφ.aestronglyMeasurable) (by
          filter_upwards [hφ_ae] with u hu
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    rw [← show ((∫ u : ℝ, K (v - u) * φ u : ℝ) : ℂ) = ∫ u : ℝ, (K (v - u) : ℂ) * (φ u : ℂ) by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint).symm]
    simp [hconv v]
  filter_upwards [hK.ofReal.ae_eq_zero_of_integral_sub_mul_eq_zero_of_fourier_ne_zero hK_ne
    hφ.ofReal hconv_c] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- Non-vacuity witness for Wiener's $L^1$ Tauberian theorem using the Gaussian kernel
$K(x) = e^{-x^2}$. -/
theorem gaussian_ae_eq_zero_of_integral_sub_mul_eq_zero {φ : ℝ → ℝ} (hφ : MemLp φ ⊤ volume)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, Real.exp (-(v - u) ^ 2) * φ u = 0) : φ =ᵐ[volume] 0 := by
  let K : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  have hK : Integrable K volume := by
    simpa [K] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  refine hK.ae_eq_zero_of_integral_sub_mul_eq_zero_real (fun ξ ↦ ?_) hφ hconv
  rw [Real.fourier_eq']; simp_rw [real_inner_eq, smul_eq_mul]
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * π * (v * ξ)) * Complex.I) * (K v : ℂ)) =
      fun v : ℝ ↦ Complex.exp (Complex.I * ↑(-2 * π * ξ) * ↑v) *
        Complex.exp (-(1 : ℂ) * (v : ℂ) ^ 2) := by
    ext v; dsimp only [K]; rw [Complex.ofReal_exp]; congr 1
    all_goals (congr 1; push_cast; ring)
  rw [heq, _root_.fourierIntegral_gaussian (by simp : (0 : ℂ).re < 1)]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [ne_eq, Complex.cpow_eq_zero_iff]
  rintro ⟨h0, _⟩; norm_cast at h0; linarith [Real.pi_pos]

/-- Sharpness witness showing that the nonvanishing hypothesis $\widehat{K}(\xi) \neq 0$ cannot
be dropped: there exists $K \in L^1(\mathbb{R})$ with $\widehat{K}(0) = 0$ and
$K \star 1 \equiv 0$ while the constant function $1$ is not almost everywhere zero. -/
theorem exists_integrable_fourier_zero_and_const_one_convolution_zero :
    ∃ K : ℝ → ℂ, Integrable K volume ∧ 𝓕 K 0 = 0 ∧
      (∀ v : ℝ, ∫ u : ℝ, K (v - u) * (1 : ℂ) = 0) ∧ ¬((fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume] 0) := by
  have hb_int : Integrable unitBumpComplex volume :=
    contDiff_unitBumpComplex.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_unitBumpComplex
  let K : ℝ → ℂ := fun x ↦ unitBumpComplex (x - 1) - unitBumpComplex x
  have hK_zero : ∫ x : ℝ, K x = 0 := by
    rw [integral_sub (hb_int.comp_sub_right 1) hb_int,
      integral_sub_right_eq_self unitBumpComplex 1, sub_self]
  refine ⟨K, (hb_int.comp_sub_right 1).sub hb_int,
    by rw [Real.fourier_eq']; simpa [real_inner_eq] using hK_zero,
    fun v ↦ by simp_rw [mul_one]; rw [integral_sub_left_eq_self K volume v, hK_zero],
    fun h_ae ↦ ?_⟩
  have h0 : volume (Icc (0 : ℝ) 1) = 0 := measure_mono_null (fun _ _ ↦ by simp) (ae_iff.mp h_ae)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h0
  exact one_ne_zero h0

end TauberianAndWitnesses

end LocalAndGlobalDensity

end MeasureTheory

end
