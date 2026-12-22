module

public import PaperLib.Analysis.Sobolev.ComplexW12.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth `ℂ → ℂ` Chain Rule on `W^{1,p}` Pairs and `W^{1,2}(Ω; ℂ)`

This module establishes the 2D weak chain rule for compositions `F ∘ (u₁ + i u₂)` of globally `C¹`
Lipschitz maps `F : ℂ → ℂ` (`F 0 = 0`) with pairs of `TauCeti.W1p` functions (`1 ≤ p < ∞`),
together with the continuous nonlinear composition operator `TauCeti.W12Complex.contDiffComp` on
`W^{1,2}(Ω, μ; ℂ)`.

## Main declarations

* `TauCeti.compGradRe`, `TauCeti.compGradIm`, `TauCeti.norm_compGradRe_le`,
  `TauCeti.norm_compGradIm_le`.
* `TauCeti.hasWeakFDerivOn_comp_w1p_pair_re`, `TauCeti.hasWeakFDerivOn_comp_w1p_pair_im`.
* `TauCeti.exists_contDiffComp`, `TauCeti.W12Complex.contDiffComp`,
  `TauCeti.W12Complex.value_contDiffComp_ae`, `TauCeti.W12Complex.gradRe_contDiffComp_ae`,
  `TauCeti.W12Complex.gradIm_contDiffComp_ae`, `TauCeti.tendsto_L2_of_dominated_real`,
  `TauCeti.W12Complex.continuous_contDiffComp`.

## References

* Jay Gopalakrishnan, Michael Neunteufel, *Guided modes of helical waveguides*, arXiv:2506.03276
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology


section ChainRuleAndRadialTrunc

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Real gradient formula for composing a `W^{1,p}` pair with `F : ℂ → ℂ`. -/
def compGradRe (F : ℂ → ℂ) (z : ℂ) (g₁ g₂ : E) : E :=
  (fderiv ℝ F z 1).re • g₁ + (fderiv ℝ F z Complex.I).re • g₂

/-- Imaginary gradient formula for composing a `W^{1,p}` pair with `F : ℂ → ℂ`. -/
def compGradIm (F : ℂ → ℂ) (z : ℂ) (g₁ g₂ : E) : E :=
  (fderiv ℝ F z 1).im • g₁ + (fderiv ℝ F z Complex.I).im • g₂

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem compGradRe_def (F : ℂ → ℂ) (z : ℂ) (g₁ g₂ : E) :
    compGradRe F z g₁ g₂ = (fderiv ℝ F z 1).re • g₁ + (fderiv ℝ F z Complex.I).re • g₂ := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem compGradIm_def (F : ℂ → ℂ) (z : ℂ) (g₁ g₂ : E) :
    compGradIm F z g₁ g₂ = (fderiv ℝ F z 1).im • g₁ + (fderiv ℝ F z Complex.I).im • g₂ := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp]
theorem compGradRe_zero (F : ℂ → ℂ) (z : ℂ) : compGradRe F z (0 : E) 0 = 0 := by
  simp [compGradRe_def]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp]
theorem compGradIm_zero (F : ℂ → ℂ) (z : ℂ) : compGradIm F z (0 : E) 0 = 0 := by
  simp [compGradIm_def]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp]
theorem compGradRe_smul (F : ℂ → ℂ) (z : ℂ) (c : ℝ) (g₁ g₂ : E) :
    compGradRe F z (c • g₁) (c • g₂) = c • compGradRe F z g₁ g₂ := by
  simp only [compGradRe_def, smul_add, smul_comm _ c]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp]
theorem compGradIm_smul (F : ℂ → ℂ) (z : ℂ) (c : ℝ) (g₁ g₂ : E) :
    compGradIm F z (c • g₁) (c • g₂) = c • compGradIm F z g₁ g₂ := by
  simp only [compGradIm_def, smul_add, smul_comm _ c]


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_compGradRe_le {F : ℂ → ℂ} {M : ℝ} (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ M)
    (z : ℂ) (g₁ g₂ : E) : ‖compGradRe F z g₁ g₂‖ ≤ M * (‖g₁‖ + ‖g₂‖) := by
  have h1 : |(fderiv ℝ F z 1).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans ((fderiv ℝ F z).le_opNorm 1 |>.trans (by simpa using hM z))
  have h2 : |(fderiv ℝ F z Complex.I).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans
      ((fderiv ℝ F z).le_opNorm Complex.I |>.trans (by simpa using hM z))
  have htri : ‖compGradRe F z g₁ g₂‖ ≤
      |(fderiv ℝ F z 1).re| * ‖g₁‖ + |(fderiv ℝ F z Complex.I).re| * ‖g₂‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  nlinarith [norm_nonneg g₁, norm_nonneg g₂]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_compGradIm_le {F : ℂ → ℂ} {M : ℝ} (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ M)
    (z : ℂ) (g₁ g₂ : E) : ‖compGradIm F z g₁ g₂‖ ≤ M * (‖g₁‖ + ‖g₂‖) := by
  have h1 : |(fderiv ℝ F z 1).im| ≤ M :=
    (Complex.abs_im_le_norm _).trans ((fderiv ℝ F z).le_opNorm 1 |>.trans (by simpa using hM z))
  have h2 : |(fderiv ℝ F z Complex.I).im| ≤ M :=
    (Complex.abs_im_le_norm _).trans
      ((fderiv ℝ F z).le_opNorm Complex.I |>.trans (by simpa using hM z))
  have htri : ‖compGradIm F z g₁ g₂‖ ≤
      |(fderiv ℝ F z 1).im| * ‖g₁‖ + |(fderiv ℝ F z Complex.I).im| * ‖g₂‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  nlinarith [norm_nonneg g₁, norm_nonneg g₂]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_comp_pair_re {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F)
    (φ₁ φ₂ : 𝓓(Omega, ℝ)) (x : E) :
    HasFDerivAt (fun y ↦ (F ((φ₁ y : ℂ) + Complex.I * (φ₂ y : ℂ))).re)
      (innerSL ℝ (compGradRe F ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ))
        (∇ (φ₁ : E → ℝ) x) (∇ (φ₂ : E → ℝ) x))) x := by
  have h1 : HasFDerivAt (fun y ↦ ((φ₁ y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ₁ : E → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((φ₁.contDiff.differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ Complex.I * ((φ₂ y : ℝ) : ℂ))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp (fderiv ℝ (φ₂ : E → ℝ) x)) x := by
    have hsm : HasFDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I) (φ₂ x) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [Complex.real_smul, mul_comm])
    exact hsm.comp x ((φ₂.contDiff.differentiable (by simp)) x).hasFDerivAt
  refine ((Complex.reCLM.hasFDerivAt.comp _
    (((hF.differentiable one_ne_zero) _).hasFDerivAt)).comp x (h1.add h2)).congr_fderiv ?_
  ext v
  simp only [compGradRe, ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    Complex.reCLM_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
    inner_gradient_left (𝕜 := ℝ)]
  have hlin : fderiv ℝ F ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ))
      ((fderiv ℝ (φ₁ : E → ℝ) x v : ℂ) + (fderiv ℝ (φ₂ : E → ℝ) x v) • Complex.I) =
      (fderiv ℝ (φ₁ : E → ℝ) x v) • fderiv ℝ F ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) 1 +
      (fderiv ℝ (φ₂ : E → ℝ) x v) • fderiv ℝ F ((φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)) Complex.I := by
    rw [map_add, map_smul, show ((fderiv ℝ (φ₁ : E → ℝ) x v : ℝ) : ℂ) =
      (fderiv ℝ (φ₁ : E → ℝ) x v) • (1 : ℂ) by simp [Complex.real_smul], map_smul]
  rw [hlin]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- 2D weak chain rule for a pair `(u₁, u₂)` of `W^{1,p}(Ω, μ; ℝ)` functions (`1 ≤ p < ∞`) and
a globally `C¹` Lipschitz map `F : ℂ → ℂ` with `F 0 = 0`: real part. -/
theorem hasWeakFDerivOn_comp_w1p_pair_re {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ))
    (hF0 : F 0 = 0) (u₁ u₂ : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega
      (fun x ↦ (F ((W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ))).re)
      (fun x ↦ innerSL ℝ (compGradRe F ((W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ))
        (W1p.gradient u₁ x) (W1p.gradient u₂ x))) := by
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVO ↦ ?_
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM z)
  have hcont_df : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  set w₁ := W1p.restrictL hVΩ u₁; set w₂ := W1p.restrictL hVΩ u₂
  obtain ⟨a₁, ha₁_mem, ha₁⟩ := mem_closure_iff_seq_limit.mp
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hVc hVO u₁)
  obtain ⟨a₂, ha₂_mem, ha₂⟩ := mem_closure_iff_seq_limit.mp
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hVc hVO u₂)
  choose φ₁ hφ₁ using ha₁_mem; choose φ₂ hφ₂ using ha₂_mem
  have hv₁ : Tendsto (fun n ↦ W1p.value (a₁ n)) atTop (𝓝 (W1p.value w₁)) :=
    (W1p.value.continuous.tendsto w₁).comp ha₁
  have hv₂ : Tendsto (fun n ↦ W1p.value (a₂ n)) atTop (𝓝 (W1p.value w₂)) :=
    (W1p.value.continuous.tendsto w₂).comp ha₂
  have hg₁ : Tendsto (fun n ↦ W1p.gradient (a₁ n)) atTop (𝓝 (W1p.gradient w₁)) :=
    (W1p.gradient.continuous.tendsto w₁).comp ha₁
  have hg₂ : Tendsto (fun n ↦ W1p.gradient (a₂ n)) atTop (𝓝 (W1p.gradient w₂)) :=
    (W1p.gradient.continuous.tendsto w₂).comp ha₂
  obtain ⟨ns, hns, hns_ae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hv₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_ae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv₂.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  set idx : ℕ → ℕ := fun i ↦ ns (ms i)
  have hidx : StrictMono idx := hns.comp hms
  set zₙ : ℕ → E → ℂ := fun i x ↦ (W1p.value (a₁ (idx i)) x : ℂ) +
    Complex.I * (W1p.value (a₂ (idx i)) x : ℂ)
  set z : E → ℂ := fun x ↦ (W1p.value w₁ x : ℂ) + Complex.I * (W1p.value w₂ x : ℂ)
  have hz_ae : ∀ᵐ x ∂mu.restrict (V : Set E), Tendsto (fun i ↦ zₙ i x) atTop (𝓝 (z x)) := by
    filter_upwards [hns_ae₁.mono fun x hx ↦ hx.comp hms.tendsto_atTop, hms_ae₂] with x h1 h2
    exact (Complex.continuous_ofReal.tendsto _ |>.comp h1).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp h2).const_mul Complex.I)
  have hweak_i (i : ℕ) : HasWeakFDerivOn mu V (fun x ↦ (F (zₙ i x)).re)
      (fun x ↦ innerSL ℝ (compGradRe F (zₙ i x)
        (W1p.gradient (a₁ (idx i)) x) (W1p.gradient (a₂ (idx i)) x))) := by
    have htest : HasWeakFDerivOn mu Omega
        (fun x ↦ (F ((φ₁ (idx i) x : ℂ) + Complex.I * (φ₂ (idx i) x : ℂ))).re)
        (fun x ↦ innerSL ℝ (compGradRe F ((φ₁ (idx i) x : ℂ) + Complex.I * (φ₂ (idx i) x : ℂ))
          (∇ (φ₁ (idx i) : E → ℝ) x) (∇ (φ₂ (idx i) : E → ℝ) x))) := by
      have hcd : ContDiff ℝ 1
          (fun x ↦ (F ((φ₁ (idx i) x : ℂ) + Complex.I * (φ₂ (idx i) x : ℂ))).re) :=
        Complex.reCLM.contDiff.comp (hF.comp
          (((Complex.ofRealCLM.contDiff.comp (φ₁ (idx i)).contDiff).of_le (by simp)).add
            (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (φ₂ (idx i)).contDiff).of_le
              (by simp)))))
      rw [← show fderiv ℝ (fun x ↦ (F ((φ₁ (idx i) x : ℂ) + Complex.I * (φ₂ (idx i) x : ℂ))).re) =
          _ from funext fun x ↦ (hasFDerivAt_comp_pair_re hF (φ₁ (idx i)) (φ₂ (idx i)) x).fderiv]
      exact hasWeakFDerivOn_of_differentiableOn
        ((hcd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ (hasFDerivAt_comp_pair_re hF (φ₁ (idx i)) (φ₂ (idx i)) x).differentiableAt
    have hv1 : W1p.value (a₁ (idx i)) =ᵐ[mu.restrict (V : Set E)] (φ₁ (idx i) : E → ℝ) := by
      rw [← hφ₁ (idx i)]; exact W1p.value_restrictL_ofTestFunctionₗ_ae hVΩ _
    have hv2 : W1p.value (a₂ (idx i)) =ᵐ[mu.restrict (V : Set E)] (φ₂ (idx i) : E → ℝ) := by
      rw [← hφ₂ (idx i)]; exact W1p.value_restrictL_ofTestFunctionₗ_ae hVΩ _
    have hg1 : W1p.gradient (a₁ (idx i)) =ᵐ[mu.restrict (V : Set E)] ∇ (φ₁ (idx i) : E → ℝ) := by
      rw [← hφ₁ (idx i)]
      exact (W1p.gradient_restrictL_ae hVΩ _).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ)
          (by rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae p _))
    have hg2 : W1p.gradient (a₂ (idx i)) =ᵐ[mu.restrict (V : Set E)] ∇ (φ₂ (idx i) : E → ℝ) := by
      rw [← hφ₂ (idx i)]
      exact (W1p.gradient_restrictL_ae hVΩ _).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ)
          (by rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae p _))
    refine ((htest.mono hVΩ).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hv1, hv2] with x h1 h2; simp [zₙ, h1, h2]
    · filter_upwards [hv1, hv2, hg1, hg2] with x h1 h2 h3 h4; simp [zₙ, h1, h2, h3, h4]
  have hz_memLp : MemLp z p (mu.restrict (V : Set E)) :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp (W1p.value w₁))).add
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp (W1p.value w₂))).const_mul Complex.I)
  have hF_memLp : MemLp (fun x ↦ (F (z x)).re) p (mu.restrict (V : Set E)) :=
    Complex.reCLM.comp_memLp' (hlip.comp_memLp hF0 hz_memLp)
  have hc1 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w 1).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hc2 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w Complex.I).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hG_memLp : MemLp (fun x ↦ compGradRe F (z x) (W1p.gradient w₁ x) (W1p.gradient w₂ x)) p
      (mu.restrict (V : Set E)) :=
    MemLp.of_le (((Lp.memLp (W1p.gradient w₁)).norm.add
        (Lp.memLp (W1p.gradient w₂)).norm).const_mul (M : ℝ))
      (((hc1.comp_aestronglyMeasurable hz_memLp.aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable _)).add
        ((hc2.comp_aestronglyMeasurable hz_memLp.aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun x ↦ by
        change ‖compGradRe F (z x) (W1p.gradient w₁ x) (W1p.gradient w₂ x)‖ ≤
          ‖(M : ℝ) * (‖W1p.gradient w₁ x‖ + ‖W1p.gradient w₂ x‖)‖
        rw [Real.norm_of_nonneg (mul_nonneg M.coe_nonneg
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact norm_compGradRe_le hM (z x) (W1p.gradient w₁ x) (W1p.gradient w₂ x))
  have hconv_val : Tendsto (fun i ↦ ∫⁻ x in (V : Set E),
      ‖(F (zₙ i x)).re - (F (z x)).re‖ₑ ∂mu) atTop (𝓝 0) := by
    have h1 := (tendsto_lintegral_enorm_sub_of_tendsto_Lp hv₁).comp hidx.tendsto_atTop
    have h2 := (tendsto_lintegral_enorm_sub_of_tendsto_Lp hv₂).comp hidx.tendsto_atTop
    have hsum : Tendsto (fun i ↦ (M : ℝ≥0∞) *
        ((∫⁻ x in (V : Set E), ‖W1p.value (a₁ (idx i)) x - W1p.value w₁ x‖ₑ ∂mu) +
         (∫⁻ x in (V : Set E), ‖W1p.value (a₂ (idx i)) x - W1p.value w₂ x‖ₑ ∂mu)))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) (h1.add h2)
        (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun i ↦ ?_
    rw [← lintegral_add_left' (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hre_le : ‖(F (zₙ i x)).re - (F (z x)).re‖ ≤ ‖F (zₙ i x) - F (z x)‖ := by
      rw [← Complex.sub_re, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have hlip_le : ‖F (zₙ i x) - F (z x)‖ ≤ (M : ℝ) * ‖zₙ i x - z x‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (zₙ i x) (z x)
    have hz_le : ‖zₙ i x - z x‖ ≤
        ‖W1p.value (a₁ (idx i)) x - W1p.value w₁ x‖ +
        ‖W1p.value (a₂ (idx i)) x - W1p.value w₂ x‖ := by
      rw [show zₙ i x - z x = ((W1p.value (a₁ (idx i)) x - W1p.value w₁ x : ℝ) : ℂ) +
        Complex.I * ((W1p.value (a₂ (idx i)) x - W1p.value w₂ x : ℝ) : ℂ) by
          simp only [zₙ, z]; push_cast; ring]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real])
    calc ‖(F (zₙ i x)).re - (F (z x)).re‖ₑ
        ≤ ENNReal.ofReal ((M : ℝ) * (‖W1p.value (a₁ (idx i)) x - W1p.value w₁ x‖ +
            ‖W1p.value (a₂ (idx i)) x - W1p.value w₂ x‖)) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hre_le.trans (hlip_le.trans
            (mul_le_mul_of_nonneg_left hz_le M.coe_nonneg)))
      _ = _ := by
          rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hzn_meas (i : ℕ) : AEStronglyMeasurable (zₙ i) (mu.restrict (V : Set E)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)).const_mul Complex.I)
  have hconv_g1 := tendsto_lintegral_enorm_smul_sub (c := fun i x ↦ (fderiv ℝ F (zₙ i x) 1).re)
    (c₀ := fun x ↦ (fderiv ℝ F (z x) 1).re) (M := M)
    (fun i ↦ hc1.comp_aestronglyMeasurable (hzn_meas i)) (Lp.aestronglyMeasurable _)
    (fun i ↦ .of_forall fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        ((fderiv ℝ F _).le_opNorm 1 |>.trans (by simpa using hM _)))
    (hz_ae.mono fun x hx ↦ (hc1.tendsto _).comp hx)
    ((Lp.memLp (W1p.gradient w₁)).integrable (Fact.out : 1 ≤ p)).2.ne
    ((tendsto_lintegral_enorm_sub_of_tendsto_Lp hg₁).comp hidx.tendsto_atTop)
  have hconv_g2 := tendsto_lintegral_enorm_smul_sub
    (c := fun i x ↦ (fderiv ℝ F (zₙ i x) Complex.I).re)
    (c₀ := fun x ↦ (fderiv ℝ F (z x) Complex.I).re) (M := M)
    (fun i ↦ hc2.comp_aestronglyMeasurable (hzn_meas i)) (Lp.aestronglyMeasurable _)
    (fun i ↦ .of_forall fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        ((fderiv ℝ F _).le_opNorm Complex.I |>.trans (by simpa using hM _)))
    (hz_ae.mono fun x hx ↦ (hc2.tendsto _).comp hx)
    ((Lp.memLp (W1p.gradient w₂)).integrable (Fact.out : 1 ≤ p)).2.ne
    ((tendsto_lintegral_enorm_sub_of_tendsto_Lp hg₂).comp hidx.tendsto_atTop)
  have hconv_grad : Tendsto (fun i ↦ ∫⁻ x in (V : Set E),
      ‖innerSL ℝ (compGradRe F (zₙ i x) (W1p.gradient (a₁ (idx i)) x)
          (W1p.gradient (a₂ (idx i)) x)) -
        innerSL ℝ (compGradRe F (z x) (W1p.gradient w₁ x) (W1p.gradient w₂ x))‖ₑ ∂mu)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hconv_g1.add hconv_g2) (fun _ ↦ zero_le) fun i ↦ ?_
    rw [← lintegral_add_left' (by fun_prop)]
    refine lintegral_mono fun x ↦ ?_
    rw [← map_sub, ← ofReal_norm, innerSL_apply_norm]
    have htri : ‖compGradRe F (zₙ i x) (W1p.gradient (a₁ (idx i)) x)
          (W1p.gradient (a₂ (idx i)) x) -
        compGradRe F (z x) (W1p.gradient w₁ x) (W1p.gradient w₂ x)‖ ≤
        ‖(fderiv ℝ F (zₙ i x) 1).re • W1p.gradient (a₁ (idx i)) x -
          (fderiv ℝ F (z x) 1).re • W1p.gradient w₁ x‖ +
        ‖(fderiv ℝ F (zₙ i x) Complex.I).re • W1p.gradient (a₂ (idx i)) x -
          (fderiv ℝ F (z x) Complex.I).re • W1p.gradient w₂ x‖ := by
      simp only [compGradRe]
      rw [show (fderiv ℝ F (zₙ i x) 1).re • W1p.gradient (a₁ (idx i)) x +
            (fderiv ℝ F (zₙ i x) Complex.I).re • W1p.gradient (a₂ (idx i)) x -
          ((fderiv ℝ F (z x) 1).re • W1p.gradient w₁ x +
            (fderiv ℝ F (z x) Complex.I).re • W1p.gradient w₂ x) =
          ((fderiv ℝ F (zₙ i x) 1).re • W1p.gradient (a₁ (idx i)) x -
            (fderiv ℝ F (z x) 1).re • W1p.gradient w₁ x) +
          ((fderiv ℝ F (zₙ i x) Complex.I).re • W1p.gradient (a₂ (idx i)) x -
            (fderiv ℝ F (z x) Complex.I).re • W1p.gradient w₂ x) by abel]
      exact norm_add_le _ _
    exact (ENNReal.ofReal_le_ofReal htri).trans (by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm])
  have hlim := hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hF_memLp.locallyIntegrable (Fact.out : 1 ≤ p)))
    (fun v ↦ locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hG_memLp.const_inner (𝕜 := ℝ) v).locallyIntegrable (Fact.out : 1 ≤ p) |>.congr
        (ae_of_all _ fun x ↦ by simp [real_inner_comm])))
    hweak_i hconv_val hconv_grad
  refine (hlim.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [W1p.value_restrictL_ae hVΩ u₁, W1p.value_restrictL_ae hVΩ u₂] with x h1 h2
    change (F ((W1p.value (W1p.restrictL hVΩ u₁) x : ℂ) +
      Complex.I * (W1p.value (W1p.restrictL hVΩ u₂) x : ℂ))).re = _
    rw [h1, h2]
  · filter_upwards [W1p.value_restrictL_ae hVΩ u₁, W1p.value_restrictL_ae hVΩ u₂,
      W1p.gradient_restrictL_ae hVΩ u₁, W1p.gradient_restrictL_ae hVΩ u₂] with x h1 h2 hg1 hg2
    change innerSL ℝ (compGradRe F ((W1p.value (W1p.restrictL hVΩ u₁) x : ℂ) +
      Complex.I * (W1p.value (W1p.restrictL hVΩ u₂) x : ℂ))
      (W1p.gradient (W1p.restrictL hVΩ u₁) x) (W1p.gradient (W1p.restrictL hVΩ u₂) x)) = _
    rw [h1, h2, hg1, hg2]

/-- 2D weak chain rule for a pair `(u₁, u₂)` of `W^{1,p}(Ω, μ; ℝ)` functions (`1 ≤ p < ∞`),
imaginary part. -/
theorem hasWeakFDerivOn_comp_w1p_pair_im {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ))
    (hF0 : F 0 = 0) (u₁ u₂ : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega
      (fun x ↦ (F ((W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ))).im)
      (fun x ↦ innerSL ℝ (compGradIm F ((W1p.value u₁ x : ℂ) + Complex.I * (W1p.value u₂ x : ℂ))
        (W1p.gradient u₁ x) (W1p.gradient u₂ x))) := by
  let G : ℂ → ℂ := fun z ↦ (-Complex.I) * F z
  have hG : ContDiff ℝ 1 G := contDiff_const.mul hF
  have hfG (z : ℂ) : fderiv ℝ G z = (-Complex.I) • fderiv ℝ F z := by
    have hmul : HasFDerivAt (fun w : ℂ ↦ (-Complex.I) * w)
        ((-Complex.I) • ContinuousLinearMap.id ℝ ℂ) (F z) :=
      ((-Complex.I) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp)
    have h1 := (hmul.comp z ((hF.differentiable one_ne_zero) z).hasFDerivAt).fderiv
    change fderiv ℝ G z = _
    rw [show G = (fun w : ℂ ↦ (-Complex.I) * w) ∘ F from rfl, h1]
    ext w; simp
  have hMG : ∀ z, ‖fderiv ℝ G z‖ ≤ (M : ℝ) := fun z ↦ by
    rw [hfG z, norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hM z
  have h := hasWeakFDerivOn_comp_w1p_pair_re hp hG hMG (by simp [G, hF0]) u₁ u₂
  refine (h.congr_ae (ae_of_all _ fun x ↦ by simp [G])).congr_ae_deriv
    (ae_of_all _ fun x ↦ by simp [compGradRe, compGradIm, hfG])

/-- Existence and a.e. formulas for `F ∘ u` in `W12Complex mu Omega`. -/
theorem exists_contDiffComp {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0) (u : W12Complex mu Omega) :
    ∃ w : W12Complex mu Omega,
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.value w x = F (W12Complex.value u x)) ∧
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.gradRe w x =
        compGradRe F (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)) ∧
      (∀ᵐ x ∂mu.restrict Omega, W12Complex.gradIm w x =
        compGradIm F (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x)) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM z)
  have hF_memLp : MemLp (fun x ↦ F (W12Complex.value u x)) 2 (mu.restrict Omega) :=
    hlip.comp_memLp hF0 (Lp.memLp (W12Complex.value u))
  have hcont_df : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hcRe1 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w 1).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hcReI : Continuous (fun w : ℂ ↦ (fderiv ℝ F w Complex.I).re) :=
    Complex.continuous_re.comp (hcont_df.clm_apply continuous_const)
  have hcIm1 : Continuous (fun w : ℂ ↦ (fderiv ℝ F w 1).im) :=
    Complex.continuous_im.comp (hcont_df.clm_apply continuous_const)
  have hcImI : Continuous (fun w : ℂ ↦ (fderiv ℝ F w Complex.I).im) :=
    Complex.continuous_im.comp (hcont_df.clm_apply continuous_const)
  have hGRe_memLp : MemLp (fun x ↦ compGradRe F (W12Complex.value u x)
      (W12Complex.gradRe u x) (W12Complex.gradIm u x)) 2 (mu.restrict Omega) :=
    MemLp.of_le (((Lp.memLp (W12Complex.gradRe u)).norm.add
        (Lp.memLp (W12Complex.gradIm u)).norm).const_mul (M : ℝ))
      (((hcRe1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
          (Lp.aestronglyMeasurable _)).add
        ((hcReI.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
          (Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun x ↦ by
        change ‖compGradRe F (W12Complex.value u x) (W12Complex.gradRe u x)
          (W12Complex.gradIm u x)‖ ≤ ‖(M : ℝ) * (‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖)‖
        rw [Real.norm_of_nonneg (mul_nonneg M.coe_nonneg
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact norm_compGradRe_le hM _ _ _)
  have hGIm_memLp : MemLp (fun x ↦ compGradIm F (W12Complex.value u x)
      (W12Complex.gradRe u x) (W12Complex.gradIm u x)) 2 (mu.restrict Omega) :=
    MemLp.of_le (((Lp.memLp (W12Complex.gradRe u)).norm.add
        (Lp.memLp (W12Complex.gradIm u)).norm).const_mul (M : ℝ))
      (((hcIm1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
          (Lp.aestronglyMeasurable _)).add
        ((hcImI.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
          (Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun x ↦ by
        change ‖compGradIm F (W12Complex.value u x) (W12Complex.gradRe u x)
          (W12Complex.gradIm u x)‖ ≤ ‖(M : ℝ) * (‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖)‖
        rw [Real.norm_of_nonneg (mul_nonneg M.coe_nonneg
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact norm_compGradIm_le hM _ _ _)
  have hweakRe : HasWeakFDerivOn mu Omega (fun x ↦ (F (W12Complex.value u x)).re)
      (fun x ↦ innerSL ℝ (compGradRe F (W12Complex.value u x)
        (W12Complex.gradRe u x) (W12Complex.gradIm u x))) :=
    ((hasWeakFDerivOn_comp_w1p_pair_re ENNReal.ofNat_ne_top hF hM hF0 u.re u.im).congr_ae
      ((W12Complex.value_apply_ae u).mono fun x hx ↦ by dsimp; rw [hx])).congr_ae_deriv
        ((W12Complex.value_apply_ae u).mono fun x hx ↦ by
          dsimp; rw [hx, W12Complex.gradRe_def, W12Complex.gradIm_def])
  have hweakIm : HasWeakFDerivOn mu Omega (fun x ↦ (F (W12Complex.value u x)).im)
      (fun x ↦ innerSL ℝ (compGradIm F (W12Complex.value u x)
        (W12Complex.gradRe u x) (W12Complex.gradIm u x))) :=
    ((hasWeakFDerivOn_comp_w1p_pair_im ENNReal.ofNat_ne_top hF hM hF0 u.re u.im).congr_ae
      ((W12Complex.value_apply_ae u).mono fun x hx ↦ by dsimp; rw [hx])).congr_ae_deriv
        ((W12Complex.value_apply_ae u).mono fun x hx ↦ by
          dsimp; rw [hx, W12Complex.gradRe_def, W12Complex.gradIm_def])
  have hRe_mem : MemLp (fun x ↦ (F (W12Complex.value u x)).re) 2 (mu.restrict Omega) :=
    Complex.reCLM.comp_memLp' hF_memLp
  have hIm_mem : MemLp (fun x ↦ (F (W12Complex.value u x)).im) 2 (mu.restrict Omega) :=
    Complex.imCLM.comp_memLp' hF_memLp
  let uRe := W1p.mk (hRe_mem.toLp _) (hGRe_memLp.toLp _)
    ((hweakRe.congr_ae hRe_mem.coeFn_toLp.symm).congr_ae_deriv
      (hGRe_memLp.coeFn_toLp.mono fun x hx ↦ congrArg (innerSL ℝ) hx.symm))
  let uIm := W1p.mk (hIm_mem.toLp _) (hGIm_memLp.toLp _)
    ((hweakIm.congr_ae hIm_mem.coeFn_toLp.symm).congr_ae_deriv
      (hGIm_memLp.coeFn_toLp.mono fun x hx ↦ congrArg (innerSL ℝ) hx.symm))
  refine ⟨W12Complex.mk uRe uIm, ?_, ?_, ?_⟩
  · filter_upwards [W12Complex.value_apply_ae (W12Complex.mk uRe uIm),
      hRe_mem.coeFn_toLp, hIm_mem.coeFn_toLp] with x hval hre him
    rw [hval, W12Complex.re_mk, W12Complex.im_mk, W1p.value_mk, W1p.value_mk, hre, him]
    simp [mul_comm Complex.I]
  · rw [W12Complex.gradRe_def, W12Complex.re_mk, W1p.gradient_mk]; exact hGRe_memLp.coeFn_toLp
  · rw [W12Complex.gradIm_def, W12Complex.im_mk, W1p.gradient_mk]; exact hGIm_memLp.coeFn_toLp

/-- Smooth Lipschitz `ℂ → ℂ` composition `F ∘ u` in `W12Complex mu Omega`. -/
def W12Complex.contDiffComp {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0)
    (u : W12Complex mu Omega) : W12Complex mu Omega :=
  (exists_contDiffComp hF hM hF0 u).choose

theorem W12Complex.value_contDiffComp_ae {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.value (W12Complex.contDiffComp hF hM hF0 u) x = F (W12Complex.value u x) :=
  (exists_contDiffComp hF hM hF0 u).choose_spec.1

theorem W12Complex.gradRe_contDiffComp_ae {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradRe (W12Complex.contDiffComp hF hM hF0 u) x =
        compGradRe F (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  (exists_contDiffComp hF hM hF0 u).choose_spec.2.1

theorem W12Complex.gradIm_contDiffComp_ae {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0) (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.gradIm (W12Complex.contDiffComp hF hM hF0 u) x =
        compGradIm F (W12Complex.value u x) (W12Complex.gradRe u x) (W12Complex.gradIm u x) :=
  (exists_contDiffComp hF hM hF0 u).choose_spec.2.2

end ChainRuleAndRadialTrunc

section DominatedL2

private lemma integrable_norm_sq_lp {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {ν : Measure α} (w : Lp H 2 ν) : Integrable (fun x ↦ ‖w x‖ ^ 2) ν :=
  (Lp.memLp w).norm.integrable_sq

private lemma integral_norm_sq_lp {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {ν : Measure α} (w : Lp H 2 ν) : ∫ x, ‖w x‖ ^ 2 ∂ν = ‖w‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖w x‖ ^ 2) ν := integrable_norm_sq_lp w
  rw [Lp.norm_def, eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
  · simp only [ENNReal.toReal_ofNat, eLpNorm', one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    have hexp : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  · exact Lp.aestronglyMeasurable w

/-- Generalized Lebesgue dominated convergence in `L²` (Pratt / Fatou theorem): if `g n → g₀`
a.e. and `‖g n x‖ ≤ ‖f n x‖` a.e. for a strongly `L²`-convergent sequence `f n → f₀`, then
`g n → g₀` strongly in `L²`. -/
theorem tendsto_L2_of_dominated_real {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α}
    {g : ℕ → Lp G 2 ν} {g₀ : Lp G 2 ν}
    {f : ℕ → Lp ℝ 2 ν} {f₀ : Lp ℝ 2 ν}
    (hf : Tendsto f atTop (𝓝 f₀))
    (hdom : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ ‖f n x‖)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto g atTop (𝓝 g₀) := by
  have hf_norm : Tendsto (fun n ↦ ‖f n‖ ^ 2) atTop (𝓝 (‖f₀‖ ^ 2)) :=
    ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp hf
  have hdom0 : ∀ᵐ x ∂ν, ‖g₀ x‖ ≤ ‖f₀ x‖ := by
    obtain ⟨ns, hns, hfae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    filter_upwards [hae, hfae, ae_all_iff.mpr fun k ↦ hdom (ns k)] with x hgx hfx hdk
    exact le_of_tendsto_of_tendsto (hgx.comp hns.tendsto_atTop).norm hfx.norm
      (Eventually.of_forall hdk)
  let b : ℕ → α → ℝ := fun n x ↦ 2 * (‖f n x‖ ^ 2 + ‖f₀ x‖ ^ 2) - ‖g n x - g₀ x‖ ^ 2
  have hb_nonneg : ∀ n, ∀ᵐ x ∂ν, 0 ≤ b n x := by
    intro n
    filter_upwards [hdom n, hdom0] with x h1 h2
    dsimp only [b]
    have h3 : ‖g n x - g₀ x‖ ≤ ‖f n x‖ + ‖f₀ x‖ :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    have h4 : ‖g n x - g₀ x‖ ^ 2 ≤ (‖f n x‖ + ‖f₀ x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (‖f n x‖ - ‖f₀ x‖)]
  have hg_int : ∀ n, Integrable (fun x ↦ ‖g n x - g₀ x‖ ^ 2) ν := fun n ↦
    (integrable_norm_sq_lp (g n - g₀)).congr (by
      filter_upwards [Lp.coeFn_sub (g n) g₀] with x hx; rw [hx, Pi.sub_apply])
  have hg_int_eq : ∀ n, ∫ x, ‖g n x - g₀ x‖ ^ 2 ∂ν = ‖g n - g₀‖ ^ 2 := fun n ↦ by
    rw [← integral_norm_sq_lp (g n - g₀)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g n) g₀] with x hx; rw [hx, Pi.sub_apply]
  have hf_sum_int : ∀ n, Integrable (fun x ↦ 2 * (‖f n x‖ ^ 2 + ‖f₀ x‖ ^ 2)) ν := fun n ↦
    ((integrable_norm_sq_lp (f n)).add (integrable_norm_sq_lp f₀)).const_mul 2
  have hb_int : ∀ n, Integrable (b n) ν := fun n ↦ (hf_sum_int n).sub (hg_int n)
  have hb_int_eq : ∀ n, ∫ x, b n x ∂ν = 2 * (‖f n‖ ^ 2 + ‖f₀‖ ^ 2) - ‖g n - g₀‖ ^ 2 := fun n ↦ by
    dsimp only [b]
    rw [integral_sub (hf_sum_int n) (hg_int n), integral_const_mul,
      integral_add (integrable_norm_sq_lp (f n)) (integrable_norm_sq_lp f₀),
      integral_norm_sq_lp (f n), integral_norm_sq_lp f₀, hg_int_eq n]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hfae⟩ := (tendstoInMeasure_of_tendsto_Lp (hf.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  set ks : ℕ → ℕ := fun k ↦ ns (ms k)
  have hks_top : Tendsto ks atTop atTop := hns.comp hms.tendsto_atTop
  have h2f : Tendsto (fun k ↦ 2 * (‖f (ks k)‖ ^ 2 + ‖f₀‖ ^ 2)) atTop (𝓝 (4 * ‖f₀‖ ^ 2)) := by
    have h := ((hf_norm.comp hks_top).add (tendsto_const_nhds (x := ‖f₀‖ ^ 2))).const_mul 2
    simpa [show 2 * (‖f₀‖ ^ 2 + ‖f₀‖ ^ 2) = 4 * ‖f₀‖ ^ 2 by ring] using h
  have hsq_tendsto : Tendsto (fun k ↦ ‖g (ks k) - g₀‖ ^ 2) atTop (𝓝 0) := by
    by_cases hf0 : ‖f₀‖ = 0
    · refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (by simpa [hf0] using h2f)
      have hbn : 0 ≤ 2 * (‖f (ks k)‖ ^ 2 + ‖f₀‖ ^ 2) - ‖g (ks k) - g₀‖ ^ 2 := by
        rw [← hb_int_eq (ks k)]
        exact integral_nonneg_of_ae (hb_nonneg (ks k))
      rw [hf0] at hbn
      linarith
    · have hf0_pos : 0 < 4 * ‖f₀‖ ^ 2 := by
        have : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
        positivity
      have hfatou : ENNReal.ofReal (4 * ‖f₀‖ ^ 2) ≤
          liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (b (ks k) x) ∂ν) atTop := by
        have hlhs_of : ∫⁻ x, ENNReal.ofReal (4 * ‖f₀ x‖ ^ 2) ∂ν =
            ENNReal.ofReal (4 * ‖f₀‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sq_lp f₀).const_mul 4)
            (ae_of_all _ fun x ↦ by positivity), integral_const_mul, integral_norm_sq_lp f₀]
        rw [← hlhs_of]
        refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun k ↦
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            (hb_int (ks k)).aestronglyMeasurable).aemeasurable)
        filter_upwards [hae, hfae] with x hgx hfx
        have hbt : Tendsto (fun k ↦ ENNReal.ofReal (b (ks k) x)) atTop
            (𝓝 (ENNReal.ofReal (4 * ‖f₀ x‖ ^ 2))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have h1 : Tendsto (fun k ↦ ‖f (ks k) x‖ ^ 2) atTop (𝓝 (‖f₀ x‖ ^ 2)) :=
            ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp hfx
          have h2 : Tendsto (fun k ↦ ‖g (ks k) x - g₀ x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
            have := ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp
              ((hgx.comp hks_top).sub (tendsto_const_nhds (x := g₀ x)))
            simpa [Function.comp_def] using this
          have h3 := ((h1.add (tendsto_const_nhds (x := ‖f₀ x‖ ^ 2))).const_mul 2).sub h2
          convert h3 using 2
          ring
        exact hbt.liminf_eq.ge
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hf_ev : ∀ᶠ k in atTop, |2 * (‖f (ks k)‖ ^ 2 + ‖f₀‖ ^ 2) - 4 * ‖f₀‖ ^ 2| < ε / 2 := by
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h2f (ε / 2) (half_pos hε)
        exact eventually_atTop.mpr ⟨N₀, fun k hk ↦ by simpa [Real.dist_eq] using hN₀ k hk⟩
      have hlt_liminf : ENNReal.ofReal (4 * ‖f₀‖ ^ 2 - ε / 2) <
          liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (b (ks k) x) ∂ν) atTop :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hf0_pos).mpr (by linarith)) hfatou
      have hfatou_ev : ∀ᶠ k in atTop,
          ENNReal.ofReal (4 * ‖f₀‖ ^ 2 - ε / 2) < ∫⁻ x, ENNReal.ofReal (b (ks k) x) ∂ν :=
        eventually_lt_of_lt_liminf hlt_liminf
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_ev.and hfatou_ev)
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hk1, hk2⟩ := hN k hk
      rw [← ofReal_integral_eq_lintegral_ofReal (hb_int (ks k)) (hb_nonneg (ks k)),
        hb_int_eq (ks k)] at hk2
      have hk2' : 4 * ‖f₀‖ ^ 2 - ε / 2 <
          2 * (‖f (ks k)‖ ^ 2 + ‖f₀‖ ^ 2) - ‖g (ks k) - g₀‖ ^ 2 := by
        by_contra hle
        push Not at hle
        exact (ENNReal.ofReal_le_ofReal hle).not_gt hk2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      have hup : 2 * (‖f (ks k)‖ ^ 2 + ‖f₀‖ ^ 2) < 4 * ‖f₀‖ ^ 2 + ε / 2 := by
        linarith [(abs_lt.mp hk1).2]
      linarith
  have := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto).congr fun k ↦
    Real.sqrt_sq (norm_nonneg _)
  simpa only [Real.sqrt_zero] using this

end DominatedL2

section ContDiffCompContinuity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Norm continuity of `W12Complex.contDiffComp` on `W12Complex mu Omega`. -/
theorem W12Complex.continuous_contDiffComp {F : ℂ → ℂ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F)
    (hM : ∀ z, ‖fderiv ℝ F z‖ ≤ (M : ℝ)) (hF0 : F 0 = 0) :
    Continuous (W12Complex.contDiffComp (mu := mu) (Omega := Omega) hF hM hF0) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable one_ne_zero)
      (fun z ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hM z)
  have hcont_df : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  rw [continuous_iff_seqContinuous]
  intro a u ha
  have hval0 : Tendsto (fun n ↦ W12Complex.value (a n)) atTop (𝓝 (W12Complex.value u)) :=
    ((W12Complex.valueL (mu := mu) (Omega := Omega)).continuous.tendsto u).comp ha
  have hgre0 : Tendsto (fun n ↦ W12Complex.gradRe (a n)) atTop (𝓝 (W12Complex.gradRe u)) :=
    ((W12Complex.gradReL (mu := mu) (Omega := Omega)).continuous.tendsto u).comp ha
  have hgim0 : Tendsto (fun n ↦ W12Complex.gradIm (a n)) atTop (𝓝 (W12Complex.gradIm u)) :=
    ((W12Complex.gradImL (mu := mu) (Omega := Omega)).continuous.tendsto u).comp ha
  have hdom_mem : ∀ w : W12Complex mu Omega,
      MemLp (fun x ↦ (M : ℝ) * (‖W12Complex.gradRe w x‖ + ‖W12Complex.gradIm w x‖)) 2
        (mu.restrict Omega) := fun w ↦
    ((Lp.memLp (W12Complex.gradRe w)).norm.add
      (Lp.memLp (W12Complex.gradIm w)).norm).const_mul (M : ℝ)
  let domR : W12Complex mu Omega → Lp ℝ 2 (mu.restrict Omega) := fun w ↦ (hdom_mem w).toLp _
  have hdom_tendsto : Tendsto (fun n ↦ domR (a n)) atTop (𝓝 (domR u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hgre0).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hgim0)).const_mul (M : ℝ))
    have htri : ∀ᵐ x ∂mu.restrict Omega,
        ‖(domR (a n) - domR u) x‖ ≤
          (M : ℝ) * ‖(W12Complex.gradRe (a n) - W12Complex.gradRe u) x‖ +
          (M : ℝ) * ‖(W12Complex.gradIm (a n) - W12Complex.gradIm u) x‖ := by
      filter_upwards [Lp.coeFn_sub (domR (a n)) (domR u),
        (hdom_mem (a n)).coeFn_toLp, (hdom_mem u).coeFn_toLp,
        Lp.coeFn_sub (W12Complex.gradRe (a n)) (W12Complex.gradRe u),
        Lp.coeFn_sub (W12Complex.gradIm (a n)) (W12Complex.gradIm u)] with x hsub hda hdu hr hi
      rw [hsub, Pi.sub_apply, hda, hdu, hr, Pi.sub_apply, hi, Pi.sub_apply,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg M.coe_nonneg]
      have hstep : |‖W12Complex.gradRe (a n) x‖ + ‖W12Complex.gradIm (a n) x‖ -
          (‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖)| ≤
          ‖W12Complex.gradRe (a n) x - W12Complex.gradRe u x‖ +
          ‖W12Complex.gradIm (a n) x - W12Complex.gradIm u x‖ := by
        rw [show ‖W12Complex.gradRe (a n) x‖ + ‖W12Complex.gradIm (a n) x‖ -
            (‖W12Complex.gradRe u x‖ + ‖W12Complex.gradIm u x‖) =
          (‖W12Complex.gradRe (a n) x‖ - ‖W12Complex.gradRe u x‖) +
          (‖W12Complex.gradIm (a n) x‖ - ‖W12Complex.gradIm u x‖) by ring]
        exact (abs_add_le _ _).trans
          (add_le_add (abs_norm_sub_norm_le _ _) (abs_norm_sub_norm_le _ _))
      nlinarith [M.coe_nonneg]
    exact (Lp.norm_le_add_of_ae_norm_le M.coe_nonneg M.coe_nonneg htri).trans_eq (by ring)
  have hval_c : Tendsto (fun n ↦ W12Complex.value (W12Complex.contDiffComp hF hM hF0 (a n)))
      atTop (𝓝 (W12Complex.value (W12Complex.contDiffComp hF hM hF0 u))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hval0).const_mul (M : ℝ))
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (W12Complex.value (W12Complex.contDiffComp hF hM hF0 (a n)))
        (W12Complex.value (W12Complex.contDiffComp hF hM hF0 u)),
      W12Complex.value_contDiffComp_ae hF hM hF0 (a n),
      W12Complex.value_contDiffComp_ae hF hM hF0 u,
      Lp.coeFn_sub (W12Complex.value (a n)) (W12Complex.value u)] with x hs1 h1 h2 hs2
    rw [hs1, Pi.sub_apply, h1, h2, hs2, Pi.sub_apply]
    simpa [dist_eq_norm] using hlip.dist_le_mul (W12Complex.value (a n) x) (W12Complex.value u x)
  have hgrad_c (isRe : Bool) :
      Tendsto (fun n ↦ if isRe then W12Complex.gradRe (W12Complex.contDiffComp hF hM hF0 (a n))
          else W12Complex.gradIm (W12Complex.contDiffComp hF hM hF0 (a n)))
        atTop (𝓝 (if isRe then W12Complex.gradRe (W12Complex.contDiffComp hF hM hF0 u)
          else W12Complex.gradIm (W12Complex.contDiffComp hF hM hF0 u))) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨m₁, hm₁, hae_v⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hval0.comp hns)).exists_seq_tendsto_ae
    obtain ⟨m₂, hm₂, hae_r⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((hgre0.comp hns).comp hm₁.tendsto_atTop)).exists_seq_tendsto_ae
    obtain ⟨m₃, hm₃, hae_i⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        (((hgim0.comp hns).comp hm₁.tendsto_atTop).comp hm₂.tendsto_atTop)).exists_seq_tendsto_ae
    set ms : ℕ → ℕ := fun k ↦ m₁ (m₂ (m₃ k))
    have hms : StrictMono ms := hm₁.comp (hm₂.comp hm₃)
    refine ⟨ms, tendsto_L2_of_dominated_real (f := fun k ↦ domR (a (ns (ms k))))
      (hdom_tendsto.comp (hns.comp hms.tendsto_atTop)) (fun k ↦ ?_) ?_⟩
    · set w := a (ns (ms k))
      filter_upwards [(hdom_mem w).coeFn_toLp,
        W12Complex.gradRe_contDiffComp_ae hF hM hF0 w,
        W12Complex.gradIm_contDiffComp_ae hF hM hF0 w] with x hd hgr hgi
      rw [hd, Real.norm_of_nonneg (mul_nonneg M.coe_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      cases isRe
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hgi]; exact norm_compGradIm_le hM _ _ _
      · simp only [↓reduceIte]; rw [hgr]; exact norm_compGradRe_le hM _ _ _
    · have hae_v' := hae_v.mono fun x hx ↦ hx.comp (hm₂.comp hm₃).tendsto_atTop
      have hae_r' := hae_r.mono fun x hx ↦ hx.comp hm₃.tendsto_atTop
      filter_upwards [hae_v', hae_r', hae_i,
        ae_all_iff.mpr fun k ↦ W12Complex.gradRe_contDiffComp_ae hF hM hF0 (a (ns (ms k))),
        ae_all_iff.mpr fun k ↦ W12Complex.gradIm_contDiffComp_ae hF hM hF0 (a (ns (ms k))),
        W12Complex.gradRe_contDiffComp_ae hF hM hF0 u,
        W12Complex.gradIm_contDiffComp_ae hF hM hF0 u]
        with x hxv hxr hxi hgrk hgik hgru hgiu
      cases isRe
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hgiu]
        have h1 := ((Complex.continuous_im.comp
          (hcont_df.clm_apply (continuous_const (y := (1 : ℂ))))).tendsto
          (W12Complex.value u x)).comp hxv
        have h2 := ((Complex.continuous_im.comp
          (hcont_df.clm_apply (continuous_const (y := Complex.I)))).tendsto
          (W12Complex.value u x)).comp hxv
        exact ((h1.smul hxr).add (h2.smul hxi)).congr fun k ↦ (hgik k).symm
      · simp only [↓reduceIte]; rw [hgru]
        have h1 := ((Complex.continuous_re.comp
          (hcont_df.clm_apply (continuous_const (y := (1 : ℂ))))).tendsto
          (W12Complex.value u x)).comp hxv
        have h2 := ((Complex.continuous_re.comp
          (hcont_df.clm_apply (continuous_const (y := Complex.I)))).tendsto
          (W12Complex.value u x)).comp hxv
        exact ((h1.smul hxr).add (h2.smul hxi)).congr fun k ↦ (hgrk k).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hval_c
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (by simpa using hgrad_c true)
  have h3 := tendsto_iff_norm_sub_tendsto_zero.mp (by simpa using hgrad_c false)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using (h1.add h2).add h3)
  set d := W12Complex.contDiffComp hF hM hF0 (a n) - W12Complex.contDiffComp hF hM hF0 u
  have hsq : ‖d‖ ^ 2 ≤
      (‖W12Complex.value d‖ + ‖W12Complex.gradRe d‖ + ‖W12Complex.gradIm d‖) ^ 2 := by
    rw [W12Complex.norm_sq_eq_value_grad]
    nlinarith [norm_nonneg (W12Complex.value d), norm_nonneg (W12Complex.gradRe d),
      norm_nonneg (W12Complex.gradIm d)]
  have hle : ‖d‖ ≤ ‖W12Complex.value d‖ + ‖W12Complex.gradRe d‖ + ‖W12Complex.gradIm d‖ := by
    nlinarith [norm_nonneg d, norm_nonneg (W12Complex.value d), norm_nonneg (W12Complex.gradRe d),
      norm_nonneg (W12Complex.gradIm d)]
  simpa only [Function.comp_apply, d, ← W12Complex.valueL_apply, ← W12Complex.gradReL_apply,
    ← W12Complex.gradImL_apply, map_sub] using hle

end ContDiffCompContinuity

end TauCeti

end
