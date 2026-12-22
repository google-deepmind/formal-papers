module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiHormander

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace

/-!
# Oscillatory Calderón--Zygmund Singular Integrals for the Bogovskii Operator

This module proves the uniform $L^q(\mathbb{R}^3)$ ($1 < q < \infty$) Calderón--Zygmund estimate
for the oscillatory singular integral family
$$T_{j,k,v} h := F_{j,v} \star \partial_{x_k} h, \qquad
F_{j,v}(z) := \psi(\|z\|)\,\frac{z_j}{\|z\|^3}\,e^{2\pi i \langle z / \|z\|, v \rangle},$$
combining the uniform $L^\infty$ symbol bound from `BogovskiiSymbol`, the uniform Hörmander kernel
bound from `BogovskiiHormander`, off-support kernel representation via integration by parts and
support-preserving smooth approximation, and `TauCeti.exists_eLpNorm_le_of_hormander`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_bogovskiiOscConv_le`: uniform $L^q(\mathbb{R}^3)$ bound
  $\|F_{j,v} \star \partial_k h\|_{L^q} \le C_q (1 + \|v\|)^2 \|h\|_{L^q}$ for $1 < q < \infty$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Convolution ENNReal NNReal Real FourierTransform InnerProductSpace

/-! ### Identification on $C_c^\infty$, Off-Support Representation, and Uniform $L^q$ Bound -/

/-- Convolution with $F_{j,v}$ applied to $\partial_k h$ agrees in $L^2(\mathbb{R}^3)$ with the
Fourier multiplier of symbol `bogovskiiSymbol ψ j k v` for all $h \in C_c^\infty(\mathbb{R}^3)$. -/
private lemma fourierMultiplier_eq_conv_partialDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) (j k : Fin 3) (v : Euclid3)
    (hm : MemLp (bogovskiiSymbol ψ j k v) ⊤ volume)
    {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) (hhs : HasCompactSupport h) :
    let g : Euclid3 → ℂ := fun x ↦
      ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y
    ∃ hg2 : MemLp g 2 volume,
      Lp.fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v))
        ((hh.continuous.memLp_of_hasCompactSupport hhs).toLp h) = hg2.toLp g := by
  intro g
  have hF_int : Integrable (bogovskiiOscKernel ψ j v) volume :=
    integrable_bogovskiiOscKernel hψ.continuous hψs j v
  have hdh_cont : Continuous (partialDerivComplex k h) := continuous_partialDerivComplex hh k
  have hdh_supp : HasCompactSupport (partialDerivComplex k h) :=
    hasCompactSupport_partialDerivComplex hhs k
  have hdh_int : Integrable (partialDerivComplex k h) volume :=
    hdh_cont.integrable_of_hasCompactSupport hdh_supp
  have hconv_eq : g = (bogovskiiOscKernel ψ j v) ⋆[ContinuousLinearMap.mul ℝ ℂ]
      (partialDerivComplex k h) := by
    ext x
    simp only [g, convolution_def, ContinuousLinearMap.mul_apply']
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ bogovskiiOscKernel ψ j v y * partialDerivComplex k h (x - y)) volume x
  have hg_cont : Continuous g := by
    rw [hconv_eq]
    exact hdh_supp.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      hF_int.locallyIntegrable hdh_cont
  have hF_supp : HasCompactSupport (bogovskiiOscKernel ψ j v) := by
    obtain ⟨R, hR⟩ := hψs.isBounded.subset_ball (0 : ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 1))
      fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    by_contra hnot
    apply hz
    have hnotψ : ‖z‖ ∉ tsupport ψ := fun hm' ↦ by
      have := hR hm'
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at this
      exact hnot (mem_closedBall_zero_iff.mpr (this.le.trans (le_max_left _ _)))
    rw [bogovskiiOscKernel_apply, image_eq_zero_of_notMem_tsupport hnotψ]
    simp
  have hg_supp : HasCompactSupport g := by
    rw [hconv_eq]
    exact hF_supp.convolution (ContinuousLinearMap.mul ℝ ℂ) hdh_supp
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg2 : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hh_int : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hhs
  have hh2 : MemLp h 2 volume := hh.continuous.memLp_of_hasCompactSupport hhs
  refine ⟨hg2, (Lp.fourierTransformₗᵢ Euclid3 ℂ).injective ?_⟩
  change 𝓕 (Lp.fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v)) (hh2.toLp h)) =
    𝓕 (hg2.toLp g)
  rw [Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  filter_upwards
    [Lp.coeFn_lpSMul (r := 2) (hm.toLp (bogovskiiSymbol ψ j k v)) (𝓕 (hh2.toLp h)),
      hm.coeFn_toLp, hh_int.coeFn_fourier_toLp hh2, hg_int.coeFn_fourier_toLp hg2]
    with ζ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul]
  have hFg : 𝓕 g ζ =
      𝓕 (bogovskiiOscKernel ψ j v) ζ * 𝓕 (partialDerivComplex k h) ζ := by
    have heq2 : g = (bogovskiiOscKernel ψ j v) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (partialDerivComplex k h) := by
      rw [hconv_eq]; ext x; simp [convolution_def]
    rw [heq2]
    exact Real.fourier_mul_convolution_eq hF_int hdh_int ζ
  have hFdh : 𝓕 (partialDerivComplex k h) ζ =
      (2 * Real.pi * Complex.I * (ζ k : ℂ)) * 𝓕 h ζ := by
    have hfd_int : Integrable (fderiv ℝ h) volume :=
      (hh.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hhs.fderiv ℝ)
    have hfa := TauCeti.fourier_fderiv_apply hh_int (hh.differentiable (by simp)) hfd_int
      (EuclideanSpace.single k 1) ζ
    have hinner : ⟪ζ, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = ζ k := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [funext (partialDerivComplex_apply k h)]
    simpa [hinner, smul_eq_mul] using hfa
  rw [hFg, hFdh, bogovskiiSymbol_apply]
  ring

/-- Off-support kernel identity on $C_c^\infty(\mathbb{R}^3)$: if $x \notin \mathrm{supp}(h)$, then
$(F_{j,v} \star \partial_k h)(x) = \int K_{j,k,v}(x - y) h(y)\,dy$. -/
private lemma conv_partialDeriv_eq_integral_derivKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (j k : Fin 3) (v : Euclid3) {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhs : HasCompactSupport h) {x : Euclid3} (hx : x ∉ tsupport h) :
    ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y =
      ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * h y := by
  have hK : IsCompact (tsupport h) := hhs.isCompact
  have hU : IsOpen ({x}ᶜ : Set Euclid3) := isOpen_compl_singleton
  have hKU : tsupport h ⊆ ({x}ᶜ : Set Euclid3) := fun y hy heq ↦ hx (heq ▸ hy)
  obtain ⟨χ, hχ_cd, _, hχ1, hχ_cpt, hχ_ts⟩ := hK.exists_contDiff_cutoff hU hKU
  let f : Euclid3 → ℂ := fun y ↦ (χ y : ℂ) * bogovskiiOscKernel ψ j v (x - y)
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ({x}ᶜ : Set Euclid3)
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hy))
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ_cd.contDiffAt).mul
        ((contDiffAt_bogovskiiOscKernel hψ j v hne).comp y
          (contDiffAt_const.sub contDiffAt_id))
    · have hnot : y ∉ tsupport χ := fun hm ↦ hy (hχ_ts hm)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
      simp [f, hw]
  have hf_eq_on : ∀ y ∈ tsupport h, f y = bogovskiiOscKernel ψ j v (x - y) := fun y hy ↦ by
    have h1 : χ y = 1 := interior_subset (hχ1 hy)
    simp [f, h1]
  have hfd_eq_on : ∀ y ∈ tsupport h,
      fderiv ℝ f y (EuclideanSpace.single k 1) = -bogovskiiDerivKernel ψ j k v (x - y) := by
    intro y hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (hKU hy))
    have hev : f =ᶠ[𝓝 y] fun w ↦ bogovskiiOscKernel ψ j v (x - w) := by
      filter_upwards [isOpen_interior.mem_nhds (hχ1 hy)] with w hw
      have h1 : χ w = 1 := interior_subset hw
      simp [f, h1]
    rw [hev.fderiv_eq]
    have h1 :=
      (contDiffAt_bogovskiiOscKernel hψ j v hne).differentiableAt (by simp) |>.hasFDerivAt
    have h2 : HasFDerivAt (fun w : Euclid3 ↦ x - w) (-ContinuousLinearMap.id ℝ Euclid3) y :=
      (hasFDerivAt_id y).const_sub x
    rw [show (fun w ↦ bogovskiiOscKernel ψ j v (x - w)) =
        bogovskiiOscKernel ψ j v ∘ (fun w ↦ x - w) from rfl, (h1.comp y h2).fderiv,
      bogovskiiDerivKernel_apply, partialDerivComplex_apply]
    simp
  let ek : Euclid3 := EuclideanSpace.single k 1
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Euclid3)) (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (g := h)
    (v := ek)
    (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
      ((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).clm_apply hh.continuous
        |>.integrable_of_hasCompactSupport
          (hhs.mono fun y hy ↦ by contrapose hy; simp [hy]))
    (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp hf_cd.continuous).clm_apply
      ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
        |>.integrable_of_hasCompactSupport
          ((hhs.fderiv_apply (𝕜 := ℝ) ek).mono fun y hy ↦ by contrapose hy; simp [hy]))
    (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp hf_cd.continuous).clm_apply hh.continuous
      |>.integrable_of_hasCompactSupport (hhs.mono fun y hy ↦ by contrapose hy; simp [hy]))
    (fun y _ ↦ hf_cd.differentiable (by simp) y)
    (fun y _ ↦ hh.differentiable (by simp) y)
  simp only [ContinuousLinearMap.mul_apply'] at hibp
  have hL : ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y =
      ∫ y, f y * fderiv ℝ h y ek := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport h
    · rw [hf_eq_on y hy, partialDerivComplex_apply]
    · have h0 : fderiv ℝ h y ek = 0 := by rw [fderiv_of_notMem_tsupport ℝ hy]; simp
      rw [partialDerivComplex_apply, h0]; simp
  have hR : -∫ y, fderiv ℝ f y ek * h y =
      ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * h y := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport h
    · rw [hfd_eq_on y hy]; ring
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [hL, hibp, hR]

/-- Off-support kernel representation on all of $L^2(\mathbb{R}^3)$ for the Fourier multiplier
`fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v))`. -/
private lemma fourierMultiplier_ae_eq_integral_derivKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) (j k : Fin 3) (v : Euclid3)
    (hm : MemLp (bogovskiiSymbol ψ j k v) ⊤ volume)
    (f : Lp ℂ 2 (volume : Measure Euclid3)) (s : Set Euclid3) (hs : IsCompact s)
    (hf : ∀ᵐ y, y ∉ s → f y = 0) :
    ∀ᵐ x, x ∉ s →
      Lp.fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v)) f x =
        ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y := by
  let T := Lp.fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v))
  have hstep : ∀ δ : ℝ, 0 < δ →
      ∀ᵐ x, x ∉ cthickening δ s → T f x = ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y := by
    intro δ hδ
    let t : Set Euclid3 := cthickening (δ / 2) s
    have ht_cpt : IsCompact t := hs.cthickening (r := δ / 2)
    have ht_nhds : t ∈ 𝓝ˢ s := cthickening_mem_nhdsSet s (half_pos hδ)
    have hseq : ∀ n : ℕ, ∃ g : Euclid3 → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        tsupport g ⊆ t ∧
        eLpNorm ((f : Euclid3 → ℂ) - g) 2 volume ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      fun n ↦ (Lp.memLp f).exist_contDiff_tsupport_subset_eLpNorm_sub_le ENNReal.ofNat_ne_top
        one_le_two hs.isClosed ht_nhds hf (by positivity)
    choose g hg_supp hg_cd hg_ts hg_dist using hseq
    have hg2 : ∀ n, MemLp (g n) 2 volume := fun n ↦
      (hg_cd n).continuous.memLp_of_hasCompactSupport (hg_supp n)
    have hgn_tendsto : Tendsto (fun n ↦ (hg2 n).toLp (g n)) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev, Lp.norm_def]
      have hcongr :
          (⇑(f - (hg2 n).toLp (g n)) : Euclid3 → ℂ) =ᵐ[volume] (f : Euclid3 → ℂ) - g n := by
        filter_upwards [Lp.coeFn_sub f ((hg2 n).toLp (g n)), (hg2 n).coeFn_toLp] with x h1 h2
        simp only [Pi.sub_apply] at h1 ⊢
        rw [h1, h2]
      rw [eLpNorm_congr_ae hcongr]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hg_dist n)
    have hTg_tendsto : Tendsto (fun n ↦ T ((hg2 n).toLp (g n))) atTop (𝓝 (T f)) :=
      T.continuous.tendsto f |>.comp hgn_tendsto
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hTg_tendsto).exists_seq_tendsto_ae
    have hTg_eq : ∀ n : ℕ, ∀ᵐ x, x ∉ t →
        T ((hg2 n).toLp (g n)) x = ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * g n y := by
      intro n
      obtain ⟨hconv2, hconv_eq⟩ :=
        fourierMultiplier_eq_conv_partialDeriv hψ hψs j k v hm (hg_cd n) (hg_supp n)
      filter_upwards [Lp.ext_iff.mp hconv_eq, hconv2.coeFn_toLp] with x h1 h2 hxt
      rw [h1, h2]
      exact conv_partialDeriv_eq_integral_derivKernel hψ j k v (hg_cd n) (hg_supp n)
        (fun hmem ↦ hxt (hg_ts n hmem))
    obtain ⟨M_K, hM_K⟩ : ∃ M_K : ℝ, ∀ z : Euclid3, δ / 2 ≤ ‖z‖ →
        ‖bogovskiiDerivKernel ψ j k v z‖ ≤ M_K := by
      obtain ⟨R_ψ, hR_ψ⟩ := hψs.isBounded.subset_ball (0 : ℝ)
      let R_out : ℝ := max R_ψ 1 + 1
      have hK_contOn : ContinuousOn (bogovskiiDerivKernel ψ j k v)
          ({z : Euclid3 | δ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R_out}) := by
        intro z hz
        have hne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) hz.1)
        have hcd := contDiffAt_bogovskiiOscKernel hψ j v hne
        exact (((ContinuousLinearMap.apply ℝ ℂ
          (EuclideanSpace.single k 1)).continuous.continuousAt.comp
          (hcd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt)).continuousWithinAt
      have hK_cpt : IsCompact {z : Euclid3 | δ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R_out} :=
        (isCompact_closedBall (0 : Euclid3) R_out).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          (fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2)
      obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hK_contOn
      refine ⟨max M 0, fun z hz ↦ ?_⟩
      by_cases hle : ‖z‖ ≤ R_out
      · exact (hM z ⟨hz, hle⟩).trans (le_max_left _ _)
      · have h0 : bogovskiiDerivKernel ψ j k v z = 0 := by
          have hev : bogovskiiOscKernel ψ j v =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
            filter_upwards
              [isOpen_lt continuous_const continuous_norm |>.mem_nhds (not_le.mp hle)]
              with w hw
            have hnot : ‖w‖ ∉ tsupport ψ := fun hm ↦ by
              have := hR_ψ hm
              rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)] at this
              have : R_ψ < ‖w‖ :=
                lt_of_le_of_lt (le_trans (le_max_left _ _) (by linarith : max R_ψ 1 ≤ R_out)) hw
              linarith
            rw [bogovskiiOscKernel_apply, image_eq_zero_of_notMem_tsupport hnot]
            simp
          rw [bogovskiiDerivKernel_apply, partialDerivComplex_apply, hev.fderiv_eq]
          simp
        rw [h0, norm_zero]
        exact le_max_right _ _
    have hM_K0 : 0 ≤ M_K := by
      let z0 : Euclid3 := (δ / 2) • EuclideanSpace.single 0 1
      have hz0 : ‖z0‖ = δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le,
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0, mul_one]
      exact (norm_nonneg _).trans (hM_K z0 hz0.ge)
    have hint_tendsto : ∀ x, x ∉ cthickening δ s →
        Tendsto (fun n ↦ ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * g n y) atTop
          (𝓝 (∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y)) := by
      intro x hx
      have hsep : ∀ y ∈ t, δ / 2 ≤ ‖x - y‖ := by
        intro y hy
        by_contra hlt
        have hlt' : dist x y < δ / 2 := by simpa [dist_eq_norm] using not_le.mp hlt
        have hy_ed : infEDist y s ≤ ENNReal.ofReal (δ / 2) := mem_cthickening_iff.mp hy
        have hx_ed : infEDist x s ≤ ENNReal.ofReal δ := by
          calc infEDist x s ≤ edist x y + infEDist y s := infEDist_le_edist_add_infEDist
            _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
                gcongr
                rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal hlt'.le
            _ = ENNReal.ofReal δ := by
                rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
        exact hx (mem_cthickening_iff.mpr hx_ed)
      have hmeas_K : Measurable (fun y : Euclid3 ↦ bogovskiiDerivKernel ψ j k v (x - y)) :=
        (measurable_bogovskiiDerivKernel hψ j k v).comp (measurable_const.sub measurable_id)
      have hsub_st : s ⊆ t := fun y hy ↦
        mem_cthickening_iff.mpr (by rw [infEDist_zero_of_mem hy]; exact bot_le)
      have hf_t : ∀ᵐ y, y ∉ t → f y = 0 :=
        hf.mono fun y hy hyt ↦ hy (fun hys ↦ hyt (hsub_st hys))
      have hvol_t : volume t < ⊤ := ht_cpt.measure_lt_top
      have hL1_f : IntegrableOn (f : Euclid3 → ℂ) t volume := by
        have : IsFiniteMeasure (volume.restrict t) := ⟨by rwa [Measure.restrict_apply_univ]⟩
        exact ((Lp.memLp f).restrict t).integrable one_le_two
      have hK_int_f : Integrable (fun y ↦ bogovskiiDerivKernel ψ j k v (x - y) * f y) volume := by
        have hdom : Integrable (t.indicator (fun y ↦ M_K * ‖f y‖)) volume :=
          (integrable_indicator_iff ht_cpt.measurableSet).mpr (hL1_f.norm.const_mul M_K)
        exact hdom.mono' (hmeas_K.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
          (hf_t.mono fun y hy ↦ by
            by_cases hyt : y ∈ t
            · rw [indicator_of_mem hyt, norm_mul]
              exact mul_le_mul_of_nonneg_right (hM_K _ (hsep y hyt)) (norm_nonneg _)
            · rw [indicator_of_notMem hyt, hy hyt, mul_zero, norm_zero])
      have hK_int_g :
          ∀ n, Integrable (fun y ↦ bogovskiiDerivKernel ψ j k v (x - y) * g n y) volume := by
        intro n
        have hdom : Integrable (t.indicator (fun y ↦ M_K * ‖g n y‖)) volume :=
          (integrable_indicator_iff ht_cpt.measurableSet).mpr
            (((hg_cd n).continuous.continuousOn.integrableOn_compact ht_cpt).norm.const_mul M_K)
        exact hdom.mono'
          (hmeas_K.aestronglyMeasurable.mul (hg_cd n).continuous.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            by_cases hyt : y ∈ t
            · rw [indicator_of_mem hyt, norm_mul]
              exact mul_le_mul_of_nonneg_right (hM_K _ (hsep y hyt)) (norm_nonneg _)
            · rw [indicator_of_notMem hyt,
                image_eq_zero_of_notMem_tsupport (fun hm ↦ hyt (hg_ts n hm)),
                mul_zero, norm_zero])
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound_n : ∀ n : ℕ,
          ‖(∫ y, bogovskiiDerivKernel ψ j k v (x - y) * g n y) -
            (∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y)‖ ≤
            M_K * Real.sqrt (volume.real t) * (1 / (n + 1 : ℝ)) := by
        intro n
        rw [← integral_sub (hK_int_g n) hK_int_f]
        have hsub_ae : (fun y ↦ bogovskiiDerivKernel ψ j k v (x - y) * g n y -
            bogovskiiDerivKernel ψ j k v (x - y) * f y) =ᵐ[volume]
            t.indicator (fun y ↦ bogovskiiDerivKernel ψ j k v (x - y) * (g n y - f y)) := by
          filter_upwards [hf_t] with y hy
          by_cases hyt : y ∈ t
          · rw [indicator_of_mem hyt]; ring
          · rw [indicator_of_notMem hyt, hy hyt,
              image_eq_zero_of_notMem_tsupport (fun hm ↦ hyt (hg_ts n hm))]
            simp
        rw [integral_congr_ae hsub_ae, integral_indicator ht_cpt.measurableSet]
        calc ‖∫ y in t, bogovskiiDerivKernel ψ j k v (x - y) * (g n y - f y)‖
            ≤ ∫ y in t, ‖bogovskiiDerivKernel ψ j k v (x - y) * (g n y - f y)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y in t, M_K * ‖(f : Euclid3 → ℂ) y - g n y‖ := by
              refine integral_mono_ae ?_ ?_
                (ae_restrict_of_forall_mem ht_cpt.measurableSet fun y hy ↦ ?_)
              · exact (hK_int_g n |>.sub hK_int_f).norm.integrableOn.congr_fun_ae
                  (ae_restrict_of_forall_mem ht_cpt.measurableSet fun y _ ↦ by
                    dsimp only [Pi.sub_apply]; rw [← mul_sub])
              · exact ((hL1_f.sub
                  ((hg_cd n).continuous.continuousOn.integrableOn_compact
                    ht_cpt)).norm.const_mul M_K)
              · dsimp only; rw [norm_mul, norm_sub_rev]
                exact mul_le_mul_of_nonneg_right (hM_K _ (hsep y hy)) (norm_nonneg _)
          _ = M_K * ∫ y in t, ‖(f : Euclid3 → ℂ) y - g n y‖ := integral_const_mul _ _
          _ ≤ M_K * (Real.sqrt (volume.real t) * (1 / (n + 1 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ hM_K0
              have he1 : ENNReal.ofReal (∫ y in t, ‖(f : Euclid3 → ℂ) y - g n y‖) ≤
                  ENNReal.ofReal (Real.sqrt (volume.real t) * (1 / (n + 1 : ℝ))) := by
                have hsub_eq : (∫ y in t, ‖(f : Euclid3 → ℂ) y - g n y‖) =
                    ∫ y in t, ‖((f : Euclid3 → ℂ) - g n) y‖ := rfl
                have hm_sub : AEStronglyMeasurable ((f : Euclid3 → ℂ) - g n) (volume.restrict t) :=
                  ((Lp.aestronglyMeasurable f).sub
                    (hg_cd n).continuous.aestronglyMeasurable).restrict
                rw [hsub_eq, ofReal_integral_norm_eq_lintegral_eNorm
                  (hL1_f.sub ((hg_cd n).continuous.continuousOn.integrableOn_compact ht_cpt)),
                  ← eLpNorm_one_eq_lintegral_eNorm hm_sub]
                have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
                  (μ := volume.restrict t) one_le_two hm_sub
                simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one,
                  Measure.restrict_apply_univ,
                  show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
                refine hcomp.trans ?_
                rw [mul_comm, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                  Real.sqrt_eq_rpow, Measure.real,
                  ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                    (by norm_num : (0 : ℝ) ≤ 1 / 2),
                  ENNReal.ofReal_toReal hvol_t.ne]
                gcongr
                exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hg_dist n)
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he1
          _ = M_K * Real.sqrt (volume.real t) * (1 / (n + 1 : ℝ)) := by ring
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound_n ?_
      simpa using (tendsto_const_nhds (x := M_K * Real.sqrt (volume.real t))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hφ_ae, ae_all_iff.mpr hTg_eq] with x hx_ae hx_eq hx_not
    have hxt : x ∉ t := fun hmem ↦ hx_not (cthickening_mono (by linarith) s hmem)
    have h1 : Tendsto (fun r ↦ ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * g (φ r) y) atTop
        (𝓝 (T f x)) :=
      hx_ae.congr fun r ↦ hx_eq (φ r) hxt
    have h2 : Tendsto (fun r ↦ ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * g (φ r) y) atTop
        (𝓝 (∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y)) :=
      (hint_tendsto x hx_not).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hall : ∀ᵐ x, ∀ m : ℕ, x ∉ cthickening (1 / (m + 1 : ℝ)) s →
      T f x = ∫ y, bogovskiiDerivKernel ψ j k v (x - y) * f y :=
    ae_all_iff.mpr fun m ↦ hstep (1 / (m + 1 : ℝ)) (by positivity)
  filter_upwards [hall] with x hx hxs
  by_cases hne : s.Nonempty
  · have hpos : 0 < infDist x s := (hs.isClosed.notMem_iff_infDist_pos hne).mp hxs
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine hx m fun hmem ↦ ?_
    have hle_ed := mem_cthickening_iff.mp hmem
    have hle_r : infDist x s ≤ 1 / (m + 1 : ℝ) := by
      rw [infDist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ed).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hx 0 (by simp [hne])

/-- **Uniform $L^q(\mathbb{R}^3)$ oscillatory Calderón--Zygmund estimate.** For every $q > 1$ and
every even smooth compactly supported radial cutoff $\psi \in C_c^\infty(\mathbb{R})$ equal to $1$
on a neighborhood of $0$, there exists a constant $C_q \ge 0$ independent of $v \in \mathbb{R}^3$
and $j, k \in \{0, 1, 2\}$ such that for every $h \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$,
$$\|F_{j,v} \star \partial_{x_k} h\|_{L^q(\mathbb{R}^3)} \le
  C_q (1 + \|v\|)^2 \|h\|_{L^q(\mathbb{R}^3)}.$$ -/
theorem exists_eLpNorm_bogovskiiOscConv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) (hψe : ∀ r : ℝ, ψ (-r) = ψ r)
    {R : ℝ} (hR : 0 < R) (hψ1 : ∀ r : ℝ, |r| ≤ R → ψ r = 1)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ (j k : Fin 3) (v : Euclid3) (h : Euclid3 → ℂ),
      ContDiff ℝ ∞ h → HasCompactSupport h →
      eLpNorm (fun x ↦ ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y)
        (ENNReal.ofReal q) volume ≤
        C * ENNReal.ofReal ((1 + ‖v‖) ^ 2) * eLpNorm h (ENNReal.ofReal q) volume := by
  obtain ⟨C₂, hC₂pos, hsym_bd⟩ := exists_norm_bogovskiiSymbol_le hψ hψs hψe
  obtain ⟨B, hB_ne, hHorm⟩ := exists_hormander_bogovskiiDerivKernel hψ hψs hR hψ1
  have hp1 : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_le_of_hormander (V := Euclid3) (H := ℂ) (K := ℂ)
    (M := ENNReal.ofReal C₂) (B := B) (B' := B) ENNReal.ofReal_ne_top hB_ne hB_ne hp1 hp_top
  refine ⟨C, fun j k v h hh hhs ↦ ?_⟩
  have hsym_cont : Continuous (bogovskiiSymbol ψ j k v) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ k))).mul
      (integrable_bogovskiiOscKernel hψ.continuous hψs j v).continuous_fourier
  have hm : MemLp (bogovskiiSymbol ψ j k v) ⊤ volume :=
    memLp_top_of_bound hsym_cont.aestronglyMeasurable (C₂ * (1 + ‖v‖))
      (ae_of_all _ fun ζ ↦ hsym_bd j k v ζ)
  let T_C := Lp.fourierMultiplierCLM ℂ (hm.toLp (bogovskiiSymbol ψ j k v))
  let scale : ℝ := (1 + ‖v‖) ^ (-2 : ℝ)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos (by positivity) _
  let S : Lp ℂ 2 (volume : Measure Euclid3) →L[ℝ] Lp ℂ 2 (volume : Measure Euclid3) :=
    scale • T_C.restrictScalars ℝ
  let k_op : Euclid3 → Euclid3 → ℂ →L[ℝ] ℂ := fun x y ↦
    scale • (ContinuousLinearMap.lsmul ℝ ℂ (bogovskiiDerivKernel ψ j k v (x - y)) : ℂ →L[ℝ] ℂ)
  have hS_norm : ‖S‖ₑ ≤ ENNReal.ofReal C₂ := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hTC_le : ‖T_C‖ ≤ C₂ * (1 + ‖v‖) := by
      refine (Lp.norm_fourierMultiplierCLM_le _).trans ?_
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [hm.coeFn_toLp] with ζ hζ
      rw [hζ]; exact hsym_bd j k v ζ
    have hS_le : ‖S‖ ≤ scale * ‖T_C‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
      exact mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_C) fun u ↦ T_C.le_opNorm u)
        hscale_pos.le
    refine hS_le.trans ?_
    have h1v : 1 + ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    calc scale * ‖T_C‖ ≤ scale * (C₂ * (1 + ‖v‖)) := by gcongr
      _ ≤ scale * (C₂ * (1 + ‖v‖) ^ 2) := by gcongr
      _ = C₂ := by
          have hvpos : (0 : ℝ) < 1 + ‖v‖ := by positivity
          simp only [scale, Real.rpow_neg hvpos.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hvpos.ne']
  have hS_adj : ContinuousLinearMap.adjoint S = S := by
    have hstar :
        star (hm.toLp (bogovskiiSymbol ψ j k v)) = hm.toLp (bogovskiiSymbol ψ j k v) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (hm.toLp (bogovskiiSymbol ψ j k v)), hm.coeFn_toLp]
        with ζ h1 h2
      rw [h1, Pi.star_apply, h2, bogovskiiSymbol_real]
    have hTC_adj : ContinuousLinearMap.adjoint T_C = T_C := by
      rw [Lp.adjoint_fourierMultiplierCLM, hstar]
    have hre : ∀ u₁ u₂ : Lp ℂ 2 (volume : Measure Euclid3), ⟪u₁, u₂⟫_ℝ = (⟪u₁, u₂⟫_ℂ).re := by
      intro u₁ u₂
      rw [L2.inner_def, L2.inner_def]
      have hint : Integrable (fun x ↦ ⟪u₁ x, u₂ x⟫_ℂ) volume := L2.integrable_inner u₁ u₂
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Complex.reCLM_apply, Complex.inner, RCLike.inner_apply]
    refine ((ContinuousLinearMap.eq_adjoint_iff S S).mpr fun f₁ f₂ ↦ ?_).symm
    simp only [S, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 1
    rw [hre, hre]
    conv_lhs => rw [← hTC_adj]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hk_sm : StronglyMeasurable (Function.uncurry k_op) :=
    (stronglyMeasurable_bogovskiiDerivKernel_clm hψ j k v).const_smul scale
  have hS_rep : ∀ (f : Lp ℂ 2 (volume : Measure Euclid3)) (s : Set Euclid3), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → S f x = ∫ y, k_op x y (f y) := by
    intro f s hs hf
    filter_upwards [Lp.coeFn_smul scale (T_C f),
      fourierMultiplier_ae_eq_integral_derivKernel hψ hψs j k v hm f s hs hf]
      with x h1 h2 hxs
    rw [show S f x = (scale • T_C f) x from rfl, h1, Pi.smul_apply, h2 hxs]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [k_op, smul_eq_mul, Complex.real_smul]
  have hS_rep' : ∀ (f : Lp ℂ 2 (volume : Measure Euclid3)) (s : Set Euclid3), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) →
      ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint S f x = ∫ y, k_op x y (f y) := by
    rw [hS_adj]; exact hS_rep
  have hh2 : MemLp h 2 volume := hh.continuous.memLp_of_hasCompactSupport hhs
  have hcz := hC S k_op k_op hS_norm hk_sm hk_sm (hHorm j k v) (hHorm j k v)
    hS_rep hS_rep' (hh2.toLp h)
  obtain ⟨hg2, hTeq⟩ := fourierMultiplier_eq_conv_partialDeriv hψ hψs j k v hm hh hhs
  have hS_ae : (S (hh2.toLp h) : Euclid3 → ℂ) =ᵐ[volume]
      scale • (fun x ↦ ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y) := by
    filter_upwards [Lp.coeFn_smul scale (T_C (hh2.toLp h)), Lp.ext_iff.mp hTeq, hg2.coeFn_toLp]
      with x h1 h2 h3
    rw [show S (hh2.toLp h) x = (scale • T_C (hh2.toLp h)) x from rfl,
      h1, Pi.smul_apply, h2, h3, Pi.smul_apply]
  rw [eLpNorm_congr_ae hS_ae, eLpNorm_congr_ae hh2.coeFn_toLp, eLpNorm_const_smul] at hcz
  have hsc_enorm : ‖scale‖ₑ = ENNReal.ofReal scale := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hscale_pos]
  rw [hsc_enorm] at hcz
  have hinv : ENNReal.ofReal ((1 + ‖v‖) ^ 2) * ENNReal.ofReal scale = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hvpos : (0 : ℝ) < 1 + ‖v‖ := by positivity
    simp only [scale, Real.rpow_neg hvpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero 2 hvpos.ne'), ENNReal.ofReal_one]
  calc eLpNorm (fun x ↦ ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y)
          (ENNReal.ofReal q) volume
      = (ENNReal.ofReal ((1 + ‖v‖) ^ 2) * ENNReal.ofReal scale) *
          eLpNorm (fun x ↦ ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y)
            (ENNReal.ofReal q) volume := by rw [hinv, one_mul]
    _ = ENNReal.ofReal ((1 + ‖v‖) ^ 2) * (ENNReal.ofReal scale *
          eLpNorm (fun x ↦ ∫ y, bogovskiiOscKernel ψ j v (x - y) * partialDerivComplex k h y)
            (ENNReal.ofReal q) volume) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((1 + ‖v‖) ^ 2) * (C * eLpNorm h (ENNReal.ofReal q) volume) := by gcongr
    _ = C * ENNReal.ofReal ((1 + ‖v‖) ^ 2) * eLpNorm h (ENNReal.ofReal q) volume := by ring

end TauCeti.PDE
