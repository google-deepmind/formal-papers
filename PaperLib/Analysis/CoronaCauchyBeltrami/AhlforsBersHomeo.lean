module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersDiffeo
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Inverse Factorization, Bi-Hölder Bounds, and Measurable Principal Beltrami Homeomorphisms

This module builds Step 5 of the Ahlfors–Bers continuity proof on top of
`PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersDiffeo`:

1. Exact inverse identification `(F^μ)⁻¹ = F^ν` for smooth compactly supported `μ`, with a
   uniform support radius `R' = R + M₀(k, p, R)`.
2. Smooth mollification `mollifyBeltrami` preserving the `k`-Beltrami bound, compact support,
   and `L^p` / a.e. approximation.
3. Uniform upper and lower `(1 - 2 / p)`-Hölder estimates for arbitrary measurable compactly
   supported `k`-Beltrami coefficients, yielding the global homeomorphism
   `principalBeltramiHomeomorph : ℂ ≃ₜ ℂ` and uniform convergence of both `F^{μ_n}` and
   `(F^{μ_n})⁻¹`.
-/

@[expose] public section

namespace Complex.AhlforsBers

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap Bornology
open scoped ENNReal NNReal Real ComplexConjugate Convolution ContDiff Distributions

/-! ### Section 4: Smooth inverse `(F^μ)⁻¹ = F^ν` and uniform bi-Hölder bounds -/

/-- **Smooth inverse identification**: for smooth compactly supported `μ`
(`support μ ⊆ closedBall 0 R`), the inverse `g = (F^μ)⁻¹` is itself a principal Beltrami map `F^ν`
for a continuous `k`-Beltrami coefficient `ν` supported in a ball of radius `R + M₀(k, p, R)`
depending only on `(k, p, R)`. -/
theorem smooth_principalBeltramiMap_symm_eq_principalBeltramiMap {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} (hk : IsBeltramiCoeff k) {R : ℝ} (hR : 0 ≤ R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ R' : ℝ, R ≤ R' ∧ ∀ {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ),
      ContDiff ℝ ∞ μ → ∀ (hsupp : support μ ⊆ closedBall 0 R),
      ∃ (e : ℂ ≃ₜ ℂ) (ν : ℂ → ℂ) (hν : IsGlobalBeltramiCoeff k ν)
        (hsuppν : support ν ⊆ closedBall 0 R'),
        (∀ z, e z = principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
          hμ hsupp hcontr z) ∧
        (∀ w, e.symm w = principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
          hν hsuppν hcontr w) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  obtain ⟨M, hM_pos, hsup⟩ := exists_sup_bound_cauchyTransform hp2 hR
  let C₀ : ℝ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top‖)⁻¹
  let V : ℝ := (volume (closedBall (0 : ℂ) R) ^ (p : ℝ≥0∞)⁻¹.toReal).toReal
  let M₀ : ℝ := M * (C₀ * (k * V))
  have hM₀_nn : 0 ≤ M₀ := by
    have hC₀ : 0 ≤ C₀ := inv_nonneg.2 (sub_pos.2 hcontr).le
    have hk0 : 0 ≤ k := hk.nonneg
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    positivity
  refine ⟨R + M₀, by linarith, fun {μ} hμ hμ_sm hsupp ↦ ?_⟩
  obtain ⟨e, s, he_eq, hs_cont, hs_lim, hF_cd, hg_cd, hF_deriv, hg_deriv⟩ :=
    smooth_principalBeltramiMap_exists_homeomorph hp2 hR hμ hμ_sm hsupp hcontr
  -- Uniform bound `‖e z - z‖ ≤ M₀`.
  have he_sub : ∀ z, ‖e z - z‖ ≤ M₀ := fun z ↦ by
    have hd_le := eLpNorm_beltramiDensity_le hp1 ENNReal.coe_ne_top hμ hsupp hcontr
      hk.nonneg hμ.ae_norm_le
    have hT := hsup _ (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z
    rw [he_eq z, principalBeltramiMap_apply, add_sub_cancel_left]
    exact hT.trans (mul_le_mul_of_nonneg_left hd_le hM_pos.le)
  -- Define `ν(w) = -μ(g w) * (exp (s (g w)) / conj (exp (s (g w))))`.
  let ν : ℂ → ℂ := fun w ↦
    -(μ (e.symm w) * (Complex.exp (s (e.symm w)) / conj (Complex.exp (s (e.symm w)))))
  have hν_cont : Continuous ν := by
    have h1 : Continuous (fun w ↦ μ (e.symm w)) := hμ_sm.continuous.comp e.continuous_invFun
    have h2 : Continuous (fun w ↦ Complex.exp (s (e.symm w))) :=
      (Complex.continuous_exp.comp hs_cont).comp e.continuous_invFun
    have h3 : Continuous (fun w ↦ conj (Complex.exp (s (e.symm w)))) :=
      Complex.continuous_conj.comp h2
    exact (h1.mul (h2.div h3 fun w ↦ (map_ne_zero _).2 (Complex.exp_ne_zero _))).neg
  have hν_norm : ∀ w, ‖ν w‖ = ‖μ (e.symm w)‖ := fun w ↦ by
    dsimp only [ν]
    rw [norm_neg, norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)), mul_one]
  have hν : IsGlobalBeltramiCoeff k ν :=
    ⟨hk, hν_cont.aestronglyMeasurable, Eventually.of_forall fun w ↦ by
      rw [hν_norm]
      exact norm_le_of_continuous_of_ae_norm_le hμ_sm.continuous hμ.ae_norm_le (e.symm w)⟩
  have hsuppν : support ν ⊆ closedBall 0 (R + M₀) := by
    intro w hw
    have hμ_ne : μ (e.symm w) ≠ 0 := by
      intro h0
      exact hw (by simp [ν, h0])
    have hg_mem : e.symm w ∈ closedBall (0 : ℂ) R := hsupp hμ_ne
    rw [mem_closedBall, dist_zero_right] at hg_mem ⊢
    have htri : ‖w‖ ≤ ‖e.symm w‖ + ‖w - e.symm w‖ := by
      have := norm_add_le (e.symm w) (w - e.symm w)
      simpa using this
    have hsub : ‖w - e.symm w‖ ≤ M₀ := by
      have := he_sub (e.symm w)
      rwa [e.apply_symm_apply] at this
    linarith
  -- Show `u w := e.symm w - w` satisfies `u = T(\bar∂ u)` and `\bar∂ u =ᵐ beltramiDensity ν`.
  let u : ℂ → ℂ := fun w ↦ e.symm w - w
  have hu_cd : ContDiff ℝ 1 u := hg_cd.sub contDiff_id
  have hg_dbar : ∀ w, planarWirtingerDerivBar e.symm w = ν w * planarWirtingerDeriv e.symm w := by
    intro w
    rw [planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hg_deriv w),
      planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hg_deriv w)]
    have hca : conj (Complex.exp (s (e.symm w))) ≠ 0 :=
      (map_ne_zero _).2 (Complex.exp_ne_zero _)
    dsimp only [ν]
    field_simp [hca]
  have hu_dbar_eq : ∀ w, planarWirtingerDerivBar u w = planarWirtingerDerivBar e.symm w := by
    intro w
    have hd : HasFDerivAt u (fderiv ℝ e.symm w - ContinuousLinearMap.id ℝ ℂ) w :=
      (hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)
    rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (-(2 : ℂ)⁻¹) * hI2
  have hu_d_eq : ∀ w, planarWirtingerDeriv u w = planarWirtingerDeriv e.symm w - 1 := fun w ↦ by
    have hd : HasFDerivAt u (fderiv ℝ e.symm w - ContinuousLinearMap.id ℝ ℂ) w :=
      (hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination ((2 : ℂ)⁻¹) * hI2
  have hdub_supp : support (planarWirtingerDerivBar u) ⊆ closedBall 0 (R + M₀) := by
    intro w hw
    apply hsuppν
    intro hν0
    apply hw
    rw [hu_dbar_eq, hg_dbar, hν0, zero_mul]
  have hdub_cont : Continuous (planarWirtingerDerivBar u) := by
    rw [show planarWirtingerDerivBar u = fun w ↦ (2 : ℂ)⁻¹ *
      (fderiv ℝ u w 1 + I * fderiv ℝ u w I) from funext (planarWirtingerDerivBar_eq_fderiv u)]
    have hfd := hu_cd.continuous_fderiv one_ne_zero
    fun_prop
  have hdub_mem : MemLp (planarWirtingerDerivBar u) (p : ℝ≥0∞) volume :=
    hdub_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) (R + M₀)) hdub_supp)
  have hu_lim : Tendsto u (cobounded ℂ) (𝓝 0) := by
    have hT_lim : Tendsto (TauCeti.cauchyTransform
        (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)) (cobounded ℂ) (𝓝 0) :=
      tendsto_cauchyTransform_cobounded_of_memLp hp1.le
        (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
        (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
    have hg_cob : Tendsto e.symm (cobounded ℂ) (cobounded ℂ) := by
      rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
      intro r _
      refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.2
        ⟨r + M₀, trivial, fun w hw ↦ ?_⟩
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hw ⊢
      have htri : ‖w‖ ≤ ‖e.symm w‖ + ‖w - e.symm w‖ := by
        have := norm_add_le (e.symm w) (w - e.symm w); simpa using this
      have hsub : ‖w - e.symm w‖ ≤ M₀ := by
        have := he_sub (e.symm w); rwa [e.apply_symm_apply] at this
      linarith
    have hu_eq : u = fun w ↦ -TauCeti.cauchyTransform
        (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) (e.symm w) := by
      funext w
      have h1 : w = e.symm w + TauCeti.cauchyTransform
          (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) (e.symm w) := by
        calc w = e (e.symm w) := (e.apply_symm_apply w).symm
          _ = _ := by rw [he_eq, principalBeltramiMap_apply]
      dsimp only [u]
      linear_combination -h1
    rw [hu_eq]
    simpa using (hT_lim.comp hg_cob).neg
  -- `u - T(\bar∂ u)` is entire and vanishes at `∞`, so `u = T(\bar∂ u)`.
  let E : ℂ → ℂ := fun w ↦ u w - TauCeti.cauchyTransform (planarWirtingerDerivBar u) w
  have hE_cont : Continuous E := hu_cd.continuous.sub
    (continuous_cauchyTransform_of_memLp hp2 (by linarith) hdub_mem hdub_supp)
  have hE_lim : Tendsto E (cobounded ℂ) (𝓝 0) := by
    simpa using hu_lim.sub (tendsto_cauchyTransform_cobounded_of_memLp hp1.le hdub_mem hdub_supp)
  have hE_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ E 0 := by
    have h1 : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ u (planarWirtingerDerivBar u) := by
      have hw : TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) :=
        TauCeti.hasWeakFDerivOn_of_differentiableOn
          ((hu_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun w _ ↦ hu_cd.differentiable one_ne_zero w)
      exact hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv (.of_forall fun w ↦ by
        simp [planarWirtingerDerivBar_eq_fderiv])
    have h2 := (hasWeakFDerivOn_cauchyTransform_of_memLp hp2 (by linarith) hdub_mem hdub_supp)
      |>.hasWeakConjWirtingerDerivOn
    have h2' : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
        (TauCeti.cauchyTransform (planarWirtingerDerivBar u)) (planarWirtingerDerivBar u) := by
      refine h2.congr_ae_deriv (.of_forall fun w ↦ ?_)
      simp only [wirtingerCLM_apply, map_one, Complex.conj_I, smul_eq_mul, mul_one, mul_neg]
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination ((2 : ℂ)⁻¹ *
        (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
          (hdub_mem.toLp (planarWirtingerDerivBar u)) : ℂ → ℂ) w -
        (2 : ℂ)⁻¹ * planarWirtingerDerivBar u w) * hI2
    exact (h1.sub h2').congr_ae_deriv (.of_forall fun w ↦ by simp)
  have hE0 : ∀ w, E w = 0 := differentiable_eq_zero_of_tendsto_cobounded
    (differentiableOn_univ.1 (hE_weak.differentiableOn hE_cont.continuousOn)) hE_lim
  have hu_eq_T : u = TauCeti.cauchyTransform (planarWirtingerDerivBar u) :=
    funext fun w ↦ sub_eq_zero.1 (hE0 w)
  -- Compare weak Fréchet derivatives of `u = T(\bar∂ u)` to get `∂ u =ᵐ B_p (\bar∂ u)`.
  have hdu_ae : planarWirtingerDeriv u =ᵐ[volume]
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
        (hdub_mem.toLp (planarWirtingerDerivBar u)) : ℂ → ℂ) := by
    have h1 : TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hu_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        (fun w _ ↦ hu_cd.differentiable one_ne_zero w)
    have h2 := hasWeakFDerivOn_cauchyTransform_of_memLp hp2 (by linarith) hdub_mem hdub_supp
    rw [← hu_eq_T] at h2
    have hae := h1.ae_eq h2
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hae
    filter_upwards [hae] with w hw
    have hfd := fderiv_eq_wirtingerCLM (f := u) (z := w)
    rw [hfd] at hw
    have h1v := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hw
    have hIv := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hw
    simp only [wirtingerCLM_apply, map_one, Complex.conj_I, mul_one, mul_neg] at h1v hIv
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (2 : ℂ)⁻¹ * h1v - ((2 : ℂ)⁻¹ * I) * hIv +
      ((2 : ℂ)⁻¹ * (planarWirtingerDeriv u w -
        (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
          (hdub_mem.toLp (planarWirtingerDerivBar u)) : ℂ → ℂ) w)) * hI2
  -- Deduce `\bar∂ u =ᵐ beltramiDensity ν`.
  have hdub_eq_dens : planarWirtingerDerivBar u =ᵐ[volume]
      beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr := by
    have hres : hdub_mem.toLp (planarWirtingerDerivBar u) -
        mulBeltramiCLM hν (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
          (hdub_mem.toLp (planarWirtingerDerivBar u))) =
        (memLp_of_isGlobalBeltramiCoeff_support (p := (p : ℝ≥0∞)) hν hsuppν).toLp ν := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hdub_mem.toLp (planarWirtingerDerivBar u))
          (mulBeltramiCLM hν (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
            (hdub_mem.toLp (planarWirtingerDerivBar u)))),
        hdub_mem.coeFn_toLp,
        coeFn_mulBeltramiCLM hν (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
          (hdub_mem.toLp (planarWirtingerDerivBar u))),
        hdu_ae,
        (memLp_of_isGlobalBeltramiCoeff_support (p := (p : ℝ≥0∞)) hν hsuppν).coeFn_toLp]
        with w h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, ← h4, h5, hu_dbar_eq, hg_dbar, hu_d_eq]
      ring
    have hinv : hdub_mem.toLp (planarWirtingerDerivBar u) =
        beltramiNeumannInv hp1 ENNReal.coe_ne_top hν hcontr
          ((memLp_of_isGlobalBeltramiCoeff_support hν hsuppν).toLp ν) := by
      rw [← hres, beltramiNeumannInv_comp_one_sub]
    refine hdub_mem.coeFn_toLp.symm.trans ?_
    rw [hinv]
    exact (beltramiDensity_ae_eq hp1 ENNReal.coe_ne_top hν hsuppν hcontr).symm
  refine ⟨e, ν, hν, hsuppν, he_eq, fun w ↦ ?_⟩
  rw [principalBeltramiMap_apply]
  have hgw : e.symm w = w + u w := by dsimp [u]; ring
  rw [hgw, hu_eq_T]
  congr 1
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hdub_eq_dens] with x hx
  rw [hx]

/-! ### Section 5: Smooth mollification, uniform bi-Hölder bounds, and measurable homeomorphism -/

/-- Canonical smooth mollification `mollifyBeltrami k n μ` of a `k`-Beltrami coefficient `μ`:
clips `μ` to the closed `k`-ball so the bound holds everywhere, then convolves with the `n`-th
shrinking normalized bump `ContDiffBump.shrinking one_pos n`. -/
noncomputable def mollifyBeltrami (k : ℝ) (n : ℕ) (μ : ℂ → ℂ) : ℂ → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume]
    (fun z ↦ if ‖μ z‖ ≤ k then μ z else 0)

/-- `mollifyBeltrami k n μ` is smooth (`C^∞`) on `ℂ`. -/
theorem contDiff_mollifyBeltrami {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyBeltrami k n μ) := by
  let μ₀ : ℂ → ℂ := fun z ↦ if ‖μ z‖ ≤ k then μ z else 0
  have hμ₀_ae : μ₀ =ᵐ[volume] μ := by
    filter_upwards [hμ.ae_norm_le] with z hz
    simp [μ₀, hz]
  have hμ₀_loc : LocallyIntegrable μ₀ volume :=
    (hμ.memLp_top.locallyIntegrable le_top).congr hμ₀_ae.symm
  exact (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n).hasCompactSupport_normed
    |>.contDiff_convolution_left (lsmul ℝ ℝ)
      (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n).contDiff_normed hμ₀_loc

/-- Pointwise norm bound `‖mollifyBeltrami k n μ z‖ ≤ k` everywhere on `ℂ`. -/
theorem norm_mollifyBeltrami_le {k : ℝ} (hk : 0 ≤ k) (μ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ‖mollifyBeltrami k n μ z‖ ≤ k := by
  refine (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n).norm_normed_convolution_le
    (Eventually.of_forall fun x ↦ ?_) z
  split_ifs with h
  · exact h
  · simpa using hk

/-- Pointwise Lipschitz bound for `mollifyBeltrami` applied to two global `k`-Beltrami
coefficients satisfying `‖μ₁ x‖ ≤ k`, `‖μ₂ x‖ ≤ k`, and `‖μ₁ x - μ₂ x‖ ≤ δ` everywhere. -/
theorem norm_mollifyBeltrami_sub_le {k δ : ℝ} {μ₁ μ₂ : ℂ → ℂ} (n : ℕ)
    (hμ₁ : IsGlobalBeltramiCoeff k μ₁) (hμ₂ : IsGlobalBeltramiCoeff k μ₂)
    (h1 : ∀ x, ‖μ₁ x‖ ≤ k) (h2 : ∀ x, ‖μ₂ x‖ ≤ k)
    (hdiff : ∀ x, ‖μ₁ x - μ₂ x‖ ≤ δ) (z : ℂ) :
    ‖mollifyBeltrami k n μ₁ z - mollifyBeltrami k n μ₂ z‖ ≤ δ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n
  have hloc1 : LocallyIntegrable μ₁ volume := hμ₁.memLp_top.locallyIntegrable le_top
  have hloc2 : LocallyIntegrable μ₂ volume := hμ₂.memLp_top.locallyIntegrable le_top
  have hex1 := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    (ρ.continuous_normed (μ := volume)) hloc1 z
  have hex2 := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    (ρ.continuous_normed (μ := volume)) hloc2 z
  have hsub : mollifyBeltrami k n μ₁ z - mollifyBeltrami k n μ₂ z =
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (μ₁ - μ₂)) z := by
    simp only [mollifyBeltrami, convolution_def, h1, h2, ↓reduceIte]
    change (∫ t, (lsmul ℝ ℝ) (ρ.normed volume t) (μ₁ (z - t))) -
        (∫ t, (lsmul ℝ ℝ) (ρ.normed volume t) (μ₂ (z - t))) = _
    rw [← integral_sub hex1 hex2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [ContinuousLinearMap.lsmul_apply, Pi.sub_apply, smul_sub]
  rw [hsub]
  exact ρ.norm_normed_convolution_le (Eventually.of_forall hdiff) z

/-- `mollifyBeltrami k n μ` is a global `k`-Beltrami coefficient. -/
theorem isGlobalBeltramiCoeff_mollifyBeltrami {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) (n : ℕ) :
    IsGlobalBeltramiCoeff k (mollifyBeltrami k n μ) :=
  ⟨hμ.isBeltramiCoeff, (contDiff_mollifyBeltrami hμ n).continuous.aestronglyMeasurable,
    Eventually.of_forall (norm_mollifyBeltrami_le hμ.isBeltramiCoeff.nonneg μ n)⟩

/-- Support containment `support (mollifyBeltrami k n μ) ⊆ closedBall 0 (R + 1)`. -/
theorem support_mollifyBeltrami_subset {k : ℝ} {μ : ℂ → ℂ} {R : ℝ}
    (hsupp : support μ ⊆ closedBall 0 R) (n : ℕ) :
    support (mollifyBeltrami k n μ) ⊆ closedBall 0 (R + 1) := by
  let μ₀ : ℂ → ℂ := fun z ↦ if ‖μ z‖ ≤ k then μ z else 0
  have hsupp₀ : support μ₀ ⊆ closedBall 0 R := fun z hz ↦ by
    apply hsupp
    intro h0
    exact hz (by simp [μ₀, h0])
  intro z hz
  have hts := (ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n).tsupport_normed_convolution_subset
    (μ := volume) (g := μ₀) (subset_closure hz)
  rcases hts with ⟨a, ha, b, hb, rfl⟩
  have ha_le : ‖a‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right, ContDiffBump.rOut_shrinking] at ha
    exact ha.trans (div_le_self zero_le_one (by linarith))
  have hb_le : ‖b‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using
      closure_minimal hsupp₀ isClosed_closedBall hb
  rw [mem_closedBall, dist_zero_right]
  exact (norm_add_le a b).trans (by linarith)

/-- `mollifyBeltrami k n μ → μ` in `L^p(ℂ)` (`1 ≤ p < ∞`) when `μ` has compact support. -/
theorem tendsto_eLpNorm_mollifyBeltrami_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R) :
    Tendsto (fun n ↦ eLpNorm (mollifyBeltrami k n μ - μ) p volume) atTop (𝓝 0) := by
  let μ₀ : ℂ → ℂ := fun z ↦ if ‖μ z‖ ≤ k then μ z else 0
  have hμ₀_ae : μ₀ =ᵐ[volume] μ := by
    filter_upwards [hμ.ae_norm_le] with z hz
    simp [μ₀, hz]
  have hμ₀_mem : MemLp μ₀ p volume :=
    (memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).ae_eq hμ₀_ae.symm
  have ht := TauCeti.tendsto_eLpNorm_normed_convolution_sub hp_top
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) one_pos) hμ₀_mem
  refine ht.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hμ₀_ae] with z hz
  simp only [mollifyBeltrami, Pi.sub_apply, μ₀, hz]

/-- Every compactly supported measurable `k`-Beltrami coefficient admits a smooth compactly
supported approximating sequence converging almost everywhere with uniform `k`-bound and support
in `closedBall 0 (R + 1)`. -/
theorem exists_smooth_beltrami_approx {k : ℝ} {μ : ℂ → ℂ} {R : ℝ}
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R) :
    ∃ μn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (μn n)) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μn n)) ∧
      (∀ n, support (μn n) ⊆ closedBall 0 (R + 1)) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) := by
  have hlim : Tendsto (fun n ↦ eLpNorm (mollifyBeltrami k n μ - μ) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollifyBeltrami_sub (p := 2) (by norm_num) hμ hsupp
  have hmeas : TendstoInMeasure volume (fun n ↦ mollifyBeltrami k n μ) atTop μ :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  exact ⟨fun n ↦ mollifyBeltrami k (ns n) μ,
    fun n ↦ contDiff_mollifyBeltrami hμ (ns n),
    fun n ↦ isGlobalBeltramiCoeff_mollifyBeltrami hμ (ns n),
    fun n ↦ support_mollifyBeltrami_subset hsupp (ns n), hae⟩

/-- **Uniform upper and lower `(1 - 2 / p)`-Hölder estimates for all measurable compactly supported
`k`-Beltrami maps**, depending only on `(k, p, R)`. -/
theorem exists_biHolder_principalBeltramiMap {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} (hk : IsBeltramiCoeff k) {R : ℝ} (hR : 0 ≤ R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ C_up > 0, ∃ C_lo > 0, ∃ M₀ > 0,
      ∀ {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R),
        let F := principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hμ hsupp hcontr
        (∀ z, ‖F z - z‖ ≤ M₀) ∧
        (∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ ‖z₁ - z₂‖ + C_up * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ))) ∧
        (∀ z₁ z₂, ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ + C_lo * ‖F z₁ - F z₂‖ ^ (1 - 2 / (p : ℝ))) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨R', hRR', hsymm_ex⟩ :=
    smooth_principalBeltramiMap_symm_eq_principalBeltramiMap hp2 hk hR1 hcontr
  obtain ⟨C_H, hCH_pos, hHolder⟩ := exists_holder_bound_cauchyTransform hp2
  obtain ⟨M, hM_pos, hsup⟩ := exists_sup_bound_cauchyTransform hp2 hR
  let C₀ : ℝ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top‖)⁻¹
  let V : ℝ := (volume (closedBall (0 : ℂ) R) ^ (p : ℝ≥0∞)⁻¹.toReal).toReal
  let V' : ℝ := (volume (closedBall (0 : ℂ) R') ^ (p : ℝ≥0∞)⁻¹.toReal).toReal
  let C_up : ℝ := C_H * (C₀ * (k * V)) + 1
  let C_lo : ℝ := C_H * (C₀ * (k * V')) + 1
  let M₀ : ℝ := M * (C₀ * (k * V)) + 1
  have hC₀_nn : 0 ≤ C₀ := inv_nonneg.2 (sub_pos.2 hcontr).le
  have hCup_pos : 0 < C_up := by
    have : 0 ≤ C_H * (C₀ * (k * V)) := by
      have := hk.nonneg; have := ENNReal.toReal_nonneg (a := volume (closedBall (0 : ℂ) R) ^
        (p : ℝ≥0∞)⁻¹.toReal); positivity
    linarith
  have hClo_pos : 0 < C_lo := by
    have : 0 ≤ C_H * (C₀ * (k * V')) := by
      have := hk.nonneg; have := ENNReal.toReal_nonneg (a := volume (closedBall (0 : ℂ) R') ^
        (p : ℝ≥0∞)⁻¹.toReal); positivity
    linarith
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ M * (C₀ * (k * V)) := by
      have := hk.nonneg; have := ENNReal.toReal_nonneg (a := volume (closedBall (0 : ℂ) R) ^
        (p : ℝ≥0∞)⁻¹.toReal); positivity
    linarith
  refine ⟨C_up, hCup_pos, C_lo, hClo_pos, M₀, hM₀_pos, fun {μ} hμ hsupp ↦ ?_⟩
  dsimp only
  let F := principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hd_le := eLpNorm_beltramiDensity_le hp1 ENNReal.coe_ne_top hμ hsupp hcontr
    hk.nonneg hμ.ae_norm_le
  -- 1. Uniform displacement bound `‖F z - z‖ ≤ M₀`.
  have hdisp : ∀ z, ‖F z - z‖ ≤ M₀ := fun z ↦ by
    have hT := hsup _ (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z
    dsimp only [F]
    rw [principalBeltramiMap_apply, add_sub_cancel_left]
    calc ‖TauCeti.cauchyTransform (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z‖
        ≤ M * (C₀ * (k * V)) := hT.trans (mul_le_mul_of_nonneg_left hd_le hM_pos.le)
      _ ≤ M₀ := by dsimp [M₀]; linarith
  -- 2. Upper Hölder bound.
  have hup : ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ ‖z₁ - z₂‖ + C_up * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
    intro z₁ z₂
    have hH := hHolder _ R hR (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₁ z₂
    have hpow_nn : 0 ≤ ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hT_le : ‖TauCeti.cauchyTransform
          (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₁ -
        TauCeti.cauchyTransform
          (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₂‖ ≤
        C_up * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
      calc _ ≤ C_H * (C₀ * (k * V)) * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) :=
            hH.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_le hCH_pos.le) hpow_nn)
        _ ≤ C_up * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_up]; linarith) hpow_nn
    have htri : ‖F z₁ - F z₂‖ ≤ ‖z₁ - z₂‖ +
        ‖TauCeti.cauchyTransform (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₁ -
          TauCeti.cauchyTransform (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₂‖ := by
      have : F z₁ - F z₂ = (z₁ - z₂) +
          (TauCeti.cauchyTransform
              (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₁ -
            TauCeti.cauchyTransform
              (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z₂) := by
        simp only [F, principalBeltramiMap_apply]; ring
      rw [this]
      exact norm_add_le _ _
    linarith
  -- 3. Lower Hölder bound by smooth approximation `μ_n → μ` a.e.
  have hlo : ∀ z₁ z₂, ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ + C_lo * ‖F z₁ - F z₂‖ ^ (1 - 2 / (p : ℝ)) := by
    obtain ⟨μn, hμn_sm, hμn_bel, hμn_supp, hμn_ae⟩ := exists_smooth_beltrami_approx hμ hsupp
    have hsupp1 : support μ ⊆ closedBall 0 (R + 1) :=
      hsupp.trans (closedBall_subset_closedBall (by linarith))
    have hunif := tendstoUniformly_principalBeltramiMap_of_ae_tendsto hp2 hR1 hμn_bel hμ
      hμn_supp hsupp1 hcontr hμn_ae
    have hF_eq : principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp1 hcontr = F :=
      funext fun z ↦ principalBeltramiMap_congr_ae hp1 ENNReal.coe_ne_top hμ hμ hsupp1 hsupp
        hcontr EventuallyEq.rfl z
    rw [hF_eq] at hunif
    have hlo_n : ∀ n z₁ z₂,
        ‖z₁ - z₂‖ ≤
          ‖principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ -
            principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂‖ +
          C_lo * ‖principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ -
            principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂‖ ^
              (1 - 2 / (p : ℝ)) := by
      intro n z₁ z₂
      obtain ⟨e, ν, hν, hsuppν, he_eq, hsymm_eq⟩ := hsymm_ex (hμn_bel n) (hμn_sm n) (hμn_supp n)
      set w₁ := e z₁
      set w₂ := e z₂
      have hw1 : principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ =
          w₁ := (he_eq z₁).symm
      have hw2 : principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂ =
          w₂ := (he_eq z₂).symm
      rw [hw1, hw2]
      have hz1 : z₁ = principalBeltramiMap hp1 ENNReal.coe_ne_top hν hsuppν hcontr w₁ := by
        rw [← hsymm_eq w₁, e.symm_apply_apply]
      have hz2 : z₂ = principalBeltramiMap hp1 ENNReal.coe_ne_top hν hsuppν hcontr w₂ := by
        rw [← hsymm_eq w₂, e.symm_apply_apply]
      have hH := hHolder _ R' (by linarith)
        (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr)
        (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₁ w₂
      have hdν_le := eLpNorm_beltramiDensity_le hp1 ENNReal.coe_ne_top hν hsuppν hcontr
        hk.nonneg hν.ae_norm_le
      have hpow_nn : 0 ≤ ‖w₁ - w₂‖ ^ (1 - 2 / (p : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hT_le : ‖TauCeti.cauchyTransform
            (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₁ -
          TauCeti.cauchyTransform
            (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₂‖ ≤
          C_lo * ‖w₁ - w₂‖ ^ (1 - 2 / (p : ℝ)) := by
        calc _ ≤ C_H * (C₀ * (k * V')) * ‖w₁ - w₂‖ ^ (1 - 2 / (p : ℝ)) :=
              hH.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdν_le hCH_pos.le) hpow_nn)
          _ ≤ C_lo * ‖w₁ - w₂‖ ^ (1 - 2 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right (by dsimp [C_lo]; linarith) hpow_nn
      have htri : ‖z₁ - z₂‖ ≤ ‖w₁ - w₂‖ +
          ‖TauCeti.cauchyTransform
              (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₁ -
            TauCeti.cauchyTransform
              (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₂‖ := by
        rw [hz1, hz2]
        have : principalBeltramiMap hp1 ENNReal.coe_ne_top hν hsuppν hcontr w₁ -
            principalBeltramiMap hp1 ENNReal.coe_ne_top hν hsuppν hcontr w₂ =
            (w₁ - w₂) +
            (TauCeti.cauchyTransform
                (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₁ -
              TauCeti.cauchyTransform
                (beltramiDensity hp1 ENNReal.coe_ne_top hν hsuppν hcontr) w₂) := by
          simp only [principalBeltramiMap_apply]; ring
        rw [this]
        exact norm_add_le _ _
      linarith
    intro z₁ z₂
    have ht1 := hunif.tendsto_at z₁
    have ht2 := hunif.tendsto_at z₂
    have hnorm_lim : Tendsto (fun n ↦
        ‖principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ -
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂‖)
        atTop (𝓝 ‖F z₁ - F z₂‖) :=
      (ht1.sub ht2).norm
    have hexp_pos : 0 < 1 - 2 / (p : ℝ) := by
      have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp_gt2
      linarith
    have hrhs_lim : Tendsto (fun n ↦
        ‖principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ -
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂‖ +
        C_lo * ‖principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₁ -
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z₂‖ ^
            (1 - 2 / (p : ℝ))) atTop
        (𝓝 (‖F z₁ - F z₂‖ + C_lo * ‖F z₁ - F z₂‖ ^ (1 - 2 / (p : ℝ)))) :=
      hnorm_lim.add (tendsto_const_nhds.mul
        ((Real.continuous_rpow_const hexp_pos.le).tendsto _ |>.comp hnorm_lim))
    exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun n ↦ hlo_n n z₁ z₂)
  exact ⟨hdisp, hup, hlo⟩

/-- **Global homeomorphism for arbitrary measurable compactly supported `k`-Beltrami coefficients**:
for `IsGlobalBeltramiCoeff k μ` with `support μ ⊆ closedBall 0 R` (`0 ≤ R`) and `k * ‖B_p‖ < 1`
(`2 < p < ∞`), `principalBeltramiMap` is a homeomorphism `ℂ ≃ₜ ℂ`. -/
noncomputable def principalBeltramiHomeomorph {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) : ℂ ≃ₜ ℂ :=
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  let F := principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hF_cont : Continuous F :=
    continuous_id.add (continuous_cauchyTransform_of_memLp hp2 hR
      (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr))
  have hbij : Function.Bijective F := by
    have h1 := exists_biHolder_principalBeltramiMap hp2 hμ.isBeltramiCoeff hR hcontr
    obtain ⟨_, _, C_lo, _, _, _, hbi⟩ := h1
    obtain ⟨_, _, hlo⟩ := hbi hμ hsupp
    have hinj : Function.Injective F := fun z₁ z₂ h ↦ by
      have h0 : ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ + C_lo * ‖F z₁ - F z₂‖ ^ (1 - 2 / (p : ℝ)) :=
        hlo z₁ z₂
      have hexp_ne : (1 - 2 / (p : ℝ)) ≠ 0 := by
        have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp_gt2
        linarith
      rw [h, sub_self, norm_zero, Real.zero_rpow hexp_ne, mul_zero, add_zero] at h0
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have hsurj : Function.Surjective F := by
      intro w
      obtain ⟨μn, hμn_sm, hμn_bel, hμn_supp, hμn_ae⟩ := exists_smooth_beltrami_approx hμ hsupp
      have hR1 : 0 ≤ R + 1 := by linarith
      have hsupp1 : support μ ⊆ closedBall 0 (R + 1) :=
        hsupp.trans (closedBall_subset_closedBall (by linarith))
      have hunif := tendstoUniformly_principalBeltramiMap_of_ae_tendsto hp2 hR1 hμn_bel hμ
        hμn_supp hsupp1 hcontr hμn_ae
      have hF_eq : principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp1 hcontr = F :=
        funext fun z ↦ principalBeltramiMap_congr_ae hp1 ENNReal.coe_ne_top hμ hμ hsupp1 hsupp
          hcontr EventuallyEq.rfl z
      rw [hF_eq] at hunif
      obtain ⟨_, _, _, _, M₁, _, hbi1⟩ :=
        exists_biHolder_principalBeltramiMap hp2 hμ.isBeltramiCoeff hR1 hcontr
      have hzn : ∀ n, ∃ z ∈ closedBall (0 : ℂ) (‖w‖ + M₁),
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel n) (hμn_supp n) hcontr z = w := by
        intro n
        obtain ⟨e, _, he_eq, _, _, _, _, _, _⟩ :=
          smooth_principalBeltramiMap_exists_homeomorph hp2 hR1 (hμn_bel n) (hμn_sm n)
            (hμn_supp n) hcontr
        refine ⟨e.symm w, ?_, by rw [← he_eq, e.apply_symm_apply]⟩
        rw [mem_closedBall, dist_zero_right]
        have hdisp := (hbi1 (hμn_bel n) (hμn_supp n)).1 (e.symm w)
        rw [← he_eq, e.apply_symm_apply] at hdisp
        have htri : ‖e.symm w‖ ≤ ‖w‖ + ‖w - e.symm w‖ := by
          have := norm_sub_le w (w - e.symm w); simpa using this
        linarith
      choose zn hzn_mem hzn_eq using hzn
      obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) (‖w‖ + M₁)).tendsto_subseq hzn_mem
      have hFz_lim : Tendsto (fun j ↦
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel (φ j)) (hμn_supp (φ j)) hcontr
            (zn (φ j))) atTop (𝓝 (F z)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [Metric.tendstoUniformly_iff] at hunif
        have h1 := hφ_mono.tendsto_atTop.eventually (hunif (ε / 2) (half_pos hε))
        have h2 := Metric.tendsto_nhds.1 ((hF_cont.tendsto z).comp hφ_lim) (ε / 2) (half_pos hε)
        filter_upwards [h1, h2] with j hj1 hj2
        calc dist (principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel (φ j))
                (hμn_supp (φ j)) hcontr (zn (φ j))) (F z)
            ≤ dist (principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel (φ j))
                (hμn_supp (φ j)) hcontr (zn (φ j))) (F (zn (φ j))) +
              dist (F (zn (φ j))) (F z) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_comm] using hj1 (zn (φ j))) hj2
          _ = ε := add_halves ε
      have hw_lim : Tendsto (fun j ↦
          principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel (φ j)) (hμn_supp (φ j)) hcontr
            (zn (φ j))) atTop (𝓝 w) := by
        have hconst : (fun j ↦ principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn_bel (φ j))
            (hμn_supp (φ j)) hcontr (zn (φ j))) = fun _ ↦ w := funext fun j ↦ hzn_eq (φ j)
        rw [hconst]
        exact tendsto_const_nhds
      exact ⟨z, tendsto_nhds_unique hFz_lim hw_lim⟩
    exact ⟨hinj, hsurj⟩
  have hinv_cont : Continuous (Equiv.ofBijective F hbij).symm := by
    obtain ⟨_, _, C_lo, hClo_pos, _, _, hbi⟩ :=
      exists_biHolder_principalBeltramiMap hp2 hμ.isBeltramiCoeff hR hcontr
    obtain ⟨_, _, hlo⟩ := hbi hμ hsupp
    have hexp_pos : 0 < 1 - 2 / (p : ℝ) := by
      have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp_gt2
      linarith
    rw [Metric.continuous_iff]
    intro w ε hε
    have ht0 : Tendsto (fun r : ℝ ↦ r + C_lo * r ^ (1 - 2 / (p : ℝ))) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ ↦ r + C_lo * r ^ (1 - 2 / (p : ℝ))) :=
        continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hexp_pos.le))
      simpa [Real.zero_rpow hexp_pos.ne'] using hcont.tendsto 0
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.1 ht0 ε hε
    refine ⟨δ, hδ, fun w' hw' ↦ ?_⟩
    set z := (Equiv.ofBijective F hbij).symm w
    set z' := (Equiv.ofBijective F hbij).symm w'
    have hFz : F z = w := (Equiv.ofBijective F hbij).apply_symm_apply w
    have hFz' : F z' = w' := (Equiv.ofBijective F hbij).apply_symm_apply w'
    have h1 : ‖z' - z‖ ≤ ‖F z' - F z‖ + C_lo * ‖F z' - F z‖ ^ (1 - 2 / (p : ℝ)) := hlo z' z
    rw [hFz', hFz] at h1
    have h2 := hδ_lt (x := ‖w' - w‖) (by simpa [Real.dist_eq, dist_eq_norm] using hw')
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg hClo_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))] at h2
    exact (by simpa [dist_eq_norm] using h1.trans_lt h2)
  { toEquiv := Equiv.ofBijective F hbij
    continuous_toFun := hF_cont
    continuous_invFun := hinv_cont }

/-- Evaluation formula for `principalBeltramiHomeomorph`. -/
@[simp]
theorem principalBeltramiHomeomorph_apply {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr z =
      principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hμ hsupp hcontr z := rfl

/-- Uniform convergence of inverse principal Beltrami homeomorphisms `(F^{μ_n})⁻¹ → (F^μ)⁻¹` on `ℂ`
under bounded almost-everywhere convergence `μ_n → μ` with uniform compact support. -/
theorem tendstoUniformly_principalBeltramiHomeomorph_symm_of_ae_tendsto {p : ℝ≥0}
    (hp2 : (2 : ℝ≥0) < p) [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hμn : ∀ n, IsGlobalBeltramiCoeff k (μn n))
    (hμ : IsGlobalBeltramiCoeff k μ) (hsuppn : ∀ n, support (μn n) ⊆ closedBall 0 R)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) :
    TendstoUniformly
      (fun n ↦ (principalBeltramiHomeomorph hp2 hR (hμn n) (hsuppn n) hcontr).symm)
      (principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr).symm
      atTop := by
  have hunif := tendstoUniformly_principalBeltramiMap_of_ae_tendsto hp2 hR hμn hμ hsuppn hsupp
    hcontr hae
  obtain ⟨_, _, C_lo, hClo_pos, _, _, hbi⟩ :=
    exists_biHolder_principalBeltramiMap hp2 hμ.isBeltramiCoeff hR hcontr
  have hexp_pos : 0 < 1 - 2 / (p : ℝ) := by
    have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp_gt2
    linarith
  have ht0 : Tendsto (fun r : ℝ ↦ r + C_lo * r ^ (1 - 2 / (p : ℝ))) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ r + C_lo * r ^ (1 - 2 / (p : ℝ))) :=
      continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hexp_pos.le))
    simpa [Real.zero_rpow hexp_pos.ne'] using hcont.tendsto 0
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.1 ht0 ε hε
  filter_upwards [hunif δ hδ] with n hn w
  set F := principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr
  set Fn := principalBeltramiHomeomorph hp2 hR (hμn n) (hsuppn n) hcontr
  have hlo_n : ‖F.symm w - Fn.symm w‖ ≤ ‖Fn (F.symm w) - Fn (Fn.symm w)‖ +
      C_lo * ‖Fn (F.symm w) - Fn (Fn.symm w)‖ ^ (1 - 2 / (p : ℝ)) :=
    (hbi (hμn n) (hsuppn n)).2.2 (F.symm w) (Fn.symm w)
  have hFn_diff : ‖Fn (F.symm w) - Fn (Fn.symm w)‖ < δ := by
    rw [Fn.apply_symm_apply]
    have hFw : Fn (F.symm w) - w = Fn (F.symm w) - F (F.symm w) := by rw [F.apply_symm_apply]
    rw [hFw, norm_sub_rev]
    simpa only [dist_eq_norm, F, Fn, principalBeltramiHomeomorph_apply] using hn (F.symm w)
  have h2 := hδ_lt (x := ‖Fn (F.symm w) - Fn (Fn.symm w)‖)
    (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hFn_diff)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg hClo_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))] at h2
  rw [dist_eq_norm]
  exact hlo_n.trans_lt h2

end Complex.AhlforsBers
