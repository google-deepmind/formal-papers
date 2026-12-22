/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumExtension
public import PaperLib.Analysis.Fourier.SpectralMeasure.PairMeasure

import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# Spectral Pair Momentum Extensions, Fourier Uniqueness, and $L^1 \cap L^2$ Approximation

Core Fourier-analytic tools for Pedersen's spectral pair characterization on open subsets
$\Omega \subseteq \mathbb{R}^d$:

1. **Forward Pedersen theorem (`isCommutingMomentumExtension_of_hasSpectralPairMeasure`)**: on any
   open set $\Omega \subseteq \mathbb{R}^d$ admitting a spectral pair measure $\mu$
   (`HasSpectralPairMeasure Ω μ`), conjugating the coordinate multiplication operators on
   $L^2(\mu)$ by `spectralPairFourierEquiv` yields a strongly commuting family of self-adjoint
   extensions of the directional core momentum operators on $L^2(\Omega)$.
2. **Complex $L^1(\mu)$ Fourier uniqueness (`ae_eq_zero_of_forall_integral_expChar_mul_eq_zero`)**:
   if $h \in L^1(\mu; \mathbb{C})$ has vanishing Fourier transform against $\mu$ everywhere on
   $\mathbb{R}^d$, then $h = 0$ $\mu$-almost everywhere.
3. **Simultaneous $L^1 \cap L^2$ approximation (`exists_cc_approx_l1_l2`)**: any function in
   $L^1(\Omega) \cap L^2(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^d$ is approximated
   simultaneously in $L^1(\mathbb{R}^d)$ and $L^2(\mathbb{R}^d)$ by compactly supported continuous
   functions with support contained in $\Omega$.

## Main declarations

* `MeasureTheory.isCommutingMomentumExtension_of_hasSpectralPairMeasure`
* `MeasureTheory.ae_eq_zero_of_forall_integral_expChar_mul_eq_zero`
* `MeasureTheory.exists_cc_approx_l1_l2`

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LinearPMap
  Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section ForwardPedersen

variable {d : ℕ}

private lemma fourier_eq_integral_expChar (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 f ξ = ∫ x, expChar ξ x * f x ∂volume := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, expChar_def]; congr 2; rw [real_inner_comm]; push_cast; ring

private lemma fourier_lineDeriv_single_eq {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_comp : HasCompactSupport φ)
    (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (2 * Real.pi * Complex.I)⁻¹ *
      lineDeriv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) ξ =
      (ξ j : ℂ) * 𝓕 φ ξ := by
  let v := EuclideanSpace.single j (1 : ℝ)
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hexp_eq : (expChar ξ : EuclideanSpace ℝ (Fin d) → ℂ) = posExpChar (-ξ) :=
    funext fun x ↦ (posExpChar_neg_left ξ x).symm
  have hexp_diff : ContDiff ℝ (⊤ : ℕ∞) (expChar ξ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [hexp_eq]; exact contDiff_posExpChar (-ξ)
  have hd_exp (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (expChar ξ) x v = -c * (ξ j : ℂ) * expChar ξ x := by
    rw [← (hexp_diff.differentiable (by simp) x).lineDeriv_eq_fderiv, hexp_eq,
      lineDeriv_posExpChar_single (-ξ) x j]
    simp only [PiLp.neg_apply, Complex.ofReal_neg, posExpChar_neg_left, c]
    ring
  have hdf_φ : Continuous fun x ↦ fderiv ℝ φ x v :=
    ((hφ_diff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hdf_φ_comp : HasCompactSupport fun x ↦ fderiv ℝ φ x v :=
    HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ ↦ L v)
      (hφ_comp.fderiv ℝ) rfl
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := expChar ξ) (g := φ) (v := v)
    (((by simp_rw [hd_exp]; fun_prop : Continuous fun x ↦ fderiv ℝ (expChar ξ) x v).mul
      hφ_diff.continuous).integrable_of_hasCompactSupport hφ_comp.mul_left)
    (((continuous_expChar ξ).mul hdf_φ).integrable_of_hasCompactSupport hdf_φ_comp.mul_left)
    (((continuous_expChar ξ).mul hφ_diff.continuous).integrable_of_hasCompactSupport
      hφ_comp.mul_left)
    (fun x _ ↦ hexp_diff.differentiable (by simp) x)
    (fun x _ ↦ hφ_diff.differentiable (by simp) x)
  simp_rw [hd_exp] at hibp
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar]
  have h1 : (∫ x, expChar ξ x * (c⁻¹ * lineDeriv ℝ φ x v) ∂volume) =
      c⁻¹ * ∫ x, expChar ξ x * fderiv ℝ φ x v ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [(hφ_diff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    ring
  have h2 : (∫ x, (-c * (ξ j : ℂ) * expChar ξ x) * φ x ∂volume) =
      -c * (ξ j : ℂ) * ∫ x, expChar ξ x * φ x ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [h1, hibp, h2]
  field_simp [hc_ne]

private lemma momentumOp_testFn_data {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (j : Fin d) (u : Lp ℂ 2 (volume.restrict Ω)) (hu : u ∈ (coreMomentumOp Ω j).domain) :
    ∃ (φ dφ : EuclideanSpace ℝ (Fin d) → ℂ)
      (_ : ContDiff ℝ (⊤ : ℕ∞) φ) (_ : HasCompactSupport φ)
      (_ : IntegrableOn φ Ω volume) (hφ_mem : MemLp φ 2 (volume.restrict Ω))
      (_ : IntegrableOn dφ Ω volume) (hdφ_mem : MemLp dφ 2 (volume.restrict Ω)),
      tsupport φ ⊆ Ω ∧ tsupport dφ ⊆ Ω ∧
      u = hφ_mem.toLp φ ∧
      coreMomentumOp Ω j ⟨u, hu⟩ = hdφ_mem.toLp dφ ∧
      ∀ ξ, 𝓕 dφ ξ = (ξ j : ℂ) * 𝓕 φ ξ := by
  let v := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨φ, hφ_diff, hφ_comp, hφ_supp, hφ_ae⟩ :=
    (mem_coreMomentumOp_domain_iff hopen j u).mp hu
  obtain ⟨hf_d, hcore_ae⟩ := coreMomentumOp_apply_ae hopen j hφ_diff hφ_comp hφ_supp hφ_ae
  let dφ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    (2 * Real.pi * Complex.I)⁻¹ * lineDeriv ℝ φ x v
  have hdφ_eq : dφ = fun x ↦ (2 * Real.pi * Complex.I)⁻¹ * fderiv ℝ φ x v := funext fun x ↦ by
    dsimp only [dφ]; rw [(hφ_diff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hfderiv_cont : Continuous fun x ↦ fderiv ℝ φ x v :=
    ((hφ_diff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hdφ_cont : Continuous dφ := by
    rw [hdφ_eq]; exact continuous_const.mul hfderiv_cont
  have hdφ_supp_sub : tsupport dφ ⊆ tsupport φ := by
    rw [hdφ_eq]
    exact tsupport_mul_subset_right.trans
      ((tsupport_comp_subset (f := fun x ↦ fderiv ℝ φ x)
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ ↦ L v) rfl).trans
        (tsupport_fderiv_subset ℝ))
  have hdφ_comp : HasCompactSupport dφ :=
    hφ_comp.isCompact.of_isClosed_subset (isClosed_tsupport dφ) hdφ_supp_sub
  have hφ_int : IntegrableOn φ Ω volume :=
    (hφ_diff.continuous.integrable_of_hasCompactSupport hφ_comp).integrableOn
  have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
    (hφ_diff.continuous.memLp_of_hasCompactSupport hφ_comp).mono_measure Measure.restrict_le_self
  have hdφ_int : IntegrableOn dφ Ω volume :=
    (hdφ_cont.integrable_of_hasCompactSupport hdφ_comp).integrableOn
  have hdφ_mem : MemLp dφ 2 (volume.restrict Ω) :=
    (hdφ_cont.memLp_of_hasCompactSupport hdφ_comp).mono_measure Measure.restrict_le_self
  have hproof : hf_d = hu := Subsingleton.elim hf_d hu
  subst hproof
  exact ⟨φ, dφ, hφ_diff, hφ_comp, hφ_int, hφ_mem, hdφ_int, hdφ_mem, hφ_supp,
    hdφ_supp_sub.trans hφ_supp, Lp.ext (hφ_ae.trans hφ_mem.coeFn_toLp.symm),
    Lp.ext (hcore_ae.trans hdφ_mem.coeFn_toLp.symm),
    fun ξ ↦ fourier_lineDeriv_single_eq hφ_diff hφ_comp j ξ⟩

/-- **Pedersen's theorem (forward direction)**: on any open subset $\Omega \subseteq \mathbb{R}^d$
admitting a spectral pair measure $\mu$, conjugating coordinate multiplication operators on
$L^2(\mu)$ by the spectral Fourier equivalence yields a commuting momentum extension. -/
theorem isCommutingMomentumExtension_of_hasSpectralPairMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hpair : HasSpectralPairMeasure Ω μ) :
    HasMomentumExtensionProperty Ω := by
  let F : Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := spectralPairFourierEquiv hpair
  let eF : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 (volume.restrict Ω) := F.symm
  let eFl : Lp ℂ 2 μ ≃ₗ[ℂ] Lp ℂ 2 (volume.restrict Ω) := eF
  let M : Fin d → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ :=
    fun j ↦ l2MultOp μ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ))
  let H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    fun j ↦ (M j).conj eFl
  have hM_meas (j : Fin d) : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)).aemeasurable
  have hM_sa (j : Fin d) : IsSelfAdjoint (M j) :=
    isSelfAdjoint_l2MultOp_ofReal (PiLp.continuous_apply 2 _ j).aemeasurable
  have hH_sa (j : Fin d) : IsSelfAdjoint (H j) :=
    isSelfAdjoint_unitaryConj_l2MultOp_ofReal (PiLp.continuous_apply 2 _ j).aemeasurable F.symm
  rw [hasMomentumExtensionProperty_def]
  simp_rw [isCommutingMomentumExtension_def]
  refine ⟨H, hH_sa, fun j ↦ ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩, fun j k ↦ ?_⟩
  · obtain ⟨φ, dφ, _, _, hφ_int, hφ_mem, hdφ_int, hdφ_mem, hφ_supp, hdφ_supp, hu_eq, hcu_eq,
      hfour⟩ := momentumOp_testFn_data hopen j u hu
    have hind_φ : Ω.indicator φ = φ := indicator_eq_self.mpr
      fun x hx ↦ hφ_supp (subset_tsupport φ hx)
    have hind_dφ : Ω.indicator dφ = dφ := indicator_eq_self.mpr
      fun x hx ↦ hdφ_supp (subset_tsupport dφ hx)
    have hFu_ae : (F u : _ → ℂ) =ᵐ[μ] 𝓕 φ := by
      rw [hu_eq]
      exact (coeFn_spectralPairFourierEquiv_of_integrableOn hpair hφ_int hφ_mem).trans
        (by rw [hind_φ])
    have hFcu_ae : (F (coreMomentumOp Ω j ⟨u, hu⟩) : _ → ℂ) =ᵐ[μ] 𝓕 dφ := by
      rw [hcu_eq]
      exact (coeFn_spectralPairFourierEquiv_of_integrableOn hpair hdφ_int hdφ_mem).trans
        (by rw [hind_dφ])
    rw [LinearPMap.mem_conj_domain_iff, l2MultOp_domain, mem_l2MultOpDomain_iff]
    change MemLp (fun x ↦ (x j : ℂ) * (F u : _ → ℂ) x) 2 μ
    refine (Lp.memLp (F (coreMomentumOp Ω j ⟨u, hu⟩))).ae_eq ?_
    filter_upwards [hFcu_ae, hFu_ae] with ξ h1 h2
    rw [h1, h2, hfour ξ]
  · obtain ⟨φ, dφ, _, _, hφ_int, hφ_mem, hdφ_int, hdφ_mem, hφ_supp, hdφ_supp, hu_eq, hcu_eq,
      hfour⟩ := momentumOp_testFn_data hopen j (u : _) u.property
    have hind_φ : Ω.indicator φ = φ := indicator_eq_self.mpr
      fun x hx ↦ hφ_supp (subset_tsupport φ hx)
    have hind_dφ : Ω.indicator dφ = dφ := indicator_eq_self.mpr
      fun x hx ↦ hdφ_supp (subset_tsupport dφ hx)
    have hFu_ae : (F (u : _) : _ → ℂ) =ᵐ[μ] 𝓕 φ := by
      rw [hu_eq]
      exact (coeFn_spectralPairFourierEquiv_of_integrableOn hpair hφ_int hφ_mem).trans
        (by rw [hind_φ])
    have hFcu_ae : (F (coreMomentumOp Ω j u) : _ → ℂ) =ᵐ[μ] 𝓕 dφ := by
      rw [hcu_eq]
      exact (coeFn_spectralPairFourierEquiv_of_integrableOn hpair hdφ_int hdφ_mem).trans
        (by rw [hind_dφ])
    have hv_dom : F (v : _) ∈ (M j).domain := LinearPMap.mem_conj_domain_iff.mp v.property
    have hMv : M j ⟨F (v : _), hv_dom⟩ = F (coreMomentumOp Ω j u) := by
      apply Lp.ext
      filter_upwards [l2MultOp_apply_ae μ _ ⟨F (v : _), hv_dom⟩, hFcu_ae, hFu_ae] with ξ h1 h2 h3
      rw [h1, h2, hfour ξ]
      exact congrArg (fun w : Lp ℂ 2 (volume.restrict Ω) ↦ (F w : _ → ℂ) ξ) huv ▸ by rw [h3]
    change coreMomentumOp Ω j u = (M j).conj eFl v
    rw [LinearPMap.conj_apply]
    have hMeq : M j ⟨eFl.symm (v : _), LinearPMap.mem_conj_domain_iff.mp v.property⟩ =
        F (coreMomentumOp Ω j u) :=
      (congrArg (M j) (Subtype.ext rfl)).trans hMv
    rw [hMeq]
    exact (F.symm_apply_apply _).symm
  · refine ((LinearPMap.stronglyCommute_tfae (hH_sa j) (hH_sa k)).out 1 5).mpr fun z w hz hw ↦ ?_
    ext f
    simp only [mul_apply_eq_comp, H, eFl,
      LinearPMap.resolvent_conj eF ((hM_sa j).mem_continuousResolventSet_of_im_ne_zero hz),
      LinearPMap.resolvent_conj eF ((hM_sa k).mem_continuousResolventSet_of_im_ne_zero hw),
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    refine Lp.ext_iff.mp (congrArg eF (Lp.ext ?_))
    have hreal (i : Fin d) : ∀ᵐ ξ ∂μ, ((ξ i : ℂ)).im = 0 :=
      Eventually.of_forall fun _ ↦ Complex.ofReal_im _
    filter_upwards [l2MultOp_resolvent_apply_ae (hM_meas j) (hreal j) hz
        ((M k).resolvent w (F f)),
      l2MultOp_resolvent_apply_ae (hM_meas k) (hreal k) hw (F f),
      l2MultOp_resolvent_apply_ae (hM_meas k) (hreal k) hw
        ((M j).resolvent z (F f)),
      l2MultOp_resolvent_apply_ae (hM_meas j) (hreal j) hz (F f)] with ξ h1 h2 h3 h4
    change (((M j).resolvent z ((M k).resolvent w (F f)) : Lp ℂ 2 μ) : _ → ℂ) ξ =
      (((M k).resolvent w ((M j).resolvent z (F f)) : Lp ℂ 2 μ) : _ → ℂ) ξ
    rw [h1, h2, h3, h4]; ring

end ForwardPedersen

section FourierUniquenessAndApproximation

variable {d : ℕ}

/-- **Fourier uniqueness for complex $L^1(\mu)$ densities**: if $\mu$ is a measure on
$\mathbb{R}^d$ and $h \in L^1(\mu; \mathbb{C})$ satisfies
$\int_{\mathbb{R}^d} e^{-2\pi i \langle t, \xi \rangle} h(\xi)\,\mathrm{d}\mu(\xi) = 0$ for all
$t \in \mathbb{R}^d$, then $h = 0$ $\mu$-almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_expChar_mul_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : Integrable h μ) (hint0 : ∀ t, ∫ ξ, expChar t ξ * h ξ ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hint_star (t : EuclideanSpace ℝ (Fin d)) : ∫ ξ, expChar t ξ * star (h ξ) ∂μ = 0 := by
    have hint_e : Integrable (fun ξ ↦ expChar (-t) ξ * h ξ) μ :=
      hh.bdd_mul (continuous_expChar (-t)).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ (norm_expChar (ξ := -t) (x := ξ)).le)
    have hconj : star (∫ ξ, expChar (-t) ξ * h ξ ∂μ) = ∫ ξ, expChar t ξ * star (h ξ) ∂μ := by
      change Complex.conjCLE.toContinuousLinearMap (∫ ξ, expChar (-t) ξ * h ξ ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint_e]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      change star (expChar (-t) ξ * h ξ) = expChar t ξ * star (h ξ)
      rw [star_mul, expChar_neg_left, star_star, mul_comm]
    rw [← hconj, hint0 (-t), star_zero]
  have hreal_aux (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : Integrable u μ)
      (hu0 : ∀ t, ∫ ξ, expChar t ξ * (u ξ : ℂ) ∂μ = 0) : u =ᵐ[μ] 0 := by
    let u₀ := hu.aestronglyMeasurable.mk u
    have hu_ae : u =ᵐ[μ] u₀ := hu.aestronglyMeasurable.ae_eq_mk
    have hu₀_meas : Measurable u₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu₀_int : Integrable u₀ μ := hu.congr hu_ae
    let up : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ max (u₀ ξ) 0
    let um : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ max (-u₀ ξ) 0
    have hup_meas : Measurable up := hu₀_meas.max measurable_const
    have hum_meas : Measurable um := hu₀_meas.neg.max measurable_const
    have hup_int : Integrable up μ := hu₀_int.norm.mono' hup_meas.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
    have hum_int : Integrable um μ := hu₀_int.norm.mono' hum_meas.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _))
    let ν₁ := μ.withDensity (fun ξ ↦ ENNReal.ofReal (up ξ))
    let ν₂ := μ.withDensity (fun ξ ↦ ENNReal.ofReal (um ξ))
    have hν₁_fin : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity_ofReal hup_int.2
    have hν₂_fin : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_ofReal hum_int.2
    have hfour_eq : fourierMeasure ν₁ = fourierMeasure ν₂ := funext fun t ↦ by
      rw [fourierMeasure_def, fourierMeasure_def,
        integral_withDensity_eq_integral_toReal_smul hup_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hum_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have h1_int : Integrable (fun ξ ↦ (ENNReal.ofReal (up ξ)).toReal • expChar t ξ) μ :=
        (hup_int.ofReal).bdd_mul (continuous_expChar t).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ (norm_expChar (ξ := t) (x := ξ)).le) |>.congr
          (Eventually.of_forall fun ξ ↦ by
            dsimp only
            rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]; rfl)
      have h2_int : Integrable (fun ξ ↦ (ENNReal.ofReal (um ξ)).toReal • expChar t ξ) μ :=
        (hum_int.ofReal).bdd_mul (continuous_expChar t).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ (norm_expChar (ξ := t) (x := ξ)).le) |>.congr
          (Eventually.of_forall fun ξ ↦ by
            dsimp only
            rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]; rfl)
      rw [← sub_eq_zero, ← integral_sub h1_int h2_int]
      trans ∫ ξ, expChar t ξ * (u ξ : ℂ) ∂μ
      · refine integral_congr_ae ?_
        filter_upwards [hu_ae] with ξ hξ
        rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _),
          Complex.real_smul, Complex.real_smul, hξ]
        by_cases hsign : 0 ≤ u₀ ξ
        · rw [max_eq_left hsign, max_eq_right (neg_nonpos.mpr hsign)]; push_cast; ring
        · push Not at hsign
          rw [max_eq_right hsign.le, max_eq_left (neg_nonneg.mpr hsign.le)]; push_cast; ring
      · exact hu0 t
    have hν_eq : ν₁ = ν₂ := Measure.ext_of_fourierMeasure hfour_eq
    have hS1 : μ {ξ | 0 < u₀ ξ} = 0 := by
      have hν₂S : ν₂ {ξ | 0 < u₀ ξ} = 0 := by
        rw [withDensity_apply _ (measurableSet_lt measurable_const hu₀_meas),
          lintegral_eq_zero_iff hum_meas.ennreal_ofReal]
        filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hu₀_meas)] with ξ hξ
        simp [um, max_eq_right (neg_nonpos.mpr hξ.le)]
      rw [← hν_eq, withDensity_apply_eq_zero hup_meas.ennreal_ofReal] at hν₂S
      exact measure_mono_null (fun ξ (hξ : 0 < u₀ ξ) ↦
        Set.mem_inter (ENNReal.ofReal_pos.mpr (lt_max_of_lt_left hξ)).ne' hξ) hν₂S
    have hS2 : μ {ξ | u₀ ξ < 0} = 0 := by
      have hν₁S : ν₁ {ξ | u₀ ξ < 0} = 0 := by
        rw [withDensity_apply _ (measurableSet_lt hu₀_meas measurable_const),
          lintegral_eq_zero_iff hup_meas.ennreal_ofReal]
        filter_upwards [ae_restrict_mem (measurableSet_lt hu₀_meas measurable_const)] with ξ hξ
        simp [up, max_eq_right hξ.le]
      rw [hν_eq, withDensity_apply_eq_zero hum_meas.ennreal_ofReal] at hν₁S
      exact measure_mono_null (fun ξ (hξ : u₀ ξ < 0) ↦
        Set.mem_inter (ENNReal.ofReal_pos.mpr (lt_max_of_lt_left (neg_pos.mpr hξ))).ne' hξ) hν₁S
    refine hu_ae.trans (by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun ξ hξ ↦ ?_) (measure_union_null hS1 hS2)
      rcases lt_trichotomy (u₀ ξ) 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd heq hξ
      · exact Or.inl hgt)
  have hint1 (t : EuclideanSpace ℝ (Fin d)) : Integrable (fun ξ ↦ expChar t ξ * h ξ) μ :=
    hh.bdd_mul (continuous_expChar t).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ (norm_expChar (ξ := t) (x := ξ)).le)
  have hint2 (t : EuclideanSpace ℝ (Fin d)) : Integrable (fun ξ ↦ expChar t ξ * star (h ξ)) μ :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hh).bdd_mul
      (continuous_expChar t).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ (norm_expChar (ξ := t) (x := ξ)).le)
  have hre : (fun ξ ↦ (h ξ).re) =ᵐ[μ] 0 := hreal_aux _ hh.re fun t ↦ by
    have hadd : (fun ξ ↦ expChar t ξ * ((h ξ).re : ℂ)) =
        fun ξ ↦ (2 : ℂ)⁻¹ * (expChar t ξ * h ξ + expChar t ξ * star (h ξ)) := funext fun ξ ↦ by
      have hre2 : 2 * ((h ξ).re : ℂ) = h ξ + star (h ξ) := by
        rw [Complex.star_def, Complex.add_conj]; push_cast; ring
      calc expChar t ξ * ((h ξ).re : ℂ)
          = (2 : ℂ)⁻¹ * (expChar t ξ * (2 * ((h ξ).re : ℂ))) := by ring
        _ = (2 : ℂ)⁻¹ * (expChar t ξ * (h ξ + star (h ξ))) := by rw [hre2]
        _ = (2 : ℂ)⁻¹ * (expChar t ξ * h ξ + expChar t ξ * star (h ξ)) := by ring
    rw [hadd, integral_const_mul, integral_add (hint1 t) (hint2 t), hint0 t, hint_star t,
      add_zero, mul_zero]
  have him : (fun ξ ↦ (h ξ).im) =ᵐ[μ] 0 := hreal_aux _ hh.im fun t ↦ by
    have hsub : (fun ξ ↦ expChar t ξ * ((h ξ).im : ℂ)) =
        fun ξ ↦ (2 * Complex.I)⁻¹ * (expChar t ξ * h ξ - expChar t ξ * star (h ξ)) :=
        funext fun ξ ↦ by
      have him2 : 2 * ((h ξ).im : ℂ) * Complex.I = h ξ - star (h ξ) := by
        rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
      calc expChar t ξ * ((h ξ).im : ℂ)
          = (2 * Complex.I)⁻¹ * (expChar t ξ * (2 * ((h ξ).im : ℂ) * Complex.I)) := by
            field_simp [Complex.I_ne_zero]
        _ = (2 * Complex.I)⁻¹ * (expChar t ξ * (h ξ - star (h ξ))) := by rw [him2]
        _ = (2 * Complex.I)⁻¹ * (expChar t ξ * h ξ - expChar t ξ * star (h ξ)) := by ring
    rw [hsub, integral_const_mul, integral_sub (hint1 t) (hint2 t), hint0 t, hint_star t,
      sub_zero, mul_zero]
  filter_upwards [hre, him] with ξ hr hi; exact Complex.ext hr hi

private def clampNorm (M : ℝ) (z : ℂ) : ℂ := ((M / max M ‖z‖ : ℝ) : ℂ) * z

private lemma continuous_clampNorm {M : ℝ} (hM : 0 < M) : Continuous (clampNorm M) :=
  (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
    fun z ↦ (hM.trans_le (le_max_left M ‖z‖)).ne')).mul continuous_id

private lemma norm_clampNorm_le {M : ℝ} (hM : 0 < M) (z : ℂ) : ‖clampNorm M z‖ ≤ M := by
  have hmax : 0 < max M ‖z‖ := hM.trans_le (le_max_left _ _)
  rw [clampNorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_of_le_one_right hM.le ((div_le_one hmax).mpr (le_max_right _ _))

private lemma norm_clampNorm_le_norm {M : ℝ} (hM : 0 < M) (z : ℂ) : ‖clampNorm M z‖ ≤ ‖z‖ := by
  have hmax : 0 < max M ‖z‖ := hM.trans_le (le_max_left _ _)
  rw [clampNorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmax).mpr (le_max_left _ _))

private lemma norm_clampNorm_sub_le {M : ℝ} (hM : 0 < M) {z w : ℂ} (hw : ‖w‖ ≤ M) :
    ‖clampNorm M z - w‖ ≤ 2 * ‖z - w‖ := by
  have hdiff : ‖clampNorm M z - z‖ ≤ ‖z - w‖ := by
    by_cases hz : ‖z‖ ≤ M
    · have hcl : clampNorm M z = z := by
        rw [clampNorm, max_eq_left hz, div_self hM.ne', Complex.ofReal_one, one_mul]
      rw [hcl, sub_self, norm_zero]; exact norm_nonneg _
    · push Not at hz
      have hcl : clampNorm M z - z = (((M / ‖z‖ - 1 : ℝ) : ℂ)) * z := by
        rw [clampNorm, max_eq_right hz.le]; push_cast; ring
      rw [hcl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((div_le_one (hM.trans hz)).mpr hz.le)),
        neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ (hM.trans hz).ne']
      exact (by linarith : ‖z‖ - M ≤ ‖z‖ - ‖w‖).trans (norm_sub_norm_le z w)
  calc ‖clampNorm M z - w‖ = ‖(clampNorm M z - z) + (z - w)‖ := by congr 1; ring
    _ ≤ ‖clampNorm M z - z‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add hdiff le_rfl
    _ = 2 * ‖z - w‖ := by ring

/-- **Simultaneous $L^1 \cap L^2$ compactly supported continuous approximation**: for any open
subset $\Omega \subseteq \mathbb{R}^d$ and any $f \in L^1(\Omega) \cap L^2(\Omega)$, there exists a
sequence $\varphi_n \in C_c(\Omega)$ with $\mathrm{supp}(\varphi_n) \subseteq \Omega$ such
that $\varphi_n \to \mathbf{1}_\Omega f$ simultaneously in $L^1(\mathbb{R}^d)$ and
$L^2(\mathbb{R}^d)$. -/
theorem exists_cc_approx_l1_l2 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf₁ : IntegrableOn f Ω volume)
    (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ n, Continuous (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω ∧
        IntegrableOn (φ n) Ω volume ∧ MemLp (φ n) 2 (volume.restrict Ω)) ∧
      Tendsto (fun n ↦ ∫ x, ‖φ n x - Ω.indicator f x‖ ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖φ n x - Ω.indicator f x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator f
  have hf₀_int : Integrable f₀ volume := (integrable_indicator_iff hopen.measurableSet).mpr hf₁
  have hf₀_mem : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hopen.measurableSet.nullMeasurableSet).mpr hf₂
  obtain ⟨ζ, _, hζ_prop, hζ_nn, hζ_le1, _, _, hζ_lim⟩ := hopen.exists_contDiff_decomposition_cutoff
  let η : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ ∑ j ∈ Finset.range n, ζ j x
  have hη_cont (n : ℕ) : Continuous (η n) := by
    induction n with
    | zero =>
      simpa [η] using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)))
    | succ k ih =>
      rw [show η (k + 1) = fun x ↦ η k x + ζ k x from
        funext fun x ↦ by simp [η, Finset.sum_range_succ]]
      exact ih.add (hζ_prop k).1.continuous
  have hη_comp (n : ℕ) : HasCompactSupport (η n) := by
    induction n with
    | zero =>
      rw [show η 0 = 0 from funext fun _ ↦ by simp [η]]
      exact HasCompactSupport.zero
    | succ k ih =>
      rw [show η (k + 1) = η k + ζ k from funext fun x ↦ by simp [η, Finset.sum_range_succ]]
      exact ih.add (hζ_prop k).2.1
  have hη_supp (n : ℕ) : tsupport (η n) ⊆ Ω := by
    induction n with
    | zero => simp [η]
    | succ k ih =>
      rw [show η (k + 1) = η k + ζ k from funext fun x ↦ by simp [η, Finset.sum_range_succ]]
      exact (tsupport_add _ _).trans (union_subset ih (hζ_prop k).2.2)
  have hη_nn (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ η n x :=
    Finset.sum_nonneg fun j _ ↦ hζ_nn j x
  let b : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n x ↦
    (η n x : ℂ) * clampNorm ((n : ℝ) + 1) (f₀ x)
  have hb_meas (n : ℕ) : AEStronglyMeasurable (b n) volume :=
    (Complex.ofRealCLM.continuous.comp (hη_cont n)).aestronglyMeasurable.mul
      ((continuous_clampNorm (by positivity)).comp_aestronglyMeasurable
        hf₀_int.aestronglyMeasurable)
  have hb_bd (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖b n x‖ ≤ ‖f₀ x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nn n x)]
    calc η n x * ‖clampNorm ((n : ℝ) + 1) (f₀ x)‖
        ≤ 1 * ‖clampNorm ((n : ℝ) + 1) (f₀ x)‖ := mul_le_mul_of_nonneg_right (hζ_le1 n x)
          (norm_nonneg _)
      _ = ‖clampNorm ((n : ℝ) + 1) (f₀ x)‖ := one_mul _
      _ ≤ ‖f₀ x‖ := norm_clampNorm_le_norm (by positivity) _
  have hb_int (n : ℕ) : Integrable (b n) volume :=
    hf₀_int.norm.mono' (hb_meas n) (Eventually.of_forall (hb_bd n))
  have hb_lim (x : EuclideanSpace ℝ (Fin d)) : Tendsto (fun n ↦ b n x) atTop (𝓝 (f₀ x)) := by
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨m, hm⟩ := hζ_lim x hxΩ
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖f x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max m N₀)] with n hn
      have hfx : ‖f x‖ ≤ (n : ℝ) + 1 :=
        hN₀.le.trans ((Nat.cast_le.mpr ((le_max_right m N₀).trans hn)).trans (by linarith))
      have hcl : clampNorm ((n : ℝ) + 1) (f₀ x) = f₀ x := by
        dsimp only [clampNorm, f₀]
        rw [indicator_of_mem hxΩ, max_eq_left hfx, div_self (by positivity), Complex.ofReal_one,
          one_mul]
      dsimp only [b, η]
      rw [hm.self_of_nhds.2 n ((le_max_left m N₀).trans hn), Complex.ofReal_one, one_mul, hcl]
    · have h0 : f₀ x = 0 := indicator_of_notMem hxΩ f
      have hb0 (n : ℕ) : b n x = 0 := by
        simp [b, image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hη_supp n hc)]
      simp_rw [hb0, h0]; exact tendsto_const_nhds
  have hb_l1 : Tendsto (fun n ↦ ∫ x, ‖b n x - f₀ x‖ ∂volume) atTop (𝓝 0) := by
    rw [show (0 : ℝ) =
      ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂volume from (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * ‖f₀ x‖)
      (fun n ↦ ((hb_meas n).sub hf₀_int.aestronglyMeasurable).norm) (hf₀_int.norm.const_mul 2)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (b n x) (f₀ x), hb_bd n x])
      (Eventually.of_forall fun x ↦ by
        simpa using ((hb_lim x).sub (tendsto_const_nhds (x := f₀ x))).norm)
  have hb_l2 : Tendsto (fun n ↦ ∫ x, ‖b n x - f₀ x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    rw [show (0 : ℝ) =
      ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂volume from (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * ‖f₀ x‖ ^ 2)
      (fun n ↦ (((hb_meas n).sub hf₀_int.aestronglyMeasurable).norm).pow 2)
      ((hf₀_mem.integrable_norm_pow two_ne_zero).const_mul 4)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖b n x - f₀ x‖ ≤ 2 * ‖f₀ x‖ := by
          linarith [norm_sub_le (b n x) (f₀ x), hb_bd n x]
        calc ‖b n x - f₀ x‖ ^ 2 ≤ (2 * ‖f₀ x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = 4 * ‖f₀ x‖ ^ 2 := by ring)
      (Eventually.of_forall fun x ↦ by
        simpa using (((hb_lim x).sub (tendsto_const_nhds (x := f₀ x))).norm).pow 2)
  have hstep (n : ℕ) : ∃ φn : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous φn ∧ HasCompactSupport φn ∧ tsupport φn ⊆ Ω ∧
      IntegrableOn φn Ω volume ∧ MemLp φn 2 (volume.restrict Ω) ∧
      (∫ x, ‖φn x - b n x‖ ∂volume) ≤ 1 / ((n : ℝ) + 1) ∧
      (∫ x, ‖φn x - b n x‖ ^ 2 ∂volume) ≤ 1 / ((n : ℝ) + 1) := by
    let M : ℝ := (n : ℝ) + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := 1 / (4 * M * ((n : ℝ) + 1))
    obtain ⟨h, _, hh_int_le, hh_cont, hh_int⟩ :=
      (hb_int n).exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε)
    obtain ⟨ψ, hψ_diff, hψ_range, hψ_one, hψ_comp, hψ_supp⟩ :=
      (hη_comp n).isCompact.exists_contDiff_cutoff hopen (hη_supp n)
    let φn : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (ψ x : ℂ) * clampNorm M (h x)
    have hφn_cont : Continuous φn := (Complex.ofRealCLM.continuous.comp hψ_diff.continuous).mul
      ((continuous_clampNorm hM).comp hh_cont)
    have hφn_supp : tsupport φn ⊆ Ω :=
      (tsupport_mul_subset_left.trans (tsupport_comp_subset Complex.ofReal_zero ψ)).trans hψ_supp
    have hφn_comp : HasCompactSupport φn := hψ_comp.isCompact.of_isClosed_subset
      (isClosed_tsupport _)
        (tsupport_mul_subset_left.trans (tsupport_comp_subset Complex.ofReal_zero ψ))
    have hψ_mem (x : EuclideanSpace ℝ (Fin d)) : ψ x ∈ Icc (0 : ℝ) 1 := hψ_range (mem_range_self x)
    have hbn_le (x : EuclideanSpace ℝ (Fin d)) : ‖b n x‖ ≤ M := by
      dsimp only [b]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nn n x)]
      calc η n x * ‖clampNorm M (f₀ x)‖
          ≤ 1 * ‖clampNorm M (f₀ x)‖ := mul_le_mul_of_nonneg_right (hζ_le1 n x) (norm_nonneg _)
        _ = ‖clampNorm M (f₀ x)‖ := one_mul _
        _ ≤ M := norm_clampNorm_le hM _
    have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖φn x - b n x‖ ≤ 2 * ‖h x - b n x‖ := by
      by_cases hxK : x ∈ tsupport (η n)
      · have hφeq : φn x = clampNorm M (h x) := by
          simp [φn, show ψ x = 1 from interior_subset (hψ_one hxK)]
        rw [hφeq]; exact norm_clampNorm_sub_le hM (hbn_le x)
      · have hbx : b n x = 0 := by simp [b, image_eq_zero_of_notMem_tsupport hxK]
        rw [hbx, sub_zero, sub_zero]; dsimp only [φn]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_mem x).1]
        have hcl0 : ‖clampNorm M (h x)‖ ≤ 2 * ‖h x‖ := by
          simpa using norm_clampNorm_sub_le (w := (0 : ℂ)) hM (by simpa using hM.le)
        exact (mul_le_of_le_one_left (norm_nonneg _) (hψ_mem x).2).trans hcl0
    have hpt_bd (x : EuclideanSpace ℝ (Fin d)) : ‖φn x - b n x‖ ≤ 2 * M := by
      have hφ_le : ‖φn x‖ ≤ M := by
        dsimp only [φn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_mem x).1]
        calc ψ x * ‖clampNorm M (h x)‖
            ≤ 1 * ‖clampNorm M (h x)‖ := mul_le_mul_of_nonneg_right (hψ_mem x).2 (norm_nonneg _)
          _ = ‖clampNorm M (h x)‖ := one_mul _
          _ ≤ M := norm_clampNorm_le hM _
      linarith [norm_sub_le (φn x) (b n x), hbn_le x]
    have hint_diff : Integrable (fun x ↦ ‖φn x - b n x‖) volume :=
      ((hφn_cont.integrable_of_hasCompactSupport hφn_comp).sub (hb_int n)).norm
    have hl1_step : (∫ x, ‖φn x - b n x‖ ∂volume) ≤ 2 * ε := calc
      ∫ x, ‖φn x - b n x‖ ∂volume
          ≤ ∫ x, 2 * ‖h x - b n x‖ ∂volume :=
            integral_mono hint_diff ((hh_int.sub (hb_int n)).norm.const_mul 2) hpt
      _ = 2 * ∫ x, ‖b n x - h x‖ ∂volume := by rw [integral_const_mul]; simp_rw [norm_sub_rev]
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hh_int_le (by positivity)
    have hl1 : (∫ x, ‖φn x - b n x‖ ∂volume) ≤ 1 / ((n : ℝ) + 1) := hl1_step.trans <| by
      dsimp only [ε, M]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 2 * (1 / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 1)))
          = 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)) := by field_simp; ring
        _ ≤ 1 / (1 * ((n : ℝ) + 1)) := by gcongr; nlinarith
        _ = 1 / ((n : ℝ) + 1) := by ring
    have hint_sq : Integrable (fun x ↦ ‖φn x - b n x‖ ^ 2) volume :=
      (hint_diff.const_mul (2 * M)).mono' (hint_diff.aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right (hpt_bd x) (norm_nonneg _))
    have hl2 : (∫ x, ‖φn x - b n x‖ ^ 2 ∂volume) ≤ 1 / ((n : ℝ) + 1) := calc
      ∫ x, ‖φn x - b n x‖ ^ 2 ∂volume
          ≤ ∫ x, (2 * M) * ‖φn x - b n x‖ ∂volume :=
            integral_mono hint_sq (hint_diff.const_mul (2 * M)) fun x ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hpt_bd x) (norm_nonneg _)
      _ = (2 * M) * ∫ x, ‖φn x - b n x‖ ∂volume := integral_const_mul _ _
      _ ≤ (2 * M) * (2 * ε) := mul_le_mul_of_nonneg_left hl1_step (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by dsimp only [ε, M]; field_simp; norm_num
    exact ⟨φn, hφn_cont, hφn_comp, hφn_supp,
      (hφn_cont.integrable_of_hasCompactSupport hφn_comp).integrableOn,
      (hφn_cont.memLp_of_hasCompactSupport hφn_comp).mono_measure Measure.restrict_le_self,
      hl1, hl2⟩
  choose φ hφ_cont hφ_comp hφ_supp hφ_int hφ_mem hφ_l1 hφ_l2 using hstep
  refine ⟨φ, fun n ↦ ⟨hφ_cont n, hφ_comp n, hφ_supp n, hφ_int n, hφ_mem n⟩, ?_, ?_⟩
  · refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hb_l1)
    have hint1 : Integrable (fun x ↦ ‖φ n x - b n x‖) volume :=
      ((hφ_cont n).integrable_of_hasCompactSupport (hφ_comp n) |>.sub (hb_int n)).norm
    have hint2 : Integrable (fun x ↦ ‖b n x - f₀ x‖) volume := ((hb_int n).sub hf₀_int).norm
    have hint3 : Integrable (fun x ↦ ‖φ n x - f₀ x‖) volume :=
      (((hφ_cont n).integrable_of_hasCompactSupport (hφ_comp n)).sub hf₀_int).norm
    calc ∫ x, ‖φ n x - f₀ x‖ ∂volume
        ≤ ∫ x, (‖φ n x - b n x‖ + ‖b n x - f₀ x‖) ∂volume :=
          integral_mono hint3 (hint1.add hint2) fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (∫ x, ‖φ n x - b n x‖ ∂volume) + (∫ x, ‖b n x - f₀ x‖ ∂volume) :=
          integral_add hint1 hint2
      _ ≤ 1 / ((n : ℝ) + 1) + ∫ x, ‖b n x - f₀ x‖ ∂volume := add_le_add (hφ_l1 n) le_rfl
  · refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).add (hb_l2.const_mul 2))
    have hφ_mem_v : MemLp (φ n) 2 volume := (hφ_cont n).memLp_of_hasCompactSupport (hφ_comp n)
    have hb_mem_v : MemLp (b n) 2 volume :=
      hf₀_mem.mono (hb_meas n) (Eventually.of_forall (hb_bd n))
    have hint1 : Integrable (fun x ↦ 2 * ‖φ n x - b n x‖ ^ 2) volume :=
      ((hφ_mem_v.sub hb_mem_v).integrable_norm_pow two_ne_zero).const_mul 2
    have hint2 : Integrable (fun x ↦ 2 * ‖b n x - f₀ x‖ ^ 2) volume :=
      ((hb_mem_v.sub hf₀_mem).integrable_norm_pow two_ne_zero).const_mul 2
    calc ∫ x, ‖φ n x - f₀ x‖ ^ 2 ∂volume
        ≤ ∫ x, (2 * ‖φ n x - b n x‖ ^ 2 + 2 * ‖b n x - f₀ x‖ ^ 2) ∂volume :=
          integral_mono ((hφ_mem_v.sub hf₀_mem).integrable_norm_pow two_ne_zero) (hint1.add hint2)
            fun x ↦ by
              have h2 := norm_sub_le_norm_sub_add_norm_sub (φ n x) (b n x) (f₀ x)
              nlinarith [sq_nonneg (‖φ n x - b n x‖ - ‖b n x - f₀ x‖),
                pow_le_pow_left₀ (norm_nonneg _) h2 2]
      _ = 2 * (∫ x, ‖φ n x - b n x‖ ^ 2 ∂volume) + 2 * (∫ x, ‖b n x - f₀ x‖ ^ 2 ∂volume) := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) + 2 * ∫ x, ‖b n x - f₀ x‖ ^ 2 ∂volume :=
          add_le_add (mul_le_mul_of_nonneg_left (hφ_l2 n) (by positivity)) le_rfl

end FourierUniquenessAndApproximation

end MeasureTheory
