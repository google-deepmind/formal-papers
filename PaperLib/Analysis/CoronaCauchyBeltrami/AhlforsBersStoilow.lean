module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersHomeo
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Local Stoïlow Factorization for Analytic Quasiconformal Beltrami Solutions

This module establishes the weak-derivative characterization of `IsACLOn` maps in `W^{1,2}_{loc}`
and proves the local Stoïlow factorization theorem: any continuous `IsACLOn` map `f` with
`‖Df‖ ∈ L^2_loc(Ω)` satisfying `∂_{\bar z} f = ν ∂_z f` a.e. on an open set `Ω ⊆ ℂ` for a
compactly supported `k`-Beltrami coefficient `ν` factors holomorphically through the principal
Beltrami homeomorphism `F^ν`, i.e. `f ∘ (F^ν)⁻¹` is holomorphic on `F^ν '' Ω`.

## Main declarations

- `Complex.AhlforsBers.det_wirtingerCLM`: real Jacobian determinant `det (wirtingerCLM a b) =
  ‖a‖^2 - ‖b‖^2`.
- `Complex.AhlforsBers.hasWeakFDerivOn_of_acl`: every continuous `IsACLOn` map in `W^{1,2}_loc`
  that is a.e. `ℝ`-differentiable on an open set `Ω` has `fderiv ℝ f` as its weak Fréchet
  derivative on `Ω`.
- `Complex.AhlforsBers.stoilow_local_differentiableOn_comp_symm`: local Stoïlow factorization
  `DifferentiableOn ℂ (f ∘ (F^ν)⁻¹) (F^ν '' Ω)`.
-/

public section

namespace Complex.AhlforsBers

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap TopologicalSpace
open scoped ENNReal NNReal Real ComplexConjugate Convolution ContDiff Distributions

/-! ### Section 1: Determinant of `wirtingerCLM` and `L^2` pairing helper -/

/-- The real Jacobian determinant of `wirtingerCLM a b : ℂ →L[ℝ] ℂ` is `‖a‖ ^ 2 - ‖b‖ ^ 2`. -/
theorem det_wirtingerCLM (a b : ℂ) :
    LinearMap.det (wirtingerCLM a b : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    wirtingerCLM_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Cauchy–Schwarz bound for Bochner integrals of products of `L^2` complex functions. -/
private theorem norm_integral_mul_le_eLpNorm_two {μ : Measure ℂ} {g u : ℂ → ℂ}
    (hg : MemLp g 2 μ) (hu : MemLp u 2 μ) :
    ‖∫ z, g z * u z ∂μ‖ ≤ (eLpNorm g 2 μ).toReal * (eLpNorm u 2 μ).toReal := by
  have h1 : eLpNorm (fun z ↦ g z * u z) 1 μ ≤ eLpNorm g 2 μ * eLpNorm u 2 μ := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := 2) (q := 2) (r := 1)
      (fun x y : ℂ ↦ x * y) 1 continuous_mul hg.aestronglyMeasurable hu.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by simp)
    simpa only [ENNReal.coe_one, one_mul] using h
  have h1_lt : eLpNorm (fun z ↦ g z * u z) 1 μ < (⊤ : ℝ≥0∞) :=
    h1.trans_lt (ENNReal.mul_lt_top hg.eLpNorm_lt_top hu.eLpNorm_lt_top)
  have hint : Integrable (fun z ↦ g z * u z) μ := hg.integrable_mul hu
  have hnorm_eq : ∫ z, ‖g z * u z‖ ∂μ = (eLpNorm (fun z ↦ g z * u z) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ‖∫ z, g z * u z ∂μ‖ ≤ ∫ z, ‖g z * u z‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun z ↦ g z * u z) 1 μ).toReal := hnorm_eq
    _ ≤ (eLpNorm g 2 μ * eLpNorm u 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hu.eLpNorm_lt_top.ne) h1
    _ = (eLpNorm g 2 μ).toReal * (eLpNorm u 2 μ).toReal := ENNReal.toReal_mul

/-- Convergence of `∫ z in s, g z * un n z` when `g ∈ L^2(s)` and `un → u` in `L^2(s)`. -/
private theorem tendsto_setIntegral_mul_of_tendsto_eLpNorm_two {s : Set ℂ} {g : ℂ → ℂ}
    {un : ℕ → ℂ → ℂ} {u : ℂ → ℂ}
    (hg : MemLp g 2 (volume.restrict s))
    (hun : ∀ n, MemLp (un n) 2 (volume.restrict s)) (hu : MemLp u 2 (volume.restrict s))
    (hlim : Tendsto (fun n ↦ eLpNorm (un n - u) 2 (volume.restrict s)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in s, g z * un n z) atTop (𝓝 (∫ z in s, g z * u z)) := by
  have hreal : Tendsto (fun n ↦ (eLpNorm g 2 (volume.restrict s)).toReal *
      (eLpNorm (un n - u) 2 (volume.restrict s)).toReal) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (eLpNorm (un n - u) 2 (volume.restrict s)).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa using tendsto_const_nhds.mul ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hreal.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm]
  have hint_n : Integrable (fun z ↦ g z * un n z) (volume.restrict s) :=
    hg.integrable_mul (hun n)
  have hint_u : Integrable (fun z ↦ g z * u z) (volume.restrict s) := hg.integrable_mul hu
  have hsub : (∫ z in s, g z * un n z) - ∫ z in s, g z * u z =
      ∫ z in s, g z * (un n - u) z := by
    rw [← integral_sub hint_n hint_u]
    congr 1 with z
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  exact (norm_integral_mul_le_eLpNorm_two hg ((hun n).sub hu)).trans_lt hn

/-! ### Section 2: `IsACLOn` + `W^{1,2}_loc` implies weak Fréchet differentiability -/

/-- Every continuous `IsACLOn` function on an open set `Ω ⊆ ℂ` with `‖Df‖^2` locally integrable
and a.e. `ℝ`-differentiable on `Ω` has `fderiv ℝ f` as its weak Fréchet derivative on `Ω`. -/
theorem hasWeakFDerivOn_of_acl {Ω : Opens ℂ} {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f Ω) (hf_acl : IsACLOn Ω f)
    (hf_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume)
    (hf_ae : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) :
    TauCeti.HasWeakFDerivOn volume Ω f (fderiv ℝ f) := by
  have hD_loc : LocallyIntegrableOn (fderiv ℝ f) Ω volume := by
    refine ((locallyIntegrableOn_const (1 : ℝ)).add hf_loc).mono
      (measurable_fderiv ℝ f).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg zero_le_one (sq_nonneg _))]
    nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - 1)]
  rw [TauCeti.hasWeakFDerivOn_iff_locally]
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen z₀ hz₀
  let s : ℝ := r / 3
  have hs_pos : 0 < s := by positivity
  let a₁ : ℝ := z₀.re - s
  let b₁ : ℝ := z₀.re + s
  let a₂ : ℝ := z₀.im - s
  let b₂ : ℝ := z₀.im + s
  have hrect_sub : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω := by
    intro z hz
    apply hr_sub
    rw [mem_ball, dist_eq_norm]
    have hre : |z.re - z₀.re| ≤ s := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have him : |z.im - z₀.im| ≤ s := abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hnorm : ‖z - z₀‖ ≤ |z.re - z₀.re| + |z.im - z₀.im| := by
      have h1 : z - z₀ = ((z.re - z₀.re : ℝ) : ℂ) + ((z.im - z₀.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      calc ‖z - z₀‖ = ‖((z.re - z₀.re : ℝ) : ℂ) + ((z.im - z₀.im : ℝ) : ℂ) * I‖ := by rw [h1]
        _ ≤ ‖((z.re - z₀.re : ℝ) : ℂ)‖ + ‖((z.im - z₀.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |z.re - z₀.re| + |z.im - z₀.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [s] at hre him
    linarith
  let V : Opens ℂ :=
    ⟨{z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ z.im ∈ Ioo a₂ b₂},
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)⟩
  have hz₀V : z₀ ∈ V := ⟨⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩,
    ⟨by dsimp [a₂]; linarith, by dsimp [b₂]; linarith⟩⟩
  have hV_sub_rect : (V : Set ℂ) ⊆ closedComplexRect a₁ b₁ a₂ b₂ := fun z hz ↦
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hV_sub : (V : Set ℂ) ⊆ Ω := hV_sub_rect.trans hrect_sub
  refine ⟨V, hz₀V, ?_⟩
  have hf_locV : LocallyIntegrableOn f V volume :=
    (hf_cont.mono hV_sub).locallyIntegrableOn V.isOpen.measurableSet
  have hD_locV : LocallyIntegrableOn (fderiv ℝ f) V volume := hD_loc.mono_set hV_sub
  obtain ⟨h_horiz, h_vert⟩ := hf_acl a₁ b₁ a₂ b₂ (by dsimp [a₁, b₁]; linarith)
    (by dsimp [a₂, b₂]; linarith) hrect_sub
  -- Almost-everywhere differentiability in Cartesian coordinates on `Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`.
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hdiff_V : ∀ᵐ z : ℂ ∂volume.restrict (V : Set ℂ), DifferentiableAt ℝ f z :=
    ae_restrict_of_ae_restrict_of_subset hV_sub hf_ae
  have hpre_V : Complex.measurableEquivRealProd.symm ⁻¹' (V : Set ℂ) =
      Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ := by
    ext ⟨x, y⟩
    simp [V]
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂),
      DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have hmp' : MeasurePreserving Complex.measurableEquivRealProd.symm
        (volume.restrict (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) (volume.restrict (V : Set ℂ)) := by
      rw [← hpre_V]
      exact hmp.symm.restrict_preimage V.isOpen.measurableSet
    filter_upwards [hmp'.quasiMeasurePreserving.ae hdiff_V] with p hp
    have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      apply Complex.ext <;> simp
    rwa [hp_eq] at hp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hdiff_prod
  refine Complex.basisOneI.hasWeakFDerivOn_of_forall hf_locV fun i ↦ ?_
  fin_cases i
  · -- Horizontal direction `v = 1`.
    simp only [Complex.coe_basisOneI, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have hD1_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z 1) V volume := by
      refine hD_locV.mono
        ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable
          (measurable_fderiv ℝ f).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      simpa using (fderiv ℝ f z).le_opNorm (1 : ℂ)
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hf_locV, hD1_loc, ?_⟩
    intro φ
    have hIntL : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z) volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hf_locV φ 1
    have hIntR : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1) volume :=
      φ.integrable_smul hD1_loc
    have hIntL_p : Integrable (fun p : ℝ × ℝ ↦
        lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
          f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := (hmp.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hIntL
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
        apply Complex.ext <;> simp
      simp [hp_eq]
    have hIntR_p : Integrable (fun p : ℝ × ℝ ↦
        (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := (hmp.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hIntR
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
        apply Complex.ext <;> simp
      simp [hp_eq]
    have hL_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z =
        ∫ y : ℝ, ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
          f ((x : ℂ) + (y : ℂ) * I) := by
      rw [← hmp.symm.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z)]
      have heq : (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ)
            (Complex.measurableEquivRealProd.symm p) 1 •
            f (Complex.measurableEquivRealProd.symm p)) =
          fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
            f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
        ext p
        have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hp_eq]
      rw [heq, Measure.volume_eq_prod, integral_prod_symm _ hIntL_p]
    have hR_eq : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ f z 1 =
        ∫ y : ℝ, ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 := by
      rw [← hmp.symm.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1)]
      have heq : (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) (Complex.measurableEquivRealProd.symm p) •
            fderiv ℝ f (Complex.measurableEquivRealProd.symm p) 1) =
          fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
            fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 := by
        ext p
        have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hp_eq]
      rw [heq, Measure.volume_eq_prod, integral_prod_symm _ hIntR_p]
    rw [hL_eq, hR_eq, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_y : ∀ᵐ y : ℝ ∂volume.restrict (Ioo a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Ioo a₁ b₁),
          DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo a₂ b₂))
          (ν := volume.restrict (Ioo a₁ b₁))).quasiMeasurePreserving.ae hdiff_prod)
    have h_horiz_oo : ∀ᵐ y : ℝ ∂volume.restrict (Ioo a₂ b₂),
        AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_horiz
    rw [ae_restrict_iff' measurableSet_Ioo] at hdiff_y h_horiz_oo
    filter_upwards [hdiff_y, h_horiz_oo] with y hdy hac_y
    by_cases hy : y ∈ Ioo a₂ b₂
    · let K₁ : Set ℝ := Complex.re '' tsupport (φ : ℂ → ℝ)
      have hK₁_cpt : IsCompact K₁ := φ.hasCompactSupport.isCompact.image Complex.continuous_re
      have hK₁_sub : K₁ ⊆ Ioo a₁ b₁ := by
        rintro _ ⟨z, hz, rfl⟩
        exact (φ.tsupport_subset hz).1
      have hsupp_φy : support (fun x : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I)) ⊆ K₁ := fun x hx ↦
        ⟨(x : ℂ) + (y : ℂ) * I, subset_closure hx, by simp⟩
      let φy : 𝓓(⟨Ioo a₁ b₁, isOpen_Ioo⟩, ℝ) :=
        ⟨fun x : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I),
          φ.contDiff.comp (Complex.ofRealCLM.contDiff.add contDiff_const),
          HasCompactSupport.of_support_subset_isCompact hK₁_cpt hsupp_φy,
          (closure_minimal hsupp_φy hK₁_cpt.isClosed).trans hK₁_sub⟩
      have hw := (hac_y hy).hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul φy
      have hL_slice : ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
            f ((x : ℂ) + (y : ℂ) * I) =
          ∫ x : ℝ, lineDeriv ℝ (φy : ℝ → ℝ) x 1 • f ((x : ℂ) + (y : ℂ) * I) := by
        congr 1 with x
        have hγ : HasFDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) Complex.ofRealCLM x :=
          Complex.ofRealCLM.hasFDerivAt.add_const _
        have hφ_d : DifferentiableAt ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) :=
          φ.contDiff.differentiable (by simp) _
        have hcomp : HasFDerivAt (φy : ℝ → ℝ)
            ((fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)).comp Complex.ofRealCLM) x :=
          hφ_d.hasFDerivAt.comp x hγ
        rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hφ_d.lineDeriv_eq_fderiv, hcomp.fderiv]
        simp
      have hR_slice : ∫ x : ℝ, (φy : ℝ → ℝ) x • deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x =
          ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 := by
        refine integral_congr_ae ?_
        have hdy' := (ae_restrict_iff' measurableSet_Ioo).1 (hdy hy)
        filter_upwards [hdy'] with x hx
        by_cases hx_mem : x ∈ Ioo a₁ b₁
        · have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
          have hcd : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))
              (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1) x :=
            (hx hx_mem).hasFDerivAt.comp_hasDerivAt x hγ
          rw [hcd.deriv]
          rfl
        · have h0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 :=
            notMem_support.1 fun h ↦ hx_mem
              (by simpa using (φ.tsupport_subset (subset_closure h)).1)
          change (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • _ = _
          simp [h0]
      rw [hL_slice, hw, hR_slice]
    · have h0L : ∀ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 = 0 := fun x ↦
        TauCeti.lineDeriv_of_notMem_tsupport (x := (x : ℂ) + (y : ℂ) * I)
          (fun h ↦ hy (by simpa using (φ.tsupport_subset h).2)) 1
      have h0R : ∀ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun x ↦
        notMem_support.1 fun h ↦ hy (by simpa using (φ.tsupport_subset (subset_closure h)).2)
      simp [h0L, h0R]
  · -- Vertical direction `v = I`.
    simp only [Complex.coe_basisOneI, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hDI_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z I) V volume := by
      refine hD_locV.mono ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ f).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      simpa using (fderiv ℝ f z).le_opNorm I
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hf_locV, hDI_loc, ?_⟩
    intro φ
    have hIntL : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z) volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hf_locV φ I
    have hIntR : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I) volume :=
      φ.integrable_smul hDI_loc
    have hIntL_p : Integrable (fun p : ℝ × ℝ ↦
        lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
          f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := (hmp.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hIntL
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
        apply Complex.ext <;> simp
      simp [hp_eq]
    have hIntR_p : Integrable (fun p : ℝ × ℝ ↦
        (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) I) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := (hmp.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hIntR
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
        apply Complex.ext <;> simp
      simp [hp_eq]
    have hL_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • f z =
        ∫ x : ℝ, ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
          f ((x : ℂ) + (y : ℂ) * I) := by
      rw [← hmp.symm.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z)]
      have heq : (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ)
            (Complex.measurableEquivRealProd.symm p) I •
            f (Complex.measurableEquivRealProd.symm p)) =
          fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
            f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
        ext p
        have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hp_eq]
      rw [heq, Measure.volume_eq_prod, integral_prod _ hIntL_p]
    have hR_eq : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ f z I =
        ∫ x : ℝ, ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I := by
      rw [← hmp.symm.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I)]
      have heq : (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) (Complex.measurableEquivRealProd.symm p) •
            fderiv ℝ f (Complex.measurableEquivRealProd.symm p) I) =
          fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
            fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) I := by
        ext p
        have hp_eq : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hp_eq]
      rw [heq, Measure.volume_eq_prod, integral_prod _ hIntR_p]
    rw [hL_eq, hR_eq, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_x : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Ioo a₂ b₂),
          DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod hdiff_prod
    have h_vert_oo : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a₁ b₁),
        AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂ :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_vert
    rw [ae_restrict_iff' measurableSet_Ioo] at hdiff_x h_vert_oo
    filter_upwards [hdiff_x, h_vert_oo] with x hdx hac_x
    by_cases hx : x ∈ Ioo a₁ b₁
    · let K₂ : Set ℝ := Complex.im '' tsupport (φ : ℂ → ℝ)
      have hK₂_cpt : IsCompact K₂ := φ.hasCompactSupport.isCompact.image Complex.continuous_im
      have hK₂_sub : K₂ ⊆ Ioo a₂ b₂ := by
        rintro _ ⟨z, hz, rfl⟩
        exact (φ.tsupport_subset hz).2
      have hsupp_φx : support (fun y : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I)) ⊆ K₂ := fun y hy ↦
        ⟨(x : ℂ) + (y : ℂ) * I, subset_closure hy, by simp⟩
      let φx : 𝓓(⟨Ioo a₂ b₂, isOpen_Ioo⟩, ℝ) :=
        ⟨fun y : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I),
          φ.contDiff.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)),
          HasCompactSupport.of_support_subset_isCompact hK₂_cpt hsupp_φx,
          (closure_minimal hsupp_φx hK₂_cpt.isClosed).trans hK₂_sub⟩
      have hw := (hac_x hx).hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul φx
      have hL_slice : ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
            f ((x : ℂ) + (y : ℂ) * I) =
          ∫ y : ℝ, lineDeriv ℝ (φx : ℝ → ℝ) y 1 • f ((x : ℂ) + (y : ℂ) * I) := by
        congr 1 with y
        have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
            ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        have hφ_d : DifferentiableAt ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) :=
          φ.contDiff.differentiable (by simp) _
        have hcomp : HasDerivAt (φx : ℝ → ℝ)
            (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I) y :=
          hφ_d.hasFDerivAt.comp_hasDerivAt y hγ
        rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hφ_d.lineDeriv_eq_fderiv,
          fderiv_apply_one_eq_deriv, hcomp.deriv]
      have hR_slice : ∫ y : ℝ, (φx : ℝ → ℝ) y • deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y =
          ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I := by
        refine integral_congr_ae ?_
        have hdx' := (ae_restrict_iff' measurableSet_Ioo).1 (hdx hx)
        filter_upwards [hdx'] with y hy
        by_cases hy_mem : y ∈ Ioo a₂ b₂
        · have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
              ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
          have hcd : HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I))
              (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I) y :=
            (hy hy_mem).hasFDerivAt.comp_hasDerivAt y hγ
          rw [hcd.deriv]
          rfl
        · have h0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 :=
            notMem_support.1 fun h ↦ hy_mem
              (by simpa using (φ.tsupport_subset (subset_closure h)).2)
          change (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • _ = _
          simp [h0]
      rw [hL_slice, hw, hR_slice]
    · have h0L : ∀ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I = 0 := fun y ↦
        TauCeti.lineDeriv_of_notMem_tsupport (x := (x : ℂ) + (y : ℂ) * I)
          (fun h ↦ hx (by simpa using (φ.tsupport_subset h).1)) I
      have h0R : ∀ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun y ↦
        notMem_support.1 fun h ↦ hx (by simpa using (φ.tsupport_subset (subset_closure h)).1)
      simp [h0L, h0R]

/-! ### Section 3: Local Stoïlow factorization -/

/-- Uniform `L^2(B)` bound on `a_n = ∂ F_n = exp ∘ s_n` for smooth compactly supported
`k`-Beltrami coefficients supported in `closedBall 0 R₁`. -/
private theorem exists_eLpNorm_two_exp_deriv_bound {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} (hk : IsBeltramiCoeff k) {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    {B : Set ℂ} (_hB_meas : MeasurableSet B) (hB_fin : volume B < (⊤ : ℝ≥0∞)) :
    ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ {μ : ℂ → ℂ} {s : ℂ → ℂ} {e : ℂ ≃ₜ ℂ}
      (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R₁),
      (∀ z, e z = principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        hμ hsupp hcontr z) →
      Continuous s →
      (∀ z, HasFDerivAt e (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) z) →
      (eLpNorm (fun z ↦ Complex.exp (s z)) 2 (volume.restrict B)).toReal ≤ M_a := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  have h2le : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp2.le
  let Bop := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
  let C₀ : ℝ := (1 - k * ‖Bop‖)⁻¹
  let V : ℝ := (volume (closedBall (0 : ℂ) R₁) ^ (p : ℝ≥0∞)⁻¹.toReal).toReal
  let vB2 : ℝ := (volume B ^ (2 : ℝ≥0∞)⁻¹.toReal).toReal
  let vBdiff : ℝ := (volume B ^ ((2 : ℝ≥0∞)⁻¹.toReal - (p : ℝ≥0∞)⁻¹.toReal)).toReal
  let M_a : ℝ := vB2 + (‖Bop‖ * (C₀ * (k * V))) * vBdiff
  have hM_a_nn : 0 ≤ M_a := by
    have hC₀ : 0 ≤ C₀ := inv_nonneg.2 (sub_pos.2 hcontr).le
    have hk0 : 0 ≤ k := hk.nonneg
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    have hv1 : 0 ≤ vB2 := ENNReal.toReal_nonneg
    have hv2 : 0 ≤ vBdiff := ENNReal.toReal_nonneg
    positivity
  refine ⟨M_a, hM_a_nn, fun {μ s e} hμ hsupp he_eq hs_cont he_deriv ↦ ?_⟩
  let h := beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hh_mem : MemLp h (p : ℝ≥0∞) volume :=
    memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hh_supp : support h ⊆ closedBall 0 R₁ :=
    support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  -- Identify `exp (s z) = 1 + (Bop (toLp h)) z` a.e. using uniqueness of weak Fréchet derivatives.
  have hT_weak := hasWeakFDerivOn_cauchyTransform_of_memLp hp2 hR₁ hh_mem hh_supp
  have hid_weak : TauCeti.HasWeakFDerivOn volume ⊤ (fun z : ℂ ↦ z)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
    have h1 := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      (u := fun z : ℂ ↦ z)
      (by
        have hf : fderiv ℝ (fun z : ℂ ↦ z) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ :=
          funext fun _ ↦ fderiv_fun_id
        rw [hf]
        exact continuous_const.locallyIntegrable.locallyIntegrableOn _)
      (fun _ _ ↦ differentiableAt_id)
    exact h1.congr_ae_deriv (Eventually.of_forall fun _ ↦ fderiv_fun_id)
  have he_weak1 : TauCeti.HasWeakFDerivOn volume ⊤ e
      (fun z ↦ ContinuousLinearMap.id ℝ ℂ +
        wirtingerCLM ((Bop (hh_mem.toLp h) : ℂ → ℂ) z) (h z)) := by
    have hsum := hid_weak.add hT_weak
    refine hsum.congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact (he_eq z).symm
  have he_weak2 : TauCeti.HasWeakFDerivOn volume ⊤ e
      (fun z ↦ wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) := by
    have hf_eq : fderiv ℝ (e : ℂ → ℂ) =
        fun z ↦ wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z)) :=
      funext fun z ↦ (he_deriv z).fderiv
    have hD_meas : AEStronglyMeasurable
        (fun z ↦ wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) volume := by
      rw [← hf_eq]
      exact (measurable_fderiv ℝ (e : ℂ → ℂ)).aestronglyMeasurable
    have hD_loc : LocallyIntegrableOn (fderiv ℝ (e : ℂ → ℂ)) (⊤ : Opens ℂ) volume := by
      rw [hf_eq]
      refine (((Complex.continuous_exp.comp hs_cont).norm.const_mul
        (1 + k)).locallyIntegrable.locallyIntegrableOn _).mono hD_meas ?_
      filter_upwards [hμ.ae_norm_le] with z hz
      have hpos : 0 ≤ (1 + k) * ‖Complex.exp (s z)‖ := by
        have := hk.nonneg; positivity
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg hpos, ContinuousLinearMap.opNorm_le_iff hpos]
      intro v
      rw [wirtingerCLM_apply]
      calc ‖Complex.exp (s z) * v + μ z * Complex.exp (s z) * conj v‖
          ≤ ‖Complex.exp (s z) * v‖ + ‖μ z * Complex.exp (s z) * conj v‖ := norm_add_le _ _
        _ = ‖Complex.exp (s z)‖ * ‖v‖ + ‖μ z‖ * ‖Complex.exp (s z)‖ * ‖v‖ := by simp
        _ ≤ ‖Complex.exp (s z)‖ * ‖v‖ + k * ‖Complex.exp (s z)‖ * ‖v‖ := by gcongr
        _ = (1 + k) * ‖Complex.exp (s z)‖ * ‖v‖ := by ring
    have hcl := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      hD_loc (fun z _ ↦ (he_deriv z).differentiableAt)
    rwa [hf_eq] at hcl
  have hae : (fun z ↦ Complex.exp (s z)) =ᵐ[volume]
      fun z ↦ 1 + (Bop (hh_mem.toLp h) : ℂ → ℂ) z := by
    have hL := he_weak2.ae_eq he_weak1
    simp only [Opens.coe_top, Measure.restrict_univ] at hL
    filter_upwards [hL] with z hz
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ * (L 1 - I * L I)) hz
    simp only [add_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply,
      map_one, mul_one, Complex.conj_I, mul_neg] at h1
    ring_nf at h1
    rw [Complex.I_sq] at h1
    linear_combination h1
  -- Bound `eLpNorm (exp ∘ s) 2 (volume.restrict B)` via triangle inequality and Hölder.
  have h1_mem : MemLp (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict B) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_fin.ne)
  have hB_mem_p : MemLp (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) (volume.restrict B) :=
    (Lp.memLp _).restrict B
  have hB_le_2 : eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B) ≤
      eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) (volume.restrict B) *
        (volume.restrict B univ) ^ ((2 : ℝ≥0∞)⁻¹.toReal - (p : ℝ≥0∞)⁻¹.toReal) := by
    simpa [one_div, ENNReal.toReal_inv] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2le (Lp.aestronglyMeasurable _).restrict
  have hB_norm_le : (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) volume).toReal ≤
      ‖Bop‖ * (C₀ * (k * V)) := by
    have hlp := eLpNorm_beltramiDensity_le hp1 ENNReal.coe_ne_top hμ hsupp hcontr
      hk.nonneg hμ.ae_norm_le
    have hnorm : (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) volume).toReal =
        ‖Bop (hh_mem.toLp h)‖ := by
      rw [Lp.norm_def]
    rw [hnorm]
    calc ‖Bop (hh_mem.toLp h)‖ ≤ ‖Bop‖ * ‖hh_mem.toLp h‖ := Bop.le_opNorm _
      _ = ‖Bop‖ * (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
          rw [Lp.norm_toLp]
      _ ≤ ‖Bop‖ * (C₀ * (k * V)) := mul_le_mul_of_nonneg_left hlp (norm_nonneg _)
  have htri : eLpNorm (fun z ↦ Complex.exp (s z)) 2 (volume.restrict B) ≤
      eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict B) +
        eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B) := by
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
    exact eLpNorm_add_le (by norm_num)
  have h1_eq : (eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict B)).toReal = vB2 := by
    rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
      eNorm_one, one_mul]
    simp [vB2, one_div, ENNReal.toReal_inv]
  have hB2_lt : eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B) < (⊤ : ℝ≥0∞) := by
    refine hB_le_2.trans_lt (ENNReal.mul_lt_top hB_mem_p.eLpNorm_lt_top ?_)
    rw [Measure.restrict_apply_univ]
    have hsub_nn : 0 ≤ (2 : ℝ≥0∞)⁻¹.toReal - (p : ℝ≥0∞)⁻¹.toReal := by
      have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have h1 : ((p : ℝ≥0∞)⁻¹).toReal = (p : ℝ)⁻¹ := by
        rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
      rw [h1, h2]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp_gt2.le
      linarith
    exact ENNReal.rpow_lt_top_of_nonneg hsub_nn hB_fin.ne
  have hB2_real : (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B)).toReal ≤
      (‖Bop‖ * (C₀ * (k * V))) * vBdiff := by
    have hsub_nn : 0 ≤ (2 : ℝ≥0∞)⁻¹.toReal - (p : ℝ≥0∞)⁻¹.toReal := by
      have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have h1 : ((p : ℝ≥0∞)⁻¹).toReal = (p : ℝ)⁻¹ := by
        rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
      rw [h1, h2]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp_gt2.le]
    have hfin_rhs : eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) (volume.restrict B) *
        (volume.restrict B univ) ^ ((2 : ℝ≥0∞)⁻¹.toReal - (p : ℝ≥0∞)⁻¹.toReal) ≠ (⊤ : ℝ≥0∞) := by
      refine ENNReal.mul_ne_top hB_mem_p.eLpNorm_lt_top.ne ?_
      rw [Measure.restrict_apply_univ]
      exact (ENNReal.rpow_lt_top_of_nonneg hsub_nn hB_fin.ne).ne
    have hle1 := (ENNReal.toReal_mono hfin_rhs hB_le_2).trans_eq (by
      rw [ENNReal.toReal_mul, Measure.restrict_apply_univ])
    have hle2 : (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) (volume.restrict B)).toReal ≤
        (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) (p : ℝ≥0∞) volume).toReal :=
      ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact hle1.trans (mul_le_mul_of_nonneg_right (hle2.trans hB_norm_le) ENNReal.toReal_nonneg)
  calc (eLpNorm (fun z ↦ Complex.exp (s z)) 2 (volume.restrict B)).toReal
      ≤ (eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) 2 (volume.restrict B) +
          eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1_mem.eLpNorm_lt_top.ne, hB2_lt.ne⟩) htri
    _ = vB2 + (eLpNorm (Bop (hh_mem.toLp h) : ℂ → ℂ) 2 (volume.restrict B)).toReal := by
        rw [ENNReal.toReal_add h1_mem.eLpNorm_lt_top.ne hB2_lt.ne, h1_eq]
    _ ≤ vB2 + (‖Bop‖ * (C₀ * (k * V))) * vBdiff := by linarith

/-- **Local Stoïlow factorization**: if `f : ℂ → ℂ` is continuous, `IsACLOn`, a.e.
`ℝ`-differentiable, and `W^{1,2}_loc` on an open set `Ω ⊆ ℂ`, and satisfies
`∂_{\bar z} f = ν * ∂_z f` a.e. on `Ω` for a compactly supported `k`-Beltrami coefficient `ν`
with `k * ‖B_p‖ < 1` (`2 < p < ∞`), then `f ∘ (F^ν)⁻¹` is holomorphic on `F^ν '' Ω`. -/
theorem stoilow_local_differentiableOn_comp_symm {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {ν : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hν : IsGlobalBeltramiCoeff k ν) (hsupp : support ν ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    {Ω : Opens ℂ} {f : ℂ → ℂ} (hf_cont : ContinuousOn f Ω) (hf_acl : IsACLOn Ω f)
    (hf_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume)
    (hf_ae : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hbel : ∀ᵐ z : ℂ ∂volume.restrict Ω,
      planarWirtingerDerivBar f z = ν z * planarWirtingerDeriv f z) :
    DifferentiableOn ℂ (f ∘ (principalBeltramiHomeomorph hp2 hR hν hsupp hcontr).symm)
      ((principalBeltramiHomeomorph hp2 hR hν hsupp hcontr) '' (Ω : Set ℂ)) := by
  let F := principalBeltramiHomeomorph hp2 hR hν hsupp hcontr
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  have hR1 : 0 ≤ R + 1 := by linarith
  have hsupp1 : support ν ⊆ closedBall 0 (R + 1) :=
    hsupp.trans (closedBall_subset_closedBall (by linarith))
  -- Establish `DifferentiableAt` at each `w₀ = F z₀` via a ball `B = ball z₀ r` inside `Ω`.
  intro w₀ hw₀
  obtain ⟨z₀, hz₀, rfl⟩ := hw₀
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen z₀ hz₀
  let r : ℝ := r0 / 4
  have hr_pos : 0 < r := by positivity
  let B : Set ℂ := ball z₀ r
  let B₂ : Opens ℂ := ⟨ball z₀ (2 * r), isOpen_ball⟩
  have hclB₂_sub : closedBall z₀ (2 * r) ⊆ Ω := fun z hz ↦ by
    apply hr0_sub
    rw [mem_ball]
    have hle : dist z z₀ ≤ 2 * r := hz
    dsimp only [r] at hle
    linarith
  have hB₂_sub : (B₂ : Set ℂ) ⊆ Ω := ball_subset_closedBall.trans hclB₂_sub
  have hB_sub_B₂ : B ⊆ B₂ := ball_subset_ball (by linarith)
  have hB_sub_Ω : B ⊆ Ω := hB_sub_B₂.trans hB₂_sub
  let W : Opens ℂ := ⟨F '' B, F.isOpenMap B isOpen_ball⟩
  have hw₀W : F z₀ ∈ W := ⟨z₀, mem_ball_self hr_pos, rfl⟩
  suffices hW_diff : DifferentiableOn ℂ (f ∘ F.symm) W by
    exact (hW_diff.differentiableAt (W.isOpen.mem_nhds hw₀W)).differentiableWithinAt
  have hW_cont : ContinuousOn (f ∘ F.symm) W := by
    refine hf_cont.comp F.continuous_invFun.continuousOn fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hw
    rw [F.symm_apply_apply]
    exact hB_sub_Ω hz
  refine (hasWeakConjWirtingerDerivOn_zero_of_integral_eq_zero
    (hW_cont.locallyIntegrableOn W.isOpen.measurableSet) fun φ ↦ ?_).differentiableOn hW_cont
  let ψ : ℂ → ℂ := fun w ↦ (φ w : ℂ)
  have hψ_sm : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hψ_cpt : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  -- Step 1: Interior mollifications `f_m` of `1_{B₂} f` on `B`.
  have hf_weak : TauCeti.HasWeakFDerivOn volume B₂ f (fderiv ℝ f) :=
    (hasWeakFDerivOn_of_acl hf_cont hf_acl hf_loc hf_ae).mono hB₂_sub
  have hf_B₂_mem2 : MemLp f 2 (volume.restrict B₂) := by
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall z₀ (2 * r)).exists_bound_of_continuousOn
      (hf_cont.mono hclB₂_sub)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    have hle : eLpNorm f 2 (volume.restrict B₂) ≤
        eLpNorm (fun _ : ℂ ↦ max Mf 0) 2 (volume.restrict B₂) := by
      refine eLpNorm_mono_ae_real
        ((hf_cont.mono hB₂_sub).aestronglyMeasurable B₂.isOpen.measurableSet) ?_
      filter_upwards [ae_restrict_mem B₂.isOpen.measurableSet] with z hz
      exact (hMf z (ball_subset_closedBall hz)).trans (le_max_left _ _)
    refine hle.trans_lt ?_
    rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  have hD_B₂_mem2 : MemLp (fderiv ℝ f) 2 (volume.restrict B₂) := by
    have hint : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (closedBall z₀ (2 * r)) volume :=
      (hf_loc.mono_set hclB₂_sub).integrableOn_isCompact (isCompact_closedBall z₀ (2 * r))
    have hintB₂ : Integrable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ (2 : ℝ)) (volume.restrict B₂) := by
      have h1 : Integrable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (volume.restrict B₂) :=
        hint.mono_set ball_subset_closedBall
      simpa only [Real.rpow_two] using h1
    exact (integrable_norm_rpow_iff (measurable_fderiv ℝ f).aestronglyMeasurable
      (by norm_num) ENNReal.ofNat_ne_top).1 hintB₂
  have hf_ind_mem2 : MemLp ((B₂ : Set ℂ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict B₂.isOpen.measurableSet.nullMeasurableSet).2 hf_B₂_mem2
  have hD_ind_mem2 : MemLp ((B₂ : Set ℂ).indicator (fderiv ℝ f)) 2 volume :=
    (memLp_indicator_iff_restrict B₂.isOpen.measurableSet.nullMeasurableSet).2 hD_B₂_mem2
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (half_pos hr_pos)
  have hρ_rOut : ∀ m, (ρ m).rOut ≤ r / 2 := fun m ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hr_pos).le (by linarith)
  have hρ_lim : Tendsto (fun m ↦ (ρ m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hr_pos)
  let fm : ℕ → ℂ → ℂ := fun m ↦
    ((B₂ : Set ℂ).indicator f) ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume] (ρ m).normed volume
  let Um : ℕ → ℂ → (ℂ →L[ℝ] ℂ) := fun m ↦
    ((B₂ : Set ℂ).indicator (fderiv ℝ f)) ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] (ℂ →L[ℝ] ℂ) →L[ℝ]
      (ℂ →L[ℝ] ℂ)).flip, volume] (ρ m).normed volume
  have hfm_cd : ∀ m, ContDiff ℝ 1 (fm m) := fun m ↦ by
    have hflip : fm m = (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] ((B₂ : Set ℂ).indicator f) :=
      convolution_flip (lsmul ℝ ℝ)
    rw [hflip]
    exact ((ρ m).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ)
      ((ρ m).contDiff_normed (n := (1 : ℕ∞)))
      (hf_ind_mem2.locallyIntegrable (by norm_num))
  have hfm_fderiv : ∀ m, ∀ x ∈ B, fderiv ℝ (fm m) x = Um m x := by
    intro m x hx
    refine hf_weak.fderiv_indicator_convolution_normed hf_B₂_mem2 hD_B₂_mem2
      (by norm_num) (by norm_num) (ρ m) x fun y hy ↦ ?_
    have hxy : dist y x ≤ r / 2 := (mem_closedBall.1 hy).trans (hρ_rOut m)
    have hxz : dist x z₀ < r := hx
    change dist y z₀ < 2 * r
    calc dist y z₀ ≤ dist y x + dist x z₀ := dist_triangle y x z₀
      _ < r / 2 + r := add_lt_add_of_le_of_lt hxy hxz
      _ < 2 * r := by linarith
  have hfm_lim : Tendsto (fun m ↦ eLpNorm (fm m - f) 2 (volume.restrict B)) atTop (𝓝 0) := by
    have hconv := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
      hρ_lim hf_ind_mem2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    have hflip : fm m = (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] ((B₂ : Set ℂ).indicator f) :=
      convolution_flip (lsmul ℝ ℝ)
    rw [hflip]
    calc eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] ((B₂ : Set ℂ).indicator f)) - f) 2
          (volume.restrict B)
        = eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] ((B₂ : Set ℂ).indicator f)) -
            (B₂ : Set ℂ).indicator f) 2 (volume.restrict B) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
          simp only [Pi.sub_apply, indicator_of_mem (hB_sub_B₂ hz)]
      _ ≤ eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume] ((B₂ : Set ℂ).indicator f)) -
            (B₂ : Set ℂ).indicator f) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  have hUm_lim : Tendsto (fun m ↦ eLpNorm (Um m - fderiv ℝ f) 2 (volume.restrict B))
      atTop (𝓝 0) := by
    have hconv := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
      hρ_lim hD_ind_mem2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    have hflip : Um m = (ρ m).normed volume ⋆[lsmul ℝ ℝ, volume]
        ((B₂ : Set ℂ).indicator (fderiv ℝ f)) := convolution_flip (lsmul ℝ ℝ)
    rw [hflip]
    calc eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume]
            ((B₂ : Set ℂ).indicator (fderiv ℝ f))) - fderiv ℝ f) 2 (volume.restrict B)
        = eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume]
            ((B₂ : Set ℂ).indicator (fderiv ℝ f))) -
            (B₂ : Set ℂ).indicator (fderiv ℝ f)) 2 (volume.restrict B) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
          simp only [Pi.sub_apply, indicator_of_mem (hB_sub_B₂ hz)]
      _ ≤ eLpNorm (((ρ m).normed volume ⋆[lsmul ℝ ℝ, volume]
            ((B₂ : Set ℂ).indicator (fderiv ℝ f))) -
            (B₂ : Set ℂ).indicator (fderiv ℝ f)) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  -- Deduce `L^2(B)` convergence of `∂ f_m → ∂ f` and `\bar∂ f_m → \bar∂ f`.
  have hD_B_mem2 : MemLp (fderiv ℝ f) 2 (volume.restrict B) :=
    hD_B₂_mem2.mono_measure (Measure.restrict_mono hB_sub_B₂ le_rfl)
  have hEv_mem2 : ∀ v : ℂ, MemLp (fun z ↦ fderiv ℝ f z v) 2 (volume.restrict B) := fun v ↦ by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    have hle : eLpNorm (fun z ↦ fderiv ℝ f z v) 2 (volume.restrict B) ≤
        eLpNorm (‖v‖ • fderiv ℝ f) 2 (volume.restrict B) := by
      refine eLpNorm_mono_ae
        ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_aestronglyMeasurable
          hD_B_mem2.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
      exact (fderiv ℝ f z).le_opNorm v
    refine hle.trans_lt ?_
    rw [eLpNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hD_B_mem2.eLpNorm_lt_top
  have hdf_mem2 : MemLp (planarWirtingerDeriv f) 2 (volume.restrict B) := by
    have heq : planarWirtingerDeriv f = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
      funext (planarWirtingerDeriv_eq_fderiv f)
    rw [heq]
    exact ((hEv_mem2 1).sub ((hEv_mem2 I).const_mul I)).const_mul (2 : ℂ)⁻¹
  have hdbf_mem2 : MemLp (planarWirtingerDerivBar f) 2 (volume.restrict B) := by
    have heq : planarWirtingerDerivBar f =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) :=
      funext (planarWirtingerDerivBar_eq_fderiv f)
    rw [heq]
    exact ((hEv_mem2 1).add ((hEv_mem2 I).const_mul I)).const_mul (2 : ℂ)⁻¹
  have hdfm_lim : Tendsto (fun m ↦ eLpNorm (planarWirtingerDeriv (fm m) - planarWirtingerDeriv f)
      2 (volume.restrict B)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUm_lim
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    refine eLpNorm_mono_ae ?_ ?_
    · have hmeas : AEStronglyMeasurable (planarWirtingerDeriv (fm m)) (volume.restrict B) := by
        rw [show planarWirtingerDeriv (fm m) = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ (fm m) z 1 - I * fderiv ℝ (fm m) z I) from
          funext (planarWirtingerDeriv_eq_fderiv (fm m))]
        have hc := (hfm_cd m).continuous_fderiv one_ne_zero
        exact (continuous_const.mul ((hc.clm_apply continuous_const).sub
          (continuous_const.mul (hc.clm_apply continuous_const)))).aestronglyMeasurable
      exact hmeas.sub hdf_mem2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      simp only [Pi.sub_apply, planarWirtingerDeriv_eq_fderiv, hfm_fderiv m z hz]
      set L : ℂ →L[ℝ] ℂ := Um m z - fderiv ℝ f z
      have hsub : (2 : ℂ)⁻¹ * (Um m z 1 - I * Um m z I) -
          (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) =
          (2 : ℂ)⁻¹ * (L 1 - I * L I) := by
        simp only [L, sub_apply]; ring
      rw [hsub, norm_mul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖L 1 - I * L I‖
          ≤ (2 : ℝ)⁻¹ * (‖L 1‖ + ‖I * L I‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
        _ ≤ (2 : ℝ)⁻¹ * (‖L‖ * ‖(1 : ℂ)‖ + ‖L‖ * ‖I‖) := by
            gcongr
            · exact L.le_opNorm 1
            · rw [norm_mul, Complex.norm_I, one_mul]
              exact (L.le_opNorm I).trans_eq (by simp)
        _ = ‖L‖ := by simp; ring
  have hdbfm_lim : Tendsto (fun m ↦ eLpNorm (planarWirtingerDerivBar (fm m) -
      planarWirtingerDerivBar f) 2 (volume.restrict B)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUm_lim
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    refine eLpNorm_mono_ae ?_ ?_
    · have hmeas : AEStronglyMeasurable (planarWirtingerDerivBar (fm m)) (volume.restrict B) := by
        rw [show planarWirtingerDerivBar (fm m) = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ (fm m) z 1 + I * fderiv ℝ (fm m) z I) from
          funext (planarWirtingerDerivBar_eq_fderiv (fm m))]
        have hc := (hfm_cd m).continuous_fderiv one_ne_zero
        exact (continuous_const.mul ((hc.clm_apply continuous_const).add
          (continuous_const.mul (hc.clm_apply continuous_const)))).aestronglyMeasurable
      exact hmeas.sub hdbf_mem2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      simp only [Pi.sub_apply, planarWirtingerDerivBar_eq_fderiv, hfm_fderiv m z hz]
      set L : ℂ →L[ℝ] ℂ := Um m z - fderiv ℝ f z
      have hsub : (2 : ℂ)⁻¹ * (Um m z 1 + I * Um m z I) -
          (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) =
          (2 : ℂ)⁻¹ * (L 1 + I * L I) := by
        simp only [L, sub_apply]; ring
      rw [hsub, norm_mul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖L 1 + I * L I‖
          ≤ (2 : ℝ)⁻¹ * (‖L 1‖ + ‖I * L I‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (2 : ℝ)⁻¹ * (‖L‖ * ‖(1 : ℂ)‖ + ‖L‖ * ‖I‖) := by
            gcongr
            · exact L.le_opNorm 1
            · rw [norm_mul, Complex.norm_I, one_mul]
              exact (L.le_opNorm I).trans_eq (by simp)
        _ = ‖L‖ := by simp; ring
  -- Step 2: Smooth approximation `ν_n → ν` a.e. and diffeomorphisms `F_n`.
  obtain ⟨νn, hνn_sm, hνn_bel, hνn_supp, hνn_ae⟩ := exists_smooth_beltrami_approx hν hsupp
  have hsymm_unif : TendstoUniformly
      (fun n ↦ (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm)
      F.symm atTop := by
    have h1 := tendstoUniformly_principalBeltramiHomeomorph_symm_of_ae_tendsto hp2 hR1
      hνn_bel hν hνn_supp hsupp1 hcontr hνn_ae
    have hF_eq : principalBeltramiHomeomorph hp2 hR1 hν hsupp1 hcontr = F := by
      ext z
      exact principalBeltramiMap_congr_ae hp1 ENNReal.coe_ne_top hν hν hsupp1 hsupp hcontr
        EventuallyEq.rfl z
    rwa [hF_eq] at h1
  -- Compact image `F.symm '' tsupport φ ⊆ B` has positive distance to `Bᶜ`, so eventually
  -- `F_n.symm '' tsupport φ ⊆ B`.
  have hev_sub : ∀ᶠ n in atTop,
      (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm ''
        tsupport (φ : ℂ → ℝ) ⊆ B := by
    let K : Set ℂ := F.symm '' tsupport (φ : ℂ → ℝ)
    have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact.image F.continuous_invFun
    have hK_sub : K ⊆ B := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hFz⟩ := φ.tsupport_subset hw
      rw [← hFz, F.symm_apply_apply]
      exact hz
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine Eventually.of_forall fun n _ ⟨w, hw, _⟩ ↦ ?_
      have : F.symm w ∈ K := ⟨w, hw, rfl⟩
      rw [hK_emp] at this
      exact this.elim
    · obtain ⟨z_max, hz_max_K, hz_max⟩ := hK_cpt.exists_isMaxOn hK_ne
        (continuous_id.dist continuous_const).continuousOn
      have hgap : 0 < r - dist z_max z₀ := sub_pos.2 (hK_sub hz_max_K)
      rw [Metric.tendstoUniformly_iff] at hsymm_unif
      filter_upwards [hsymm_unif (r - dist z_max z₀) hgap] with n hn
      rintro _ ⟨w, hw, rfl⟩
      have hdist_w : dist (F.symm w) z₀ ≤ dist z_max z₀ := hz_max ⟨w, hw, rfl⟩
      have hclose := hn w
      change dist ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm w)
        z₀ < r
      calc dist _ z₀ ≤ dist _ (F.symm w) + dist (F.symm w) z₀ := dist_triangle _ _ _
        _ < (r - dist z_max z₀) + dist z_max z₀ := by
            rw [dist_comm] at hclose
            linarith
        _ = r := by ring
  -- Choose `s_n` for each `n` via `smooth_principalBeltramiMap_exists_homeomorph`.
  have hdata : ∀ n, ∃ s : ℂ → ℂ, Continuous s ∧
      ContDiff ℝ 1 (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr) ∧
      ContDiff ℝ 1 (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm ∧
      (∀ z, HasFDerivAt (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr)
        (wirtingerCLM (Complex.exp (s z)) (νn n z * Complex.exp (s z))) z) ∧
      (∀ w, HasFDerivAt (principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm
        (wirtingerCLM
          (conj (Complex.exp (s ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
            hcontr).symm w))) /
            (((1 - ‖νn n ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
              hcontr).symm w)‖ ^ 2) *
              ‖Complex.exp (s ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
                hcontr).symm w))‖ ^ 2 : ℝ) : ℂ))
          (-(νn n ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm w) *
              Complex.exp (s ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
                hcontr).symm w))) /
            (((1 - ‖νn n ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
              hcontr).symm w)‖ ^ 2) *
              ‖Complex.exp (s ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n)
                hcontr).symm w))‖ ^ 2 : ℝ) : ℂ))) w) := by
    intro n
    obtain ⟨e, s, he_eq, hs_cont, _, he_cd, he_symm_cd, he_d, he_symm_d⟩ :=
      smooth_principalBeltramiMap_exists_homeomorph hp2 hR1 (hνn_bel n) (hνn_sm n)
        (hνn_supp n) hcontr
    have he_eq_h : e = principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr := by
      ext z; exact he_eq z
    subst he_eq_h
    exact ⟨s, hs_cont, he_cd, he_symm_cd, he_d, he_symm_d⟩
  choose sn hsn_cont hFn_cd hFn_symm_cd hFn_deriv hFn_symm_deriv using hdata
  -- Step 3: For each large `n`, integrate by parts on `f_m ∘ F_n.symm` and pass `m → ∞`.
  have hibp_n : ∀ᶠ n in atTop,
      ∫ w, planarWirtingerDerivBar ψ w *
        f ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm w) =
      -∫ z in B, ψ ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr) z) *
        ((ν z - νn n z) * planarWirtingerDeriv f z) * Complex.exp (sn n z) := by
    filter_upwards [hev_sub] with n hn_sub
    let Fn := principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr
    have hνn_lt1 : ∀ z, ‖νn n z‖ < 1 := fun z ↦
      (norm_le_of_continuous_of_ae_norm_le (hνn_sm n).continuous (hνn_bel n).ae_norm_le z).trans_lt
        hν.isBeltramiCoeff.lt_one
    have hJ_pos : ∀ z, 0 < (1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 := fun z ↦ by
      have h1 : 0 < 1 - ‖νn n z‖ ^ 2 := by
        have := hνn_lt1 z; nlinarith [norm_nonneg (νn n z)]
      have h2 : 0 < ‖Complex.exp (sn n z)‖ ^ 2 := by positivity [Complex.exp_ne_zero (sn n z)]
      positivity
    have hdet_Fn : ∀ z, |(wirtingerCLM (Complex.exp (sn n z))
        (νn n z * Complex.exp (sn n z))).det| =
        (1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 := fun z ↦ by
      change |LinearMap.det (wirtingerCLM (Complex.exp (sn n z))
        (νn n z * Complex.exp (sn n z)) : ℂ →ₗ[ℝ] ℂ)| = _
      rw [det_wirtingerCLM, norm_mul, mul_pow]
      have hring : ‖Complex.exp (sn n z)‖ ^ 2 - ‖νn n z‖ ^ 2 * ‖Complex.exp (sn n z)‖ ^ 2 =
          (1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 := by ring
      rw [hring, abs_of_pos (hJ_pos z)]
    have hψ_supp_FnB : tsupport ψ ⊆ Fn '' B := by
      intro w hw
      have hwφ : w ∈ tsupport (φ : ℂ → ℝ) := by
        refine closure_mono (fun x hx ↦ ?_) hw
        exact fun h0 ↦ hx (by simp [ψ, h0])
      exact ⟨Fn.symm w, hn_sub ⟨w, hwφ, rfl⟩, Fn.apply_symm_apply w⟩
    have hdψb_supp_FnB : tsupport (planarWirtingerDerivBar ψ) ⊆ Fn '' B := by
      have hsub : support (planarWirtingerDerivBar ψ) ⊆ tsupport ψ := by
        intro w hw
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with x hx
          exact notMem_support.1 fun h ↦ hx (subset_closure h)
        have hfd0 : fderiv ℝ ψ w = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        exact hw (by simp [planarWirtingerDerivBar_eq_fderiv, hfd0])
      exact (closure_minimal hsub (isClosed_tsupport ψ)).trans hψ_supp_FnB
    -- Classical IBP + change of variables for each `m`.
    have heq_m : ∀ m,
        ∫ z in B, (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
            planarWirtingerDerivBar ψ (Fn z) * fm m z =
        -∫ z in B, ψ (Fn z) *
            (planarWirtingerDerivBar (fm m) z - νn n z * planarWirtingerDeriv (fm m) z) *
            Complex.exp (sn n z) := by
      intro m
      have hcomp_cd : ContDiff ℝ 1 (fm m ∘ Fn.symm) := (hfm_cd m).comp (hFn_symm_cd n)
      have hibp := integral_planarWirtingerDerivBar_mul_eq_neg hψ_cpt (hψ_sm.of_le (by simp))
        hcomp_cd
      have hL_m : ∫ w, planarWirtingerDerivBar ψ w * fm m (Fn.symm w) =
          ∫ z in B, (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
            planarWirtingerDerivBar ψ (Fn z) * fm m z := by
        have h1 : ∫ w, planarWirtingerDerivBar ψ w * fm m (Fn.symm w) =
            ∫ w in Fn '' B, planarWirtingerDerivBar ψ w * fm m (Fn.symm w) := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
          have h0 : planarWirtingerDerivBar ψ w = 0 :=
            notMem_support.1 fun h ↦ hw (hdψb_supp_FnB (subset_closure h))
          simp [h0]
        rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet
          (fun z _ ↦ (hFn_deriv n z).hasFDerivWithinAt) Fn.injective.injOn]
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
        rw [hdet_Fn z, Fn.symm_apply_apply, Complex.real_smul]
        ring
      have hR_m : ∫ w, ψ w * planarWirtingerDerivBar (fm m ∘ Fn.symm) w =
          ∫ z in B, ψ (Fn z) *
            (planarWirtingerDerivBar (fm m) z - νn n z * planarWirtingerDeriv (fm m) z) *
            Complex.exp (sn n z) := by
        have h1 : ∫ w, ψ w * planarWirtingerDerivBar (fm m ∘ Fn.symm) w =
            ∫ w in Fn '' B, ψ w * planarWirtingerDerivBar (fm m ∘ Fn.symm) w := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
          have h0 : ψ w = 0 := notMem_support.1 fun h ↦ hw (hψ_supp_FnB (subset_closure h))
          simp [h0]
        rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet
          (fun z _ ↦ (hFn_deriv n z).hasFDerivWithinAt) Fn.injective.injOn]
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
        rw [hdet_Fn z, Complex.real_smul]
        -- Chain rule for `planarWirtingerDerivBar (fm m ∘ Fn.symm) (Fn z)`.
        have hfm_d : HasFDerivAt (fm m)
            (wirtingerCLM (planarWirtingerDeriv (fm m) z)
              (planarWirtingerDerivBar (fm m) z)) (Fn.symm (Fn z)) := by
          rw [Fn.symm_apply_apply, ← fderiv_eq_wirtingerCLM]
          exact ((hfm_cd m).differentiable one_ne_zero z).hasFDerivAt
        have hFn_inv_d := hFn_symm_deriv n (Fn z)
        rw [Fn.symm_apply_apply] at hFn_inv_d
        have hcomp_d := hfm_d.comp (Fn z) hFn_inv_d
        rw [wirtingerCLM_comp] at hcomp_d
        have hdbar := planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM hcomp_d
        rw [hdbar]
        set J : ℝ := (1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2
        have hJ_ne : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hJ_pos z).ne'
        rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        field_simp [hJ_ne]
        ring
      rw [← hL_m]
      change ∫ w, planarWirtingerDerivBar ψ w * (fm m ∘ Fn.symm) w = _
      rw [hibp, hR_m]
    -- Bounded continuous weights on `B` for `m → ∞`.
    have hmem_cont_B : ∀ g : ℂ → ℂ, Continuous g → MemLp g 2 (volume.restrict B) := fun g hg ↦ by
      obtain ⟨Mg, hMg⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hg.continuousOn
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
      have hle : eLpNorm g 2 (volume.restrict B) ≤
          eLpNorm (fun _ : ℂ ↦ max Mg 0) 2 (volume.restrict B) := by
        refine eLpNorm_mono_ae_real hg.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        exact (hMg z (ball_subset_closedBall hz)).trans (le_max_left _ _)
      refine hle.trans_lt ?_
      rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
    have hdψb_cont : Continuous (planarWirtingerDerivBar ψ) := by
      rw [show planarWirtingerDerivBar ψ = fun z ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I) from
        funext (planarWirtingerDerivBar_eq_fderiv ψ)]
      have hfd := hψ_sm.continuous_fderiv (by simp)
      fun_prop
    have hgL_cont : Continuous (fun z ↦
        (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
          planarWirtingerDerivBar ψ (Fn z)) := by
      have h1 : Continuous (fun z ↦ ((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ)) :=
        (continuous_const.sub ((hνn_sm n).continuous.norm.pow 2)).mul
          ((Complex.continuous_exp.comp (hsn_cont n)).norm.pow 2)
      exact (Complex.continuous_ofReal.comp h1).mul (hdψb_cont.comp Fn.continuous)
    have hf_B_mem2 : MemLp f 2 (volume.restrict B) :=
      hf_B₂_mem2.mono_measure (Measure.restrict_mono hB_sub_B₂ le_rfl)
    have hfm_B_mem2 : ∀ m, MemLp (fm m) 2 (volume.restrict B) := fun m ↦
      hmem_cont_B _ (hfm_cd m).continuous
    have htL : Tendsto (fun m ↦ ∫ z in B,
          (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
            planarWirtingerDerivBar ψ (Fn z) * fm m z) atTop
        (𝓝 (∫ z in B, (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
            planarWirtingerDerivBar ψ (Fn z) * f z)) :=
      tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hmem_cont_B _ hgL_cont)
        hfm_B_mem2 hf_B_mem2 hfm_lim
    have hgR1_cont : Continuous (fun z ↦ ψ (Fn z) * Complex.exp (sn n z)) :=
      (hψ_sm.continuous.comp Fn.continuous).mul (Complex.continuous_exp.comp (hsn_cont n))
    have hgR2_cont : Continuous (fun z ↦ ψ (Fn z) * νn n z * Complex.exp (sn n z)) :=
      ((hψ_sm.continuous.comp Fn.continuous).mul (hνn_sm n).continuous).mul
        (Complex.continuous_exp.comp (hsn_cont n))
    have hdfm_B_mem2 : ∀ m, MemLp (planarWirtingerDeriv (fm m)) 2 (volume.restrict B) := fun m ↦ by
      refine hmem_cont_B _ ?_
      rw [show planarWirtingerDeriv (fm m) = fun z ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ (fm m) z 1 - I * fderiv ℝ (fm m) z I) from
        funext (planarWirtingerDeriv_eq_fderiv (fm m))]
      have hfd := (hfm_cd m).continuous_fderiv one_ne_zero
      fun_prop
    have hdbfm_B_mem2 : ∀ m, MemLp (planarWirtingerDerivBar (fm m)) 2 (volume.restrict B) :=
        fun m ↦ by
      refine hmem_cont_B _ ?_
      rw [show planarWirtingerDerivBar (fm m) = fun z ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ (fm m) z 1 + I * fderiv ℝ (fm m) z I) from
        funext (planarWirtingerDerivBar_eq_fderiv (fm m))]
      have hfd := (hfm_cd m).continuous_fderiv one_ne_zero
      fun_prop
    have htR1 := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hmem_cont_B _ hgR1_cont)
      hdbfm_B_mem2 hdbf_mem2 hdbfm_lim
    have htR2 := tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hmem_cont_B _ hgR2_cont)
      hdfm_B_mem2 hdf_mem2 hdfm_lim
    have htR : Tendsto (fun m ↦ -∫ z in B, ψ (Fn z) *
          (planarWirtingerDerivBar (fm m) z - νn n z * planarWirtingerDeriv (fm m) z) *
          Complex.exp (sn n z)) atTop
        (𝓝 (-((∫ z in B, (ψ (Fn z) * Complex.exp (sn n z)) * planarWirtingerDerivBar f z) -
          ∫ z in B, (ψ (Fn z) * νn n z * Complex.exp (sn n z)) * planarWirtingerDeriv f z))) := by
      refine (htR1.sub htR2).neg.congr fun m ↦ ?_
      have hi1 : Integrable (fun z ↦ (ψ (Fn z) * Complex.exp (sn n z)) *
          planarWirtingerDerivBar (fm m) z) (volume.restrict B) :=
        (hmem_cont_B _ hgR1_cont).integrable_mul (hdbfm_B_mem2 m)
      have hi2 : Integrable (fun z ↦ (ψ (Fn z) * νn n z * Complex.exp (sn n z)) *
          planarWirtingerDeriv (fm m) z) (volume.restrict B) :=
        (hmem_cont_B _ hgR2_cont).integrable_mul (hdfm_B_mem2 m)
      rw [← integral_sub hi1 hi2]
      congr 1; congr 1 with z; ring
    have heq_lim := tendsto_nhds_unique htL (htR.congr fun m ↦ (heq_m m).symm)
    -- Convert LHS back to `∫ w, planarWirtingerDerivBar ψ w * f (Fn.symm w)` and simplify RHS.
    have hL_back : ∫ w, planarWirtingerDerivBar ψ w * f (Fn.symm w) =
        ∫ z in B, (((1 - ‖νn n z‖ ^ 2) * ‖Complex.exp (sn n z)‖ ^ 2 : ℝ) : ℂ) *
          planarWirtingerDerivBar ψ (Fn z) * f z := by
      have h1 : ∫ w, planarWirtingerDerivBar ψ w * f (Fn.symm w) =
          ∫ w in Fn '' B, planarWirtingerDerivBar ψ w * f (Fn.symm w) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
        have h0 : planarWirtingerDerivBar ψ w = 0 :=
          notMem_support.1 fun h ↦ hw (hdψb_supp_FnB (subset_closure h))
        simp [h0]
      rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet
        (fun z _ ↦ (hFn_deriv n z).hasFDerivWithinAt) Fn.injective.injOn]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
      rw [hdet_Fn z, Fn.symm_apply_apply, Complex.real_smul]
      ring
    have hR_simp : (∫ z in B, (ψ (Fn z) * Complex.exp (sn n z)) * planarWirtingerDerivBar f z) -
        (∫ z in B, (ψ (Fn z) * νn n z * Complex.exp (sn n z)) * planarWirtingerDeriv f z) =
        ∫ z in B, ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z) *
          Complex.exp (sn n z) := by
      have hi1 : Integrable (fun z ↦ (ψ (Fn z) * Complex.exp (sn n z)) *
          planarWirtingerDerivBar f z) (volume.restrict B) :=
        (hmem_cont_B _ hgR1_cont).integrable_mul hdbf_mem2
      have hi2 : Integrable (fun z ↦ (ψ (Fn z) * νn n z * Complex.exp (sn n z)) *
          planarWirtingerDeriv f z) (volume.restrict B) :=
        (hmem_cont_B _ hgR2_cont).integrable_mul hdf_mem2
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_sub_Ω hbel] with z hz
      rw [hz]; ring
    rw [hL_back, heq_lim, hR_simp]
  -- Step 4: Pass `n → ∞`! LHS → `∫ (\bar∂ ψ) * (f ∘ F.symm)` and RHS → `0`.
  have hLHS_lim : Tendsto (fun n ↦ ∫ w, planarWirtingerDerivBar ψ w *
      f ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr).symm w))
      atTop (𝓝 (∫ w, planarWirtingerDerivBar ψ w * f (F.symm w))) := by
    have hdψb_cont : Continuous (planarWirtingerDerivBar ψ) := by
      rw [show planarWirtingerDerivBar ψ = fun z ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I) from
        funext (planarWirtingerDerivBar_eq_fderiv ψ)]
      have hfd := hψ_sm.continuous_fderiv (by simp)
      fun_prop
    have hdψb_cpt : HasCompactSupport (planarWirtingerDerivBar ψ) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun w hw ↦ ?_
      by_contra hnot; apply hw
      have hev : ψ =ᶠ[𝓝 w] 0 := by
        filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hnot] with x hx
        exact notMem_support.1 fun h ↦ hx (subset_closure h)
      have hfd0 : fderiv ℝ ψ w = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      simp [planarWirtingerDerivBar_eq_fderiv, hfd0]
    have hf_uc : UniformContinuousOn f (closedBall z₀ r) :=
      (isCompact_closedBall z₀ r).uniformContinuousOn_of_continuous
        (hf_cont.mono ((closedBall_subset_closedBall (by linarith)).trans hclB₂_sub))
    obtain ⟨Md, hMd⟩ := hdψb_cpt.isCompact.exists_bound_of_continuousOn hdψb_cont.continuousOn
    let M_d : ℝ := max Md 0
    let Vd : ℝ := (volume (tsupport (planarWirtingerDerivBar ψ))).toReal
    have hVd_nn : 0 ≤ Vd := ENNReal.toReal_nonneg
    have hMd_nn : 0 ≤ M_d := le_max_right _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (M_d * Vd + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hf_uc (ε / (M_d * Vd + 1)) hε'
    rw [Metric.tendstoUniformly_iff] at hsymm_unif
    filter_upwards [hev_sub, hsymm_unif δ hδ_pos] with n hn_sub hn_unif
    let Fn := principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr
    have hsupp_in_φ : tsupport (planarWirtingerDerivBar ψ) ⊆ tsupport (φ : ℂ → ℝ) := by
      have hsub : support (planarWirtingerDerivBar ψ) ⊆ tsupport (φ : ℂ → ℝ) := by
        intro w hw
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds hnot] with x hx
          have hφ0 : (φ : ℂ → ℝ) x = 0 := notMem_support.1 fun h' ↦ hx (subset_closure h')
          simp [ψ, hφ0]
        have hfd0 : fderiv ℝ ψ w = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        exact hw (by simp [planarWirtingerDerivBar_eq_fderiv, hfd0])
      exact closure_minimal hsub (isClosed_tsupport (φ : ℂ → ℝ))
    have hi_n : Integrable (fun w ↦ planarWirtingerDerivBar ψ w * f (Fn.symm w)) volume := by
      have hcont_on : ContinuousOn (fun w ↦ planarWirtingerDerivBar ψ w * f (Fn.symm w))
          (tsupport (planarWirtingerDerivBar ψ)) := by
        refine hdψb_cont.continuousOn.mul (hf_cont.comp Fn.continuous_invFun.continuousOn ?_)
        intro w hw
        exact hB_sub_Ω (hn_sub ⟨w, hsupp_in_φ hw, rfl⟩)
      have hdom : Integrable ((tsupport (planarWirtingerDerivBar ψ)).indicator
          (fun w ↦ planarWirtingerDerivBar ψ w * f (Fn.symm w))) volume :=
        (hcont_on.integrableOn_compact hdψb_cpt.isCompact).integrable_indicator
          (isClosed_tsupport _).measurableSet
      refine hdom.congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ tsupport (planarWirtingerDerivBar ψ)
      · simp [hw]
      · simp [hw, notMem_support.1 fun h ↦ hw (subset_closure h)]
    have hi_lim : Integrable (fun w ↦ planarWirtingerDerivBar ψ w * f (F.symm w)) volume := by
      have hcont_on : ContinuousOn (fun w ↦ planarWirtingerDerivBar ψ w * f (F.symm w))
          (tsupport (planarWirtingerDerivBar ψ)) := by
        refine hdψb_cont.continuousOn.mul (hf_cont.comp F.continuous_invFun.continuousOn ?_)
        intro w hw
        obtain ⟨z, hz, hFz⟩ := φ.tsupport_subset (hsupp_in_φ hw)
        rw [← hFz, F.symm_apply_apply]
        exact hB_sub_Ω hz
      have hdom : Integrable ((tsupport (planarWirtingerDerivBar ψ)).indicator
          (fun w ↦ planarWirtingerDerivBar ψ w * f (F.symm w))) volume :=
        (hcont_on.integrableOn_compact hdψb_cpt.isCompact).integrable_indicator
          (isClosed_tsupport _).measurableSet
      refine hdom.congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ tsupport (planarWirtingerDerivBar ψ)
      · simp [hw]
      · simp [hw, notMem_support.1 fun h ↦ hw (subset_closure h)]
    rw [dist_eq_norm, ← integral_sub hi_n hi_lim]
    have hpt : ∀ w, ‖planarWirtingerDerivBar ψ w * f (Fn.symm w) -
        planarWirtingerDerivBar ψ w * f (F.symm w)‖ ≤
        (tsupport (planarWirtingerDerivBar ψ)).indicator
          (fun _ ↦ M_d * (ε / (M_d * Vd + 1))) w := by
      intro w
      by_cases hw : w ∈ tsupport (planarWirtingerDerivBar ψ)
      · simp only [indicator_of_mem hw, ← mul_sub, norm_mul]
        have h1 : ‖planarWirtingerDerivBar ψ w‖ ≤ M_d := (hMd w hw).trans (le_max_left _ _)
        have hFw : F.symm w ∈ closedBall z₀ r := by
          obtain ⟨z, hz, hFz⟩ := φ.tsupport_subset (hsupp_in_φ hw)
          rw [← hFz, F.symm_apply_apply]
          exact ball_subset_closedBall hz
        have hFnw : Fn.symm w ∈ closedBall z₀ r :=
          ball_subset_closedBall (hn_sub ⟨w, hsupp_in_φ hw, rfl⟩)
        have h2 : ‖f (Fn.symm w) - f (F.symm w)‖ ≤ ε / (M_d * Vd + 1) := by
          have := hδ_uc (Fn.symm w) hFnw (F.symm w) hFw (by simpa [dist_comm] using hn_unif w)
          simpa [dist_eq_norm] using this.le
        exact mul_le_mul h1 h2 (norm_nonneg _) hMd_nn
      · have h0 : planarWirtingerDerivBar ψ w = 0 :=
          notMem_support.1 fun h ↦ hw (subset_closure h)
        simp [hw, h0]
    have hint_ind : Integrable ((tsupport (planarWirtingerDerivBar ψ)).indicator
        (fun _ : ℂ ↦ M_d * (ε / (M_d * Vd + 1)))) volume :=
      (integrableOn_const (hs := hdψb_cpt.isCompact.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport _).measurableSet
    calc ‖∫ w, (planarWirtingerDerivBar ψ w * f (Fn.symm w) -
            planarWirtingerDerivBar ψ w * f (F.symm w))‖
        ≤ ∫ w, ‖planarWirtingerDerivBar ψ w * f (Fn.symm w) -
            planarWirtingerDerivBar ψ w * f (F.symm w)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, (tsupport (planarWirtingerDerivBar ψ)).indicator
            (fun _ ↦ M_d * (ε / (M_d * Vd + 1))) w :=
          integral_mono (hi_n.sub hi_lim).norm hint_ind hpt
      _ = Vd * (M_d * (ε / (M_d * Vd + 1))) := by
          rw [integral_indicator (isClosed_tsupport _).measurableSet, setIntegral_const,
            Measure.real_def, smul_eq_mul]
      _ < ε := by
          have hden : 0 < M_d * Vd + 1 := by positivity
          rw [show Vd * (M_d * (ε / (M_d * Vd + 1))) = (M_d * Vd) * ε / (M_d * Vd + 1) by ring,
            div_lt_iff₀ hden]
          nlinarith
  -- RHS → `0` by Cauchy–Schwarz + uniform `L^2(B)` bound on `exp ∘ sn` + DCT for `(ν - ν_n) ∂ f`.
  have hRHS_lim : Tendsto (fun n ↦
      -∫ z in B, ψ ((principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr) z) *
        ((ν z - νn n z) * planarWirtingerDeriv f z) * Complex.exp (sn n z)) atTop (𝓝 0) := by
    obtain ⟨M_a, hMa_nn, hMa_bound⟩ := exists_eLpNorm_two_exp_deriv_bound hp2 hν.isBeltramiCoeff
      hR1 hcontr isOpen_ball.measurableSet measure_ball_lt_top
    obtain ⟨Mψ, hMψ⟩ := hψ_cpt.isCompact.exists_bound_of_continuousOn hψ_sm.continuous.continuousOn
    let M_ψ : ℝ := max Mψ 0
    have hMψ_nn : 0 ≤ M_ψ := le_max_right _ _
    have hψ_le : ∀ w, ‖ψ w‖ ≤ M_ψ := fun w ↦ by
      by_cases hw : w ∈ tsupport ψ
      · exact (hMψ w hw).trans (le_max_left _ _)
      · rw [notMem_support.1 fun h ↦ hw (subset_closure h), norm_zero]; exact hMψ_nn
    have hDCT : Tendsto (fun n ↦ ∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2)
        atTop (𝓝 0) := by
      have hdom : Integrable (fun z ↦ (2 * k) ^ 2 * ‖planarWirtingerDeriv f z‖ ^ 2)
          (volume.restrict B) := by
        have hsq : Integrable (fun z ↦ ‖planarWirtingerDeriv f z‖ ^ (2 : ℝ))
            (volume.restrict B) :=
          (integrable_norm_rpow_iff hdf_mem2.aestronglyMeasurable
            (by norm_num) ENNReal.ofNat_ne_top).2 (by simpa using hdf_mem2)
        have hsq2 : Integrable (fun z ↦ ‖planarWirtingerDeriv f z‖ ^ 2) (volume.restrict B) := by
          simpa only [Real.rpow_two] using hsq
        exact hsq2.const_mul ((2 * k) ^ 2)
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n z ↦ ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2)
        (fun z ↦ (2 * k) ^ 2 * ‖planarWirtingerDeriv f z‖ ^ 2)
        (fun n ↦ by
          have hm : AEStronglyMeasurable
              (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) (volume.restrict B) :=
            ((hν.aestronglyMeasurable.sub (hνn_bel n).aestronglyMeasurable).restrict).mul
              hdf_mem2.aestronglyMeasurable
          exact (continuous_pow 2).comp_aestronglyMeasurable hm.norm)
        hdom
        (fun n ↦ by
          filter_upwards [ae_restrict_of_ae hν.ae_norm_le,
            ae_restrict_of_ae (hνn_bel n).ae_norm_le] with z h1 h2
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hsub : ‖ν z - νn n z‖ ≤ 2 * k := by
            calc ‖ν z - νn n z‖ ≤ ‖ν z‖ + ‖νn n z‖ := norm_sub_le _ _
              _ ≤ k + k := add_le_add h1 h2
              _ = 2 * k := by ring
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hsub 2) (sq_nonneg _))
        (by
          filter_upwards [ae_restrict_of_ae hνn_ae] with z hz
          have hsub : Tendsto (fun n ↦ ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2)
              atTop (𝓝 (‖(ν z - ν z) * planarWirtingerDeriv f z‖ ^ 2)) :=
            (((tendsto_const_nhds.sub hz).mul tendsto_const_nhds).norm).pow 2
          simpa only [sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow] using hsub)
      simpa using hlim
    have hsqrt : Tendsto (fun n ↦
        M_ψ * M_a * Real.sqrt (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2))
        atTop (𝓝 0) := by
      have ht := (Real.continuous_sqrt.tendsto 0).comp hDCT
      simpa [Real.sqrt_zero] using tendsto_const_nhds.mul ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqrt
    rw [norm_neg]
    let Fn := principalBeltramiHomeomorph hp2 hR1 (hνn_bel n) (hνn_supp n) hcontr
    have hg_mem2 : MemLp (fun z ↦ ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z)) 2
        (volume.restrict B) := by
      have hmeas : AEStronglyMeasurable
          (fun z ↦ ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z))
          (volume.restrict B) :=
        ((hψ_sm.continuous.comp Fn.continuous).aestronglyMeasurable.restrict).mul
          (((hν.aestronglyMeasurable.sub (hνn_bel n).aestronglyMeasurable).restrict).mul
            hdf_mem2.aestronglyMeasurable)
      refine (hdf_mem2.norm.const_mul (M_ψ * (2 * k))).mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hν.ae_norm_le,
        ae_restrict_of_ae (hνn_bel n).ae_norm_le] with z h1 h2
      rw [norm_mul, norm_mul]
      have hsub : ‖ν z - νn n z‖ ≤ 2 * k := by linarith [norm_sub_le (ν z) (νn n z)]
      have hmul := mul_le_mul (hψ_le (Fn z)) hsub (norm_nonneg _) hMψ_nn
      calc ‖ψ (Fn z)‖ * (‖ν z - νn n z‖ * ‖planarWirtingerDeriv f z‖)
          = (‖ψ (Fn z)‖ * ‖ν z - νn n z‖) * ‖planarWirtingerDeriv f z‖ := by ring
        _ ≤ (M_ψ * (2 * k)) * ‖planarWirtingerDeriv f z‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    have hexp_mem2 : MemLp (fun z ↦ Complex.exp (sn n z)) 2 (volume.restrict B) := by
      obtain ⟨Me, hMe⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
        (Complex.continuous_exp.comp (hsn_cont n)).continuousOn
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
      have hle : eLpNorm (fun z ↦ Complex.exp (sn n z)) 2 (volume.restrict B) ≤
          eLpNorm (fun _ : ℂ ↦ max Me 0) 2 (volume.restrict B) := by
        refine eLpNorm_mono_ae_real
          (Complex.continuous_exp.comp (hsn_cont n)).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        exact (hMe z (ball_subset_closedBall hz)).trans (le_max_left _ _)
      refine hle.trans_lt ?_
      rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
    have hcs := norm_integral_mul_le_eLpNorm_two hg_mem2 hexp_mem2
    have hMa_n : (eLpNorm (fun z ↦ Complex.exp (sn n z)) 2 (volume.restrict B)).toReal ≤ M_a :=
      hMa_bound (hνn_bel n) (hνn_supp n) (fun _ ↦ rfl) (hsn_cont n) (hFn_deriv n)
    have hvn_mem2 : MemLp (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) 2
        (volume.restrict B) := by
      have hmeas : AEStronglyMeasurable (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z)
          (volume.restrict B) :=
        ((hν.aestronglyMeasurable.sub (hνn_bel n).aestronglyMeasurable).restrict).mul
          hdf_mem2.aestronglyMeasurable
      refine (hdf_mem2.norm.const_mul (2 * k)).mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hν.ae_norm_le,
        ae_restrict_of_ae (hνn_bel n).ae_norm_le] with z h1 h2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (ν z) (νn n z)]) (norm_nonneg _)
    have hg_le : (eLpNorm (fun z ↦ ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z)) 2
        (volume.restrict B)).toReal ≤
        M_ψ * Real.sqrt (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2) := by
      have h1 : eLpNorm (fun z ↦ ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z)) 2
          (volume.restrict B) ≤
          ENNReal.ofReal M_ψ *
            eLpNorm (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) 2 (volume.restrict B) := by
        calc _ ≤ eLpNorm (M_ψ • fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) 2
              (volume.restrict B) := by
              refine eLpNorm_mono_ae hg_mem2.aestronglyMeasurable ?_
              filter_upwards with z
              rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hMψ_nn]
              exact mul_le_mul_of_nonneg_right (hψ_le (Fn z)) (norm_nonneg _)
          _ = ENNReal.ofReal M_ψ *
              eLpNorm (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) 2
                (volume.restrict B) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMψ_nn]
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvn_mem2.eLpNorm_lt_top.ne) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMψ_nn] at h2
      have hsq_eq : (eLpNorm (fun z ↦ (ν z - νn n z) * planarWirtingerDeriv f z) 2
          (volume.restrict B)).toReal =
          Real.sqrt (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2) := by
        have hint_sq : Integrable (fun z ↦ ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ (2 : ℝ))
            (volume.restrict B) :=
          (integrable_norm_rpow_iff hvn_mem2.aestronglyMeasurable
            (by norm_num) ENNReal.ofNat_ne_top).2 (by simpa using hvn_mem2)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hvn_mem2.aestronglyMeasurable, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
        have hlint : ∫⁻ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.rpow_two] using hint_sq)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr fun z ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
        rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (by norm_num), ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ sq_nonneg _) _)]
      rwa [hsq_eq] at h2
    calc ‖∫ z in B, ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z) *
            Complex.exp (sn n z)‖
        ≤ (eLpNorm (fun z ↦ ψ (Fn z) * ((ν z - νn n z) * planarWirtingerDeriv f z)) 2
            (volume.restrict B)).toReal *
          (eLpNorm (fun z ↦ Complex.exp (sn n z)) 2 (volume.restrict B)).toReal := hcs
      _ ≤ (M_ψ * Real.sqrt (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2)) * M_a :=
          mul_le_mul hg_le hMa_n ENNReal.toReal_nonneg
            (mul_nonneg hMψ_nn (Real.sqrt_nonneg _))
      _ = M_ψ * M_a * Real.sqrt (∫ z in B, ‖(ν z - νn n z) * planarWirtingerDeriv f z‖ ^ 2) := by
          ring
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' (hibp_n.mono fun _ h ↦ h.symm))

end Complex.AhlforsBers
