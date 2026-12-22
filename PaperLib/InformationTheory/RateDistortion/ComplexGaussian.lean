module

public import PaperLib.InformationTheory.KullbackLeibler.Tensorization
public import PaperLib.InformationTheory.RateDistortion.Gaussian
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.RateDistortion.GaussianExt
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Proper Complex Gaussian Rate-Distortion and Distortion-Rate Theorems

This module establishes the coordinate-splitting factorization of diagonal proper complex Gaussian
laws, the canonical unitary-diagonalized backward Gaussian test-channel coupling achieving the
reverse water-filling rate-distortion curve, and the exact closed-form information rate-distortion
and distortion-rate theorems for arbitrary proper complex Gaussian vectors under squared Euclidean
distortion.

## Main declarations

- `InformationTheory.properComplexGaussianMeasure_diagonal_eq_pi`: diagonal proper complex
  Gaussian laws split into independent real and imaginary Gaussian coordinates with variance
  `lam i / 2`.
- `InformationTheory.properComplexGaussianBackwardCoupling`,
  `InformationTheory.properComplexGaussianBackwardCoupling_def`,
  `InformationTheory.isProbabilityMeasure_properComplexGaussianBackwardCoupling`,
  `InformationTheory.fst_properComplexGaussianBackwardCoupling`,
  `InformationTheory.integrable_sq_sub_properComplexGaussianBackwardCoupling`,
  `InformationTheory.integral_sq_sub_properComplexGaussianBackwardCoupling`,
  `InformationTheory.mutualInfo_properComplexGaussianBackwardCoupling_zero_cov`,
  `InformationTheory.mutualInfo_properComplexGaussianBackwardCoupling`:
  canonical backward Gaussian test-channel coupling and its exact marginal, expected squared
  Euclidean distortion, and mutual information.
- `InformationTheory.infoRateDistortion_properComplexGaussianMeasure`: for any mean `m : ι → ℂ`,
  positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and `Dq > 0`,
  `infoRateDistortion (properComplexGaussianMeasure m C) (fun x y ↦ ∑ i, ‖x i - y i‖ ^ 2) Dq`
  equals `ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2)`.
- `InformationTheory.infoRateDistortion_properComplexGaussianMeasure_of_neg`: for `Dq < 0`, the
  information rate-distortion function is `⊤`.
- `InformationTheory.infoDistortionRate_properComplexGaussianMeasure`: for any `R ≥ 0` (in nats),
  `infoDistortionRate (properComplexGaussianMeasure m C) (fun x y ↦ ∑ i, ‖x i - y i‖ ^ 2) R`
  equals `gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2)`.

## References

* Mahdi Barzegar Khalilsarai, Yi Song, Tianyu Yang, Giuseppe Caire, *FDD Massive MIMO Channel
  Training Optimal Rate Distortion Bounds and the Efficiency of one-shot Schemes*,
  arXiv:2207.10591 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

section ComplexGaussianRD

private lemma complexGaussianRealCovariance_diagonal {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal (Sum.elim (fun i ↦ lam i / 2) (fun i ↦ lam i / 2)) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]

/-- **Diagonal proper complex Gaussian coordinate splitting**: under `∀ i, 0 ≤ lam i`, pushing
forward `properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (lam i : ℂ))` along
`TauCeti.complexToRealPi ι` produces the product of centered real Gaussian laws with variance
`lam i / 2` across both real and imaginary coordinates. -/
theorem properComplexGaussianMeasure_diagonal_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ))).map (TauCeti.complexToRealPi ι) =
      Measure.pi (Sum.elim (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
        (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦
    Complex.zero_le_real.mpr (hlam i)
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := TauCeti.Probability.complexGaussianRealCovariance D
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff D).mpr hD
  let P : Measure (EuclideanSpace ℝ (ι ⊕ ι)) := multivariateGaussian 0 S
  have hmap_euc :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D).map
          (TauCeti.complexToRealEuclidean ι) = P := by
    rw [TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  let X : (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℝ := fun k x ↦ x k
  have hX_meas : ∀ k, AEMeasurable (X k) P := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable).aemeasurable
  let L_equiv : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι ⊕ ι → ℝ) :=
    (EuclideanSpace.equiv (ι ⊕ ι) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hX_gauss : HasGaussianLaw (fun x ↦ (X · x)) P :=
    { isGaussian_map := by change IsGaussian (P.map L_equiv); infer_instance }
  have hcov : ∀ k l : ι ⊕ ι, k ≠ l → cov[X k, X l; P] = 0 := fun k l hkl ↦ by
    rw [covariance_eval_multivariateGaussian hS k l]
    dsimp only [S, D]
    rw [complexGaussianRealCovariance_diagonal, Matrix.diagonal_apply_ne _ hkl]
  have hind : iIndepFun X P := hX_gauss.iIndepFun_of_covariance_eq_zero hcov
  have hpi : P.map (fun x k ↦ X k x) = Measure.pi fun k ↦ P.map (X k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp hind
  have hmarg : (fun k : ι ⊕ ι ↦ P.map (X k)) =
      Sum.elim (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal)
        (fun i ↦ gaussianReal 0 (lam i / 2).toNNReal) := by
    funext k
    rw [(measurePreserving_eval_multivariateGaussian hS (μ := 0) (i := k)).map_eq]
    dsimp only [S, D]
    rw [complexGaussianRealCovariance_diagonal]
    cases k <;> simp
  have hpi_fn : ⇑(TauCeti.complexToRealPi ι) =
      ⇑(EuclideanSpace.equiv (ι ⊕ ι) ℝ) ∘ ⇑(TauCeti.complexToRealEuclidean ι) := by
    funext z
    ext k
    rcases k with i | i <;>
      simp [TauCeti.complexToRealPi_apply, TauCeti.complexToRealEuclidean_apply]
  have hcomp :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D).map
          (TauCeti.complexToRealPi ι) = P.map (fun x k ↦ X k x) := by
    rw [hpi_fn, ← Measure.map_map (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous.measurable
      (TauCeti.complexToRealEuclidean ι).continuous.measurable, hmap_euc]
    rfl
  rw [hcomp, hpi, hmarg]

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ ((∀ i, α i) × (∀ i, β i)) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def piProdMeasurableEquiv {ι : Type*} (α β : ι → Type*)
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] :
    (∀ i, α i × β i) ≃ᵐ ((∀ i, α i) × (∀ i, β i)) where
  toEquiv := piProdEquiv α β
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private lemma pi_map_eval_fun.{u, v} {ι : Type u} [Fintype ι] {X Y : ι → Type v}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : ∀ i, X i → Y i} (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun f i ↦ g i (f i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have hmeas : Measurable (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  have _ : IsProbabilityMeasure ((Measure.pi μ).map (fun f i ↦ g i (f i))) := inferInstance
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map (g i)) := fun _ ↦ inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : ∀ i, X i) (i : ι) ↦ g i (f i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ g i ⁻¹' s i := rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hg i) (hs i)]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (ρ : Measure (X₁ × X₂)) [IsProbabilityMeasure ρ] (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂) :
    mutualInfo (ρ.map (e₁.prodCongr e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = _
    rw [← Measure.map_map e₁.measurable measurable_fst, Measure.fst]
  have hsnd : (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable]
    change ρ.map (e₂ ∘ Prod.snd) = _
    rw [← Measure.map_map e₂.measurable measurable_snd, Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma coupling_transport_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂)
    (ρ : Measure (X₁ × X₂)) [IsProbabilityMeasure ρ] (hfst : ρ.fst = P)
    (hint : Integrable (fun z ↦ d₁ z.1 z.2) ρ) :
    let σ := ρ.map (e₁.prodCongr e₂)
    IsProbabilityMeasure σ ∧ σ.fst = P.map e₁ ∧ Integrable (fun z ↦ d₂ z.1 z.2) σ ∧
      (∫ z, d₂ z.1 z.2 ∂σ) = (∫ z, d₁ z.1 z.2 ∂ρ) ∧ mutualInfo σ = mutualInfo ρ := by
  dsimp only
  let σ := ρ.map (e₁.prodCongr e₂)
  have hσ_fst : σ.fst = P.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable]
    change ρ.map (e₁ ∘ Prod.fst) = _
    rw [← Measure.map_map e₁.measurable measurable_fst, ← Measure.fst, hfst]
  have hd_comp : (fun z : Y₁ × Y₂ ↦ d₂ z.1 z.2) ∘ ⇑(e₁.prodCongr e₂) =
      fun z : X₁ × X₂ ↦ d₁ z.1 z.2 := by
    ext ⟨x₁, x₂⟩
    exact hd x₁ x₂
  have hd₂' : Measurable fun z : Y₁ × Y₂ ↦ d₂ z.1 z.2 := hd₂
  have hint' : Integrable (fun z ↦ d₂ z.1 z.2) σ := by
    rw [integrable_map_measure hd₂'.aestronglyMeasurable
      (e₁.prodCongr e₂).measurable.aemeasurable, hd_comp]
    exact hint
  have hdist' : (∫ z, d₂ z.1 z.2 ∂σ) = (∫ z, d₁ z.1 z.2 ∂ρ) := by
    rw [integral_map (e₁.prodCongr e₂).measurable.aemeasurable hd₂'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ⟨x₁, x₂⟩ ↦ hd x₁ x₂)
  exact ⟨inferInstance, hσ_fst, hint', hdist', mutualInfo_map_measurableEquiv ρ e₁ e₂⟩

private lemma infoRateDistortion_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₁ : Measurable (Function.uncurry d₁)) (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂) (D : ℝ) :
    infoRateDistortion (P.map e₁) d₂ D = infoRateDistortion P d₁ D := by
  have hsymm : ∀ y₁ y₂, d₁ (e₁.symm y₁) (e₂.symm y₂) = d₂ y₁ y₂ := fun y₁ y₂ ↦
    (hd (e₁.symm y₁) (e₂.symm y₂)).symm.trans (by simp)
  rw [infoRateDistortion_def, infoRateDistortion_def]
  congr 1; ext r; constructor
  · rintro ⟨σ, hσ, hfst, hint, hle, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv (P.map e₁) e₁.symm e₂.symm hd₁ hsymm σ hfst hint
    rw [MeasurableEquiv.map_symm_map] at h2
    exact ⟨_, h1, h2, h3, h4.trans_le hle, h5.symm⟩
  · rintro ⟨ρ, hρ, hfst, hint, hle, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv P e₁ e₂ hd₂ hd ρ hfst hint
    exact ⟨_, h1, h2, h3, h4.trans_le hle, h5.symm⟩

private lemma infoDistortionRate_map_measurableEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure X₁) (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {d₁ : X₁ → X₂ → ℝ} {d₂ : Y₁ → Y₂ → ℝ}
    (hd₁ : Measurable (Function.uncurry d₁)) (hd₂ : Measurable (Function.uncurry d₂))
    (hd : ∀ x₁ x₂, d₂ (e₁ x₁) (e₂ x₂) = d₁ x₁ x₂) (R : ℝ) :
    infoDistortionRate (P.map e₁) d₂ R = infoDistortionRate P d₁ R := by
  have hsymm : ∀ y₁ y₂, d₁ (e₁.symm y₁) (e₂.symm y₂) = d₂ y₁ y₂ := fun y₁ y₂ ↦
    (hd (e₁.symm y₁) (e₂.symm y₂)).symm.trans (by simp)
  rw [infoDistortionRate_def, infoDistortionRate_def]
  congr 1; ext D; constructor
  · rintro ⟨σ, hσ, hfst, hint, hmi, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv (P.map e₁) e₁.symm e₂.symm hd₁ hsymm σ hfst hint
    rw [MeasurableEquiv.map_symm_map] at h2
    exact ⟨_, h1, h2, h3, h5 ▸ hmi, h4.symm⟩
  · rintro ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      coupling_transport_measurableEquiv P e₁ e₂ hd₂ hd ρ hfst hint
    exact ⟨_, h1, h2, h3, h5 ▸ hmi, h4.symm⟩

private lemma measurable_sum_norm_sq {ι : Type*} [Fintype ι] :
    Measurable (Function.uncurry fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)).norm.pow_const 2)

private lemma sum_norm_sq_eq_re_dotProduct {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (∑ i : ι, ‖w i‖ ^ 2) = (star w ⬝ᵥ w).re := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_norm_sq_mulVec_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (w : ι → ℂ) :
    (∑ i : ι, ‖(V *ᵥ w) i‖ ^ 2) = ∑ i : ι, ‖w i‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_dotProduct, sum_norm_sq_eq_re_dotProduct]
  congr 1
  calc
    star (V *ᵥ w) ⬝ᵥ (V *ᵥ w)
        = (star w ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ w) := by rw [Matrix.star_mulVec]
    _ = star w ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ w)) := (Matrix.dotProduct_mulVec (star w) Vᴴ (V *ᵥ w)).symm
    _ = star w ⬝ᵥ w := by rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

private lemma spectral_unitary_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∃ e : (ι → ℂ) ≃ᵐ (ι → ℂ),
      (∀ x y : ι → ℂ, (∑ i, ‖e x i - e y i‖ ^ 2) = ∑ i, ‖x i - y i‖ ^ 2) ∧
      (TauCeti.Probability.properComplexGaussianMeasure m C).map e =
        TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) := by
  let U := hC.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star (U : Matrix ι ι ℂ)
  have hV_conj : Vᴴ = (U : Matrix ι ι ℂ) := star_star (U : Matrix ι ι ℂ)
  have hVhV : Vᴴ * V = 1 := by
    rw [hV_conj]
    exact Unitary.coe_mul_star_self U
  have hVVh : V * Vᴴ = 1 := by
    rw [hV_conj]
    exact Unitary.coe_star_mul_self U
  have hVCV : V * C * Vᴴ = Matrix.diagonal fun i ↦ (hC.isHermitian.eigenvalues i : ℂ) := by
    have hdiag := hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, hV_conj, V, Function.comp_def]
      using hdiag
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    { toFun := fun z ↦ V *ᵥ z - V *ᵥ m
      invFun := fun w ↦ Vᴴ *ᵥ w + m
      left_inv := fun z ↦ by
        dsimp only
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hVhV, Matrix.one_mulVec, Matrix.one_mulVec, sub_add_cancel]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hVVh, Matrix.one_mulVec,
          add_sub_cancel_right]
      measurable_toFun :=
        ((LinearMap.continuous_of_finiteDimensional V.mulVecLin).measurable).sub measurable_const
      measurable_invFun :=
        ((LinearMap.continuous_of_finiteDimensional Vᴴ.mulVecLin).measurable).add measurable_const }
  refine ⟨e, fun x y ↦ ?_, ?_⟩
  · have hdiff : e x - e y = V *ᵥ (x - y) := by
      change (V *ᵥ x - V *ᵥ m) - (V *ᵥ y - V *ᵥ m) = V *ᵥ (x - y)
      ext i
      simp [Matrix.mulVec_sub]
    have hnorm : (∑ i, ‖e x i - e y i‖ ^ 2) = ∑ i, ‖(e x - e y) i‖ ^ 2 := rfl
    rw [hnorm, hdiff, sum_norm_sq_mulVec_unitary hVhV]
    rfl
  · have he_fn : (e : (ι → ℂ) → (ι → ℂ)) = fun z ↦ V *ᵥ z + (-V *ᵥ m) := by
      change (fun z ↦ V *ᵥ z - V *ᵥ m) = fun z ↦ V *ᵥ z + (-V *ᵥ m)
      ext z i
      simp [sub_eq_add_neg, Matrix.neg_mulVec]
    rw [he_fn, TauCeti.Probability.map_affine_properComplexGaussianMeasure m hC V (-V *ᵥ m),
      Matrix.neg_mulVec, add_neg_cancel, hVCV]

private lemma integral_sum_norm_sq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∫ z : ι → ℂ, ∑ i : ι, ‖z i‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      ∑ i : ι, lam i := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hlam i)
  have hint : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) D) := fun i ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 D i
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval :=
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hD i
  simpa [D] using hval

private lemma max_zero_log_add_amgm {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    max 0 (Real.log (L / (a + b))) ≤
      max 0 (2⁻¹ * Real.log ((L / 2) / a)) + max 0 (2⁻¹ * Real.log ((L / 2) / b)) := by
  have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hdiv : L ^ 2 / (a + b) ^ 2 ≤ L ^ 2 / (4 * a * b) :=
    div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) h4ab
  have hlog_sum :
      Real.log (L / (a + b)) ≤
        2⁻¹ * Real.log ((L / 2) / a) + 2⁻¹ * Real.log ((L / 2) / b) := by
    have hlhs : Real.log (L / (a + b)) = 2⁻¹ * Real.log (L ^ 2 / (a + b) ^ 2) := by
      rw [← div_pow, Real.log_pow, Nat.cast_ofNat]; ring
    have hrhs :
        2⁻¹ * Real.log ((L / 2) / a) + 2⁻¹ * Real.log ((L / 2) / b) =
          2⁻¹ * Real.log (L ^ 2 / (4 * a * b)) := by
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2
      field_simp [ha.ne', hb.ne']
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) (by positivity)
  refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
  exact hlog_sum.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private lemma kkt_waterfill_bound {L γ d : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hd : 0 < d) :
    max 0 (Real.log (L / γ)) - max 0 (Real.log (L / d)) ≤ (d - min γ L) / γ := by
  by_cases hLγ : L ≤ γ <;> by_cases hLd : L ≤ d
  · have h1 : Real.log (L / γ) ≤ 0 := Real.log_nonpos (div_pos hL hγ).le ((div_le_one hγ).mpr hLγ)
    have h2 : Real.log (L / d) ≤ 0 := Real.log_nonpos (div_pos hL hd).le ((div_le_one hd).mpr hLd)
    rw [max_eq_left h1, max_eq_left h2, sub_zero, min_eq_right hLγ]
    exact div_nonneg (sub_nonneg.mpr hLd) hγ.le
  · push Not at hLd
    have h1 : Real.log (L / γ) ≤ 0 := Real.log_nonpos (div_pos hL hγ).le ((div_le_one hγ).mpr hLγ)
    have h2 : 0 ≤ Real.log (L / d) := Real.log_nonneg ((one_le_div hd).mpr hLd.le)
    rw [max_eq_left h1, max_eq_right h2, zero_sub, ← Real.log_inv, inv_div, min_eq_right hLγ]
    have hlog : Real.log (d / L) ≤ d / L - 1 := Real.log_le_sub_one_of_pos (div_pos hd hL)
    have hsub : d / L - 1 = (d - L) / L := by field_simp [hL.ne']
    rw [hsub] at hlog
    have hneg : d - L ≤ 0 := sub_nonpos.mpr hLd.le
    have hcomp : (d - L) / L ≤ (d - L) / γ := by
      rw [div_le_div_iff₀ hL hγ]
      nlinarith
    exact hlog.trans hcomp
  · push Not at hLγ
    have h1 : 0 ≤ Real.log (L / γ) := Real.log_nonneg ((one_le_div hγ).mpr hLγ.le)
    have h2 : Real.log (L / d) ≤ 0 := Real.log_nonpos (div_pos hL hd).le ((div_le_one hd).mpr hLd)
    rw [max_eq_right h1, max_eq_left h2, sub_zero, min_eq_left hLγ.le]
    have hlog : Real.log (L / γ) ≤ L / γ - 1 := Real.log_le_sub_one_of_pos (div_pos hL hγ)
    have hsub : L / γ - 1 = (L - γ) / γ := by field_simp [hγ.ne']
    rw [hsub] at hlog
    exact hlog.trans (div_le_div_of_nonneg_right (by linarith) hγ.le)
  · push Not at hLγ hLd
    have h1 : 0 ≤ Real.log (L / γ) := Real.log_nonneg ((one_le_div hγ).mpr hLγ.le)
    have h2 : 0 ≤ Real.log (L / d) := Real.log_nonneg ((one_le_div hd).mpr hLd.le)
    rw [max_eq_right h1, max_eq_right h2, min_eq_left hLγ.le]
    have hdiff : Real.log (L / γ) - Real.log (L / d) = Real.log (d / γ) := by
      rw [← Real.log_div (div_pos hL hγ).ne' (div_pos hL hd).ne']
      congr 1
      field_simp [hL.ne', hγ.ne', hd.ne']
    rw [hdiff]
    have hlog : Real.log (d / γ) ≤ d / γ - 1 := Real.log_le_sub_one_of_pos (div_pos hd hγ)
    have hsub : d / γ - 1 = (d - γ) / γ := by field_simp [hγ.ne']
    exact hlog.trans_eq hsub

private lemma gaussianRateDistortion_eq_sum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Dq : ℝ} (hDq0 : 0 < Dq) (hDq : Dq < ∑ i, lam i) :
    gaussianRateDistortion lam Dq * Real.log 2 =
      ∑ i : ι, max 0 (Real.log (lam i / reverseWaterfillLevel lam Dq)) := by
  have hγ : 0 < reverseWaterfillLevel lam Dq := reverseWaterfillLevel_pos hlam hDq0 hDq
  rw [gaussianRateDistortion_def, reverseWaterfillRate_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [max_mul_of_nonneg (0 : ℝ) _ (Real.log_pos one_lt_two).le, zero_mul, Real.logb,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private lemma sum_subtype_pos_eq {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i : { i : ι // 0 < lam i }, f (lam i.val)) = ∑ i : ι, f (lam i) := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
    (fun i ↦ by simp) (fun i ↦ f (lam i)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
    rw [h0, hf0]

private def unitaryMulVecEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) : (ι → ℂ) ≃ᵐ (ι → ℂ) where
  toFun z := U *ᵥ z
  invFun z := Uᴴ *ᵥ z
  left_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₂, Matrix.one_mulVec]
  right_inv z := by dsimp only; rw [Matrix.mulVec_mulVec, hU₁, Matrix.one_mulVec]
  measurable_toFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable
  measurable_invFun := (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).measurable

private lemma continuous_backwardPush {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) :
    Continuous (fun z : (ι ⊕ ι) → ℂ ↦
      (U *ᵥ (fun i ↦ z (Sum.inl i) + z (Sum.inr i)), U *ᵥ (fun i ↦ z (Sum.inl i)))) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply (Sum.inl j)).add (continuous_apply (Sum.inr j)))
  · exact continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply (Sum.inl j))

private lemma continuous_diagBackwardPush {ι : Type*} :
    Continuous (fun z : (ι ⊕ ι) → ℂ ↦
      (fun i : ι ↦ z (Sum.inl i) + z (Sum.inr i), fun i : ι ↦ z (Sum.inl i))) :=
  (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).add (continuous_apply (Sum.inr i))).prodMk
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i))

private lemma posSemidef_backwardBlockCov {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (γ : ℝ) :
    (Matrix.diagonal (Sum.elim
      (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
      (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ)))).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun s ↦ ?_
  rcases s with i | i
  · exact Complex.zero_le_real.mpr (le_max_left 0 _)
  · exact Complex.zero_le_real.mpr (le_min (le_max_left 0 _) (le_max_left 0 _))

private def diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (γ : ℝ) : Measure ((ι → ℂ) × (ι → ℂ)) :=
  (TauCeti.Probability.properComplexGaussianMeasure 0
    (Matrix.diagonal (Sum.elim
      (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
      (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ))))).map
    (fun z ↦ (fun i ↦ z (Sum.inl i) + z (Sum.inr i), fun i ↦ z (Sum.inl i)))

private lemma isProbabilityMeasure_diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (γ : ℝ) : IsProbabilityMeasure (diagonalBackwardCoupling lam γ) :=
  (Measure.isProbabilityMeasure_map_iff continuous_diagBackwardPush.measurable.aemeasurable).mpr
    inferInstance

private lemma fst_diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {γ : ℝ} (hγ : 0 ≤ γ) :
    (diagonalBackwardCoupling lam γ).fst =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun i ↦ (lam i : ℂ)) := by
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
    (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
    (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ)))
  let L_fst : Matrix ι (ι ⊕ ι) ℂ :=
    fun i s ↦ Sum.elim ((1 : Matrix ι ι ℂ) i) ((1 : Matrix ι ι ℂ) i) s
  have hL_fst : ∀ z : (ι ⊕ ι) → ℂ, (fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = L_fst *ᵥ z := by
    intro z; ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L_fst, Matrix.one_apply]
  have hcov : L_fst * C_big * L_fstᴴ = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
    have hsum : ∀ k : ι,
        ((max 0 (lam k - γ) : ℝ) : ℂ) + ((min (max 0 γ) (max 0 (lam k)) : ℝ) : ℂ) =
          (lam k : ℂ) := fun k ↦ by
      rw [← Complex.ofReal_add]; congr 1
      rw [max_eq_right hγ, max_eq_right (hlam k)]
      rcases le_or_gt (lam k) γ with hle | hlt
      · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_right hle, zero_add]
      · rw [max_eq_right (sub_nonneg.mpr hlt.le), min_eq_left hlt.le]; ring
    have hLC : ∀ i s, (L_fst * C_big) i s = L_fst i s *
        Sum.elim (fun k ↦ ((max 0 (lam k - γ) : ℝ) : ℂ))
          (fun k ↦ ((min (max 0 γ) (max 0 (lam k)) : ℝ) : ℂ)) s := fun i s ↦ by
      simp [C_big, Matrix.mul_apply, Matrix.diagonal_apply]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hLC, Matrix.conjTranspose_apply]
    simp only [L_fst, Matrix.diagonal_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases hij : i = j
    · subst hij; simpa using hsum i
    · simp [hij]
  rw [diagonalBackwardCoupling, Measure.fst,
    Measure.map_map measurable_fst continuous_diagBackwardPush.measurable]
  change (TauCeti.Probability.properComplexGaussianMeasure 0 C_big).map
    (fun z ↦ fun i ↦ z (Sum.inl i) + z (Sum.inr i)) = _
  rw [show (fun z : (ι ⊕ ι) → ℂ ↦ fun i ↦ z (Sum.inl i) + z (Sum.inr i)) =
      (fun z ↦ L_fst *ᵥ z) from funext hL_fst, ← hcov]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : (ι ⊕ ι) → ℂ)
    (posSemidef_backwardBlockCov lam γ) L_fst 0
  simpa only [Matrix.mulVec_zero, add_zero] using haff

private lemma integrable_sq_sub_diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (γ : ℝ) :
    Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2)
      (diagonalBackwardCoupling lam γ) := by
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
    (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
    (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ)))
  rw [diagonalBackwardCoupling, integrable_map_measure (by fun_prop)
    continuous_diagBackwardPush.measurable.aemeasurable]
  have hpt : (fun z : (ι ⊕ ι) → ℂ ↦
        ∑ i : ι, ‖(z (Sum.inl i) + z (Sum.inr i)) - z (Sum.inl i)‖ ^ 2) =
      fun z ↦ ∑ i : ι, ‖z (Sum.inr i) - (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)‖ ^ 2 := by
    ext z; simp
  change Integrable (fun z : (ι ⊕ ι) → ℂ ↦
      ∑ i : ι, ‖(z (Sum.inl i) + z (Sum.inr i)) - z (Sum.inl i)‖ ^ 2) _
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C_big (Sum.inr i)

private lemma integral_sq_sub_diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (γ : ℝ) :
    ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 ∂diagonalBackwardCoupling lam γ =
      ∑ i : ι, min (max 0 γ) (lam i) := by
  let C_big : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.diagonal (Sum.elim
    (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
    (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ)))
  have hC_big : C_big.PosSemidef := posSemidef_backwardBlockCov lam γ
  rw [diagonalBackwardCoupling, integral_map continuous_diagBackwardPush.measurable.aemeasurable
    (by fun_prop)]
  have hpt : (fun z : (ι ⊕ ι) → ℂ ↦
        ∑ i : ι, ‖(z (Sum.inl i) + z (Sum.inr i)) - z (Sum.inl i)‖ ^ 2) =
      fun z ↦ ∑ i : ι, ‖z (Sum.inr i) - (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)‖ ^ 2 := by
    ext z; simp
  change ∫ z : (ι ⊕ ι) → ℂ,
      ∑ i : ι, ‖(z (Sum.inl i) + z (Sum.inr i)) - z (Sum.inl i)‖ ^ 2 ∂_ = _
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C_big
      (Sum.inr i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC_big
    (Sum.inr i)]
  simp [C_big, max_eq_right (hlam i)]

private def splitPairEquiv (ι : Type*) : (((ι ⊕ ι) ⊕ (ι ⊕ ι)) → ℝ) ≃ᵐ (ι ⊕ ι → ℝ × ℝ) where
  toFun u := Sum.elim
    (fun i ↦ (u (Sum.inl (Sum.inl i)), u (Sum.inl (Sum.inr i))))
    (fun i ↦ (u (Sum.inr (Sum.inl i)), u (Sum.inr (Sum.inr i))))
  invFun f := Sum.elim
    (Sum.elim (fun i ↦ (f (Sum.inl i)).1) (fun i ↦ (f (Sum.inl i)).2))
    (Sum.elim (fun i ↦ (f (Sum.inr i)).1) (fun i ↦ (f (Sum.inr i)).2))
  left_inv u := by ext s; rcases s with (i | i) | (i | i) <;> rfl
  right_inv f := by funext k; rcases k with i | i <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun k ↦ by
    rcases k with i | i <;> exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun s ↦ by
    rcases s with (i | i) | (i | i)
    · exact measurable_fst.comp (measurable_pi_apply (Sum.inl i))
    · exact measurable_snd.comp (measurable_pi_apply (Sum.inl i))
    · exact measurable_fst.comp (measurable_pi_apply (Sum.inr i))
    · exact measurable_snd.comp (measurable_pi_apply (Sum.inr i))

private lemma mutualInfo_diagonalBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {γ : ℝ} (hγ : 0 < γ) :
    mutualInfo (diagonalBackwardCoupling lam γ) =
      ENNReal.ofReal (reverseWaterfillRate lam γ * Real.log 2) := by
  have _ : IsProbabilityMeasure (diagonalBackwardCoupling lam γ) :=
    isProbabilityMeasure_diagonalBackwardCoupling lam γ
  let a : ι → ℝ := fun i ↦ max 0 (lam i - γ)
  let b : ι → ℝ := fun i ↦ min (max 0 γ) (max 0 (lam i))
  have ha : ∀ i, 0 ≤ a i := fun i ↦ le_max_left 0 _
  have hb : ∀ i, 0 ≤ b i := fun i ↦ le_min (le_max_left 0 _) (le_max_left 0 _)
  let ab : ι ⊕ ι → ℝ := Sum.elim a b
  have hab : ∀ s, 0 ≤ ab s := by
    rintro (i | i)
    · exact ha i
    · exact hb i
  let μ₁ : ι ⊕ ι → Measure ℝ := Sum.elim
    (fun i ↦ gaussianReal 0 (a i / 2).toNNReal) (fun i ↦ gaussianReal 0 (a i / 2).toNNReal)
  let μ₂ : ι ⊕ ι → Measure ℝ := Sum.elim
    (fun i ↦ gaussianReal 0 (b i / 2).toNNReal) (fun i ↦ gaussianReal 0 (b i / 2).toNNReal)
  have hμ₁ : ∀ k, IsProbabilityMeasure (μ₁ k) := by rintro (i | i) <;> dsimp [μ₁] <;> infer_instance
  have hμ₂ : ∀ k, IsProbabilityMeasure (μ₂ k) := by rintro (i | i) <;> dsimp [μ₂] <;> infer_instance
  let σ : ι ⊕ ι → Measure (ℝ × ℝ) := fun k ↦
    ((μ₁ k).prod (μ₂ k)).map fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)
  have hadd_meas : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := by fun_prop
  have hσ : ∀ k, IsProbabilityMeasure (σ k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff hadd_meas.aemeasurable).mpr inferInstance
  let eC : (ι → ℂ) ≃ᵐ (ι ⊕ ι → ℝ) := (TauCeti.complexToRealPi ι).toHomeomorph.toMeasurableEquiv
  let eP := piProdMeasurableEquiv (fun _ : ι ⊕ ι ↦ ℝ) (fun _ : ι ⊕ ι ↦ ℝ)
  let ν_full : (ι ⊕ ι) ⊕ (ι ⊕ ι) → Measure ℝ :=
    Sum.elim (fun s ↦ gaussianReal 0 (ab s / 2).toNNReal)
      (fun s ↦ gaussianReal 0 (ab s / 2).toNNReal)
  have hν_full : ∀ s, IsProbabilityMeasure (ν_full s) := by
    rintro (s | s) <;> dsimp [ν_full] <;> infer_instance
  have hmap_pair : (Measure.pi ν_full).map (splitPairEquiv ι) =
      Measure.pi fun k ↦ (μ₁ k).prod (μ₂ k) := by
    have hsymm : (Measure.pi fun k ↦ (μ₁ k).prod (μ₂ k)).map (splitPairEquiv ι).symm =
        Measure.pi ν_full := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply (splitPairEquiv ι).symm.measurable (MeasurableSet.univ_pi ht)]
      have hpre : (splitPairEquiv ι).symm ⁻¹' Set.pi Set.univ t =
          Set.pi Set.univ (Sum.elim
            (fun i ↦ t (Sum.inl (Sum.inl i)) ×ˢ t (Sum.inl (Sum.inr i)))
            (fun i ↦ t (Sum.inr (Sum.inl i)) ×ˢ t (Sum.inr (Sum.inr i)))) := by
        ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
        refine ⟨fun h k ↦ ?_, fun h s ↦ ?_⟩
        · rcases k with i | i
          · exact ⟨h (Sum.inl (Sum.inl i)), h (Sum.inl (Sum.inr i))⟩
          · exact ⟨h (Sum.inr (Sum.inl i)), h (Sum.inr (Sum.inr i))⟩
        · rcases s with (i | i) | (i | i)
          · exact (h (Sum.inl i)).1
          · exact (h (Sum.inl i)).2
          · exact (h (Sum.inr i)).1
          · exact (h (Sum.inr i)).2
      rw [hpre, Measure.pi_pi]
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Measure.prod_prod,
        Finset.prod_mul_distrib]
      rfl
    rw [← hsymm, Measure.map_map (splitPairEquiv ι).measurable (splitPairEquiv ι).symm.measurable]
    simp
  have hsplit_eq : (diagonalBackwardCoupling lam γ).map (eC.prodCongr eC) =
      (Measure.pi σ).map fun f : ι ⊕ ι → ℝ × ℝ ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2) := by
    have hpi_eq : (diagonalBackwardCoupling lam γ).map ((eC.prodCongr eC).trans eP.symm) =
        Measure.pi σ := by
      rw [diagonalBackwardCoupling, Measure.map_map ((eC.prodCongr eC).trans eP.symm).measurable
        continuous_diagBackwardPush.measurable]
      have hcomp :
          ⇑((eC.prodCongr eC).trans eP.symm) ∘
              (fun z : (ι ⊕ ι) → ℂ ↦
                (fun i ↦ z (Sum.inl i) + z (Sum.inr i), fun i ↦ z (Sum.inl i))) =
            (fun f : ι ⊕ ι → ℝ × ℝ ↦ fun k ↦ ((f k).1 + (f k).2, (f k).1)) ∘
              ⇑(splitPairEquiv ι) ∘ ⇑(TauCeti.complexToRealPi (ι ⊕ ι)) := by
        funext z k
        rcases k with i | i
        · exact Prod.ext
            (by
              change (TauCeti.complexToRealPi ι
                  (fun i ↦ z (Sum.inl i) + z (Sum.inr i))) (Sum.inl i) =
                (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inl (Sum.inl i)) +
                  (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inl (Sum.inr i))
              simp [TauCeti.complexToRealPi_apply])
            (by
              change (TauCeti.complexToRealPi ι (fun i ↦ z (Sum.inl i))) (Sum.inl i) =
                (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inl (Sum.inl i))
              simp [TauCeti.complexToRealPi_apply])
        · exact Prod.ext
            (by
              change (TauCeti.complexToRealPi ι
                  (fun i ↦ z (Sum.inl i) + z (Sum.inr i))) (Sum.inr i) =
                (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inr (Sum.inl i)) +
                  (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inr (Sum.inr i))
              simp [TauCeti.complexToRealPi_apply])
            (by
              change (TauCeti.complexToRealPi ι (fun i ↦ z (Sum.inl i))) (Sum.inr i) =
                (TauCeti.complexToRealPi (ι ⊕ ι) z) (Sum.inr (Sum.inl i))
              simp [TauCeti.complexToRealPi_apply])
      have hCbig_eq : (Matrix.diagonal (Sum.elim
          (fun i ↦ ((max 0 (lam i - γ) : ℝ) : ℂ))
          (fun i ↦ ((min (max 0 γ) (max 0 (lam i)) : ℝ) : ℂ)))) =
          Matrix.diagonal fun s : ι ⊕ ι ↦ (ab s : ℂ) := by
        congr 1; ext s; rcases s with i | i <;> rfl
      have hadd_pi : Measurable (fun f : ι ⊕ ι → ℝ × ℝ ↦ fun k ↦ ((f k).1 + (f k).2, (f k).1)) :=
        measurable_pi_iff.mpr fun k ↦ hadd_meas.comp (measurable_pi_apply k)
      rw [hcomp, hCbig_eq,
        ← Measure.map_map hadd_pi
          ((splitPairEquiv ι).measurable.comp
            (TauCeti.complexToRealPi (ι ⊕ ι)).continuous.measurable),
        ← Measure.map_map (splitPairEquiv ι).measurable
          (TauCeti.complexToRealPi (ι ⊕ ι)).continuous.measurable,
        properComplexGaussianMeasure_diagonal_eq_pi hab, hmap_pair,
        pi_map_eval_fun (fun k ↦ (μ₁ k).prod (μ₂ k)) (fun _ ↦ hadd_meas)]
    have h2 := congrArg (Measure.map eP) hpi_eq
    rw [Measure.map_map eP.measurable ((eC.prodCongr eC).trans eP.symm).measurable] at h2
    have hcancel : ⇑eP ∘ ⇑((eC.prodCongr eC).trans eP.symm) = ⇑(eC.prodCongr eC) := by
      funext p; exact eP.apply_symm_apply ((eC.prodCongr eC) p)
    rw [hcancel] at h2
    exact h2
  rw [← mutualInfo_map_measurableEquiv (diagonalBackwardCoupling lam γ) eC eC, hsplit_eq,
    mutualInfo_pi_couplings σ]
  have hmi_coord : ∀ i : ι,
      mutualInfo (σ (Sum.inl i)) = ENNReal.ofReal (2⁻¹ * max 0 (Real.log (lam i / γ))) ∧
      mutualInfo (σ (Sum.inr i)) = ENNReal.ofReal (2⁻¹ * max 0 (Real.log (lam i / γ))) := by
    intro i
    have heq : σ (Sum.inl i) = σ (Sum.inr i) := rfl
    suffices h : mutualInfo (σ (Sum.inl i)) =
        ENNReal.ofReal (2⁻¹ * max 0 (Real.log (lam i / γ))) by exact ⟨h, heq ▸ h⟩
    rcases eq_or_lt_of_le (hlam i) with h0 | hpos
    · have ha0 : a i = 0 := by simp [a, ← h0, hγ.le]
      have hb0 : b i = 0 := by simp [b, ← h0, hγ.le]
      have hσ0 : σ (Sum.inl i) = (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ)) := by
        simp only [σ, μ₁, μ₂, Sum.elim_inl, ha0, hb0, zero_div, Real.toNNReal_zero,
          gaussianReal_zero_var, Measure.dirac_prod_dirac, Measure.map_dirac' hadd_meas, add_zero]
      rw [hσ0, mutualInfo_prod, ← h0, zero_div, Real.log_zero, max_self, mul_zero,
        ENNReal.ofReal_zero]
    · have hb_eq : b i = min γ (lam i) := by
        simp [b, max_eq_right hγ.le, max_eq_right hpos.le]
      have hb_pos : 0 < b i := hb_eq ▸ lt_min hγ hpos
      have hd_ne : (b i / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (half_pos hb_pos)).ne'
      have hab_sum : a i + b i = lam i := by
        rw [hb_eq]
        rcases le_or_gt (lam i) γ with hle | hlt
        · rw [show a i = 0 from max_eq_left (sub_nonpos.mpr hle), min_eq_right hle, zero_add]
        · rw [show a i = lam i - γ from max_eq_right (sub_nonneg.mpr hlt.le), min_eq_left hlt.le]
          ring
      have hmi_eq := RateDistortion.mutualInfo_gaussianReal_backwardCoupling 0
        (a i / 2).toNNReal hd_ne
      change mutualInfo (((gaussianReal 0 (a i / 2).toNNReal).prod
        (gaussianReal 0 (b i / 2).toNNReal)).map fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) = _
      rw [hmi_eq]
      congr 1
      have hnum : ((((a i / 2).toNNReal + (b i / 2).toNNReal : ℝ≥0) : ℝ)) = lam i / 2 := by
        push_cast
        rw [Real.coe_toNNReal _ (div_nonneg (ha i) zero_lt_two.le),
          Real.coe_toNNReal _ (div_nonneg (hb i) zero_lt_two.le), ← add_div, hab_sum]
      have hden : (((b i / 2).toNNReal : ℝ)) = min γ (lam i) / 2 := by
        rw [Real.coe_toNNReal _ (div_nonneg (hb i) zero_lt_two.le), hb_eq]
      rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      rcases le_or_gt (lam i) γ with hle | hlt
      · rw [min_eq_right hle, div_self hpos.ne', Real.log_one,
          max_eq_left (Real.log_nonpos (div_nonneg hpos.le hγ.le) ((div_le_one hγ).mpr hle))]
      · rw [min_eq_left hlt.le, max_eq_right (Real.log_nonneg ((one_le_div hγ).mpr hlt.le))]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [reverseWaterfillRate_def, Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (le_max_left 0 _) hlog2.le]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hmi_coord i).1, (hmi_coord i).2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [max_mul_of_nonneg (0 : ℝ) _ hlog2.le, zero_mul, Real.logb, div_mul_cancel₀ _ hlog2.ne']
  ring

/-- Canonical backward Gaussian test-channel coupling on `(ι → ℂ) × (ι → ℂ)` at water-filling
level `γ` for a positive-semidefinite Hermitian covariance matrix `C` (defaulting to
`Measure.dirac (0, 0)` when `¬ C.PosSemidef`). -/
@[expose] def properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (γ : ℝ) : Measure ((ι → ℂ) × (ι → ℂ)) :=
  @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
    (fun hC ↦
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal (Sum.elim
          (fun i ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
          (fun i ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ))))).map
        (fun z ↦
          ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
              (fun i ↦ z (Sum.inl i) + z (Sum.inr i)),
            (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
              (fun i ↦ z (Sum.inl i)))))
    (fun _ ↦ Measure.dirac (0, 0))

/-- Definitional unfolding of `properComplexGaussianBackwardCoupling`. -/
lemma properComplexGaussianBackwardCoupling_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (γ : ℝ) :
    properComplexGaussianBackwardCoupling C γ =
      @dite (Measure ((ι → ℂ) × (ι → ℂ))) C.PosSemidef (Classical.propDecidable _)
        (fun hC ↦
          (TauCeti.Probability.properComplexGaussianMeasure 0
            (Matrix.diagonal (Sum.elim
              (fun i ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
              (fun i ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ))))).map
            (fun z ↦
              ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
                  (fun i ↦ z (Sum.inl i) + z (Sum.inr i)),
                (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
                  (fun i ↦ z (Sum.inl i)))))
        (fun _ ↦ Measure.dirac (0, 0)) := rfl

/-- `properComplexGaussianBackwardCoupling C γ` is always a probability measure. -/
instance isProbabilityMeasure_properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (γ : ℝ) :
    IsProbabilityMeasure (properComplexGaussianBackwardCoupling C γ) := by
  rw [properComplexGaussianBackwardCoupling_def]; split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff
      (continuous_backwardPush _).measurable.aemeasurable).mpr inferInstance
  · infer_instance

private lemma properComplexGaussianBackwardCoupling_eq_map_diagonal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (γ : ℝ) :
    let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
    let eU := unitaryMulVecEquiv U (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary)
      (Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary)
    properComplexGaussianBackwardCoupling C γ =
      (diagonalBackwardCoupling hC.isHermitian.eigenvalues γ).map (eU.prodCongr eU) := by
  dsimp only
  rw [properComplexGaussianBackwardCoupling_def, dite_eq_left hC,
    diagonalBackwardCoupling, Measure.map_map (unitaryMulVecEquiv _ _ _ |>.prodCongr _).measurable
      continuous_diagBackwardPush.measurable]
  rfl

/-- First marginal of `properComplexGaussianBackwardCoupling C γ` equals
`properComplexGaussianMeasure 0 C` whenever `C.PosSemidef` and `0 ≤ γ`. -/
theorem fst_properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (properComplexGaussianBackwardCoupling C γ).fst =
      TauCeti.Probability.properComplexGaussianMeasure 0 C := by
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  let eU := unitaryMulVecEquiv U (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary)
  rw [properComplexGaussianBackwardCoupling_eq_map_diagonal hC γ, Measure.fst,
    Measure.map_map measurable_fst (eU.prodCongr eU).measurable]
  change (diagonalBackwardCoupling hC.isHermitian.eigenvalues γ).map (eU ∘ Prod.fst) = _
  rw [← Measure.map_map eU.measurable measurable_fst, ← Measure.fst,
    fst_diagonalBackwardCoupling hC.eigenvalues_nonneg hγ]
  have hD : (Matrix.diagonal fun i : ι ↦ (hC.isHermitian.eigenvalues i : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hC.eigenvalues_nonneg i)
  have hspec : U * (Matrix.diagonal fun i : ι ↦ (hC.isHermitian.eigenvalues i : ℂ)) * Uᴴ = C := by
    have hs := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs.symm
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hD U 0
  change (TauCeti.Probability.properComplexGaussianMeasure 0 _).map (fun z ↦ U *ᵥ z) = _
  simpa only [Matrix.mulVec_zero, add_zero, hspec] using haff

/-- Total squared Euclidean error `∑ i, ‖p.1 i - p.2 i‖ ^ 2` is integrable under
`properComplexGaussianBackwardCoupling C γ`. -/
theorem integrable_sq_sub_properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℂ) (γ : ℝ) :
    Integrable (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2)
      (properComplexGaussianBackwardCoupling C γ) := by
  by_cases hC : C.PosSemidef
  · let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
    have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
    let eU := unitaryMulVecEquiv U (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary) hU₂
    rw [properComplexGaussianBackwardCoupling_eq_map_diagonal hC γ,
      integrable_map_measure (by fun_prop) (eU.prodCongr eU).measurable.aemeasurable]
    refine (integrable_sq_sub_diagonalBackwardCoupling hC.isHermitian.eigenvalues γ).congr
      (ae_of_all _ fun p ↦ ?_)
    change ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 = ∑ i : ι, ‖(U *ᵥ p.1) i - (U *ᵥ p.2) i‖ ^ 2
    have hsub : ∀ i, (U *ᵥ p.1) i - (U *ᵥ p.2) i = (U *ᵥ (p.1 - p.2)) i := fun i ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    simp_rw [hsub, sum_norm_sq_mulVec_unitary hU₂, Pi.sub_apply]
  · rw [properComplexGaussianBackwardCoupling_def, dite_eq_right hC]
    exact integrable_dirac (by norm_num)

/-- Expected squared Euclidean distortion under `properComplexGaussianBackwardCoupling C γ` equals
`∑ i, min (max 0 γ) (hC.isHermitian.eigenvalues i)`. -/
theorem integral_sq_sub_properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (γ : ℝ) :
    ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2
        ∂properComplexGaussianBackwardCoupling C γ =
      ∑ i : ι, min (max 0 γ) (hC.isHermitian.eigenvalues i) := by
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  have hU₂ : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  let eU := unitaryMulVecEquiv U (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary) hU₂
  rw [properComplexGaussianBackwardCoupling_eq_map_diagonal hC γ,
    integral_map (eU.prodCongr eU).measurable.aemeasurable (by fun_prop)]
  have hpt : (fun p : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖(U *ᵥ p.1) i - (U *ᵥ p.2) i‖ ^ 2) =
      fun p ↦ ∑ i : ι, ‖p.1 i - p.2 i‖ ^ 2 := by
    ext p
    have hsub : ∀ i, (U *ᵥ p.1) i - (U *ᵥ p.2) i = (U *ᵥ (p.1 - p.2)) i := fun i ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    simp_rw [hsub, sum_norm_sq_mulVec_unitary hU₂, Pi.sub_apply]
  change ∫ p : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖(U *ᵥ p.1) i - (U *ᵥ p.2) i‖ ^ 2 ∂_ = _
  rw [hpt]
  exact integral_sq_sub_diagonalBackwardCoupling hC.eigenvalues_nonneg γ

/-- Mutual information of `properComplexGaussianBackwardCoupling 0 γ` vanishes for `0 ≤ γ`. -/
theorem mutualInfo_properComplexGaussianBackwardCoupling_zero_cov {ι : Type*} [Fintype ι]
    [DecidableEq ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    mutualInfo (properComplexGaussianBackwardCoupling (0 : Matrix ι ι ℂ) γ) = 0 := by
  have hC : (0 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.zero
  have heig : ∀ i : ι, hC.isHermitian.eigenvalues i = 0 := fun i ↦ by
    simpa using (Matrix.PosSemidef.zero (n := ι) (R := ℂ)).isHermitian.eigenvalues_eq i
  have hC_big : (Matrix.diagonal (Sum.elim
      (fun i : ι ↦ ((max 0 (hC.isHermitian.eigenvalues i - γ) : ℝ) : ℂ))
      (fun i : ι ↦ ((min (max 0 γ) (max 0 (hC.isHermitian.eigenvalues i)) : ℝ) : ℂ)))) = 0 := by
    ext s t; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hst
    · rcases s with i | i <;> simp [heig i, hγ]
    · rfl
  rw [properComplexGaussianBackwardCoupling_def, dite_eq_left hC, hC_big,
    TauCeti.Probability.properComplexGaussianMeasure_zero,
    Measure.map_dirac' (continuous_backwardPush _).measurable]
  have h0 : ((hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
        (fun i ↦ (0 : (ι ⊕ ι) → ℂ) (Sum.inl i) + (0 : (ι ⊕ ι) → ℂ) (Sum.inr i)),
      (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
        (fun i ↦ (0 : (ι ⊕ ι) → ℂ) (Sum.inl i))) = ((0 : ι → ℂ), (0 : ι → ℂ)) :=
    Prod.ext (by ext i; simp [Matrix.mulVec]) (by ext i; simp [Matrix.mulVec])
  rw [h0, ← Measure.dirac_prod_dirac]
  exact mutualInfo_prod _ _

/-- **Exact mutual information of the canonical level-`γ` backward coupling**: for any
`C.PosSemidef` and `0 < γ`, `mutualInfo (properComplexGaussianBackwardCoupling C γ)` equals
`ENNReal.ofReal (reverseWaterfillRate hC.isHermitian.eigenvalues γ * Real.log 2)`. -/
theorem mutualInfo_properComplexGaussianBackwardCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    mutualInfo (properComplexGaussianBackwardCoupling C γ) =
      ENNReal.ofReal (reverseWaterfillRate hC.isHermitian.eigenvalues γ * Real.log 2) := by
  let U : Matrix ι ι ℂ := hC.isHermitian.eigenvectorUnitary
  let eU := unitaryMulVecEquiv U (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary)
  have _ : IsProbabilityMeasure (diagonalBackwardCoupling hC.isHermitian.eigenvalues γ) :=
    isProbabilityMeasure_diagonalBackwardCoupling hC.isHermitian.eigenvalues γ
  rw [properComplexGaussianBackwardCoupling_eq_map_diagonal hC γ,
    mutualInfo_map_measurableEquiv _ eU eU]
  exact mutualInfo_diagonalBackwardCoupling hC.eigenvalues_nonneg hγ

private lemma infoRateDistortion_diagonal_achievability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq) (hDq_lt : Dq < ∑ i, lam i) :
    infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)))
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq ≤
      ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) := by
  classical
  let ιPos := { i : ι // 0 < lam i }
  have hιPos : Nonempty ιPos := by
    by_contra hempty
    have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam i)
    simp [hzero] at hDq_lt
    linarith
  let lamPos : ιPos → ℝ := fun i ↦ lam i.val
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.property
  have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i := sum_subtype_pos_eq hlam id rfl
  have hDq_pos_lt : Dq < ∑ i : ιPos, lamPos i := hsum_pos ▸ hDq_lt
  have hγ_eq : reverseWaterfillLevel lam Dq = reverseWaterfillLevel lamPos Dq :=
    (reverseWaterfillLevel_subtype_pos hlam Dq).symm
  let γ : ℝ := reverseWaterfillLevel lam Dq
  have hγ_pos : 0 < γ := by
    change 0 < reverseWaterfillLevel lam Dq
    rw [hγ_eq]
    exact reverseWaterfillLevel_pos hlamPos hDq hDq_pos_lt
  have hdist_eq : ∑ i : ι, min (max 0 γ) (lam i) = Dq := by
    simp_rw [max_eq_right hγ_pos.le]
    rw [← reverseWaterfillDist_def, ← reverseWaterfillDist_subtype_pos hlam hγ_pos.le]
    change reverseWaterfillDist lamPos γ = Dq
    rw [show γ = reverseWaterfillLevel lamPos Dq from hγ_eq]
    exact reverseWaterfillDist_reverseWaterfillLevel hlamPos hDq.le hDq_pos_lt
  rw [infoRateDistortion_def, gaussianRateDistortion_def]
  exact sInf_le ⟨diagonalBackwardCoupling lam γ,
    isProbabilityMeasure_diagonalBackwardCoupling lam γ,
    fst_diagonalBackwardCoupling hlam hγ_pos.le,
    integrable_sq_sub_diagonalBackwardCoupling lam γ,
    (integral_sq_sub_diagonalBackwardCoupling hlam γ).trans_le hdist_eq.le,
    (mutualInfo_diagonalBackwardCoupling hlam hγ_pos).symm⟩

private lemma infoRateDistortion_diagonal_converse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq) (hDq_lt : Dq < ∑ i, lam i) :
    ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2) ≤
      infoRateDistortion
        (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
          (Matrix.diagonal fun i ↦ (lam i : ℂ)))
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq := by
  classical
  let ιPos := { i : ι // 0 < lam i }
  have hιPos : Nonempty ιPos := by
    by_contra hempty
    have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam i)
    simp [hzero] at hDq_lt
    linarith
  let lamPos : ιPos → ℝ := fun i ↦ lam i.val
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.property
  have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i :=
    sum_subtype_pos_eq hlam id rfl
  have hDq_pos_lt : Dq < ∑ i : ιPos, lamPos i := hsum_pos ▸ hDq_lt
  let γ : ℝ := reverseWaterfillLevel lamPos Dq
  have hγ_pos : 0 < γ := reverseWaterfillLevel_pos hlamPos hDq hDq_pos_lt
  have hdist_eq : reverseWaterfillDist lamPos γ = Dq :=
    reverseWaterfillDist_reverseWaterfillLevel hlamPos hDq.le hDq_pos_lt
  have hrate_eq : gaussianRateDistortion lam Dq * Real.log 2 =
      ∑ i : ιPos, max 0 (Real.log (lamPos i / γ)) := by
    rw [← gaussianRateDistortion_subtype_pos hlam Dq]
    exact gaussianRateDistortion_eq_sum_pos hlamPos hDq hDq_pos_lt
  rw [infoRateDistortion_def]
  refine le_sInf fun r ⟨ρ, hρ, hfst, hint, hdist, hr_eq⟩ ↦ ?_
  subst hr_eq
  by_cases hfin : mutualInfo ρ = ∞
  · rw [hfin]; exact le_top
  let f_split : (ι → ℂ) → (ιPos ⊕ ιPos → ℝ) :=
    fun z k ↦ Sum.elim (fun i ↦ (z i.val).re) (fun i ↦ (z i.val).im) k
  have hf_split_meas : Measurable f_split :=
    measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | inl i => exact Complex.continuous_re.measurable.comp (measurable_pi_apply i.val)
      | inr i => exact Complex.continuous_im.measurable.comp (measurable_pi_apply i.val)
  let ρ_R : Measure ((ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ)) :=
    ρ.map (Prod.map f_split f_split)
  have hρR_prob : IsProbabilityMeasure ρ_R := inferInstance
  have hρR_mi : mutualInfo ρ_R ≤ mutualInfo ρ :=
    mutualInfo_map_prodMap_le ρ hf_split_meas hf_split_meas
  have hρR_fin : mutualInfo ρ_R ≠ ∞ := ne_top_of_le_ne_top hfin hρR_mi
  let ν_pos : ιPos ⊕ ιPos → Measure ℝ :=
    Sum.elim (fun i : ιPos ↦ gaussianReal 0 (lamPos i / 2).toNNReal)
      (fun i : ιPos ↦ gaussianReal 0 (lamPos i / 2).toNNReal)
  have hν_pos : ∀ k, IsProbabilityMeasure (ν_pos k) := by
    rintro (i | i) <;> dsimp [ν_pos] <;> infer_instance
  have hρR_fst : ρ_R.fst = Measure.pi ν_pos := by
    have h1 : ρ_R.fst = ρ.fst.map f_split := by
      rw [Measure.fst, Measure.map_map measurable_fst (hf_split_meas.prodMap hf_split_meas)]
      change ρ.map (f_split ∘ Prod.fst) = _
      rw [← Measure.map_map hf_split_meas measurable_fst, Measure.fst]
    rw [h1, hfst]
    have hD : (Matrix.diagonal fun i : ι ↦ (lam i : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hlam i)
    have hcomp : f_split = ⇑(TauCeti.complexToRealPi ιPos) ∘ fun z : ι → ℂ ↦ z ∘ Subtype.val := by
      ext z k
      cases k with
      | inl i => simp [f_split, TauCeti.complexToRealPi_apply]
      | inr i => simp [f_split, TauCeti.complexToRealPi_apply]
    rw [hcomp, ← Measure.map_map (TauCeti.complexToRealPi ιPos).continuous.measurable
      (measurable_pi_iff.mpr fun i : ιPos ↦ measurable_pi_apply i.val),
      TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hD Subtype.val]
    have hsub : (Matrix.diagonal fun i : ι ↦ (lam i : ℂ)).submatrix Subtype.val Subtype.val =
        Matrix.diagonal fun i : ιPos ↦ (lamPos i : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [lamPos]
      · have hij' : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
        simp [hij, hij']
    have h0 : ((0 : ι → ℂ) ∘ (Subtype.val : ιPos → ι)) = (0 : ιPos → ℂ) := rfl
    rw [h0, hsub]
    exact properComplexGaussianMeasure_diagonal_eq_pi fun i ↦ (hlamPos i).le
  have hρR_pi : ρ_R.fst = Measure.pi fun k ↦ ρ_R.fst.map (Function.eval k) := by
    rw [hρR_fst]
    congr 1
    funext k
    exact (measurePreserving_eval ν_pos k).map_eq.symm
  have hmi_sum : ∑ k : ιPos ⊕ ιPos, mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) ≤ mutualInfo ρ :=
    (sum_mutualInfo_eval_le_mutualInfo ρ_R hρR_pi).trans hρR_mi
  have hsplit_sum_le : ∀ x y : ι → ℂ,
      (∑ k : ιPos ⊕ ιPos, (f_split x k - f_split y k) ^ 2) ≤ ∑ i : ι, ‖x i - y i‖ ^ 2 := by
    intro x y
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ιPos,
        (f_split x (Sum.inl i) - f_split y (Sum.inl i)) ^ 2 +
          (f_split x (Sum.inr i) - f_split y (Sum.inr i)) ^ 2 = ‖x i.val - y i.val‖ ^ 2 := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [f_split]
      ring
    simp_rw [hterm]
    have hsub_sum : (∑ i : ιPos, ‖x i.val - y i.val‖ ^ 2) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < lam i), ‖x i - y i‖ ^ 2 :=
      (Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
        (fun i ↦ by simp) (fun i ↦ ‖x i - y i‖ ^ 2)).symm
    rw [hsub_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hcoord_int : ∀ k : ιPos ⊕ ιPos,
      Integrable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k - p.2 k) ^ 2) ρ_R := by
    intro k
    have hmeas_k :
        Measurable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k - p.2 k) ^ 2) :=
      (((measurable_pi_apply k).comp measurable_fst).sub
        ((measurable_pi_apply k).comp measurable_snd)).pow_const 2
    rw [integrable_map_measure hmeas_k.aestronglyMeasurable
      (hf_split_meas.prodMap hf_split_meas).aemeasurable]
    refine hint.mono' (hmeas_k.comp (hf_split_meas.prodMap hf_split_meas)).aestronglyMeasurable
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    rw [Function.comp_apply, Prod.map_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j : ιPos ⊕ ιPos ↦ (f_split x j - f_split y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hsplit_sum_le x y)
  let d_k : ιPos ⊕ ιPos → ℝ := fun k ↦
    ∫ p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ), (p.1 k - p.2 k) ^ 2 ∂ρ_R
  have hsum_d : ∑ k : ιPos ⊕ ιPos, d_k k ≤ Dq := by
    dsimp only [d_k]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hcoord_int k]
    have hmeas_sum :
        Measurable (fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦
          ∑ k : ιPos ⊕ ιPos, (p.1 k - p.2 k) ^ 2) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (((measurable_pi_apply k).comp measurable_fst).sub
          ((measurable_pi_apply k).comp measurable_snd)).pow_const 2
    rw [integral_map (hf_split_meas.prodMap hf_split_meas).aemeasurable
      hmeas_sum.aestronglyMeasurable]
    have hint_split :
        Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦
          ∑ k : ιPos ⊕ ιPos, (f_split q.1 k - f_split q.2 k) ^ 2) ρ := by
      have h_each : ∀ k : ιPos ⊕ ιPos,
          Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ (f_split q.1 k - f_split q.2 k) ^ 2) ρ :=
        fun k ↦ (integrable_map_measure
          ((((measurable_pi_apply k).comp measurable_fst).sub
            ((measurable_pi_apply k).comp measurable_snd)).pow_const 2).aestronglyMeasurable
          (hf_split_meas.prodMap hf_split_meas).aemeasurable).mp (hcoord_int k)
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun k _ ↦ h_each k
    exact (integral_mono hint_split hint fun ⟨x, y⟩ ↦ hsplit_sum_le x y).trans hdist
  let v_k : ιPos ⊕ ιPos → ℝ≥0 :=
    Sum.elim (fun i : ιPos ↦ (lamPos i / 2).toNNReal) (fun i : ιPos ↦ (lamPos i / 2).toNNReal)
  have hv_k_ne : ∀ k, v_k k ≠ 0 := fun k ↦ by
    cases k with
    | inl i => exact (Real.toNNReal_pos.mpr (div_pos (hlamPos i) zero_lt_two)).ne'
    | inr i => exact (Real.toNNReal_pos.mpr (div_pos (hlamPos i) zero_lt_two)).ne'
  have hv_k_coe : ∀ k, (v_k k : ℝ) =
      Sum.elim (fun i : ιPos ↦ lamPos i / 2) (fun i : ιPos ↦ lamPos i / 2) k := fun k ↦ by
    cases k with
    | inl i => exact Real.coe_toNNReal _ (div_nonneg (hlamPos i).le zero_lt_two.le)
    | inr i => exact Real.coe_toNNReal _ (div_nonneg (hlamPos i).le zero_lt_two.le)
  have hcoord_bound : ∀ k : ιPos ⊕ ιPos,
      0 < d_k k ∧
        ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) ≤
          mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) := by
    intro k
    let ρ_k : Measure (ℝ × ℝ) := ρ_R.map fun p ↦ (p.1 k, p.2 k)
    have hproj_k : Measurable fun p : (ιPos ⊕ ιPos → ℝ) × (ιPos ⊕ ιPos → ℝ) ↦ (p.1 k, p.2 k) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    have hρk_prob : IsProbabilityMeasure ρ_k := inferInstance
    have hρk_fst : ρ_k.fst = gaussianReal 0 (v_k k) := by
      rw [Measure.fst, Measure.map_map measurable_fst hproj_k]
      change ρ_R.map (Function.eval k ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply k) measurable_fst, ← Measure.fst, hρR_fst,
        (measurePreserving_eval ν_pos k).map_eq]
      cases k <;> rfl
    have hρk_int : Integrable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) ρ_k :=
      (integrable_map_measure (by fun_prop) hproj_k.aemeasurable).mpr (hcoord_int k)
    have hρk_dist : (∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂ρ_k) = d_k k :=
      integral_map hproj_k.aemeasurable (by fun_prop)
    have hdk_pos : 0 < d_k k := by
      refine lt_of_le_of_ne (hρk_dist ▸ integral_nonneg fun _ ↦ sq_nonneg _) (fun hd0 ↦ ?_)
      have hint0 : ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂ρ_k = 0 := hρk_dist.trans hd0.symm
      have hae0 : ∀ᵐ q ∂ρ_k, q.1 = q.2 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hρk_int).mp hint0).mono fun q hq ↦
          sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
      have hρk_snd : ρ_k.snd = gaussianReal 0 (v_k k) := by
        change ρ_k.map Prod.snd = _
        change ρ_k.map Prod.fst = _ at hρk_fst
        exact (Measure.map_congr (hae0.mono fun q hq ↦ hq.symm)).trans hρk_fst
      let diag : Set (ℝ × ℝ) := { q | q.1 = q.2 }
      have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
      have hdiag_ρ : ρ_k diag = 1 := by
        have hcompl : ρ_k diagᶜ = 0 := ae_iff.mp hae0
        have huniv := measure_univ (μ := ρ_k)
        rw [← measure_add_measure_compl hdiag_meas, hcompl, add_zero] at huniv
        exact huniv
      have hdiag_prod : (ρ_k.fst.prod ρ_k.snd) diag = 0 := by
        rw [Measure.prod_apply hdiag_meas]
        rw [lintegral_congr_ae (ae_of_all _ fun x ↦ ?_), lintegral_zero]
        have hsec : Prod.mk x ⁻¹' diag = ({x} : Set ℝ) := by
          ext y; simp [diag, eq_comm]
        rw [hsec, hρk_snd]
        exact gaussianReal_absolutelyContinuous 0 (hv_k_ne k) Real.volume_singleton
      have hnot_ac : ¬ (ρ_k ≪ ρ_k.fst.prod ρ_k.snd) := fun hac ↦ by
        have h1 := hac hdiag_prod
        rw [hdiag_ρ] at h1
        exact one_ne_zero h1
      have hmi_top : mutualInfo ρ_k = ∞ := by
        rw [mutualInfo_def]
        exact klDiv_of_not_ac hnot_ac
      have hmi_le : mutualInfo ρ_k ≤ mutualInfo ρ :=
        (Finset.single_le_sum (f := fun j ↦ mutualInfo (ρ_R.map fun p ↦ (p.1 j, p.2 j)))
          (fun _ _ ↦ bot_le) (Finset.mem_univ k)).trans hmi_sum
      rw [hmi_top] at hmi_le
      exact hfin (top_le_iff.mp hmi_le)
    refine ⟨hdk_pos, ?_⟩
    rw [← infoRateDistortion_gaussianReal (hv_k_ne k) hdk_pos, infoRateDistortion_def]
    exact sInf_le ⟨ρ_k, hρk_prob, hρk_fst, hρk_int, hρk_dist.le, rfl⟩
  let D_i : ιPos → ℝ := fun i ↦ d_k (Sum.inl i) + d_k (Sum.inr i)
  have hDi_pos : ∀ i : ιPos, 0 < D_i i := fun i ↦
    add_pos (hcoord_bound (Sum.inl i)).1 (hcoord_bound (Sum.inr i)).1
  have hDi_sum : ∑ i : ιPos, D_i i ≤ Dq := by
    have heq : ∑ i : ιPos, D_i i = ∑ k : ιPos ⊕ ιPos, d_k k := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact heq.trans_le hsum_d
  have hkkt : ∑ i : ιPos, max 0 (Real.log (lamPos i / γ)) ≤
      ∑ i : ιPos, max 0 (Real.log (lamPos i / D_i i)) := by
    have hstep :
        ∑ i : ιPos, (max 0 (Real.log (lamPos i / γ)) - max 0 (Real.log (lamPos i / D_i i))) ≤
          ∑ i : ιPos, (D_i i - min γ (lamPos i)) / γ :=
      Finset.sum_le_sum fun i _ ↦ kkt_waterfill_bound (hlamPos i) hγ_pos (hDi_pos i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at hstep
    have hrw_eq : ∑ i : ιPos, min γ (lamPos i) = Dq := hdist_eq
    rw [hrw_eq] at hstep
    have hnonpos : (∑ i : ιPos, D_i i - Dq) / γ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDi_sum) hγ_pos.le
    linarith
  have hamgm : ∑ i : ιPos, max 0 (Real.log (lamPos i / D_i i)) ≤
      ∑ k : ιPos ⊕ ιPos, max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k)) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := max_zero_log_add_amgm (hlamPos i)
      (hcoord_bound (Sum.inl i)).1 (hcoord_bound (Sum.inr i)).1
    simpa [D_i, hv_k_coe] using h1
  calc
    ENNReal.ofReal (gaussianRateDistortion lam Dq * Real.log 2)
        = ENNReal.ofReal (∑ i : ιPos, max 0 (Real.log (lamPos i / γ))) := by rw [hrate_eq]
    _ ≤ ENNReal.ofReal (∑ k : ιPos ⊕ ιPos, max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) :=
          ENNReal.ofReal_le_ofReal (hkkt.trans hamgm)
    _ = ∑ k : ιPos ⊕ ιPos, ENNReal.ofReal (max 0 (2⁻¹ * Real.log ((v_k k : ℝ) / d_k k))) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _
    _ ≤ ∑ k : ιPos ⊕ ιPos, mutualInfo (ρ_R.map fun p ↦ (p.1 k, p.2 k)) :=
          Finset.sum_le_sum fun k _ ↦ (hcoord_bound k).2
    _ ≤ mutualInfo ρ := hmi_sum

private lemma diagonal_dirac_zero_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
      (Matrix.diagonal fun i ↦ (lam i : ℂ))
    let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
    Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ₀ ∧
      (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) = ∑ i : ι, lam i := by
  dsimp only
  let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.diagonal fun i ↦ (lam i : ℂ))
  let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
  have hint_P : Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2) P_diag := by
    have hcoord : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) P_diag := fun i ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ i
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  let f_z : (ι → ℂ) → (ι → ℂ) × (ι → ℂ) := fun z ↦ (z, 0)
  have hf_z : Measurable f_z := measurable_id.prodMk measurable_const
  have hprod : ρ₀ = P_diag.map f_z := Measure.prod_dirac (0 : ι → ℂ)
  refine ⟨?_, ?_⟩
  · change Integrable (fun q : (ι → ℂ) × (ι → ℂ) ↦ ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2) ρ₀
    rw [hprod, integrable_map_measure (by fun_prop) hf_z.aemeasurable]
    simpa [Function.comp_def, f_z] using hint_P
  · change (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) = ∑ i : ι, lam i
    rw [hprod, integral_map hf_z.aemeasurable (by fun_prop)]
    simpa [Function.comp_def, f_z] using integral_sum_norm_sq_diagonal hlam

/-- **Proper Complex Gaussian Information Rate-Distortion Theorem**: for any mean `m : ι → ℂ`,
positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and positive distortion threshold
`Dq > 0`, the information rate-distortion function of `properComplexGaussianMeasure m C` under
squared Euclidean distortion `∑ i, ‖x i - y i‖ ^ 2` equals
`ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2)` (in nats). -/
theorem infoRateDistortion_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {Dq : ℝ} (hDq : 0 < Dq) :
    infoRateDistortion (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq =
      ENNReal.ofReal (gaussianRateDistortion hC.isHermitian.eigenvalues Dq * Real.log 2) := by
  let lam : ι → ℝ := hC.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hC.eigenvalues_nonneg
  obtain ⟨e, he_dist, he_map⟩ := spectral_unitary_equiv m hC
  rw [← infoRateDistortion_map_measurableEquiv
      (TauCeti.Probability.properComplexGaussianMeasure m C) e e
      measurable_sum_norm_sq measurable_sum_norm_sq he_dist Dq, he_map]
  rcases lt_or_ge Dq (∑ i : ι, lam i) with hDq_lt | hDq_ge
  · exact le_antisymm
      (infoRateDistortion_diagonal_achievability hlam hDq hDq_lt)
      (infoRateDistortion_diagonal_converse hlam hDq hDq_lt)
  · rw [gaussianRateDistortion_eq_zero_of_sum_le hlam hDq_ge, zero_mul, ENNReal.ofReal_zero]
    refine le_antisymm ?_ bot_le
    obtain ⟨hint₀, hdist₀⟩ := diagonal_dirac_zero_dist hlam
    let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) :=
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (Matrix.diagonal fun i ↦ (lam i : ℂ))).prod (Measure.dirac 0)
    rw [infoRateDistortion_def]
    exact sInf_le
      ⟨ρ₀, inferInstance, by simp [ρ₀, lam], hint₀, hdist₀.trans_le hDq_ge, by simp [ρ₀]⟩

/-- For any strictly negative distortion threshold `Dq < 0`, `infoRateDistortion` under squared
Euclidean distortion is `⊤`. -/
theorem infoRateDistortion_properComplexGaussianMeasure_of_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) {Dq : ℝ} (hDq : Dq < 0) :
    infoRateDistortion (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) Dq = ⊤ := by
  rw [infoRateDistortion_def]
  have hempty :
      { r : ℝ≥0∞ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
        ρ.fst = TauCeti.Probability.properComplexGaussianMeasure m C ∧
        Integrable (fun z ↦ ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2) ρ ∧
        (∫ z, ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2 ∂ρ) ≤ Dq ∧ r = mutualInfo ρ } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ρ _ _ _ hle _
    have hnn : 0 ≤ ∫ z : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖z.1 i - z.2 i‖ ^ 2 ∂ρ :=
      integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  rw [hempty, sInf_empty]

private lemma gaussianDistortionRate_antiOn_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    gaussianDistortionRate lam R₂ ≤ gaussianDistortionRate lam R₁ := by
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁_pos
  · rw [gaussianDistortionRate_nonpos lam le_rfl, gaussianDistortionRate_def]
    split_ifs with hR₂
    · exact le_rfl
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [max_eq_right (hlam i).le]
      exact min_le_right _ _
  · have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁_pos hR
    rw [gaussianDistortionRate_def, gaussianDistortionRate_def,
      ite_eq_right (not_le.mpr hR₂_pos), ite_eq_right (not_le.mpr hR₁_pos)]
    refine reverseWaterfillDist_mono lam (csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ ?_ ?_)
    · obtain ⟨γ₁, ⟨hγ₁, hγ₁_eq⟩, _⟩ := existsUnique_reverseWaterfillRate_eq hlam hR₁_pos
      exact ⟨γ₁, hγ₁, hγ₁_eq.le⟩
    · exact fun γ ⟨hγ0, hγle⟩ ↦ ⟨hγ0, hγle.trans hR⟩

/-- **Proper Complex Gaussian Information Distortion-Rate Theorem**: for any mean `m : ι → ℂ`,
positive semidefinite Hermitian covariance `C : Matrix ι ι ℂ`, and rate `R ≥ 0` (in nats), the
information distortion-rate function of `properComplexGaussianMeasure m C` under squared Euclidean
distortion equals `gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2)`. -/
theorem infoDistortionRate_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {R : ℝ} (hR : 0 ≤ R) :
    infoDistortionRate (TauCeti.Probability.properComplexGaussianMeasure m C)
        (fun x y : ι → ℂ ↦ ∑ i : ι, ‖x i - y i‖ ^ 2) R =
      gaussianDistortionRate hC.isHermitian.eigenvalues (R / Real.log 2) := by
  classical
  let lam : ι → ℝ := hC.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hC.eigenvalues_nonneg
  obtain ⟨e, he_dist, he_map⟩ := spectral_unitary_equiv m hC
  rw [← infoDistortionRate_map_measurableEquiv
      (TauCeti.Probability.properComplexGaussianMeasure m C) e e
      measurable_sum_norm_sq measurable_sum_norm_sq he_dist R, he_map]
  let P_diag := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.diagonal fun i ↦ (lam i : ℂ))
  let d_eucl : (ι → ℂ) → (ι → ℂ) → ℝ := fun x y ↦ ∑ i : ι, ‖x i - y i‖ ^ 2
  let ιPos := { i : ι // 0 < lam i }
  let lamPos : ιPos → ℝ := fun i ↦ lam i.val
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.property
  obtain ⟨hint₀, hdist₀⟩ := diagonal_dirac_zero_dist hlam
  let ρ₀ : Measure ((ι → ℂ) × (ι → ℂ)) := P_diag.prod (Measure.dirac 0)
  have hbdd : BddBelow { D : ℝ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
      ρ.fst = P_diag ∧ Integrable (fun z ↦ d_eucl z.1 z.2) ρ ∧
      mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, d_eucl z.1 z.2 ∂ρ } :=
    ⟨0, by rintro _ ⟨ρ, _, _, _, _, rfl⟩; exact integral_nonneg fun z ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _⟩
  by_cases hιPos : Nonempty ιPos
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let R_bits : ℝ := R / Real.log 2
    have hR_bits : 0 ≤ R_bits := div_nonneg hR hlog2_pos.le
    let D_star : ℝ := gaussianDistortionRate lam R_bits
    have hD_star_pos_eq : D_star = gaussianDistortionRate lamPos R_bits :=
      (gaussianDistortionRate_subtype_pos hlam R_bits).symm
    have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i :=
      sum_subtype_pos_eq hlam id rfl
    have hD_star_pos : 0 < D_star := by
      rw [hD_star_pos_eq, gaussianDistortionRate_def]
      split_ifs with hR0
      · exact Finset.sum_pos (fun i _ ↦ lt_max_of_lt_right (hlamPos i)) Finset.univ_nonempty
      · have hγ'_pos := sInf_reverseWaterfillRate_le_pos hlamPos (lt_of_not_ge hR0)
        exact Finset.sum_pos (fun i _ ↦ lt_min hγ'_pos (hlamPos i)) Finset.univ_nonempty
    have hD_star_le_sum : D_star ≤ ∑ i : ιPos, lamPos i := by
      rw [hD_star_pos_eq, gaussianDistortionRate_def]
      split_ifs
      · exact Finset.sum_le_sum fun i _ ↦ max_le (hlamPos i).le le_rfl
      · exact Finset.sum_le_sum fun i _ ↦ min_le_right _ _
    have hne : { D : ℝ | ∃ ρ : Measure ((ι → ℂ) × (ι → ℂ)), IsProbabilityMeasure ρ ∧
        ρ.fst = P_diag ∧ Integrable (fun z ↦ d_eucl z.1 z.2) ρ ∧
        mutualInfo ρ ≤ ENNReal.ofReal R ∧ D = ∫ z, d_eucl z.1 z.2 ∂ρ }.Nonempty :=
      ⟨∑ i : ι, lam i, ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], hdist₀.symm⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases le_or_gt (∑ i : ιPos, lamPos i) (D_star + ε) with hge_sum | hlt_sum
      · rw [infoDistortionRate_def]
        have hle_sum : (∫ z, d_eucl z.1 z.2 ∂ρ₀) ≤ D_star + ε := by
          change (∫ q : (ι → ℂ) × (ι → ℂ), ∑ i : ι, ‖q.1 i - q.2 i‖ ^ 2 ∂ρ₀) ≤ D_star + ε
          rw [hdist₀, ← hsum_pos]
          exact hge_sum
        exact (csInf_le hbdd ⟨ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], rfl⟩).trans
          hle_sum
      · have hD'_pos : 0 < D_star + ε := by linarith
        have hR_strict : gaussianRateDistortion lamPos (D_star + ε) < R_bits := by
          by_contra! hle
          have hanti := gaussianDistortionRate_antiOn_nonneg hlamPos hR_bits hle
          rw [gaussianDistortionRate_gaussianRateDistortion hlamPos hD'_pos hlt_sum.le,
            ← hD_star_pos_eq] at hanti
          linarith
        have hgrd_nn : 0 ≤ gaussianRateDistortion lam (D_star + ε) := by
          rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
          exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _
        have hR_nat_strict : gaussianRateDistortion lam (D_star + ε) * Real.log 2 < R := by
          rw [← gaussianRateDistortion_subtype_pos hlam (D_star + ε)]
          exact (lt_div_iff₀ hlog2_pos).mp hR_strict
        have hlt_sum' : D_star + ε < ∑ i : ι, lam i := hsum_pos ▸ hlt_sum
        have hird_lt : infoRateDistortion P_diag d_eucl (D_star + ε) < ENNReal.ofReal R :=
          (infoRateDistortion_diagonal_achievability hlam hD'_pos hlt_sum').trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
              (mul_nonneg hgrd_nn hlog2_pos.le)
              hR_nat_strict)).mpr hR_nat_strict)
        rw [infoRateDistortion_def] at hird_lt
        obtain ⟨r, ⟨ρ, hρ, hfst, hint, hle, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hird_lt
        rw [infoDistortionRate_def]
        exact (csInf_le hbdd ⟨ρ, hρ, hfst, hint, hr_lt.le, rfl⟩).trans hle
    · rw [infoDistortionRate_def]
      refine le_csInf hne ?_
      rintro D ⟨ρ, hρ, hfst, hint, hmi, rfl⟩
      by_contra! hlt
      let D' : ℝ := max (∫ z, d_eucl z.1 z.2 ∂ρ) (D_star / 2)
      have hD'_pos : 0 < D' := lt_max_of_lt_right (half_pos hD_star_pos)
      have hD'_lt : D' < D_star := max_lt hlt (half_lt_self hD_star_pos)
      have hD'_lt_sum : D' < ∑ i : ι, lam i :=
        lt_of_lt_of_le hD'_lt (hsum_pos ▸ hD_star_le_sum)
      have hgrd_pos_nn : 0 ≤ gaussianRateDistortion lamPos D' := by
        rw [gaussianRateDistortion_def, reverseWaterfillRate_def]
        exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _
      have hR_gt : R_bits < gaussianRateDistortion lamPos D' := by
        by_contra! hle
        have hanti := gaussianDistortionRate_antiOn_nonneg hlamPos hgrd_pos_nn hle
        rw [gaussianDistortionRate_gaussianRateDistortion hlamPos hD'_pos
          (lt_of_lt_of_le hD'_lt hD_star_le_sum).le, ← hD_star_pos_eq] at hanti
        linarith
      have hnat_gt : R < gaussianRateDistortion lam D' * Real.log 2 := by
        rw [← gaussianRateDistortion_subtype_pos hlam D']
        exact (div_lt_iff₀ hlog2_pos).mp hR_gt
      have h1 : ENNReal.ofReal R < ENNReal.ofReal (gaussianRateDistortion lam D' * Real.log 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hR hnat_gt)).mpr hnat_gt
      have h2 : ENNReal.ofReal (gaussianRateDistortion lam D' * Real.log 2) ≤
          infoRateDistortion P_diag d_eucl D' :=
        infoRateDistortion_diagonal_converse hlam hD'_pos hD'_lt_sum
      have h3 : infoRateDistortion P_diag d_eucl D' ≤ mutualInfo ρ := by
        rw [infoRateDistortion_def]
        exact sInf_le ⟨ρ, hρ, hfst, hint, le_max_left _ _, rfl⟩
      exact not_le_of_gt (h1.trans_le (h2.trans h3)) hmi
  · have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hιPos ⟨⟨i, hlt⟩⟩) (hlam i)
    have hEmpty : IsEmpty ιPos := not_nonempty_iff.mp hιPos
    have hrhs : gaussianDistortionRate lam (R / Real.log 2) = 0 := by
      rw [← gaussianDistortionRate_subtype_pos hlam (R / Real.log 2),
        gaussianDistortionRate_of_isEmpty]
    rw [hrhs]
    refine le_antisymm ?_
      (infoDistortionRate_nonneg P_diag (fun x y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) R)
    rw [infoDistortionRate_def]
    exact (csInf_le hbdd ⟨ρ₀, inferInstance, by simp [ρ₀], hint₀, by simp [ρ₀], hdist₀.symm⟩).trans
      (by simp [hzero])

end ComplexGaussianRD

end InformationTheory

end
