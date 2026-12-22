module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Independence
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Moments.Variance

import Mathlib.Probability.Independence.Basic

/-!
# Gaussian Data Thinning, Conditional Disintegration, and Squared-Gaussian Moments

Reusable finite-sample probability theory for Gaussian data thinning (Neufeld, Dharamshi, Gao,
and Witten 2024; Dharamshi et al. 2025), conditional disintegrations of independent-noise
mechanisms, conditional variance decompositions for equicorrelated and conditionally independent
averages, and squared-Gaussian moments and covariances.

## Main declarations

- `ProbabilityTheory.DataThinning.condDistrib_comp_of_indepFun`,
  `ProbabilityTheory.DataThinning.condExp_comp_of_indepFun`,
  `ProbabilityTheory.DataThinning.condVar_comp_of_indepFun`: regular conditional distributions,
  conditional expectations, and conditional variances for measurable functions of independent
  random variables.
- `ProbabilityTheory.DataThinning.integral_sub_sq_eq_mean_sub_sq_add_variance`,
  `ProbabilityTheory.DataThinning.condVar_inv_card_sum_of_pairwise_cov`: bias--variance MSE
  identity and conditional variance of equicorrelated / conditionally independent averages.
- `ProbabilityTheory.DataThinning.variance_sq_gaussianReal`,
  `ProbabilityTheory.DataThinning.integral_const_sub_sq_gaussianReal`,
  `ProbabilityTheory.DataThinning.variance_const_sub_sq_gaussianReal`,
  `ProbabilityTheory.DataThinning.covariance_sq_of_hasLaw_multivariateGaussian`: second and fourth
  moments of univariate and multivariate Gaussians and covariance of squared Gaussian coordinates.
- `ProbabilityTheory.DataThinning.indepFun_coord_of_hasLaw_multivariateGaussian_diagonal`,
  `ProbabilityTheory.DataThinning.indepFun_subtypes_of_hasLaw_multivariateGaussian_diagonal`:
  coordinatewise and disjoint-block independence for diagonal multivariate Gaussian laws.
- `ProbabilityTheory.DataThinning.thinningBaseMeasure`,
  `ProbabilityTheory.DataThinning.thinningFull`, `ProbabilityTheory.DataThinning.thinningTrain`,
  `ProbabilityTheory.DataThinning.thinningTest`,
  `ProbabilityTheory.DataThinning.condDistrib_thinningTrain`,
  `ProbabilityTheory.DataThinning.hasLaw_thinningTrain`,
  `ProbabilityTheory.DataThinning.hasLaw_thinningTest`,
  `ProbabilityTheory.DataThinning.covariance_thinningTrain_thinningTest`,
  `ProbabilityTheory.DataThinning.indepFun_thinningTrain_thinningTest`,
  `ProbabilityTheory.DataThinning.multiAreaThinningMeasure`,
  `ProbabilityTheory.DataThinning.indepFun_multiAreaTrain_multiAreaTest`: univariate and
  product-indexed Gaussian data thinning, conditional generative law, marginal Gaussian laws,
  misspecified-variance covariance formula, and marginal independence.

## References

* Sho Kawano, Paul A. Parker, Zehang Richard Li, *On Data Thinning for Model Validation in Small
  Area Estimation*, arXiv:2604.04141 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory.DataThinning

/-! ### Part 1: Conditional Disintegration and Conditional Variance Helpers -/

section ConditionalHelpers

/-- For independent random variables `X` and `W` on a probability space `(Ω, P)` and a
measurable function `f : α → β → γ` into a standard Borel space, the regular conditional
distribution of `ω ↦ f (X ω) (W ω)` given `X` agrees `(P.map X)`-almost everywhere with
`x ↦ (P.map W).map (f x)`. -/
theorem condDistrib_comp_of_indepFun
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {W : Ω → β} (hX : Measurable X) (hW : Measurable W)
    (hind : IndepFun X W P) {f : α → β → γ} (hf : Measurable (Function.uncurry f)) :
    condDistrib (fun ω ↦ f (X ω) (W ω)) X P =ᵐ[P.map X]
      fun x ↦ (P.map W).map (f x) := by
  have hZ : Measurable (fun ω ↦ f (X ω) (W ω)) := hf.comp (hX.prodMk hW)
  have hfx : ∀ x : α, Measurable (f x) := fun x ↦ hf.comp (measurable_const.prodMk measurable_id)
  let κ : Kernel α γ :=
    { toFun := fun x ↦ (P.map W).map (f x)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have hind_meas :
            Measurable (fun p : α × β ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f p.1 p.2)) :=
          (measurable_const.indicator hs).comp hf
        have hlin := hind_meas.lintegral_prod_right' (ν := P.map W)
        have heq : (fun x ↦ ((P.map W).map (f x)) s) =
            fun x ↦ ∫⁻ y, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x y) ∂(P.map W) := by
          ext x
          rw [Measure.map_apply (hfx x) hs, ← lintegral_indicator_one (hs.preimage (hfx x))]
          rfl
        rw [heq]
        exact hlin }
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun x ↦ ⟨by
      change ((P.map W).map (f x)) Set.univ = 1
      rw [Measure.map_apply (hfx x) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (κ := κ) hX hZ ?_
  let φ : α × β → α × γ := fun p ↦ (p.1, f p.1 p.2)
  have hφ : Measurable φ := measurable_fst.prodMk (hf.comp (measurable_fst.prodMk measurable_snd))
  have hmap_prod :
      P.map (fun ω ↦ (X ω, f (X ω) (W ω))) = ((P.map X).prod (P.map W)).map φ := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).mp hind]
    exact (Measure.map_map hφ (hX.prodMk hW)).symm
  rw [hmap_prod]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.compProd_apply hs, Measure.prod_apply (hs.preimage hφ)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (P.map W) (Prod.mk x ⁻¹' (φ ⁻¹' s)) = ((P.map W).map (f x)) (Prod.mk x ⁻¹' s)
  rw [Measure.map_apply (hfx x) (hs.preimage measurable_prodMk_left)]
  rfl

/-- For independent random variables `X` and `W` on a probability space `(Ω, P)` and a product-
integrable real observable `g : α → β → ℝ`, the conditional expectation of `ω ↦ g (X ω) (W ω)`
given `X` equals `ω ↦ ∫ b, g (X ω) b ∂(P.map W)` almost surely. -/
theorem condExp_comp_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {W : Ω → β} (hX : Measurable X) (hW : Measurable W)
    (hind : IndepFun X W P) {g : α → β → ℝ}
    (hg : Integrable (Function.uncurry g) ((P.map X).prod (P.map W))) :
    P[fun ω ↦ g (X ω) (W ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∫ b, g (X ω) b ∂(P.map W) := by
  have hpair_law : HasLaw (fun ω ↦ (X ω, W ω)) ((P.map X).prod (P.map W)) P :=
    { aemeasurable := (hX.prodMk hW).aemeasurable
      map_eq := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).mp hind }
  have hg_P : Integrable (fun ω ↦ g (X ω) (W ω)) P := hpair_law.integrable_fun_comp hg
  have hmean_X : Integrable (fun x ↦ ∫ b, g x b ∂(P.map W)) (P.map X) := hg.integral_prod_left
  have hmk := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : ∀ᵐ x ∂(P.map X), (fun x ↦ ∫ b, g x b ∂(P.map W)) x =
      ∫ b, hg.aestronglyMeasurable.mk (Function.uncurry g) (x, b) ∂(P.map W) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg.aestronglyMeasurable.ae_eq_mk] with x hx
    exact integral_congr_ae hx
  have hmean_aesm_X : AEStronglyMeasurable (fun x ↦ ∫ b, g x b ∂(P.map W)) (P.map X) :=
    (hmk.integral_prod_right' (ν := P.map W)).aestronglyMeasurable.congr
      (Filter.EventuallyEq.symm hae)
  have hmean_sm_comap : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ ∫ b, hg.aestronglyMeasurable.mk (Function.uncurry g) (X ω, b) ∂(P.map W)) :=
    (hmk.integral_prod_right' (ν := P.map W)).comp_measurable (Measurable.of_comap_le le_rfl)
  have hmean_aesm_comap : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ ∫ b, g (X ω) b ∂(P.map W)) P :=
    hmean_sm_comap.aestronglyMeasurable.congr
      (ae_of_ae_map hX.aemeasurable (Filter.EventuallyEq.symm hae))
  have hmean_P : Integrable (fun ω ↦ ∫ b, g (X ω) b ∂(P.map W)) P :=
    (hasLaw_map hX.aemeasurable).integrable_fun_comp hmean_X
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hg_P
    (fun s _ _ ↦ hmean_P.integrableOn) (fun s hs _ ↦ ?_) hmean_aesm_comap).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hset_L : ∫ ω in X ⁻¹' t, (∫ b, g (X ω) b ∂(P.map W)) ∂P =
      ∫ x in t, (∫ b, g x b ∂(P.map W)) ∂(P.map X) :=
    (setIntegral_map ht hmean_aesm_X hX.aemeasurable).symm
  have hset_R : ∫ ω in X ⁻¹' t, g (X ω) (W ω) ∂P =
      ∫ p in t ×ˢ Set.univ, Function.uncurry g p ∂((P.map X).prod (P.map W)) := by
    have hpre : X ⁻¹' t = (fun ω ↦ (X ω, W ω)) ⁻¹' (t ×ˢ Set.univ) := by
      ext ω
      simp
    have hmap_int := setIntegral_map (f := Function.uncurry g) (ht.prod MeasurableSet.univ)
      (hpair_law.map_eq ▸ hg.aestronglyMeasurable) (hX.prodMk hW).aemeasurable
    rw [hpre]
    simpa [hpair_law.map_eq] using hmap_int.symm
  rw [hset_L, hset_R, setIntegral_prod _ (hg.integrableOn)]
  simp

/-- For independent random variables `X` and `W` on a probability space `(Ω, P)` and a product-
square-integrable observable `g : α → β → ℝ`, the conditional variance of `ω ↦ g (X ω) (W ω)`
given `X` equals `ω ↦ Var[fun b ↦ g (X ω) b; P.map W]` almost surely. -/
theorem condVar_comp_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {W : Ω → β} (hX : Measurable X) (hW : Measurable W)
    (hind : IndepFun X W P) {g : α → β → ℝ}
    (hg : MemLp (Function.uncurry g) 2 ((P.map X).prod (P.map W))) :
    Var[fun ω ↦ g (X ω) (W ω); P | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ Var[fun b ↦ g (X ω) b; P.map W] := by
  have hpair_law : HasLaw (fun ω ↦ (X ω, W ω)) ((P.map X).prod (P.map W)) P :=
    { aemeasurable := (hX.prodMk hW).aemeasurable
      map_eq := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).mp hind }
  have hg1 : Integrable (Function.uncurry g) ((P.map X).prod (P.map W)) :=
    hg.integrable one_le_two
  have hg2 : Integrable (Function.uncurry fun x b ↦ g x b ^ 2) ((P.map X).prod (P.map W)) :=
    hg.integrable_sq
  have hg_P : MemLp (fun ω ↦ g (X ω) (W ω)) 2 P :=
    hpair_law.memLp_fun_comp hg
  have hce1 := condExp_comp_of_indepFun hX hW hind hg1
  have hce2 := condExp_comp_of_indepFun hX hW hind hg2
  have hae_slice : ∀ᵐ x ∂(P.map X), MemLp (fun b ↦ g x b) 2 (P.map W) := by
    have hint_slice := hg2.prod_right_ae
    have hsm_slice := Measure.ae_ae_of_ae_prod hg.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hint_slice, hsm_slice] with x hx_int hx_ae
    refine (memLp_two_iff_integrable_sq ?_).mpr hx_int
    exact (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (Filter.EventuallyEq.symm hx_ae)
  have hae_slice_P : ∀ᵐ ω ∂P, MemLp (fun b ↦ g (X ω) b) 2 (P.map W) :=
    ae_of_ae_map hX.aemeasurable hae_slice
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hg_P,
    hce1, hce2, hae_slice_P] with ω hcv h1 h2 hmem
  simp only [Pi.sub_apply, Pi.pow_apply] at hcv ⊢
  have h2' : P[(fun ω ↦ g (X ω) (W ω)) ^ 2 | MeasurableSpace.comap X inferInstance] ω =
      ∫ b, g (X ω) b ^ 2 ∂(P.map W) := h2
  rw [hcv, h2', h1, variance_eq_sub hmem]
  simp only [Pi.pow_apply]

/-- Bias--variance mean-squared-error identity: for any square-integrable random variable `Z` on a
probability space and any constant `c`, `E[(Z - c)^2] = (E[Z] - c)^2 + Var[Z]`. -/
theorem integral_sub_sq_eq_mean_sub_sq_add_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (c : ℝ) :
    ∫ ω, (Z ω - c) ^ 2 ∂P = (∫ ω, Z ω ∂P - c) ^ 2 + Var[Z; P] := by
  have hZ1 : Integrable Z P := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P := hZ.integrable_sq
  have hexp : ∀ ω, (Z ω - c) ^ 2 = Z ω ^ 2 + ((-2 * c) * Z ω + c ^ 2) := fun ω ↦ by ring
  simp_rw [hexp]
  rw [integral_add hZ2 ((hZ1.const_mul (-2 * c)).fun_add (integrable_const (c ^ 2))),
    integral_add (hZ1.const_mul (-2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul,
    variance_eq_sub hZ]
  simp only [Pi.pow_apply]
  ring

/-- Conditional variance of the average of `K` random variables having common conditional variance
`v` and common pairwise conditional covariance `c` given a sub-σ-algebra `m`. -/
theorem condVar_inv_card_sum_of_pairwise_cov
    {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {K : ℕ}
    (Z : Fin K → Ω → ℝ) (hZ : ∀ k, MemLp (Z k) 2 P) (v c : Ω → ℝ)
    (hv : ∀ k, Var[Z k; P | m] =ᵐ[P] v)
    (hc : ∀ k j, k ≠ j → P[(Z k - P[Z k | m]) * (Z j - P[Z j | m]) | m] =ᵐ[P] c) :
    Var[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω; P | m] =ᵐ[P]
      fun ω ↦ (K : ℝ)⁻¹ * (v ω + ((K : ℝ) - 1) * c ω) := by
  by_cases hK : K = 0
  · subst hK
    have hzero : (fun ω : Ω ↦ ((0 : ℕ) : ℝ)⁻¹ * ∑ k : Fin 0, Z k ω) = 0 := by
      ext ω
      simp
    rw [hzero, condVar_zero]
    exact Filter.Eventually.of_forall fun ω ↦ by simp
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  let D : Fin K → Ω → ℝ := fun k ↦ Z k - P[Z k | m]
  have hD_mem : ∀ k, MemLp (D k) 2 P := fun k ↦ (hZ k).sub ((hZ k).condExp one_le_two)
  have hce_sum : P[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω | m] =ᵐ[P]
      fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, P[Z k | m] ω := by
    have h1 : P[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω | m] =ᵐ[P]
        (K : ℝ)⁻¹ • P[fun ω ↦ ∑ k : Fin K, Z k ω | m] :=
      condExp_smul (K : ℝ)⁻¹ (fun ω ↦ ∑ k : Fin K, Z k ω) m
    have h0 : P[fun ω ↦ ∑ k : Fin K, Z k ω | m] =ᵐ[P] P[∑ k : Fin K, Z k | m] :=
      condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
    have h2 : P[fun ω ↦ ∑ k : Fin K, Z k ω | m] =ᵐ[P] fun ω ↦ ∑ k : Fin K, P[Z k | m] ω :=
      h0.trans ((condExp_finsetSum (s := Finset.univ)
        (fun k _ ↦ (hZ k).integrable one_le_two) m).mono
          fun ω hω ↦ by simpa [Finset.sum_apply] using hω)
    filter_upwards [h1, h2] with ω ha hb
    simpa [smul_eq_mul] using ha.trans (congrArg ((K : ℝ)⁻¹ * ·) hb)
  let S1 : Ω → ℝ := ∑ k : Fin K, fun ω ↦ D k ω ^ 2
  let S2 : Ω → ℝ := ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, fun ω ↦ D k ω * D j ω
  have hsq_eq : (fun ω ↦ ((K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω -
        P[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω | m] ω) ^ 2) =ᵐ[P]
      fun ω ↦ (K : ℝ)⁻¹ ^ 2 * (S1 ω + S2 ω) := by
    filter_upwards [hce_sum] with ω hω
    have hdiff : (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω -
        P[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω | m] ω =
        (K : ℝ)⁻¹ * ∑ k : Fin K, D k ω := by
      rw [hω, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff, mul_pow]
    congr 1
    simp only [S1, S2, Finset.sum_apply]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ D k ω * D j ω) (Finset.mem_univ k), sq]
  have hint_sq : ∀ k, Integrable (fun ω ↦ D k ω ^ 2) P := fun k ↦ (hD_mem k).integrable_sq
  have hint_prod : ∀ k j, Integrable (fun ω ↦ D k ω * D j ω) P :=
    fun k j ↦ (memLp_one_iff_integrable.mp ((hD_mem k).mul (hD_mem j)))
  have hint_sum1 : Integrable S1 P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hint_sq k).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [S1])
  have hint_sum2 : Integrable S2 P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum (Finset.univ.erase k) fun j _ ↦ hint_prod k j).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [S2])
  have hce_rhs :
      P[fun ω ↦ (K : ℝ)⁻¹ ^ 2 * (S1 ω + S2 ω) | m] =ᵐ[P]
        fun ω ↦ (K : ℝ)⁻¹ ^ 2 * ((K : ℝ) * v ω + (K : ℝ) * ((K : ℝ) - 1) * c ω) := by
    have hcm : P[fun ω ↦ (K : ℝ)⁻¹ ^ 2 * (S1 ω + S2 ω) | m] =ᵐ[P]
        (K : ℝ)⁻¹ ^ 2 • P[fun ω ↦ S1 ω + S2 ω | m] :=
      (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [smul_eq_mul])).symm.trans
        (condExp_smul (μ := P) ((K : ℝ)⁻¹ ^ 2) (fun ω ↦ S1 ω + S2 ω) m)
    have hadd : P[fun ω ↦ S1 ω + S2 ω | m] =ᵐ[P] fun ω ↦ P[S1 | m] ω + P[S2 | m] ω :=
      condExp_add hint_sum1 hint_sum2 m
    have hs1 : P[S1 | m] =ᵐ[P] fun ω ↦ ∑ k : Fin K, P[fun ω ↦ D k ω ^ 2 | m] ω :=
      (condExp_finsetSum (s := Finset.univ) (fun k _ ↦ hint_sq k) m).mono
        fun ω hω ↦ by
          rw [Finset.sum_apply] at hω
          exact hω
    have hs2_0 : P[S2 | m] =ᵐ[P]
        P[∑ k : Fin K, fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] :=
      condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [S2])
    have hs2_k : ∀ k : Fin K,
        P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] =ᵐ[P]
          P[∑ j ∈ Finset.univ.erase k, fun ω ↦ D k ω * D j ω | m] :=
      fun k ↦ condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
    have hs2_inner : ∀ k : Fin K,
        P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] =ᵐ[P]
          fun ω ↦ ∑ j ∈ Finset.univ.erase k, P[fun ω ↦ D k ω * D j ω | m] ω :=
      fun k ↦
        (hs2_k k).trans
          ((condExp_finsetSum (s := Finset.univ.erase k) (fun j _ ↦ hint_prod k j) m).mono
            fun ω hω ↦ by
              rw [Finset.sum_apply] at hω
              exact hω)
    have hs2 : P[S2 | m] =ᵐ[P]
        fun ω ↦ ∑ k : Fin K, P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] ω :=
      hs2_0.trans ((condExp_finsetSum (s := Finset.univ)
        (fun k _ ↦ integrable_finsetSum (Finset.univ.erase k) fun j _ ↦ hint_prod k j) m).mono
        fun ω hω ↦ by
          rw [Finset.sum_apply] at hω
          exact hω)
    have hv_all : ∀ᵐ ω ∂P, ∀ k : Fin K, P[fun ω ↦ D k ω ^ 2 | m] ω = v ω :=
      ae_all_iff.mpr fun k ↦ hv k
    have hc_all : ∀ᵐ ω ∂P, ∀ k j : Fin K, k ≠ j → P[fun ω ↦ D k ω * D j ω | m] ω = c ω := by
      refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        exact Filter.Eventually.of_forall fun ω hne ↦ absurd rfl hne
      · exact (hc k j hkj).mono fun ω hω _ ↦ hω
    have hs2_all : ∀ᵐ ω ∂P, ∀ k : Fin K,
        P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] ω =
          ∑ j ∈ Finset.univ.erase k, P[fun ω ↦ D k ω * D j ω | m] ω :=
      ae_all_iff.mpr hs2_inner
    filter_upwards [hcm, hadd, hs1, hs2, hs2_all, hv_all, hc_all]
      with ω hcm_ω hadd_ω hs1_ω hs2_ω hs2i_ω hv_ω hc_ω
    have hsum_v : (∑ k : Fin K, P[fun ω ↦ D k ω ^ 2 | m] ω) = (K : ℝ) * v ω := by
      simp [hv_ω]
    have hsum_c : (∑ k : Fin K,
        P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] ω) =
        (K : ℝ) * ((K : ℝ) - 1) * c ω := by
      have hcard : ∀ k : Fin K, ((Finset.univ.erase k).card : ℝ) = (K : ℝ) - 1 := fun k ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
          Nat.cast_sub (Nat.pos_of_ne_zero hK), Nat.cast_one]
      calc
        ∑ k : Fin K, P[fun ω ↦ ∑ j ∈ Finset.univ.erase k, D k ω * D j ω | m] ω
          = ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, P[fun ω ↦ D k ω * D j ω | m] ω :=
              Finset.sum_congr rfl fun k _ ↦ hs2i_ω k
        _ = ∑ k : Fin K, ∑ _j ∈ Finset.univ.erase k, c ω :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦
                hc_ω k j (Finset.ne_of_mem_erase hj).symm
        _ = ∑ k : Fin K, ((K : ℝ) - 1) * c ω :=
              Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, hcard k]
        _ = (K : ℝ) * ((K : ℝ) - 1) * c ω := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
    rw [hcm_ω, Pi.smul_apply, smul_eq_mul, hadd_ω, hs1_ω, hs2_ω, hsum_v, hsum_c]
  have hcv_congr : Var[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω; P | m] =ᵐ[P]
      P[fun ω ↦ (K : ℝ)⁻¹ ^ 2 * (S1 ω + S2 ω) | m] :=
    condExp_congr_ae hsq_eq
  filter_upwards [hcv_congr, hce_rhs] with ω h1 h2
  rw [h1, h2]
  field_simp [hK_ne]

end ConditionalHelpers

/-! ### Part 2: Squared-Gaussian Moments and Covariances -/

section SquaredGaussianMoments

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  simpa using IsGaussian.integrable_prod_clm (gaussianReal m v)
    (Finset.univ : Finset (Fin k)) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0)

/-- Variance of the square of a centered real Gaussian `X ∼ N(0, v)`: `Var[X^2] = 2 v^2`. -/
theorem variance_sq_gaussianReal {v : ℝ} (hv : 0 ≤ v) :
    Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 v.toNNReal] = 2 * v ^ 2 := by
  let μ := gaussianReal 0 v.toNNReal
  have hx2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((integrable_pow_gaussianReal 0 v.toNNReal 4).congr
        (Filter.Eventually.of_forall fun x ↦ by ring))
  rw [variance_eq_sub hx2]
  have h2 : ∫ x : ℝ, x ^ 2 ∂μ = v := by
    simpa [μ, Real.coe_toNNReal v hv] using integral_sq_gaussianReal 0 v.toNNReal
  have h4 : ∫ x : ℝ, ((fun x : ℝ ↦ x ^ 2) ^ 2) x ∂μ = 3 * v ^ 2 := by
    have hpow : ∀ x : ℝ, ((fun x : ℝ ↦ x ^ 2) ^ 2) x = x ^ 4 := fun x ↦ by
      simp only [Pi.pow_apply]
      ring
    simp_rw [hpow]
    simpa [μ, Real.coe_toNNReal v hv] using integral_sub_pow_four_gaussianReal 0 v.toNNReal
  rw [h4, h2]
  ring

/-- Second moment of a shifted centered real Gaussian: `E[(δ - X)^2] = δ^2 + v` for
`X ∼ N(0, v)`. -/
theorem integral_const_sub_sq_gaussianReal (δ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ x : ℝ, (δ - x) ^ 2 ∂gaussianReal 0 v.toNNReal = δ ^ 2 + v := by
  let μ := gaussianReal 0 v.toNNReal
  have hx1 : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_gaussianReal' (μ := 0) (v := v.toNNReal) 1 (by simp)).integrable le_rfl
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_id_gaussianReal' (μ := 0) (v := v.toNNReal) 2 ENNReal.ofNat_ne_top).integrable_sq
  have hexp : ∀ x : ℝ, (δ - x) ^ 2 = x ^ 2 + ((-2 * δ) * x + δ ^ 2) := fun x ↦ by ring
  simp_rw [hexp]
  have h2 : ∫ x : ℝ, x ^ 2 ∂μ = v := by
    simpa [μ, Real.coe_toNNReal v hv] using integral_sq_gaussianReal 0 v.toNNReal
  rw [integral_add hx2 ((hx1.const_mul (-2 * δ)).fun_add (integrable_const (δ ^ 2))),
    integral_add (hx1.const_mul (-2 * δ)) (integrable_const (δ ^ 2)), integral_const_mul,
    integral_id_gaussianReal, h2, integral_const, smul_eq_mul, probReal_univ, one_mul]
  ring

/-- Variance of `(δ - X)^2` for `X ∼ N(0, v)`: `Var[(δ - X)^2] = 2 v^2 + 4 δ^2 v`. -/
theorem variance_const_sub_sq_gaussianReal (δ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Var[fun x : ℝ ↦ (δ - x) ^ 2; gaussianReal 0 v.toNNReal] = 2 * v ^ 2 + 4 * δ ^ 2 * v := by
  let μ := gaussianReal 0 v.toNNReal
  have hx1_int : Integrable (fun x : ℝ ↦ x) μ :=
    (integrable_pow_gaussianReal 0 v.toNNReal 1).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_pow_gaussianReal 0 v.toNNReal 2
  have hx3_int : Integrable (fun x : ℝ ↦ x ^ 3) μ := integrable_pow_gaussianReal 0 v.toNNReal 3
  have hx4_int : Integrable (fun x : ℝ ↦ x ^ 4) μ := integrable_pow_gaussianReal 0 v.toNNReal 4
  have hsq_mem : MemLp (fun x : ℝ ↦ (δ - x) ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have hexp4 : ∀ x : ℝ, ((δ - x) ^ 2) ^ 2 =
        x ^ 4 + ((-4 * δ) * x ^ 3 + ((6 * δ ^ 2) * x ^ 2 + ((-4 * δ ^ 3) * x + δ ^ 4))) :=
      fun x ↦ by ring
    simp_rw [hexp4]
    exact hx4_int.add ((hx3_int.const_mul _).add ((hx2_int.const_mul _).add
      ((hx1_int.const_mul _).add (integrable_const _))))
  rw [variance_eq_integral hsq_mem.aemeasurable]
  have hmean : ∫ x : ℝ, (δ - x) ^ 2 ∂μ = δ ^ 2 + v :=
    integral_const_sub_sq_gaussianReal δ hv
  have hint_eq : ∫ x : ℝ, ((δ - x) ^ 2 - μ[fun y : ℝ ↦ (δ - y) ^ 2]) ^ 2 ∂μ =
      ∫ x : ℝ, (x ^ 4 + ((-4 * δ) * x ^ 3 +
        ((4 * δ ^ 2 - 2 * v) * x ^ 2 + ((4 * δ * v) * x + v ^ 2)))) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change ((δ - x) ^ 2 - ∫ y : ℝ, (δ - y) ^ 2 ∂μ) ^ 2 = _
    rw [hmean]
    ring
  rw [hint_eq]
  have h2 : ∫ x : ℝ, x ^ 2 ∂μ = v := by
    simpa [μ, Real.coe_toNNReal v hv] using integral_sq_gaussianReal 0 v.toNNReal
  have h4 : ∫ x : ℝ, x ^ 4 ∂μ = 3 * v ^ 2 := by
    simpa [μ, Real.coe_toNNReal v hv] using integral_sub_pow_four_gaussianReal 0 v.toNNReal
  have hodd3 : ∫ x : ℝ, x ^ 3 ∂μ = 0 := by
    simpa [centralMoment, μ] using centralMoment_id_two_mul_add_one_gaussianReal 0 v.toNNReal 1
  rw [integral_add hx4_int ((hx3_int.const_mul _).fun_add ((hx2_int.const_mul _).fun_add
      ((hx1_int.const_mul _).fun_add (integrable_const (v ^ 2))))),
    integral_add (hx3_int.const_mul _) ((hx2_int.const_mul _).fun_add
      ((hx1_int.const_mul _).fun_add (integrable_const (v ^ 2)))),
    integral_add (hx2_int.const_mul _) ((hx1_int.const_mul _).fun_add (integrable_const (v ^ 2))),
    integral_add (hx1_int.const_mul _) (integrable_const (v ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    h4, hodd3, h2, integral_id_gaussianReal, integral_const, smul_eq_mul,
    probReal_univ, one_mul]
  ring

/-- Covariance of squared coordinates of a centered multivariate Gaussian vector `Z ∼ N(0, S)`:
`Cov[Z_i^2, Z_j^2] = 2 * S i j ^ 2`. -/
theorem covariance_sq_of_hasLaw_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 S) P) (i j : ι) :
    cov[fun ω ↦ Z ω i ^ 2, fun ω ↦ Z ω j ^ 2; P] = 2 * S i j ^ 2 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hcoord_law : ∀ k : ι, HasLaw (fun ω ↦ Z ω k) (gaussianReal 0 (S k k).toNNReal) P :=
    fun k ↦ (measurePreserving_eval_multivariateGaussian hS (μ := 0) (i := k)).fun_comp_hasLaw hZ
  have hi_mem : MemLp (fun ω ↦ Z ω i ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq
      ((hcoord_law i).aemeasurable.pow_const 2).aestronglyMeasurable).mpr ?_
    have hint4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 (S i i).toNNReal) :=
      (integrable_pow_gaussianReal 0 (S i i).toNNReal 4).congr
        (Filter.Eventually.of_forall fun x ↦ by ring)
    exact (hcoord_law i).integrable_fun_comp hint4
  have hj_mem : MemLp (fun ω ↦ Z ω j ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq
      ((hcoord_law j).aemeasurable.pow_const 2).aestronglyMeasurable).mpr ?_
    have hint4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 (S j j).toNNReal) :=
      (integrable_pow_gaussianReal 0 (S j j).toNNReal 4).congr
        (Filter.Eventually.of_forall fun x ↦ by ring)
    exact (hcoord_law j).integrable_fun_comp hint4
  rw [covariance_eq_sub hi_mem hj_mem]
  have hmul_eq : ∫ x : Ω, ((fun ω ↦ Z ω i ^ 2) * fun ω ↦ Z ω j ^ 2) x ∂P =
      ∫ ω, Z ω i ^ 2 * Z ω j ^ 2 ∂P := rfl
  rw [hmul_eq]
  have hprod : ∫ ω, Z ω i ^ 2 * Z ω j ^ 2 ∂P = S i i * S j j + 2 * S i j ^ 2 := by
    have h4 := HasLaw.integral_mul_mul_mul_sub_multivariateGaussian hZ hS i i j j
    have heq : ∀ ω, (Z ω i - (0 : EuclideanSpace ℝ ι) i) * (Z ω i - (0 : EuclideanSpace ℝ ι) i) *
        (Z ω j - (0 : EuclideanSpace ℝ ι) j) * (Z ω j - (0 : EuclideanSpace ℝ ι) j) =
        Z ω i ^ 2 * Z ω j ^ 2 := fun ω ↦ by
      simp only [Pi.zero_apply, WithLp.ofLp_zero, sub_zero]
      ring
    simp_rw [heq] at h4
    linarith
  have hi_sq : ∫ ω, Z ω i ^ 2 ∂P = S i i := by
    have hcomp := (hcoord_law i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change ∫ ω, Z ω i ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (S i i).toNNReal at hcomp
    rw [hcomp]
    simpa [Real.coe_toNNReal (S i i) hS.diag_nonneg] using
      integral_sq_gaussianReal 0 (S i i).toNNReal
  have hj_sq : ∫ ω, Z ω j ^ 2 ∂P = S j j := by
    have hcomp := (hcoord_law j).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change ∫ ω, Z ω j ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (S j j).toNNReal at hcomp
    rw [hcomp]
    simpa [Real.coe_toNNReal (S j j) hS.diag_nonneg] using
      integral_sq_gaussianReal 0 (S j j).toNNReal
  rw [hprod, hi_sq, hj_sq]
  ring

end SquaredGaussianMoments

/-! ### Part 3: Diagonal Multivariate Gaussian Independence -/

section DiagonalGaussianIndependence

/-- Distinct coordinates of a multivariate Gaussian vector with diagonal covariance matrix are
independent. -/
theorem indepFun_coord_of_hasLaw_multivariateGaussian_diagonal
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hZ : HasLaw Z (multivariateGaussian μ (Matrix.diagonal v)) P)
    {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P := by
  have hS : (Matrix.diagonal v).PosSemidef := Matrix.PosSemidef.diagonal hv
  let A : Matrix (Fin 1) ι ℝ := Matrix.of fun _ k ↦ if i = k then 1 else 0
  let B : Matrix (Fin 1) ι ℝ := Matrix.of fun _ k ↦ if j = k then 1 else 0
  have hcross : A * Matrix.diagonal v * B.transpose = 0 := by
    ext r c
    simp [A, B, Matrix.mul_apply, hij]
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hZ A B).mpr hcross
  have hprojA : (fun ω ↦ Z ω i) = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun ω ↦ A.toEuclideanLin (Z ω)) := by
    ext ω
    simp [A, Matrix.mulVec, dotProduct]
  have hprojB : (fun ω ↦ Z ω j) = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun ω ↦ B.toEuclideanLin (Z ω)) := by
    ext ω
    simp [B, Matrix.mulVec, dotProduct]
  rw [hprojA, hprojB]
  exact hind.comp (by fun_prop) (by fun_prop)

/-- Disjoint coordinate blocks of a multivariate Gaussian vector with diagonal covariance matrix are
independent. -/
theorem indepFun_subtypes_of_hasLaw_multivariateGaussian_diagonal
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (μ : EuclideanSpace ℝ ι) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hZ : HasLaw Z (multivariateGaussian μ (Matrix.diagonal v)) P)
    {I J : Finset ι} (hIJ : Disjoint I J) :
    IndepFun (fun ω (i : I) ↦ Z ω i) (fun ω (j : J) ↦ Z ω j) P := by
  have hS : (Matrix.diagonal v).PosSemidef := Matrix.PosSemidef.diagonal hv
  let A : Matrix I ι ℝ := Matrix.of fun i k ↦ if (i : ι) = k then 1 else 0
  let B : Matrix J ι ℝ := Matrix.of fun j k ↦ if (j : ι) = k then 1 else 0
  have hcross : A * Matrix.diagonal v * B.transpose = 0 := by
    ext i j
    have hne : (i : ι) ≠ (j : ι) := fun h ↦ Finset.disjoint_left.mp hIJ i.property (h ▸ j.property)
    simp [A, B, Matrix.mul_apply, hne]
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hZ A B).mpr hcross
  have hprojA : (fun ω (i : I) ↦ Z ω i) = (fun x : EuclideanSpace ℝ I ↦ x.ofLp) ∘
      (fun ω ↦ A.toEuclideanLin (Z ω)) := by
    ext ω i
    simp [A, Matrix.mulVec, dotProduct]
  have hprojB : (fun ω (j : J) ↦ Z ω j) = (fun x : EuclideanSpace ℝ J ↦ x.ofLp) ∘
      (fun ω ↦ B.toEuclideanLin (Z ω)) := by
    ext ω j
    simp [B, Matrix.mulVec, dotProduct]
  rw [hprojA, hprojB]
  exact hind.comp (by fun_prop) (by fun_prop)

end DiagonalGaussianIndependence

/-! ### Part 4: Univariate and Product-Indexed Gaussian Data Thinning -/

section UnivariateAndMultiAreaThinning

/-- Joint probability measure on `ℝ × ℝ` generating a Gaussian observation `Y ∼ N(θ, d)` and an
independent thinning perturbation `W ∼ N(0, ε * (1 - ε) * dTilde)`, where `dTilde` may differ
from `d` to model variance misspecification. -/
@[expose]
def thinningBaseMeasure (θ d dTilde ε : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal θ d.toNNReal).prod (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal)

lemma thinningBaseMeasure_def (θ d dTilde ε : ℝ) :
    thinningBaseMeasure θ d dTilde ε =
      (gaussianReal θ d.toNNReal).prod (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal) := rfl

instance isProbabilityMeasure_thinningBaseMeasure (θ d dTilde ε : ℝ) :
    IsProbabilityMeasure (thinningBaseMeasure θ d dTilde ε) := by
  rw [thinningBaseMeasure]
  infer_instance

/-- Full observation coordinate `Y = p.1` on the data-thinning sample space `ℝ × ℝ`. -/
@[expose]
def thinningFull (p : ℝ × ℝ) : ℝ := p.1

@[simp]
lemma thinningFull_apply (p : ℝ × ℝ) : thinningFull p = p.1 := rfl

@[fun_prop]
lemma measurable_thinningFull : Measurable thinningFull := measurable_fst

/-- Training split `Y^{(1)} = ε * Y + W` for thinning parameter `ε`. -/
@[expose]
def thinningTrain (ε : ℝ) (p : ℝ × ℝ) : ℝ := ε * p.1 + p.2

@[simp]
lemma thinningTrain_apply (ε : ℝ) (p : ℝ × ℝ) : thinningTrain ε p = ε * p.1 + p.2 := rfl

@[fun_prop]
lemma measurable_thinningTrain (ε : ℝ) : Measurable (thinningTrain ε) := by
  change Measurable fun p : ℝ × ℝ ↦ ε * p.1 + p.2
  fun_prop

/-- Test split `Y^{(2)} = (1 - ε) * Y - W` for thinning parameter `ε`. -/
@[expose]
def thinningTest (ε : ℝ) (p : ℝ × ℝ) : ℝ := (1 - ε) * p.1 - p.2

@[simp]
lemma thinningTest_apply (ε : ℝ) (p : ℝ × ℝ) : thinningTest ε p = (1 - ε) * p.1 - p.2 := rfl

@[fun_prop]
lemma measurable_thinningTest (ε : ℝ) : Measurable (thinningTest ε) := by
  change Measurable fun p : ℝ × ℝ ↦ (1 - ε) * p.1 - p.2
  fun_prop

/-- Reconstruction identity: the training and test splits sum identically to the full observation
`Y^{(1)} + Y^{(2)} = Y`. -/
theorem thinningTrain_add_thinningTest (ε : ℝ) (p : ℝ × ℝ) :
    thinningTrain ε p + thinningTest ε p = thinningFull p := by
  simp only [thinningTrain_apply, thinningTest_apply, thinningFull_apply]
  ring

/-- The test split equals the full observation minus the training split: `Y^{(2)} = Y - Y^{(1)}`. -/
theorem thinningTest_eq_full_sub_train (ε : ℝ) (p : ℝ × ℝ) :
    thinningTest ε p = thinningFull p - thinningTrain ε p := by
  simp only [thinningTest_apply, thinningFull_apply, thinningTrain_apply]
  ring

private lemma hasLaw_thinning_fst (θ d dTilde ε : ℝ) :
    HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal θ d.toNNReal)
      (thinningBaseMeasure θ d dTilde ε) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    change ((gaussianReal θ d.toNNReal).prod
      (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal)).map Prod.fst = gaussianReal θ d.toNNReal
    rw [Measure.map_fst_prod]
    simp

private lemma hasLaw_thinning_snd (θ d dTilde ε : ℝ) :
    HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal)
      (thinningBaseMeasure θ d dTilde ε) where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    change ((gaussianReal θ d.toNNReal).prod
      (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal)).map Prod.snd = _
    rw [Measure.map_snd_prod]
    simp

/-- Under `thinningBaseMeasure θ d dTilde ε`, the full observation `Y` has law `N(θ, d)`. -/
theorem hasLaw_thinningFull (θ d dTilde ε : ℝ) :
    HasLaw thinningFull (gaussianReal θ d.toNNReal) (thinningBaseMeasure θ d dTilde ε) :=
  hasLaw_thinning_fst θ d dTilde ε

/-- Conditional distribution of `thinningTrain ε` given `thinningFull`:
`Y^{(1)} | Y = y ∼ N(ε * y, ε * (1 - ε) * dTilde)`. -/
theorem condDistrib_thinningTrain (θ d dTilde ε : ℝ) :
    condDistrib (thinningTrain ε) thinningFull (thinningBaseMeasure θ d dTilde ε) =ᵐ[
        (thinningBaseMeasure θ d dTilde ε).map thinningFull]
      fun y ↦ gaussianReal (ε * y) (ε * (1 - ε) * dTilde).toNNReal := by
  let P := thinningBaseMeasure θ d dTilde ε
  have hind : IndepFun thinningFull (fun p : ℝ × ℝ ↦ p.2) P :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hf : Measurable (Function.uncurry fun y w : ℝ ↦ ε * y + w) := by fun_prop
  have hcd := condDistrib_comp_of_indepFun measurable_fst measurable_snd hind hf
  filter_upwards [hcd] with y hy
  change (condDistrib (fun ω : ℝ × ℝ ↦ ε * ω.1 + ω.2) Prod.fst P) y = _
  have haff : (fun w : ℝ ↦ ε * y + w) = fun w : ℝ ↦ ε * y + 1 * w := by
    ext w
    ring
  rw [hy, (hasLaw_thinning_snd θ d dTilde ε).map_eq, haff,
    gaussianReal_map_const_add_const_mul]
  congr 1
  · simp
  · ext
    simp

/-- Marginal law of `thinningTrain ε` under possibly misspecified variance `dTilde`:
`Y^{(1)} ∼ N(ε * θ, ε^2 * d + ε * (1 - ε) * dTilde)`. -/
theorem hasLaw_thinningTrain_misspecified (θ : ℝ) {d dTilde ε : ℝ}
    (hd : 0 ≤ d) (hdT : 0 ≤ dTilde) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasLaw (thinningTrain ε)
      (gaussianReal (ε * θ) (ε ^ 2 * d + ε * (1 - ε) * dTilde).toNNReal)
      (thinningBaseMeasure θ d dTilde ε) where
  aemeasurable := (measurable_thinningTrain ε).aemeasurable
  map_eq := by
    let P := thinningBaseMeasure θ d dTilde ε
    have hX1 : HasLaw (fun p : ℝ × ℝ ↦ ε * p.1)
        (gaussianReal (ε * θ) (NNReal.mk (ε ^ 2) (sq_nonneg ε) * d.toNNReal)) P := by
      have hlin : HasLaw (fun p : ℝ × ℝ ↦ 0 + ε * p.1)
          (gaussianReal (0 + ε * θ) (NNReal.mk (ε ^ 2) (sq_nonneg ε) * d.toNNReal)) P :=
        ⟨(by fun_prop), by
          change Measure.map ((fun x : ℝ ↦ 0 + ε * x) ∘ fun p : ℝ × ℝ ↦ p.1) P = _
          rw [← Measure.map_map (by fun_prop) measurable_fst,
            (hasLaw_thinning_fst θ d dTilde ε).map_eq, gaussianReal_map_const_add_const_mul]⟩
      simpa using hlin
    have hX2 := hasLaw_thinning_snd θ d dTilde ε
    have hind : IndepFun (fun p : ℝ × ℝ ↦ ε * p.1) (fun p : ℝ × ℝ ↦ p.2) P :=
      (indepFun_prod₀ aemeasurable_id aemeasurable_id).comp (by fun_prop) measurable_id
    have hadd := hind.hasLaw_add hX1 hX2
    rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
    have hv_nonneg : 0 ≤ ε * (1 - ε) * dTilde :=
      mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hdT
    change Measure.map ((fun p : ℝ × ℝ ↦ ε * p.1) + fun p : ℝ × ℝ ↦ p.2) P = _
    rw [hadd.map_eq]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal d hd,
      Real.coe_toNNReal _ hv_nonneg,
      Real.coe_toNNReal _ (add_nonneg (mul_nonneg (sq_nonneg ε) hd) hv_nonneg)]

/-- Marginal law of `thinningTest ε` under possibly misspecified variance `dTilde`:
`Y^{(2)} ∼ N((1 - ε) * θ, (1 - ε)^2 * d + ε * (1 - ε) * dTilde)`. -/
theorem hasLaw_thinningTest_misspecified (θ : ℝ) {d dTilde ε : ℝ}
    (hd : 0 ≤ d) (hdT : 0 ≤ dTilde) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasLaw (thinningTest ε)
      (gaussianReal ((1 - ε) * θ) ((1 - ε) ^ 2 * d + ε * (1 - ε) * dTilde).toNNReal)
      (thinningBaseMeasure θ d dTilde ε) where
  aemeasurable := (measurable_thinningTest ε).aemeasurable
  map_eq := by
    let P := thinningBaseMeasure θ d dTilde ε
    have hX1 : HasLaw (fun p : ℝ × ℝ ↦ (1 - ε) * p.1)
        (gaussianReal ((1 - ε) * θ)
          (NNReal.mk ((1 - ε) ^ 2) (sq_nonneg (1 - ε)) * d.toNNReal)) P := by
      have hlin : HasLaw (fun p : ℝ × ℝ ↦ 0 + (1 - ε) * p.1)
          (gaussianReal (0 + (1 - ε) * θ)
            (NNReal.mk ((1 - ε) ^ 2) (sq_nonneg (1 - ε)) * d.toNNReal)) P :=
        ⟨(by fun_prop), by
          change Measure.map ((fun x : ℝ ↦ 0 + (1 - ε) * x) ∘ fun p : ℝ × ℝ ↦ p.1) P = _
          rw [← Measure.map_map (by fun_prop) measurable_fst,
            (hasLaw_thinning_fst θ d dTilde ε).map_eq, gaussianReal_map_const_add_const_mul]⟩
      simpa using hlin
    have hX2 : HasLaw (fun p : ℝ × ℝ ↦ -p.2)
        (gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal) P :=
      ⟨(by fun_prop), by
        change Measure.map ((fun x : ℝ ↦ -x) ∘ fun p : ℝ × ℝ ↦ p.2) P = _
        rw [← Measure.map_map measurable_neg measurable_snd,
          (hasLaw_thinning_snd θ d dTilde ε).map_eq, gaussianReal_map_neg, neg_zero]⟩
    have hind : IndepFun (fun p : ℝ × ℝ ↦ (1 - ε) * p.1) (fun p : ℝ × ℝ ↦ -p.2) P :=
      (indepFun_prod₀ aemeasurable_id aemeasurable_id).comp (by fun_prop) measurable_neg
    have hsub : thinningTest ε = (fun p : ℝ × ℝ ↦ (1 - ε) * p.1) + (fun p : ℝ × ℝ ↦ -p.2) := by
      ext p
      simp [sub_eq_add_neg]
    rw [hsub]
    have hadd := hind.hasLaw_add hX1 hX2
    rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
    have hv_nonneg : 0 ≤ ε * (1 - ε) * dTilde :=
      mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hdT
    rw [hadd.map_eq]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal d hd,
      Real.coe_toNNReal _ hv_nonneg,
      Real.coe_toNNReal _ (add_nonneg (mul_nonneg (sq_nonneg (1 - ε)) hd) hv_nonneg)]

/-- Well-specified marginal law of the training split: `Y^{(1)} ∼ N(ε * θ, ε * d)`. -/
theorem hasLaw_thinningTrain (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasLaw (thinningTrain ε) (gaussianReal (ε * θ) (ε * d).toNNReal)
      (thinningBaseMeasure θ d d ε) := by
  have h := hasLaw_thinningTrain_misspecified θ hd hd hε0 hε1
  have halg : ε ^ 2 * d + ε * (1 - ε) * d = ε * d := by ring
  rwa [halg] at h

/-- Well-specified marginal law of the test split: `Y^{(2)} ∼ N((1 - ε) * θ, (1 - ε) * d)`. -/
theorem hasLaw_thinningTest (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasLaw (thinningTest ε) (gaussianReal ((1 - ε) * θ) ((1 - ε) * d).toNNReal)
      (thinningBaseMeasure θ d d ε) := by
  have h := hasLaw_thinningTest_misspecified θ hd hd hε0 hε1
  have halg : (1 - ε) ^ 2 * d + ε * (1 - ε) * d = (1 - ε) * d := by ring
  rwa [halg] at h

/-- Rescaled training direct estimate law: `Y^{(1)} / ε ∼ N(θ, d / ε)` for `ε ∈ (0, 1)`. -/
theorem hasLaw_thinningTrain_div (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    HasLaw (fun p ↦ thinningTrain ε p / ε) (gaussianReal θ (d / ε).toNNReal)
      (thinningBaseMeasure θ d d ε) where
  aemeasurable := ((measurable_thinningTrain ε).div_const ε).aemeasurable
  map_eq := by
    have htr := hasLaw_thinningTrain θ hd hε0.le hε1.le
    have hfun : (fun p ↦ thinningTrain ε p / ε) = (fun x : ℝ ↦ 0 + ε⁻¹ * x) ∘ thinningTrain ε := by
      ext p
      simp [div_eq_inv_mul]
    rw [hfun, ← Measure.map_map (by fun_prop) (measurable_thinningTrain ε), htr.map_eq,
      gaussianReal_map_const_add_const_mul]
    congr 1
    · rw [zero_add]
      field_simp [hε0.ne']
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg hε0.le hd),
        Real.coe_toNNReal _ (div_nonneg hd hε0.le)]
      field_simp [hε0.ne']

/-- Rescaled test direct estimate law: `Y^{(2)} / (1 - ε) ∼ N(θ, d / (1 - ε))` for `ε ∈ (0, 1)`. -/
theorem hasLaw_thinningTest_div (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) :
    HasLaw (fun p ↦ thinningTest ε p / (1 - ε)) (gaussianReal θ (d / (1 - ε)).toNNReal)
      (thinningBaseMeasure θ d d ε) where
  aemeasurable := ((measurable_thinningTest ε).div_const (1 - ε)).aemeasurable
  map_eq := by
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hte := hasLaw_thinningTest θ hd hε0.le hε1.le
    have hfun : (fun p ↦ thinningTest ε p / (1 - ε)) =
        (fun x : ℝ ↦ 0 + (1 - ε)⁻¹ * x) ∘ thinningTest ε := by
      ext p
      simp [div_eq_inv_mul]
    rw [hfun, ← Measure.map_map (by fun_prop) (measurable_thinningTest ε), hte.map_eq,
      gaussianReal_map_const_add_const_mul]
    congr 1
    · rw [zero_add]
      field_simp [h1ε.ne']
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg h1ε.le hd),
        Real.coe_toNNReal _ (div_nonneg hd h1ε.le)]
      field_simp [h1ε.ne']

/-- Covariance between training and test splits under variance misspecification `dTilde`
(Neufeld et al. 2024, Proposition 10):
`Cov[Y^{(1)}, Y^{(2)}] = ε * (1 - ε) * (d - dTilde)`. -/
theorem covariance_thinningTrain_thinningTest (θ : ℝ) {d dTilde ε : ℝ}
    (hd : 0 ≤ d) (hdT : 0 ≤ dTilde) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    cov[thinningTrain ε, thinningTest ε; thinningBaseMeasure θ d dTilde ε] =
      ε * (1 - ε) * (d - dTilde) := by
  let P := thinningBaseMeasure θ d dTilde ε
  let vW : ℝ := ε * (1 - ε) * dTilde
  have hvW : 0 ≤ vW := mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hdT
  have hY_law := hasLaw_thinning_fst θ d dTilde ε
  have hW_law := hasLaw_thinning_snd θ d dTilde ε
  have hY_mem : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 P :=
    hY_law.memLp (memLp_id_gaussianReal' (μ := θ) (v := d.toNNReal) 2 ENNReal.ofNat_ne_top)
  have hW_mem : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 P :=
    hW_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := vW.toNNReal) 2 ENNReal.ofNat_ne_top)
  have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2) P :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hcov_YW : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; P] = 0 :=
    hind.covariance_eq_zero hY_mem hW_mem
  have hcov_WY : cov[fun p : ℝ × ℝ ↦ p.2, fun p : ℝ × ℝ ↦ p.1; P] = 0 :=
    (covariance_comm _ _).trans hcov_YW
  have hvar_Y : Var[fun p : ℝ × ℝ ↦ p.1; P] = d := by
    rw [hY_law.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal d hd]
  have hvar_W : Var[fun p : ℝ × ℝ ↦ p.2; P] = vW := by
    rw [hW_law.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal vW hvW]
  have htr_eq : thinningTrain ε = (fun p : ℝ × ℝ ↦ ε * p.1) + (fun p : ℝ × ℝ ↦ p.2) := rfl
  have hte_eq : thinningTest ε = (fun p : ℝ × ℝ ↦ (1 - ε) * p.1) - (fun p : ℝ × ℝ ↦ p.2) := rfl
  change cov[thinningTrain ε, thinningTest ε; P] = _
  rw [htr_eq, hte_eq,
    covariance_add_left (hY_mem.const_mul ε) hW_mem ((hY_mem.const_mul (1 - ε)).sub hW_mem),
    covariance_sub_right (hY_mem.const_mul ε) (hY_mem.const_mul (1 - ε)) hW_mem,
    covariance_sub_right hW_mem (hY_mem.const_mul (1 - ε)) hW_mem,
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_self hY_mem.aemeasurable,
    covariance_self hW_mem.aemeasurable, hcov_YW, hcov_WY, hvar_Y, hvar_W]
  simp only [vW]
  ring

/-- Conditional covariance between `Y^{(1)}` and `Y^{(2)}` given the observed value `Y = y` is
`-ε * (1 - ε) * dTilde`. -/
theorem covariance_thinningTrain_thinningTest_cond (y dTilde ε : ℝ)
    (hdT : 0 ≤ dTilde) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    cov[fun w : ℝ ↦ ε * y + w, fun w : ℝ ↦ (1 - ε) * y - w;
        gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal] =
      -(ε * (1 - ε) * dTilde) := by
  let μ := gaussianReal 0 (ε * (1 - ε) * dTilde).toNNReal
  have hvW : 0 ≤ ε * (1 - ε) * dTilde := mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hdT
  have hw_mem : MemLp (fun w : ℝ ↦ w) 2 μ :=
    memLp_id_gaussianReal' (μ := 0) (v := (ε * (1 - ε) * dTilde).toNNReal) 2 ENNReal.ofNat_ne_top
  have hw1 : Integrable (fun w : ℝ ↦ w) μ := hw_mem.integrable one_le_two
  change cov[fun w : ℝ ↦ ε * y + w, fun w : ℝ ↦ (1 - ε) * y - w; μ] = _
  rw [covariance_const_add_left hw1 (ε * y), covariance_const_sub_right hw1 ((1 - ε) * y),
    covariance_self hw_mem.aemeasurable]
  change -Var[id; μ] = _
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hvW]

/-- Marginal independence of the training and test splits `Y^{(1)} ⟂ Y^{(2)}` under well-specified
Gaussian data thinning `dTilde = d`. -/
theorem indepFun_thinningTrain_thinningTest (θ : ℝ) {d ε : ℝ}
    (hd : 0 ≤ d) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IndepFun (thinningTrain ε) (thinningTest ε) (thinningBaseMeasure θ d d ε) := by
  let P := thinningBaseMeasure θ d d ε
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d, ε * (1 - ε) * d]
  have hv_nonneg : ∀ i : Fin 2, 0 ≤ (![d, ε * (1 - ε) * d] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hd
    · exact mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hd
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal hv_nonneg
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hφ_law : HasLaw φ (multivariateGaussian m S) P := by
    refine ⟨(by fun_prop : Measurable φ).aemeasurable, ?_⟩
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![√d, √(ε * (1 - ε) * d)]
    have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      Matrix.PosSemidef.one L m
    rw [Matrix.mul_one] at hmap
    have hLcov : L * L.transpose = S := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [L, S, Matrix.mul_apply] using Real.mul_self_sqrt hd
      · simp [L, S, Matrix.mul_apply]
      · simp [L, S, Matrix.mul_apply]
      · simpa [L, S, Matrix.mul_apply] using
          Real.mul_self_sqrt (mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hd)
    have hLzero : L.toEuclideanLin 0 + m = m := by simp
    have hStd_pi : P = ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).map
        (fun x : Fin 2 → ℝ ↦ (θ + √d * x 0, √(ε * (1 - ε) * d) * x 1)) := by
      let f0 : ℝ → ℝ := fun x ↦ θ + √d * x
      let f1 : ℝ → ℝ := fun x ↦ 0 + √(ε * (1 - ε) * d) * x
      have hf0_map : (gaussianReal 0 1).map f0 = gaussianReal θ d.toNNReal := by
        rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
        congr 1
        apply NNReal.coe_injective
        rw [NNReal.coe_mk, Real.sq_sqrt hd, Real.coe_toNNReal d hd]
      have hf1_map : (gaussianReal 0 1).map f1 =
          gaussianReal 0 (ε * (1 - ε) * d).toNNReal := by
        rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
        congr 1
        apply NNReal.coe_injective
        have hv1 : 0 ≤ ε * (1 - ε) * d := mul_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hε1)) hd
        rw [NNReal.coe_mk, Real.sq_sqrt hv1, Real.coe_toNNReal _ hv1]
      let g : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then f0 else f1
      have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by fin_cases i <;> dsimp [g] <;> fun_prop
      let μ₂ : Fin 2 → Measure ℝ := fun i ↦ (gaussianReal 0 1).map (g i)
      have hpi_map : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (fun x i ↦ g i (x i)) =
          Measure.pi μ₂ :=
        Measure.pi_map_pi fun i ↦ (hg_meas i).aemeasurable
      have hpair_eq : (Measure.pi μ₂).map (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) = P := by
        rw [(measurePreserving_piFinTwo μ₂).map_eq]
        simp [μ₂, g, hf0_map, hf1_map, P, thinningBaseMeasure]
      rw [← hpair_eq, ← hpi_map, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
      refine congrArg (fun h ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map h) ?_
      ext x
      · simp [g, f0]
      · simp [g, f1]
    rw [hStd_pi, Measure.map_map (by fun_prop) (by fun_prop), ← hLcov, ← hLzero, ← hmap,
      multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (fun h ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map h) ?_
    ext x i
    fin_cases i
    · simp [φ, L, m, Matrix.mulVec, dotProduct, add_comm]
    · simp [φ, L, m, Matrix.mulVec, dotProduct]
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then ε else 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 - ε else -1
  have hcross : A * S * B.transpose = 0 := by
    ext r c
    fin_cases r
    fin_cases c
    simp [A, B, S, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hφ_law A B).mpr hcross
  have hA_eq : thinningTrain ε = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun p ↦ A.toEuclideanLin (φ p)) := by
    ext p
    simp [A, φ, Matrix.vecHead, Matrix.vecTail]
    ring
  have hB_eq : thinningTest ε = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun p ↦ B.toEuclideanLin (φ p)) := by
    ext p
    simp [B, φ, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [hA_eq, hB_eq]
  exact hind.comp (by fun_prop) (by fun_prop)

/-- Independent product data-thinning probability measure indexed by a finite type `ι`. -/
@[expose]
def multiAreaThinningMeasure {ι : Type*} [Fintype ι] (θ d : ι → ℝ) (ε : ℝ) :
    Measure (ι → ℝ × ℝ) :=
  Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε

lemma multiAreaThinningMeasure_def {ι : Type*} [Fintype ι] (θ d : ι → ℝ) (ε : ℝ) :
    multiAreaThinningMeasure θ d ε =
      Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε := rfl

instance isProbabilityMeasure_multiAreaThinningMeasure
    {ι : Type*} [Fintype ι] (θ d : ι → ℝ) (ε : ℝ) :
    IsProbabilityMeasure (multiAreaThinningMeasure θ d ε) := by
  rw [multiAreaThinningMeasure]
  infer_instance

/-- Full observation vector across all coordinates `i : ι`. -/
@[expose]
def multiAreaFull {ι : Type*} (ω : ι → ℝ × ℝ) (i : ι) : ℝ := thinningFull (ω i)

@[simp]
lemma multiAreaFull_apply {ι : Type*} (ω : ι → ℝ × ℝ) (i : ι) :
    multiAreaFull ω i = (ω i).1 := rfl

/-- Training split vector across all coordinates `i : ι`. -/
@[expose]
def multiAreaTrain {ι : Type*} (ε : ℝ) (ω : ι → ℝ × ℝ) (i : ι) : ℝ := thinningTrain ε (ω i)

@[simp]
lemma multiAreaTrain_apply {ι : Type*} (ε : ℝ) (ω : ι → ℝ × ℝ) (i : ι) :
    multiAreaTrain ε ω i = ε * (ω i).1 + (ω i).2 := rfl

/-- Test split vector across all coordinates `i : ι`. -/
@[expose]
def multiAreaTest {ι : Type*} (ε : ℝ) (ω : ι → ℝ × ℝ) (i : ι) : ℝ := thinningTest ε (ω i)

@[simp]
lemma multiAreaTest_apply {ι : Type*} (ε : ℝ) (ω : ι → ℝ × ℝ) (i : ι) :
    multiAreaTest ε ω i = (1 - ε) * (ω i).1 - (ω i).2 := rfl

/-- Marginal Gaussian law of each training coordinate under `multiAreaThinningMeasure`. -/
theorem hasLaw_multiAreaTrain_coord
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : ι) :
    HasLaw (fun ω ↦ multiAreaTrain ε ω i) (gaussianReal (ε * θ i) (ε * d i).toNNReal)
      (multiAreaThinningMeasure θ d ε) :=
  (hasLaw_thinningTrain (θ i) (hd i) hε0 hε1).comp
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Marginal Gaussian law of each test coordinate under `multiAreaThinningMeasure`. -/
theorem hasLaw_multiAreaTest_coord
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : ι) :
    HasLaw (fun ω ↦ multiAreaTest ε ω i)
      (gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal)
      (multiAreaThinningMeasure θ d ε) :=
  (hasLaw_thinningTest (θ i) (hd i) hε0 hε1).comp
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Joint independence of the training vector `Y^{(1)}` and test vector `Y^{(2)}` across all
coordinates under `multiAreaThinningMeasure`. -/
theorem indepFun_multiAreaTrain_multiAreaTest
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IndepFun (multiAreaTrain ε) (multiAreaTest ε) (multiAreaThinningMeasure θ d ε) := by
  let P := multiAreaThinningMeasure θ d ε
  let μ : ι → Measure ℝ := fun i ↦ gaussianReal (ε * θ i) (ε * d i).toNNReal
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal
  have htr_meas : Measurable (multiAreaTrain (ι := ι) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte_meas : Measurable (multiAreaTest (ι := ι) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  have htr_law : HasLaw (multiAreaTrain ε) (Measure.pi μ) P :=
    ⟨htr_meas.aemeasurable, by
      change (Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
        (fun ω i ↦ thinningTrain ε (ω i)) = _
      rw [Measure.pi_map_pi fun i ↦ (measurable_thinningTrain ε).aemeasurable]
      simp_rw [fun i ↦ (hasLaw_thinningTrain (θ i) (hd i) hε0 hε1).map_eq, μ]⟩
  have hte_law : HasLaw (multiAreaTest ε) (Measure.pi ν) P :=
    ⟨hte_meas.aemeasurable, by
      change (Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
        (fun ω i ↦ thinningTest ε (ω i)) = _
      rw [Measure.pi_map_pi fun i ↦ (measurable_thinningTest ε).aemeasurable]
      simp_rw [fun i ↦ (hasLaw_thinningTest (θ i) (hd i) hε0 hε1).map_eq, ν]⟩
  have hpair_coord : ∀ i : ι,
      HasLaw (fun p : ℝ × ℝ ↦ (thinningTrain ε p, thinningTest ε p)) ((μ i).prod (ν i))
        (thinningBaseMeasure (θ i) (d i) (d i) ε) :=
    fun i ↦ (indepFun_iff_hasLaw_prodMk_prod
      (hasLaw_thinningTrain (θ i) (hd i) hε0 hε1)
      (hasLaw_thinningTest (θ i) (hd i) hε0 hε1)).mp
      (indepFun_thinningTrain_thinningTest (θ i) (hd i) hε0 hε1)
  have hpair_meas :
      Measurable (fun ω : ι → ℝ × ℝ ↦ fun i ↦ (multiAreaTrain ε ω i, multiAreaTest ε ω i)) := by
    rw [measurable_pi_iff]
    exact fun i ↦
      ((measurable_thinningTrain ε).prodMk (measurable_thinningTest ε)).comp
        (measurable_pi_apply i)
  have hpair_pi : HasLaw (fun ω : ι → ℝ × ℝ ↦ fun i ↦ (multiAreaTrain ε ω i, multiAreaTest ε ω i))
      (Measure.pi fun i ↦ (μ i).prod (ν i)) P :=
    ⟨hpair_meas.aemeasurable, by
      change (Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
        (fun ω i ↦ (thinningTrain ε (ω i), thinningTest ε (ω i))) = _
      rw [Measure.pi_map_pi fun i ↦
        ((measurable_thinningTrain ε).prodMk (measurable_thinningTest ε)).aemeasurable]
      simp_rw [fun i ↦ (hpair_coord i).map_eq]⟩
  have hprod : HasLaw (fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω))
      ((Measure.pi μ).prod (Measure.pi ν)) P :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ ν).fun_comp_hasLaw hpair_pi
  exact (indepFun_iff_hasLaw_prodMk_prod htr_law hte_law).mpr hprod

/-- Pairwise independence across areas of the training split coordinates. -/
theorem pairwise_indepFun_multiAreaTrain
    {ι : Type*} [Fintype ι] (θ d : ι → ℝ) (ε : ℝ) :
    Pairwise fun i j ↦ IndepFun (fun ω ↦ multiAreaTrain ε ω i)
      (fun ω ↦ multiAreaTrain ε ω j) (multiAreaThinningMeasure θ d ε) := by
  have hind : iIndepFun (fun i : ι ↦ fun ω : ι → ℝ × ℝ ↦ ω i) (multiAreaThinningMeasure θ d ε) :=
    iIndepFun_pi fun i ↦ aemeasurable_id
  intro i j hij
  exact (hind.indepFun hij).comp (measurable_thinningTrain ε) (measurable_thinningTrain ε)

/-- Pairwise independence across areas of the test split coordinates. -/
theorem pairwise_indepFun_multiAreaTest
    {ι : Type*} [Fintype ι] (θ d : ι → ℝ) (ε : ℝ) :
    Pairwise fun i j ↦ IndepFun (fun ω ↦ multiAreaTest ε ω i)
      (fun ω ↦ multiAreaTest ε ω j) (multiAreaThinningMeasure θ d ε) := by
  have hind : iIndepFun (fun i : ι ↦ fun ω : ι → ℝ × ℝ ↦ ω i) (multiAreaThinningMeasure θ d ε) :=
    iIndepFun_pi fun i ↦ aemeasurable_id
  intro i j hij
  exact (hind.indepFun hij).comp (measurable_thinningTest ε) (measurable_thinningTest ε)

end UnivariateAndMultiAreaThinning

end ProbabilityTheory.DataThinning
