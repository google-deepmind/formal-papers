/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.SchwartzBruhat

import TauCeti.NumberTheory.LFunctions.Theta.Inversion

/-!
# Global Polar Hyperplanes and Differentiation of the Adelic Fourier Transform

For a number field $F$, this module establishes integrability of global adelic Schwartz--Bruhat
functions under the additive Tamagawa measure, placewise factorization of the adelic Fourier
transform for elementary finite-place products, differentiation under the integral sign for
one-parameter idelic flows, and invariance of the global polar hyperplanes under directional
derivatives. All declarations in this module are proved unconditionally under standard Lean
axioms.

## Main declarations

* `GlobalNumberFields.integrable_localSchwartz_normalizedFiniteAddHaar`,
  `GlobalNumberFields.integrable_pureTensor_adeleTamagawa`,
  `GlobalNumberFields.integrable_of_mem_adelicSchwartz`: integrability of finite-adelic local
  Schwartz functions, pure tensors, and elements of `AdelicSchwartz F`.
* `GlobalNumberFields.finitePlaceFactor`, `GlobalNumberFields.finitePlaceFactor_def`,
  `GlobalNumberFields.finitePlaceFactor_of_mem`, `GlobalNumberFields.finitePlaceFactor_of_notMem`,
  `GlobalNumberFields.integral_finitePlaceProd_mul_finiteStdAddChar`,
  `GlobalNumberFields.adelicFourier_pureTensor`,
  `GlobalNumberFields.adelicFourier_pureTensor_finitePlaceProd`,
  `GlobalNumberFields.adelicFourier_dirDeriv_pureTensor_finitePlaceProd`:
  infinite-times-finite and placewise factorized adelic Fourier transform formulas.
* `GlobalNumberFields.evalZero`, `GlobalNumberFields.evalZero_apply`,
  `GlobalNumberFields.kerEvalZero`, `GlobalNumberFields.kerEvalZero_def`,
  `GlobalNumberFields.mem_kerEvalZero_iff`,
  `GlobalNumberFields.evalFourierZero`, `GlobalNumberFields.evalFourierZero_apply`,
  `GlobalNumberFields.kerEvalFourierZero`, `GlobalNumberFields.kerEvalFourierZero_def`,
  `GlobalNumberFields.mem_kerEvalFourierZero_iff`,
  `GlobalNumberFields.polarZeroSubmodule`, `GlobalNumberFields.polarZeroSubmodule_def`,
  `GlobalNumberFields.mem_polarZeroSubmodule_iff`: evaluation functionals at $0$ and $\widehat{0}$
  and the polar hyperplane submodules of `AdelicSchwartz F`.
* `GlobalNumberFields.hasDerivAt_integral_mixedOneParamCurve_mul`,
  `GlobalNumberFields.hasDerivAt_integral_mixedOneParamCurve_mul_of_hasCompactSupport`,
  `GlobalNumberFields.hasDerivAt_adelicFourier_dirDeriv`,
  `GlobalNumberFields.tendsto_adelicFourier_dirDeriv`: differentiation under the integral sign for
  archimedean and global adelic Fourier integrals along one-parameter subgroups.
* `GlobalNumberFields.evalZero_dirDeriv`,
  `GlobalNumberFields.evalFourierZero_dirDeriv`,
  `GlobalNumberFields.dirDeriv_mem_kerEvalZero`,
  `GlobalNumberFields.dirDeriv_mem_kerEvalFourierZero`,
  `GlobalNumberFields.dirDeriv_mem_polarZeroSubmodule`,
  `GlobalNumberFields.evalFourierZero_dirDeriv_eq_zero_iff`:
  exact Fourier-at-zero differentiation identity and preservation of the polar hyperplanes.
* `GlobalNumberFields.evalFourierZero_stdGaussian`,
  `GlobalNumberFields.evalFourierZero_stdGaussian_ne_zero`,
  `GlobalNumberFields.evalFourierZero_dirDeriv_stdGaussian_ideleNormSection_ne_zero`,
  `GlobalNumberFields.evalFourierZero_stdGaussian_rat`,
  `GlobalNumberFields.evalFourierZero_dirDeriv_stdGaussian_rat`:
  exact Gaussian evaluations witnessing sharpness over every number field $F$ and over $\mathbb{Q}$.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
open scoped ENNReal NNReal Pointwise SchwartzMap

open TauCeti.GlobalNumberFields

namespace GlobalNumberFields

attribute [local instance] Classical.propDecidable

/-! ### Integrability and Placewise Factorization -/

section FiniteIntegrability

variable (F : Type*) [Field F] [NumberField F]

/-- Every locally constant compactly supported function on the finite adeles is integrable with
respect to `normalizedFiniteAddHaar F`. -/
theorem integrable_localSchwartz_normalizedFiniteAddHaar
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    Integrable f_f (normalizedFiniteAddHaar F) := by
  have : (normalizedFiniteAddHaar F).IsAddHaarMeasure :=
    isAddHaarMeasure_normalizedFiniteAddHaar F
  exact (TauCeti.mem_localSchwartz_iff.mp hf_f).1.continuous.integrable_of_hasCompactSupport
    (TauCeti.mem_localSchwartz_iff.mp hf_f).2

/-- The local factor at a finite place `v` of an elementary finite-place product `finitePlaceProd`:
`φ ⟨v, hv⟩` for `v ∈ S`, and the indicator function of `𝒪_v` for `v ∉ S`. -/
def finitePlaceFactor (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (v : HeightOneSpectrum (𝓞 F))
    (y : v.adicCompletion F) : ℂ :=
  if hv : v ∈ S then φ ⟨v, hv⟩ y
  else (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) y

/-- Definitional expansion of `finitePlaceFactor`. -/
theorem finitePlaceFactor_def (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (v : HeightOneSpectrum (𝓞 F))
    (y : v.adicCompletion F) :
    finitePlaceFactor F S φ v y =
      if hv : v ∈ S then φ ⟨v, hv⟩ y
      else (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) y :=
  by rfl

/-- On a place `v ∈ S`, `finitePlaceFactor F S φ v` equals `φ ⟨v, hv⟩`. -/
@[simp, grind =]
theorem finitePlaceFactor_of_mem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {φ : ∀ v : S, v.val.adicCompletion F → ℂ} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S)
    (y : v.adicCompletion F) : finitePlaceFactor F S φ v y = φ ⟨v, hv⟩ y := by
  rw [finitePlaceFactor_def, dite_eq_left_of_eq_true (eq_true hv)]

/-- On a place `v ∉ S`, `finitePlaceFactor F S φ v` is the indicator of `𝒪_v`. -/
@[simp, grind =]
theorem finitePlaceFactor_of_notMem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {φ : ∀ v : S, v.val.adicCompletion F → ℂ} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S)
    (y : v.adicCompletion F) :
    finitePlaceFactor F S φ v y =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) y := by
  rw [finitePlaceFactor_def, dite_eq_right_of_eq_false (eq_false hv)]

/-- Placewise factorization of the finite-adele Fourier integral of an elementary finite-place
product `finitePlaceProd F S φ`. -/
theorem integral_finitePlaceProd_mul_finiteStdAddChar
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (x : FiniteAdeleRing (𝓞 F) F) :
    ∫ y, finitePlaceProd F S φ y * finiteStdAddChar F (x * y) ∂(normalizedFiniteAddHaar F) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ∫ y_v, finitePlaceFactor F S φ v y_v * localPlaceAddChar F v (x v * y_v)
          ∂(localAddHaar F v) := by
  let S' : Finset (HeightOneSpectrum (𝓞 F)) :=
    S ∪ (FiniteAdeleRing.finite_valued_one_lt x).toFinset
  have hS_sub : S ⊆ S' := Finset.subset_union_left
  have hx_int : ∀ {v : HeightOneSpectrum (𝓞 F)}, v ∉ S' → x v ∈ v.adicCompletionIntegers F := by
    intro v hv; rw [HeightOneSpectrum.mem_adicCompletionIntegers]; by_contra hlt; push Not at hlt
    exact hv (Finset.mem_union_right S
      ((FiniteAdeleRing.finite_valued_one_lt x).mem_toFinset.mpr hlt))
  have hintegrand : ∀ y : FiniteAdeleRing (𝓞 F) F,
      finitePlaceProd F S φ y * finiteStdAddChar F (x * y) =
        if ∀ v ∉ S', y v ∈ v.adicCompletionIntegers F then
          ∏ v : S',
            finitePlaceFactor F S φ v.val (y v.val) * localPlaceAddChar F v.val (x v.val * y v.val)
        else 0 := fun y ↦ by
    by_cases hy' : ∀ v ∉ S', y v ∈ v.adicCompletionIntegers F
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hy').elim, finiteStdAddChar_eq_finprod_localPlaceAddChar,
        finprod_eq_prod_of_mulSupport_subset _ (s := S') (fun v hv ↦ by
          by_contra hnv
          have hxy : (x * y) v ∈ v.adicCompletionIntegers F := mul_mem (hx_int hnv) (hy' v hnv)
          rw [Function.mem_mulSupport,
            localPlaceAddChar_eq_one_of_mem_adicCompletionIntegers F v hxy] at hv
          exact hv rfl),
        ← Finset.prod_coe_sort S' (fun v ↦ localPlaceAddChar F v ((x * y) v)),
        Finset.prod_mul_distrib]
      congr 1
      by_cases hy : ∀ v ∉ S, y v ∈ v.adicCompletionIntegers F
      · rw [finitePlaceProd_apply_of_mem F hy,
          Finset.prod_coe_sort S' (fun v ↦ finitePlaceFactor F S φ v (y v)),
          ← Finset.prod_subset hS_sub fun v _ hvS ↦ by
            rw [finitePlaceFactor_of_notMem F hvS, Set.indicator_of_mem (hy v hvS)],
          ← Finset.prod_coe_sort S (fun v ↦ finitePlaceFactor F S φ v (y v))]
        exact Finset.prod_congr rfl fun v _ ↦ (finitePlaceFactor_of_mem F v.property _).symm
      · rw [finitePlaceProd_apply_of_notMem F hy]
        push Not at hy; obtain ⟨v₀, hv₀S, hv₀y⟩ := hy
        have hv₀S' : v₀ ∈ S' := by by_contra hnot; exact hv₀y (hy' v₀ hnot)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨v₀, hv₀S'⟩ : S')) ?_
        rw [finitePlaceFactor_of_notMem F hv₀S, Set.indicator_of_notMem hv₀y]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hy' h).elim, finitePlaceProd_apply_of_notMem F
        fun h ↦ hy' fun v hv ↦ h v fun hvS ↦ hv (hS_sub hvS), zero_mul]
  simp_rw [hintegrand]
  rw [integral_finiteAdele_awayDecomposition F S'
      (fun v y_v ↦ finitePlaceFactor F S φ v.val y_v * localPlaceAddChar F v.val (x v.val * y_v)),
    Finset.prod_coe_sort S' (fun v ↦ ∫ y_v,
      finitePlaceFactor F S φ v y_v * localPlaceAddChar F v (x v * y_v) ∂(localAddHaar F v))]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ (s := S') fun v hv ↦ ?_
  by_contra hnv
  have hfun : (fun y_v : v.adicCompletion F ↦
      finitePlaceFactor F S φ v y_v * localPlaceAddChar F v (x v * y_v)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) := by
    ext y_v; rw [finitePlaceFactor_of_notMem F fun h ↦ hnv (hS_sub h)]
    by_cases hy : y_v ∈ v.adicCompletionIntegers F
    · rw [Set.indicator_of_mem hy, one_mul,
        localPlaceAddChar_eq_one_of_mem_adicCompletionIntegers F v (mul_mem (hx_int hnv) hy)]
    · rw [Set.indicator_of_notMem hy, zero_mul]
  rw [Function.mem_mulSupport, hfun, integral_indicator
    (show MeasurableSet (v.adicCompletionIntegers F : Set (v.adicCompletion F)) from
      (Valued.isOpen_valuationSubring (v.adicCompletion F)).measurableSet),
    setIntegral_const, Complex.real_smul, mul_one, Measure.real,
    localAddHaar_adicCompletionIntegers, ENNReal.toReal_one, Complex.ofReal_one] at hv
  exact hv rfl

end FiniteIntegrability

section GlobalIntegrabilityAndFactorization

variable (F : Type*) [Field F] [NumberField F]
  [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
  [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]

private lemma integrable_finset_sum_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (∑ i ∈ s, f i) μ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact integrable_zero α ℂ μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every pure tensor `pureTensor F f_inf f_f` with `f_f ∈ TauCeti.localSchwartz` is integrable
with respect to `adeleTamagawaMeasure F`. -/
theorem integrable_pureTensor_adeleTamagawa
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    Integrable (pureTensor F f_inf f_f) (adeleTamagawaMeasure F) := by
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    secondCountableTopology_infiniteAdeleRing F
  have : SigmaFinite (normalizedFiniteAddHaar F) := sigmaFinite_normalizedFiniteAddHaar F
  have : SigmaFinite (tamagawaFiniteAddHaar F) := by
    rw [tamagawaFiniteAddHaar_def]
    change SigmaFinite
      (((Real.sqrt |(discr F : ℝ)|)⁻¹.toNNReal : ℝ≥0) • normalizedFiniteAddHaar F)
    infer_instance
  let e := InfiniteAdeleRing.homeomorphMixedSpace F
  have : SigmaFinite (Measure.map e.symm volume) := e.symm.measurableEmbedding.sigmaFinite_map
  have : SigmaFinite (tamagawaInfiniteAddHaar F) := by
    rw [tamagawaInfiniteAddHaar_def,
      show (2 : ℝ≥0∞) ^ nrComplexPlaces F • Measure.map e.symm volume =
        ((2 : ℝ≥0) ^ nrComplexPlaces F : ℝ≥0) • Measure.map e.symm volume by
          simp [ENNReal.smul_def]]
    infer_instance
  have hinf : Integrable (fun z ↦ f_inf (e z)) (tamagawaInfiniteAddHaar F) := by
    rw [tamagawaInfiniteAddHaar_def]
    refine Integrable.smul_measure ?_ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    rw [e.symm.measurableEmbedding.integrable_map_iff, show (fun z ↦ f_inf (e z)) ∘ e.symm =
      f_inf from funext fun u ↦ congrArg f_inf (e.apply_symm_apply u)]
    exact f_inf.integrable (μ := (volume : Measure (mixedEmbedding.mixedSpace F)))
  have hfin : Integrable f_f (tamagawaFiniteAddHaar F) := by
    rw [tamagawaFiniteAddHaar_def]
    exact (integrable_localSchwartz_normalizedFiniteAddHaar F hf_f).smul_measure
      ENNReal.ofReal_ne_top
  rw [adeleTamagawaMeasure_def, (adeleProdHomeomorph F).symm.measurableEmbedding.integrable_map_iff,
    show pureTensor F f_inf f_f ∘ (adeleProdHomeomorph F).symm = fun p ↦ f_inf (e p.1) * f_f p.2 by
      ext p; simp [pureTensor_apply, e]]
  exact hinf.mul_prod hfin

/-- Every global adelic Schwartz--Bruhat function is integrable with respect to
`adeleTamagawaMeasure F`. -/
theorem integrable_of_mem_adelicSchwartz
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    Integrable f (adeleTamagawaMeasure F) := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  exact integrable_finset_sum_fun Finset.univ (fun i ↦ pureTensor F (f_inf i) (f_f i))
    fun i _ ↦ integrable_pureTensor_adeleTamagawa F (f_inf i) (hf_f i)

/-- The adelic Fourier transform of a pure tensor factors into `2^{r₂} |D_F|^{-1/2}` times the
product of the archimedean and finite-adele Fourier integrals. -/
theorem adelicFourier_pureTensor
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (pureTensor F f_inf f_f) x =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (∫ u : mixedEmbedding.mixedSpace F,
          f_inf u * archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) *
        (∫ y, f_f y * finiteStdAddChar F (x.2 * y) ∂(normalizedFiniteAddHaar F)) := by
  rw [pureTensor_def]; exact adelicFourier_prod_mul F f_inf f_f x

/-- Placewise factorization of the adelic Fourier transform for a pure tensor whose finite factor
is an elementary finite-place product `finitePlaceProd F S φ`. -/
theorem adelicFourier_pureTensor_finitePlaceProd
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (pureTensor F f_inf (finitePlaceProd F S φ)) x =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (∫ u : mixedEmbedding.mixedSpace F,
          f_inf u * archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 F),
          ∫ y_v, finitePlaceFactor F S φ v y_v * localPlaceAddChar F v (x.2 v * y_v)
            ∂(localAddHaar F v)) := by
  rw [adelicFourier_pureTensor, integral_finitePlaceProd_mul_finiteStdAddChar]

/-- Placewise factorization of the adelic Fourier transform after applying `dirDeriv F γ` to a
pure tensor with an elementary finite-place product. -/
theorem adelicFourier_dirDeriv_pureTensor_finitePlaceProd
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (φ : ∀ v : S, v.val.adicCompletion F → ℂ)
    (hφ : ∀ v : S, φ v ∈ TauCeti.localSchwartz (v.val.adicCompletion F)) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F
        (dirDeriv F γ
          ⟨pureTensor F f_inf (finitePlaceProd F S φ),
            pureTensor_finitePlaceProd_mem_adelicSchwartz F f_inf S φ hφ⟩ :
          AdeleRing (𝓞 F) F → ℂ) x =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (∫ u : mixedEmbedding.mixedSpace F,
          mixedDirDerivCLM F (oneParamGenerator γ) f_inf u *
            archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 F),
          ∫ y_v, finitePlaceFactor F S φ v y_v * localPlaceAddChar F v (x.2 v * y_v)
            ∂(localAddHaar F v)) := by
  rw [dirDeriv_pureTensor F γ f_inf (finitePlaceProd_mem_localSchwartz F S φ hφ),
    adelicFourier_pureTensor_finitePlaceProd]

end GlobalIntegrabilityAndFactorization

/-! ### Global Polar Hyperplanes -/

section PolarHyperplanesEvalZero

variable (F : Type*) [Field F] [NumberField F]

/-- Evaluation at `0 : 𝔸_F` as a `ℂ`-linear functional on `AdelicSchwartz F`. -/
def evalZero : AdelicSchwartz F →ₗ[ℂ] ℂ where
  toFun f := (f : AdeleRing (𝓞 F) F → ℂ) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `evalZero`. -/
theorem evalZero_apply (f : AdelicSchwartz F) :
    evalZero F f = (f : AdeleRing (𝓞 F) F → ℂ) 0 := by rfl

/-- The polar hyperplane of global Schwartz--Bruhat functions vanishing at `0 : 𝔸_F`. -/
def kerEvalZero : Submodule ℂ (AdelicSchwartz F) := LinearMap.ker (evalZero F)

/-- Definitional expansion of `kerEvalZero`. -/
theorem kerEvalZero_def : kerEvalZero F = LinearMap.ker (evalZero F) := by rfl

/-- Membership in `kerEvalZero F` is vanishing of `evalZero F`. -/
@[simp, grind =]
theorem mem_kerEvalZero_iff (f : AdelicSchwartz F) :
    f ∈ kerEvalZero F ↔ evalZero F f = 0 := by rfl

/-- Every directional derivative of a global Schwartz--Bruhat function vanishes at `0`. -/
@[simp, grind =]
theorem evalZero_dirDeriv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    evalZero F (dirDeriv F γ f) = 0 := dirDeriv_apply_zero F γ f

/-- Every directional derivative `dirDeriv F γ f` lies in `kerEvalZero F`. -/
theorem dirDeriv_mem_kerEvalZero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    dirDeriv F γ f ∈ kerEvalZero F := (mem_kerEvalZero_iff F _).mpr (evalZero_dirDeriv F γ f)

end PolarHyperplanesEvalZero

section PolarHyperplanesFourierZero

variable (F : Type*) [Field F] [NumberField F]
  [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
  [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]

/-- Evaluation of the global adelic Fourier transform at `0 : 𝔸_F` as a `ℂ`-linear functional on
`AdelicSchwartz F`. -/
def evalFourierZero : AdelicSchwartz F →ₗ[ℂ] ℂ where
  toFun f := adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ) 0
  map_add' f₁ f₂ :=
    adelicFourier_add F (integrable_of_mem_adelicSchwartz F f₁.property)
      (integrable_of_mem_adelicSchwartz F f₂.property) 0
  map_smul' c f := by
    simpa [RingHom.id_apply, smul_eq_mul] using
      adelicFourier_smul F c (f : AdeleRing (𝓞 F) F → ℂ) 0

/-- Evaluation formula for `evalFourierZero`. -/
theorem evalFourierZero_apply (f : AdelicSchwartz F) :
    evalFourierZero F f = adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ) 0 := by rfl

/-- The polar hyperplane of global Schwartz--Bruhat functions whose adelic Fourier transform
vanishes at `0 : 𝔸_F`. -/
def kerEvalFourierZero : Submodule ℂ (AdelicSchwartz F) := LinearMap.ker (evalFourierZero F)

/-- Definitional expansion of `kerEvalFourierZero`. -/
theorem kerEvalFourierZero_def : kerEvalFourierZero F = LinearMap.ker (evalFourierZero F) := by rfl

/-- Membership in `kerEvalFourierZero F` is vanishing of `evalFourierZero F`. -/
@[simp, grind =]
theorem mem_kerEvalFourierZero_iff (f : AdelicSchwartz F) :
    f ∈ kerEvalFourierZero F ↔ evalFourierZero F f = 0 := by rfl

/-- The polar submodule of global Schwartz--Bruhat functions vanishing at `0` together with their
adelic Fourier transform at `0`. -/
def polarZeroSubmodule : Submodule ℂ (AdelicSchwartz F) := kerEvalZero F ⊓ kerEvalFourierZero F

/-- Definitional expansion of `polarZeroSubmodule`. -/
theorem polarZeroSubmodule_def :
    polarZeroSubmodule F = kerEvalZero F ⊓ kerEvalFourierZero F := by rfl

/-- Membership in `polarZeroSubmodule F` is vanishing of `evalZero` and `evalFourierZero`. -/
@[simp, grind =]
theorem mem_polarZeroSubmodule_iff (f : AdelicSchwartz F) :
    f ∈ polarZeroSubmodule F ↔ evalZero F f = 0 ∧ evalFourierZero F f = 0 := by rfl

end PolarHyperplanesFourierZero

/-! ### Differentiation of Archimedean and Adelic Fourier Integrals -/

section ArchimedeanDifferentiation

variable (F : Type*) [Field F] [NumberField F]

private lemma mem_Icc_of_mem_ball_one_half {r : ℝ} (hr : r ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    r ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr; exact ⟨by linarith, by linarith⟩

private lemma mixedOneParamCurve_inv_mul (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {r : ℝ} (hr : 0 < r) (u : mixedEmbedding.mixedSpace F) :
    mixedOneParamCurve γ r⁻¹ * (mixedOneParamCurve γ r * u) = u := by
  rw [mixedOneParamCurve_of_pos γ (inv_pos.mpr hr), mixedOneParamCurve_of_pos γ hr,
    mkPos_inv hr, ← mul_assoc, mixedOneParamVal_inv_mul, one_mul]

private lemma hasDerivAt_integral_mixedOneParamCurve_mul_of_bound
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (x_inf : InfiniteAdeleRing F) (bound : mixedEmbedding.mixedSpace F → ℝ)
    (hbound_int : Integrable bound volume)
    (h_bound : ∀ u : mixedEmbedding.mixedSpace F, ∀ r ∈ Metric.ball (1 : ℝ) (1 / 2),
      r⁻¹ * ‖mixedDirDerivCLM F (oneParamGenerator γ) f_inf (mixedOneParamCurve γ r * u)‖ ≤
        bound u) :
    HasDerivAt
      (fun r : ℝ ↦ if 0 < r then
        ∫ u : mixedEmbedding.mixedSpace F, f_inf (mixedOneParamCurve γ r * u) *
          archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u) else 0)
      (∫ u : mixedEmbedding.mixedSpace F, mixedDirDerivCLM F (oneParamGenerator γ) f_inf u *
        archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) 1 := by
  let χ : mixedEmbedding.mixedSpace F → ℂ := fun u ↦
    archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)
  let g := mixedDirDerivCLM F (oneParamGenerator γ) f_inf
  let F_int : ℝ → mixedEmbedding.mixedSpace F → ℂ := fun r u ↦
    f_inf (mixedOneParamCurve γ r * u) * χ u
  let F_int' : ℝ → mixedEmbedding.mixedSpace F → ℂ := fun r u ↦
    ((r⁻¹ : ℝ) • g (mixedOneParamCurve γ r * u)) * χ u
  have hχ_cont : Continuous χ := (continuous_archStdAddChar F).comp
    (continuous_const.mul (InfiniteAdeleRing.homeomorphMixedSpace F).symm.continuous)
  have hχ_norm : ∀ u, ‖χ u‖ = 1 := fun u ↦ norm_archStdAddChar F _
  have hF_meas : ∀ᶠ r in nhds (1 : ℝ), AEStronglyMeasurable (F_int r) volume :=
    Filter.Eventually.of_forall fun r ↦
      ((f_inf.continuous.comp (continuous_const.mul continuous_id)).mul
        hχ_cont).aestronglyMeasurable
  have hF_int : Integrable (F_int 1) volume := by
    rw [show F_int 1 = fun u ↦ χ u * f_inf u by ext u; simp [F_int, mul_comm]]
    exact (f_inf.integrable (μ := volume)).bdd_mul hχ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by rw [hχ_norm])
  have hF'_meas : AEStronglyMeasurable (F_int' 1) volume :=
    (((g.continuous.comp (continuous_const.mul continuous_id)).const_smul (1⁻¹ : ℝ)).mul
      hχ_cont).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun u r hr ↦ by
      have hrpos : 0 < r := by linarith [(mem_Icc_of_mem_ball_one_half hr).1]
      simpa only [F_int', norm_mul, hχ_norm, mul_one, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hrpos)] using h_bound u r hr)
    hbound_int
    (Filter.Eventually.of_forall fun u r hr ↦ by
      have hrpos : 0 < r := by linarith [(mem_Icc_of_mem_ball_one_half hr).1]
      have h1 := (f_inf.hasFDerivAt (mixedOneParamCurve γ r * u)).comp_hasDerivAt r
        (hasDerivAt_mixedOneParamCurve_mul γ u hrpos)
      rw [map_smul, ← mixedOneParamCurve_of_pos γ hrpos, ← mixedDirDerivCLM_apply] at h1
      exact h1.mul_const (χ u))).2
  rw [integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [F_int'] :
    F_int' 1 =ᵐ[volume] fun u ↦ g u * χ u)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with r hr
  exact ite_eq_left_iff.mpr fun h ↦ (h (hr : 0 < r)).elim

private lemma exists_uniform_bound_mixedOneParamCurve_inv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      ∀ u : mixedEmbedding.mixedSpace F, ‖u‖ ≤ M * ‖mixedOneParamCurve γ r * u‖ := by
  let mulCLM := ContinuousLinearMap.mul ℝ (mixedEmbedding.mixedSpace F)
  let φ : ℝ → ℝ := fun r ↦ ‖mulCLM (mixedOneParamCurve γ r⁻¹)‖
  have hφ_cont : ContinuousOn φ (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    (mulCLM.continuous.comp_continuousOn ((contDiffOn_mixedOneParamCurve γ).continuousOn.comp
      (continuousOn_inv₀.mono fun r hr ↦ ne_of_gt (by linarith [hr.1]))
      (fun r hr ↦ inv_pos.mpr (by linarith [hr.1])))).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hφ_cont).isBounded.subset_closedBall 0
  refine ⟨max M₀ 1, le_max_right _ _, fun r hr u ↦ ?_⟩
  have hφr : φ r ≤ M₀ := (le_abs_self (φ r)).trans
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM₀ ⟨r, hr, rfl⟩)
  calc ‖u‖ = ‖mulCLM (mixedOneParamCurve γ r⁻¹) (mixedOneParamCurve γ r * u)‖ := by
        change ‖u‖ = ‖mixedOneParamCurve γ r⁻¹ * (mixedOneParamCurve γ r * u)‖
        rw [mixedOneParamCurve_inv_mul F γ (by linarith [hr.1]) u]
    _ ≤ φ r * ‖mixedOneParamCurve γ r * u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max M₀ 1 * ‖mixedOneParamCurve γ r * u‖ :=
        mul_le_mul_of_nonneg_right (hφr.trans (le_max_left _ _)) (norm_nonneg _)

/-- Differentiation under the integral sign for the archimedean Fourier integral along a
continuous one-parameter subgroup `γ`, valid for every Schwartz function `f_inf`. -/
theorem hasDerivAt_integral_mixedOneParamCurve_mul
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (x_inf : InfiniteAdeleRing F) :
    HasDerivAt
      (fun r : ℝ ↦ if 0 < r then
        ∫ u : mixedEmbedding.mixedSpace F, f_inf (mixedOneParamCurve γ r * u) *
          archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u) else 0)
      (∫ u : mixedEmbedding.mixedSpace F, mixedDirDerivCLM F (oneParamGenerator γ) f_inf u *
        archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) 1 := by
  let g := mixedDirDerivCLM F (oneParamGenerator γ) f_inf
  obtain ⟨M, hM1, hM⟩ := exists_uniform_bound_mixedOneParamCurve_inv F γ
  let N : ℕ := Module.finrank ℝ (mixedEmbedding.mixedSpace F) + 1
  have hN : (Module.finrank ℝ (mixedEmbedding.mixedSpace F) : ℝ) < (N : ℝ) :=
    Nat.cast_lt.mpr (Nat.lt_succ_self _)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ N 0 g
  let C : ℝ := 2 * M ^ N * (2 ^ N * S₀)
  refine hasDerivAt_integral_mixedOneParamCurve_mul_of_bound F γ f_inf x_inf
    (fun u ↦ C * (1 + ‖u‖) ^ (-(N : ℝ))) ((integrable_one_add_norm (μ := volume) hN).const_mul C)
    fun u r hr ↦ ?_
  have hrIcc := mem_Icc_of_mem_ball_one_half hr
  have hrpos : 0 < r := by linarith [hrIcc.1]
  have hinv_le : r⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hrpos (by norm_num : (0 : ℝ) < 2)]; linarith [hrIcc.1]
  set y : mixedEmbedding.mixedSpace F := mixedOneParamCurve γ r * u
  have h1y_bound : (1 + ‖y‖) ^ N * ‖g y‖ ≤ 2 ^ N * S₀ := by
    by_cases hy1 : ‖y‖ ≤ 1
    · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N)
        ((SchwartzMap.norm_le_seminorm ℝ g y).trans (le_add_of_nonneg_right (apply_nonneg _ _)))
        (norm_nonneg _) (by positivity)
    · push Not at hy1
      calc (1 + ‖y‖) ^ N * ‖g y‖ ≤ (2 * ‖y‖) ^ N * ‖g y‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) N)
              (norm_nonneg _)
        _ = 2 ^ N * (‖y‖ ^ N * ‖g y‖) := by rw [mul_pow, mul_assoc]
        _ ≤ 2 ^ N * S₀ := mul_le_mul_of_nonneg_left
            ((SchwartzMap.norm_pow_mul_le_seminorm ℝ g N y).trans
              (le_add_of_nonneg_left (apply_nonneg _ _))) (by positivity)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀' (pow_pos (by positivity) N)]
  have hpow_u : (1 + ‖u‖) ^ N ≤ M ^ N * (1 + ‖y‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by have := hM r hrIcc u; nlinarith) N
  calc (1 + ‖u‖) ^ N * (r⁻¹ * ‖g y‖) = r⁻¹ * ((1 + ‖u‖) ^ N * ‖g y‖) := by ring
    _ ≤ 2 * (M ^ N * ((1 + ‖y‖) ^ N * ‖g y‖)) := mul_le_mul hinv_le (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_u (norm_nonneg _))
        (by positivity) (by norm_num)
    _ ≤ C := by
        simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1y_bound (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)

/-- Compact-support specialization of archimedean differentiation under the integral sign,
established directly via the compact-support majorant on
`K = (mixedOneParamCurve γ '' Set.Icc (2 / 3) 2) * tsupport f_inf`. -/
theorem hasDerivAt_integral_mixedOneParamCurve_mul_of_hasCompactSupport
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (hf : HasCompactSupport (f_inf : mixedEmbedding.mixedSpace F → ℂ))
    (x_inf : InfiniteAdeleRing F) :
    HasDerivAt
      (fun r : ℝ ↦ if 0 < r then
        ∫ u : mixedEmbedding.mixedSpace F, f_inf (mixedOneParamCurve γ r * u) *
          archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u) else 0)
      (∫ u : mixedEmbedding.mixedSpace F, mixedDirDerivCLM F (oneParamGenerator γ) f_inf u *
        archStdAddChar F (x_inf * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) 1 := by
  let g := mixedDirDerivCLM F (oneParamGenerator γ) f_inf
  let K : Set (mixedEmbedding.mixedSpace F) :=
    (mixedOneParamCurve γ '' Set.Icc (2 / 3 : ℝ) 2) *
      tsupport (f_inf : mixedEmbedding.mixedSpace F → ℂ)
  have hK_compact : IsCompact K := (isCompact_Icc.image_of_continuousOn
    ((contDiffOn_mixedOneParamCurve γ).continuousOn.mono fun t ht ↦ by
      change (0 : ℝ) < t; linarith [ht.1])).mul hf
  refine hasDerivAt_integral_mixedOneParamCurve_mul_of_bound F γ f_inf x_inf
    (K.indicator (fun _ ↦ 2 * SchwartzMap.seminorm ℝ 0 0 g))
    ((integrableOn_const hK_compact.measure_lt_top.ne).integrable_indicator
      hK_compact.isClosed.measurableSet) fun u r hr ↦ ?_
  have hrIcc := mem_Icc_of_mem_ball_one_half hr
  have hrpos : 0 < r := by linarith [hrIcc.1]
  have hinv_le : r⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hrpos (by norm_num : (0 : ℝ) < 2)]; linarith [hrIcc.1]
  have hinv_ge : (2 / 3 : ℝ) ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 3) hrpos]; linarith [hrIcc.2]
  by_cases huK : u ∈ K
  · rw [Set.indicator_of_mem huK]
    exact mul_le_mul hinv_le (SchwartzMap.norm_le_seminorm ℝ g _) (norm_nonneg _) (by norm_num)
  · rw [Set.indicator_of_notMem huK]
    have hg0 : g (mixedOneParamCurve γ r * u) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      huK <| Set.mem_mul.mpr ⟨mixedOneParamCurve γ r⁻¹, ⟨r⁻¹, ⟨hinv_ge, hinv_le⟩, rfl⟩,
        mixedOneParamCurve γ r * u, tsupport_mixedDirDerivCLM_subset F _ f_inf hmem,
        mixedOneParamCurve_inv_mul F γ hrpos u⟩
    simp [g, hg0]

end ArchimedeanDifferentiation

section AdelicFourierDifferentiation

variable (F : Type*) [Field F] [NumberField F]

private lemma adelicFourier_finset_sum
    [MeasurableSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    {ι : Type*} (s : Finset ι) (f : ι → AdeleRing (𝓞 F) F → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (adeleTamagawaMeasure F)) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (∑ i ∈ s, f i) x = ∑ i ∈ s, adelicFourier F (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      adelicFourier_add F (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

variable
  [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
  [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]

private lemma hasDerivAt_adelicFourier_dirDeriv_pureTensor
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
        adelicFourier F (pureTensor F f_inf f_f)
          ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) else 0)
      (adelicFourier F (dirDerivFun F γ (pureTensor F f_inf f_f)) x) 1 := by
  let c_F : ℂ := (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ)
  let I_f : ℂ := ∫ y, f_f y * finiteStdAddChar F (x.2 * y) ∂(normalizedFiniteAddHaar F)
  have hprod := ((hasDerivAt_integral_mixedOneParamCurve_mul F γ f_inf x.1).const_mul c_F).mul_const
    I_f
  have hfun : (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
      adelicFourier F (pureTensor F f_inf f_f)
        ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) else 0) =
      fun r : ℝ ↦ c_F * (if 0 < r then ∫ u : mixedEmbedding.mixedSpace F,
        f_inf (mixedOneParamCurve γ r * u) *
          archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u) else 0) *
        I_f := by
    ext r; by_cases hr : 0 < r
    · rw [dite_eq_left_of_eq_true (eq_true hr), ite_eq_left_iff.mpr fun h ↦ (h hr).elim,
        ← adelicFourier_mulTranslate]
      rw [show (fun y : AdeleRing (𝓞 F) F ↦
            pureTensor F f_inf f_f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * y)) =
          fun y : AdeleRing (𝓞 F) F ↦
            f_inf (mixedOneParamCurve γ r * InfiniteAdeleRing.homeomorphMixedSpace F y.1) *
              f_f y.2 by
        ext y
        rw [pureTensor_apply, AdeleRing.fst_mul, InfiniteAdeleRing.homeomorphMixedSpace_apply,
          map_mul, ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
          ← InfiniteAdeleRing.homeomorphMixedSpace_apply, ← mixedOneParamVal_def,
          mixedOneParamCurve_of_pos γ hr]
        change _ * f_f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F).2 * y.2) = _
        rw [snd_coe_oneParamSubgroup_eq_one, one_mul]]
      exact adelicFourier_prod_mul F (fun u ↦ f_inf (mixedOneParamCurve γ r * u)) f_f x
    · simp [hr]
  rw [hfun, dirDerivFun_pureTensor, adelicFourier_pureTensor]; exact hprod

/-- The adelic Fourier transform of `dirDeriv F γ f` is the derivative at `r = 1` of the scaled
dual flow `r ↦ |γ(r)|_F⁻¹ • adelicFourier F f (γ(r)⁻¹ * x)`. -/
theorem hasDerivAt_adelicFourier_dirDeriv
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) (x : AdeleRing (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
        adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ)
          ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) else 0)
      (adelicFourier F (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) x) 1 := by
  obtain ⟨n, f_inf, f_f, hf_f, hf_eq⟩ := exists_finset_sum_pureTensor F f.property
  let p : Fin n → AdelicSchwartz F := fun i ↦
    ⟨pureTensor F (f_inf i) (f_f i), pureTensor_mem_adelicSchwartz F (f_inf i) (hf_f i)⟩
  have hf_sum : f = ∑ i : Fin n, p i := Subtype.ext (by rw [Submodule.coe_sum]; exact hf_eq)
  rw [show (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
        adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ)
          ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) else 0) =
      fun r : ℝ ↦ ∑ i : Fin n, if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
        adelicFourier F (pureTensor F (f_inf i) (f_f i))
          ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) else 0 by
      ext r; by_cases hr : 0 < r
      · rw [dite_eq_left_of_eq_true (eq_true hr), hf_eq,
          adelicFourier_finset_sum F Finset.univ (fun i ↦ pureTensor F (f_inf i) (f_f i))
            (fun i _ ↦ integrable_pureTensor_adeleTamagawa F (f_inf i) (hf_f i)) _,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left_of_eq_true (eq_true hr)]
      · simp [hr],
    show adelicFourier F (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) x =
      ∑ i : Fin n, adelicFourier F (dirDerivFun F γ (pureTensor F (f_inf i) (f_f i))) x by
      rw [show (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) =
          ∑ i : Fin n, dirDerivFun F γ (pureTensor F (f_inf i) (f_f i)) by
        rw [hf_sum, map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ dirDeriv_def F γ (p i)]
      exact adelicFourier_finset_sum F Finset.univ
        (fun i ↦ dirDerivFun F γ (pureTensor F (f_inf i) (f_f i)))
        (fun i _ ↦ integrable_of_mem_adelicSchwartz F
          (dirDerivFun_mem_adelicSchwartz F γ (pureTensor_mem_adelicSchwartz F (f_inf i) (hf_f i))))
        x]
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_adelicFourier_dirDeriv_pureTensor F γ (f_inf i) (f_f i) x

/-- Difference-quotient limit formulation of the adelic Fourier derivative identity along a
one-parameter subgroup `γ`. -/
theorem tendsto_adelicFourier_dirDeriv
    (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) (x : AdeleRing (𝓞 F) F) :
    Filter.Tendsto
      (fun r : ℝ ↦ (r - 1 : ℂ)⁻¹ * (if hr : 0 < r then
        ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
          adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ)
            ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) -
          adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ) x else 0))
      (nhdsWithin 1 {1}ᶜ)
      (nhds (adelicFourier F (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) x)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_adelicFourier_dirDeriv F γ f x)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)] with r hr
  have hrpos : 0 < r := hr
  rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one, dite_eq_left_of_eq_true (eq_true hrpos),
    dite_eq_left_of_eq_true (eq_true hrpos), dite_eq_left_of_eq_true (eq_true zero_lt_one)]
  simp

/-! ### Polar Hyperplane Preservation and Exact Fourier-at-Zero Witness -/

/-- Exact Fourier-at-zero differentiation identity: applying `dirDeriv F γ` multiplies
`evalFourierZero F` by `-normExponent γ`. -/
@[simp, grind =]
theorem evalFourierZero_dirDeriv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    evalFourierZero F (dirDeriv F γ f) = -(normExponent γ : ℂ) * evalFourierZero F f := by
  have h1 := hasDerivAt_adelicFourier_dirDeriv F γ f 0
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1
    (hasDerivAt_inv_coe_ideleNorm_oneParamSubgroup_one γ)).mul_const
    (adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ) 0)
  have hfun : (fun r : ℝ ↦ if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ •
      adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ)
        ((((γ (mkPos r hr))⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * 0) else 0) =
      fun r : ℝ ↦ ((if hr : 0 < r then ((ideleNorm (γ (mkPos r hr)) : ℝ≥0) : ℝ)⁻¹ else 0 : ℝ) : ℂ) *
        adelicFourier F (f : AdeleRing (𝓞 F) F → ℂ) 0 := by
    ext r; by_cases hr : 0 < r <;> simp [hr, Complex.real_smul]
  rw [hfun] at h1
  rw [evalFourierZero_apply, evalFourierZero_apply, h1.unique h2, Complex.ofRealCLM_apply,
    Complex.ofReal_neg]

/-- Directional derivatives preserve `kerEvalFourierZero F`. -/
theorem dirDeriv_mem_kerEvalFourierZero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {f : AdelicSchwartz F} (hf : f ∈ kerEvalFourierZero F) :
    dirDeriv F γ f ∈ kerEvalFourierZero F := by
  rw [mem_kerEvalFourierZero_iff] at hf ⊢; rw [evalFourierZero_dirDeriv, hf, mul_zero]

/-- Directional derivatives preserve the polar submodule `polarZeroSubmodule F`. -/
theorem dirDeriv_mem_polarZeroSubmodule (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {f : AdelicSchwartz F} (hf : f ∈ polarZeroSubmodule F) :
    dirDeriv F γ f ∈ polarZeroSubmodule F :=
  ⟨dirDeriv_mem_kerEvalZero F γ f, dirDeriv_mem_kerEvalFourierZero F γ hf.2⟩

/-- The Fourier transform of `dirDeriv F γ f` vanishes at `0` if and only if either
`normExponent γ = 0` or `evalFourierZero F f = 0`. -/
theorem evalFourierZero_dirDeriv_eq_zero_iff (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f : AdelicSchwartz F) :
    evalFourierZero F (dirDeriv F γ f) = 0 ↔ normExponent γ = 0 ∨ evalFourierZero F f = 0 := by
  rw [evalFourierZero_dirDeriv, mul_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero]

/-- Exact evaluation of `evalFourierZero` on the canonical global Gaussian
`stdGaussianAdelicSchwartz F`: it equals the Tamagawa normalization constant
`2^{r₂} |D_F|^{-1/2}`. -/
theorem evalFourierZero_stdGaussian :
    evalFourierZero F (stdGaussianAdelicSchwartz F) =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) := by
  rw [evalFourierZero_apply, stdGaussianAdelicSchwartz_def, adelicFourier_pureTensor]
  have harch : ∫ u : mixedEmbedding.mixedSpace F,
      TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ zero_lt_one) u *
        archStdAddChar F
          ((0 : AdeleRing (𝓞 F) F).1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u) = 1 := by
    rw [show (fun u ↦ _ * _) = fun u ↦ TauCeti.LFunctions.archGaussian (K := F) 1 u by
      ext u; change _ * archStdAddChar F (0 * _) = _
      rw [zero_mul, AddChar.map_zero_eq_one, mul_one,
        TauCeti.LFunctions.archGaussianSchwartz_apply]]
    have hfour := TauCeti.LFunctions.mixedFourier_archGaussian_one (K := F) 0
    rw [TauCeti.NumberField.mixedEmbedding.mixedFourier_apply,
      TauCeti.LFunctions.archGaussian_zero] at hfour
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp [← TauCeti.NumberField.mixedEmbedding.mixedInnerBilin_apply] :
      (fun u ↦ Real.fourierChar (-TauCeti.NumberField.mixedEmbedding.mixedInner F u 0) •
        TauCeti.LFunctions.archGaussian (K := F) 1 u) =ᵐ[volume]
        fun u ↦ TauCeti.LFunctions.archGaussian (K := F) 1 u)] at hfour
  have hfin : ∫ y,
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
        (fun _ ↦ (1 : ℂ)) y * finiteStdAddChar F ((0 : AdeleRing (𝓞 F) F).2 * y)
      ∂(normalizedFiniteAddHaar F) = 1 := by
    rw [show (fun y ↦ _ * _) =
        (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
          (fun _ ↦ (1 : ℂ)) by
        ext y; change _ * finiteStdAddChar F (0 * y) = _
        rw [zero_mul, AddChar.map_zero_eq_one, mul_one],
      integral_indicator (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).measurableSet,
      setIntegral_const, Complex.real_smul, mul_one, Measure.real,
      normalizedFiniteAddHaar_integralAdeles, ENNReal.toReal_one, Complex.ofReal_one]
  rw [harch, hfin, mul_one, mul_one]

/-- The Fourier transform at `0` of `stdGaussianAdelicSchwartz F` is nonzero. -/
theorem evalFourierZero_stdGaussian_ne_zero :
    evalFourierZero F (stdGaussianAdelicSchwartz F) ≠ 0 := by
  rw [evalFourierZero_stdGaussian, Complex.ofReal_ne_zero]
  have hsqrt : 0 < Real.sqrt |(discr F : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))
  positivity

/-- For any infinite place `w`, `dirDeriv F (ideleNormSection F w)` of `stdGaussianAdelicSchwartz F`
has nonzero Fourier transform at `0`. -/
theorem evalFourierZero_dirDeriv_stdGaussian_ideleNormSection_ne_zero (w : InfinitePlace F) :
    evalFourierZero F (dirDeriv F (ideleNormSection F w) (stdGaussianAdelicSchwartz F)) ≠ 0 := by
  rw [evalFourierZero_dirDeriv, normExponent_ideleNormSection]
  simpa using evalFourierZero_stdGaussian_ne_zero F

end AdelicFourierDifferentiation

section RatSharpnessWitness

/-- Over `ℚ` equipped with its Borel measurable structures, the canonical global Gaussian has
Fourier transform `1` at `0`. -/
theorem evalFourierZero_stdGaussian_rat :
    let : MeasurableSpace (InfiniteAdeleRing ℚ) := borel _
    let : BorelSpace (InfiniteAdeleRing ℚ) := ⟨rfl⟩
    let : MeasurableSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) := borel _
    let : BorelSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) := ⟨rfl⟩
    let : MeasurableSpace (AdeleRing (𝓞 ℚ) ℚ) := borel _
    let : BorelSpace (AdeleRing (𝓞 ℚ) ℚ) := ⟨rfl⟩
    evalFourierZero ℚ (stdGaussianAdelicSchwartz ℚ) = 1 := by
  dsimp only
  rw [evalFourierZero_stdGaussian, NumberField.discr_rat,
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)]
  norm_num

/-- Explicit sharpness witness over `ℚ`: differentiating the canonical global Gaussian along
`ideleNormSection ℚ Rat.infinitePlace` yields Fourier transform `-1` at `0`. -/
theorem evalFourierZero_dirDeriv_stdGaussian_rat :
    let : MeasurableSpace (InfiniteAdeleRing ℚ) := borel _
    let : BorelSpace (InfiniteAdeleRing ℚ) := ⟨rfl⟩
    let : MeasurableSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) := borel _
    let : BorelSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) := ⟨rfl⟩
    let : MeasurableSpace (AdeleRing (𝓞 ℚ) ℚ) := borel _
    let : BorelSpace (AdeleRing (𝓞 ℚ) ℚ) := ⟨rfl⟩
    evalFourierZero ℚ
      (dirDeriv ℚ (ideleNormSection ℚ Rat.infinitePlace) (stdGaussianAdelicSchwartz ℚ)) = -1 := by
  dsimp only; rw [evalFourierZero_dirDeriv, normExponent_ideleNormSection]
  have h1 := evalFourierZero_stdGaussian_rat; dsimp only at h1; rw [h1]; norm_num

end RatSharpnessWitness

end GlobalNumberFields

end
