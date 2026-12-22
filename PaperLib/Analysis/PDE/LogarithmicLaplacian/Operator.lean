module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.RealMultiplier
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Symbol
public import PaperLib.Analysis.UnboundedOperator.Fredholm
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication

import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# Self-Adjoint Realization and Spectrum of the Logarithmic Laplacian on $L^2(E)$

This module defines the complex self-adjoint logarithmic Laplacian $\ln(-\Delta)$ on
$L^2(E, \mathbb{C})$ and its induced closed symmetric restriction $\ln(-\Delta)_{\mathbb{R}}$ on
$L^2(E, \mathbb{R})$ for any finite-dimensional real inner product space $E$:

1. **Complex operator** (`PDE.logLaplacian`): defined as the unitary conjugate of the maximal real
   multiplication operator `MeasureTheory.mulRealLp volume logLaplacianSymbol` under
   the inverse $L^2$ Fourier transform `MeasureTheory.Lp.fourierTransformₗᵢ E ℂ`. It is densely
   defined, closed, and self-adjoint on `Lp ℂ 2 volume`.
2. **Schwartz core inclusion and full real continuous spectrum**: when `[Nontrivial E]`, every
   Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$ belongs to the domain of
   `logLaplacian E`, with $\mathcal{F}(\ln(-\Delta)\varphi) = \psi_{\ln} \cdot \mathcal{F}\varphi$
   a.e.; the essential range of $\psi_{\ln}$ is $\mathbb{R}$, so $\sigma(\ln(-\Delta)) =
   \sigma_{\mathrm{ess}}(\ln(-\Delta)) = \mathrm{Set.range}\,(\mathrm{ofReal} : \mathbb{R} \to
   \mathbb{C})$ while $\sigma_p(\ln(-\Delta)) = \emptyset$.
3. **Real-valued logarithmic Laplacian** (`PDE.realLogLaplacian`): domain
   `realLogLaplacianDomain E = {u : Lp ℝ 2 volume | ι u ∈ (logLaplacian E).domain}`, action
   `Lp.reCLM ℂ 2 volume (logLaplacian E (Lp.ofRealLI ℂ 2 volume u))`, exact intertwining
   $\iota_{\mathbb{R}}(\ln(-\Delta)_{\mathbb{R}} u) = \ln(-\Delta)(\iota_{\mathbb{R}} u)$,
   symmetry, closed graph, density, real Schwartz inclusion, and nontrivial domain separation
   witnesses on $L^2(\mathbb{R}, \mathbb{R})$.

## Main declarations

* `PDE.logLaplacian`, `PDE.logLaplacian_def`, `PDE.mem_logLaplacian_domain_iff`,
  `PDE.fourier_logLaplacian_apply_ae`: complex self-adjoint logarithmic Laplacian and its
  domain/Fourier-side API.
* `PDE.dense_logLaplacian_domain`, `PDE.isClosed_logLaplacian`,
  `PDE.isSelfAdjoint_logLaplacian`: dense domain, closedness, and self-adjointness.
* `PDE.schwartz_mem_logLaplacian_domain`, `PDE.fourier_logLaplacian_schwartz`: Schwartz core
  inclusion when `[Nontrivial E]`.
* `PDE.essentialRange_logLaplacianSymbol`, `PDE.spectrum_logLaplacian_eq_ofReal`,
  `PDE.pointSpectrum_logLaplacian_eq_empty`, `PDE.essentialSpectrum_logLaplacian_eq_ofReal`:
  full real continuous and Fredholm essential spectrum and absence of eigenvalues when
  `[Nontrivial E]`.
* `PDE.realLogLaplacianDomain`, `PDE.realLogLaplacian`, `PDE.ofRealLI_realLogLaplacian`,
  `PDE.isFormalAdjoint_realLogLaplacian`, `PDE.isClosed_realLogLaplacian`,
  `PDE.schwartz_mem_realLogLaplacian_domain`, `PDE.dense_realLogLaplacian_domain`,
  `PDE.exists_realLogLaplacian_witness_and_improper`: real logarithmic Laplacian and nontrivial
  domain separation on $\mathbb{R}$.

## References

* Yuming Chen, Vitali Vougalter, *Existence of solutions for a class of integro-differential
  equations with the logarithmic Laplacian and transport*, arXiv:2404.09019 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace LinearPMap

namespace PDE

/-! ### 1. Complex Logarithmic Laplacian on $L^2(E, \mathbb{C})$ -/

section ComplexOperator

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unbounded complex logarithmic Laplacian $\ln(-\Delta)$ on $L^2(E, \mathbb{C})$, defined by
conjugating maximal real multiplication by `logLaplacianSymbol` along
`(Lp.fourierTransformₗᵢ E ℂ).symm`. -/
def logLaplacian : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))).conj
    (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv

/-- Definitional unfolding of `logLaplacian`. -/
theorem logLaplacian_def :
    logLaplacian E =
      (mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))).conj
        (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv := by rfl

end ComplexOperator

section ComplexProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership criterion $u \in \mathcal{D}(\ln(-\Delta)) \iff \psi_{\ln} \cdot \mathcal{F} u \in
L^2(E, \mathbb{C})$. -/
@[simp, grind =]
theorem mem_logLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (logLaplacian E).domain ↔
      MemLp (fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) *
        ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 (volume : Measure E) := by
  rw [logLaplacian_def, LinearPMap.mem_conj_domain_iff]
  change (𝓕 u : Lp ℂ 2 (volume : Measure E)) ∈
      (mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))).domain ↔ _
  rw [mem_mulRealLp_domain_iff]

/-- Action formula: on $\mathcal{D}(\ln(-\Delta))$, $\mathcal{F}(\ln(-\Delta) u)(\xi) =
\psi_{\ln}(\xi) (\mathcal{F} u)(\xi)$ for almost every $\xi \in E$. -/
theorem fourier_logLaplacian_apply_ae (u : (logLaplacian E).domain) :
    ((𝓕 ((logLaplacian E) u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) *
        ((𝓕 (u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have hF_eq : (𝓕 ((logLaplacian E) u) : Lp ℂ 2 (volume : Measure E)) =
      mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))
        ⟨(Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv.symm
            (u : Lp ℂ 2 (volume : Measure E)),
          LinearPMap.mem_conj_domain_iff.mp u.property⟩ := by
    change Lp.fourierTransformₗᵢ E ℂ
      ((mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))).conj
        (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toLinearEquiv
        ⟨(u : Lp ℂ 2 (volume : Measure E)), u.property⟩) = _
    rw [LinearPMap.conj_apply]
    exact (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply _
  rw [hF_eq]
  exact coeFn_mulRealLp_apply (volume : Measure E) (logLaplacianSymbol (E := E)) _

/-- $\mathcal{D}(\ln(-\Delta))$ is dense in $L^2(E, \mathbb{C})$. -/
theorem dense_logLaplacian_domain :
    Dense ((logLaplacian E).domain : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [logLaplacian_def, LinearPMap.dense_conj_domain_iff]
  exact dense_mulRealLp_domain (volume : Measure E) (logLaplacianSymbol (E := E))
    measurable_logLaplacianSymbol.aemeasurable

/-- $\ln(-\Delta)$ is self-adjoint on $L^2(E, \mathbb{C})$. -/
theorem isSelfAdjoint_logLaplacian : IsSelfAdjoint (logLaplacian E) := by
  rw [logLaplacian_def]
  exact (isSelfAdjoint_mulRealLp (volume : Measure E) (logLaplacianSymbol (E := E))
    measurable_logLaplacianSymbol.aemeasurable).conj (Lp.fourierTransformₗᵢ E ℂ).symm

/-- $\ln(-\Delta)$ is a closed operator on $L^2(E, \mathbb{C})$. -/
theorem isClosed_logLaplacian : (logLaplacian E).IsClosed := by
  exact (isSelfAdjoint_logLaplacian (E := E)).isClosed

/-- Every Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$ lies in
$\mathcal{D}(\ln(-\Delta))$ when `[Nontrivial E]`. -/
theorem schwartz_mem_logLaplacian_domain [Nontrivial E] (φ : 𝓢(E, ℂ)) :
    (φ.toLp 2 (volume : Measure E)) ∈ (logLaplacian E).domain := by
  rw [mem_logLaplacian_domain_iff]
  have hmem := memLp_logLaplacianSymbol_mul_schwartz (𝓕 φ)
  refine hmem.ae_eq ?_
  have hF : ((𝓕 (φ.toLp 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 φ : 𝓢(E, ℂ)).coeFn_toLp two_ne_zero volume
  filter_upwards [hF] with ξ hξ
  rw [hξ]

/-- On a Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{C})$,
$\mathcal{F}(\ln(-\Delta)\varphi) = \psi_{\ln} \cdot \mathcal{F}\varphi$ almost everywhere. -/
theorem fourier_logLaplacian_schwartz [Nontrivial E] (φ : 𝓢(E, ℂ)) :
    ((𝓕 ((logLaplacian E) ⟨φ.toLp 2 (volume : Measure E),
        schwartz_mem_logLaplacian_domain φ⟩) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) * ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ξ := by
  have hF : ((𝓕 (φ.toLp 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 φ : 𝓢(E, ℂ)).coeFn_toLp two_ne_zero volume
  filter_upwards [fourier_logLaplacian_apply_ae ⟨φ.toLp 2 (volume : Measure E),
    schwartz_mem_logLaplacian_domain φ⟩, hF] with ξ h1 h2
  rw [h1, h2]

end ComplexProperties

/-! ### 2. Full Real Continuous Spectrum and Absence of Eigenvalues when `[Nontrivial E]` -/

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Essential range of `logLaplacianSymbol` with respect to Lebesgue measure on nontrivial `E` is
`Set.univ : Set ℝ`. -/
theorem essentialRange_logLaplacianSymbol :
    essentialRange (volume : Measure E) (logLaplacianSymbol (E := E)) = Set.univ := by
  have hnull : (volume : Measure E) ({(0 : E)}ᶜ)ᶜ = 0 := by
    rw [compl_compl]
    simp
  have heq := essentialRange_eq_closure_image_of_continuousOn (volume : Measure E)
    (s := ({(0 : E)}ᶜ : Set E)) isOpen_compl_singleton hnull
    (fun U hU _ hUne ↦ (hU.measure_pos (volume : Measure E) hUne).ne')
    continuousOn_logLaplacianSymbol
  have himg : logLaplacianSymbol '' ({(0 : E)}ᶜ : Set E) = Set.univ := by
    ext t
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact exists_logLaplacianSymbol_eq t
  rw [heq, himg, closure_univ]

private theorem measure_preimage_logLaplacianSymbol_singleton (r : ℝ) :
    (volume : Measure E) (logLaplacianSymbol ⁻¹' ({r} : Set ℝ)) = 0 := by
  have hsub : logLaplacianSymbol ⁻¹' ({r} : Set ℝ) ⊆
      ({(0 : E)} : Set E) ∪ Metric.sphere (0 : E) ((2 * Real.pi)⁻¹ * Real.exp (r / 2)) := by
    intro ξ hξ
    by_cases h0 : ξ = 0
    · exact Or.inl h0
    · right
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hξ
      rw [Metric.mem_sphere, dist_zero_right]
      exact (logLaplacianSymbol_eq_iff_norm_eq h0 r).mp hξ
  have h0meas : (volume : Measure E) {(0 : E)} = 0 := by simp
  have hsmeas : (volume : Measure E) (Metric.sphere (0 : E)
      ((2 * Real.pi)⁻¹ * Real.exp (r / 2))) = 0 :=
    Measure.addHaar_sphere volume 0 _
  exact measure_mono_null hsub (measure_union_null h0meas hsmeas)

/-- Spectrum of `logLaplacian E` for nontrivial `E` is the entire real axis in `ℂ`. -/
theorem spectrum_logLaplacian_eq_ofReal :
    (logLaplacian E).spectrum = Set.range Complex.ofReal := by
  rw [logLaplacian_def,
    LinearPMap.spectrum_conj (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv _,
    spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) (logLaplacianSymbol (E := E))
      measurable_logLaplacianSymbol.aemeasurable,
    essentialRange_logLaplacianSymbol, Set.image_univ]

/-- Point spectrum of `logLaplacian E` is empty when `[Nontrivial E]`. -/
theorem pointSpectrum_logLaplacian_eq_empty :
    (logLaplacian E).pointSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hreal_mem : z ∈ (logLaplacian E).spectrum :=
    LinearPMap.pointSpectrum_subset_spectrum hz
  have him : z.im = 0 := (isSelfAdjoint_logLaplacian (E := E)).spectrum_subset_im_eq_zero hreal_mem
  have hcast : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [← hcast] at hz
  rw [logLaplacian_def,
    LinearPMap.pointSpectrum_eq_of_conj (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv
      (LinearPMap.conj_domain _ _)
      (fun x ↦ LinearPMap.conj_apply_map x),
    LinearPMap.mem_pointSpectrum_iff_exists] at hz
  obtain ⟨x, hx0, hTx⟩ := hz
  exact hx0 (no_eigenvalue_of_measure_preimage_eq_zero (volume : Measure E)
    (logLaplacianSymbol (E := E)) (measure_preimage_logLaplacianSymbol_singleton z.re) x hTx)

/-- Fredholm essential spectrum of `logLaplacian E` is the entire real axis in `ℂ` when
`[Nontrivial E]`. -/
theorem essentialSpectrum_logLaplacian_eq_ofReal :
    (logLaplacian E).essentialSpectrum = Set.range Complex.ofReal := by
  rw [logLaplacian_def, LinearPMap.essentialSpectrum_conj]
  ext z
  rw [mem_essentialSpectrum_mulRealLp_iff_mem_spectrum (volume : Measure E)
      measurable_logLaplacianSymbol.aemeasurable
      (fun r _ ↦ measure_preimage_logLaplacianSymbol_singleton r),
    spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) (logLaplacianSymbol (E := E))
      measurable_logLaplacianSymbol.aemeasurable,
    essentialRange_logLaplacianSymbol, Set.image_univ]

end Spectrum

/-! ### 3. Real Logarithmic Laplacian on $L^2(E, \mathbb{R})$ -/

section RealOperator

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Maximal real domain of $\ln(-\Delta)_{\mathbb{R}}$ in $L^2(E, \mathbb{R})$: those real $L^2$
functions whose complexification lies in $\mathcal{D}(\ln(-\Delta))$. -/
def realLogLaplacianDomain : Submodule ℝ (Lp ℝ 2 (volume : Measure E)) :=
  ((logLaplacian E).domain.restrictScalars ℝ).comap
    (Lp.ofRealLI ℂ 2 (volume : Measure E)).toLinearMap

/-- Definitional unfolding of `realLogLaplacianDomain`. -/
theorem realLogLaplacianDomain_def :
    realLogLaplacianDomain E =
      ((logLaplacian E).domain.restrictScalars ℝ).comap
        (Lp.ofRealLI ℂ 2 (volume : Measure E)).toLinearMap := by rfl

/-- Membership criterion for `realLogLaplacianDomain`. -/
@[simp, grind =]
theorem mem_realLogLaplacianDomain_iff (u : Lp ℝ 2 (volume : Measure E)) :
    u ∈ realLogLaplacianDomain E ↔
      Lp.ofRealLI ℂ 2 (volume : Measure E) u ∈ (logLaplacian E).domain := by
  rfl

/-- Closed symmetric realization $\ln(-\Delta)_{\mathbb{R}}$ of the logarithmic Laplacian on
`Lp ℝ 2 (volume : Measure E)`. -/
def realLogLaplacian :
    Lp ℝ 2 (volume : Measure E) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure E) where
  domain := realLogLaplacianDomain E
  toFun :=
    { toFun := fun u ↦ Lp.reCLM ℂ 2 (volume : Measure E)
        ((logLaplacian E)
          ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)), u.property⟩)
      map_add' := fun u v ↦ by
        have hsum :
            (⟨Lp.ofRealLI ℂ 2 (volume : Measure E)
                ((u + v : realLogLaplacianDomain E) : Lp ℝ 2 (volume : Measure E)),
              (u + v).property⟩ : (logLaplacian E).domain) =
            ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)), u.property⟩ +
              ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (v : Lp ℝ 2 (volume : Measure E)),
                v.property⟩ := by
          ext1
          simp only [Submodule.coe_add, map_add]
        rw [hsum, LinearPMap.map_add, (Lp.reCLM ℂ 2 (volume : Measure E)).map_add]
      map_smul' := fun c u ↦ by
        have hsm :
            (⟨Lp.ofRealLI ℂ 2 (volume : Measure E)
                ((c • u : realLogLaplacianDomain E) : Lp ℝ 2 (volume : Measure E)),
              (c • u).property⟩ : (logLaplacian E).domain) =
            (c : ℂ) • ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)),
              u.property⟩ := by
          refine Subtype.ext ?_
          change Lp.ofRealLI ℂ 2 (volume : Measure E) (c • (u : Lp ℝ 2 (volume : Measure E))) =
            (c : ℂ) • Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E))
          rw [(Lp.ofRealLI ℂ 2 (volume : Measure E)).map_smul]
          rfl
        rw [hsm, (logLaplacian E).map_smul, show ((c : ℂ) • _) = c • _ from rfl,
          (Lp.reCLM ℂ 2 (volume : Measure E)).map_smul]
        rfl }

/-- The domain of `realLogLaplacian E` is `realLogLaplacianDomain E`. -/
@[simp]
theorem realLogLaplacian_domain :
    (realLogLaplacian E).domain = realLogLaplacianDomain E := by rfl

/-- Evaluation formula for `realLogLaplacian E`. -/
@[simp, grind =]
theorem realLogLaplacian_apply (u : (realLogLaplacian E).domain) :
    (realLogLaplacian E) u =
      Lp.reCLM ℂ 2 (volume : Measure E)
        ((logLaplacian E) ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)),
          (mem_realLogLaplacianDomain_iff E _).mp (realLogLaplacian_domain E ▸ u.property)⟩) := by
  rfl

end RealOperator

section RealOperatorProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Hermitian-symmetry intertwining $\iota_{\mathbb{R}}(\ln(-\Delta)_{\mathbb{R}} u) =
\ln(-\Delta)(\iota_{\mathbb{R}} u)$ on $\mathcal{D}(\ln(-\Delta)_{\mathbb{R}})$. -/
theorem ofRealLI_realLogLaplacian (u : (realLogLaplacian E).domain) :
    Lp.ofRealLI ℂ 2 (volume : Measure E) ((realLogLaplacian E) u) =
      (logLaplacian E) ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)),
        (mem_realLogLaplacianDomain_iff E _).mp (realLogLaplacian_domain E ▸ u.property)⟩ := by
  have hF :
      ((𝓕 ((logLaplacian E) ⟨Lp.ofRealLI ℂ 2 (volume : Measure E)
          (u : Lp ℝ 2 (volume : Measure E)), u.property⟩) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) *
        ((𝓕 (Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E))) :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
    fourier_logLaplacian_apply_ae
      ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)), u.property⟩
  have hm : ∀ᵐ ξ ∂(volume : Measure E),
      ((logLaplacianSymbol (-ξ) : ℝ) : ℂ) = star ((logLaplacianSymbol ξ : ℝ) : ℂ) :=
    ae_of_all _ fun ξ ↦ by simp
  have heq := Lp.ofRealLI_reCLM_fourierInv_hermitian_mul_eq hm hF
  rw [FourierTransform.fourierInv_fourier_eq] at heq
  exact heq

/-- Fourier-side action formula for `realLogLaplacian`:
$\mathcal{F}(\iota_{\mathbb{R}}(\ln(-\Delta)_{\mathbb{R}} u))(\xi) = \psi_{\ln}(\xi)
\mathcal{F}(\iota_{\mathbb{R}} u)(\xi)$ a.e. -/
theorem fourier_ofRealLI_realLogLaplacian_ae (u : (realLogLaplacian E).domain) :
    ((𝓕 (Lp.ofRealLI ℂ 2 (volume : Measure E) ((realLogLaplacian E) u)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) *
        ((𝓕 (Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E))) :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  rw [ofRealLI_realLogLaplacian]
  exact fourier_logLaplacian_apply_ae _

/-- Symmetry of the real logarithmic Laplacian on $L^2(E, \mathbb{R})$. -/
theorem isFormalAdjoint_realLogLaplacian :
    (realLogLaplacian E).IsFormalAdjoint (realLogLaplacian E) := by
  intro u v
  apply Complex.ofReal_injective
  have hinner (a b : Lp ℝ 2 (volume : Measure E)) :
      (⟪a, b⟫_ℝ : ℂ) =
        ⟪Lp.ofRealLI ℂ 2 (volume : Measure E) a, Lp.ofRealLI ℂ 2 (volume : Measure E) b⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← Complex.ofRealLI_apply,
      ← Complex.ofRealLI.integral_comp_comm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) a, Lp.coeFn_ofRealLI (𝕜 := ℂ) b] with x ha hb
    simp [ha, hb, Complex.ofRealLI_apply]
  rw [hinner, hinner, ofRealLI_realLogLaplacian u, ofRealLI_realLogLaplacian v]
  exact (isSelfAdjoint_logLaplacian (E := E)).isFormalAdjoint
    ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u : Lp ℝ 2 (volume : Measure E)), u.property⟩
    ⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (v : Lp ℝ 2 (volume : Measure E)), v.property⟩

/-- The graph of `realLogLaplacian E` is closed in
$L^2(E, \mathbb{R}) \times L^2(E, \mathbb{R})$. -/
theorem isClosed_realLogLaplacian : (realLogLaplacian E).IsClosed := by
  let emb : Lp ℝ 2 (volume : Measure E) × Lp ℝ 2 (volume : Measure E) →
      Lp ℂ 2 (volume : Measure E) × Lp ℂ 2 (volume : Measure E) :=
    Prod.map (Lp.ofRealLI ℂ 2 (volume : Measure E)) (Lp.ofRealLI ℂ 2 (volume : Measure E))
  have hemb_cont : Continuous emb :=
    (Lp.ofRealLI ℂ 2 (volume : Measure E)).continuous.prodMap
      (Lp.ofRealLI ℂ 2 (volume : Measure E)).continuous
  have hpre :
      (((realLogLaplacian E).graph :
          Submodule ℝ (Lp ℝ 2 (volume : Measure E) × Lp ℝ 2 (volume : Measure E))) :
        Set (Lp ℝ 2 (volume : Measure E) × Lp ℝ 2 (volume : Measure E))) =
      emb ⁻¹' (((logLaplacian E).graph :
          Submodule ℂ (Lp ℂ 2 (volume : Measure E) × Lp ℂ 2 (volume : Measure E))) :
        Set (Lp ℂ 2 (volume : Measure E) × Lp ℂ 2 (volume : Measure E))) := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, emb, Prod.map_apply]
    constructor
    · rintro ⟨u', rfl, rfl⟩
      refine ⟨⟨Lp.ofRealLI ℂ 2 (volume : Measure E) (u' : Lp ℝ 2 (volume : Measure E)),
        u'.property⟩, rfl, ?_⟩
      exact (ofRealLI_realLogLaplacian u').symm
    · rintro ⟨w', hw'1, hw'2⟩
      have hu : u ∈ realLogLaplacianDomain E := by
        rw [mem_realLogLaplacianDomain_iff, ← hw'1]
        exact w'.property
      refine ⟨⟨u, hu⟩, rfl, ?_⟩
      apply (Lp.ofRealLI ℂ 2 (volume : Measure E)).injective
      rw [ofRealLI_realLogLaplacian ⟨u, hu⟩]
      have hdom :
          (⟨Lp.ofRealLI ℂ 2 (volume : Measure E) u, hu⟩ : (logLaplacian E).domain) = w' :=
        Subtype.ext hw'1.symm
      rw [hdom, hw'2]
  change _root_.IsClosed
    (((realLogLaplacian E).graph :
        Submodule ℝ (Lp ℝ 2 (volume : Measure E) × Lp ℝ 2 (volume : Measure E))) :
      Set (Lp ℝ 2 (volume : Measure E) × Lp ℝ 2 (volume : Measure E)))
  rw [hpre]
  exact (isClosed_logLaplacian (E := E)).preimage hemb_cont

/-- Every real Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{R})$ lies in
$\mathcal{D}(\ln(-\Delta)_{\mathbb{R}})$ when `[Nontrivial E]`. -/
theorem schwartz_mem_realLogLaplacian_domain [Nontrivial E] (φ : 𝓢(E, ℝ)) :
    φ.toLp 2 (volume : Measure E) ∈ (realLogLaplacian E).domain := by
  rw [realLogLaplacian_domain, mem_realLogLaplacianDomain_iff]
  have heq : Lp.ofRealLI ℂ 2 (volume : Measure E) (φ.toLp 2 (volume : Measure E)) =
      (φ.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure E) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (φ.toLp 2 (volume : Measure E)),
      φ.coeFn_toLp two_ne_zero volume,
      (φ.postcompCLM Complex.ofRealCLM).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [heq]
  exact schwartz_mem_logLaplacian_domain _

/-- $\mathcal{D}(\ln(-\Delta)_{\mathbb{R}})$ is dense in $L^2(E, \mathbb{R})$. -/
theorem dense_realLogLaplacian_domain :
    Dense ((realLogLaplacian E).domain : Set (Lp ℝ 2 (volume : Measure E))) := by
  rw [Metric.dense_iff]
  intro u r hr
  have hdense := dense_logLaplacian_domain (E := E)
  obtain ⟨w, hw_ball, hw_dom⟩ :=
    Metric.dense_iff.mp hdense (Lp.ofRealLI ℂ 2 (volume : Measure E) u) r hr
  rw [SetLike.mem_coe] at hw_dom
  have hw_conj : star w ∈ (logLaplacian E).domain := by
    rw [mem_logLaplacian_domain_iff]
    have hdom_mem : MemLp (fun ξ : E ↦ (logLaplacianSymbol ξ : ℂ) *
        ((𝓕 w : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 (volume : Measure E) :=
      (mem_logLaplacian_domain_iff w).mp hw_dom
    have hneg_mem : MemLp (fun ξ : E ↦
        (logLaplacianSymbol ξ : ℂ) *
          star (((𝓕 w : Lp ℂ 2 (volume : Measure E)) : E → ℂ) (-ξ))) 2 (volume : Measure E) := by
      refine (hdom_mem.star.comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure E))).ae_eq (ae_of_all _ fun ξ ↦ ?_)
      simp [Function.comp_apply]
    refine hneg_mem.ae_eq ?_
    filter_upwards [Lp.fourier_star_ae_eq_star_neg w] with ξ hξ
    rw [hξ]
  let w_even : Lp ℂ 2 (volume : Measure E) := ((2 : ℂ)⁻¹) • (w + star w)
  have hw_even_dom : w_even ∈ (logLaplacian E).domain :=
    (logLaplacian E).domain.smul_mem _ ((logLaplacian E).domain.add_mem hw_dom hw_conj)
  have hw_even_re :
      Lp.ofRealLI ℂ 2 (volume : Measure E) (Lp.reCLM ℂ 2 (volume : Measure E) w) = w_even := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (Lp.reCLM ℂ 2 (volume : Measure E) w),
      Lp.coeFn_reCLM (𝕜 := ℂ) w,
      Lp.coeFn_smul ((2 : ℂ)⁻¹) (w + star w), Lp.coeFn_add w (star w), Lp.coeFn_star w]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.add_apply, h5, Pi.star_apply,
      RCLike.re_to_complex, Complex.star_def, Complex.add_conj]
    change ((w x).re : ℂ) = _
    push_cast
    ring
  refine ⟨Lp.reCLM ℂ 2 (volume : Measure E) w, ?_, ?_⟩
  · change dist (Lp.reCLM ℂ 2 (volume : Measure E) w) u < r
    rw [dist_eq_norm]
    have hre_sub : Lp.reCLM ℂ 2 (volume : Measure E) w - u =
        Lp.reCLM ℂ 2 (volume : Measure E) (w - Lp.ofRealLI ℂ 2 (volume : Measure E) u) := by
      rw [map_sub, Lp.reCLM_ofRealLI]
    rw [hre_sub]
    calc
      ‖Lp.reCLM ℂ 2 (volume : Measure E) (w - Lp.ofRealLI ℂ 2 (volume : Measure E) u)‖
          ≤ ‖w - Lp.ofRealLI ℂ 2 (volume : Measure E) u‖ := by
            rw [Lp.norm_def, Lp.norm_def]
            refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
            refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
            filter_upwards [Lp.coeFn_reCLM (𝕜 := ℂ)
              (w - Lp.ofRealLI ℂ 2 (volume : Measure E) u)] with x hx
            rw [hx, RCLike.re_to_complex]
            exact Complex.abs_re_le_norm _
      _ < r := by simpa [dist_eq_norm] using hw_ball
  · rw [SetLike.mem_coe, realLogLaplacian_domain, mem_realLogLaplacianDomain_iff, hw_even_re]
    exact hw_even_dom

end RealOperatorProps

/-! ### 4. Concrete Domain Separation Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- On $\mathbb{R}$, $\mathcal{D}(\ln(-\Delta)_{\mathbb{R}})$ contains a nonzero element $u_+$
with $\ln(-\Delta)_{\mathbb{R}} u_+ \neq 0$, and is a proper subspace of
$L^2(\mathbb{R}, \mathbb{R})$. -/
theorem exists_realLogLaplacian_witness_and_improper :
    (∃ u : (realLogLaplacian ℝ).domain, (u : Lp ℝ 2 (volume : Measure ℝ)) ≠ 0 ∧
      (realLogLaplacian ℝ) u ≠ 0) ∧
      ∃ v : Lp ℝ 2 (volume : Measure ℝ), v ∉ (realLogLaplacian ℝ).domain := by
  constructor
  · let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : 𝓢(ℝ, ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
    have hmem := schwartz_mem_realLogLaplacian_domain φ
    let u : (realLogLaplacian ℝ).domain := ⟨φ.toLp 2 (volume : Measure ℝ), hmem⟩
    have hu_ne : (u : Lp ℝ 2 (volume : Measure ℝ)) ≠ 0 := by
      intro h0
      change φ.toLp 2 (volume : Measure ℝ) = 0 at h0
      have hae : (φ : ℝ → ℝ) =ᵐ[volume] 0 :=
        (φ.coeFn_toLp two_ne_zero (volume : Measure ℝ)).symm.trans
          (h0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
      have hEq : (φ : ℝ → ℝ) = 0 :=
        (Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).mp hae
      have hval := congrFun hEq 0
      have hφ0 : φ 0 = 1 := by
        simpa [φ] using χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      simp [hφ0] at hval
    refine ⟨u, hu_ne, ?_⟩
    intro hTu
    have hcu :
        (logLaplacian ℝ)
          ⟨Lp.ofRealLI ℂ 2 (volume : Measure ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)), u.property⟩ =
        (0 : ℂ) • Lp.ofRealLI ℂ 2 (volume : Measure ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) := by
      rw [← ofRealLI_realLogLaplacian u, hTu, map_zero, zero_smul]
    have hmem0 : (0 : ℂ) ∈ (logLaplacian ℝ).pointSpectrum := by
      rw [LinearPMap.mem_pointSpectrum_iff_exists]
      exact ⟨⟨Lp.ofRealLI ℂ 2 (volume : Measure ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)), u.property⟩,
        fun h ↦ hu_ne ((Lp.ofRealLI ℂ 2 (volume : Measure ℝ)).injective (by simpa using h)), hcu⟩
    rw [pointSpectrum_logLaplacian_eq_empty] at hmem0
    exact hmem0
  · by_contra hall
    push Not at hall
    have htopC : (logLaplacian ℝ).domain = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hre : Lp.reCLM ℂ 2 (volume : Measure ℝ) w ∈ (realLogLaplacian ℝ).domain := hall _
      have him : Lp.imCLM ℂ 2 (volume : Measure ℝ) w ∈ (realLogLaplacian ℝ).domain := hall _
      rw [realLogLaplacian_domain, mem_realLogLaplacianDomain_iff] at hre him
      have hsplit : w =
          Lp.ofRealLI ℂ 2 (volume : Measure ℝ) (Lp.reCLM ℂ 2 (volume : Measure ℝ) w) +
            Complex.I • Lp.ofRealLI ℂ 2 (volume : Measure ℝ)
              (Lp.imCLM ℂ 2 (volume : Measure ℝ) w) :=
        (Lp.ofRealLI_reCLM_add_I_smul_imCLM w).symm
      rw [hsplit]
      exact (logLaplacian ℝ).domain.add_mem hre ((logLaplacian ℝ).domain.smul_mem Complex.I him)
    let L : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      { toFun := fun x ↦ (logLaplacian ℝ) ⟨x, htopC.symm ▸ Submodule.mem_top⟩
        map_add' := fun x y ↦ (logLaplacian ℝ).map_add
          ⟨x, htopC.symm ▸ Submodule.mem_top⟩ ⟨y, htopC.symm ▸ Submodule.mem_top⟩
        map_smul' := fun c x ↦ (logLaplacian ℝ).map_smul c
          ⟨x, htopC.symm ▸ Submodule.mem_top⟩ }
    have hgraph :
        (L.graph : Set (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) =
          (((logLaplacian ℝ).graph :
              Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) :
            Set (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h ↦ ⟨⟨x, htopC.symm ▸ Submodule.mem_top⟩, rfl, h.symm⟩,
        fun ⟨x', hx', hy'⟩ ↦ by cases hx'; exact hy'.symm⟩
    have hclosedL : _root_.IsClosed
        (L.graph : Set (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) := by
      rw [hgraph]
      exact isClosed_logLaplacian (E := ℝ)
    let Tclm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      ContinuousLinearMap.ofIsClosedGraph hclosedL
    have hPMap : Tclm.toLinearMap.toPMap ⊤ = logLaplacian ℝ :=
      LinearPMap.ext htopC.symm fun _ _ _ ↦ rfl
    have hspec_eq : (logLaplacian ℝ).spectrum = _root_.spectrum ℂ Tclm := by
      rw [← hPMap, Tclm.spectrum_toPMap_top]
    obtain ⟨R, hR⟩ := (_root_.spectrum.isBounded ℂ Tclm).subset_closedBall (0 : ℂ)
    have hmem_spec : ((max R 0 + 1 : ℝ) : ℂ) ∈ _root_.spectrum ℂ Tclm := by
      rw [← hspec_eq, spectrum_logLaplacian_eq_ofReal]
      exact ⟨_, rfl⟩
    have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_spec
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left R 0]

end Witnesses

end PDE

end
