module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Convolution.Young

/-!
# Bounded $L^1$ Convolution Operators, Angular Fourier Multipliers, and Product Factorization

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$, every
integrable kernel $\varphi \in L^1(E; \mathbb{C})$ defines a bounded linear convolution operator
$(K_\varphi u)(x) = \int_E \varphi(x - y) u(y)\,\mathrm{d}y$ on $L^2(E; \mathbb{C})$ with operator
norm $\|K_\varphi\| \le \int_E \|\varphi(x)\|\,\mathrm{d}x$. On the frequency side, $K_\varphi$
coincides with the $L^2$ Fourier multiplier with bounded continuous symbol $\mathcal{F}\varphi$;
under the unitary angular-frequency Bochner–Plancherel transform $\mathcal{F}_B$, it acts almost
everywhere by multiplication with $(2\pi)^{d/2} (\mathcal{F}_B \varphi)(p)$.

For real-valued integrable kernels $\varphi \in L^1(E; \mathbb{R})$, `realConvolutionCLM φ hφ` is
self-adjoint if and only if $\mathcal{F}_B \varphi$ is everywhere real-valued, which holds in
particular whenever $\varphi$ is even. Finally, for coordinate-split tensor products on
$\mathbb{R}^{m + k}$ (`EuclideanSpace ℝ (Fin (m + k))`), integrability, total integrals, and
pointwise angular Bochner–Fourier transforms factor multiplicatively across the two factors. We
conclude with explicit positive and negative non-vacuity benchmarks on `EuclideanSpace ℝ (Fin 1)`.

## Main definitions

* `PaperLib.MeasureTheory.l1ConvolutionCLM`: bounded $L^1$ convolution operator on
  $L^2(E; \mathbb{C})$.
* `PaperLib.MeasureTheory.realConvolutionCLM`: specialization to real-valued integrable kernels
  $\varphi : E \to \mathbb{R}$.
* `PaperLib.MeasureTheory.euclideanSplitFirst`, `PaperLib.MeasureTheory.euclideanSplitSecond`,
  `PaperLib.MeasureTheory.euclideanSplitMul`, `PaperLib.MeasureTheory.euclideanFinSplitEquiv`:
  Euclidean coordinate-split maps and tensor products on $\mathbb{R}^{m + k}$.
* `PaperLib.MeasureTheory.euclideanFinOneEquiv`, `PaperLib.MeasureTheory.finOneEvenIndicator`,
  `PaperLib.MeasureTheory.finOneOddStep`: 1D Euclidean equivalence and benchmark kernels.

## Main results

* `PaperLib.MeasureTheory.eLpNorm_convolution_mul_two_le`,
  `PaperLib.MeasureTheory.Integrable.memLp_convolution_mul_two`,
  `PaperLib.MeasureTheory.coeFn_l1ConvolutionCLM`,
  `PaperLib.MeasureTheory.norm_l1ConvolutionCLM_le`,
  `PaperLib.MeasureTheory.coeFn_realConvolutionCLM`,
  `PaperLib.MeasureTheory.norm_realConvolutionCLM_le`: Young $L^1 \star L^2 \to L^2$ bounds and
  almost-everywhere integral formulas.
* `PaperLib.MeasureTheory.memLp_top_fourier_of_integrable`,
  `PaperLib.MeasureTheory.l1ConvolutionCLM_eq_fourierMultiplierCLM`,
  `PaperLib.MeasureTheory.fourierMultiplierCLM_eq_iff`,
  `PaperLib.MeasureTheory.l1ConvolutionCLM_eq_zero_iff`,
  `PaperLib.MeasureTheory.fourier_l1ConvolutionCLM`,
  `PaperLib.MeasureTheory.bochnerPlancherel_l1ConvolutionCLM`,
  `PaperLib.MeasureTheory.bochnerPlancherel_realConvolutionCLM`: multiplier and Bochner–Plancherel
  formulas.
* `PaperLib.MeasureTheory.Integrable.continuous_bochnerFourier`,
  `PaperLib.MeasureTheory.bochnerFourier_zero_apply`,
  `PaperLib.MeasureTheory.two_pi_rpow_mul_bochnerFourier_zero`,
  `PaperLib.MeasureTheory.im_fourier_ofReal_eq_zero_of_even`,
  `PaperLib.MeasureTheory.im_bochnerFourier_ofReal_eq_zero_of_even`,
  `PaperLib.MeasureTheory.bochnerFourier_ofReal_eq_re_of_even`,
  `PaperLib.MeasureTheory.isSelfAdjoint_realConvolutionCLM_iff`,
  `PaperLib.MeasureTheory.isSelfAdjoint_realConvolutionCLM`: even real kernels and $L^2$
  self-adjointness.
* `PaperLib.MeasureTheory.bochnerFourier_comp_linearIsometryEquiv`,
  `PaperLib.MeasureTheory.integrable_euclideanSplitMul`,
  `PaperLib.MeasureTheory.integral_euclideanSplitMul`,
  `PaperLib.MeasureTheory.integral_euclideanSplitMul_real`,
  `PaperLib.MeasureTheory.bochnerFourier_euclideanSplitMul`,
  `PaperLib.MeasureTheory.bochnerFourier_ofReal_euclideanSplitMul`: Euclidean coordinate-split
  factorization.
* `PaperLib.MeasureTheory.isSelfAdjoint_realConvolutionCLM_finOneEvenIndicator`,
  `PaperLib.MeasureTheory.im_bochnerFourier_finOneOddStep_ne_zero`,
  `PaperLib.MeasureTheory.not_isSelfAdjoint_realConvolutionCLM_finOneOddStep`: 1D Euclidean
  benchmarks.

## References

* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993,
  DOI `10.1007/978-3-0348-8570-6`.
* G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
* Yuming Chen, Vitali Vougalter, *Stability and instability of constant stationary solutions to
  some integro-differential equations*, arXiv:2409.03191 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform Convolution InnerProductSpace ComplexInnerProductSpace
  SchwartzMap

namespace PaperLib.MeasureTheory

/-! ### Bounded $L^1$ Convolution Operator on $L^2(E; \mathbb{C})$ -/

section ConvolutionOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem opENorm_mul_complex_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
  have hnorm : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by simp
  exact (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal hnorm).trans_eq ENNReal.ofReal_one)

/-- Young's $L^1 \star L^2 \to L^2$ norm estimate specialized to complex multiplication
convolution: `‖φ ⋆ u‖₂ ≤ ‖φ‖₁ ‖u‖₂`. -/
theorem eLpNorm_convolution_mul_two_le {φ g : E → ℂ}
    (hφ : AEStronglyMeasurable φ volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume ≤
      eLpNorm φ 1 volume * eLpNorm g 2 volume := by
  calc eLpNorm (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm φ 1 volume * eLpNorm g 2 volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hφ hg (by norm_num)
    _ ≤ 1 * eLpNorm φ 1 volume * eLpNorm g 2 volume := by gcongr; exact opENorm_mul_complex_le_one
    _ = eLpNorm φ 1 volume * eLpNorm g 2 volume := by rw [one_mul]

/-- If `φ ∈ L¹(E; ℂ)` and `g ∈ L²(E; ℂ)`, then the Bochner convolution
`φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g` belongs to `L²(E; ℂ)`. -/
theorem Integrable.memLp_convolution_mul_two {φ g : E → ℂ}
    (hφ : Integrable φ volume) (hg : MemLp g 2 volume) :
    MemLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
    (eLpNorm_convolution_mul_two_le hφ.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hφ).eLpNorm_lt_top hg.eLpNorm_lt_top)

private theorem ae_convolutionExistsAt_of_integrable_memLp_two {φ g : E → ℂ}
    (hφ : Integrable φ volume) (hg : MemLp g 2 volume) :
    ∀ᵐ x ∂(volume : Measure E),
      ConvolutionExistsAt φ g x (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let f₁ : E → ℝ≥0∞ := fun t ↦ ‖φ t‖ₑ
  let g₁ : E → ℝ≥0∞ := fun t ↦ ‖g t‖ₑ
  have hf₁ : AEMeasurable f₁ volume := hφ.aestronglyMeasurable.eNorm
  have hg₁ : AEMeasurable g₁ volume := hg.aestronglyMeasurable.eNorm
  have hconv : eLpNorm (f₁ ⋆ₗ[volume] g₁) 2 volume < ∞ := by
    calc eLpNorm (f₁ ⋆ₗ[volume] g₁) 2 volume
        ≤ eLpNorm f₁ 1 volume * eLpNorm g₁ 2 volume :=
          eLpNorm_lconvolution_le le_rfl (by norm_num) (by norm_num) hf₁ hg₁
      _ = eLpNorm φ 1 volume * eLpNorm g 2 volume := by
          rw [eLpNorm_eNorm φ hφ.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable]
      _ < ∞ := ENNReal.mul_lt_top
          (memLp_one_iff_integrable.mpr hφ).eLpNorm_lt_top hg.eLpNorm_lt_top
  have hmeas : AEStronglyMeasurable (f₁ ⋆ₗ[volume] g₁) volume :=
    (aemeasurable_lconvolution hf₁ hg₁).aestronglyMeasurable
  have hlint : ∫⁻ x, ((f₁ ⋆ₗ[volume] g₁) x) ^ (2 : ℝ) ∂volume < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas] at hconv
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self] at hconv
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hconv
    exact lt_irrefl _ hconv
  filter_upwards [ae_lt_top' (hmeas.aemeasurable.pow_const (2 : ℝ)) hlint.ne] with x hx
  have hx' : (f₁ ⋆ₗ[volume] g₁) x < ∞ := by
    by_contra hx_top
    rw [not_lt, top_le_iff] at hx_top
    rw [hx_top, ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact lt_irrefl _ hx
  refine ⟨hφ.aestronglyMeasurable.convolution_integrand_snd (ContinuousLinearMap.mul ℂ ℂ)
    hg.aestronglyMeasurable x, ?_⟩
  rw [hasFiniteIntegral_def]
  refine lt_of_eq_of_lt ?_ hx'
  rw [lconvolution_def]
  exact lintegral_congr fun t ↦ by simp [f₁, g₁, sub_eq_add_neg, add_comm]

private def l1ConvolutionLinearMap (φ : E → ℂ) (hφ : Integrable φ volume) :
    Lp ℂ 2 (volume : Measure E) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun u := (Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).toLp
    (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u)
  map_add' u v := Lp.ext <| by
    have hcongr := convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      (EventuallyEq.refl (ae volume) φ) (Lp.coeFn_add u v)
    filter_upwards [(Integrable.memLp_convolution_mul_two hφ (Lp.memLp (u + v))).coeFn_toLp,
      Lp.coeFn_add ((Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).toLp _)
        ((Integrable.memLp_convolution_mul_two hφ (Lp.memLp v)).toLp _),
      (Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).coeFn_toLp,
      (Integrable.memLp_convolution_mul_two hφ (Lp.memLp v)).coeFn_toLp,
      ae_convolutionExistsAt_of_integrable_memLp_two hφ (Lp.memLp u),
      ae_convolutionExistsAt_of_integrable_memLp_two hφ (Lp.memLp v)] with x h1 h2 h3 h4 hu hv
    rw [h1, hcongr, hu.distrib_add hv, h2, Pi.add_apply, h3, h4]
  map_smul' c u := Lp.ext <| by
    have hcongr := convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      (EventuallyEq.refl (ae volume) φ) (Lp.coeFn_smul c u)
    filter_upwards [(Integrable.memLp_convolution_mul_two hφ (Lp.memLp (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).toLp _),
      (Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, hcongr, convolution_smul, Pi.smul_apply, h2, Pi.smul_apply, h3]

/-- **Bounded $L^1$ Convolution Operator on $L^2(E; \mathbb{C})$**: for `φ ∈ L¹(E; ℂ)`, the
continuous linear operator sending `u ∈ L²(E; ℂ)` to the class of `φ ⋆ u`. -/
def l1ConvolutionCLM (φ : E → ℂ) (hφ : Integrable φ volume) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (l1ConvolutionLinearMap φ hφ).mkContinuous (∫ x, ‖φ x‖) fun u ↦ by
    dsimp only [l1ConvolutionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def]
    have hbound := eLpNorm_convolution_mul_two_le hφ.aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
    have hφ_top : eLpNorm φ 1 volume ≠ ∞ := (memLp_one_iff_integrable.mpr hφ).eLpNorm_ne_top
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hφ_top (Lp.eLpNorm_ne_top u)) hbound
    rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hφ.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hφ.aestronglyMeasurable] at htoReal
    exact htoReal

/-- Almost-everywhere agreement of `l1ConvolutionCLM φ hφ u` with the Bochner convolution
`φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u`. -/
theorem coeFn_l1ConvolutionCLM_eq_convolution (φ : E → ℂ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(l1ConvolutionCLM φ hφ u) : E → ℂ) =ᵐ[volume]
      φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u :=
  (Integrable.memLp_convolution_mul_two hφ (Lp.memLp u)).coeFn_toLp

/-- Almost-everywhere integral formula for `l1ConvolutionCLM`:
`(l1ConvolutionCLM φ hφ u) x = ∫ y, φ (x - y) * u y` for almost every `x : E`. -/
theorem coeFn_l1ConvolutionCLM (φ : E → ℂ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(l1ConvolutionCLM φ hφ u) : E → ℂ) =ᵐ[volume] fun x ↦ ∫ y, φ (x - y) * u y := by
  filter_upwards [coeFn_l1ConvolutionCLM_eq_convolution φ hφ u] with x hx
  rw [hx, convolution_mul_swap]

/-- Operator norm bound for `l1ConvolutionCLM`: `‖l1ConvolutionCLM φ hφ‖ ≤ ∫ x, ‖φ x‖`. -/
theorem norm_l1ConvolutionCLM_le (φ : E → ℂ) (hφ : Integrable φ volume) :
    ‖l1ConvolutionCLM φ hφ‖ ≤ ∫ x, ‖φ x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Bounded $L^2(E; \mathbb{C})$ convolution operator with a real-valued integrable kernel
`φ : E → ℝ`, defined by coercing `φ` to `E → ℂ`. -/
@[expose]
def realConvolutionCLM (φ : E → ℝ) (hφ : Integrable φ volume) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  l1ConvolutionCLM (fun x ↦ (φ x : ℂ)) hφ.ofReal

/-- Definitional unfolding of `realConvolutionCLM`. -/
theorem realConvolutionCLM_def (φ : E → ℝ) (hφ : Integrable φ volume) :
    realConvolutionCLM φ hφ = l1ConvolutionCLM (fun x ↦ (φ x : ℂ)) hφ.ofReal := rfl

/-- Almost-everywhere integral formula for `realConvolutionCLM`:
`(realConvolutionCLM φ hφ u) x = ∫ y, (φ (x - y) : ℂ) * u y` for almost every `x : E`. -/
theorem coeFn_realConvolutionCLM (φ : E → ℝ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(realConvolutionCLM φ hφ u) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, (φ (x - y) : ℂ) * u y :=
  coeFn_l1ConvolutionCLM (fun x ↦ (φ x : ℂ)) hφ.ofReal u

/-- Operator norm bound for `realConvolutionCLM`: `‖realConvolutionCLM φ hφ‖ ≤ ∫ x, ‖φ x‖`. -/
theorem norm_realConvolutionCLM_le (φ : E → ℝ) (hφ : Integrable φ volume) :
    ‖realConvolutionCLM φ hφ‖ ≤ ∫ x, ‖φ x‖ :=
  (norm_l1ConvolutionCLM_le (fun x ↦ (φ x : ℂ)) hφ.ofReal).trans_eq
    (integral_congr_ae (.of_forall fun x ↦ Complex.norm_real (φ x)))

end ConvolutionOperator

/-! ### Exact Fourier Multiplier Identification -/

section MultiplierIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For an integrable function `φ`, its Fourier integral `𝓕 φ` is continuous and bounded, hence
belongs to `MemLp (𝓕 φ) ∞ volume`. -/
theorem memLp_top_fourier_of_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {φ : E → F} (hφ : Integrable φ volume) :
    MemLp (𝓕 φ) ∞ volume :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr <|
    (TauCeti.eLpNorm_fourier_top_le φ).trans_lt (memLp_one_iff_integrable.mpr hφ).eLpNorm_lt_top

/-- **Exact Fourier Multiplier Identification**: on $L^2(E; \mathbb{C})$, the $L^1$ convolution
operator `l1ConvolutionCLM φ hφ` coincides with `Lp.fourierMultiplierCLM` with symbol `𝓕 φ`. -/
theorem l1ConvolutionCLM_eq_fourierMultiplierCLM (φ : E → ℂ) (hφ : Integrable φ volume) :
    l1ConvolutionCLM φ hφ =
      Lp.fourierMultiplierCLM ℂ ((memLp_top_fourier_of_integrable hφ).toLp (𝓕 φ)) := by
  let m : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourier_of_integrable hφ).toLp (𝓕 φ)
  ext1 u
  refine DenseRange.induction_on
    (p := fun v ↦ l1ConvolutionCLM φ hφ v = Lp.fourierMultiplierCLM ℂ m v)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_eq (l1ConvolutionCLM φ hφ).continuous (Lp.fourierMultiplierCLM ℂ m).continuous) ?_
  intro g
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change 𝓕 (l1ConvolutionCLM φ hφ (g.toLp 2)) = 𝓕 (Lp.fourierMultiplierCLM ℂ m (g.toLp 2))
  rw [Lp.fourier_fourierMultiplierCLM]
  let ψ : E → ℂ := φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g : E → ℂ)
  have hψ₁ : Integrable ψ volume :=
    hφ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) g.integrable
  have hψ₂ : MemLp ψ 2 volume :=
    Integrable.memLp_convolution_mul_two hφ (g.memLp 2 (by norm_num) volume)
  have htoLp_g : g.toLp 2 = (g.memLp 2 (by norm_num) volume).toLp (g : E → ℂ) :=
    Lp.ext ((g.coeFn_toLp (p := 2) (by norm_num) volume).trans
      (g.memLp 2 (by norm_num) volume).coeFn_toLp.symm)
  have hconv_g : l1ConvolutionCLM φ hφ (g.toLp 2) = hψ₂.toLp ψ := by
    apply Lp.ext
    have hcongr := convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      (EventuallyEq.refl (ae volume) φ) (g.coeFn_toLp (p := 2) (by norm_num) volume)
    filter_upwards [coeFn_l1ConvolutionCLM_eq_convolution φ hφ (g.toLp 2),
      hψ₂.coeFn_toLp] with x hx1 hx2
    rw [hx1, hcongr, hx2]
  rw [hconv_g, htoLp_g]
  apply Lp.ext
  filter_upwards [hψ₁.coeFn_fourier_toLp hψ₂,
    Lp.coeFn_lpSMul (r := 2) m (𝓕 ((g.memLp 2 (by norm_num) volume).toLp (g : E → ℂ))),
    (memLp_top_fourier_of_integrable hφ).coeFn_toLp,
    g.integrable.coeFn_fourier_toLp (g.memLp 2 (by norm_num) volume)] with ξ hξ1 hξ2 hξ3 hξ4
  rw [hξ1, hξ2, Pi.smul_apply', hξ3, hξ4]
  exact Real.fourier_mul_convolution_eq hφ g.integrable ξ

/-- Faithfulness of the $L^\infty \to \mathcal{B}(L^2)$ Fourier multiplier representation on
`L²(E; ℂ)`: two symbols in `L^∞(E; ℂ)` define the same multiplier if and only if they are equal. -/
theorem fourierMultiplierCLM_eq_iff (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    Lp.fourierMultiplierCLM ℂ m₁ = Lp.fourierMultiplierCLM ℂ m₂ ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ h ▸ rfl⟩
  have hball : ∀ n : ℕ, ∀ᵐ ξ ∂(volume : Measure E),
      ξ ∈ Metric.ball (0 : E) (n + 1 : ℝ) → m₁ ξ = m₂ ξ := fun n ↦ by
    let g : Lp ℂ 2 (volume : Measure E) := indicatorConstLp 2
      (s := Metric.ball (0 : E) (n + 1 : ℝ)) measurableSet_ball measure_ball_lt_top.ne (1 : ℂ)
    have hg_coe : (⇑g : E → ℂ) =ᵐ[volume]
        (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    let u : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ g
    have hfu : (𝓕 u : Lp ℂ 2 (volume : Measure E)) = g := fourier_fourierInv_eq g
    have happ : (𝓕 (Lp.fourierMultiplierCLM ℂ m₁ u) : Lp ℂ 2 (volume : Measure E)) =
        𝓕 (Lp.fourierMultiplierCLM ℂ m₂ u) := by rw [h]
    rw [Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM, hfu] at happ
    have hae : (⇑(m₁ • g : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        ⇑(m₂ • g : Lp ℂ 2 (volume : Measure E)) := by rw [happ]
    filter_upwards [hae, Lp.coeFn_lpSMul (r := 2) m₁ g, Lp.coeFn_lpSMul (r := 2) m₂ g,
      hg_coe] with ξ hξ hξ1 hξ2 hξ3 hmem
    rw [hξ1, hξ2, Pi.smul_apply', Pi.smul_apply', hξ3, Set.indicator_of_mem hmem,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hξ
    exact hξ
  filter_upwards [ae_all_iff.mpr hball] with ξ hξ
  obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
  exact hξ n (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- An $L^1$ convolution operator `l1ConvolutionCLM φ hφ` vanishes if and only if the Fourier
integral `𝓕 φ` vanishes identically. -/
theorem l1ConvolutionCLM_eq_zero_iff (φ : E → ℂ) (hφ : Integrable φ volume) :
    l1ConvolutionCLM φ hφ = 0 ↔ ∀ ξ : E, 𝓕 φ ξ = 0 := by
  rw [l1ConvolutionCLM_eq_fourierMultiplierCLM φ hφ,
    ← Lp.fourierMultiplierCLM_zero (E := E) (F := ℂ), fourierMultiplierCLM_eq_iff]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · have hae : 𝓕 φ =ᵐ[volume] (0 : E → ℂ) :=
      (memLp_top_fourier_of_integrable hφ).coeFn_toLp.symm.trans
        ((Lp.ext_iff.mp h).trans (Lp.coeFn_zero ℂ ∞ (volume : Measure E)))
    exact congrFun
      ((Continuous.ae_eq_iff_eq volume hφ.continuous_fourier continuous_zero).mp hae) ξ
  · filter_upwards [(memLp_top_fourier_of_integrable hφ).coeFn_toLp,
      Lp.coeFn_zero ℂ ∞ (volume : Measure E)] with ξ h1 h2
    rw [h1, h2, Pi.zero_apply, h ξ]

/-- Under the $L^2$ Fourier transform `𝓕`, `l1ConvolutionCLM φ hφ` acts almost everywhere by
pointwise multiplication with `𝓕 φ`. -/
theorem fourier_l1ConvolutionCLM (φ : E → ℂ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(𝓕 (l1ConvolutionCLM φ hφ u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ 𝓕 φ ξ * (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [l1ConvolutionCLM_eq_fourierMultiplierCLM φ hφ, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((memLp_top_fourier_of_integrable hφ).toLp (𝓕 φ)) (𝓕 u),
    (memLp_top_fourier_of_integrable hφ).coeFn_toLp] with ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply', hξ2, smul_eq_mul]

/-- Exact rescaling identity recovering `𝓕 φ ((2π)⁻¹ • p)` from `bochnerFourier φ p`:
`(2π)^{d/2} * bochnerFourier φ p = 𝓕 φ ((2π)⁻¹ • p)`. -/
theorem two_pi_rpow_mul_bochnerFourier (φ : E → ℂ) (p : E) :
    (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier φ p =
      𝓕 φ ((2 * Real.pi)⁻¹ • p) := by
  rw [bochnerFourier_eq_smul_fourier, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity)]
  have hexp : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Under the unitary angular-frequency Bochner–Plancherel equivalence `Lp.bochnerPlancherelEquiv`,
`l1ConvolutionCLM φ hφ` acts almost everywhere by multiplication with
`(2π)^{d/2} * bochnerFourier φ p`. -/
theorem bochnerPlancherel_l1ConvolutionCLM (φ : E → ℂ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (l1ConvolutionCLM φ hφ u)) : E → ℂ) =ᵐ[volume]
      fun p ↦ (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier φ p * (Lp.bochnerPlancherelEquiv E ℂ u) p := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun p : E ↦ (2 * Real.pi)⁻¹ • p) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 (l1ConvolutionCLM φ hφ u))
  have h2 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 u)
  have h3 := hqmp.ae_eq_comp (fourier_l1ConvolutionCLM φ hφ u)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  dsimp only [Function.comp_apply] at hp3
  rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 (l1ConvolutionCLM φ hφ u)))) p =
    (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier φ p *
      (⇑(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 u))) p
  rw [hp1, hp2, hp3, two_pi_rpow_mul_bochnerFourier, Complex.real_smul, Complex.real_smul]
  ring

/-- Angular Bochner–Plancherel multiplier formula specialized to real-valued integrable kernels
`φ : E → ℝ`. -/
theorem bochnerPlancherel_realConvolutionCLM (φ : E → ℝ) (hφ : Integrable φ volume)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (realConvolutionCLM φ hφ u)) : E → ℂ) =ᵐ[volume]
      fun p ↦ (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier (fun x ↦ (φ x : ℂ)) p * (Lp.bochnerPlancherelEquiv E ℂ u) p := by
  rw [realConvolutionCLM_def]
  exact bochnerPlancherel_l1ConvolutionCLM (fun x ↦ (φ x : ℂ)) hφ.ofReal u

end MultiplierIdentification

/-! ### Angular Fourier Properties of Real Even Kernels and Self-Adjointness -/

section EvenRealKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For an integrable function `φ`, its angular-frequency Bochner–Fourier transform
`bochnerFourier φ` is everywhere continuous. -/
theorem Integrable.continuous_bochnerFourier {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {φ : E → H} (hφ : Integrable φ volume) :
    Continuous (bochnerFourier φ) := by
  rw [funext (bochnerFourier_eq_smul_fourier φ)]
  exact (hφ.continuous_fourier.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul _

/-- Zero-frequency evaluation of `bochnerFourier`:
`bochnerFourier φ 0 = (2π)^{-d/2} • ∫ x, φ x`. -/
theorem bochnerFourier_zero_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : E → H) :
    bochnerFourier φ 0 =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • ∫ x, φ x := by
  rw [bochnerFourier_def]
  exact congrArg _ (integral_congr_ae (.of_forall fun x ↦ by simp))

/-- Scaled zero-frequency identity for complex-valued functions:
`(2π)^{d/2} * bochnerFourier φ 0 = ∫ x, φ x`. -/
theorem two_pi_rpow_mul_bochnerFourier_zero (φ : E → ℂ) :
    (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier φ 0 =
      ∫ x, φ x := by
  rw [two_pi_rpow_mul_bochnerFourier, smul_zero, Real.fourier_eq']
  exact integral_congr_ae (.of_forall fun x ↦ by simp)

/-- If `φ : E → ℝ` is even (`∀ x, φ (-x) = φ x`), then `𝓕 (fun x ↦ (φ x : ℂ)) ξ` is fixed by
complex conjugation for every `ξ : E`. -/
theorem star_fourier_ofReal_eq_self_of_even {φ : E → ℝ} (h_even : ∀ x, φ (-x) = φ x) (ξ : E) :
    star (𝓕 (fun x : E ↦ (φ x : ℂ)) ξ) = 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := by
  conv_lhs => rw [Real.fourier_eq']
  conv_rhs => rw [Real.fourier_eq']
  rw [RCLike.star_def, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, h_even x,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  rw [inner_neg_left]
  push_cast
  ring

/-- For an even real-valued kernel `φ : E → ℝ`, the imaginary part of `𝓕 (fun x ↦ (φ x : ℂ)) ξ`
vanishes everywhere. -/
theorem im_fourier_ofReal_eq_zero_of_even {φ : E → ℝ} (h_even : ∀ x, φ (-x) = φ x) (ξ : E) :
    (𝓕 (fun x : E ↦ (φ x : ℂ)) ξ).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_fourier_ofReal_eq_self_of_even h_even ξ)

/-- For an even real-valued kernel `φ : E → ℝ`, the imaginary part of
`bochnerFourier (fun x ↦ (φ x : ℂ)) p` vanishes everywhere. -/
theorem im_bochnerFourier_ofReal_eq_zero_of_even {φ : E → ℝ} (h_even : ∀ x, φ (-x) = φ x)
    (p : E) :
    (bochnerFourier (fun x : E ↦ (φ x : ℂ)) p).im = 0 := by
  rw [bochnerFourier_eq_smul_fourier, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, im_fourier_ofReal_eq_zero_of_even h_even]
  ring

/-- For an even real-valued kernel `φ : E → ℝ`, `bochnerFourier (fun x ↦ (φ x : ℂ)) p` equals the
coercion of its real part. -/
theorem bochnerFourier_ofReal_eq_re_of_even {φ : E → ℝ} (h_even : ∀ x, φ (-x) = φ x) (p : E) :
    bochnerFourier (fun x : E ↦ (φ x : ℂ)) p =
      ((bochnerFourier (fun x : E ↦ (φ x : ℂ)) p).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    exact im_bochnerFourier_ofReal_eq_zero_of_even h_even p

/-- Exact characterization of self-adjointness for `realConvolutionCLM φ hφ`: the operator is
self-adjoint on `L²(E; ℂ)` if and only if `bochnerFourier (fun x ↦ (φ x : ℂ))` is everywhere
real-valued. -/
theorem isSelfAdjoint_realConvolutionCLM_iff (φ : E → ℝ) (hφ : Integrable φ volume) :
    IsSelfAdjoint (realConvolutionCLM φ hφ) ↔
      ∀ p : E, (bochnerFourier (fun x ↦ (φ x : ℂ)) p).im = 0 := by
  let fc : E → ℂ := fun x ↦ (φ x : ℂ)
  have hfc : Integrable fc volume := hφ.ofReal
  let m := (memLp_top_fourier_of_integrable hfc).toLp (𝓕 fc)
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, realConvolutionCLM_def,
    l1ConvolutionCLM_eq_fourierMultiplierCLM, Lp.adjoint_fourierMultiplierCLM,
    fourierMultiplierCLM_eq_iff]
  have hstar_ae : (⇑(star m) : E → ℂ) =ᵐ[volume] fun ξ ↦ star (𝓕 fc ξ) := by
    filter_upwards [Lp.coeFn_star m, (memLp_top_fourier_of_integrable hfc).coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.star_apply, h2]
  have hcont_star : Continuous (fun ξ : E ↦ star (𝓕 fc ξ)) :=
    continuous_star.comp hfc.continuous_fourier
  refine ⟨fun hm p ↦ ?_, fun him ↦ Lp.ext ?_⟩
  · have hae : (fun ξ : E ↦ star (𝓕 fc ξ)) =ᵐ[volume] 𝓕 fc :=
      hstar_ae.symm.trans ((Lp.ext_iff.mp hm).trans
        (memLp_top_fourier_of_integrable hfc).coeFn_toLp)
    have hpt := congrFun
      ((Continuous.ae_eq_iff_eq volume hcont_star hfc.continuous_fourier).mp hae)
      ((2 * Real.pi)⁻¹ • p)
    rw [bochnerFourier_eq_smul_fourier, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_eq_iff_im.mp hpt]
    ring
  · filter_upwards [hstar_ae, (memLp_top_fourier_of_integrable hfc).coeFn_toLp] with ξ h1 h2
    rw [h1, h2, RCLike.star_def, Complex.conj_eq_iff_im]
    have hres := two_pi_rpow_mul_bochnerFourier fc ((2 * Real.pi) • ξ)
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hres
    rw [← hres, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him ((2 * Real.pi) • ξ)]
    ring

/-- **Self-Adjointness of Real Even Convolution Operators**: if `φ : E → ℝ` is integrable and
even, then `realConvolutionCLM φ hφ` is self-adjoint on `L²(E; ℂ)`. -/
theorem isSelfAdjoint_realConvolutionCLM (φ : E → ℝ) (hφ : Integrable φ volume)
    (h_even : ∀ x, φ (-x) = φ x) :
    IsSelfAdjoint (realConvolutionCLM φ hφ) :=
  (isSelfAdjoint_realConvolutionCLM_iff φ hφ).mpr
    (im_bochnerFourier_ofReal_eq_zero_of_even h_even)

end EvenRealKernels

/-! ### Isometric Invariance and Product Factorization on Euclidean Spaces -/

section IsometricInvariance

variable {E₁ E₂ H : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup H]

/-- A real linear isometric equivalence between finite-dimensional inner product spaces preserves
integrability with respect to Lebesgue `volume`. -/
theorem integrable_comp_linearIsometryEquiv_iff (e : E₁ ≃ₗᵢ[ℝ] E₂) (f : E₂ → H) :
    Integrable (fun x ↦ f (e x)) volume ↔ Integrable f volume :=
  e.measurePreserving.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding

/-- A real linear isometric equivalence preserves Lebesgue integrals. -/
theorem integral_comp_linearIsometryEquiv [NormedSpace ℝ H] (e : E₁ ≃ₗᵢ[ℝ] E₂) (f : E₂ → H) :
    ∫ x : E₁, f (e x) = ∫ y : E₂, f y :=
  e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding f

/-- **Isometric Equivariance of `bochnerFourier`**: pulling back a function along a real linear
isometric equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂` pulls back its angular Bochner–Fourier transform. -/
theorem bochnerFourier_comp_linearIsometryEquiv [NormedSpace ℂ H] (e : E₁ ≃ₗᵢ[ℝ] E₂)
    (f : E₂ → H) (p : E₁) :
    bochnerFourier (fun x : E₁ ↦ f (e x)) p = bochnerFourier f (e p) := by
  rw [bochnerFourier_def, bochnerFourier_def, e.toLinearEquiv.finrank_eq]
  congr 1
  let g : E₂ → H := fun y ↦ Complex.exp (-(⟪y, e p⟫_ℝ : ℂ) * Complex.I) • f y
  have heq : (fun x : E₁ ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • f (e x)) =
      fun x : E₁ ↦ g (e x) := funext fun x ↦ by dsimp only [g]; rw [← e.inner_map_map x p]
  rw [heq]
  exact integral_comp_linearIsometryEquiv e g

end IsometricInvariance

section ProductSpace

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- Product integrability for scalar multiplication on `WithLp 2 (E₁ × E₂)`. -/
theorem integrable_withLp_prod_smul {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f₁ : E₁ → 𝕜} {f₂ : E₂ → F}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun z : WithLp 2 (E₁ × E₂) ↦ f₁ (WithLp.ofLp z).1 • f₂ (WithLp.ofLp z).2)
      volume := by
  let e : WithLp 2 (E₁ × E₂) ≃ᵐ E₁ × E₂ := (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm
  exact ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₁ E₂).integrable_comp_emb
    e.measurableEmbedding).mpr (hf₁.smul_prod hf₂)

/-- Product integrability on the $L^2$ inner-product direct sum `WithLp 2 (E₁ × E₂)`. -/
theorem integrable_withLp_prod_mul {f₁ : E₁ → ℂ} {f₂ : E₂ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun z : WithLp 2 (E₁ × E₂) ↦ f₁ (WithLp.ofLp z).1 * f₂ (WithLp.ofLp z).2)
      volume :=
  integrable_withLp_prod_smul hf₁ hf₂

/-- Fubini product integral identity for scalar multiplication on `WithLp 2 (E₁ × E₂)`. -/
theorem integral_withLp_prod_smul {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (f₁ : E₁ → 𝕜) (f₂ : E₂ → F) :
    ∫ z : WithLp 2 (E₁ × E₂), f₁ (WithLp.ofLp z).1 • f₂ (WithLp.ofLp z).2 =
      (∫ x₁ : E₁, f₁ x₁) • ∫ x₂ : E₂, f₂ x₂ := by
  let e : WithLp 2 (E₁ × E₂) ≃ᵐ E₁ × E₂ := (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm
  exact ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₁ E₂).integral_comp
    e.measurableEmbedding (fun q : E₁ × E₂ ↦ f₁ q.1 • f₂ q.2)).trans (integral_prod_smul f₁ f₂)

/-- Fubini product integral identity on `WithLp 2 (E₁ × E₂)`. -/
theorem integral_withLp_prod_mul (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) :
    ∫ z : WithLp 2 (E₁ × E₂), f₁ (WithLp.ofLp z).1 * f₂ (WithLp.ofLp z).2 =
      (∫ x₁ : E₁, f₁ x₁) * ∫ x₂ : E₂, f₂ x₂ :=
  integral_withLp_prod_smul f₁ f₂

/-- Multiplicative factorization of `bochnerFourier` on `WithLp 2 (E₁ × E₂)`. -/
theorem bochnerFourier_withLp_prod_mul (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ)
    (p : WithLp 2 (E₁ × E₂)) :
    bochnerFourier (fun z : WithLp 2 (E₁ × E₂) ↦
        f₁ (WithLp.ofLp z).1 * f₂ (WithLp.ofLp z).2) p =
      bochnerFourier f₁ (WithLp.ofLp p).1 * bochnerFourier f₂ (WithLp.ofLp p).2 := by
  rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def,
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).finrank_eq, Module.finrank_prod]
  have hsplit : (fun z : WithLp 2 (E₁ × E₂) ↦ Complex.exp (-(⟪z, p⟫_ℝ : ℂ) * Complex.I) •
        (f₁ (WithLp.ofLp z).1 * f₂ (WithLp.ofLp z).2)) =
      fun z : WithLp 2 (E₁ × E₂) ↦
        (Complex.exp (-(⟪(WithLp.ofLp z).1, (WithLp.ofLp p).1⟫_ℝ : ℂ) * Complex.I) •
          f₁ (WithLp.ofLp z).1) *
        (Complex.exp (-(⟪(WithLp.ofLp z).2, (WithLp.ofLp p).2⟫_ℝ : ℂ) * Complex.I) •
          f₂ (WithLp.ofLp z).2) := by
    ext z
    rw [WithLp.prod_inner_apply, Complex.ofReal_add]
    have hexp : -(↑⟪(WithLp.ofLp z).1, (WithLp.ofLp p).1⟫_ℝ +
          ↑⟪(WithLp.ofLp z).2, (WithLp.ofLp p).2⟫_ℝ) * Complex.I =
        -(↑⟪(WithLp.ofLp z).1, (WithLp.ofLp p).1⟫_ℝ * Complex.I) +
          -(↑⟪(WithLp.ofLp z).2, (WithLp.ofLp p).2⟫_ℝ * Complex.I) := by ring
    rw [hexp, Complex.exp_add]
    simp only [smul_eq_mul, neg_mul]
    ring
  rw [hsplit, integral_withLp_prod_mul
    (fun x₁ : E₁ ↦ Complex.exp (-(⟪x₁, (WithLp.ofLp p).1⟫_ℝ : ℂ) * Complex.I) • f₁ x₁)
    (fun x₂ : E₂ ↦ Complex.exp (-(⟪x₂, (WithLp.ofLp p).2⟫_ℝ : ℂ) * Complex.I) • f₂ x₂)]
  have hrpow : ((2 * Real.pi) ^ (-((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) / 2)) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E₁ : ℝ) / 2)) *
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E₂ : ℝ) / 2)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring
  rw [hrpow, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast; ring

end ProductSpace

section EuclideanSplit

/-- First `m` coordinates of `x : EuclideanSpace ℝ (Fin (m + k))` as a vector in
`EuclideanSpace ℝ (Fin m)` via `Fin.castAdd`. -/
@[expose]
def euclideanSplitFirst {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd k i)

/-- Definitional unfolding of `euclideanSplitFirst`. -/
theorem euclideanSplitFirst_def {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitFirst x = WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd k i) := rfl

/-- Coordinate evaluation of `euclideanSplitFirst`. -/
@[simp, grind =]
theorem euclideanSplitFirst_apply {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) (i : Fin m) :
    euclideanSplitFirst x i = x (Fin.castAdd k i) := rfl

/-- `euclideanSplitFirst` commutes with negation. -/
@[simp]
theorem euclideanSplitFirst_neg {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitFirst (-x) = -euclideanSplitFirst x := by ext i; simp

/-- Last `k` coordinates of `x : EuclideanSpace ℝ (Fin (m + k))` as a vector in
`EuclideanSpace ℝ (Fin k)` via `Fin.natAdd`. -/
@[expose]
def euclideanSplitSecond {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j : Fin k ↦ x (Fin.natAdd m j)

/-- Definitional unfolding of `euclideanSplitSecond`. -/
theorem euclideanSplitSecond_def {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitSecond x = WithLp.toLp 2 fun j : Fin k ↦ x (Fin.natAdd m j) := rfl

/-- Coordinate evaluation of `euclideanSplitSecond`. -/
@[simp, grind =]
theorem euclideanSplitSecond_apply {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) (j : Fin k) :
    euclideanSplitSecond x j = x (Fin.natAdd m j) := rfl

/-- `euclideanSplitSecond` commutes with negation. -/
@[simp]
theorem euclideanSplitSecond_neg {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitSecond (-x) = -euclideanSplitSecond x := by ext j; simp

/-- Coordinate-split tensor product `(f₁ ⊗ f₂)(x) = f₁(x₁) * f₂(x₂)` on
`EuclideanSpace ℝ (Fin (m + k))`. -/
@[expose]
def euclideanSplitMul {𝕜 : Type*} [Mul 𝕜] {m k : ℕ} (f₁ : EuclideanSpace ℝ (Fin m) → 𝕜)
    (f₂ : EuclideanSpace ℝ (Fin k) → 𝕜) (x : EuclideanSpace ℝ (Fin (m + k))) : 𝕜 :=
  f₁ (euclideanSplitFirst x) * f₂ (euclideanSplitSecond x)

/-- Definitional unfolding of `euclideanSplitMul`. -/
theorem euclideanSplitMul_def {𝕜 : Type*} [Mul 𝕜] {m k : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin m) → 𝕜) (f₂ : EuclideanSpace ℝ (Fin k) → 𝕜)
    (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitMul f₁ f₂ x = f₁ (euclideanSplitFirst x) * f₂ (euclideanSplitSecond x) := rfl

/-- Pointwise evaluation of `euclideanSplitMul`. -/
@[simp, grind =]
theorem euclideanSplitMul_apply {𝕜 : Type*} [Mul 𝕜] {m k : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin m) → 𝕜) (f₂ : EuclideanSpace ℝ (Fin k) → 𝕜)
    (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitMul f₁ f₂ x = f₁ (euclideanSplitFirst x) * f₂ (euclideanSplitSecond x) := rfl

/-- Coercing a real split product `euclideanSplitMul g₁ g₂` to `ℂ` agrees with the complex split
product of the coerced factors. -/
theorem ofReal_euclideanSplitMul {m k : ℕ} (g₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (g₂ : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin (m + k))) :
    ((euclideanSplitMul g₁ g₂ x : ℝ) : ℂ) =
      euclideanSplitMul (fun x₁ ↦ (g₁ x₁ : ℂ)) (fun x₂ ↦ (g₂ x₂ : ℂ)) x := by simp

/-- If `f₁` and `f₂` are even, then their split product `euclideanSplitMul f₁ f₂` is even. -/
theorem euclideanSplitMul_neg_of_even {𝕜 : Type*} [Mul 𝕜] {m k : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin m) → 𝕜} {f₂ : EuclideanSpace ℝ (Fin k) → 𝕜}
    (hf₁ : ∀ x₁, f₁ (-x₁) = f₁ x₁) (hf₂ : ∀ x₂, f₂ (-x₂) = f₂ x₂)
    (x : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitMul f₁ f₂ (-x) = euclideanSplitMul f₁ f₂ x := by simp [hf₁, hf₂]

/-- Canonical real linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (m + k))` into
`WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))` via `Fin.castAdd` and
`Fin.natAdd`. -/
@[expose]
def euclideanFinSplitEquiv (m k : ℕ) :
    EuclideanSpace ℝ (Fin (m + k)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) where
  toFun x := WithLp.toLp 2 (euclideanSplitFirst x, euclideanSplitSecond x)
  invFun z := WithLp.toLp 2 (Fin.addCases (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  left_inv x := by
    ext idx
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := Fin.addCases (m := m) (n := k)
      (motive := fun idx ↦ (∃ i, idx = Fin.castAdd k i) ∨ (∃ j, idx = Fin.natAdd m j))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) idx
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [Fin.addCases_left, Fin.addCases_right]
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (euclideanSplitFirst x, euclideanSplitSecond x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
    rfl

/-- First factor of `euclideanFinSplitEquiv m k x`. -/
@[simp, grind =]
theorem fst_euclideanFinSplitEquiv {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    (euclideanFinSplitEquiv m k x).fst = euclideanSplitFirst x := rfl

/-- Second factor of `euclideanFinSplitEquiv m k x`. -/
@[simp, grind =]
theorem snd_euclideanFinSplitEquiv {m k : ℕ} (x : EuclideanSpace ℝ (Fin (m + k))) :
    (euclideanFinSplitEquiv m k x).snd = euclideanSplitSecond x := rfl

/-- **Product Integrability on `EuclideanSpace ℝ (Fin (m + k))`**: if `f₁` and `f₂` are integrable,
then `euclideanSplitMul f₁ f₂` is integrable. -/
theorem integrable_euclideanSplitMul {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin m) → 𝕜} {f₂ : EuclideanSpace ℝ (Fin k) → 𝕜}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (euclideanSplitMul f₁ f₂) volume := by
  let G : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → 𝕜 :=
    fun z ↦ f₁ (WithLp.ofLp z).1 • f₂ (WithLp.ofLp z).2
  have heq : euclideanSplitMul f₁ f₂ = fun x ↦ G (euclideanFinSplitEquiv m k x) := by
    ext x; dsimp only [G]; simp
  rw [heq]
  exact (integrable_comp_linearIsometryEquiv_iff (euclideanFinSplitEquiv m k) G).mpr
    (integrable_withLp_prod_smul hf₁ hf₂)

/-- Scalar-multiplication product integral identity on `EuclideanSpace ℝ (Fin (m + k))`. -/
theorem integral_euclideanSplitMul_smul {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {m k : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin m) → 𝕜) (f₂ : EuclideanSpace ℝ (Fin k) → F) :
    ∫ x : EuclideanSpace ℝ (Fin (m + k)),
        f₁ (euclideanSplitFirst x) • f₂ (euclideanSplitSecond x) =
      (∫ x₁ : EuclideanSpace ℝ (Fin m), f₁ x₁) •
        ∫ x₂ : EuclideanSpace ℝ (Fin k), f₂ x₂ := by
  let G : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → F :=
    fun z ↦ f₁ (WithLp.ofLp z).1 • f₂ (WithLp.ofLp z).2
  have heq : (fun x : EuclideanSpace ℝ (Fin (m + k)) ↦
        f₁ (euclideanSplitFirst x) • f₂ (euclideanSplitSecond x)) =
      fun x ↦ G (euclideanFinSplitEquiv m k x) := by ext x; dsimp only [G]; simp
  rw [heq]
  exact (integral_comp_linearIsometryEquiv (euclideanFinSplitEquiv m k) G).trans
    (integral_withLp_prod_smul f₁ f₂)

/-- **Product Integral Identity on `EuclideanSpace ℝ (Fin (m + k))`**: the integral of
`euclideanSplitMul f₁ f₂` equals the product of the integrals of `f₁` and `f₂`. -/
theorem integral_euclideanSplitMul {m k : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin m) → ℂ) (f₂ : EuclideanSpace ℝ (Fin k) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin (m + k)), euclideanSplitMul f₁ f₂ x =
      (∫ x₁ : EuclideanSpace ℝ (Fin m), f₁ x₁) *
        ∫ x₂ : EuclideanSpace ℝ (Fin k), f₂ x₂ :=
  integral_euclideanSplitMul_smul f₁ f₂

/-- Real-kernel specialization of `integral_euclideanSplitMul`. -/
theorem integral_euclideanSplitMul_real {m k : ℕ}
    (g₁ : EuclideanSpace ℝ (Fin m) → ℝ) (g₂ : EuclideanSpace ℝ (Fin k) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin (m + k)), euclideanSplitMul g₁ g₂ x =
      (∫ x₁ : EuclideanSpace ℝ (Fin m), g₁ x₁) *
        ∫ x₂ : EuclideanSpace ℝ (Fin k), g₂ x₂ :=
  integral_euclideanSplitMul_smul g₁ g₂

/-- **Product Angular Bochner–Fourier Factorization on `EuclideanSpace ℝ (Fin (m + k))`**:
`bochnerFourier (euclideanSplitMul f₁ f₂) p` factors into the product of `bochnerFourier f₁` on the
first `m` coordinates and `bochnerFourier f₂` on the last `k` coordinates. -/
theorem bochnerFourier_euclideanSplitMul {m k : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin m) → ℂ) (f₂ : EuclideanSpace ℝ (Fin k) → ℂ)
    (p : EuclideanSpace ℝ (Fin (m + k))) :
    bochnerFourier (euclideanSplitMul f₁ f₂) p =
      bochnerFourier f₁ (euclideanSplitFirst p) *
        bochnerFourier f₂ (euclideanSplitSecond p) := by
  let G : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) → ℂ :=
    fun z ↦ f₁ (WithLp.ofLp z).1 * f₂ (WithLp.ofLp z).2
  have heq : euclideanSplitMul f₁ f₂ = fun x ↦ G (euclideanFinSplitEquiv m k x) := by
    ext x; dsimp only [G]; simp
  rw [heq]
  exact (bochnerFourier_comp_linearIsometryEquiv (euclideanFinSplitEquiv m k) G p).trans <| by
    dsimp only [G]; rw [bochnerFourier_withLp_prod_mul]; simp

/-- Real-kernel specialization of `bochnerFourier_euclideanSplitMul`. -/
theorem bochnerFourier_ofReal_euclideanSplitMul {m k : ℕ}
    (g₁ : EuclideanSpace ℝ (Fin m) → ℝ) (g₂ : EuclideanSpace ℝ (Fin k) → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + k))) :
    bochnerFourier (fun x ↦ ((euclideanSplitMul g₁ g₂ x : ℝ) : ℂ)) p =
      bochnerFourier (fun x₁ ↦ (g₁ x₁ : ℂ)) (euclideanSplitFirst p) *
        bochnerFourier (fun x₂ ↦ (g₂ x₂ : ℂ)) (euclideanSplitSecond p) := by
  rw [funext (ofReal_euclideanSplitMul g₁ g₂)]
  exact bochnerFourier_euclideanSplitMul _ _ p

end EuclideanSplit

/-! ### Concrete 1D Euclidean Benchmarks (Positive Even vs. Negative Odd Kernels) -/

section Benchmarks

/-- Canonical real linear isometric equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` given by
evaluation at coordinate `0`. -/
@[expose]
def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]

/-- Evaluation of `euclideanFinOneEquiv` at `x`. -/
@[simp, grind =]
theorem euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = x 0 := rfl

/-- Coordinate evaluation of `euclideanFinOneEquiv.symm`. -/
@[simp, grind =]
theorem euclideanFinOneEquiv_symm_apply (t : ℝ) (i : Fin 1) :
    euclideanFinOneEquiv.symm t i = t := rfl

/-- Even box-indicator benchmark kernel `1_{[-1, 1]}(x₀)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def finOneEvenIndicator (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x 0)

/-- Definitional unfolding of `finOneEvenIndicator`. -/
theorem finOneEvenIndicator_def (x : EuclideanSpace ℝ (Fin 1)) :
    finOneEvenIndicator x = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x 0) := rfl

/-- `finOneEvenIndicator` is integrable on `EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_finOneEvenIndicator : Integrable finOneEvenIndicator volume := by
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  exact (integrable_comp_linearIsometryEquiv_iff euclideanFinOneEquiv g).mpr hg

/-- `finOneEvenIndicator` is an even function on `EuclideanSpace ℝ (Fin 1)`. -/
theorem finOneEvenIndicator_even (x : EuclideanSpace ℝ (Fin 1)) :
    finOneEvenIndicator (-x) = finOneEvenIndicator x := by
  simp only [finOneEvenIndicator, PiLp.neg_apply, indicator]
  have hmem : -(x 0) ∈ Set.Icc (-1 : ℝ) 1 ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp [hmem]

/-- Positive benchmark: `finOneEvenIndicator` has everywhere real `bochnerFourier` and yields a
nonzero self-adjoint convolution operator on `L²(EuclideanSpace ℝ (Fin 1); ℂ)`. -/
theorem isSelfAdjoint_realConvolutionCLM_finOneEvenIndicator :
    realConvolutionCLM finOneEvenIndicator integrable_finOneEvenIndicator ≠ 0 ∧
      IsSelfAdjoint (realConvolutionCLM finOneEvenIndicator integrable_finOneEvenIndicator) ∧
      ∀ p : EuclideanSpace ℝ (Fin 1),
        (bochnerFourier (fun x ↦ (finOneEvenIndicator x : ℂ)) p).im = 0 := by
  refine ⟨?_,
    isSelfAdjoint_realConvolutionCLM finOneEvenIndicator integrable_finOneEvenIndicator
      finOneEvenIndicator_even,
    im_bochnerFourier_ofReal_eq_zero_of_even finOneEvenIndicator_even⟩
  rw [realConvolutionCLM_def, ne_eq, l1ConvolutionCLM_eq_zero_iff]
  intro hall
  have hf0 := hall 0
  rw [Real.fourier_eq'] at hf0
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_smul] at hf0
  let gℂ : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (finOneEvenIndicator x : ℂ)) =
      fun x ↦ gℂ (euclideanFinOneEquiv x) := by
    ext x; dsimp only [gℂ, finOneEvenIndicator]
    by_cases hx : x 0 ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
  rw [heq, integral_comp_linearIsometryEquiv euclideanFinOneEquiv gℂ] at hf0
  dsimp only [gℂ] at hf0
  rw [integral_indicator measurableSet_Icc, setIntegral_const] at hf0
  norm_num [Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hf0

/-- Odd step benchmark kernel `1_{(0, 1)}(x₀) - 1_{(-1, 0)}(x₀)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def finOneOddStep (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x 0) -
    (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) (x 0)

/-- Definitional unfolding of `finOneOddStep`. -/
theorem finOneOddStep_def (x : EuclideanSpace ℝ (Fin 1)) :
    finOneOddStep x = (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x 0) -
      (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) (x 0) := rfl

/-- `finOneOddStep` is integrable on `EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_finOneOddStep : Integrable finOneOddStep volume := by
  let g : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) -
    (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ))
  have hg : Integrable g volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const measure_Ioo_lt_top.ne)).sub
      ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne))
  exact (integrable_comp_linearIsometryEquiv_iff euclideanFinOneEquiv g).mpr hg

/-- `finOneOddStep` is an odd function on `EuclideanSpace ℝ (Fin 1)`. -/
theorem finOneOddStep_odd (x : EuclideanSpace ℝ (Fin 1)) :
    finOneOddStep (-x) = -finOneOddStep x := by
  let t : ℝ := x 0
  change (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (-t) -
      (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) (-t) =
    -((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t -
      (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) t)
  have h1 : -t ∈ Set.Ioo (0 : ℝ) 1 ↔ t ∈ Set.Ioo (-1 : ℝ) 0 := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have h2 : -t ∈ Set.Ioo (-1 : ℝ) 0 ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  simp only [indicator, h1, h2]; ring

/-- Sharpness benchmark (1): the odd real integrable kernel `finOneOddStep` has a strictly negative
(hence nonzero) imaginary part of `bochnerFourier` at frequency `π`. -/
theorem im_bochnerFourier_finOneOddStep_ne_zero :
    (bochnerFourier (fun x ↦ (finOneOddStep x : ℂ))
      (euclideanFinOneEquiv.symm Real.pi)).im ≠ 0 := by
  let ψℝ : ℝ → ℝ := fun t ↦
    (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t -
      (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) t
  let ψℂ : ℝ → ℂ := fun t ↦ (ψℝ t : ℂ)
  have hbf := bochnerFourier_comp_linearIsometryEquiv euclideanFinOneEquiv ψℂ
    (euclideanFinOneEquiv.symm Real.pi)
  change (bochnerFourier (fun x ↦ ψℂ (euclideanFinOneEquiv x))
    (euclideanFinOneEquiv.symm Real.pi)).im ≠ 0
  rw [hbf, LinearIsometryEquiv.apply_symm_apply, bochnerFourier_def, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Module.finrank_self ℝ]
  refine mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' ?_
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm ?_]
  · have him_eq : (fun t : ℝ ↦ Complex.imCLM
          (Complex.exp (-(⟪t, Real.pi⟫_ℝ : ℂ) * Complex.I) • ψℂ t)) =
        fun t : ℝ ↦ -Real.sin (t * Real.pi) * ψℝ t := by
      ext t
      have hinner : ⟪t, Real.pi⟫_ℝ = t * Real.pi := by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      dsimp only [ψℂ]
      rw [Complex.imCLM_apply, hinner, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      have hexp : (-(↑(t * Real.pi) : ℂ) * Complex.I) =
          ((-(t * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
        Complex.mul_I_im, Complex.sin_ofReal_re, Real.sin_neg]
      ring
    have hind_mul : ∀ (s : Set ℝ) (f : ℝ → ℝ),
        (fun t : ℝ ↦ f t * s.indicator (fun _ ↦ (1 : ℝ)) t) = s.indicator f := fun s f ↦ by
      ext t; by_cases ht : t ∈ s <;> simp [ht]
    have hsub (a b : ℝ) : Integrable (fun t : ℝ ↦ -Real.sin (t * Real.pi) *
        (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t) volume := by
      rw [hind_mul, integrable_indicator_iff measurableSet_Ioo]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    have hrew : (fun t : ℝ ↦ -Real.sin (t * Real.pi) * ψℝ t) =
        fun t ↦ (-Real.sin (t * Real.pi) *
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t) -
          (-Real.sin (t * Real.pi) *
            (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) t) := by ext t; dsimp only [ψℝ]; ring
    rw [him_eq, hrew, integral_sub (hsub 0 1) (hsub (-1) 0), hind_mul,
      integral_indicator measurableSet_Ioo, integral_neg]
    have hi2 : (∫ t : ℝ, -Real.sin (t * Real.pi) *
          (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (t * Real.pi) := by
      rw [← integral_neg_eq_self]
      have hind2 : (fun t : ℝ ↦ -Real.sin ((-t) * Real.pi) *
            (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) (-t)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ Real.sin (t * Real.pi)) := by
        ext t
        have hmem : -t ∈ Set.Ioo (-1 : ℝ) 0 ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
          simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · simp [ht, hmem.mpr ht, neg_mul, Real.sin_neg]
        · simp [ht, mt hmem.mp ht]
      rw [hind2, integral_indicator measurableSet_Ioo]
    have hpos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (t * Real.pi) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun t ht ↦ ?_)
        ⟨1 / 2, by norm_num, ?_⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp
        · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 Real.pi_pos)
            (mul_lt_of_lt_one_left Real.pi_pos hlt)).le
      · rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    rw [hi2]; linarith
  · have hψ_int : Integrable ψℂ volume :=
      (integrable_comp_linearIsometryEquiv_iff euclideanFinOneEquiv ψℂ).mp
        (integrable_finOneOddStep.ofReal : Integrable (fun x ↦ (finOneOddStep x : ℂ)) volume)
    refine hψ_int.mono ?_ (.of_forall fun t ↦ ?_)
    · exact ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(⟪t, Real.pi⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.smul
        hψ_int.aestronglyMeasurable
    · rw [norm_smul, show -(⟪t, Real.pi⟫_ℝ : ℂ) * Complex.I =
        ((-⟪t, Real.pi⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Sharpness benchmark (2): without evenness, a real integrable kernel need not define a
self-adjoint convolution operator on $L^2$; specifically, `realConvolutionCLM finOneOddStep` is
not self-adjoint. -/
theorem not_isSelfAdjoint_realConvolutionCLM_finOneOddStep :
    ¬ IsSelfAdjoint (realConvolutionCLM finOneOddStep integrable_finOneOddStep) := by
  rw [isSelfAdjoint_realConvolutionCLM_iff]
  exact fun hall ↦ im_bochnerFourier_finOneOddStep_ne_zero (hall _)

end Benchmarks

end PaperLib.MeasureTheory
