module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Convolution Multipliers and Resonant-Sphere Fourier Quotients

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$, the
unitary angular-frequency Bochner–Fourier transform is given by
$$(\mathcal{F}_B f)(p) = (2\pi)^{-d/2} \int_E e^{-i\langle x, p\rangle} f(x)\,\mathrm{d}x.$$
When solving logarithmic-Laplacian and resonant-Helmholtz integral equations on $L^2(E; \mathbb{R})$
by convolution with an integrable real kernel $G \in L^1(E; \mathbb{R})$ carrying finite first
spatial moment $x \mapsto G(x)\,x \in L^1(E; E)$, the Fourier multiplier stability on $L^2(E)$ is
governed by the essential supremum norm of the resonant-sphere logarithmic quotient
$$Q_a(G)(p) = \frac{(\mathcal{F}_B G)(p)}{\log(\|p\| / e^a)}, \qquad a \in \mathbb{R}.$$

This module develops the reusable angular-frequency Fourier regularity, real $L^1 * L^2 \to L^2$
Plancherel convolution theory, sharp resonant-sphere $L^\infty$ finiteness and sequential $L^1$
stability criterion for $Q_a(G)$, and explicit difference-of-Gaussians Mexican-hat kernels whose
angular Fourier zero locus is the exact sphere $\{p \in E : \|p\| = e^a\}$.

## Main declarations

* `PaperLib.MeasureTheory.norm_bochnerFourier_le`,
  `PaperLib.MeasureTheory.continuous_bochnerFourier`,
  `PaperLib.MeasureTheory.eLpNorm_bochnerFourier_top_le`,
  `PaperLib.MeasureTheory.bochnerFourier_ofReal_neg`,
  `PaperLib.MeasureTheory.norm_bochnerFourier_sub_le`,
  `PaperLib.MeasureTheory.norm_bochnerFourier_ofReal_sub_le`:
  pointwise and $L^\infty$ Hausdorff–Young bounds, continuity, conjugate-reflection symmetry for
  real kernels, and first-moment global Lipschitz estimates for `MeasureTheory.bochnerFourier`.
* `PaperLib.MeasureTheory.realConvL2CLM`, `PaperLib.MeasureTheory.coeFn_realConvL2CLM`,
  `PaperLib.MeasureTheory.norm_realConvL2CLM_apply_le`,
  `PaperLib.MeasureTheory.norm_realConvL2CLM_le`,
  `PaperLib.MeasureTheory.coeFn_bochnerPlancherelEquiv_realConvL2CLM`: bounded real
  $L^1 * L^2 \to L^2$ convolution operator and its angular-frequency Plancherel multiplier
  representation with exact $(2\pi)^{d/2}$ normalization.
* `PaperLib.MeasureTheory.logSphereQuotient`,
  `PaperLib.MeasureTheory.volume_zero_union_sphere_eq_zero`,
  `PaperLib.MeasureTheory.eLpNorm_logSphereQuotient_congr_off_singular`,
  `PaperLib.MeasureTheory.eLpNorm_logSphereQuotient_lt_top_iff`:
  resonant-sphere logarithmic quotient $Q_a(G)$, nullity of the singular locus
  $\{0\} \cup S(0, e^a)$, and the necessary and sufficient vanishing criterion on $S(0, e^a)$ for
  $Q_a(G) \in L^\infty(E)$.
* `PaperLib.MeasureTheory.integrable_of_tendsto_eLpNorm_one`,
  `PaperLib.MeasureTheory.bochnerFourier_eq_zero_of_tendsto_sphere`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_logSphereQuotient_sub`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_logSphereQuotient`,
  `PaperLib.MeasureTheory.tendsto_toReal_eLpNorm_logSphereQuotient`: $L^1$ limit integrability and
  sequential $L^\infty$ convergence of $Q_a(G_m)$ to $Q_a(G)$ under $L^1$ convergence of kernels
  and first moments.
* `PaperLib.MeasureTheory.bochnerFourier_stdGaussian_innerProductSpace`,
  `PaperLib.MeasureTheory.memLp_gaussian_innerProductSpace`,
  `PaperLib.MeasureTheory.memLp_two_gaussian_innerProductSpace`,
  `PaperLib.MeasureTheory.integrable_gaussian_innerProductSpace`,
  `PaperLib.MeasureTheory.mexicanHatKernel`,
  `PaperLib.MeasureTheory.integrable_mexicanHatKernel`,
  `PaperLib.MeasureTheory.integrable_smul_id_mexicanHatKernel`,
  `PaperLib.MeasureTheory.bochnerFourier_mexicanHatKernel`,
  `PaperLib.MeasureTheory.bochnerFourier_mexicanHatKernel_eq_zero_iff`,
  `PaperLib.MeasureTheory.eLpNorm_logSphereQuotient_mexicanHatKernel_lt_top`,
  `PaperLib.MeasureTheory.eLpNorm_logSphereQuotient_mexicanHatKernel_eq_top_of_ne`:
  multidimensional standard Gaussian fixed point and explicit Mexican-hat difference-of-Gaussians
  kernel witnessing both finiteness at the resonant parameter and blow-up off resonance.

## References

* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions*, De Gruyter, 2012,
  DOI `10.1515/9783110269338`.
* H. Chen and T. Weth, *The Dirichlet problem for the logarithmic Laplacian*, Comm. Partial
  Differential Equations, 2019, DOI `10.1080/03605302.2019.1611851`.
* S. Jarohs, A. Saldaña, and T. Weth, *A new look at the fractional Poisson problem via the
  logarithmic Laplacian*, J. Funct. Anal., 2020, DOI `10.1016/j.jfa.2020.108732`.
* A. A. Laptev and T. Weth, *Spectral properties of the logarithmic Laplacian*, Anal. Math. Phys.,
  2021, DOI `10.1007/s13324-021-00527-y`.
* Vitali Vougalter, Vitaly Volpert, *Solvability of some integro-differential equations with the
  logarithmic Laplacian*, arXiv:2406.16126 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Complex ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Convolution SchwartzMap Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Angular-frequency `bochnerFourier` regularity and first-moment Lipschitz bounds -/

section BochnerFourierRegularity

private lemma norm_cexp_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x p q : E) :
    ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) -
        Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I)‖ ≤
      ‖x‖ * ‖p - q‖ := by
  have hfac : Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) -
        Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I) =
      (Complex.exp (Complex.I * ((-⟪x, p - q⟫_ℝ : ℝ) : ℂ)) - 1) *
        Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right]
    push_cast
    ring
  have hexp_q : ‖Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    simpa [ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-⟪x, q⟫_ℝ)
  rw [hfac, norm_mul, hexp_q, mul_one]
  calc ‖Complex.exp (Complex.I * ((-⟪x, p - q⟫_ℝ : ℝ) : ℂ)) - 1‖
      ≤ ‖(-⟪x, p - q⟫_ℝ : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = ‖⟪x, p - q⟫_ℝ‖ := norm_neg _
    _ ≤ ‖x‖ * ‖p - q‖ := norm_inner_le_norm x (p - q)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise $L^1 \to L^\infty$ bound for the angular-frequency Bochner–Fourier integral:
`‖bochnerFourier f p‖ ≤ (2π)^{-d/2} * ∫ x, ‖f x‖`. -/
theorem norm_bochnerFourier_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : E → H) (p : E) :
    ‖bochnerFourier f p‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖f x‖ := by
  rw [bochnerFourier_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    simpa [ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-⟪x, p⟫_ℝ)
  rw [norm_smul, hexp, one_mul]

/-- The angular-frequency Bochner–Fourier transform of an integrable function is continuous. -/
theorem continuous_bochnerFourier {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H} (hf : Integrable f volume) :
    Continuous (bochnerFourier f) := by
  have heq : bochnerFourier f = fun p : E ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 f ((2 * Real.pi)⁻¹ • p)) :=
    funext (bochnerFourier_eq_smul_fourier f)
  rw [heq]
  exact (hf.continuous_fourier.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul _

/-- Essential-supremum Hausdorff–Young bound for `bochnerFourier` on `L¹(E; H)`. -/
theorem eLpNorm_bochnerFourier_top_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H} (hf : Integrable f volume) :
    eLpNorm (bochnerFourier f) ⊤ volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖f x‖) := by
  rw [eLpNorm_exponent_top (continuous_bochnerFourier hf).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall (norm_bochnerFourier_le f))

/-- Scalar homogeneity of `bochnerFourier` over `ℂ`. -/
theorem bochnerFourier_const_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : ℂ) (f : E → H) (p : E) :
    bochnerFourier (c • f) p = c • bochnerFourier f p := by
  rw [bochnerFourier_eq_smul_fourier, Real.fourier_const_smul, Pi.smul_apply,
    bochnerFourier_eq_smul_fourier, smul_comm]

/-- Negation commutes with `bochnerFourier`. -/
theorem bochnerFourier_neg_fun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : E → H) (p : E) :
    bochnerFourier (-f) p = -bochnerFourier f p := by
  simpa only [neg_one_smul] using bochnerFourier_const_smul (-1 : ℂ) f p

/-- Additivity of `bochnerFourier` on integrable functions. -/
theorem Integrable.bochnerFourier_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f g : E → H} (hf : Integrable f volume) (hg : Integrable g volume) (p : E) :
    bochnerFourier (f + g) p = bochnerFourier f p + bochnerFourier g p := by
  rw [bochnerFourier_eq_smul_fourier, hf.fourier_add hg, Pi.add_apply, smul_add,
    ← bochnerFourier_eq_smul_fourier, ← bochnerFourier_eq_smul_fourier]

/-- Subtraction law for `bochnerFourier` on integrable functions. -/
theorem Integrable.bochnerFourier_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f g : E → H} (hf : Integrable f volume) (hg : Integrable g volume) (p : E) :
    bochnerFourier (f - g) p = bochnerFourier f p - bochnerFourier g p := by
  rw [sub_eq_add_neg, Integrable.bochnerFourier_add hf hg.neg, bochnerFourier_neg_fun,
    ← sub_eq_add_neg]

/-- Conjugate-reflection symmetry of `bochnerFourier` for real-valued kernels:
evaluating at `-p` conjugates the complex Fourier value at `p`. -/
theorem bochnerFourier_ofReal_neg (G : E → ℝ) (p : E) :
    bochnerFourier (fun x : E ↦ (G x : ℂ)) (-p) =
      star (bochnerFourier (fun x : E ↦ (G x : ℂ)) p) := by
  rw [bochnerFourier_def, bochnerFourier_def]
  simp only [Complex.real_smul, smul_eq_mul, RCLike.star_def, map_mul, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2
  simp [inner_neg_right]

private lemma integrable_cexp_inner_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H} (hf : Integrable f volume) (p : E) :
    Integrable (fun x : E ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • f x) volume := by
  have hcont : Continuous (fun x : E ↦ Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)) := by
    fun_prop
  refine hf.norm.mono' (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    simpa [ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-⟪x, p⟫_ℝ)
  rw [norm_smul, hexp, one_mul]

/-- **First-moment global Lipschitz bound for `bochnerFourier`**: if both `f` and
`x ↦ ‖x‖ * ‖f x‖` are integrable, then `bochnerFourier f` is globally Lipschitz with constant
`(2π)^{-d/2} * ∫ x, ‖x‖ * ‖f x‖`. -/
theorem norm_bochnerFourier_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → H} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E ↦ ‖x‖ * ‖f x‖) volume) (p q : E) :
    ‖bochnerFourier f p - bochnerFourier f q‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖p - q‖ *
        ∫ x : E, ‖x‖ * ‖f x‖ := by
  have hp_int := integrable_cexp_inner_smul hf p
  have hq_int := integrable_cexp_inner_smul hf q
  rw [bochnerFourier_def, bochnerFourier_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← integral_sub hp_int hq_int, mul_assoc]
  gcongr
  calc ‖∫ x : E, (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • f x -
          Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I) • f x)‖
      ≤ ∫ x : E, ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • f x -
          Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I) • f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, ‖p - q‖ * (‖x‖ * ‖f x‖) := by
        refine integral_mono (hp_int.sub hq_int).norm (hxf.const_mul ‖p - q‖) fun x ↦ ?_
        dsimp only
        rw [← sub_smul, norm_smul]
        calc ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) -
              Complex.exp (-(⟪x, q⟫_ℝ : ℂ) * Complex.I)‖ * ‖f x‖
            ≤ (‖x‖ * ‖p - q‖) * ‖f x‖ :=
              mul_le_mul_of_nonneg_right (norm_cexp_inner_sub_le x p q) (norm_nonneg _)
          _ = ‖p - q‖ * (‖x‖ * ‖f x‖) := by ring
    _ = ‖p - q‖ * ∫ x : E, ‖x‖ * ‖f x‖ := integral_const_mul _ _

/-- Real-kernel vector-moment specialization of `norm_bochnerFourier_sub_le` in terms of the
spatial moment `x ↦ G x • x`. -/
theorem norm_bochnerFourier_ofReal_sub_le {G : E → ℝ} (hG : Integrable G volume)
    (hxG : Integrable (fun x : E ↦ G x • x) volume) (p q : E) :
    ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p -
        bochnerFourier (fun x : E ↦ (G x : ℂ)) q‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖p - q‖ *
        ∫ x : E, ‖G x • x‖ := by
  have hf : Integrable (fun x : E ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
  have hnorm_eq : (fun x : E ↦ ‖x‖ * ‖(G x : ℂ)‖) = fun x : E ↦ ‖G x • x‖ := by
    ext x
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hxf : Integrable (fun x : E ↦ ‖x‖ * ‖(G x : ℂ)‖) volume := by
    rw [hnorm_eq]
    exact hxG.norm
  simpa only [hnorm_eq] using norm_bochnerFourier_sub_le hf hxf p q

end BochnerFourierRegularity

/-! ### 2. Real $L^1 * L^2 \to L^2$ convolution and angular Plancherel multiplier theorem -/

section RealConvolutionPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_realConv_two_le (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)) 2 volume ≤
      eLpNorm G 1 volume * eLpNorm φ 2 volume := by
  calc eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)) 2 volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm G 1 volume * eLpNorm φ 2 volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hG.aestronglyMeasurable
          (Lp.aestronglyMeasurable φ) (by norm_num)
    _ = eLpNorm G 1 volume * eLpNorm φ 2 volume := by
        rw [ContinuousLinearMap.opENorm_mul, one_mul]

private lemma memLp_two_realConv (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    MemLp (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  refine (eLpNorm_realConv_two_le G hG φ).trans_lt ?_
  exact ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top (Lp.eLpNorm_lt_top φ)

private lemma ae_integrable_realConv_integrand (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    ∀ᵐ x : E ∂volume, Integrable (fun t : E ↦ G t * φ (x - t)) volume := by
  let f_e : E → ℝ≥0∞ := fun t ↦ ‖G t‖ₑ
  let g_e : E → ℝ≥0∞ := fun t ↦ ‖(φ : E → ℝ) t‖ₑ
  have hf_ae : AEMeasurable f_e volume := hG.aestronglyMeasurable.eNorm
  have hg_ae : AEMeasurable g_e volume := (Lp.aestronglyMeasurable φ).eNorm
  have hlconv_lt : eLpNorm (f_e ⋆ₗ[volume] g_e) 2 volume < ⊤ := by
    have hle := eLpNorm_lconvolution_le (μ := (volume : Measure E))
      (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num) hf_ae hg_ae
    rw [eLpNorm_eNorm G hG.aestronglyMeasurable,
      eLpNorm_eNorm (φ : E → ℝ) (Lp.aestronglyMeasurable φ)] at hle
    exact hle.trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top (Lp.eLpNorm_lt_top φ))
  have hmeas_lconv : AEMeasurable (f_e ⋆ₗ[volume] g_e) volume :=
    aemeasurable_lconvolution hf_ae hg_ae
  have hlint_lt : ∫⁻ x : E, ((f_e ⋆ₗ[volume] g_e) x) ^ (2 : ℝ) ∂volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hmeas_lconv.aestronglyMeasurable] at hlconv_lt
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self] at hlconv_lt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlconv_lt
    exact lt_irrefl ⊤ hlconv_lt
  have hae_fin : ∀ᵐ x : E ∂volume, ((f_e ⋆ₗ[volume] g_e) x) ^ (2 : ℝ) < ⊤ :=
    ae_lt_top' (hmeas_lconv.pow_const 2) hlint_lt.ne
  filter_upwards [hae_fin] with x hx
  have hx_lt : (f_e ⋆ₗ[volume] g_e) x < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hx.ne
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
  have hmeas_x : AEStronglyMeasurable (fun t : E ↦ G t * φ (x - t)) volume :=
    hG.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable φ).comp_measurePreserving (volume.measurePreserving_sub_left x))
  refine ⟨hmeas_x, ?_⟩
  rw [HasFiniteIntegral]
  rw [lconvolution_def] at hx_lt
  refine (lintegral_congr fun t ↦ ?_).trans_lt hx_lt
  dsimp only [f_e, g_e]
  rw [eNorm_mul, neg_add_eq_sub]

private def realConvL2LinearMap (G : E → ℝ) (hG : Integrable G volume) :
    Lp ℝ 2 (volume : Measure E) →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun φ := (memLp_two_realConv G hG φ).toLp
    (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ))
  map_add' φ ψ := by
    apply Lp.ext_iff.mpr
    have h1 := (memLp_two_realConv G hG (φ + ψ)).coeFn_toLp
    have h2 := Lp.coeFn_add
      ((memLp_two_realConv G hG φ).toLp (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)))
      ((memLp_two_realConv G hG ψ).toLp (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (ψ : E → ℝ)))
    have h3 := (memLp_two_realConv G hG φ).coeFn_toLp
    have h4 := (memLp_two_realConv G hG ψ).coeFn_toLp
    have hφ_int := ae_integrable_realConv_integrand G hG φ
    have hψ_int := ae_integrable_realConv_integrand G hG ψ
    have hadd := Lp.coeFn_add φ ψ
    filter_upwards [h1, h2, h3, h4, hφ_int, hψ_int] with x hx1 hx2 hx3 hx4 hxφ hxψ
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have hcongr : (fun t : E ↦ G t * (φ + ψ : Lp ℝ 2 volume) (x - t)) =ᵐ[volume]
        fun t : E ↦ G t * φ (x - t) + G t * ψ (x - t) := by
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hadd]
        with t ht
      change (φ + ψ : Lp ℝ 2 volume) (x - t) = φ (x - t) + ψ (x - t) at ht
      rw [ht, mul_add]
    rw [integral_congr_ae hcongr, integral_add hxφ hxψ]
  map_smul' c φ := by
    apply Lp.ext_iff.mpr
    have h1 := (memLp_two_realConv G hG (c • φ)).coeFn_toLp
    have h2 := Lp.coeFn_smul c
      ((memLp_two_realConv G hG φ).toLp (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)))
    have h3 := (memLp_two_realConv G hG φ).coeFn_toLp
    have hsmul := Lp.coeFn_smul c φ
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have hcongr : (fun t : E ↦ G t * (c • φ : Lp ℝ 2 volume) (x - t)) =ᵐ[volume]
        fun t : E ↦ c * (G t * φ (x - t)) := by
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hsmul]
        with t ht
      change (c • φ : Lp ℝ 2 volume) (x - t) = c * φ (x - t) at ht
      rw [ht]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul]

private lemma norm_realConvL2LinearMap_le (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    ‖realConvL2LinearMap G hG φ‖ ≤ (∫ x : E, |G x|) * ‖φ‖ := by
  dsimp only [realConvL2LinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (memLp_two_realConv G hG φ).coeFn_toLp]
  have hle := eLpNorm_realConv_two_le G hG φ
  have htop : eLpNorm G 1 volume * eLpNorm φ 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hG).eLpNorm_ne_top (Lp.eLpNorm_ne_top φ)
  have hreal := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul] at hreal
  have hG1 : (eLpNorm G 1 volume).toReal = ∫ x : E, |G x| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hG,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  rwa [hG1] at hreal

/-- Bounded real $L^1 * L^2 \to L^2$ convolution operator `φ ↦ G * φ` on `L²(E; ℝ)` constructed
via Young's inequality `MeasureTheory.eLpNorm_convolution_le`. -/
def realConvL2CLM (G : E → ℝ) (hG : Integrable G volume) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (realConvL2LinearMap G hG).mkContinuous (∫ x : E, |G x|) (norm_realConvL2LinearMap_le G hG)

/-- Almost-everywhere integral formula for `realConvL2CLM`:
`(realConvL2CLM G hG φ) x = ∫ y, G (x - y) * φ y` for almost every `x : E`. -/
theorem coeFn_realConvL2CLM (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    realConvL2CLM G hG φ =ᵐ[volume] fun x : E ↦ ∫ y : E, G (x - y) * φ y := by
  filter_upwards [(memLp_two_realConv G hG φ).coeFn_toLp] with x hx
  change ((memLp_two_realConv G hG φ).toLp
    (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : E → ℝ)) : E → ℝ) x =
    ∫ y : E, G (x - y) * φ y
  rw [hx, MeasureTheory.convolution_eq_swap]
  rfl

/-- Convolution with the zero kernel is the zero continuous linear map on `L²(E; ℝ)`. -/
@[simp, grind =]
theorem realConvL2CLM_zero :
    realConvL2CLM (0 : E → ℝ) (integrable_zero E ℝ volume) = 0 := by
  ext1 φ
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_realConvL2CLM (0 : E → ℝ) (integrable_zero E ℝ volume) φ,
    Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx h0
  rw [zero_apply, hx, h0]
  simp

/-- Young $L^1 * L^2 \to L^2$ norm bound for `realConvL2CLM` applied to `φ`. -/
theorem norm_realConvL2CLM_apply_le (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    ‖realConvL2CLM G hG φ‖ ≤ (∫ x : E, |G x|) * ‖φ‖ :=
  norm_realConvL2LinearMap_le G hG φ

/-- Operator norm bound `‖realConvL2CLM G hG‖ ≤ ∫ x, |G x|`. -/
theorem norm_realConvL2CLM_le (G : E → ℝ) (hG : Integrable G volume) :
    ‖realConvL2CLM G hG‖ ≤ ∫ x : E, |G x| :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _

/-- Angular-frequency convolution identity on `L¹(E; ℂ)`:
`bochnerFourier (f₁ ⋆ f₂) p = (2π)^{d/2} * bochnerFourier f₁ p * bochnerFourier f₂ p`. -/
theorem bochnerFourier_mul_convolution_eq {f₁ f₂ : E → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (p : E) :
    bochnerFourier (f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f₂) p =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier f₁ p * bochnerFourier f₂ p := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [bochnerFourier_eq_smul_fourier, Real.fourier_mul_convolution_eq hf₁ hf₂,
    bochnerFourier_eq_smul_fourier f₁, bochnerFourier_eq_smul_fourier f₂]
  simp only [Complex.real_smul]
  have hcancel : ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) *
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi_pos]
    have hexp : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hcancel_c : (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hcancel
  calc (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 f₁ ((2 * Real.pi)⁻¹ • p) * 𝓕 f₂ ((2 * Real.pi)⁻¹ • p))
      = ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) *
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 f₁ ((2 * Real.pi)⁻¹ • p) * 𝓕 f₂ ((2 * Real.pi)⁻¹ • p)) := by
        rw [hcancel_c, one_mul]
    _ = (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 f₁ ((2 * Real.pi)⁻¹ • p)) *
        ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 f₂ ((2 * Real.pi)⁻¹ • p)) := by ring

/-- **Angular-Frequency Plancherel Convolution Theorem for Real Kernels**: under the unitary
Bochner–Plancherel transform `Lp.bochnerPlancherelEquiv E ℂ`, real $L^1 * L^2 \to L^2$ convolution
with `G ∈ L¹(E; ℝ)` becomes pointwise multiplication by `(2π)^{d/2} * bochnerFourier G`. -/
theorem coeFn_bochnerPlancherelEquiv_realConvL2CLM (G : E → ℝ) (hG : Integrable G volume)
    (φ : Lp ℝ 2 (volume : Measure E)) :
    Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) (realConvL2CLM G hG φ))
      =ᵐ[volume]
    fun p : E ↦
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier (fun x : E ↦ (G x : ℂ)) p *
        Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) φ) p := by
  let Gc : E → ℂ := fun x ↦ (G x : ℂ)
  have hGc : Integrable Gc volume := Complex.ofRealCLM.integrable_comp hG
  let m : E → ℂ := fun p ↦
    (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier Gc p
  have hm_cont : Continuous m := continuous_const.mul (continuous_bochnerFourier hGc)
  have hm_mem : MemLp m ⊤ volume := by
    rw [memLp_exponent_top hm_cont.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound
      (C := ‖(((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)‖ *
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖Gc x‖))
      (.of_forall fun p ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
    dsimp only [m]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_bochnerFourier_le Gc p) (norm_nonneg _)
  let mLp : Lp ℂ ⊤ (volume : Measure E) := hm_mem.toLp m
  let multCLM : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 mLp
  let lhsMap : Lp ℝ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) := fun u ↦
    Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) (realConvL2CLM G hG u))
  let rhsMap : Lp ℝ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) := fun u ↦
    multCLM (Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) u))
  have hlhs_cont : Continuous lhsMap :=
    (Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
      ((Complex.ofRealCLM.compLpL 2 volume).continuous.comp (realConvL2CLM G hG).continuous)
  have hrhs_cont : Continuous rhsMap :=
    multCLM.continuous.comp
      ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
        (Complex.ofRealCLM.compLpL 2 volume).continuous)
  have heq_Lp : lhsMap φ = rhsMap φ := by
    refine DenseRange.induction_on (p := fun u ↦ lhsMap u = rhsMap u)
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) φ (isClosed_eq hlhs_cont hrhs_cont) ?_
    intro ψ
    let ψc : E → ℂ := fun x ↦ (ψ x : ℂ)
    have hψ₁ : Integrable (ψ : E → ℝ) volume := ψ.integrable
    have hψc₁ : Integrable ψc volume := Complex.ofRealCLM.integrable_comp hψ₁
    have hψc₂ : MemLp ψc 2 volume :=
      (ψ.memLp 2 (by norm_num) volume).norm.mono'
        (Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [ψc])
    let Hc : E → ℂ := Gc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψc
    have hHc₁ : Integrable Hc volume :=
      hGc.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hψc₁
    have hHc_eq : ∀ x : E, Hc x = ((∫ y : E, G (x - y) * ψ y : ℝ) : ℂ) := by
      intro x
      dsimp only [Hc, Gc, ψc]
      rw [MeasureTheory.convolution_eq_swap]
      change (∫ y : E, (G (x - y) : ℂ) * (ψ y : ℂ)) =
        Complex.ofRealLI (∫ y : E, G (x - y) * ψ y)
      rw [← Complex.ofRealLI.integral_comp_comm]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      exact (Complex.ofReal_mul (G (x - y)) (ψ y)).symm
    have hHc₂ : MemLp Hc 2 volume := by
      have hmem := Lp.memLp ((Complex.ofRealCLM.compLpL 2 volume)
        (realConvL2CLM G hG (ψ.toLp 2 volume)))
      refine hmem.ae_eq ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (realConvL2CLM G hG (ψ.toLp 2 volume)),
        coeFn_realConvL2CLM G hG (ψ.toLp 2 volume)] with x hx1 hx2
      rw [hx1, Complex.ofRealCLM_apply, hx2, hHc_eq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) (by norm_num) volume] with y hy
      rw [hy]
    have hconv_toLp : (Complex.ofRealCLM.compLpL 2 volume)
        (realConvL2CLM G hG (ψ.toLp 2 volume)) = hHc₂.toLp Hc := by
      apply Lp.ext_iff.mpr
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (realConvL2CLM G hG (ψ.toLp 2 volume)),
        coeFn_realConvL2CLM G hG (ψ.toLp 2 volume), hHc₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Complex.ofRealCLM_apply, hx2, hx3, hHc_eq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp (p := 2) (by norm_num) volume] with y hy
      rw [hy]
    have hψ_toLp : (Complex.ofRealCLM.compLpL 2 volume) (ψ.toLp 2 volume) = hψc₂.toLp ψc := by
      apply Lp.ext_iff.mpr
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (ψ.toLp 2 volume),
        ψ.coeFn_toLp (p := 2) (by norm_num) volume, hψc₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
    dsimp only [lhsMap, rhsMap, SchwartzMap.toLpCLM_apply]
    rw [hconv_toLp, hψ_toLp]
    apply Lp.ext_iff.mpr
    filter_upwards [hHc₁.coeFn_bochnerPlancherelEquiv_toLp hHc₂,
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) mLp
        (Lp.bochnerPlancherelEquiv E ℂ (hψc₂.toLp ψc)),
      hm_mem.coeFn_toLp,
      hψc₁.coeFn_bochnerPlancherelEquiv_toLp hψc₂] with p hp1 hp2 hp3 hp4
    change _ = (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 mLp
      (Lp.bochnerPlancherelEquiv E ℂ (hψc₂.toLp ψc)) : Lp ℂ 2 volume) : E → ℂ) p
    rw [hp1, hp2, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hp3, hp4]
    exact bochnerFourier_mul_convolution_eq hGc hψc₁ p
  dsimp only [lhsMap] at heq_Lp
  rw [heq_Lp]
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) mLp
      (Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) φ)),
    hm_mem.coeFn_toLp] with p hp1 hp2
  change (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 mLp
    (Lp.bochnerPlancherelEquiv E ℂ ((Complex.ofRealCLM.compLpL 2 volume) φ)) : Lp ℂ 2 volume) :
    E → ℂ) p = _
  rw [hp1, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hp2]

end RealConvolutionPlancherel

/-! ### 3. Resonant-sphere logarithmic quotient criterion and sequential $L^\infty$ stability -/

section ResonantSphereQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The resonant-sphere logarithmic Fourier quotient of a real kernel `G : E → ℝ` at logarithmic
radius `a : ℝ`:
`logSphereQuotient a G p = bochnerFourier (fun x ↦ (G x : ℂ)) p / Real.log (‖p‖ / Real.exp a)`. -/
def logSphereQuotient (a : ℝ) (G : E → ℝ) (p : E) : ℂ :=
  bochnerFourier (fun x : E ↦ (G x : ℂ)) p / (Real.log (‖p‖ / Real.exp a) : ℂ)

/-- Definitional unfolding of `logSphereQuotient`. -/
theorem logSphereQuotient_def (a : ℝ) (G : E → ℝ) (p : E) :
    logSphereQuotient a G p =
      bochnerFourier (fun x : E ↦ (G x : ℂ)) p / (Real.log (‖p‖ / Real.exp a) : ℂ) := by
  unfold logSphereQuotient
  rfl

/-- Pointwise evaluation formula for `logSphereQuotient`. -/
@[simp, grind =]
theorem logSphereQuotient_apply (a : ℝ) (G : E → ℝ) (p : E) :
    logSphereQuotient a G p =
      bochnerFourier (fun x : E ↦ (G x : ℂ)) p / (Real.log (‖p‖ / Real.exp a) : ℂ) := by
  unfold logSphereQuotient
  rfl

/-- On a nontrivial finite-dimensional real inner product space, the union `{0} ∪ sphere 0 r` has
Lebesgue measure zero for every radius `r : ℝ`. -/
theorem volume_zero_union_sphere_eq_zero [Nontrivial E] (r : ℝ) :
    (volume : Measure E) ({(0 : E)} ∪ Metric.sphere (0 : E) r) = 0 :=
  measure_union_null (measure_singleton (0 : E)) (Measure.addHaar_sphere volume (0 : E) r)

/-- Any function agreeing with `logSphereQuotient a G` outside the measure-zero singular set
`{0} ∪ Metric.sphere 0 (Real.exp a)` has the same `L^∞` extended seminorm. -/
theorem eLpNorm_logSphereQuotient_congr_off_singular [Nontrivial E] {a : ℝ} {G : E → ℝ}
    {g : E → ℂ}
    (hg : ∀ p, p ∉ ({(0 : E)} : Set E) ∪ Metric.sphere (0 : E) (Real.exp a) →
      g p = logSphereQuotient a G p) :
    eLpNorm g ⊤ volume = eLpNorm (logSphereQuotient a G) ⊤ volume := by
  refine eLpNorm_congr_ae ?_
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (volume_zero_union_sphere_eq_zero (Real.exp a))
  by_contra hnot
  exact hp (hg p hnot)

private lemma aestronglyMeasurable_logSphereQuotient {a : ℝ} {G : E → ℝ}
    (hG : Integrable G volume) :
    AEStronglyMeasurable (logSphereQuotient a G) volume := by
  have hGc : Integrable (fun x : E ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
  have hnum : Measurable (bochnerFourier (fun x : E ↦ (G x : ℂ))) :=
    (continuous_bochnerFourier hGc).measurable
  have hden : Measurable (fun p : E ↦ (Real.log (‖p‖ / Real.exp a) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (Real.measurable_log.comp (continuous_norm.measurable.div_const (Real.exp a)))
  exact (hnum.div hden).aestronglyMeasurable

private lemma abs_sub_one_le_three_halves_abs_log {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 3 / 2) :
    |u - 1| ≤ (3 / 2) * |Real.log u| := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1
    have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    rw [abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonpos hlog_nonpos]
    linarith
  · have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    have hinv_le : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hinv_le
    have hmul : (-Real.log u) * u ≤ (u⁻¹ - 1) * u :=
      mul_le_mul_of_nonneg_right hinv_le hu_pos.le
    rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul] at hmul
    have hsub : u - 1 ≤ u * Real.log u := by linarith
    rw [abs_of_pos (sub_pos.mpr hu1), abs_of_nonneg hlog_nonneg]
    calc u - 1 ≤ u * Real.log u := hsub
      _ ≤ (3 / 2) * Real.log u := mul_le_mul_of_nonneg_right hu_le hlog_nonneg

private lemma eLpNorm_logSphereQuotient_le_of_sphere_zero [Nontrivial E] {a : ℝ} {G : E → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : E ↦ G x • x) volume)
    (hsphere : ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x : E ↦ (G x : ℂ)) p = 0) :
    eLpNorm (logSphereQuotient a G) ⊤ volume ≤
      ENNReal.ofReal (max
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (∫ x : E, ‖G x‖) / Real.log (3 / 2))
        ((3 / 2) * Real.exp a * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∫ x : E, ‖G x • x‖)) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_logSphereQuotient hG)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  have hae : ∀ᵐ p : E ∂volume, p ∉ ({(0 : E)} : Set E) ∪ Metric.sphere (0 : E) (Real.exp a) := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (volume_zero_union_sphere_eq_zero (Real.exp a))
    exact Classical.not_not.mp hp
  filter_upwards [hae] with p hp
  have hp0 : p ≠ 0 := fun h0 ↦ hp (Or.inl h0)
  have hps : p ∉ Metric.sphere (0 : E) (Real.exp a) := fun hs ↦ hp (Or.inr hs)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  have hp_ne_exp : ‖p‖ ≠ Real.exp a := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hps
  let u : ℝ := ‖p‖ / Real.exp a
  have hu_pos : 0 < u := div_pos hp_pos hexp_pos
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    apply hp_ne_exp
    dsimp only [u] at hu1
    rwa [div_eq_iff hexp_pos.ne', one_mul] at hu1
  have hlog_ne : Real.log u ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h0' | h1' | hneg1
    · exact hu_pos.ne' h0'
    · exact hu_ne_one h1'
    · linarith
  have habs_log_pos : 0 < |Real.log u| := abs_pos.mpr hlog_ne
  rw [logSphereQuotient_def, norm_div, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt u (3 / 2) with hu_le | hu_gt
  · refine le_trans ?_ (le_max_right _ _)
    let q : E := (Real.exp a / ‖p‖) • p
    have hq_sphere : q ∈ Metric.sphere (0 : E) (Real.exp a) := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hp_pos.ne']
    have hq_zero : bochnerFourier (fun x : E ↦ (G x : ℂ)) q = 0 := hsphere q hq_sphere
    have hnorm_pq : ‖p - q‖ = Real.exp a * |u - 1| := by
      have hpq : p - q = (1 - Real.exp a / ‖p‖) • p := by
        dsimp only [q]
        rw [sub_smul, one_smul]
      have hid : (1 - Real.exp a / ‖p‖) * ‖p‖ = Real.exp a * (u - 1) := by
        dsimp only [u]
        field_simp [hp_pos.ne', hexp_pos.ne']
      calc ‖p - q‖ = |1 - Real.exp a / ‖p‖| * |‖p‖| := by
            rw [hpq, norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos]
        _ = |(1 - Real.exp a / ‖p‖) * ‖p‖| := (abs_mul _ _).symm
        _ = |Real.exp a * (u - 1)| := by rw [hid]
        _ = Real.exp a * |u - 1| := by rw [abs_mul, abs_of_pos hexp_pos]
    have hsub := norm_bochnerFourier_ofReal_sub_le hG hxG p q
    rw [hq_zero, sub_zero, hnorm_pq] at hsub
    have hG_eq : ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ ≤
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (∫ x : E, ‖G x • x‖) * Real.exp a) * |u - 1| := by
      linarith [hsub]
    have hquot : |u - 1| / |Real.log u| ≤ 3 / 2 :=
      (div_le_iff₀ habs_log_pos).mpr
        (by simpa [mul_comm] using abs_sub_one_le_three_halves_abs_log hu_pos hu_le)
    have hC_nonneg : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (∫ x : E, ‖G x • x‖) * Real.exp a := by
      have hint : 0 ≤ ∫ x : E, ‖G x • x‖ := integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    calc ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ / |Real.log u|
        ≤ (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (∫ x : E, ‖G x • x‖) * Real.exp a) * |u - 1|) / |Real.log u| :=
          div_le_div_of_nonneg_right hG_eq habs_log_pos.le
      _ = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (∫ x : E, ‖G x • x‖) * Real.exp a) * (|u - 1| / |Real.log u|) :=
          mul_div_assoc _ _ _
      _ ≤ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (∫ x : E, ‖G x • x‖) * Real.exp a) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hquot hC_nonneg
      _ = (3 / 2) * Real.exp a * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            ∫ x : E, ‖G x • x‖ := by ring
  · refine le_trans ?_ (le_max_left _ _)
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog_ge : Real.log (3 / 2) ≤ |Real.log u| :=
      (Real.log_le_log (by norm_num) hu_gt.le).trans (le_abs_self _)
    have hnum_le : ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ ≤
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G x‖ := by
      simpa only [Complex.norm_real] using norm_bochnerFourier_le (fun x : E ↦ (G x : ℂ)) p
    have hnum_nonneg : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G x‖ := by
      have hint : 0 ≤ ∫ x : E, ‖G x‖ := integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    calc ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ / |Real.log u|
        ≤ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G x‖) / |Real.log u| :=
          div_le_div_of_nonneg_right hnum_le habs_log_pos.le
      _ ≤ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G x‖) /
            Real.log (3 / 2) :=
          div_le_div_of_nonneg_left hnum_nonneg hlog32_pos hlog_ge

private lemma bochnerFourier_eq_zero_of_eLpNorm_logSphereQuotient_lt_top [Nontrivial E]
    {a : ℝ} {G : E → ℝ} (hG : Integrable G volume)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤) :
    ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x : E ↦ (G x : ℂ)) p = 0 := by
  intro q hq
  by_contra hq_ne
  have hGc : Integrable (fun x : E ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
  let c : ℝ := ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) q‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hq_ne
  let M : ℝ := (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hq_norm : ‖q‖ = Real.exp a := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hq
  have hexp_pos : 0 < Real.exp a := Real.exp_pos a
  have hcont_num : ContinuousAt (fun p : E ↦ ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖) q :=
    (continuous_bochnerFourier hGc).norm.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont_num (c / 2) (by positivity)
  have hcont_den : ContinuousAt (fun p : E ↦ |Real.log (‖p‖ / Real.exp a)|) q := by
    have h1 : ContinuousAt (fun p : E ↦ ‖p‖ / Real.exp a) q :=
      (continuous_norm.div_const (Real.exp a)).continuousAt
    have hval : ‖q‖ / Real.exp a = 1 := by rw [hq_norm, div_self hexp_pos.ne']
    have hlog : ContinuousAt (fun p : E ↦ Real.log (‖p‖ / Real.exp a)) q :=
      (Real.continuousAt_log (by rw [hval]; exact one_ne_zero)).comp h1
    exact continuous_abs.continuousAt.comp hlog
  have hden_q : |Real.log (‖q‖ / Real.exp a)| = 0 := by
    rw [hq_norm, div_self hexp_pos.ne', Real.log_one, abs_zero]
  let δ : ℝ := (c / 2) / (M + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_den δ hδ_pos
  let r : ℝ := min r₁ (min r₂ (Real.exp a / 2))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos (by positivity))
  let S : Set E := Metric.ball q r \ Metric.sphere (0 : E) (Real.exp a)
  have hball_pos : 0 < (volume : Measure E) (Metric.ball q r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_pos)
  have hS_meas_pos : (volume : Measure E) S ≠ 0 := by
    rw [measure_sdiff_null (Measure.addHaar_sphere volume (0 : E) (Real.exp a))]
    exact hball_pos.ne'
  have hae_le : ∀ᵐ p : E ∂volume, ‖logSphereQuotient a G p‖ ≤ M := by
    have hae_enorm : ∀ᵐ p : E ∂volume,
        ‖logSphereQuotient a G p‖ₑ ≤ eLpNorm (logSphereQuotient a G) ⊤ volume := by
      rw [eLpNorm_exponent_top (aestronglyMeasurable_logSphereQuotient hG)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae_enorm] with p hp
    have hp' : ENNReal.ofReal ‖logSphereQuotient a G p‖ ≤ ENNReal.ofReal M := by
      rw [ofReal_norm]
      exact hp.trans_eq (ENNReal.ofReal_toReal hlt.ne).symm
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hp'
  apply hS_meas_pos
  refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae_le)
  rcases hp with ⟨hp_ball, hp_not_sphere⟩
  rw [Metric.mem_ball] at hp_ball
  have hr_le₁ : r ≤ r₁ := min_le_left _ _
  have hr_le₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le₃ : r ≤ Real.exp a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnum_ge : c / 2 < ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ := by
    have hd := hr₁ (hp_ball.trans_le hr_le₁)
    rw [Real.dist_eq] at hd
    have hlt' := (abs_sub_lt_iff.mp hd).2
    dsimp only [c] at hlt' ⊢
    linarith
  have hden_lt : |Real.log (‖p‖ / Real.exp a)| < δ := by
    have hd := hr₂ (hp_ball.trans_le hr_le₂)
    rw [Real.dist_eq, hden_q, sub_zero, abs_abs] at hd
    exact hd
  have hp_pos : 0 < ‖p‖ := by
    have hdist : dist p q < Real.exp a / 2 := hp_ball.trans_le hr_le₃
    have htri : ‖q‖ ≤ ‖p‖ + dist p q := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_insert p q
    linarith
  have hu_pos : 0 < ‖p‖ / Real.exp a := div_pos hp_pos hexp_pos
  have hu_ne_one : ‖p‖ / Real.exp a ≠ 1 := by
    intro hu1
    apply hp_not_sphere
    rw [Metric.mem_sphere, dist_zero_right]
    rwa [div_eq_iff hexp_pos.ne', one_mul] at hu1
  have hlog_pos : 0 < |Real.log (‖p‖ / Real.exp a)| := by
    rw [abs_pos]
    intro h0
    rcases Real.log_eq_zero.mp h0 with h1 | h2 | h3
    · exact hu_pos.ne' h1
    · exact hu_ne_one h2
    · linarith
  have hquot_gt : M < ‖logSphereQuotient a G p‖ := by
    rw [logSphereQuotient_def, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hdiv1 : (c / 2) / δ < (c / 2) / |Real.log (‖p‖ / Real.exp a)| :=
      div_lt_div_of_pos_left (by positivity) hlog_pos hden_lt
    have hdiv2 : (c / 2) / |Real.log (‖p‖ / Real.exp a)| ≤
        ‖bochnerFourier (fun x : E ↦ (G x : ℂ)) p‖ / |Real.log (‖p‖ / Real.exp a)| :=
      div_le_div_of_nonneg_right hnum_ge.le hlog_pos.le
    have hδ_eq : (c / 2) / δ = M + 1 := by
      dsimp only [δ]
      field_simp [hc_pos.ne']
    linarith
  exact not_le.mpr hquot_gt

/-- **Sharp Resonant-Sphere Quotient Finiteness Criterion**: on a nontrivial finite-dimensional
real inner product space `E`, for any integrable real kernel `G ∈ L¹(E; ℝ)` with integrable first
spatial moment `x ↦ G x • x`, the logarithmic quotient `logSphereQuotient a G` belongs to
`L^∞(E)` if and only if `bochnerFourier G` vanishes identically on the resonant sphere
`Metric.sphere 0 (Real.exp a)`. -/
theorem eLpNorm_logSphereQuotient_lt_top_iff [Nontrivial E] {a : ℝ} {G : E → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : E ↦ G x • x) volume) :
    eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ ↔
      ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
        bochnerFourier (fun x : E ↦ (G x : ℂ)) p = 0 :=
  ⟨bochnerFourier_eq_zero_of_eLpNorm_logSphereQuotient_lt_top hG, fun hsphere ↦
    (eLpNorm_logSphereQuotient_le_of_sphere_zero hG hxG hsphere).trans_lt ENNReal.ofReal_lt_top⟩

/-- If a sequence `f m` of Bochner-integrable functions converges to `g` in `eLpNorm · 1 volume`,
then `g` is itself Bochner-integrable and `∫ x, ‖f m x - g x‖ → 0`. -/
theorem integrable_of_tendsto_eLpNorm_one {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → E → F} {g : E → F} (hf : ∀ m, Integrable (f m) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - g x) 1 volume)
      Filter.atTop (nhds 0)) :
    Integrable g volume ∧
      Filter.Tendsto (fun m ↦ ∫ x : E, ‖f m x - g x‖) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ m in atTop, eLpNorm (fun x ↦ f m x - g x) 1 volume < 1 :=
    hconv.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨m₀, hm₀⟩ := hev.exists
  have hsub_int : Integrable (fun x ↦ f m₀ x - g x) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (hm₀.trans_le le_top))
  have hg : Integrable g volume :=
    ((hf m₀).sub hsub_int).congr (.of_forall fun x ↦ sub_sub_cancel (f m₀ x) (g x))
  refine ⟨hg, ?_⟩
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  rw [ENNReal.toReal_zero] at hreal
  refine hreal.congr fun m ↦ ?_
  have hm_int : Integrable (fun x ↦ f m x - g x) volume := (hf m).sub hg
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hm_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hm_int,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Vanishing of `bochnerFourier` on `Metric.sphere 0 (Real.exp a)` is preserved under `L¹`
convergence of real kernels. -/
theorem bochnerFourier_eq_zero_of_tendsto_sphere {a : ℝ} {G_m : ℕ → E → ℝ} {G : E → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x ↦ (G_m m x : ℂ)) p = 0) :
    ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x ↦ (G x : ℂ)) p = 0 := by
  obtain ⟨hG, hint_conv⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  intro p hp
  have hGc : Integrable (fun x ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
  have hbound : ∀ m : ℕ, ‖bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G_m m x - G x‖ := by
    intro m
    have hGmc : Integrable (fun x ↦ (G_m m x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (hGm m)
    have hsub := Integrable.bochnerFourier_sub hGmc hGc p
    change bochnerFourier (fun x ↦ (G_m m x : ℂ) - (G x : ℂ)) p = _ at hsub
    rw [hsphere m p hp, zero_sub] at hsub
    have h1 := norm_bochnerFourier_le (fun x ↦ ((G_m m x - G x : ℝ) : ℂ)) p
    have hcast : (fun x ↦ ((G_m m x - G x : ℝ) : ℂ)) = fun x ↦ (G_m m x : ℂ) - (G x : ℂ) := by
      ext x
      exact Complex.ofReal_sub _ _
    rw [hcast, hsub, norm_neg] at h1
    simpa only [Complex.norm_real] using h1
  have htend : Tendsto
      (fun m ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖G_m m x - G x‖)
      atTop (nhds 0) := by
    simpa only [mul_zero] using hint_conv.const_mul
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hle : ‖bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ≤ 0 :=
    ge_of_tendsto htend (.of_forall hbound)
  exact norm_le_zero_iff.mp hle

/-- **Sequential $L^\infty$ Convergence of Resonant-Sphere Quotients**: if integrable real kernels
`G_m` vanishing on the resonant sphere `Metric.sphere 0 (Real.exp a)` converge to `G` in `L¹`
together with their first spatial moments `x ↦ G_m m x • x → x ↦ G x • x` in `L¹`, then
`logSphereQuotient a (G_m m)` converges to `logSphereQuotient a G` in `eLpNorm · ⊤ volume`. -/
theorem tendsto_eLpNorm_logSphereQuotient_sub [Nontrivial E] {a : ℝ} {G_m : ℕ → E → ℝ}
    {G : E → ℝ} (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    (hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x ↦ (G_m m x : ℂ)) p = 0) :
    Filter.Tendsto
      (fun m ↦ eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
        ⊤ volume)
      Filter.atTop (nhds 0) := by
  obtain ⟨hG, hint_G⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  obtain ⟨hxG, hint_xG⟩ := integrable_of_tendsto_eLpNorm_one hxGm hxconv
  have hsphere_G := bochnerFourier_eq_zero_of_tendsto_sphere hGm hconv hsphere
  let B : ℕ → ℝ := fun m ↦ max
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (∫ x : E, ‖G_m m x - G x‖) / Real.log (3 / 2))
    ((3 / 2) * Real.exp a * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      ∫ x : E, ‖(G_m m x - G x) • x‖)
  have hle_B : ∀ m : ℕ,
      eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p) ⊤ volume ≤
        ENNReal.ofReal (B m) := by
    intro m
    have hdiff_int : Integrable (fun x ↦ G_m m x - G x) volume := (hGm m).sub hG
    have hxdiff_int : Integrable (fun x ↦ (G_m m x - G x) • x) volume :=
      ((hxGm m).sub hxG).congr (.of_forall fun x ↦ (sub_smul (G_m m x) (G x) x).symm)
    have hdiff_sphere : ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
        bochnerFourier (fun x ↦ ((G_m m x - G x : ℝ) : ℂ)) p = 0 := by
      intro p hp
      have hGmc : Integrable (fun x ↦ (G_m m x : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (hGm m)
      have hGc : Integrable (fun x ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
      have hcast : (fun x ↦ ((G_m m x - G x : ℝ) : ℂ)) = fun x ↦ (G_m m x : ℂ) - (G x : ℂ) := by
        ext x
        exact Complex.ofReal_sub _ _
      rw [hcast]
      change bochnerFourier ((fun x ↦ (G_m m x : ℂ)) - (fun x ↦ (G x : ℂ))) p = 0
      rw [Integrable.bochnerFourier_sub hGmc hGc, hsphere m p hp, hsphere_G p hp, sub_self]
    have hquot_eq : (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p) =
        logSphereQuotient a (fun x ↦ G_m m x - G x) := by
      ext p
      have hGmc : Integrable (fun x ↦ (G_m m x : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (hGm m)
      have hGc : Integrable (fun x ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
      rw [logSphereQuotient_def, logSphereQuotient_def, logSphereQuotient_def, ← sub_div]
      congr 1
      have hcast : (fun x ↦ ((G_m m x - G x : ℝ) : ℂ)) =
          (fun x ↦ (G_m m x : ℂ)) - (fun x ↦ (G x : ℂ)) := by
        ext x
        exact Complex.ofReal_sub _ _
      rw [hcast, Integrable.bochnerFourier_sub hGmc hGc]
    rw [hquot_eq]
    exact eLpNorm_logSphereQuotient_le_of_sphere_zero hdiff_int hxdiff_int hdiff_sphere
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have h1 : Tendsto (fun m ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (∫ x : E, ‖G_m m x - G x‖) / Real.log (3 / 2)) atTop (nhds 0) := by
      simpa only [mul_zero, zero_div] using
        (hint_G.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))).div_const
          (Real.log (3 / 2))
    have h2 : Tendsto (fun m ↦ (3 / 2) * Real.exp a *
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ x : E, ‖(G_m m x - G x) • x‖) atTop (nhds 0) := by
      have hint_xG' : Tendsto (fun m ↦ ∫ x : E, ‖(G_m m x - G x) • x‖) atTop (nhds 0) := by
        simpa only [sub_smul] using hint_xG
      simpa only [mul_zero] using hint_xG'.const_mul
        ((3 / 2) * Real.exp a * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    simpa only [max_self] using h1.max h2
  have hofReal : Tendsto (fun m ↦ ENNReal.ofReal (B m)) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hB_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
    (fun _ ↦ zero_le) hle_B

/-- Sequential convergence of real-valued `L^∞` norms
`(eLpNorm (logSphereQuotient a (G_m m)) ⊤).toReal` to
`(eLpNorm (logSphereQuotient a G) ⊤).toReal`. -/
theorem tendsto_toReal_eLpNorm_logSphereQuotient [Nontrivial E] {a : ℝ} {G_m : ℕ → E → ℝ}
    {G : E → ℝ} (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    (hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x ↦ (G_m m x : ℂ)) p = 0) :
    Filter.Tendsto (fun m ↦ (eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume).toReal)
      Filter.atTop (nhds (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal) := by
  obtain ⟨hG, -⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  obtain ⟨hxG, -⟩ := integrable_of_tendsto_eLpNorm_one hxGm hxconv
  have hsphere_G := bochnerFourier_eq_zero_of_tendsto_sphere hGm hconv hsphere
  have hfin_G : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    (eLpNorm_logSphereQuotient_lt_top_iff hG hxG).mpr hsphere_G
  have hfin_Gm : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤ := fun m ↦
    (eLpNorm_logSphereQuotient_lt_top_iff (hGm m) (hxGm m)).mpr (hsphere m)
  have hsub_tendsto :=
    tendsto_eLpNorm_logSphereQuotient_sub hGm hxGm hconv hxconv hsphere
  have hsub_real : Tendsto
      (fun m ↦ (eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
        ⊤ volume).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsub_real
  let fm : E → ℂ := logSphereQuotient a (G_m m)
  let fg : E → ℂ := logSphereQuotient a G
  have hsub_lt : eLpNorm (fm - fg) ⊤ volume < ⊤ := by
    refine (eLpNorm_sub_le (by simp)).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨hfin_Gm m, hfin_G⟩
  have htri1 : eLpNorm fm ⊤ volume ≤ eLpNorm (fm - fg) ⊤ volume + eLpNorm fg ⊤ volume := by
    have heq : fm = (fm - fg) + fg := by ext p; exact (sub_add_cancel (fm p) (fg p)).symm
    conv_lhs => rw [heq]
    exact eLpNorm_add_le (by simp)
  have htri2 : eLpNorm fg ⊤ volume ≤ eLpNorm (fm - fg) ⊤ volume + eLpNorm fm ⊤ volume := by
    have heq : fg = -(fm - fg) + fm := by ext p; simp
    conv_lhs => rw [heq]
    simpa only [eLpNorm_neg] using eLpNorm_add_le (f := -(fm - fg)) (g := fm) (by simp)
  have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub_lt.ne, hfin_G.ne⟩) htri1
  have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub_lt.ne, (hfin_Gm m).ne⟩) htri2
  rw [ENNReal.toReal_add hsub_lt.ne hfin_G.ne] at hr1
  rw [ENNReal.toReal_add hsub_lt.ne (hfin_Gm m).ne] at hr2
  rw [Real.norm_eq_abs, abs_le]
  change (eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume).toReal ≤
    (eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
      ⊤ volume).toReal + (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal at hr1
  change (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal ≤
    (eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
      ⊤ volume).toReal + (eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume).toReal at hr2
  exact ⟨by linarith, by linarith⟩

/-- Sequential convergence of extended `L^∞` norms `eLpNorm (logSphereQuotient a (G_m m)) ⊤` to
`eLpNorm (logSphereQuotient a G) ⊤`. -/
theorem tendsto_eLpNorm_logSphereQuotient [Nontrivial E] {a : ℝ} {G_m : ℕ → E → ℝ}
    {G : E → ℝ} (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    (hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : E) (Real.exp a),
      bochnerFourier (fun x ↦ (G_m m x : ℂ)) p = 0) :
    Filter.Tendsto (fun m ↦ eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume)
      Filter.atTop (nhds (eLpNorm (logSphereQuotient a G) ⊤ volume)) := by
  obtain ⟨hG, -⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  obtain ⟨hxG, -⟩ := integrable_of_tendsto_eLpNorm_one hxGm hxconv
  have hsphere_G := bochnerFourier_eq_zero_of_tendsto_sphere hGm hconv hsphere
  have hfin_G : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    (eLpNorm_logSphereQuotient_lt_top_iff hG hxG).mpr hsphere_G
  have hfin_Gm : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤ := fun m ↦
    (eLpNorm_logSphereQuotient_lt_top_iff (hGm m) (hxGm m)).mpr (hsphere m)
  have hreal := tendsto_toReal_eLpNorm_logSphereQuotient hGm hxGm hconv hxconv hsphere
  have hofReal := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_toReal hfin_G.ne] at hofReal
  refine hofReal.congr fun m ↦ ?_
  exact ENNReal.ofReal_toReal (hfin_Gm m).ne

end ResonantSphereQuotient

/-! ### 4. Multidimensional Gaussian fixed point and Mexican-hat resonant-sphere kernel -/

section MexicanHatDef

/-- **Difference-of-Gaussians Mexican-hat resonant-sphere kernel** on a `d`-dimensional real inner
product space `E` at logarithmic radius `a : ℝ`:
`mexicanHatKernel E a x = exp (-‖x‖² / 2) - 2^d * exp (-3 e^{2a} / 8) * exp (-2 ‖x‖²)`. -/
def mexicanHatKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x : E) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / 2) -
    (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8) *
      Real.exp (-2 * ‖x‖ ^ 2)

/-- Definitional unfolding of `mexicanHatKernel`. -/
theorem mexicanHatKernel_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x : E) :
    mexicanHatKernel E a x =
      Real.exp (-‖x‖ ^ 2 / 2) -
        (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8) *
          Real.exp (-2 * ‖x‖ ^ 2) := by
  unfold mexicanHatKernel
  rfl

/-- Pointwise evaluation formula for `mexicanHatKernel`. -/
@[simp, grind =]
theorem mexicanHatKernel_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x : E) :
    mexicanHatKernel E a x =
      Real.exp (-‖x‖ ^ 2 / 2) -
        (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8) *
          Real.exp (-2 * ‖x‖ ^ 2) := by
  unfold mexicanHatKernel
  rfl

end MexicanHatDef

section MexicanHatFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) p volume := by
  have hb_c : 0 < ((b : ℂ)).re := by simpa using hb
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb_c
  have hg_mem : MemLp (g : E → ℂ) p volume := g.memLp p hp volume
  have hcont : Continuous (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) := by fun_prop
  refine hg_mem.norm.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  dsimp only [g]
  rw [SchwartzMap.gaussian_apply, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_of_eq
  congr 1
  simp [← Complex.ofReal_pow]

private lemma integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume :=
  memLp_one_iff_integrable.mp (memLp_exp_neg_mul_norm_sq hb 1 one_ne_zero)

private lemma integrable_smul_id_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2) • x) volume := by
  have hb_c : 0 < ((b : ℂ)).re := by simpa using hb
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb_c
  have hpow : Integrable (fun x : E ↦ ‖x‖ ^ 1 * ‖g x‖) volume := g.integrable_pow_mul volume 1
  have hcont : Continuous (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2) • x) := by fun_prop
  refine hpow.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  dsimp only [g]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, SchwartzMap.gaussian_apply,
    Complex.norm_exp, mul_comm]
  apply le_of_eq
  congr 2
  simp [← Complex.ofReal_pow]

private lemma bochnerFourier_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (p : E) :
    bochnerFourier (fun x : E ↦ (Real.exp (-b * ‖x‖ ^ 2) : ℂ)) p =
      (((2 * b) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hb_c : 0 < ((b : ℂ)).re := by simpa using hb
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfun : (fun x : E ↦ (Real.exp (-b * ‖x‖ ^ 2) : ℂ)) =
      fun x : E ↦ Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [bochnerFourier_eq_smul_fourier, hfun, fourier_gaussian_innerProductSpace hb_c]
  have hpib_pos : 0 < Real.pi / b := by positivity
  have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div,
      show (Module.finrank ℝ E / 2 : ℂ) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_cpow hpib_pos.le]
  have hexp_arg : -(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • p‖ : ℂ) ^ 2 / (b : ℂ) =
      ((-‖p‖ ^ 2 / (4 * b) : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi_pos.le)]
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp [hpi_ne, hb_ne]
    ring
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp, Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  have hprod : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (2 * b) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    have h1 : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        ((2 * Real.pi)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [Real.inv_rpow hpi_pos.le, ← Real.rpow_neg hpi_pos.le]
      congr 1
      ring
    have h2 : (2 * b) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        ((2 * b)⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      have h2b : 0 < 2 * b := by positivity
      rw [Real.inv_rpow h2b.le, ← Real.rpow_neg h2b.le]
      congr 1
      ring
    rw [h1, h2, ← Real.mul_rpow (inv_nonneg.mpr hpi_pos.le) hpib_pos.le]
    congr 1
    field_simp [Real.pi_ne_zero, hb.ne']
  rw [← mul_assoc, hprod]

/-- The standard Euclidean Gaussian `x ↦ exp (-‖x‖² / 2)` belongs to `L^p(E)` for every
nonzero `p : ℝ≥0∞`. -/
theorem memLp_gaussian_innerProductSpace (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) p volume := by
  have heq : (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) =
      fun x : E ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x
    congr 1
    ring
  rw [heq]
  exact memLp_exp_neg_mul_norm_sq (by positivity) p hp

/-- The standard Euclidean Gaussian `x ↦ exp (-‖x‖² / 2)` belongs to `L²(E)`. -/
theorem memLp_two_gaussian_innerProductSpace :
    MemLp (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) 2 volume :=
  memLp_gaussian_innerProductSpace 2 (by norm_num)

/-- The standard Euclidean Gaussian `x ↦ exp (-‖x‖² / 2)` is Bochner-integrable on `E`. -/
theorem integrable_gaussian_innerProductSpace :
    Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume :=
  memLp_one_iff_integrable.mp (memLp_gaussian_innerProductSpace 1 one_ne_zero)

/-- **Multidimensional Gaussian Fixed Point**: on any finite-dimensional real inner product space
`E`, the standard Gaussian `x ↦ exp (-‖x‖² / 2)` is an exact fixed point of `bochnerFourier`. -/
theorem bochnerFourier_stdGaussian_innerProductSpace (p : E) :
    bochnerFourier (fun x : E ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) p =
      (Real.exp (-‖p‖ ^ 2 / 2) : ℂ) := by
  have heq : (fun x : E ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) =
      fun x : E ↦ (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) : ℂ) := by
    ext x
    congr 2
    ring
  rw [heq, bochnerFourier_exp_neg_mul_norm_sq (by positivity)]
  congr 1
  have h1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h2 : (4 * (1 / 2 : ℝ)) = 2 := by norm_num
  rw [h1, Real.one_rpow, one_mul, h2]

/-- `mexicanHatKernel E a` is Bochner-integrable on `E` for every `a : ℝ`. -/
theorem integrable_mexicanHatKernel (a : ℝ) :
    Integrable (mexicanHatKernel E a) volume := by
  have h1 : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    integrable_gaussian_innerProductSpace
  have h2 : Integrable (fun x : E ↦ Real.exp (-2 * ‖x‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (by positivity)
  exact h1.sub (h2.const_mul _)

/-- The first spatial moment `x ↦ mexicanHatKernel E a x • x` is Bochner-integrable on `E` for
every `a : ℝ`. -/
theorem integrable_smul_id_mexicanHatKernel (a : ℝ) :
    Integrable (fun x : E ↦ mexicanHatKernel E a x • x) volume := by
  have h1 : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) volume := by
    have heq : (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) • x) =
        fun x : E ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • x := by
      ext x
      congr 2
      ring
    rw [heq]
    exact integrable_smul_id_exp_neg_mul_norm_sq (by positivity)
  have h2 : Integrable (fun x : E ↦ Real.exp (-2 * ‖x‖ ^ 2) • x) volume :=
    integrable_smul_id_exp_neg_mul_norm_sq (by positivity)
  have hsub := h1.sub
    (h2.smul ((2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8)))
  refine hsub.congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.smul_apply]
  rw [mexicanHatKernel_def, sub_smul, smul_smul]

/-- Explicit angular-frequency Bochner–Fourier transform of `mexicanHatKernel E a`:
`bochnerFourier (mexicanHatKernel E a) p` equals
`exp (-‖p‖² / 2) - exp (-3 e^{2a} / 8) * exp (-‖p‖² / 8)`. -/
theorem bochnerFourier_mexicanHatKernel (a : ℝ) (p : E) :
    bochnerFourier (fun x : E ↦ (mexicanHatKernel E a x : ℂ)) p =
      ((Real.exp (-‖p‖ ^ 2 / 2) -
        Real.exp (-3 * Real.exp (2 * a) / 8) * Real.exp (-‖p‖ ^ 2 / 8) : ℝ) : ℂ) := by
  let c : ℝ := (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8)
  have h1 : Integrable (fun x : E ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp integrable_gaussian_innerProductSpace
  have h2 : Integrable (fun x : E ↦ (Real.exp (-2 * ‖x‖ ^ 2) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_norm_sq (by positivity))
  have hfun : (fun x : E ↦ (mexicanHatKernel E a x : ℂ)) =
      (fun x : E ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) -
        (c : ℂ) • (fun x : E ↦ (Real.exp (-2 * ‖x‖ ^ 2) : ℂ)) := by
    ext x
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [mexicanHatKernel_def]
    push_cast
    ring
  rw [hfun, Integrable.bochnerFourier_sub h1 (h2.smul (c : ℂ)), bochnerFourier_const_smul,
    bochnerFourier_stdGaussian_innerProductSpace,
    bochnerFourier_exp_neg_mul_norm_sq (b := 2) (by positivity)]
  simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  congr 1
  have h24 : (4 * (2 : ℝ)) = 8 := by norm_num
  have h22 : (2 * (2 : ℝ)) = 4 := by norm_num
  rw [h24, h22]
  dsimp only [c]
  have hd_cancel : ((2 : ℝ) ^ Module.finrank ℝ E) *
      (4 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [← Real.rpow_natCast (2 : ℝ), h4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    have hexp : (Module.finrank ℝ E : ℝ) + 2 * (-(Module.finrank ℝ E : ℝ) / 2) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc (2 : ℝ) ^ Module.finrank ℝ E * Real.exp (-3 * Real.exp (2 * a) / 8) *
        ((4 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖p‖ ^ 2 / 8))
      = ((2 : ℝ) ^ Module.finrank ℝ E * (4 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (Real.exp (-3 * Real.exp (2 * a) / 8) * Real.exp (-‖p‖ ^ 2 / 8)) := by ring
    _ = Real.exp (-3 * Real.exp (2 * a) / 8) * Real.exp (-‖p‖ ^ 2 / 8) := by
          rw [hd_cancel, one_mul]

/-- The angular-frequency Bochner–Fourier transform of `mexicanHatKernel E a` vanishes at `p`
if and only if `p` lies on the resonant sphere `Metric.sphere 0 (Real.exp a)`. -/
theorem bochnerFourier_mexicanHatKernel_eq_zero_iff (a : ℝ) (p : E) :
    bochnerFourier (fun x : E ↦ (mexicanHatKernel E a x : ℂ)) p = 0 ↔
      p ∈ Metric.sphere (0 : E) (Real.exp a) := by
  rw [bochnerFourier_mexicanHatKernel, Complex.ofReal_eq_zero, sub_eq_zero, ← Real.exp_add,
    Real.exp_injective.eq_iff, Metric.mem_sphere, dist_zero_right]
  have hexp_sq : Real.exp (2 * a) = (Real.exp a) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hlin : (-‖p‖ ^ 2 / 2 = -3 * Real.exp (2 * a) / 8 + -‖p‖ ^ 2 / 8) ↔
      ‖p‖ ^ 2 = (Real.exp a) ^ 2 := by
    rw [hexp_sq]
    constructor <;> intro h <;> linarith
  rw [hlin, sq_eq_sq₀ (norm_nonneg p) (Real.exp_pos a).le]

/-- **Resonant-Sphere Quotient Benchmark (On-Resonance Finiteness)**: on a nontrivial space `E`,
the Mexican-hat kernel `mexicanHatKernel E a` has finite `L^∞` resonant-sphere quotient norm at
its matching logarithmic radius `a`. -/
theorem eLpNorm_logSphereQuotient_mexicanHatKernel_lt_top [Nontrivial E] (a : ℝ) :
    eLpNorm (logSphereQuotient a (mexicanHatKernel E a)) ⊤ volume < ⊤ :=
  (eLpNorm_logSphereQuotient_lt_top_iff (integrable_mexicanHatKernel a)
    (integrable_smul_id_mexicanHatKernel a)).mpr fun p hp ↦
      (bochnerFourier_mexicanHatKernel_eq_zero_iff a p).mpr hp

/-- **Resonant-Sphere Quotient Benchmark (Off-Resonance Blow-Up)**: on a nontrivial space `E`,
for any mismatched logarithmic radius `b ≠ a`, the resonant-sphere quotient
`logSphereQuotient b (mexicanHatKernel E a)` has infinite `L^∞` norm. -/
theorem eLpNorm_logSphereQuotient_mexicanHatKernel_eq_top_of_ne [Nontrivial E]
    {a b : ℝ} (hab : a ≠ b) :
    eLpNorm (logSphereQuotient b (mexicanHatKernel E a)) ⊤ volume = ⊤ := by
  rw [← not_lt_top_iff, eLpNorm_logSphereQuotient_lt_top_iff (integrable_mexicanHatKernel a)
    (integrable_smul_id_mexicanHatKernel a)]
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := Real.exp b) |>.mpr
    (Real.exp_pos b).le
  intro hall
  have hp_a : p ∈ Metric.sphere (0 : E) (Real.exp a) :=
    (bochnerFourier_mexicanHatKernel_eq_zero_iff a p).mp (hall p hp)
  rw [Metric.mem_sphere, dist_zero_right] at hp hp_a
  exact hab (Real.exp_injective (hp_a.symm.trans hp))

end MexicanHatFourier

end PaperLib.MeasureTheory
