module

public import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
public import TauCeti.Analysis.Fourier.LpSpace

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^2$ Directional Derivative Plancherel Identity and Heisenberg–Pauli–Weyl Uncertainty

On a finite-dimensional real inner product space $E$ with Borel Lebesgue measure, this module
extends `PaperLib.Analysis.Fourier.Uncertainty.Heisenberg` from Schwartz space to
$L^2(E, \mathbb{C})$ and $L^1 \cap L^2$.

## Main declarations

* `MeasureTheory.coeFn_fourier_toLp_of_hasDerivAt_line`,
  `MeasureTheory.integrable_inner_sq_mul_norm_fourierL2_sq_of_hasDerivAt_line`,
  `MeasureTheory.integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourierL2`,
  `MeasureTheory.integrable_inner_sq_mul_norm_fourier_sq_of_hasDerivAt_line`,
  `MeasureTheory.integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourier`:
  directional derivative multiplier and Plancherel identities on $L^2$ and $L^1 \cap L^2$.
* `MeasureTheory.directional_heisenberg_uncertainty_L2`,
  `MeasureTheory.sqrt_directional_heisenberg_uncertainty_L2`,
  `MeasureTheory.lintegral_directional_heisenberg_uncertainty_L2`:
  full $L^2$ directional Heisenberg–Pauli–Weyl uncertainty inequality in squared, square-root,
  and unconditional `ℝ≥0∞` lower-Lebesgue-integral forms.
* `MeasureTheory.directional_heisenberg_uncertainty_of_integrable`: $L^1 \cap L^2$ function-level
  directional Heisenberg–Pauli–Weyl uncertainty inequality for $\mathcal{F}f$.
* `MeasureTheory.directional_heisenberg_eq_gaussian_L2`: Gaussian saturation witness on $L^2$.

## References

* K. R. W. Jones, *On Quantization, the Generalized Schr\"odinger Equation and Classical
  Mechanics*, arXiv:1212.6784 (2012) (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory Complex Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv ENNReal Topology
  Convolution ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Directional Derivative Plancherel Identity in $L^2$ -/

private noncomputable def unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1) :
    (ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) ≃ᵐ E :=
  (MeasurableEquiv.prodCongr
      (LinearIsometryEquiv.toSpanUnitSingleton e he).toHomeomorph.toMeasurableEquiv
      (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.toLp 2 _).trans
      ((Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
        : _ ≃ₗᵢ[ℝ] E).toHomeomorph.toMeasurableEquiv)

private lemma unitVectorSplitMeasEquiv_apply {e : E} (he : ‖e‖ = 1)
    (p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) :
    unitVectorSplitMeasEquiv he p = p.1 • e + (p.2 : E) := by
  change (Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
      (WithLp.toLp 2 (LinearIsometryEquiv.toSpanUnitSingleton e he p.1, p.2)) = _
  rw [Submodule.orthogonalDecomposition_symm_apply]; rfl

private lemma measurePreserving_unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (unitVectorSplitMeasEquiv he) (volume.prod volume) volume :=
  (((Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
      : _ ≃ₗᵢ[ℝ] E).measurePreserving).comp
    ((WithLp.volume_preserving_toLp
        (Submodule.span ℝ ({e} : Set E)) (Submodule.span ℝ ({e} : Set E))ᗮ).comp
      ((LinearIsometryEquiv.toSpanUnitSingleton e he).measurePreserving.prod
        (MeasurePreserving.id volume)))

private lemma integral_eq_zero_of_hasDerivAt_along_unit {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : E} (he : ‖e‖ = 1) {F G : E → W}
    (hF : Integrable F volume) (hG : Integrable G volume)
    (hderiv : ∀ (y : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ F (s • e + y)) (G (t • e + y)) t) :
    ∫ x : E, G x = 0 := by
  have hmp := measurePreserving_unitVectorSplitMeasEquiv he
  have hmeas := (unitVectorSplitMeasEquiv he).measurableEmbedding
  have hFp : Integrable
      (fun p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ ↦ F (p.1 • e + p.2))
      (volume.prod volume) := by
    simpa only [Function.comp_def, unitVectorSplitMeasEquiv_apply] using
      (hmp.integrable_comp_emb hmeas).mpr hF
  have hGp : Integrable
      (fun p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ ↦ G (p.1 • e + p.2))
      (volume.prod volume) := by
    simpa only [Function.comp_def, unitVectorSplitMeasEquiv_apply] using
      (hmp.integrable_comp_emb hmeas).mpr hG
  rw [← hmp.integral_comp hmeas]
  simp only [unitVectorSplitMeasEquiv_apply]
  rw [integral_prod_symm _ hGp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFp.prod_left_ae, hGp.prod_left_ae] with y hFy hGy
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun t ↦ hderiv (y : E) t) hGy hFy

private theorem integral_mul_eq_neg_integral_mul_lineDerivOp
    {f df : E → ℂ} {v : E} (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) (ψ : 𝓢(E, ℂ)) :
    ∫ x : E, df x * ψ x = -∫ x : E, f x * ∂_{v} ψ x := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hdf0 : ∀ x : E, df x = 0 := fun x ↦ by
      have hx := hderiv x
      rw [show (fun t : ℝ ↦ f (x + t • (0 : E))) = fun _ ↦ f x by ext; simp] at hx
      exact hx.unique (hasDerivAt_const 0 (f x))
    have hline0 : ∂_{(0 : E)} ψ = 0 := by ext x; simp
    simp [hdf0, hline0]
  · set c : ℝ := ‖v‖
    have hc : 0 < c := norm_pos_iff.mpr hv
    set e : E := c⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
    have hv_eq : v = c • e := by simp only [e, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hderiv_e : ∀ (y : E) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ f (s • e + y)) (c⁻¹ • df (t • e + y)) t := fun y t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) * c⁻¹) (1 * c⁻¹) t :=
        ((hasDerivAt_id t).sub_const t).mul_const c⁻¹
      rw [one_mul] at hlin
      refine ((hderiv (t • e + y)).scomp_of_eq t hlin (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [Function.comp_apply]; congr 1
      have hsub : ((s - t) * c⁻¹) • v = (s - t) • e := by
        rw [hv_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
      rw [hsub, sub_smul]; abel
    have hderiv_ψ : ∀ (y : E) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ ψ (s • e + y)) (∂_{e} ψ (t • e + y)) t := fun y t ↦ by
      have hc' := ((hasDerivAt_id t).smul_const e).add (hasDerivAt_const t y)
      rw [one_smul, add_zero] at hc'
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact ((ψ.smooth 1).differentiable one_ne_zero (t • e + y)).hasFDerivAt.comp_hasDerivAt t hc'
    have hint_mul {g : E → ℂ} (hg : MemLp g 2 volume) (φ : 𝓢(E, ℂ)) :
        Integrable (fun x : E ↦ g x * φ x) volume :=
      (memLp_one_iff_integrable.mp (hg.smul (φ.memLp 2 two_ne_zero volume))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
    have hint_cdfψ : Integrable (fun x : E ↦ c⁻¹ • df x * ψ x) volume :=
      ((hint_mul hdf₂ ψ).smul c⁻¹).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.smul_apply]; rw [smul_mul_assoc])
    have hint_fdψ : Integrable (fun x : E ↦ f x * ∂_{e} ψ x) volume := hint_mul hf₂ (∂_{e} ψ)
    have hzero : ∫ x : E, (c⁻¹ • df x * ψ x + f x * ∂_{e} ψ x) = 0 :=
      integral_eq_zero_of_hasDerivAt_along_unit he (hint_mul hf₂ ψ) (hint_cdfψ.add hint_fdψ)
        fun y t ↦ (hderiv_e y t).mul (hderiv_ψ y t)
    rw [integral_add hint_cdfψ hint_fdψ,
      show ∫ x : E, c⁻¹ • df x * ψ x = c⁻¹ • ∫ x : E, df x * ψ x by
        simp_rw [smul_mul_assoc]; exact integral_smul c⁻¹ _] at hzero
    have h1 : c⁻¹ • ∫ x : E, df x * ψ x = -∫ x : E, f x * ∂_{e} ψ x :=
      eq_neg_of_add_eq_zero_left hzero
    calc ∫ x : E, df x * ψ x
        = c • (c⁻¹ • ∫ x : E, df x * ψ x) := by
          rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      _ = -(c • ∫ x : E, f x * ∂_{e} ψ x) := by rw [h1, smul_neg]
      _ = -∫ x : E, f x * ∂_{v} ψ x := by
          rw [← integral_smul]; congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          have hvx : ∂_{v} ψ x = c • ∂_{e} ψ x := by
            rw [hv_eq, SchwartzMap.lineDerivOp_apply_eq_fderiv,
              SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul]
          dsimp only; rw [hvx, Complex.real_smul, Complex.real_smul]; ring

/-- **Directional derivative on the Fourier side in $L^2$**: if $f, df \in L^2(E, \mathbb{C})$ and
$t \mapsto f(x + t v)$ has derivative $df(x)$ at $t = 0$ for every $x \in E$, then the $L^2$ Fourier
transform of $df$ equals $\xi \mapsto (2\pi i \langle \xi, v \rangle) (\mathcal{F}f)(\xi)$ almost
everywhere. -/
theorem coeFn_fourier_toLp_of_hasDerivAt_line {f df : E → ℂ} {v : E}
    (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) :
    ⇑(𝓕 (hdf₂.toLp df) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (2 * Real.pi * Complex.I * ⟪ξ, v⟫) *
        ⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hloc : LocallyIntegrable
      (fun ξ : E ↦ (2 * Real.pi * Complex.I * ⟪ξ, v⟫) *
        ⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ) volume :=
    ((Lp.memLp (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E))).locallyIntegrable
      (by norm_num)).continuous_mul (by fun_prop)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ ?_
  have htemp' :
      (fun ξ : E ↦ (2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))).HasTemperateGrowth := by fun_prop
  set ψ : 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))) φ
  have h3 : -∂_{v} (𝓕 φ) = 𝓕 ψ := by
    have hneg : -(∂_{v} (𝓕 φ)) =
        𝓕 ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) φ) := by
      rw [SchwartzMap.lineDerivOp_fourier_eq φ v, ← FourierTransform.fourier_neg,
        neg_smul, neg_neg]
    rw [hneg]; congr 1; ext ξ
    simp only [ψ, smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htemp',
      SchwartzMap.smulLeftCLM_apply_apply
        (show (inner ℝ · v : E → ℝ).HasTemperateGrowth by fun_prop), Complex.real_smul]
    ring
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  calc ∫ x : E, 𝓕 φ x • (hdf₂.toLp df) x
      = ∫ x : E, df x * 𝓕 φ x := integral_congr_ae (hdf₂.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx, smul_eq_mul, mul_comm])
    _ = -∫ x : E, f x * ∂_{v} (𝓕 φ) x :=
        integral_mul_eq_neg_integral_mul_lineDerivOp hf₂ hdf₂ hderiv (𝓕 φ)
    _ = ∫ x : E, 𝓕 ψ x • (hf₂.toLp f) x := by
        rw [← integral_neg]
        refine integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ ?_)
        have hpt : -(∂_{v} (𝓕 φ)) x = 𝓕 ψ x := congrFun (congrArg DFunLike.coe h3) x
        dsimp only; rw [hx, smul_eq_mul, ← mul_neg, hpt, mul_comm]
    _ = ((𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) ψ := by
        rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
          Lp.toTemperedDistribution_apply]
    _ = ∫ ξ : E, φ ξ • ((2 * Real.pi * Complex.I * ⟪ξ, v⟫) *
          ⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ) := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply htemp', smul_eq_mul]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_two_pi_I_inner_mul_sq (ξ v : E) (z : ℂ) :
    ‖(2 * Real.pi * Complex.I * ⟪ξ, v⟫) * z‖ ^ 2 = (2 * Real.pi) ^ 2 * (⟪ξ, v⟫ ^ 2 * ‖z‖ ^ 2) := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
  ring

/-- Frequency second-moment integrability along $v \in E$ for an $L^2$ function with
square-integrable directional derivative $\partial_v f = df$. -/
theorem integrable_inner_sq_mul_norm_fourierL2_sq_of_hasDerivAt_line {f df : E → ℂ} {v : E}
    (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) :
    Integrable (fun ξ : E ↦
      ⟪ξ, v⟫ ^ 2 * ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := by
  have hint_scaled : Integrable
      (fun ξ : E ↦ (2 * Real.pi) ^ 2 *
        (⟪ξ, v⟫ ^ 2 * ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2)) volume :=
    ((Lp.memLp (𝓕 (hdf₂.toLp df) : Lp ℂ 2 (volume : Measure E))).integrable_norm_pow
      two_ne_zero).congr ((coeFn_fourier_toLp_of_hasDerivAt_line hf₂ hdf₂ hderiv).mono fun ξ hξ ↦
        by dsimp only; rw [hξ, norm_two_pi_I_inner_mul_sq])
  have hpi : ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  exact (hint_scaled.const_mul ((2 * Real.pi) ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [← mul_assoc, hpi, one_mul])

/-- **$L^2$ directional derivative Plancherel identity**: if $f, df \in L^2(E, \mathbb{C})$ and
$t \mapsto f(x + t v)$ has derivative $df(x)$ at $t = 0$ for every $x \in E$, then
$\int_E \|df(x)\|^2\,\mathrm{d}x = (2\pi)^2 \int_E \langle \xi, v \rangle^2
\|(\mathcal{F}f)(\xi)\|^2\,\mathrm{d}\xi$. -/
theorem integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourierL2 {f df : E → ℂ} {v : E}
    (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) :
    ∫ x : E, ‖df x‖ ^ 2 = (2 * Real.pi) ^ 2 *
      ∫ ξ : E, ⟪ξ, v⟫ ^ 2 * ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have h1 : ∫ x : E, ‖df x‖ ^ 2 =
      ∫ ξ : E, ‖⇑(𝓕 (hdf₂.toLp df) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [← hdf₂.norm_toLp_sq, ← Lp.norm_fourier_eq (hdf₂.toLp df), Lp.integral_norm_sq_eq_norm_sq]
  rw [h1, ← integral_const_mul]
  exact integral_congr_ae ((coeFn_fourier_toLp_of_hasDerivAt_line hf₂ hdf₂ hderiv).mono fun ξ hξ ↦
    by dsimp only; rw [hξ, norm_two_pi_I_inner_mul_sq])

/-- Frequency second-moment integrability for the pointwise Fourier integral of an $L^1 \cap L^2$
function with square-integrable directional derivative $\partial_v f = df$. -/
theorem integrable_inner_sq_mul_norm_fourier_sq_of_hasDerivAt_line {f df : E → ℂ} {v : E}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) :
    Integrable (fun ξ : E ↦ ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) volume :=
  (integrable_inner_sq_mul_norm_fourierL2_sq_of_hasDerivAt_line hf₂ hdf₂ hderiv).congr
    ((hf₁.coeFn_fourier_toLp hf₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-- **$L^1 \cap L^2$ directional derivative Plancherel identity** for the pointwise Fourier
integral:
$\int_E \|df(x)\|^2\,\mathrm{d}x = (2\pi)^2 \int_E \langle \xi, v \rangle^2
\|\mathcal{F}f(\xi)\|^2\,\mathrm{d}\xi$. -/
theorem integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourier {f df : E → ℂ} {v : E}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df x) 0) :
    ∫ x : E, ‖df x‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∫ ξ : E, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  rw [integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourierL2 hf₂ hdf₂ hderiv]
  congr 1
  exact integral_congr_ae ((hf₁.coeFn_fourier_toLp hf₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-! ### Part 2: Full $L^2$ Directional Heisenberg–Pauli–Weyl Uncertainty Principle -/

private lemma memLp_shiftModulateL2 (x₀ ξ₀ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun y : E ↦ 𝐞 (-⟪y, ξ₀⟫) • f (y + x₀)) 2 volume := by
  have hf_shift : MemLp (fun y : E ↦ f (y + x₀)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume x₀)
  exact hf_shift.mono
    ((by fun_prop : Continuous fun y : E ↦ 𝐞 (-⟪y, ξ₀⟫)).aestronglyMeasurable.smul
      hf_shift.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private noncomputable def shiftModulateL2 (x₀ ξ₀ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  (memLp_shiftModulateL2 x₀ ξ₀ f).toLp _

private lemma coeFn_shiftModulateL2 (x₀ ξ₀ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(shiftModulateL2 x₀ ξ₀ f) =ᵐ[volume] fun y : E ↦ 𝐞 (-⟪y, ξ₀⟫) • f (y + x₀) :=
  (memLp_shiftModulateL2 x₀ ξ₀ f).coeFn_toLp

private lemma coeFn_fourier_shiftModulateL2 (x₀ ξ₀ : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (shiftModulateL2 x₀ ξ₀ f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun η : E ↦ 𝐞 ⟪x₀, η + ξ₀⟫ •
        ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀) := by
  have hF_shift : MemLp (fun η : E ↦ 𝐞 ⟪x₀, η + ξ₀⟫ •
      ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀)) 2 volume := by
    have hbase := (Lp.memLp (𝓕 f : Lp ℂ 2 (volume : Measure E))).comp_measurePreserving
      (measurePreserving_add_right volume ξ₀)
    exact hbase.mono
      ((by fun_prop : Continuous fun η : E ↦ 𝐞 ⟪x₀, η + ξ₀⟫).aestronglyMeasurable.smul
        hbase.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ (hF_shift.locallyIntegrable (by norm_num))
    fun φ ↦ ?_
  have hphase_temp' : (fun η : E ↦
      cexp (((⟪x₀, η + ξ₀⟫ * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  set ψ : 𝓢(E, ℂ) :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun η : E ↦ cexp (((⟪x₀, η + ξ₀⟫ * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
        φ).compSubConstCLM ℝ ξ₀
  have hψ_apply (ξ : E) : ψ ξ = 𝐞 ⟪x₀, ξ⟫ • φ (ξ - ξ₀) := by
    rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hphase_temp',
      sub_add_cancel, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, smul_eq_mul]
    congr 2; push_cast; ring
  have hFψ_apply (x : E) : 𝓕 ψ x = 𝐞 (-⟪x - x₀, ξ₀⟫) • 𝓕 φ (x - x₀) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
      show ∫ v : E, 𝐞 (-⟪v, x⟫) • ψ v = ∫ v : E, 𝐞 (-⟪v, x⟫) • (𝐞 ⟪x₀, v⟫ • φ (v - ξ₀)) from
        integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [hψ_apply]),
      ← integral_add_right_eq_self (μ := volume)
        (fun ξ : E ↦ 𝐞 (-⟪ξ, x⟫) • (𝐞 ⟪x₀, ξ⟫ • φ (ξ - ξ₀))) ξ₀,
      Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, ← smul_eq_mul, ← Circle.smul_def (𝐞 (-⟪x - x₀, ξ₀⟫)),
      smul_smul, smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm η x₀,
      real_inner_comm ξ₀ x]
    ring
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have hlhs : ∫ y : E, 𝓕 φ y • (shiftModulateL2 x₀ ξ₀ f) y = ∫ x : E, 𝓕 ψ x • f x := by
    calc ∫ y : E, 𝓕 φ y • (shiftModulateL2 x₀ ξ₀ f) y
        = ∫ y : E, (𝐞 (-⟪y, ξ₀⟫) • 𝓕 φ y) • f (y + x₀) := by
          refine integral_congr_ae ((coeFn_shiftModulateL2 x₀ ξ₀ f).mono fun y hy ↦ ?_)
          dsimp only at hy ⊢
          rw [hy, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
          ring
      _ = ∫ y : E, (𝐞 (-⟪y + x₀ - x₀, ξ₀⟫) • 𝓕 φ (y + x₀ - x₀)) • f (y + x₀) := by
          simp only [add_sub_cancel_right]
      _ = ∫ x : E, (𝐞 (-⟪x - x₀, ξ₀⟫) • 𝓕 φ (x - x₀)) • f x :=
          integral_add_right_eq_self (μ := volume)
            (fun x : E ↦ (𝐞 (-⟪x - x₀, ξ₀⟫) • 𝓕 φ (x - x₀)) • f x) x₀
      _ = ∫ x : E, 𝓕 ψ x • f x :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hFψ_apply x])
  rw [hlhs, ← Lp.toTemperedDistribution_apply, ← TemperedDistribution.fourier_apply,
    Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply,
    ← integral_add_right_eq_self (μ := volume)
      (fun ξ : E ↦ ψ ξ • ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ) ξ₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [hψ_apply (η + ξ₀), add_sub_cancel_right, smul_eq_mul, smul_eq_mul, Circle.smul_def,
    Circle.smul_def, smul_eq_mul, smul_eq_mul]
  ring

private theorem directional_heisenberg_centered_of_hasDerivAt_line {e : E} (he : ‖e‖ = 1)
    {f df : E → ℂ} (hf₂ : MemLp f 2 volume) (hdf₂ : MemLp df 2 volume)
    (hderiv : ∀ x : E, HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (df x) 0)
    (hx : Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) volume) :
    (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
          ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  have hderiv_prod : ∀ (y : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ ⟪s • e + y, e⟫ * ‖f (s • e + y)‖ ^ 2)
        (‖f (t • e + y)‖ ^ 2 +
          2 * ⟪t • e + y, e⟫ * (star (f (t • e + y)) * df (t • e + y)).re) t := fun y t ↦ by
    have hderiv_t : HasDerivAt (fun s : ℝ ↦ f (s • e + y)) (df (t • e + y)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      refine (((hderiv (t • e + y)).scomp_of_eq t hlin (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp)
      dsimp only [Function.comp_apply]; congr 1; rw [sub_smul]; abel
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪s • e + y, e⟫) 1 t := by
      have hlin := ((hasDerivAt_id t).mul_const (1 : ℝ)).add (hasDerivAt_const t ⟪y, e⟫)
      rw [mul_one, add_zero] at hlin
      exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [inner_add_left, inner_smul_left, he])
    have hre : HasDerivAt (fun s : ℝ ↦ (f (s • e + y)).re) (df (t • e + y)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv_t
    have him : HasDerivAt (fun s : ℝ ↦ (f (s • e + y)).im) (df (t • e + y)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hderiv_t
    have hnorm_sq : HasDerivAt (fun s : ℝ ↦ ‖f (s • e + y)‖ ^ 2)
        (2 * (star (f (t • e + y)) * df (t • e + y)).re) t :=
      (((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl)).congr_deriv (by
            simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)
    exact (h1.mul hnorm_sq).congr_deriv (by ring)
  have hint_f2 := hf₂.integrable_norm_pow two_ne_zero
  have hint_df2 := hdf₂.integrable_norm_pow two_ne_zero
  have hint_xf2 : Integrable (fun x : E ↦ ⟪x, e⟫ * ‖f x‖ ^ 2) volume := by
    refine ((hint_f2.add hx).const_mul (1 : ℝ)).mono'
      (((continuous_id.inner continuous_const).aestronglyMeasurable).mul
        (hf₂.aestronglyMeasurable.norm.pow 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    nlinarith [sq_nonneg (|⟪x, e⟫| - 1), sq_abs ⟪x, e⟫, sq_nonneg ‖f x‖]
  have hint_prod : Integrable (fun x : E ↦ |⟪x, e⟫| * ‖f x‖ * ‖df x‖) volume := by
    refine ((hx.add hint_df2).const_mul (1 / 2 : ℝ)).mono'
      ((((continuous_id.inner continuous_const).abs.aestronglyMeasurable).mul
        hf₂.aestronglyMeasurable.norm).mul hdf₂.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    have habs : (|⟪x, e⟫| * ‖f x‖) ^ 2 = ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (|⟪x, e⟫| * ‖f x‖ - ‖df x‖)]
  have hre_bound (x : E) : ‖⟪x, e⟫ * (star (f x) * df x).re‖ ≤ |⟪x, e⟫| * ‖f x‖ * ‖df x‖ := by
    rw [Real.norm_eq_abs, abs_mul]
    have hre : |(star (f x) * df x).re| ≤ ‖f x‖ * ‖df x‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    exact (mul_le_mul_of_nonneg_left hre (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have hint_ibp : Integrable (fun x : E ↦ ⟪x, e⟫ * (star (f x) * df x).re) volume :=
    hint_prod.mono' (((continuous_id.inner continuous_const).aestronglyMeasurable).mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((continuous_star.comp_aestronglyMeasurable hf₂.aestronglyMeasurable).mul
          hdf₂.aestronglyMeasurable))) (Filter.Eventually.of_forall hre_bound)
  have h2_int : Integrable (fun x : E ↦ 2 * ⟪x, e⟫ * (star (f x) * df x).re) volume := by
    simpa only [mul_assoc] using hint_ibp.const_mul (2 : ℝ)
  have hzero : ∫ x : E, (‖f x‖ ^ 2 + 2 * ⟪x, e⟫ * (star (f x) * df x).re) = 0 :=
    integral_eq_zero_of_hasDerivAt_along_unit he hint_xf2 (hint_f2.add h2_int) hderiv_prod
  rw [integral_add hint_f2 h2_int,
    show (∫ x : E, 2 * ⟪x, e⟫ * (star (f x) * df x).re) =
        2 * ∫ x : E, ⟪x, e⟫ * (star (f x) * df x).re by
      simp_rw [mul_assoc (2 : ℝ)]; exact integral_const_mul (2 : ℝ) _] at hzero
  have hmem_pos : MemLp (fun x : E ↦ ⟪x, e⟫ • f x) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_id.inner continuous_const : Continuous fun x : E ↦ ⟪x, e⟫).aestronglyMeasurable
        |>.smul hf₂.aestronglyMeasurable)).mpr
      (hx.congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply', id_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]))
  have hcs_int : ∫ x : E, |⟪x, e⟫| * ‖f x‖ * ‖df x‖ ≤
      Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt (∫ x : E, ‖df x‖ ^ 2) := by
    have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      hmem_pos
      (show MemLp df (ENNReal.ofReal 2) volume by rwa [show ENNReal.ofReal 2 = 2 by norm_num])
    refine (le_of_eq ?_).trans (hhold.trans_eq ?_)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; congr 1
      · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
      · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.rpow_two _)
  have hnorm_le : ∫ x : E, ‖f x‖ ^ 2 ≤
      2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt (∫ x : E, ‖df x‖ ^ 2) := by
    have habs_int : |∫ x : E, ⟪x, e⟫ * (star (f x) * df x).re| ≤
        ∫ x : E, |⟪x, e⟫| * ‖f x‖ * ‖df x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hint_prod (Filter.Eventually.of_forall hre_bound)
    calc ∫ x : E, ‖f x‖ ^ 2
        ≤ 2 * |∫ x : E, ⟪x, e⟫ * (star (f x) * df x).re| := by
          linarith [neg_le_abs (∫ x : E, ⟪x, e⟫ * (star (f x) * df x).re)]
      _ ≤ 2 * ∫ x : E, |⟪x, e⟫| * ‖f x‖ * ‖df x‖ := by gcongr
      _ ≤ 2 * (Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
            Real.sqrt (∫ x : E, ‖df x‖ ^ 2)) := by gcongr
      _ = 2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
            Real.sqrt (∫ x : E, ‖df x‖ ^ 2) := (mul_assoc _ _ _).symm
  calc (∫ x : E, ‖f x‖ ^ 2) ^ 2
      ≤ (2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ x : E, ‖df x‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hnorm_le 2
    _ = 4 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) * (∫ x : E, ‖df x‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        ring
    _ = 16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
          (∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
            ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
        rw [integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourierL2 hf₂ hdf₂ hderiv]
        ring

private lemma memLp_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : E → ℝ} (hk : Integrable k volume) {g : E → F} (hg : MemLp g 2 volume) :
    MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 2 volume :=
  hk.memLp_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg (by norm_num)

private lemma norm_toLp_convolution_prob_le {k : E → ℝ} (hk_nn : ∀ x, 0 ≤ k x)
    (hk_int : Integrable k volume) (hk1 : ∫ x : E, k x = 1) {g : E → ℝ}
    (hg : MemLp g 2 volume)
    (hconv : MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 2 volume) :
    ‖hconv.toLp _‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have hk_L1 : eLpNorm k 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk_int.aestronglyMeasurable,
      show ∫⁻ x : E, ‖k x‖ₑ = ENNReal.ofReal (∫ x : E, k x) by
        rw [ofReal_integral_eq_lintegral_ofReal hk_int (Filter.Eventually.of_forall hk_nn)]
        exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hk_nn x),
      hk1, ENNReal.ofReal_one]
  have hL : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
  have h1 := eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    hk_int.aestronglyMeasurable hg.aestronglyMeasurable (p := 2) (by norm_num)
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (h1.trans (by rw [hk_L1]; calc _ ≤ 1 * 1 * eLpNorm g 2 volume := by gcongr
      _ = _ := by simp))

private lemma hasDerivAt_convolution_bump (ρ : ContDiffBump (0 : E))
    (f : Lp ℂ 2 (volume : Measure E)) (e : E) :
    ∃ dh : E → ℂ, MemLp dh 2 volume ∧
      ∀ x : E, HasDerivAt
        (fun t : ℝ ↦
          (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)) (x + t • e))
        (dh x) 0 := by
  set k : E → ℝ := ρ.normed volume
  have hk_supp : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hk_cd : ContDiff ℝ ∞ k := ρ.contDiff_normed
  set dk : E → ℝ := fun y ↦ fderiv ℝ k y e
  have hdk_int : Integrable dk volume :=
    ((hk_cd.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hk_supp.fderiv ℝ).mono fun y hy hzero ↦
        hy (by simp [show fderiv ℝ k y = 0 by simpa [Function.mem_support] using hzero]))
  refine ⟨dk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ),
    memLp_convolution_lsmul hdk_int (Lp.memLp f), fun x ↦ ?_⟩
  have hf_loc := (Lp.memLp f).locallyIntegrable (by norm_num)
  have hfd := hk_supp.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (hk_cd.of_le (by simp)) hf_loc x
  have hc' : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hpt0 : x + (0 : ℝ) • e = x := by rw [zero_smul, add_zero]
  have hfd0 : HasFDerivAt (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ))
      ((fderiv ℝ k ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume]
        (f : E → ℂ)) x) (x + (0 : ℝ) • e) := by
    simpa [hpt0] using hfd
  refine (hfd0.comp_hasDerivAt 0 hc').congr_deriv ?_
  have hce : Integrable (fun t : E ↦
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E (fderiv ℝ k t) (f (x - t)))) volume :=
    (hk_supp.fderiv ℝ).convolutionExists_left _ (hk_cd.continuous_fderiv (by simp)) hf_loc x
  change (∫ t : E,
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E (fderiv ℝ k t) (f (x - t)))) e =
    ∫ t : E, dk t • f (x - t)
  rw [ContinuousLinearMap.integral_apply hce e]; rfl

private lemma spatial_moment_convolution_bump_le {e : E} (he : ‖e‖ = 1)
    (ρ : ContDiffBump (0 : E)) (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) volume) :
    let h : E → ℂ :=
      ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)
    Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖h x‖ ^ 2) volume ∧
      Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖h x‖ ^ 2) ≤
        Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) +
          ρ.rOut * Real.sqrt (∫ x : E, ‖f x‖ ^ 2) := by
  set k : E → ℝ := ρ.normed volume
  set h : E → ℂ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)
  set r : ℝ := ρ.rOut
  have hk_nn : ∀ t, 0 ≤ k t := fun t ↦ ρ.nonneg_normed t
  set u : E → ℝ := fun y ↦ |⟪y, e⟫| * ‖f y‖
  set v : E → ℝ := fun y ↦ ‖f y‖
  have hh_mem : MemLp h 2 volume := memLp_convolution_lsmul ρ.integrable_normed (Lp.memLp f)
  have hu_mem : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq (f := u)
      (((continuous_id.inner continuous_const).abs.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable f).norm)).mpr
      (hx.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only [u]; rw [mul_pow, sq_abs]))
  have hv_mem : MemLp v 2 volume := (Lp.memLp f).norm
  set U : E → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  set V : E → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hU_mem : MemLp U 2 volume := memLp_convolution_lsmul ρ.integrable_normed hu_mem
  have hV_mem : MemLp V 2 volume := memLp_convolution_lsmul ρ.integrable_normed hv_mem
  have hpt : ∀ x : E, |⟪x, e⟫| * ‖h x‖ ≤ U x + r * V x := fun x ↦ by
    have hint_u : Integrable (fun t : E ↦ k t * u (x - t)) volume :=
      ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed (hu_mem.locallyIntegrable (by norm_num)) x
    have hint_v : Integrable (fun t : E ↦ k t * v (x - t)) volume :=
      ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed (hv_mem.locallyIntegrable (by norm_num)) x
    have hstep1 : ‖h x‖ ≤ ∫ t : E, k t * ‖f (x - t)‖ :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ by simp [Real.norm_of_nonneg (hk_nn t)]))
    calc |⟪x, e⟫| * ‖h x‖
        ≤ |⟪x, e⟫| * ∫ t : E, k t * ‖f (x - t)‖ :=
          mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
      _ = ∫ t : E, |⟪x, e⟫| * (k t * ‖f (x - t)‖) := (integral_const_mul _ _).symm
      _ ≤ ∫ t : E, (k t * u (x - t) + r * (k t * v (x - t))) := by
          refine integral_mono (hint_v.const_mul |⟪x, e⟫|) (hint_u.add (hint_v.const_mul r))
            fun t ↦ ?_
          by_cases ht : k t = 0
          · simp [ht]
          · have htnorm : ‖t‖ ≤ r := by
              have hmem : t ∈ Metric.ball (0 : E) r := by
                rw [← ρ.support_normed_eq (μ := volume)]; exact ht
              rw [Metric.mem_ball, dist_zero_right] at hmem; exact hmem.le
            have htri : |⟪x, e⟫| ≤ |⟪x - t, e⟫| + r := by
              have hcs := abs_real_inner_le_norm t e
              rw [he, mul_one] at hcs
              rw [show ⟪x, e⟫ = ⟪x - t, e⟫ + ⟪t, e⟫ by rw [inner_sub_left]; ring]
              exact (abs_add_le _ _).trans (by linarith)
            dsimp only [u, v]; nlinarith [mul_nonneg (hk_nn t) (norm_nonneg (f (x - t)))]
      _ = U x + r * V x := by
          rw [integral_add hint_u (hint_v.const_mul r), integral_const_mul]; rfl
  have hUV_nn (x : E) : 0 ≤ U x + r * V x :=
    add_nonneg (integral_nonneg fun t ↦ mul_nonneg (ρ.nonneg_normed t) (by positivity))
      (mul_nonneg ρ.rOut_pos.le
        (integral_nonneg fun t ↦ mul_nonneg (ρ.nonneg_normed t) (norm_nonneg _)))
  have hmem_xh : MemLp (fun x : E ↦ |⟪x, e⟫| * ‖h x‖) 2 volume :=
    (hU_mem.add (hV_mem.const_mul r)).mono
      (((continuous_id.inner continuous_const).abs.aestronglyMeasurable).mul
        hh_mem.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hUV_nn x)]
        exact hpt x)
  refine ⟨(hmem_xh.integrable_norm_pow two_ne_zero).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (by positivity), mul_pow, sq_abs]), ?_⟩
  have hnorm_le : ‖hmem_xh.toLp _‖ ≤ ‖hU_mem.toLp U‖ + r * ‖hV_mem.toLp V‖ := by
    refine (Lp.norm_le_norm_of_ae_le (g := hU_mem.toLp U + r • hV_mem.toLp V) ?_).trans
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ρ.rOut_pos.le]))
    filter_upwards [hmem_xh.coeFn_toLp, Lp.coeFn_add (hU_mem.toLp U) (r • hV_mem.toLp V),
      hU_mem.coeFn_toLp, Lp.coeFn_smul r (hV_mem.toLp V), hV_mem.coeFn_toLp]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hUV_nn x)]
    exact hpt x
  have hsqrt_eq (g : E → ℝ) (hg : MemLp g 2 volume) :
      Real.sqrt (∫ x : E, g x ^ 2) = ‖hg.toLp g‖ := by
    rw [show ∫ x : E, g x ^ 2 = ‖hg.toLp g‖ ^ 2 by
      rw [hg.norm_toLp_sq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs]), Real.sqrt_sq (norm_nonneg _)]
  rw [show ∫ x : E, ⟪x, e⟫ ^ 2 * ‖h x‖ ^ 2 = ∫ x : E, (|⟪x, e⟫| * ‖h x‖) ^ 2 from
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_pow, sq_abs]),
    show ∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2 = ∫ x : E, u x ^ 2 from
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [u]; rw [mul_pow, sq_abs]),
    hsqrt_eq _ hmem_xh, hsqrt_eq u hu_mem, hsqrt_eq v hv_mem]
  calc ‖hmem_xh.toLp _‖ ≤ ‖hU_mem.toLp U‖ + r * ‖hV_mem.toLp V‖ := hnorm_le
    _ ≤ ‖hu_mem.toLp u‖ + r * ‖hv_mem.toLp v‖ := by
        have hpr := ρ.rOut_pos.le
        gcongr
        · exact norm_toLp_convolution_prob_le ρ.nonneg_normed ρ.integrable_normed ρ.integral_normed
            hu_mem hU_mem
        · exact norm_toLp_convolution_prob_le ρ.nonneg_normed ρ.integrable_normed ρ.integral_normed
            hv_mem hV_mem

private lemma freq_moment_convolution_bump_le (ρ : ContDiffBump (0 : E))
    (f : Lp ℂ 2 (volume : Measure E)) (e : E)
    (hξ : Integrable (fun ξ : E ↦ ⟪ξ, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume)
    (hh_mem : MemLp
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)) 2 volume) :
    ∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
        ‖⇑(𝓕 (hh_mem.toLp _) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 ≤
      ∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  set k : E → ℝ := ρ.normed volume
  set kc : E → ℂ := fun y ↦ ((k y : ℝ) : ℂ)
  have hkc_supp : HasCompactSupport kc := ρ.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hkc_cd : ContDiff ℝ ∞ kc := Complex.ofRealCLM.contDiff.comp ρ.contDiff_normed
  set σ : 𝓢(E, ℂ) := 𝓕 (hkc_supp.toSchwartzMap hkc_cd)
  have hσ_norm (ξ : E) : ‖σ ξ‖ ≤ 1 := by
    rw [SchwartzMap.fourier_coe]
    calc ‖𝓕 (hkc_supp.toSchwartzMap hkc_cd : E → ℂ) ξ‖
        ≤ ∫ y : E, ‖(hkc_supp.toSchwartzMap hkc_cd : E → ℂ) y‖ :=
          VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ = ∫ y : E, k y := integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            change ‖kc y‖ = k y
            rw [Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg_normed y)])
      _ = 1 := ρ.integral_normed
  have hT_eq : Lp.fourierMultiplierCLM ℂ (σ.toLp ∞ volume) f = hh_mem.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [σ.coeFn_fourierMultiplierCLM_toLp f, hh_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, FourierTransform.fourierInv_fourier_eq]
    change ∫ y : E, kc (x - y) • f y =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)) x
    rw [convolution_eq_swap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [kc, Complex.real_smul])
  have hF_ae : ⇑(𝓕 (hh_mem.toLp _) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ σ ξ * ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [← hT_eq, Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (σ.toLp ∞ volume) (𝓕 f),
      σ.coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  obtain ⟨dh, hdh_mem, hdh_deriv⟩ := hasDerivAt_convolution_bump ρ f e
  refine integral_mono_ae
    (integrable_inner_sq_mul_norm_fourierL2_sq_of_hasDerivAt_line hh_mem hdh_mem hdh_deriv) hξ ?_
  filter_upwards [hF_ae] with ξ hξ_eq
  rw [hξ_eq, norm_mul, mul_pow]
  have hle1 : ‖σ ξ‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hσ_norm ξ) 2
  nlinarith [mul_nonneg (sq_nonneg ⟪ξ, e⟫)
    (sq_nonneg ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖)]

private theorem directional_heisenberg_L2_centered {e : E} (he : ‖e‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ⟪ξ, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume) :
    (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
          ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let h : ℕ → E → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : E → ℂ)
  have hh_mem (n : ℕ) : MemLp (h n) 2 volume :=
    memLp_convolution_lsmul (φ n).integrable_normed (Lp.memLp f)
  set A : ℝ := ∫ x : E, ⟪x, e⟫ ^ 2 * ‖f x‖ ^ 2
  set B : ℝ := ∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2
  set M : ℝ := ∫ x : E, ‖f x‖ ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hineq_n (n : ℕ) :
      (∫ x : E, ‖h n x‖ ^ 2) ^ 2 ≤
        16 * Real.pi ^ 2 * (Real.sqrt A + (φ n).rOut * Real.sqrt M) ^ 2 * B := by
    obtain ⟨dh, hdh_mem, hdh_deriv⟩ := hasDerivAt_convolution_bump (φ n) f e
    obtain ⟨hx_n, hsqrt_n⟩ := spatial_moment_convolution_bump_le he (φ n) f hx
    have hx_n_le : ∫ x : E, ⟪x, e⟫ ^ 2 * ‖h n x‖ ^ 2 ≤
        (Real.sqrt A + (φ n).rOut * Real.sqrt M) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_n 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at hsq
    have hfreq_n := freq_moment_convolution_bump_le (φ n) f e hξ (hh_mem n)
    have h16pi_nn : 0 ≤ 16 * Real.pi ^ 2 := by positivity
    have hx_n_nn : 0 ≤ ∫ x : E, ⟪x, e⟫ ^ 2 * ‖h n x‖ ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    exact (directional_heisenberg_centered_of_hasDerivAt_line he (hh_mem n) hdh_mem hdh_deriv
      hx_n).trans (by gcongr)
  have hr_lim := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) zero_lt_one
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (∫ x : E, ‖h n x‖ ^ 2) ^ 2) atTop (𝓝 (M ^ 2)) :=
    (tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (Lp.memLp f) hh_mem
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top hr_lim
        (Lp.memLp f))).pow 2
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      16 * Real.pi ^ 2 * (Real.sqrt A + (φ n).rOut * Real.sqrt M) ^ 2 * B) atTop
      (𝓝 (16 * Real.pi ^ 2 * A * B)) := by
    have hsum : Tendsto (fun n : ℕ ↦ (Real.sqrt A + (φ n).rOut * Real.sqrt M) ^ 2) atTop (𝓝 A) := by
      simpa only [zero_mul, add_zero, Real.sq_sqrt hA_nn] using
        ((tendsto_const_nhds (x := Real.sqrt A)).add (hr_lim.mul_const (Real.sqrt M))).pow 2
    exact (tendsto_const_nhds.mul hsum).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hineq_n

/-- **Directional Heisenberg–Pauli–Weyl uncertainty inequality on $L^2(E, \mathbb{C})$**: for
every unit vector $e \in E$ ($\|e\| = 1$), all centers $x_0, \xi_0 \in E$, and every
$f \in L^2(E, \mathbb{C})$ with finite spatial and frequency second moments along $e$,
$\bigl(\int_E \|f(x)\|^2\,\mathrm{d}x\bigr)^2 \le 16\pi^2 \bigl(\int_E \langle x - x_0, e \rangle^2
\|f(x)\|^2\,\mathrm{d}x\bigr)\bigl(\int_E \langle \xi - \xi_0, e \rangle^2
\|(\mathcal{F}f)(\xi)\|^2\,\mathrm{d}\xi\bigr)$. -/
theorem directional_heisenberg_uncertainty_L2 {e : E} (he : ‖e‖ = 1) (x₀ ξ₀ : E)
    (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume) :
    (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 *
          ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  set g : Lp ℂ 2 (volume : Measure E) := shiftModulateL2 x₀ ξ₀ f
  have hg_norm : (fun y : E ↦ ‖g y‖ ^ 2) =ᵐ[volume] fun y : E ↦ ‖f (y + x₀)‖ ^ 2 :=
    (coeFn_shiftModulateL2 x₀ ξ₀ f).mono fun y hy ↦ by dsimp only; rw [hy, Circle.norm_smul]
  have hFg_norm : (fun η : E ↦ ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) =ᵐ[volume]
      fun η : E ↦ ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀)‖ ^ 2 :=
    (coeFn_fourier_shiftModulateL2 x₀ ξ₀ f).mono fun η hη ↦ by
      dsimp only; rw [hη, Circle.norm_smul]
  have hg_L2 : ∫ y : E, ‖g y‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    (integral_congr_ae hg_norm).trans (integral_add_right_eq_self (fun x : E ↦ ‖f x‖ ^ 2) x₀)
  have hg_pos_int : Integrable (fun y : E ↦ ⟪y, e⟫ ^ 2 * ‖g y‖ ^ 2) volume :=
    (by simpa only [add_sub_cancel_right] using hx.comp_add_right x₀ :
      Integrable (fun y : E ↦ ⟪y, e⟫ ^ 2 * ‖f (y + x₀)‖ ^ 2) volume).congr
      (hg_norm.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hg_freq_int : Integrable (fun η : E ↦ ⟪η, e⟫ ^ 2 *
      ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2) volume :=
    (by simpa only [add_sub_cancel_right] using hξ.comp_add_right ξ₀ :
      Integrable (fun η : E ↦ ⟪η, e⟫ ^ 2 *
        ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀)‖ ^ 2) volume).congr
      (hFg_norm.symm.mono fun η hη ↦ by dsimp only at hη ⊢; rw [hη])
  have hg_pos : ∫ y : E, ⟪y, e⟫ ^ 2 * ‖g y‖ ^ 2 = ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2 :=
    calc ∫ y : E, ⟪y, e⟫ ^ 2 * ‖g y‖ ^ 2
        = ∫ y : E, ⟪y, e⟫ ^ 2 * ‖f (y + x₀)‖ ^ 2 :=
          integral_congr_ae (hg_norm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
      _ = ∫ y : E, ⟪y + x₀ - x₀, e⟫ ^ 2 * ‖f (y + x₀)‖ ^ 2 := by simp only [add_sub_cancel_right]
      _ = ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2 :=
          integral_add_right_eq_self (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) x₀
  have hg_freq : ∫ η : E, ⟪η, e⟫ ^ 2 * ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2 =
      ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
    calc ∫ η : E, ⟪η, e⟫ ^ 2 * ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2
        = ∫ η : E, ⟪η, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀)‖ ^ 2 :=
          integral_congr_ae (hFg_norm.mono fun η hη ↦ by dsimp only at hη ⊢; rw [hη])
      _ = ∫ η : E, ⟪η + ξ₀ - ξ₀, e⟫ ^ 2 *
            ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) (η + ξ₀)‖ ^ 2 := by
          simp only [add_sub_cancel_right]
      _ = ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 :=
          integral_add_right_eq_self
            (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) ξ₀
  have hcent := directional_heisenberg_L2_centered he g hg_pos_int hg_freq_int
  rwa [hg_L2, hg_pos, hg_freq] at hcent

/-- **Square-root form of the $L^2$ directional Heisenberg–Pauli–Weyl uncertainty inequality**:
$\frac{1}{4\pi} \int_E \|f(x)\|^2\,\mathrm{d}x \le
\bigl(\int_E \langle x - x_0, e \rangle^2 \|f(x)\|^2\,\mathrm{d}x\bigr)^{1/2}
\bigl(\int_E \langle \xi - \xi_0, e \rangle^2 \|(\mathcal{F}f)(\xi)\|^2\,\mathrm{d}\xi\bigr)^{1/2}$.
-/
theorem sqrt_directional_heisenberg_uncertainty_L2 {e : E} (he : ‖e‖ = 1) (x₀ ξ₀ : E)
    (f : Lp ℂ 2 (volume : Measure E))
    (hx : Integrable (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume) :
    1 / (4 * Real.pi) * (∫ x : E, ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 *
          ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  set A : ℝ := ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2
  set B : ℝ := ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hdir := directional_heisenberg_uncertainty_L2 he x₀ ξ₀ f hx hξ
  rw [show 16 * Real.pi ^ 2 * A * B = (4 * Real.pi * (Real.sqrt A * Real.sqrt B)) ^ 2 by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring] at hdir
  have hsqrt := Real.sqrt_le_sqrt hdir
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hsqrt

private lemma eq_zero_of_lintegral_inner_sub_sq_eq_zero {e : E} (he : ‖e‖ = 1) (c : E)
    (g : Lp ℂ 2 (volume : Measure E))
    (hg0 : ∫⁻ x : E, ENNReal.ofReal (⟪x - c, e⟫ ^ 2 * ‖g x‖ ^ 2) = 0) :
    g = 0 := by
  have hmeas_g : AEStronglyMeasurable (fun x : E ↦ ⟪x - c, e⟫ ^ 2 * ‖g x‖ ^ 2) volume :=
    ((((continuous_id.sub continuous_const).inner continuous_const).pow 2).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable g).norm.pow 2)
  have hae := (lintegral_eq_zero_iff' hmeas_g.aemeasurable.ennreal_ofReal).mp hg0
  have hplane_null : volume {x : E | ⟪x - c, e⟫ = 0} = 0 := by
    have hsub : {x : E | ⟪x - c, e⟫ = 0} =
        (fun x : E ↦ x - c) ⁻¹' (Submodule.span ℝ ({e} : Set E))ᗮ := by
      ext x; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [hsub, (measurePreserving_sub_right (volume : Measure E) c).measure_preimage
      (Submodule.span ℝ ({e}
        : Set E))ᗮ.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    refine Measure.addHaar_submodule volume (Submodule.span ℝ ({e} : Set E))ᗮ fun htop ↦ ?_
    have h0 : ⟪e, e⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop.symm ▸ Submodule.mem_top)
    rw [real_inner_self_eq_norm_sq, he, one_pow] at h0
    exact one_ne_zero h0
  have hne0 : ∀ᵐ x : E ∂volume, ⟪x - c, e⟫ ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hplane_null
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hae, hne0] with x hx0 hxne
  rcases mul_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx0) (by positivity)) with h1 | h2
  · exact absurd (sq_eq_zero_iff.mp h1) hxne
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- **Unconditional `ℝ≥0∞` directional Heisenberg–Pauli–Weyl uncertainty inequality on
$L^2(E, \mathbb{C})$**: requires no moment-integrability hypotheses, interpreting infinite second
moments as `⊤` in `ℝ≥0∞`. -/
theorem lintegral_directional_heisenberg_uncertainty_L2 {e : E} (he : ‖e‖ = 1) (x₀ ξ₀ : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ x : E, ENNReal.ofReal (‖f x‖ ^ 2)) ^ 2 ≤
      ENNReal.ofReal (16 * Real.pi ^ 2) *
        (∫⁻ x : E, ENNReal.ofReal (⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2)) *
        (∫⁻ ξ : E, ENNReal.ofReal (⟪ξ - ξ₀, e⟫ ^ 2 *
          ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2)) := by
  set A : ℝ≥0∞ := ∫⁻ x : E, ENNReal.ofReal (⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2)
  set B : ℝ≥0∞ := ∫⁻ ξ : E, ENNReal.ofReal (⟪ξ - ξ₀, e⟫ ^ 2 *
    ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2)
  have h16pi_ne : ENNReal.ofReal (16 * Real.pi ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [sq_pos_of_pos Real.pi_pos]
  have hzero_mass (hf_zero : f = 0) : ∫⁻ x : E, ENNReal.ofReal (‖f x‖ ^ 2) = 0 := by
    refine (lintegral_eq_zero_iff'
      (((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable.ennreal_ofReal)).mpr ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx0
    simp only [hf_zero, Pi.pow_apply, Pi.zero_apply]
    rw [hx0, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  by_cases hf0 : ∫⁻ x : E, ENNReal.ofReal (‖f x‖ ^ 2) = 0
  · rw [hf0, zero_pow two_ne_zero]; exact zero_le
  by_cases hA_top : A = ⊤
  · have hB_ne0 : B ≠ 0 := fun hB0 ↦ by
      have hF0 := eq_zero_of_lintegral_inner_sub_sq_eq_zero he ξ₀ (𝓕 f) hB0
      have hnorm := Lp.norm_fourier_eq f
      rw [hF0, norm_zero] at hnorm
      exact hf0 (hzero_mass (norm_eq_zero.mp hnorm.symm))
    rw [hA_top, ENNReal.mul_top h16pi_ne, ENNReal.top_mul hB_ne0]; exact le_top
  by_cases hB_top : B = ⊤
  · have hA_ne0 : A ≠ 0 := fun hA0 ↦
      hf0 (hzero_mass (eq_zero_of_lintegral_inner_sub_sq_eq_zero he x₀ f hA0))
    rw [hB_top, ENNReal.mul_top (mul_ne_zero h16pi_ne hA_ne0)]; exact le_top
  have hx : Integrable (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) volume :=
    ⟨((((continuous_id.sub continuous_const).inner continuous_const).pow 2).aestronglyMeasurable)
        |>.mul ((Lp.aestronglyMeasurable f).norm.pow 2), by
      rw [HasFiniteIntegral, show ∫⁻ x : E, ‖⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2‖ₑ = A from
        lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (by positivity)]
      exact Ne.lt_top hA_top⟩
  have hξ : Integrable (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    ⟨((((continuous_id.sub continuous_const).inner continuous_const).pow 2).aestronglyMeasurable)
        |>.mul ((Lp.aestronglyMeasurable (𝓕 f : Lp ℂ 2 (volume : Measure E))).norm.pow 2), by
      rw [HasFiniteIntegral, show ∫⁻ ξ : E, ‖⟪ξ - ξ₀, e⟫ ^ 2 *
          ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2‖ₑ = B from
        lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (by positivity)]
      exact Ne.lt_top hB_top⟩
  have hA_eq : A = ENNReal.ofReal (∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hx
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  have hB_eq : B = ENNReal.ofReal (∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 *
      ‖⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hξ
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  rw [(ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm,
      hA_eq, hB_eq, ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))]
  exact ENNReal.ofReal_le_ofReal (directional_heisenberg_uncertainty_L2 he x₀ ξ₀ f hx hξ)

/-- **Function-level $L^1 \cap L^2$ directional Heisenberg–Pauli–Weyl uncertainty inequality**:
for any $f \in L^1(E, \mathbb{C}) \cap L^2(E, \mathbb{C})$ with finite spatial and frequency
second moments along a unit vector $e$,
$\bigl(\int_E \|f(x)\|^2\,\mathrm{d}x\bigr)^2 \le 16\pi^2 \bigl(\int_E \langle x - x_0, e \rangle^2
\|f(x)\|^2\,\mathrm{d}x\bigr)\bigl(\int_E \langle \xi - \xi_0, e \rangle^2
\|\mathcal{F}f(\xi)\|^2\,\mathrm{d}\xi\bigr)$. -/
theorem directional_heisenberg_uncertainty_of_integrable {e : E} (he : ‖e‖ = 1) (x₀ ξ₀ : E)
    {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hx : Integrable (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) volume) :
    (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  have hdir := directional_heisenberg_uncertainty_L2 he x₀ ξ₀ (hf₂.toLp f)
    (hx.congr (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h]))
    (hξ.congr ((hf₁.coeFn_fourier_toLp hf₂).mono fun _ h ↦ by dsimp only; rw [h]))
  have h1 : ∫ x : E, ‖(hf₂.toLp f) x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have h2 : ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖(hf₂.toLp f) x‖ ^ 2 =
      ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
  have h3 : ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 *
        ‖⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 :=
    integral_congr_ae ((hf₁.coeFn_fourier_toLp hf₂).mono fun _ h ↦ by dsimp only; rw [h])
  rwa [h1, h2, h3] at hdir

/-- **Non-vacuity and exact Gaussian saturation witness on $L^2(E, \mathbb{C})$**: for every
$a > 0$ and unit vector $e \in E$ ($\|e\| = 1$), the $L^2$ class of the centered Gaussian
$g_a(x) = e^{-a \|x\|^2}$ has strictly positive $L^2$ mass and saturates
`MeasureTheory.directional_heisenberg_uncertainty_L2` at $x_0 = \xi_0 = 0$. -/
theorem directional_heisenberg_eq_gaussian_L2 {a : ℝ} (ha : 0 < a) {e : E} (he : ‖e‖ = 1) :
    let g : Lp ℂ 2 (volume : Measure E) :=
      (SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).toLp 2
    0 < ∫ x : E, ‖g x‖ ^ 2 ∧
    (∫ x : E, ‖g x‖ ^ 2) ^ 2 =
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
          ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) := by
  set gs : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)
  set g : Lp ℂ 2 (volume : Measure E) := gs.toLp 2 volume
  have h1 : ∫ x : E, ‖g x‖ ^ 2 = ∫ x : E, ‖gs x‖ ^ 2 :=
    integral_congr_ae ((gs.coeFn_toLp (p := 2) two_ne_zero volume).mono fun _ h ↦ by
      dsimp only; rw [h])
  have h2 : ∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2 = ∫ x : E, ⟪x, e⟫ ^ 2 * ‖gs x‖ ^ 2 :=
    integral_congr_ae ((gs.coeFn_toLp (p := 2) two_ne_zero volume).mono fun _ h ↦ by
      dsimp only; rw [h])
  have h3 : ∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖⇑(𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      ∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖𝓕 gs ξ‖ ^ 2 := by
    rw [show (𝓕 g : Lp ℂ 2 (volume : Measure E)) = (𝓕 gs).toLp 2 volume from
      SchwartzMap.toLp_fourier_eq gs]
    exact integral_congr_ae (((𝓕 gs).coeFn_toLp (p := 2) two_ne_zero volume).mono fun _ h ↦ by
      dsimp only; rw [h])
  exact ⟨h1 ▸ SchwartzMap.integral_norm_gaussian_sq_pos ha,
    by rw [h1, h2, h3]; exact SchwartzMap.directional_heisenberg_eq_gaussian ha he⟩

end MeasureTheory
