module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier–Plancherel Characterization of Whole-Space $H^1(E)$

On a finite-dimensional real inner product space $E$ equipped with Lebesgue measure (`volume`),
this module develops the Hilbert-space and Fourier–Plancherel theory of the whole-space Sobolev
space `W1p (volume : Measure E) ⊤ 2` ($H^1(E) = W^{1,2}(E)$).

Building on `TauCeti.Analysis.Sobolev.W1p.Basic`, `TauCeti.Analysis.Sobolev.W1p.Density`,
`PaperLib.Analysis.Fourier.BochnerPlancherel`,
`TauCeti.Analysis.Distribution.TemperedDistribution.Lp`, `Mathlib.Analysis.Distribution.Sobolev`,
and `TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian`, we establish:

1. **Hilbert inner product on `W1p`**: the explicit integral identity
   `⟪u, v⟫_ℝ = ∫ x in Ω, u x * v x ∂μ + ∫ x in Ω, ⟪∇u x, ∇v x⟫_ℝ ∂μ` on arbitrary open
   domains (`W1p.inner_eq_setIntegral`) and on the whole space (`W1p.inner_eq_integral`).
2. **Complex $L^2(E; \mathbb{C})$ embeddings**: continuous real-linear maps
   `W1p.toComplexLpL` and `W1p.dirDerivComplexLpL v` embedding the value and directional weak
   derivatives into `Lp ℂ 2 (volume : Measure E)`.
3. **Distributional and angular-frequency Bochner–Fourier identities**: density of test functions on
   `W1p volume ⊤ 2` identifies the tempered distributional directional derivative
   `∂_{v} (W1p.toComplexLp u : 𝓢'(E, ℂ))` with `(W1p.dirDerivComplexLp u v : 𝓢'(E, ℂ))`,
   yielding the angular-frequency multiplier law
   `Φ_B(⟨v, ∇u⟩)(ξ) = i ⟨ξ, v⟩ Φ_B(u)(ξ)` a.e. and exact Plancherel / Parseval integral
   identities with weights `‖ξ‖²` and `1 + ‖ξ‖²` via an orthonormal basis of $E$, as well as
   `TemperedDistribution.MemSobolev 1 2` membership.
4. **Schwartz real embedding and Helmholtz–Riesz Fourier symbol**: the continuous linear embedding
   `SchwartzMap.realToW1p : 𝓢(E, ℝ) →L[ℝ] W1p volume ⊤ 2` and the exact Fourier multiplier
   symbol `‖ξ‖² / (1 + ‖ξ‖²)` characterizing solutions of `⟪y, φ⟫_{H^1} = ⟪∇u, ∇φ⟫_{L^2}`.
5. **Non-vacuity and sharpness witnesses**: the real standard Gaussian `x ↦ exp(-x² / 2)` as a
   nonzero fixed-point witness in `H^1(ℝ)` with strictly positive gradient energy, and the
   indicator `1_{(0, 1)}` as a sharpness witness in `L²(ℝ) \ H¹(ℝ)`.

## Main declarations

* `TauCeti.W1p.inner_eq_setIntegral`, `TauCeti.W1p.inner_eq_integral`
* `TauCeti.W1p.toComplexLpL`, `TauCeti.W1p.toComplexLp`, `TauCeti.W1p.toComplexLpL_def`,
  `TauCeti.W1p.toComplexLp_def`, `TauCeti.W1p.toComplexLpL_apply`,
  `TauCeti.W1p.coeFn_toComplexLp_ae`, `TauCeti.W1p.norm_toComplexLp`,
  `TauCeti.W1p.inner_toComplexLp`
* `TauCeti.W1p.dirDerivComplexLpL`, `TauCeti.W1p.dirDerivComplexLp`,
  `TauCeti.W1p.dirDerivComplexLpL_def`, `TauCeti.W1p.dirDerivComplexLp_def`,
  `TauCeti.W1p.dirDerivComplexLpL_apply`, `TauCeti.W1p.coeFn_dirDerivComplexLp_ae`,
  `TauCeti.W1p.norm_dirDerivComplexLp_le`
* `TauCeti.W1p.lineDerivOp_toTemperedDistribution_toComplexLp`,
  `TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae`,
  `TauCeti.W1p.integrable_norm_sq_mul_norm_sq_bochnerFourier`,
  `TauCeti.W1p.integral_norm_sq_mul_norm_sq_bochnerFourier`,
  `TauCeti.W1p.integral_one_add_norm_sq_mul_norm_sq_bochnerFourier`,
  `TauCeti.W1p.integrable_norm_sq_mul_inner_bochnerFourier`,
  `TauCeti.W1p.integral_norm_sq_mul_inner_bochnerFourier`,
  `TauCeti.W1p.integral_one_add_norm_sq_mul_inner_bochnerFourier`,
  `TauCeti.W1p.memSobolev_one_toComplexLp`
* `SchwartzMap.realToW1p`, `SchwartzMap.value_realToW1p`, `SchwartzMap.gradient_realToW1p`,
  `SchwartzMap.coeFn_value_realToW1p_ae`, `SchwartzMap.coeFn_gradient_realToW1p_ae`,
  `SchwartzMap.toComplexLp_realToW1p_ae`,
  `TauCeti.W1p.bochnerPlancherelEquiv_eq_mul_of_forall_inner_eq_gradient`
* `TauCeti.W1p.gaussianReal`, `TauCeti.W1p.coeFn_value_gaussianReal_ae`,
  `TauCeti.W1p.coeFn_gradient_gaussianReal_ae`, `TauCeti.W1p.gaussianReal_ne_zero`,
  `TauCeti.W1p.norm_gradient_gaussianReal_sq_pos`,
  `TauCeti.W1p.bochnerPlancherelEquiv_toComplexLp_gaussianReal_ae`,
  `TauCeti.W1p.integral_norm_sq_mul_exp_neg_sq`,
  `TauCeti.W1p.memLp_two_indicator_Ioo`, `TauCeti.W1p.not_exists_w1p_value_ae_indicator_Ioo`,
  `TauCeti.W1p.exists_memLp_two_not_exists_w1p_value_ae`

## References

* Ryo Ikehata, Xiaoyan Li, *$L^2$-growth property for wave equations with higher derivative
  terms*, arXiv:2307.13329 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal FourierTransform Gradient
  InnerProductSpace LineDeriv Real SchwartzMap Topology

namespace TauCeti

/-! ### Hilbert inner product on `W1p` -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- Explicit integral formula for the Hilbert inner product on `W^{1,2}(Ω, μ)`:
`⟪u, v⟫_ℝ = ∫ x in Ω, u x * v x ∂μ + ∫ x in Ω, ⟪∇u x, ∇v x⟫_ℝ ∂μ`. -/
theorem W1p.inner_eq_setIntegral (u v : W1p mu Omega 2) :
    ⟪u, v⟫_ℝ =
      (∫ x in Omega, W1p.value u x * W1p.value v x ∂mu) +
        ∫ x in Omega, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
  rw [W1p.inner_eq_inner_value_add_inner_gradient, W1p.inner_value_eq_setIntegral, L2.inner_def]

end InnerProduct

section WholeSpaceInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma restrict_top_volume_eq :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma setIntegral_top_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) : ∫ x in ((⊤ : Opens E) : Set E), f x = ∫ x : E, f x := by
  simp only [Opens.coe_top, setIntegral_univ]

/-- Explicit whole-space integral formula for the Hilbert inner product on `H^1(E) = W^{1,2}(E)`:
`⟪u, v⟫_ℝ = ∫ x, u x * v x + ∫ x, ⟪∇u x, ∇v x⟫_ℝ`. -/
theorem W1p.inner_eq_integral (u v : W1p (volume : Measure E) ⊤ 2) :
    ⟪u, v⟫_ℝ =
      (∫ x : E, W1p.value u x * W1p.value v x) +
        ∫ x : E, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [W1p.inner_eq_setIntegral, setIntegral_top_eq, setIntegral_top_eq]

end WholeSpaceInner

/-! ### Complex $L^2(E; \mathbb{C})$ embeddings of whole-space `W1p volume ⊤ 2` -/

section ComplexEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous real-linear embedding `W^{1,2}(E) →L[ℝ] L²(E; ℂ)` sending `u` to the complexified
`L²` representative of `W1p.value u`. -/
def W1p.toComplexLpL :
    W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp
    ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (restrict_top_volume_eq (E := E))).toLinearIsometry.toContinuousLinearMap.comp
      W1p.value)

/-- Definitional unfolding of `TauCeti.W1p.toComplexLpL`. -/
theorem W1p.toComplexLpL_def :
    W1p.toComplexLpL (E := E) =
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp
        ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          (by rw [Opens.coe_top, Measure.restrict_univ] :
            (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E))
          ).toLinearIsometry.toContinuousLinearMap.comp
          W1p.value) := by
  unfold W1p.toComplexLpL
  rfl

/-- Complexified `L²(E; ℂ)` embedding of a whole-space `W^{1,2}(E)` Sobolev function. -/
def W1p.toComplexLp (u : W1p (volume : Measure E) ⊤ 2) : Lp ℂ 2 (volume : Measure E) :=
  W1p.toComplexLpL u

/-- Definitional unfolding of `TauCeti.W1p.toComplexLp`. -/
theorem W1p.toComplexLp_def (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLp u = W1p.toComplexLpL u := by
  unfold W1p.toComplexLp
  rfl

/-- Evaluation of `W1p.toComplexLpL` yields `W1p.toComplexLp`. -/
@[simp↓, grind =]
theorem W1p.toComplexLpL_apply (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLpL u = W1p.toComplexLp u := by
  unfold W1p.toComplexLp
  rfl

@[simp↓]
theorem W1p.toComplexLp_zero :
    W1p.toComplexLp (0 : W1p (volume : Measure E) ⊤ 2) = 0 :=
  map_zero W1p.toComplexLpL

@[simp↓]
theorem W1p.toComplexLp_add (u w : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLp (u + w) = W1p.toComplexLp u + W1p.toComplexLp w :=
  map_add W1p.toComplexLpL u w

@[simp↓]
theorem W1p.toComplexLp_neg (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLp (-u) = -W1p.toComplexLp u :=
  map_neg W1p.toComplexLpL u

@[simp↓]
theorem W1p.toComplexLp_sub (u w : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLp (u - w) = W1p.toComplexLp u - W1p.toComplexLp w :=
  map_sub W1p.toComplexLpL u w

@[simp↓]
theorem W1p.toComplexLp_smul (c : ℝ) (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.toComplexLp (c • u) = c • W1p.toComplexLp u :=
  map_smul W1p.toComplexLpL c u

/-- Almost-everywhere representative of `W1p.toComplexLp u`: `x ↦ (W1p.value u x : ℂ)`. -/
theorem W1p.coeFn_toComplexLp_ae (u : W1p (volume : Measure E) ⊤ 2) :
    (⇑(W1p.toComplexLp u) : E → ℂ) =ᵐ[volume] fun x ↦ (W1p.value u x : ℂ) := by
  rw [W1p.toComplexLp_def, W1p.toComplexLpL_def, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (restrict_top_volume_eq (E := E)) (W1p.value u))]
    with x hx
  rw [hx, Complex.ofRealCLM_apply, coeFn_castLpₗᵢ]

/-- The `L²(E; ℂ)` norm of `W1p.toComplexLp u` equals the `L²(E; ℝ)` norm of `W1p.value u`. -/
theorem W1p.norm_toComplexLp (u : W1p (volume : Measure E) ⊤ 2) :
    ‖W1p.toComplexLp u‖ = ‖W1p.value u‖ := by
  have hnorm_sq : ‖W1p.toComplexLp u‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.toComplexLp u),
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u), setIntegral_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coeFn_toComplexLp_ae u] with x hx
    rw [hx, Complex.norm_real]
  have h1 : 0 ≤ ‖W1p.toComplexLp u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖W1p.value u‖ := norm_nonneg _
  nlinarith

/-- The complex `L²` inner product of `W1p.toComplexLp u` and `W1p.toComplexLp w` equals the
complexified real `L²` inner product of `W1p.value u` and `W1p.value w`. -/
theorem W1p.inner_toComplexLp (u w : W1p (volume : Measure E) ⊤ 2) :
    ⟪W1p.toComplexLp u, W1p.toComplexLp w⟫_ℂ = (⟪W1p.value u, W1p.value w⟫_ℝ : ℂ) := by
  rw [L2.inner_def, W1p.inner_value_eq_setIntegral, setIntegral_top_eq,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [W1p.coeFn_toComplexLp_ae u, W1p.coeFn_toComplexLp_ae w] with x hu hw
  rw [hu, hw, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

/-- Continuous real-linear directional weak-derivative map
`W^{1,2}(E) →L[ℝ] L²(E; ℂ)` in direction `v : E`, representing `x ↦ (⟪v, ∇u x⟫_ℝ : ℂ)`. -/
def W1p.dirDerivComplexLpL (v : E) :
    W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  ((Complex.ofRealCLM.comp (innerSL ℝ v)).compLpL 2 (volume : Measure E)).comp
    ((castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2)
      (restrict_top_volume_eq (E := E))).toLinearIsometry.toContinuousLinearMap.comp
      W1p.gradient)

/-- Definitional unfolding of `TauCeti.W1p.dirDerivComplexLpL`. -/
theorem W1p.dirDerivComplexLpL_def (v : E) :
    W1p.dirDerivComplexLpL v =
      ((Complex.ofRealCLM.comp (innerSL ℝ v)).compLpL 2 (volume : Measure E)).comp
        ((castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2)
          (by rw [Opens.coe_top, Measure.restrict_univ] :
            (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E))
          ).toLinearIsometry.toContinuousLinearMap.comp
          W1p.gradient) := by
  unfold W1p.dirDerivComplexLpL
  rfl

/-- Complexified `L²(E; ℂ)` directional weak derivative of `u ∈ W^{1,2}(E)` along `v : E`,
representing `x ↦ (⟪v, W1p.gradient u x⟫_ℝ : ℂ)`. -/
def W1p.dirDerivComplexLp (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    Lp ℂ 2 (volume : Measure E) :=
  W1p.dirDerivComplexLpL v u

/-- Definitional unfolding of `TauCeti.W1p.dirDerivComplexLp`. -/
theorem W1p.dirDerivComplexLp_def (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    W1p.dirDerivComplexLp u v = W1p.dirDerivComplexLpL v u := by
  unfold W1p.dirDerivComplexLp
  rfl

/-- Evaluation of `W1p.dirDerivComplexLpL` yields `W1p.dirDerivComplexLp`. -/
@[simp↓, grind =]
theorem W1p.dirDerivComplexLpL_apply (v : E) (u : W1p (volume : Measure E) ⊤ 2) :
    W1p.dirDerivComplexLpL v u = W1p.dirDerivComplexLp u v := by
  unfold W1p.dirDerivComplexLp
  rfl

/-- Almost-everywhere representative of `W1p.dirDerivComplexLp u v`:
`x ↦ (⟪v, W1p.gradient u x⟫_ℝ : ℂ)`. -/
theorem W1p.coeFn_dirDerivComplexLp_ae (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    (⇑(W1p.dirDerivComplexLp u v) : E → ℂ) =ᵐ[volume]
      fun x ↦ (⟪v, W1p.gradient u x⟫_ℝ : ℂ) := by
  rw [W1p.dirDerivComplexLp_def, W1p.dirDerivComplexLpL_def, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  filter_upwards [(Complex.ofRealCLM.comp (innerSL ℝ v)).coeFn_compLpL
    (castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2) (restrict_top_volume_eq (E := E)) (W1p.gradient u))]
    with x hx
  rw [hx, comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, coeFn_castLpₗᵢ]

/-- Norm bound on the directional derivative in `L²(E; ℂ)`:
`‖W1p.dirDerivComplexLp u v‖ ≤ ‖v‖ * ‖W1p.gradient u‖`. -/
theorem W1p.norm_dirDerivComplexLp_le (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    ‖W1p.dirDerivComplexLp u v‖ ≤ ‖v‖ * ‖W1p.gradient u‖ := by
  have hnorm_sq : ‖W1p.dirDerivComplexLp u v‖ ^ 2 ≤ (‖v‖ * ‖W1p.gradient u‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.dirDerivComplexLp u v), mul_pow,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, setIntegral_top_eq,
      ← integral_const_mul]
    have hint₁ : Integrable (fun x : E ↦ ‖W1p.dirDerivComplexLp u v x‖ ^ 2) :=
      (Lp.memLp (W1p.dirDerivComplexLp u v)).norm.integrable_sq
    have hint₂ : Integrable (fun x : E ↦ ‖v‖ ^ 2 * ‖W1p.gradient u x‖ ^ 2) := by
      have hgrad_mem : MemLp (W1p.gradient u : E → E) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
      exact hgrad_mem.norm.integrable_sq.const_mul (‖v‖ ^ 2)
    refine integral_mono_ae hint₁ hint₂ ?_
    filter_upwards [W1p.coeFn_dirDerivComplexLp_ae u v] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcs : |⟪v, W1p.gradient u x⟫_ℝ| ≤ ‖v‖ * ‖W1p.gradient u x‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_abs ⟪v, W1p.gradient u x⟫_ℝ, mul_nonneg (norm_nonneg v)
      (norm_nonneg (W1p.gradient u x)), sq_nonneg (|⟪v, W1p.gradient u x⟫_ℝ|),
      mul_le_mul hcs hcs (abs_nonneg _) (by positivity)]
  have h1 : 0 ≤ ‖W1p.dirDerivComplexLp u v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ * ‖W1p.gradient u‖ := by positivity
  nlinarith

end ComplexEmbeddings

/-! ### Distributional & angular-frequency Fourier derivative identities -/

section FourierPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma toComplexLp_ofTestFunction_eq (φ : 𝓓((⊤ : Opens E), ℝ)) :
    W1p.toComplexLp (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 φ) =
      ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM).toLp 2
        volume := by
  apply Lp.ext
  filter_upwards [W1p.coeFn_toComplexLp_ae (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
    (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ),
    ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM
      Complex.ofRealCLM).coeFn_toLp (p := 2) (by simp) volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    HasCompactSupport.toSchwartzMap_toFun]

private lemma dirDerivComplexLp_ofTestFunction_eq (φ : 𝓓((⊤ : Opens E), ℝ)) (v : E) :
    W1p.dirDerivComplexLp (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 φ) v =
      (∂_{v} ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM
        Complex.ofRealCLM)).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [W1p.coeFn_dirDerivComplexLp_ae (W1p.ofTestFunctionₗ volume ⊤ 2 φ) v,
    (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ),
    (∂_{v} ((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM
      Complex.ofRealCLM)).coeFn_toLp (p := 2) (by simp) volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : ⇑((φ.hasCompactSupport.toSchwartzMap φ.contDiff).postcompCLM Complex.ofRealCLM) =
      Complex.ofRealCLM ∘ (φ.hasCompactSupport.toSchwartzMap φ.contDiff) :=
    funext (SchwartzMap.postcompCLM_apply Complex.ofRealCLM _)
  rw [hfun, (Complex.ofRealCLM.hasFDerivAt.comp x
    (φ.hasCompactSupport.toSchwartzMap φ.contDiff).differentiableAt.hasFDerivAt).fderiv,
    comp_apply, Complex.ofRealCLM_apply]
  congr 1
  have hgrad : _root_.gradient (φ : E → ℝ) x =
      (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (φ.hasCompactSupport.toSchwartzMap φ.contDiff : E → ℝ) x) :=
    rfl
  rw [hgrad, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Distributional directional derivative identity on `W^{1,2}(E)`**: differentiating
`W1p.toComplexLp u` in direction `v` as a tempered distribution produces
`(W1p.dirDerivComplexLp u v : 𝓢'(E, ℂ))`. -/
theorem W1p.lineDerivOp_toTemperedDistribution_toComplexLp
    (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    ∂_{v} (W1p.toComplexLp u : 𝓢'(E, ℂ)) = (W1p.dirDerivComplexLp u v : 𝓢'(E, ℂ)) := by
  let L : W1p (volume : Measure E) ⊤ 2 → 𝓢'(E, ℂ) :=
    fun w ↦ ∂_{v} (W1p.toComplexLp w : 𝓢'(E, ℂ))
  let R : W1p (volume : Measure E) ⊤ 2 → 𝓢'(E, ℂ) :=
    fun w ↦ (W1p.dirDerivComplexLp w v : 𝓢'(E, ℂ))
  have hLcont : Continuous L := by
    have hc1 : Continuous (fun w : W1p (volume : Measure E) ⊤ 2 ↦
        (W1p.toComplexLp w : 𝓢'(E, ℂ))) :=
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.comp
        W1p.toComplexLpL.continuous
    exact (LineDeriv.continuous_lineDerivOp v).comp hc1
  have hRcont : Continuous R :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.comp
      (W1p.dirDerivComplexLpL v).continuous
  have hd : DenseRange (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2) :=
    W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer hLcont hRcont (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_apply, L, R]
  rw [toComplexLp_ofTestFunction_eq φ, dirDerivComplexLp_ofTestFunction_eq φ v,
    Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

private lemma ae_eq_fourier_dirDerivComplexLp
    (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    (⇑(𝓕 (W1p.dirDerivComplexLp u v) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun η ↦ (2 * π * Complex.I * (⟪η, v⟫_ℝ : ℂ)) * (𝓕 (W1p.toComplexLp u)) η := by
  have htemp : (fun η : E ↦ (⟪η, v⟫_ℝ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip v).hasTemperateGrowth
  have hdist : ((𝓕 (W1p.dirDerivComplexLp u v) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (2 * π * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (fun η : E ↦ (⟪η, v⟫_ℝ : ℂ))
        ((𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq,
      ← W1p.lineDerivOp_toTemperedDistribution_toComplexLp u v,
      TemperedDistribution.fourier_lineDerivOp_eq]
  have hloc : LocallyIntegrable
      (fun η : E ↦ (2 * π * Complex.I * (⟪η, v⟫_ℝ : ℂ)) * (𝓕 (W1p.toComplexLp u)) η) volume := by
    have hcont : Continuous (fun η : E ↦ 2 * π * Complex.I * (⟪η, v⟫_ℝ : ℂ)) := by fun_prop
    exact ((Lp.memLp (𝓕 (W1p.toComplexLp u))).locallyIntegrable (by norm_num)).continuous_mul hcont
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 (W1p.dirDerivComplexLp u v)) hloc fun φ ↦ ?_
  have heval := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hdist
  rw [smul_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply htemp] at heval
  rw [heval, ← integral_smul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- **Angular-frequency Fourier derivative identity**: under `Lp.bochnerPlancherelEquiv`, the
directional weak derivative in direction `v` corresponds to pointwise multiplication by
`i ⟪ξ, v⟫_ℝ`. -/
theorem W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae
    (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u v)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
    (𝓕 (W1p.dirDerivComplexLp u v))
  have h2 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
    (𝓕 (W1p.toComplexLp u))
  have h3 := hqmp.ae_eq_comp (ae_eq_fourier_dirDerivComplexLp u v)
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  dsimp only [Function.comp_apply] at hξ3
  rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  change (⇑(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc
      (𝓕 (W1p.dirDerivComplexLp u v)))) ξ =
    (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
      (⇑(Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 (W1p.toComplexLp u)))) ξ
  rw [hξ1, hξ2, hξ3, real_inner_smul_left]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  push_cast
  field_simp [hpi]

private lemma integrable_dirDeriv_bochnerFourier_norm_sq
    (u : W1p (volume : Measure E) ⊤ 2) (v : E) :
    Integrable (fun ξ : E ↦
      ‖(Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) :=
  ((Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u v))).norm.integrable_sq).congr
    ((W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u v).mono fun ξ hξ ↦ by
      dsimp only
      rw [hξ])

/-- For every `u ∈ W^{1,2}(E)`, `‖ξ‖² ‖Φ_B(u)(ξ)‖²` is Lebesgue-integrable on `E`. -/
theorem W1p.integrable_norm_sq_mul_norm_sq_bochnerFourier
    (u : W1p (volume : Measure E) ⊤ 2) :
    Integrable (fun ξ : E ↦
      ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : Integrable (fun ξ : E ↦ ∑ i : Fin (Module.finrank ℝ E),
      ‖(Complex.I * (⟪ξ, b i⟫_ℝ : ℂ)) *
        (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_dirDeriv_bochnerFourier_norm_sq u (b i)
  refine hsum.congr (.of_forall fun ξ ↦ ?_)
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ‖(Complex.I * (⟪ξ, b i⟫_ℝ : ℂ)) *
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 =
        ‖⟪ξ, b i⟫_ℝ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow]
  have hsum_sq : ∑ i, ‖⟪ξ, b i⟫_ℝ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
    rw [real_inner_comm]
  simp_rw [hterm, ← Finset.sum_mul, hsum_sq]

/-- **Whole-space gradient Plancherel identity**:
`∫ ξ, ‖ξ‖² ‖Φ_B(u)(ξ)‖² = ‖W1p.gradient u‖²`. -/
theorem W1p.integral_norm_sq_mul_norm_sq_bochnerFourier
    (u : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 =
      ‖W1p.gradient u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have hsum_eq :
      (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : E ↦ ∑ i : Fin (Module.finrank ℝ E),
          ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ‖ ^ 2 := by
    have hfin := eventually_all.mpr fun i ↦ W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u (b i)
    refine hfin.mono fun ξ hξ ↦ ?_
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ‖ ^ 2 =
          ‖⟪ξ, b i⟫_ℝ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 := by
      rw [hξ i, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow]
    have hsum_sq : ∑ i, ‖⟪ξ, b i⟫_ℝ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_sq_norm_inner_right ξ)
      rw [real_inner_comm]
    simp_rw [hterm, ← Finset.sum_mul, hsum_sq]
  rw [integral_congr_ae hsum_eq, integral_finsetSum _ fun i _ ↦
    (Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i)))).norm.integrable_sq]
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∫ ξ : E, ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ‖ ^ 2 =
        ∫ x : E, ‖⟪b i, W1p.gradient u x⟫_ℝ‖ ^ 2 := by
    intro i
    rw [Lp.integral_norm_sq_eq_norm_sq, Lp.norm_bochnerPlancherelEquiv,
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.dirDerivComplexLp u (b i))]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coeFn_dirDerivComplexLp_ae u (b i)] with x hx
    rw [hx, Complex.norm_real]
  simp_rw [hcoord]
  have hgrad_mem : MemLp (W1p.gradient u : E → E) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  have hint_grad : ∀ i ∈ Finset.univ, Integrable (fun x : E ↦ ‖⟪b i, W1p.gradient u x⟫_ℝ‖ ^ 2) :=
    fun i _ ↦ (hgrad_mem.const_inner (b i)).norm.integrable_sq
  rw [← integral_finsetSum Finset.univ hint_grad,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, setIntegral_top_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact b.sum_sq_norm_inner_right (W1p.gradient u x)

/-- **Whole-space $H^1(E)$ Plancherel identity**:
`∫ ξ, (1 + ‖ξ‖²) ‖Φ_B(u)(ξ)‖² = ‖u‖²`. -/
theorem W1p.integral_one_add_norm_sq_mul_norm_sq_bochnerFourier
    (u : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, (1 + ‖ξ‖ ^ 2) * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 =
      ‖u‖ ^ 2 := by
  have h1 : Integrable (fun ξ : E ↦
      ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) :=
    (Lp.memLp _).norm.integrable_sq
  have h2 := W1p.integrable_norm_sq_mul_norm_sq_bochnerFourier u
  have hsplit : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) =
      fun ξ : E ↦ ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 +
        ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2 := by
    ext ξ; ring
  rw [hsplit, integral_add h1 h2, Lp.integral_norm_sq_eq_norm_sq,
    Lp.norm_bochnerPlancherelEquiv, W1p.norm_toComplexLp,
    W1p.integral_norm_sq_mul_norm_sq_bochnerFourier u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]

private lemma integrable_dirDeriv_bochnerFourier_inner
    (u w : W1p (volume : Measure E) ⊤ 2) (v : E) :
    Integrable (fun ξ : E ↦
      ⟪(Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
        (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) :=
  (L2.integrable_inner (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u v))
    (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp w v))).congr <| by
    filter_upwards [W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u v,
      W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae w v] with ξ hξu hξw
    rw [hξu, hξw]

private lemma complex_inner_I_mul_ofReal_mul (r : ℝ) (z₁ z₂ : ℂ) :
    ⟪(Complex.I * (r : ℂ)) * z₁, (Complex.I * (r : ℂ)) * z₂⟫_ℂ =
      ((r ^ 2 : ℝ) : ℂ) * ⟪z₁, z₂⟫_ℂ := by
  simp only [RCLike.inner_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_pow]
  rw [show Complex.I * (r : ℂ) * z₂ * (-Complex.I * (r : ℂ) * (starRingEnd ℂ) z₁) =
      -(Complex.I * Complex.I) * ((r : ℂ) ^ 2 * (z₂ * (starRingEnd ℂ) z₁)) by ring,
    Complex.I_mul_I, neg_neg, one_mul]

/-- For all `u, w ∈ W^{1,2}(E)`, `(‖ξ‖² : ℂ) * ⟪Φ_B(u)(ξ), Φ_B(w)(ξ)⟫_ℂ` is integrable on `E`. -/
theorem W1p.integrable_norm_sq_mul_inner_bochnerFourier
    (u w : W1p (volume : Measure E) ⊤ 2) :
    Integrable (fun ξ : E ↦
      (‖ξ‖ ^ 2 : ℂ) *
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : Integrable (fun ξ : E ↦ ∑ i : Fin (Module.finrank ℝ E),
      ⟪(Complex.I * (⟪ξ, b i⟫_ℝ : ℂ)) * (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
        (Complex.I * (⟪ξ, b i⟫_ℝ : ℂ)) *
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_dirDeriv_bochnerFourier_inner u w (b i)
  refine hsum.congr (.of_forall fun ξ ↦ ?_)
  simp_rw [complex_inner_I_mul_ofReal_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsum_sq : ∑ i, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm (b _) ξ, Real.norm_eq_abs, sq_abs] using
      b.sum_sq_norm_inner_right ξ
  rw [hsum_sq, Complex.ofReal_pow]

/-- **Whole-space gradient Parseval identity**:
`∫ ξ, (‖ξ‖² : ℂ) * ⟪Φ_B(u)(ξ), Φ_B(w)(ξ)⟫_ℂ = (⟪W1p.gradient u, W1p.gradient w⟫_ℝ : ℂ)`. -/
theorem W1p.integral_norm_sq_mul_inner_bochnerFourier
    (u w : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, (‖ξ‖ ^ 2 : ℂ) *
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ =
      (⟪W1p.gradient u, W1p.gradient w⟫_ℝ : ℂ) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum_eq :
      (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) *
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : E ↦ ∑ i : Fin (Module.finrank ℝ E),
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp w (b i))) ξ⟫_ℂ := by
    have hfin := eventually_all.mpr fun i ↦
      (W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae u (b i)).and
        (W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae w (b i))
    refine hfin.mono fun ξ hξ ↦ ?_
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ,
            (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp w (b i))) ξ⟫_ℂ =
          ((⟪ξ, b i⟫_ℝ ^ 2 : ℝ) : ℂ) *
            ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
              (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ := by
      rw [(hξ i).1, (hξ i).2, complex_inner_I_mul_ofReal_mul]
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hsum_sq : ∑ i, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      simpa only [real_inner_comm (b _) ξ, Real.norm_eq_abs, sq_abs] using
        b.sum_sq_norm_inner_right ξ
    rw [hsum_sq, Complex.ofReal_pow]
  rw [integral_congr_ae hsum_eq, integral_finsetSum _ fun i _ ↦
    L2.integrable_inner (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i)))
      (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp w (b i)))]
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∫ ξ : E, ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp u (b i))) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.dirDerivComplexLp w (b i))) ξ⟫_ℂ =
        ∫ x : E, ((⟪b i, W1p.gradient u x⟫_ℝ * ⟪b i, W1p.gradient w x⟫_ℝ : ℝ) : ℂ) := by
    intro i
    rw [← L2.inner_def, Lp.inner_bochnerPlancherelEquiv, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coeFn_dirDerivComplexLp_ae u (b i),
      W1p.coeFn_dirDerivComplexLp_ae w (b i)] with x hxu hxw
    rw [hxu, hxw, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  simp_rw [hcoord]
  have hgradu_mem : MemLp (W1p.gradient u : E → E) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  have hgradw_mem : MemLp (W1p.gradient w : E → E) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w)
  have hint_grad : ∀ i ∈ Finset.univ,
      Integrable (fun x : E ↦ ⟪b i, W1p.gradient u x⟫_ℝ * ⟪b i, W1p.gradient w x⟫_ℝ) :=
    fun i _ ↦ (hgradu_mem.const_inner (b i)).integrable_mul (hgradw_mem.const_inner (b i))
  have hreal_sum : ∑ i : Fin (Module.finrank ℝ E),
      ((∫ x : E, ⟪b i, W1p.gradient u x⟫_ℝ * ⟪b i, W1p.gradient w x⟫_ℝ : ℝ) : ℂ) =
      (⟪W1p.gradient u, W1p.gradient w⟫_ℝ : ℂ) := by
    rw [← Complex.ofReal_sum, ← integral_finsetSum Finset.univ hint_grad, L2.inner_def,
      setIntegral_top_eq]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hsum_x := b.sum_inner_mul_inner (W1p.gradient u x) (W1p.gradient w x)
    rw [← hsum_x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (W1p.gradient u x) (b i)]
  rw [← hreal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_complex_ofReal]

/-- **Whole-space $H^1(E)$ Parseval inner-product identity**:
`∫ ξ, ((1 + ‖ξ‖² : ℝ) : ℂ) * ⟪Φ_B(u)(ξ), Φ_B(w)(ξ)⟫_ℂ = (⟪u, w⟫_ℝ : ℂ)`. -/
theorem W1p.integral_one_add_norm_sq_mul_inner_bochnerFourier
    (u w : W1p (volume : Measure E) ⊤ 2) :
    ∫ ξ : E, ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ =
      (⟪u, w⟫_ℝ : ℂ) := by
  have h1 : Integrable (fun ξ : E ↦
      ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
        (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) :=
    L2.integrable_inner _ _
  have h2 := W1p.integrable_norm_sq_mul_inner_bochnerFourier u w
  have hsplit : (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
        (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ) =
      fun ξ : E ↦
        ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
          (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ +
        (‖ξ‖ ^ 2 : ℂ) *
          ⟪(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ,
            (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp w)) ξ⟫_ℂ := by
    ext ξ
    push_cast
    ring
  rw [hsplit, integral_add h1 h2, ← L2.inner_def, Lp.inner_bochnerPlancherelEquiv,
    W1p.inner_toComplexLp, W1p.integral_norm_sq_mul_inner_bochnerFourier u w,
    ← Complex.ofReal_add, W1p.inner_value_eq_setIntegral, L2.inner_def,
    W1p.inner_eq_integral u w, setIntegral_top_eq, setIntegral_top_eq]

/-- Every whole-space `W^{1,2}(E)` function maps via `W1p.toComplexLp` into Mathlib's
Bessel-potential Sobolev space `TemperedDistribution.MemSobolev 1 2`. -/
theorem W1p.memSobolev_one_toComplexLp (u : W1p (volume : Measure E) ⊤ 2) :
    TemperedDistribution.MemSobolev 1 2 (W1p.toComplexLp u : 𝓢'(E, ℂ)) := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  have hres : MemLp (fun η : E ↦
      ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) • (𝓕 (W1p.toComplexLp u)) η) 2 volume := by
    have hsq1 : Integrable (fun ξ : E ↦
        (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) := by
      have hA : Integrable (fun ξ : E ↦
          ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) :=
        (Lp.memLp _).norm.integrable_sq
      have hB : Integrable (fun ξ : E ↦
          (2 * Real.pi)⁻¹ ^ 2 * (‖ξ‖ ^ 2 *
            ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2)) :=
        (W1p.integrable_norm_sq_mul_norm_sq_bochnerFourier u).const_mul _
      refine (hA.add hB).congr (.of_forall fun ξ ↦ ?_)
      simp only [Pi.add_apply]
      ring
    have hdil : (fun ξ : E ↦
        (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : E ↦
          (((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ)) *
            ‖(((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) •
              (𝓕 (W1p.toComplexLp u)) ((2 * Real.pi)⁻¹ • ξ))‖ ^ 2 := by
      have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
      have hd := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 (W1p.toComplexLp u))
      filter_upwards [hd] with ξ hξ
      have hpi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
      have hBoch : (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ =
          (Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 (W1p.toComplexLp u))) ξ := by
        rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
        rfl
      rw [hBoch, hξ, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), abs_of_pos hpi_pos, mul_pow, mul_pow,
        norm_smul, Real.norm_of_nonneg hpi_pos.le, mul_pow]
      have hp1 : ((2 * Real.pi)⁻¹ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 =
          (2 * Real.pi)⁻¹ ^ (Module.finrank ℝ E : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi_pos.le]
        congr 1
        ring
      have hp2 : ((1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
          1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hp1, hp2]
      ring
    have hsq_dil := hsq1.congr hdil
    have hinv_smul : (fun η : E ↦
        ‖((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) • (𝓕 (W1p.toComplexLp u)) η‖ ^ 2) =
        fun η : E ↦
          (((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ))⁻¹ *
            ((((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ)) *
              ‖((1 + ‖(2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) •
                (𝓕 (W1p.toComplexLp u)) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η))‖ ^ 2) := by
      ext η
      have hpi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
      have hpow_ne : ((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos hpi_pos _).ne'
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, inv_mul_cancel_left₀ hpow_ne]
    have hsq2 : Integrable (fun η : E ↦
        ‖((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) • (𝓕 (W1p.toComplexLp u)) η‖ ^ 2) := by
      rw [hinv_smul]
      exact (hsq_dil.comp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul _
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr hsq2
    have hcont : Continuous (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ)) := by fun_prop
    exact hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine ⟨hres.toLp _, ?_⟩
  have htemp : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  ext φ
  rw [Lp.fourier_toTemperedDistribution_eq,
    Lp.smulLeftCLM_toTemperedDistribution_apply htemp, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hres.coeFn_toLp] with η hη
  rw [hη, Complex.real_smul]
  simp [smul_eq_mul]

end FourierPlancherel

end TauCeti

/-! ### Schwartz real embedding and Helmholtz–Riesz Fourier symbol -/

namespace SchwartzMap

section RealToW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma restrict_top_volume_eq' :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def realToValMap :
    𝓢(E, ℝ) →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (restrict_top_volume_eq' (E := E)).symm).toLinearIsometry.toContinuousLinearMap.comp
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E))

private def realToGradMap :
    𝓢(E, ℝ) →L[ℝ] Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2)
    (restrict_top_volume_eq' (E := E)).symm).toLinearIsometry.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℝ E 2 (volume : Measure E)).comp
      ((SchwartzMap.postcompCLM
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap)).comp
        (SchwartzMap.fderivCLM ℝ E ℝ)))

private def realToSobolev1JetLp :
    𝓢(E, ℝ) →L[ℝ] TauCeti.Sobolev1JetLp (volume : Measure E) ⊤ 2 :=
  let L₁ : ℝ →L[ℝ] TauCeti.Sobolev1Jet E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  let L₂ : E →L[ℝ] TauCeti.Sobolev1Jet E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ E)
  (L₁.compLpL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp realToValMap +
    (L₂.compLpL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp realToGradMap

private lemma realToSobolev1JetLp_apply_ae (f : 𝓢(E, ℝ)) :
    (⇑(realToSobolev1JetLp f) : E → TauCeti.Sobolev1Jet E) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 (f x, _root_.gradient (f : E → ℝ) x) := by
  let L₁ : ℝ →L[ℝ] TauCeti.Sobolev1Jet E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  let L₂ : E →L[ℝ] TauCeti.Sobolev1Jet E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ E)
  have hμ : (volume : Measure E) ≤ (volume : Measure E).restrict ((⊤ : Opens E) : Set E) :=
    restrict_top_volume_eq'.ge
  have hadd := (Lp.coeFn_add (L₁.compLpL 2 _ (realToValMap f))
    (L₂.compLpL 2 _ (realToGradMap f))).filter_mono (ae_mono hμ)
  have hL1 := (L₁.coeFn_compLpL (realToValMap f)).filter_mono (ae_mono hμ)
  have hL2 := (L₂.coeFn_compLpL (realToGradMap f)).filter_mono (ae_mono hμ)
  have hf := f.coeFn_toLp (p := 2) (by simp) (volume : Measure E)
  have hg := (((fderivCLM ℝ E ℝ f).postcompCLM
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap))).coeFn_toLp (p := 2) (by simp)
    (volume : Measure E)
  filter_upwards [hadd, hL1, hL2, hf, hg] with x ha h1 h2 hfx hgx
  change (L₁.compLpL 2 _ (realToValMap f) + L₂.compLpL 2 _ (realToGradMap f)) x = _
  rw [ha, Pi.add_apply, h1, h2]
  have hvx : realToValMap f x = f x := by
    simp only [realToValMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      TauCeti.coeFn_castLpₗᵢ, toLpCLM_apply]
    exact hfx
  have hgx' : realToGradMap f x = _root_.gradient (f : E → ℝ) x := by
    simp only [realToGradMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      TauCeti.coeFn_castLpₗᵢ, toLpCLM_apply]
    rw [hgx, postcompCLM_apply, fderivCLM_apply]
    rfl
  rw [hvx, hgx']
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective
  apply Prod.ext <;> simp [L₁, L₂]

private lemma realToSobolev1JetLp_mem_w1pSubmodule (f : 𝓢(E, ℝ)) :
    realToSobolev1JetLp f ∈ TauCeti.w1pSubmodule (volume : Measure E) ⊤ 2 := by
  rw [TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn]
  have hμ : (volume : Measure E) ≤ (volume : Measure E).restrict ((⊤ : Opens E) : Set E) :=
    restrict_top_volume_eq'.ge
  have hval : (TauCeti.Sobolev1JetLp.value (realToSobolev1JetLp f) : E → ℝ) =ᵐ[volume] f := by
    have h1 := (TauCeti.Sobolev1JetLp.value_apply_ae (realToSobolev1JetLp f)).filter_mono
      (ae_mono hμ)
    filter_upwards [h1, realToSobolev1JetLp_apply_ae f] with x hx1 hx2
    rw [hx1, hx2, WithLp.toLp_fst]
  have hgrad : (TauCeti.Sobolev1JetLp.candidateWeakFDeriv (realToSobolev1JetLp f)) =ᵐ[volume]
      fderiv ℝ (f : E → ℝ) := by
    have h1 := (TauCeti.Sobolev1JetLp.gradient_apply_ae (realToSobolev1JetLp f)).filter_mono
      (ae_mono hμ)
    filter_upwards [h1, realToSobolev1JetLp_apply_ae f] with x hx1 hx2
    rw [TauCeti.Sobolev1JetLp.candidateWeakFDeriv_def, hx1, hx2, WithLp.toLp_snd]
    dsimp only
    ext v
    rw [innerSL_apply_apply, _root_.gradient, InnerProductSpace.toDual_symm_apply]
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ (f : E → ℝ) (fderiv ℝ (f : E → ℝ)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((f.smooth ⊤).continuous_fderiv (by simp) |>.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ f.differentiableAt
  have hμ' : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) ≤ volume :=
    restrict_top_volume_eq'.le
  exact (hweak.congr_ae (hval.symm.filter_mono (ae_mono hμ'))).congr_ae_deriv
    (hgrad.symm.filter_mono (ae_mono hμ'))

/-- Continuous real-linear embedding `𝓢(E, ℝ) →L[ℝ] W^{1,2}(E)` sending a real Schwartz
function `f` to its value-gradient Sobolev jet `(f, ∇f)`. -/
def realToW1p : 𝓢(E, ℝ) →L[ℝ] TauCeti.W1p (volume : Measure E) ⊤ 2 :=
  realToSobolev1JetLp.codRestrict (TauCeti.w1pSubmodule (volume : Measure E) ⊤ 2).toSubmodule
    realToSobolev1JetLp_mem_w1pSubmodule

/-- The value component of `SchwartzMap.realToW1p f` in `L²(⊤)` equals the cast `L²` class of
`f`. -/
theorem value_realToW1p (f : 𝓢(E, ℝ)) :
    TauCeti.W1p.value (realToW1p f) =
      TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (by rw [Opens.coe_top, Measure.restrict_univ] :
          (volume : Measure E) = (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (f.toLp 2 volume) := by
  apply Lp.ext
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) ≤ volume :=
    restrict_top_volume_eq'.le
  have h1 := TauCeti.W1p.value_apply_ae (realToW1p f)
  filter_upwards [h1, (realToSobolev1JetLp_apply_ae f).filter_mono (ae_mono hμ),
    (f.coeFn_toLp (p := 2) (by simp) volume).filter_mono (ae_mono hμ)] with x hx1 hx2 hf
  rw [hx1]
  change ((realToSobolev1JetLp f : TauCeti.Sobolev1JetLp (volume : Measure E) ⊤ 2) x).fst = _
  rw [hx2, WithLp.toLp_fst, TauCeti.coeFn_castLpₗᵢ, hf]

/-- The weak-gradient component of `SchwartzMap.realToW1p f` in `L²(⊤; E)` equals the cast `L²`
class of `∇f`. -/
theorem gradient_realToW1p (f : 𝓢(E, ℝ)) :
    TauCeti.W1p.gradient (realToW1p f) =
      TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2)
        (by rw [Opens.coe_top, Measure.restrict_univ] :
          (volume : Measure E) = (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (((fderivCLM ℝ E ℝ f).postcompCLM
          ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap)).toLp 2 volume) := by
  apply Lp.ext
  have hμ : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) ≤ volume :=
    restrict_top_volume_eq'.le
  have h1 := TauCeti.W1p.gradient_apply_ae (realToW1p f)
  have hg := (((fderivCLM ℝ E ℝ f).postcompCLM
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap))).coeFn_toLp (p := 2) (by simp)
    volume
  filter_upwards [h1, (realToSobolev1JetLp_apply_ae f).filter_mono (ae_mono hμ),
    hg.filter_mono (ae_mono hμ)] with x hx1 hx2 hgx
  rw [hx1]
  change ((realToSobolev1JetLp f : TauCeti.Sobolev1JetLp (volume : Measure E) ⊤ 2) x).snd = _
  rw [hx2, WithLp.toLp_snd, TauCeti.coeFn_castLpₗᵢ, hgx, postcompCLM_apply, fderivCLM_apply]
  rfl

/-- Almost everywhere on `E`, `W1p.value (SchwartzMap.realToW1p f)` agrees with `f`. -/
@[simp↓]
theorem coeFn_value_realToW1p_ae (f : 𝓢(E, ℝ)) :
    (⇑(TauCeti.W1p.value (realToW1p f)) : E → ℝ) =ᵐ[volume] f := by
  have h1 := (TauCeti.W1p.value_apply_ae (realToW1p f)).filter_mono
    (ae_mono restrict_top_volume_eq'.ge)
  filter_upwards [h1, realToSobolev1JetLp_apply_ae f] with x hx1 hx2
  rw [hx1]
  change ((realToSobolev1JetLp f : TauCeti.Sobolev1JetLp (volume : Measure E) ⊤ 2) x).fst = f x
  rw [hx2, WithLp.toLp_fst]

/-- Almost everywhere on `E`, `W1p.gradient (SchwartzMap.realToW1p f)` agrees with `∇f`. -/
theorem coeFn_gradient_realToW1p_ae (f : 𝓢(E, ℝ)) :
    (⇑(TauCeti.W1p.gradient (realToW1p f)) : E → E) =ᵐ[volume] _root_.gradient (f : E → ℝ) := by
  have h1 := (TauCeti.W1p.gradient_apply_ae (realToW1p f)).filter_mono
    (ae_mono restrict_top_volume_eq'.ge)
  filter_upwards [h1, realToSobolev1JetLp_apply_ae f] with x hx1 hx2
  rw [hx1]
  change ((realToSobolev1JetLp f : TauCeti.Sobolev1JetLp (volume : Measure E) ⊤ 2) x).snd =
    _root_.gradient (f : E → ℝ) x
  rw [hx2, WithLp.toLp_snd]

/-- Almost everywhere on `E`, `W1p.toComplexLp (SchwartzMap.realToW1p f)` agrees with
`x ↦ (f x : ℂ)`. -/
theorem toComplexLp_realToW1p_ae (f : 𝓢(E, ℝ)) :
    (⇑(TauCeti.W1p.toComplexLp (realToW1p f)) : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
  filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae (realToW1p f),
    coeFn_value_realToW1p_ae f] with x h1 h2
  rw [h1, h2]

end RealToW1p

end SchwartzMap

namespace TauCeti

section HelmholtzRieszSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_schwartz_bochnerFourier_eq (ψ : 𝓢(E, ℂ)) :
    ∃ G : 𝓢(E, ℂ),
      Lp.bochnerPlancherelEquiv E ℂ (G.toLp 2 volume) = ψ.toLp 2 volume := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let sc : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv
  let G : 𝓢(E, ℂ) :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sc (𝓕 ψ))
  refine ⟨G, Lp.ext ?_⟩
  have hG_eq : (G : E → ℂ) = fun ξ : E ↦ bochnerFourier (ψ : E → ℂ) (-ξ) := by
    ext ξ
    rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, bochnerFourier_eq_smul_fourier, SchwartzMap.fourier_coe]
    have hneg : (2 * Real.pi)⁻¹ • (-ξ) = c • ξ := by
      dsimp [c]
      rw [smul_neg, neg_smul]
    rw [hneg]
    rfl
  have hGtoLp : G.toLp 2 volume = (G.memLp 2 (by simp) volume).toLp G := by
    simp [SchwartzMap.toLp]
  filter_upwards [G.integrable.coeFn_bochnerPlancherelEquiv_toLp (G.memLp 2 (by simp) volume),
    ψ.coeFn_toLp (p := 2) (by simp) volume] with x hx1 hx2
  rw [hGtoLp, hx1, hx2, hG_eq]
  exact Lp.bochnerFourier_bochnerFourier_neg_schwartz ψ x

private lemma integral_conj_diff_bochner_eq_zero {u y φ : W1p (volume : Measure E) ⊤ 2}
    (h : ⟪y, φ⟫_ℝ = ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ) :
    let Y := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp y)
    let U := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)
    let D : E → ℂ := fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * Y ξ - ((‖ξ‖ ^ 2 : ℝ) : ℂ) * U ξ
    let Φ := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp φ)
    Integrable (fun ξ : E ↦ starRingEnd ℂ (D ξ) * Φ ξ) ∧
      ∫ ξ : E, starRingEnd ℂ (D ξ) * Φ ξ = 0 := by
  intro Y U D Φ
  have hI1 : Integrable (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * ⟪Y ξ, Φ ξ⟫_ℂ) := by
    have hsplit : (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * ⟪Y ξ, Φ ξ⟫_ℂ) =
        fun ξ : E ↦ ⟪Y ξ, Φ ξ⟫_ℂ + (‖ξ‖ ^ 2 : ℂ) * ⟪Y ξ, Φ ξ⟫_ℂ := by
      ext ξ; push_cast; ring
    rw [hsplit]
    exact (L2.integrable_inner Y Φ).add (W1p.integrable_norm_sq_mul_inner_bochnerFourier y φ)
  have hI2 : Integrable (fun ξ : E ↦ (‖ξ‖ ^ 2 : ℂ) * ⟪U ξ, Φ ξ⟫_ℂ) :=
    W1p.integrable_norm_sq_mul_inner_bochnerFourier u φ
  have hsub_eq : (fun ξ : E ↦ starRingEnd ℂ (D ξ) * Φ ξ) =
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * ⟪Y ξ, Φ ξ⟫_ℂ -
        (‖ξ‖ ^ 2 : ℂ) * ⟪U ξ, Φ ξ⟫_ℂ := by
    ext ξ
    simp only [D, map_sub, map_mul, Complex.conj_ofReal, RCLike.inner_apply]
    push_cast
    ring
  refine ⟨hsub_eq ▸ hI1.sub hI2, ?_⟩
  rw [hsub_eq, integral_sub hI1 hI2,
    W1p.integral_one_add_norm_sq_mul_inner_bochnerFourier y φ,
    W1p.integral_norm_sq_mul_inner_bochnerFourier u φ, h, sub_self]

/-- **Helmholtz–Riesz Fourier symbol**: if `u, y ∈ W^{1,2}(E)` satisfy
`⟪y, φ⟫_{H¹} = ⟪∇u, ∇φ⟫_{L²}` for all `φ ∈ W^{1,2}(E)`, then on the angular-frequency Fourier
side `Φ_B(y)(ξ) = (‖ξ‖² / (1 + ‖ξ‖²)) Φ_B(u)(ξ)` almost everywhere on `E`. -/
theorem W1p.bochnerPlancherelEquiv_eq_mul_of_forall_inner_eq_gradient
    {u y : W1p (volume : Measure E) ⊤ 2}
    (h : ∀ φ : W1p (volume : Measure E) ⊤ 2, ⟪y, φ⟫_ℝ = ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp y)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ := by
  let Y : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp y)
  let U : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)
  let D : E → ℂ := fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * Y ξ - ((‖ξ‖ ^ 2 : ℝ) : ℂ) * U ξ
  have hD_loc : LocallyIntegrable (fun ξ : E ↦ starRingEnd ℂ (D ξ)) volume := by
    have h1 : LocallyIntegrable (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * Y ξ) volume :=
      ((Lp.memLp Y).locallyIntegrable (by norm_num)).continuous_mul (by fun_prop)
    have h2 : LocallyIntegrable (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) * U ξ) volume :=
      ((Lp.memLp U).locallyIntegrable (by norm_num)).continuous_mul (by fun_prop)
    exact locallyIntegrableOn_univ.mp
      (Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp
        (locallyIntegrableOn_univ.mpr (h1.sub h2)))
  have hD_ae : ∀ᵐ ξ ∂volume, starRingEnd ℂ (D ξ) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hD_loc fun f hf hfc ↦ ?_
    let ψ : 𝓢(E, ℂ) := (hfc.toSchwartzMap hf).postcompCLM Complex.ofRealCLM
    obtain ⟨G, hG⟩ := exists_schwartz_bochnerFourier_eq ψ
    let G_re : 𝓢(E, ℝ) := G.postcompCLM Complex.reCLM
    let G_im : 𝓢(E, ℝ) := G.postcompCLM Complex.imCLM
    let φ₁ : W1p (volume : Measure E) ⊤ 2 := SchwartzMap.realToW1p G_re
    let φ₂ : W1p (volume : Measure E) ⊤ 2 := SchwartzMap.realToW1p G_im
    let Φ₁ : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp φ₁)
    let Φ₂ : Lp ℂ 2 (volume : Measure E) := Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp φ₂)
    have hcomb : Φ₁ + Complex.I • Φ₂ = ψ.toLp 2 volume := by
      have hpre : W1p.toComplexLp φ₁ + Complex.I • W1p.toComplexLp φ₂ = G.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (W1p.toComplexLp φ₁) (Complex.I • W1p.toComplexLp φ₂),
          Lp.coeFn_smul Complex.I (W1p.toComplexLp φ₂),
          SchwartzMap.toComplexLp_realToW1p_ae G_re,
          SchwartzMap.toComplexLp_realToW1p_ae G_im,
          G.coeFn_toLp (p := 2) (by simp) volume]
          with x ha hs hre him hGx
        rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hre, him, hGx]
        simp only [G_re, G_im, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
          Complex.imCLM_apply]
        rw [mul_comm Complex.I _]
        exact Complex.re_add_im (G x)
      rw [← map_smul, ← map_add]
      change Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp φ₁ + Complex.I • W1p.toComplexLp φ₂) =
        ψ.toLp 2 volume
      rw [hpre, hG]
    have hΦ_ae : (fun ξ : E ↦ Φ₁ ξ + Complex.I * Φ₂ ξ) =ᵐ[volume] fun ξ : E ↦ (f ξ : ℂ) := by
      filter_upwards [Lp.coeFn_add Φ₁ (Complex.I • Φ₂), Lp.coeFn_smul Complex.I Φ₂,
        ψ.coeFn_toLp (p := 2) (by simp) volume] with ξ ha hs hψ
      have hcombξ := congrFun (congrArg (fun q : Lp ℂ 2 (volume : Measure E) ↦ (q : E → ℂ))
        hcomb) ξ
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul] at hcombξ
      rw [hcombξ, hψ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        HasCompactSupport.toSchwartzMap_toFun]
    have h1 := integral_conj_diff_bochner_eq_zero (h φ₁)
    have h2 := integral_conj_diff_bochner_eq_zero (h φ₂)
    have hcomb_int : ∫ ξ : E, f ξ • starRingEnd ℂ (D ξ) =
        ∫ ξ : E, (starRingEnd ℂ (D ξ) * Φ₁ ξ + Complex.I * (starRingEnd ℂ (D ξ) * Φ₂ ξ)) := by
      refine integral_congr_ae (hΦ_ae.mono fun ξ hξ ↦ ?_)
      simp only [Complex.real_smul, ← hξ]
      ring
    rw [hcomb_int, integral_add h1.1 (h2.1.const_mul Complex.I), integral_const_mul,
      h1.2, h2.2, mul_zero, add_zero]
  filter_upwards [hD_ae] with ξ hξ
  have hD0 : D ξ = 0 := by simpa using congrArg (starRingEnd ℂ) hξ
  have hpos : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hposC : ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
  have heq : ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * Y ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * U ξ := sub_eq_zero.mp hD0
  rw [Complex.ofReal_div]
  field_simp [hposC]
  rw [mul_comm (Y ξ)]
  exact heq

end HelmholtzRieszSymbol

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def gaussianRealSchwartz : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

private lemma gaussianRealSchwartz_apply (x : ℝ) :
    gaussianRealSchwartz x = Real.exp (-x ^ 2 / 2) := by
  rw [gaussianRealSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  have heq : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-x ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    push_cast
    ring
  rw [heq, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

/-- Concrete nonzero Gaussian element `x ↦ exp (-x² / 2)` in `W^{1,2}(ℝ)`. -/
def W1p.gaussianReal : W1p (volume : Measure ℝ) ⊤ 2 :=
  SchwartzMap.realToW1p gaussianRealSchwartz

/-- Almost everywhere on `ℝ`, `W1p.value W1p.gaussianReal` equals `x ↦ exp (-x² / 2)`. -/
theorem W1p.coeFn_value_gaussianReal_ae :
    (⇑(W1p.value W1p.gaussianReal) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) := by
  rw [W1p.gaussianReal]
  filter_upwards [SchwartzMap.coeFn_value_realToW1p_ae gaussianRealSchwartz] with x hx
  rw [hx, gaussianRealSchwartz_apply]

/-- Almost everywhere on `ℝ`, `W1p.gradient W1p.gaussianReal` equals `x ↦ -x * exp (-x² / 2)`. -/
theorem W1p.coeFn_gradient_gaussianReal_ae :
    (⇑(W1p.gradient W1p.gaussianReal) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / 2) := by
  rw [W1p.gaussianReal]
  filter_upwards [SchwartzMap.coeFn_gradient_realToW1p_ae gaussianRealSchwartz] with x hx
  rw [hx]
  have hfun : (gaussianRealSchwartz : ℝ → ℝ) = fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) :=
    funext gaussianRealSchwartz_apply
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
    have h := (((hasDerivAt_pow 2 x).neg).div_const 2).exp
    convert h using 1
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [hfun]
  exact hderiv.hasGradientAt.gradient

/-- `W1p.gaussianReal` is nonzero in `W^{1,2}(ℝ)`. -/
theorem W1p.gaussianReal_ne_zero : W1p.gaussianReal ≠ 0 := by
  intro hzero
  have hval0 : (⇑(W1p.value W1p.gaussianReal) : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [hzero, map_zero]
    have hz := Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))
    simpa only [Opens.coe_top, Measure.restrict_univ] using hz
  have hae : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) =ᵐ[volume] (0 : ℝ → ℝ) :=
    W1p.coeFn_value_gaussianReal_ae.symm.trans hval0
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (by fun_prop) continuous_zero).mp hae) 0
  simp at h0

/-- The Gaussian witness `W1p.gaussianReal` has strictly positive Dirichlet energy
`0 < ‖W1p.gradient W1p.gaussianReal‖²`. -/
theorem W1p.norm_gradient_gaussianReal_sq_pos : 0 < ‖W1p.gradient W1p.gaussianReal‖ ^ 2 := by
  have hne : W1p.gradient W1p.gaussianReal ≠ 0 := by
    intro hzero
    have hgrad0 : (⇑(W1p.gradient W1p.gaussianReal) : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      rw [hzero]
      have hz := Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))
      simpa only [Opens.coe_top, Measure.restrict_univ] using hz
    have hae : (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / 2)) =ᵐ[volume] (0 : ℝ → ℝ) :=
      W1p.coeFn_gradient_gaussianReal_ae.symm.trans hgrad0
    have h1 := congrFun
      ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (by fun_prop) continuous_zero).mp hae) 1
    simp [Real.exp_ne_zero] at h1
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- The angular-frequency Bochner–Plancherel transform fixes `W1p.toComplexLp W1p.gaussianReal`
almost everywhere. -/
theorem W1p.bochnerPlancherelEquiv_toComplexLp_gaussianReal_ae :
    (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ (W1p.toComplexLp W1p.gaussianReal)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-ξ ^ 2 / 2) : ℂ) := by
  let f : ℝ → ℂ := fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • (1 : ℂ)
  have hf_int : Integrable f := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    exact (h1.smul_const (1 : ℂ)).congr (.of_forall fun x ↦ by
      simp only [f, Complex.real_smul, mul_one]
      congr 2
      ring)
  have hf₂ : MemLp f 2 := by
    have hsq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 : ℝ) * x ^ 2)) :=
        integrable_exp_neg_mul_sq zero_lt_one
      refine h1.congr (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [Complex.real_smul, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_natCast_mul]
      congr 1
      ring
    exact (memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable).mpr hsq
  have htoLp : W1p.toComplexLp W1p.gaussianReal = hf₂.toLp f := by
    apply Lp.ext
    filter_upwards [W1p.coeFn_toComplexLp_ae W1p.gaussianReal, W1p.coeFn_value_gaussianReal_ae,
      hf₂.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [f, neg_div]
  rw [htoLp]
  filter_upwards [hf_int.coeFn_bochnerPlancherelEquiv_toLp hf₂] with ξ hξ
  rw [hξ, bochnerFourier_gaussian_real (1 : ℂ) ξ]
  simp [neg_div]

/-- Exact Plancherel gradient identity evaluated on the Gaussian witness `W1p.gaussianReal`. -/
theorem W1p.integral_norm_sq_mul_exp_neg_sq :
    ∫ ξ : ℝ, ξ ^ 2 * (Real.exp (-ξ ^ 2 / 2)) ^ 2 = ‖W1p.gradient W1p.gaussianReal‖ ^ 2 := by
  rw [← W1p.integral_norm_sq_mul_norm_sq_bochnerFourier W1p.gaussianReal]
  refine integral_congr_ae ?_
  filter_upwards [W1p.bochnerPlancherelEquiv_toComplexLp_gaussianReal_ae] with ξ hξ
  rw [hξ, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Sharpness witness in `L²(ℝ)`: the indicator `Set.indicator (Ioo 0 1) (fun _ ↦ (1 : ℝ))`
belongs to `L²(ℝ)`. -/
theorem W1p.memLp_two_indicator_Ioo :
    MemLp (Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 2 volume := by
  have hm : AEStronglyMeasurable (Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hint_on : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  exact (hint_on.integrable_indicator measurableSet_Ioo).congr (.of_forall fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [hx])

private lemma norm_toLp_bump_sq_le {r : ℝ} (hr : 0 < r) (b : ContDiffBump (1 : ℝ))
    (hb : b.rOut = r) (hbmem : MemLp (b : ℝ → ℝ) 2 volume) :
    ‖hbmem.toLp (b : ℝ → ℝ)‖ ^ 2 ≤ 2 * r := by
  let bLp : Lp ℝ 2 (volume : Measure ℝ) := hbmem.toLp (b : ℝ → ℝ)
  rw [← Lp.integral_norm_sq_eq_norm_sq bLp]
  have hbound : (fun x : ℝ ↦ ‖bLp x‖ ^ 2) =ᵐ[volume] fun x : ℝ ↦ (b x) ^ 2 := by
    filter_upwards [hbmem.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hle : (fun x : ℝ ↦ (b x) ^ 2) ≤
      (Metric.closedBall (1 : ℝ) r).indicator (fun _ ↦ (1 : ℝ)) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (1 : ℝ) r
    · rw [indicator_of_mem hx]
      have h0 : 0 ≤ b x := b.nonneg
      have h1 : b x ≤ 1 := b.le_one
      nlinarith
    · rw [indicator_of_notMem hx]
      have h0 : b x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [b.tsupport_eq, hb]
      dsimp only
      rw [h0]
      norm_num
  have hint_b : Integrable (fun x : ℝ ↦ (b x) ^ 2) :=
    hbmem.norm.integrable_sq.congr (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hint_ind : Integrable ((Metric.closedBall (1 : ℝ) r).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top (μ := (volume : Measure ℝ))
      (x := (1 : ℝ)) (r := r).ne)).integrable_indicator measurableSet_closedBall
  calc ∫ x : ℝ, ‖bLp x‖ ^ 2 = ∫ x : ℝ, (b x) ^ 2 := integral_congr_ae hbound
    _ ≤ ∫ x : ℝ, (Metric.closedBall (1 : ℝ) r).indicator (fun _ ↦ (1 : ℝ)) x :=
      integral_mono hint_b hint_ind hle
    _ = volume.real (Metric.closedBall (1 : ℝ) r) := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    _ = 2 * r := by
      rw [Measure.real_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]

/-- Sharpness witness in `L²(ℝ) \ H¹(ℝ)`: the jump indicator `1_{(0, 1)}` does not agree almost
everywhere with `W1p.value u` for any `u ∈ W^{1,2}(ℝ)`. -/
theorem W1p.not_exists_w1p_value_ae_indicator_Ioo :
    ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
      (⇑(W1p.value u) : ℝ → ℝ) =ᵐ[volume] Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
  rintro ⟨u, hu⟩
  let f : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  let r : ℝ := 1 / (4 * (‖W1p.gradient u‖ ^ 2 + 1))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    have hden : 4 ≤ 4 * (‖W1p.gradient u‖ ^ 2 + 1) := by linarith [sq_nonneg ‖W1p.gradient u‖]
    have hdiv : 1 / (4 * (‖W1p.gradient u‖ ^ 2 + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  let b : ContDiffBump (1 : ℝ) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩
  have hφ_one : φ 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)
  have hφ_zero : φ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    change (0 : ℝ) ∉ tsupport (b : ℝ → ℝ)
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, norm_one]
    exact not_le.mpr hr_lt
  have hweak := (mem_w1pSubmodule_iff (u : Sobolev1JetLp
      (volume : Measure ℝ) ⊤ 2)).mp u.property φ 1
  simp only [Opens.coe_top, setIntegral_univ, Sobolev1JetLp.candidateWeakFDeriv_apply,
    ← W1p.value_coe u, ← W1p.gradient_coe u] at hweak
  have hcongr :
      (fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 * W1p.value u x +
        φ x * ⟪(1 : ℝ), W1p.gradient u x⟫_ℝ) =ᵐ[volume]
      fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * f x + φ x * W1p.gradient u x := by
    filter_upwards [hu] with x hx
    have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    rw [hld, hx]
    simp [f, RCLike.inner_apply]
  have hweak' : ∫ x : ℝ, (deriv (φ : ℝ → ℝ) x * f x + φ x * W1p.gradient u x) = 0 := by
    rw [← integral_congr_ae hcongr]
    exact hweak
  have hderiv_cont : Continuous (deriv (φ : ℝ → ℝ)) := φ.contDiff.continuous_deriv (by simp)
  have hderiv_cpt : HasCompactSupport (deriv (φ : ℝ → ℝ)) := by
    have heq : deriv (φ : ℝ → ℝ) = fun x : ℝ ↦ (fderiv ℝ (φ : ℝ → ℝ) x) 1 :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    rw [heq]
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : ℝ →L[ℝ] ℝ ↦ L 1) rfl
  have hderiv_mem : MemLp (deriv (φ : ℝ → ℝ)) 2 volume :=
    hderiv_cont.memLp_of_hasCompactSupport hderiv_cpt
  have hint1 : Integrable (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * f x) :=
    hderiv_mem.integrable_mul W1p.memLp_two_indicator_Ioo
  have hgrad_mem : MemLp (W1p.gradient u : ℝ → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  have hφ_mem : MemLp (φ : ℝ → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hint2 : Integrable (fun x : ℝ ↦ φ x * W1p.gradient u x) :=
    hφ_mem.integrable_mul hgrad_mem
  rw [integral_add hint1 hint2] at hweak'
  have hftc : ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * f x = 1 := by
    have hmul : (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x * f x) =
        (Ioo (0 : ℝ) 1).indicator (deriv (φ : ℝ → ℝ)) := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx]
    rw [hmul, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasDerivAt)
        (hderiv_cont.intervalIntegrable 0 1), hφ_one, hφ_zero, sub_zero]
  have hpair : |∫ x : ℝ, φ x * W1p.gradient u x| = 1 := by
    have hneg : ∫ x : ℝ, φ x * W1p.gradient u x = -1 := by linarith
    rw [hneg, abs_neg, abs_one]
  have hbmem : MemLp (b : ℝ → ℝ) 2 volume :=
    (b.contDiff (n := (⊤ : ℕ∞))).continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  let φLp : Lp ℝ 2 (volume : Measure ℝ) := hbmem.toLp (b : ℝ → ℝ)
  let gLp : Lp ℝ 2 (volume : Measure ℝ) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq (W1p.gradient u)
  have hinner_eq : ∫ x : ℝ, φ x * W1p.gradient u x = ⟪φLp, gLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hbmem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, coeFn_castLpₗᵢ, mul_comm]
    rfl
  have hcs : |∫ x : ℝ, φ x * W1p.gradient u x| ≤ ‖φLp‖ * ‖gLp‖ := by
    rw [hinner_eq]
    exact abs_real_inner_le_norm φLp gLp
  have hφLp_sq : ‖φLp‖ ^ 2 ≤ 2 * r := norm_toLp_bump_sq_le hr_pos b rfl hbmem
  have hg_norm : ‖gLp‖ = ‖W1p.gradient u‖ :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).norm_map _
  have h1 : (1 : ℝ) ≤ ‖φLp‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    have hsq : |∫ x : ℝ, φ x * W1p.gradient u x| ^ 2 ≤ (‖φLp‖ * ‖gLp‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [hpair, one_pow, mul_pow, hg_norm] at hsq
    exact hsq
  have h2 : ‖φLp‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 ≤ (2 * r) * ‖W1p.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hφLp_sq (sq_nonneg _)
  have h3 : (2 * r) * ‖W1p.gradient u‖ ^ 2 < 1 := by
    dsimp only [r]
    have hden_pos : 0 < 4 * (‖W1p.gradient u‖ ^ 2 + 1) := by positivity
    rw [show 2 * (1 / (4 * (‖W1p.gradient u‖ ^ 2 + 1))) * ‖W1p.gradient u‖ ^ 2 =
        (2 * ‖W1p.gradient u‖ ^ 2) / (4 * (‖W1p.gradient u‖ ^ 2 + 1)) by ring,
      div_lt_one hden_pos]
    linarith [sq_nonneg ‖W1p.gradient u‖]
  linarith

/-- Combined non-triviality/sharpness statement: there exists `f ∈ L²(ℝ)` that is not
represented a.e. by any `u ∈ W^{1,2}(ℝ)`. -/
theorem W1p.exists_memLp_two_not_exists_w1p_value_ae :
    ∃ f : ℝ → ℝ, MemLp f 2 volume ∧
      ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 2, (⇑(W1p.value u) : ℝ → ℝ) =ᵐ[volume] f :=
  ⟨_, W1p.memLp_two_indicator_Ioo, W1p.not_exists_w1p_value_ae_indicator_Ioo⟩

end Witnesses

end TauCeti
