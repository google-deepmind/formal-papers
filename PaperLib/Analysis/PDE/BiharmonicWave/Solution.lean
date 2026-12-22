module

public import PaperLib.Analysis.PDE.BiharmonicWave.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Multiplier

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Constructive Fourier Plate Solution and Global Well-Posedness

This module constructs the unique global energy solution of the homogeneous whole-space biharmonic
plate equation $u_{tt} + \Delta^2 u = 0$ on an arbitrary finite-dimensional real inner product
space $E$:

1. **Constructive Fourier lift** (`TauCeti.PDE.plateSolution`,
   `TauCeti.PDE.value_plateSolution`, `TauCeti.PDE.plateSolution_zero`,
   `TauCeti.PDE.weakLaplacianCLM_plateSolution`):
   lifting `plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁` into $W^{2,2}(E)$ via
   `Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier`, and identifying its weak Laplacian as
   `plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁`.
2. **Regularity and weak evolution identity** (`TauCeti.PDE.hasDerivAt_value_plateSolution`,
   `TauCeti.PDE.deriv_value_plateSolution`, `TauCeti.PDE.plateSolution_isPlateEnergySolution`):
   establishing $C(\mathbb{R}; W^{2,2})$ continuity via the uniform $H^2$ Fourier bound and $L^2$
   dominated convergence, $C^1(\mathbb{R}; L^2)$ velocity regularity via Plancherel, mean value
   bounds for $\cos$ and $s\,\mathrm{sinc}(s\omega)$, and dominated convergence, and the weak
   fourth-order evolution identity via dominated differentiation under the integral.
3. **Global well-posedness** (`TauCeti.PDE.eq_plateSolution_of_isPlateEnergySolution`,
   `TauCeti.PDE.existsUnique_isPlateEnergySolution`):
   existence and unconditional uniqueness of global energy solutions for all Cauchy data
   $(u_0, u_1) \in W^{2,2}(E) \times L^2(E)$.

## Main declarations

* `TauCeti.PDE.plateSolution`, `TauCeti.PDE.value_plateSolution`,
  `TauCeti.PDE.plateSolution_zero`, `TauCeti.PDE.weakLaplacianCLM_plateSolution`,
  `TauCeti.PDE.hasDerivAt_value_plateSolution`, `TauCeti.PDE.deriv_value_plateSolution`,
  `TauCeti.PDE.plateSolution_isPlateEnergySolution`,
  `TauCeti.PDE.eq_plateSolution_of_isPlateEnergySolution`,
  `TauCeti.PDE.existsUnique_isPlateEnergySolution`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real RealInnerProductSpace
  Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-! ### Constructive Fourier Solution and Well-Posedness -/

section ConstructiveSolution

private lemma volume_restrict_top_eq' :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma fourier_add_lp (f g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  map_add (Lp.fourierTransformₗᵢ E ℂ) f g

private lemma fourier_sub_lp (f g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (Lp.fourierTransformₗᵢ E ℂ) f g

private lemma fourier_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (c • f) = c • 𝓕 f :=
  map_smul (Lp.fourierTransformₗᵢ E ℂ) c f

private lemma memLp_smul_of_bound {f : E → ℂ} {c : E → ℂ} {M : ℝ}
    (hf : MemLp f 2 (volume : Measure E)) (hc_meas : Continuous c) (hc_le : ∀ ξ : E, ‖c ξ‖ ≤ M) :
    MemLp (fun ξ ↦ c ξ • f ξ) 2 (volume : Measure E) := by
  refine (hf.norm.const_mul M).mono'
    (hc_meas.aestronglyMeasurable.smul hf.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hc_le ξ) (norm_nonneg _)

private lemma tendsto_norm_toLp_zero_of_ae_bound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → E → ℂ} {B : E → ℝ} (hB : MemLp B 2 (volume : Measure E))
    {C : ℝ} (hC : 0 ≤ C)
    (hF_meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume : Measure E))
    (hF_bound : ∀ᶠ i in l, ∀ᵐ ξ ∂(volume : Measure E), ‖F i ξ‖ ≤ C * ‖B ξ‖)
    (hF_lim : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun i ↦ F i ξ) l (𝓝 0)) :
    Tendsto (fun i ↦ (eLpNorm (F i) 2 (volume : Measure E)).toReal) l (𝓝 0) := by
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hEL : Tendsto (fun i ↦ eLpNorm (F i - 0) 2 (volume : Measure E)) l (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp) hF_meas hB (C := Cnn) ?_ hF_lim
    refine hF_bound.mono fun i hi ↦ hi.mono fun ξ hξ ↦ ?_
    simp only [Pi.zero_apply, sub_zero]
    rw [← ofReal_norm, ← ofReal_norm,
      show (Cnn : ℝ≥0∞) = ENNReal.ofReal C from (ENNReal.ofReal_eq_coe_nnreal hC).symm,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hξ
  simpa only [sub_zero, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hEL

private lemma mul_mul_sinc_eq_sin (t ω : ℝ) :
    ω * (t * Real.sinc (t * ω)) = Real.sin (t * ω) := by
  by_cases ht : t = 0
  · simp [ht]
  · by_cases hω : ω = 0
    · simp [hω]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hω)]
      field_simp [ht, hω]

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma abs_one_add_norm_sq_mul_sinc_le (t : ℝ) (ξ : E) :
    |(1 + ‖ξ‖ ^ 2) * (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| ≤ |t| + (4 * π ^ 2)⁻¹ := by
  have h1 : |t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))| ≤ |t| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)
  have h2 : ‖ξ‖ ^ 2 * |t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))| ≤ (4 * π ^ 2)⁻¹ := by
    have hpi : 0 < 4 * π ^ 2 := by positivity
    rw [show ‖ξ‖ ^ 2 * |t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))| =
        (4 * π ^ 2)⁻¹ * |(4 * π ^ 2 * ‖ξ‖ ^ 2) * (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| by
      conv_rhs => rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2)]
      field_simp [hpi.ne']]
    rw [mul_mul_sinc_eq_sin]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2), add_mul, one_mul]
  linarith

private lemma memLp_one_add_norm_sq_smul_fourier_plateData
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
      ((𝓕 (Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (volume_restrict_top_eq' (E := E)) (plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁))) :
          Lp ℂ 2 volume) : E → ℂ) ξ) 2 volume := by
  have h0 : Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (volume_restrict_top_eq' (E := E)) (plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁)) =
      toComplexLp (plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁) :=
    (toComplexLp_def _).symm
  rw [h0, toComplexLp_add, fourier_add_lp]
  have hm1 : MemLp (fun ξ ↦ (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
      (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
        ((𝓕 (toComplexLp (Wkp.value 2 u₀)) : Lp ℂ 2 volume) : E → ℂ) ξ)) 2 volume :=
    memLp_smul_of_bound (Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp u₀)
      (Complex.continuous_ofReal.comp (by fun_prop)) fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hm2 : MemLp (fun ξ ↦
      (((1 + ‖ξ‖ ^ 2) * (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) : ℝ) : ℂ) •
        ((𝓕 (toComplexLp u₁) : Lp ℂ 2 volume) : E → ℂ) ξ) 2 volume :=
    memLp_smul_of_bound (Lp.memLp (𝓕 (toComplexLp u₁)))
      (Complex.continuous_ofReal.comp (by fun_prop)) fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_one_add_norm_sq_mul_sinc_le t ξ
  refine (hm1.add hm2).ae_eq ?_
  filter_upwards [Lp.coeFn_add (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))))
      (𝓕 (toComplexLp (plateSincOp t u₁))),
    fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.value 2 u₀),
    fourier_toComplexLp_plateSincOp_ae_eq t u₁] with ξ hadd hc hs
  rw [Pi.add_apply, hadd, Pi.add_apply, hc, hs, smul_add]
  congr 1
  · simp only [smul_smul]; ring_nf
  · simp only [smul_smul]; push_cast; ring_nf

/-- Constructive Fourier solution $u(t) \in W^{2,2}(E)$ of the homogeneous whole-space
biharmonic plate equation $u_{tt} + \Delta^2 u = 0$ with initial data $(u_0, u_1)$, lifting
`plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁` into $W^{2,2}(E)$. -/
def plateSolution (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    Wkp (volume : Measure E) ⊤ 2 2 :=
  ((Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier (E := E)).choose_spec.2
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq' (E := E))
      (plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁))
    (memLp_one_add_norm_sq_smul_fourier_plateData u₀ u₁ t)).1.exists.choose

/-- Exact $L^2$-value formula for `plateSolution`:
`Wkp.value 2 (plateSolution u₀ u₁ t) = plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁`. -/
@[simp, grind =]
theorem value_plateSolution (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    Wkp.value 2 (plateSolution u₀ u₁ t) = plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁ := by
  have hspec :=
    ((Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier (E := E)).choose_spec.2
      (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq' (E := E))
        (plateCosOp t (Wkp.value 2 u₀) + plateSincOp t u₁))
      (memLp_one_add_norm_sq_smul_fourier_plateData u₀ u₁ t)).1.exists.choose_spec
  exact (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq' (E := E))).injective hspec

/-- At $t = 0$, `plateSolution u₀ u₁ 0 = u₀`. -/
@[simp, grind =]
theorem plateSolution_zero (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    plateSolution u₀ u₁ 0 = u₀ :=
  Wkp.ext 2 (by simp)

/-- Weak Laplacian of the constructive Fourier plate solution:
`Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t) =
plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁`. -/
theorem weakLaplacianCLM_plateSolution (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t) =
      plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁ := by
  apply toComplexLp_injective
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  refine Lp.ext ?_
  have hf_val :
      ((𝓕 (toComplexLp (Wkp.value 2 (plateSolution u₀ u₁ t))) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
            ((𝓕 (toComplexLp (Wkp.value 2 u₀)) : Lp ℂ 2 volume) : E → ℂ) ξ +
          ((t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
            ((𝓕 (toComplexLp u₁) : Lp ℂ 2 volume) : E → ℂ) ξ := by
    rw [value_plateSolution, toComplexLp_add, fourier_add_lp]
    filter_upwards [Lp.coeFn_add (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))))
        (𝓕 (toComplexLp (plateSincOp t u₁))),
      fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.value 2 u₀),
      fourier_toComplexLp_plateSincOp_ae_eq t u₁] with ξ hadd hc hs
    rw [hadd, Pi.add_apply, hc, hs]
  have hf_rhs :
      ((𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁)) :
          Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
            ((𝓕 (toComplexLp (Wkp.weakLaplacianCLM u₀)) : Lp ℂ 2 volume) : E → ℂ) ξ -
          (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
            ((𝓕 (toComplexLp u₁) : Lp ℂ 2 volume) : E → ℂ) ξ := by
    rw [toComplexLp_sub, fourier_sub_lp]
    filter_upwards [Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀))))
        (𝓕 (toComplexLp (plateSinOp t u₁))),
      fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.weakLaplacianCLM u₀),
      fourier_toComplexLp_plateSinOp_ae_eq t u₁] with ξ hsub hc hs
    rw [hsub, Pi.sub_apply, hc, hs]
  filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq (plateSolution u₀ u₁ t),
    hf_val, hf_rhs, Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq u₀] with ξ hlap hval hrhs hlap0
  change ((𝓕 (toComplexLp (Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t))) :
      Lp ℂ 2 volume) : E → ℂ) ξ =
    ((𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁)) :
      Lp ℂ 2 volume) : E → ℂ) ξ
  rw [hlap, hval, hrhs, hlap0]
  have hsin : ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      ((t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) =
      (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_mul_sinc_eq_sin]
  simp only [smul_eq_mul]
  push_cast at hsin ⊢
  linear_combination -((𝓕 (toComplexLp u₁) : Lp ℂ 2 volume) : E → ℂ) ξ * hsin

private lemma continuous_plateSolution
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    Continuous (plateSolution u₀ u₁) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C, hCpos, hC⟩ := Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier (E := E)
  let F₀ : Lp ℂ 2 (volume : Measure E) :=
    (Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp u₀).toLp _
  let F₁ : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp u₁)
  let g₀ : ℝ → E → ℂ := fun s ξ ↦
    ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) - Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
      (F₀ : E → ℂ) ξ
  let g₁ : ℝ → E → ℂ := fun s ξ ↦
    (((1 + ‖ξ‖ ^ 2) * (s * Real.sinc (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
      t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) : ℝ) : ℂ) • (F₁ : E → ℂ) ξ
  have hg₀_mem (s : ℝ) : MemLp (g₀ s) 2 volume :=
    memLp_smul_of_bound (M := 2) (Lp.memLp F₀) (Complex.continuous_ofReal.comp (by fun_prop))
      fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)).trans_eq (by norm_num))
  have hg₁_mem (s : ℝ) : MemLp (g₁ s) 2 volume :=
    memLp_smul_of_bound (M := (|s| + (4 * π ^ 2)⁻¹) + (|t| + (4 * π ^ 2)⁻¹))
      (Lp.memLp F₁) (Complex.continuous_ofReal.comp (by fun_prop)) fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, mul_sub]
        exact (abs_sub _ _).trans (add_le_add (abs_one_add_norm_sq_mul_sinc_le s ξ)
          (abs_one_add_norm_sq_mul_sinc_le t ξ))
  have hg₀_tendsto :
      Tendsto (fun s ↦ (eLpNorm (g₀ s) 2 (volume : Measure E)).toReal) (𝓝 t) (𝓝 0) := by
    refine tendsto_norm_toLp_zero_of_ae_bound (Lp.memLp F₀).norm (C := 2) (by norm_num)
      (Eventually.of_forall fun s ↦ (hg₀_mem s).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun ξ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)).trans_eq (by norm_num)))
      (Eventually.of_forall fun ξ ↦ by
        have hcont : Continuous fun s : ℝ ↦
            ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
              Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (F₀ : E → ℂ) ξ :=
          (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const
        have ht := (hcont.continuousAt (x := t)).tendsto
        simpa only [sub_self, Complex.ofReal_zero, zero_smul] using ht)
  have hg₁_tendsto :
      Tendsto (fun s ↦ (eLpNorm (g₁ s) 2 (volume : Measure E)).toReal) (𝓝 t) (𝓝 0) := by
    let M : ℝ := 2 * (|t| + 1 + (4 * π ^ 2)⁻¹)
    refine tendsto_norm_toLp_zero_of_ae_bound (Lp.memLp F₁).norm (C := M) (by positivity)
      (Eventually.of_forall fun s ↦ (hg₁_mem s).aestronglyMeasurable) ?_
      (Eventually.of_forall fun ξ ↦ by
        have hcont : Continuous fun s : ℝ ↦
            (((1 + ‖ξ‖ ^ 2) * (s * Real.sinc (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
              t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) : ℝ) : ℂ) • (F₁ : E → ℂ) ξ :=
          (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const
        have ht := (hcont.continuousAt (x := t)).tendsto
        simpa only [sub_self, mul_zero, Complex.ofReal_zero, zero_smul] using ht)
    filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hs_abs : |s| ≤ |t| + 1 := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le t],
      by linarith [hs.2, le_abs_self t]⟩
    rw [mul_sub]
    calc |(1 + ‖ξ‖ ^ 2) * (s * Real.sinc (s * (4 * π ^ 2 * ‖ξ‖ ^ 2))) -
            (1 + ‖ξ‖ ^ 2) * (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))|
        ≤ |(1 + ‖ξ‖ ^ 2) * (s * Real.sinc (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| +
            |(1 + ‖ξ‖ ^ 2) * (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| := abs_sub _ _
      _ ≤ (|s| + (4 * π ^ 2)⁻¹) + (|t| + (4 * π ^ 2)⁻¹) :=
          add_le_add (abs_one_add_norm_sq_mul_sinc_le s ξ) (abs_one_add_norm_sq_mul_sinc_le t ξ)
      _ ≤ M := by dsimp [M]; linarith
  have hnorm_le (s : ℝ) : ‖plateSolution u₀ u₁ s - plateSolution u₀ u₁ t‖ ≤
      C * ((eLpNorm (g₀ s) 2 (volume : Measure E)).toReal +
        (eLpNorm (g₁ s) 2 (volume : Measure E)).toReal) := by
    have hf : MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
        ((𝓕 (Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          (volume_restrict_top_eq' (E := E))
          (Wkp.value 2 (plateSolution u₀ u₁ s - plateSolution u₀ u₁ t)))) :
            Lp ℂ 2 volume) : E → ℂ) ξ) 2 volume := by
      simpa only [← toComplexLp_def] using
        Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp
          (plateSolution u₀ u₁ s - plateSolution u₀ u₁ t)
    have hle := (hC _ hf).2 (plateSolution u₀ u₁ s - plateSolution u₀ u₁ t) rfl
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
    have hae : (((hf.toLp _ : Lp ℂ 2 volume) : E → ℂ)) =ᵐ[volume] g₀ s + g₁ s := by
      have hval_sub : Wkp.value 2 (plateSolution u₀ u₁ s - plateSolution u₀ u₁ t) =
          (plateCosOp s (Wkp.value 2 u₀) - plateCosOp t (Wkp.value 2 u₀)) +
            (plateSincOp s u₁ - plateSincOp t u₁) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply,
          value_plateSolution, value_plateSolution]
        abel
      have hf_eq :
          𝓕 (toComplexLp (Wkp.value 2 (plateSolution u₀ u₁ s - plateSolution u₀ u₁ t))) =
            (𝓕 (toComplexLp (plateCosOp s (Wkp.value 2 u₀))) -
              𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀)))) +
            (𝓕 (toComplexLp (plateSincOp s u₁)) - 𝓕 (toComplexLp (plateSincOp t u₁))) := by
        rw [hval_sub, toComplexLp_add, toComplexLp_sub, toComplexLp_sub, fourier_add_lp,
          fourier_sub_lp, fourier_sub_lp]
      filter_upwards [hf.coeFn_toLp,
        (Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp u₀).coeFn_toLp,
        Lp.coeFn_add (𝓕 (toComplexLp (plateCosOp s (Wkp.value 2 u₀))) -
            𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))))
          (𝓕 (toComplexLp (plateSincOp s u₁)) - 𝓕 (toComplexLp (plateSincOp t u₁))),
        Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp s (Wkp.value 2 u₀))))
          (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀)))),
        Lp.coeFn_sub (𝓕 (toComplexLp (plateSincOp s u₁))) (𝓕 (toComplexLp (plateSincOp t u₁))),
        fourier_toComplexLp_plateCosOp_ae_eq s (Wkp.value 2 u₀),
        fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.value 2 u₀),
        fourier_toComplexLp_plateSincOp_ae_eq s u₁,
        fourier_toComplexLp_plateSincOp_ae_eq t u₁]
        with ξ hL hF0 hadd hsub0 hsub1 hcs hct hss hst
      rw [hL, ← toComplexLp_def, hf_eq, hadd, Pi.add_apply, hsub0, Pi.sub_apply, hsub1,
        Pi.sub_apply, hcs, hct, hss, hst]
      simp only [Pi.add_apply, g₀, g₁, F₀, F₁, hF0]
      push_cast; simp only [smul_eq_mul]; ring
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    calc (eLpNorm (g₀ s + g₁ s) 2 (volume : Measure E)).toReal
        ≤ (eLpNorm (g₀ s) 2 (volume : Measure E) +
            eLpNorm (g₁ s) 2 (volume : Measure E)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2
            ⟨(hg₀_mem s).eLpNorm_lt_top.ne, (hg₁_mem s).eLpNorm_lt_top.ne⟩)
            (eLpNorm_add_le one_le_two)
      _ = (eLpNorm (g₀ s) 2 (volume : Measure E)).toReal +
            (eLpNorm (g₁ s) 2 (volume : Measure E)).toReal :=
          ENNReal.toReal_add (hg₀_mem s).eLpNorm_lt_top.ne (hg₁_mem s).eLpNorm_lt_top.ne
  have hrhs : Tendsto (fun s ↦
      C * ((eLpNorm (g₀ s) 2 (volume : Measure E)).toReal +
        (eLpNorm (g₁ s) 2 (volume : Measure E)).toReal)) (𝓝 t) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (hg₀_tendsto.add hg₁_tendsto)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hrhs

private lemma abs_slope_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : ∀ r, |f' r| ≤ C)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    |(f (t + h) - f t) / h| ≤ C := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun r ↦ (hf r).continuousAt
  rcases lt_or_gt_of_ne hh with hh0 | hh0
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t + h < t)
      hcont.continuousOn (fun r _ ↦ hf r)
    rw [show (f (t + h) - f t) / h = (f t - f (t + h)) / (t - (t + h)) by
      have : t - (t + h) = -h := by ring
      rw [this, div_neg, ← neg_div, neg_sub], ← hc]
    exact hf' c
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + h)
      hcont.continuousOn (fun r _ ↦ hf r)
    rw [show (f (t + h) - f t) / h = (f (t + h) - f t) / (t + h - t) by
      have : t + h - t = h := by ring
      rw [this], ← hc]
    exact hf' c

private lemma hasDerivAt_mul_sinc (ω s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r * Real.sinc (r * ω)) (Real.cos (s * ω)) s := by
  by_cases hω : ω = 0
  · subst hω
    have hid : (fun r : ℝ ↦ r * Real.sinc (r * 0)) = id := by ext1 r; simp
    rw [hid, mul_zero, Real.cos_zero]
    exact hasDerivAt_id s
  · have heq : (fun r : ℝ ↦ r * Real.sinc (r * ω)) = fun r : ℝ ↦ Real.sin (r * ω) / ω := by
      ext1 r
      by_cases hr : r = 0
      · simp [hr]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hr hω)]; field_simp [hω]
    rw [heq]
    have hd := (((hasDerivAt_id s).mul_const ω).sin).div_const ω
    refine hd.congr_deriv ?_
    simp [hω]

/-- Time-differentiability of `t ↦ Wkp.value 2 (plateSolution u₀ u₁ t)` in $L^2(E)$ with
derivative `plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁`. -/
theorem hasDerivAt_value_plateSolution (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    HasDerivAt (fun s ↦ Wkp.value 2 (plateSolution u₀ u₁ s))
      (plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁) t := by
  let v := plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁
  change HasDerivAt (fun s ↦ Wkp.value 2 (plateSolution u₀ u₁ s)) v t
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  let A : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.weakLaplacianCLM u₀))
  let B : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp u₁)
  let U₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.value 2 u₀))
  let err : ℝ → E → ℂ := fun h ξ ↦
    ((h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) +
      (4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
        (U₀ : E → ℂ) ξ +
      ((h⁻¹ * ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (B : E → ℂ) ξ
  have herr_meas (h : ℝ) : AEStronglyMeasurable (err h) (volume : Measure E) :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable U₀)).add
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable B))
  have herr_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ ξ ∂(volume : Measure E),
      ‖err h ξ‖ ≤ 2 * ‖‖(A : E → ℂ) ξ‖ + ‖(B : E → ℂ) ξ‖‖ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq u₀] with ξ hlap0
    have hA_norm : (4 * π ^ 2 * ‖ξ‖ ^ 2) * ‖(U₀ : E → ℂ) ξ‖ = ‖(A : E → ℂ) ξ‖ := by
      change (4 * π ^ 2 * ‖ξ‖ ^ 2) * ‖(U₀ : E → ℂ) ξ‖ =
        ‖((𝓕 (toComplexLp (Wkp.weakLaplacianCLM u₀)) : Lp ℂ 2 volume) : E → ℂ) ξ‖
      rw [hlap0, norm_smul, norm_neg]
      simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_norm, U₀]
    have hcos_sl : |h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      rw [mul_comm, ← div_eq_mul_inv]
      refine (abs_slope_le_of_hasDerivAt
        (f := fun r ↦ Real.cos (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (f' := fun r ↦ -(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (fun r ↦ (((hasDerivAt_id r).mul_const _).cos).congr_deriv (by simp; ring))
        (fun r ↦ by
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
        t hh)
    have hsinc_sl : |h⁻¹ * ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
        t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| ≤ 1 := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact abs_slope_le_of_hasDerivAt
        (f := fun r ↦ r * Real.sinc (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (f' := fun r ↦ Real.cos (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (hasDerivAt_mul_sinc _) (fun r ↦ Real.abs_cos_le_one _) t hh
    have h1 : ‖((h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) +
        (4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
          (U₀ : E → ℂ) ξ‖ ≤ 2 * ‖(A : E → ℂ) ξ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← hA_norm]
      have htri : |h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
            Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) +
          (4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))| ≤
          2 * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
        calc _ ≤ |h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
                Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))| +
              |(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))| := abs_add_le _ _
          _ ≤ (4 * π ^ 2 * ‖ξ‖ ^ 2) + (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
              gcongr
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          _ = 2 * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by ring
      calc _ ≤ (2 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * ‖(U₀ : E → ℂ) ξ‖ :=
            mul_le_mul_of_nonneg_right htri (norm_nonneg _)
        _ = 2 * ((4 * π ^ 2 * ‖ξ‖ ^ 2) * ‖(U₀ : E → ℂ) ξ‖) := by ring
    have h2 : ‖((h⁻¹ * ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (B : E → ℂ) ξ‖ ≤
        2 * ‖(B : E → ℂ) ξ‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (abs_sub _ _).trans
        ((add_le_add hsinc_sl (Real.abs_cos_le_one _)).trans_eq (by norm_num))
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (norm_add_le _ _).trans (by linarith)
  have herr_lim : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun h ↦ err h ξ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine Eventually.of_forall fun ξ ↦ ?_
    have hcos_der : HasDerivAt (fun r ↦ Real.cos (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) t :=
      (((hasDerivAt_id t).mul_const _).cos).congr_deriv (by simp; ring)
    have hcos_sl : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) (𝓝[≠] 0)
        (𝓝 (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.1 hcos_der
    have hsinc_sl : Tendsto (fun h : ℝ ↦ h⁻¹ *
        ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) (𝓝[≠] 0)
        (𝓝 (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) := by
      simpa [smul_eq_mul] using
        hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_mul_sinc (4 * π ^ 2 * ‖ξ‖ ^ 2) t)
    have h1 : Tendsto (fun h : ℝ ↦ ((h⁻¹ * (Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) +
        (4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
          (U₀ : E → ℂ) ξ) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hcos_sl.add (tendsto_const_nhds (x :=
          (4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))))).smul_const
        ((U₀ : E → ℂ) ξ)
      simpa using h0
    have h2 : Tendsto (fun h : ℝ ↦ ((h⁻¹ * ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) -
        Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (B : E → ℂ) ξ) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hsinc_sl.sub (tendsto_const_nhds (x := Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))))).smul_const
        ((B : E → ℂ) ξ)
      simpa using h0
    simpa [err] using h1.add h2
  have hlim := tendsto_norm_toLp_zero_of_ae_bound ((Lp.memLp A).norm.add (Lp.memLp B).norm)
    (by norm_num) (Eventually.of_forall herr_meas) herr_bound herr_lim
  refine hlim.congr' (Eventually.of_forall fun h ↦ ?_)
  have heq_norm : ‖h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
      Wkp.value 2 (plateSolution u₀ u₁ t)) - v‖ =
      (eLpNorm (err h) 2 (volume : Measure E)).toReal := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    have hv_f : 𝓕 (toComplexLp v) = 𝓕 (toComplexLp (plateSinOp t (Wkp.weakLaplacianCLM u₀))) +
        𝓕 (toComplexLp (plateCosOp t u₁)) := by
      dsimp only [v]; rw [toComplexLp_add, fourier_add_lp]
    have hsub_lp :
        𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
          Wkp.value 2 (plateSolution u₀ u₁ t)) - v)) =
          𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
            Wkp.value 2 (plateSolution u₀ u₁ t)))) - 𝓕 (toComplexLp v) := by
      rw [toComplexLp_sub, fourier_sub_lp]
    have hm0 :
        𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
          Wkp.value 2 (plateSolution u₀ u₁ t)))) =
          (h⁻¹ : ℂ) • ((𝓕 (toComplexLp (plateCosOp (t + h) (Wkp.value 2 u₀))) +
              𝓕 (toComplexLp (plateSincOp (t + h) u₁))) -
            (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))) +
              𝓕 (toComplexLp (plateSincOp t u₁)))) := by
      rw [toComplexLp_smul, toComplexLp_sub, value_plateSolution, value_plateSolution,
        toComplexLp_add, toComplexLp_add, fourier_smul_lp, fourier_sub_lp, fourier_add_lp,
        fourier_add_lp, Complex.ofReal_inv]
    filter_upwards [Lp.coeFn_sub
        (𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
          Wkp.value 2 (plateSolution u₀ u₁ t)))))
        (𝓕 (toComplexLp v)),
      Lp.coeFn_smul (h⁻¹ : ℂ) ((𝓕 (toComplexLp (plateCosOp (t + h) (Wkp.value 2 u₀))) +
          𝓕 (toComplexLp (plateSincOp (t + h) u₁))) -
        (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))) +
          𝓕 (toComplexLp (plateSincOp t u₁)))),
      Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp (t + h) (Wkp.value 2 u₀))) +
          𝓕 (toComplexLp (plateSincOp (t + h) u₁)))
        (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))) +
          𝓕 (toComplexLp (plateSincOp t u₁))),
      Lp.coeFn_add (𝓕 (toComplexLp (plateCosOp (t + h) (Wkp.value 2 u₀))))
        (𝓕 (toComplexLp (plateSincOp (t + h) u₁))),
      Lp.coeFn_add (𝓕 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))))
        (𝓕 (toComplexLp (plateSincOp t u₁))),
      Lp.coeFn_add (𝓕 (toComplexLp (plateSinOp t (Wkp.weakLaplacianCLM u₀))))
        (𝓕 (toComplexLp (plateCosOp t u₁))),
      fourier_toComplexLp_plateCosOp_ae_eq (t + h) (Wkp.value 2 u₀),
      fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.value 2 u₀),
      fourier_toComplexLp_plateSincOp_ae_eq (t + h) u₁,
      fourier_toComplexLp_plateSincOp_ae_eq t u₁,
      fourier_toComplexLp_plateSinOp_ae_eq t (Wkp.weakLaplacianCLM u₀),
      fourier_toComplexLp_plateCosOp_ae_eq t u₁,
      Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq u₀]
      with ξ hsub hsm hsub2 ha1 ha2 hav hcs1 hcs2 hss1 hss2 hsin hc1 hlap0
    have h1 : ((𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
        Wkp.value 2 (plateSolution u₀ u₁ t)) - v)) : Lp ℂ 2 volume) : E → ℂ) ξ =
        ((𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
          Wkp.value 2 (plateSolution u₀ u₁ t)))) : Lp ℂ 2 volume) : E → ℂ) ξ -
        ((𝓕 (toComplexLp v) : Lp ℂ 2 volume) : E → ℂ) ξ := by
      rw [hsub_lp, hsub, Pi.sub_apply]
    have h2 : ((𝓕 (toComplexLp (h⁻¹ • (Wkp.value 2 (plateSolution u₀ u₁ (t + h)) -
        Wkp.value 2 (plateSolution u₀ u₁ t)))) : Lp ℂ 2 volume) : E → ℂ) ξ =
        (h⁻¹ : ℂ) * ((Real.cos ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (U₀ : E → ℂ) ξ +
          ((t + h) * Real.sinc ((t + h) * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) • (B : E → ℂ) ξ -
          ((Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (U₀ : E → ℂ) ξ +
            (t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) • (B : E → ℂ) ξ)) := by
      rw [hm0, hsm, Pi.smul_apply, hsub2, Pi.sub_apply, ha1, ha2, Pi.add_apply, Pi.add_apply,
        hcs1, hcs2, hss1, hss2]
      simp only [smul_eq_mul, Complex.real_smul]; rfl
    have h3 : ((𝓕 (toComplexLp v) : Lp ℂ 2 volume) : E → ℂ) ξ =
        (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (A : E → ℂ) ξ +
          (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (B : E → ℂ) ξ := by
      rw [hv_f, hav, Pi.add_apply, hsin, hc1, smul_eq_mul, smul_eq_mul]
    rw [h1, h2, h3]
    have hA_eq : (A : E → ℂ) ξ = -((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (U₀ : E → ℂ) ξ := by
      simpa [A, U₀, smul_eq_mul] using hlap0
    rw [hA_eq]
    simp only [err, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  exact heq_norm.symm

/-- Exact formula for the time derivative of `s ↦ Wkp.value 2 (plateSolution u₀ u₁ s)`:
`deriv (fun s ↦ Wkp.value 2 (plateSolution u₀ u₁ s)) t =
plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁`. -/
theorem deriv_value_plateSolution (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) (t : ℝ) :
    deriv (fun s ↦ Wkp.value 2 (plateSolution u₀ u₁ s)) t =
      plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁ :=
  (hasDerivAt_value_plateSolution u₀ u₁ t).deriv

private lemma continuous_plateCosOp_apply
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    Continuous fun t ↦ plateCosOp t f := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp f)
  have hlim := tendsto_norm_toLp_zero_of_ae_bound (Lp.memLp F).norm (C := 2) (by norm_num)
    (F := fun s ξ ↦ ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
      Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (F : E → ℂ) ξ)
    (Eventually.of_forall fun s ↦
      (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun ξ ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
        (Real.abs_cos_le_one _)).trans_eq (by norm_num)))
    (Eventually.of_forall fun ξ ↦ by
      have hcont : Continuous fun s : ℝ ↦ ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (F : E → ℂ) ξ :=
        (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const
      have ht := (hcont.continuousAt (x := t)).tendsto
      simpa only [sub_self, Complex.ofReal_zero, zero_smul] using ht)
  refine hlim.congr fun s ↦ ?_
  rw [← norm_toComplexLp, toComplexLp_sub, ← Lp.norm_fourier_eq, fourier_sub_lp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards
    [Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp s f))) (𝓕 (toComplexLp (plateCosOp t f))),
    fourier_toComplexLp_plateCosOp_ae_eq s f, fourier_toComplexLp_plateCosOp_ae_eq t f]
    with ξ hsub hs ht
  rw [hsub, Pi.sub_apply, hs, ht, ← sub_smul]; push_cast; rfl

private lemma continuous_plateSinOp_apply
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    Continuous fun t ↦ plateSinOp t f := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp f)
  have hlim := tendsto_norm_toLp_zero_of_ae_bound (Lp.memLp F).norm (C := 2) (by norm_num)
    (F := fun s ξ ↦ ((Real.sin (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
      Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (F : E → ℂ) ξ)
    (Eventually.of_forall fun s ↦
      (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun ξ ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _)).trans_eq (by norm_num)))
    (Eventually.of_forall fun ξ ↦ by
      have hcont : Continuous fun s : ℝ ↦ ((Real.sin (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) -
          Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • (F : E → ℂ) ξ :=
        (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const
      have ht := (hcont.continuousAt (x := t)).tendsto
      simpa only [sub_self, Complex.ofReal_zero, zero_smul] using ht)
  refine hlim.congr fun s ↦ ?_
  rw [← norm_toComplexLp, toComplexLp_sub, ← Lp.norm_fourier_eq, fourier_sub_lp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards
    [Lp.coeFn_sub (𝓕 (toComplexLp (plateSinOp s f))) (𝓕 (toComplexLp (plateSinOp t f))),
    fourier_toComplexLp_plateSinOp_ae_eq s f, fourier_toComplexLp_plateSinOp_ae_eq t f]
    with ξ hsub hs ht
  rw [hsub, Pi.sub_apply, hs, ht, ← sub_smul]; push_cast; rfl

private lemma hasDerivAt_inner_velocity_plateSolution
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (ψ : Wkp (volume : Measure E) ⊤ 2 2) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (plateSolution u₀ u₁ τ)) s, Wkp.value 2 ψ⟫_ℝ)
      (-⟪Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t), Wkp.weakLaplacianCLM ψ⟫_ℝ) t := by
  let A : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.weakLaplacianCLM u₀))
  let B : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp u₁)
  let P : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.value 2 ψ))
  let Q : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.weakLaplacianCLM ψ))
  let F : ℝ → E → ℂ := fun s ξ ↦
    ((Real.sin (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * star ((A : E → ℂ) ξ) +
      (Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * star ((B : E → ℂ) ξ)) * (P : E → ℂ) ξ
  let F' : ℝ → E → ℂ := fun s ξ ↦
    ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * star ((A : E → ℂ) ξ) -
      (Real.sin (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * star ((B : E → ℂ) ξ)) *
      (((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (P : E → ℂ) ξ)
  let bound : E → ℝ := fun ξ ↦ (‖(A : E → ℂ) ξ‖ + ‖(B : E → ℂ) ξ‖) * ‖(Q : E → ℂ) ξ‖
  have hF_meas (s : ℝ) : AEStronglyMeasurable (F s) (volume : Measure E) :=
    (((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable A).star).add
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable B).star)).mul (Lp.aestronglyMeasurable P)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume : Measure E) :=
    (((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable A).star).sub
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable B).star)).mul
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable P))
  have hF_int : Integrable (F t) (volume : Measure E) := by
    refine (((Lp.memLp A).norm.add (Lp.memLp B).norm).integrable_mul (Lp.memLp P).norm).mono'
      (hF_meas t) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hbound_int : Integrable bound (volume : Measure E) :=
    ((Lp.memLp A).norm.add (Lp.memLp B).norm).integrable_mul (Lp.memLp Q).norm
  have h_bound : ∀ᵐ ξ ∂(volume : Measure E), ∀ s ∈ Set.univ, ‖F' s ξ‖ ≤ bound ξ := by
    filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq ψ] with ξ hψ s _
    have hQ : ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (P : E → ℂ) ξ = -(Q : E → ℂ) ξ := by
      change ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (P : E → ℂ) ξ =
        -((𝓕 (toComplexLp (Wkp.weakLaplacianCLM ψ)) : Lp ℂ 2 volume) : E → ℂ) ξ
      rw [hψ, smul_eq_mul]; push_cast; ring
    dsimp only [F', bound]
    rw [hQ, norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have h_diff : ∀ᵐ ξ ∂(volume : Measure E), ∀ s ∈ Set.univ,
      HasDerivAt (F · ξ) (F' s ξ) s := by
    refine Eventually.of_forall fun ξ s _ ↦ ?_
    have hsin : HasDerivAt (fun r : ℝ ↦ (Real.sin (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ))
        ((Real.cos (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * (1 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).mul_const (4 * π ^ 2 * ‖ξ‖ ^ 2)).sin)
    have hcos : HasDerivAt (fun r : ℝ ↦ (Real.cos (r * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ))
        ((-Real.sin (s * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * (1 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).mul_const (4 * π ^ 2 * ‖ξ‖ ^ 2)).cos)
    have hcomb := (((hsin.mul_const (star ((A : E → ℂ) ξ))).add
      (hcos.mul_const (star ((B : E → ℂ) ξ)))).mul_const ((P : E → ℂ) ξ))
    refine hcomb.congr_deriv ?_
    dsimp only [F']; push_cast; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmain
  have hLHS : (fun s ↦ Complex.reCLM (∫ ξ, F s ξ ∂(volume : Measure E))) =
      fun s ↦ ⟪deriv (fun τ ↦ Wkp.value 2 (plateSolution u₀ u₁ τ)) s, Wkp.value 2 ψ⟫_ℝ := by
    ext1 s
    rw [deriv_value_plateSolution, Complex.reCLM_apply]
    have hinner : ((⟪plateSinOp s (Wkp.weakLaplacianCLM u₀) + plateCosOp s u₁,
        Wkp.value 2 ψ⟫_ℝ : ℝ) : ℂ) = ∫ ξ, F s ξ ∂(volume : Measure E) := by
      rw [← inner_toComplexLp, ← Lp.inner_fourier_eq, L2.inner_def]
      simp_rw [toComplexLp_add, fourier_add_lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (𝓕 (toComplexLp (plateSinOp s (Wkp.weakLaplacianCLM u₀))))
          (𝓕 (toComplexLp (plateCosOp s u₁))),
        fourier_toComplexLp_plateSinOp_ae_eq s (Wkp.weakLaplacianCLM u₀),
        fourier_toComplexLp_plateCosOp_ae_eq s u₁] with ξ hadd hsin hcos
      rw [RCLike.inner_apply, hadd, Pi.add_apply, hsin, hcos]
      simp only [F, A, B, P, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.star_def]
      ring
    rw [← hinner, Complex.ofReal_re]
  have hRHS : Complex.reCLM (∫ ξ, F' t ξ ∂(volume : Measure E)) =
      -⟪Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t), Wkp.weakLaplacianCLM ψ⟫_ℝ := by
    have hint_eq : ∫ ξ, F' t ξ ∂(volume : Measure E) =
        -((⟪Wkp.weakLaplacianCLM (plateSolution u₀ u₁ t), Wkp.weakLaplacianCLM ψ⟫_ℝ : ℝ) : ℂ) := by
      rw [← inner_toComplexLp, ← Lp.inner_fourier_eq, L2.inner_def, ← integral_neg,
        weakLaplacianCLM_plateSolution, toComplexLp_sub, fourier_sub_lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀))))
          (𝓕 (toComplexLp (plateSinOp t u₁))),
        fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.weakLaplacianCLM u₀),
        fourier_toComplexLp_plateSinOp_ae_eq t u₁,
        Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq ψ] with ξ hsub hc hs hψ
      have hQ : ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (P : E → ℂ) ξ = -(Q : E → ℂ) ξ := by
        change ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (P : E → ℂ) ξ =
          -((𝓕 (toComplexLp (Wkp.weakLaplacianCLM ψ)) : Lp ℂ 2 volume) : E → ℂ) ξ
        rw [hψ, smul_eq_mul]; push_cast; ring
      dsimp only [F']
      rw [hQ, RCLike.inner_apply, hsub, Pi.sub_apply, hc, hs]
      simp only [A, B, Q, smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal, Complex.star_def]
      ring
    rw [Complex.reCLM_apply, hint_eq, Complex.neg_re, Complex.ofReal_re]
  rwa [← hLHS, ← hRHS]

/-- **Constructive existence**: for every $(u_0, u_1) \in W^{2,2}(E) \times L^2(E)$,
`plateSolution u₀ u₁` is a global energy solution of the biharmonic plate equation. -/
theorem plateSolution_isPlateEnergySolution
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    IsPlateEnergySolution (plateSolution u₀ u₁) u₀ u₁ := by
  rw [isPlateEnergySolution_def]
  refine ⟨continuous_plateSolution u₀ u₁,
    fun t ↦ (hasDerivAt_value_plateSolution u₀ u₁ t).differentiableAt, ?_,
    plateSolution_zero u₀ u₁, ?_,
    fun ψ t ↦ hasDerivAt_inner_velocity_plateSolution u₀ u₁ ψ t⟩
  · simp_rw [deriv_value_plateSolution]
    exact (continuous_plateSinOp_apply (Wkp.weakLaplacianCLM u₀)).add
      (continuous_plateCosOp_apply u₁)
  · rw [deriv_value_plateSolution, plateSinOp_zero, plateCosOp_zero,
      zero_apply, ContinuousLinearMap.id_apply, zero_add]

/-- Any energy solution with initial data $(u_0, u_1)$ coincides with `plateSolution u₀ u₁`. -/
theorem eq_plateSolution_of_isPlateEnergySolution
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) :
    u = plateSolution u₀ u₁ :=
  eq_of_isPlateEnergySolution hu (plateSolution_isPlateEnergySolution u₀ u₁)

/-- **Global well-posedness**: for every $(u_0, u_1) \in W^{2,2}(E) \times L^2(E)$, there exists a
unique global energy solution of the whole-space biharmonic plate equation. -/
theorem existsUnique_isPlateEnergySolution
    (u₀ : Wkp (volume : Measure E) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ∃! u : ℝ → Wkp (volume : Measure E) ⊤ 2 2, IsPlateEnergySolution u u₀ u₁ :=
  ⟨plateSolution u₀ u₁, plateSolution_isPlateEnergySolution u₀ u₁,
    fun _ hu ↦ eq_plateSolution_of_isPlateEnergySolution hu⟩

end ConstructiveSolution

end TauCeti.PDE
