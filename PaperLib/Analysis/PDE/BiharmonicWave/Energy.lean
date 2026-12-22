module

public import PaperLib.Analysis.Fourier.WeightedMoment.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Solution

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Plate Energy Conservation, Angular-Frequency Representation, and Witnesses

This module proves exact energy conservation, the angular-frequency Fourier representation
formula, and concrete positive and negative 3D Gaussian witnesses for the whole-space biharmonic
plate equation $u_{tt} + \Delta^2 u = 0$:

1. **Energy conservation** (`TauCeti.PDE.plateEnergy_eq_zero`):
   every energy solution satisfies $\mathcal{E}(u, t) = \mathcal{E}(u, 0)$ for all
   $t \in \mathbb{R}$, proved pointwise on the Fourier side from the orthogonal rotation identity
   $|sa + cb|^2 + |ca - sb|^2 = |a|^2 + |b|^2$.
2. **Angular-frequency Fourier representation** (`TauCeti.PDE.angFourierL2_plateSolution_ae_eq`,
   `TauCeti.PDE.mul_sinc_mul_norm_sq_eq_sin_div_norm_sq`,
   `TauCeti.PDE.angFourierL2_plateSolution_ae_eq_div`):
   for every energy solution $u$ with initial data $(u_0, u_1)$,
   $\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u(t)))(\xi)
   = \cos(t\|\xi\|^2)\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_0))(\xi)
   + t\,\mathrm{sinc}(t\|\xi\|^2)\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_1))(\xi)$
   almost everywhere, and in dimension $1 \le \dim_{\mathbb{R}} E$ the second coefficient agrees
   almost everywhere with $\sin(t\|\xi\|^2)/\|\xi\|^2$.
3. **Weak-Laplacian injectivity and 3D Gaussian witnesses**
   (`TauCeti.PDE.eq_zero_of_weakLaplacianCLM_eq_zero`,
   `TauCeti.PDE.exists_nontrivial_plateEnergySolution`,
   `TauCeti.PDE.exists_not_isPlateEnergySolution_const`):
   injectivity of $\Delta_w$ when $1 \le \dim_{\mathbb{R}} E$, a nontrivial Gaussian energy
   solution on `EuclideanSpace ℝ (Fin 3)` with strictly positive energy, and a proof that a
   nonzero constant-in-time Gaussian trajectory fails `IsPlateEnergySolution`.

## Main declarations

* `TauCeti.PDE.plateEnergy_eq_zero`.
* `TauCeti.PDE.angFourierL2_plateSolution_ae_eq`,
  `TauCeti.PDE.mul_sinc_mul_norm_sq_eq_sin_div_norm_sq`,
  `TauCeti.PDE.angFourierL2_plateSolution_ae_eq_div`.
* `TauCeti.PDE.eq_zero_of_weakLaplacianCLM_eq_zero`,
  `TauCeti.PDE.exists_nontrivial_plateEnergySolution`,
  `TauCeti.PDE.exists_not_isPlateEnergySolution_const`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace SchwartzMap

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-! ### Energy Conservation and Angular-Frequency Fourier Representation -/

section EnergyConservationAndAngular

private lemma fourier_add_lp' (f g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  map_add (Lp.fourierTransformₗᵢ E ℂ) f g

private lemma fourier_sub_lp' (f g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (Lp.fourierTransformₗᵢ E ℂ) f g

private lemma norm_sq_add_norm_sq_rotation {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (a b : ℂ) :
    ‖(s : ℂ) * a + (c : ℂ) * b‖ ^ 2 + ‖(c : ℂ) * a - (s : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * hsc

/-- **Exact energy conservation**: for every energy solution $u$ of the biharmonic plate equation
and every $t \in \mathbb{R}$, $\mathcal{E}(u, t) = \mathcal{E}(u, 0)$. -/
theorem plateEnergy_eq_zero
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    plateEnergy u t = plateEnergy u 0 := by
  rw [eq_plateSolution_of_isPlateEnergySolution hu]
  rw [plateEnergy_def, deriv_value_plateSolution, weakLaplacianCLM_plateSolution,
    plateEnergy_zero_of_isPlateEnergySolution (plateSolution_isPlateEnergySolution u₀ u₁)]
  congr 1
  let F₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (toComplexLp (plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁))
  let F₂ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁))
  let A : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp (Wkp.weakLaplacianCLM u₀))
  let B : Lp ℂ 2 (volume : Measure E) := 𝓕 (toComplexLp u₁)
  have hn1 : ‖plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁‖ = ‖F₁‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq]
  have hn2 : ‖plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁‖ = ‖F₂‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq]
  have hnA : ‖Wkp.weakLaplacianCLM u₀‖ = ‖A‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq]
  have hnB : ‖u₁‖ = ‖B‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq]
  have hL : ‖plateSinOp t (Wkp.weakLaplacianCLM u₀) + plateCosOp t u₁‖ ^ 2 +
      ‖plateCosOp t (Wkp.weakLaplacianCLM u₀) - plateSinOp t u₁‖ ^ 2 =
      ∫ ξ : E, (‖(F₁ : E → ℂ) ξ‖ ^ 2 + ‖(F₂ : E → ℂ) ξ‖ ^ 2) := by
    rw [hn1, hn2, ← Lp.integral_norm_sq_eq_norm_sq F₁, ← Lp.integral_norm_sq_eq_norm_sq F₂,
      ← integral_add ((Lp.memLp F₁).integrable_norm_pow two_ne_zero)
        ((Lp.memLp F₂).integrable_norm_pow two_ne_zero)]
  have hR : ‖u₁‖ ^ 2 + ‖Wkp.weakLaplacianCLM u₀‖ ^ 2 =
      ∫ ξ : E, (‖(A : E → ℂ) ξ‖ ^ 2 + ‖(B : E → ℂ) ξ‖ ^ 2) := by
    rw [add_comm (‖u₁‖ ^ 2), hnA, hnB, ← Lp.integral_norm_sq_eq_norm_sq A,
      ← Lp.integral_norm_sq_eq_norm_sq B,
      ← integral_add ((Lp.memLp A).integrable_norm_pow two_ne_zero)
        ((Lp.memLp B).integrable_norm_pow two_ne_zero)]
  rw [hL, hR]
  refine integral_congr_ae ?_
  have hF₁ : F₁ = 𝓕 (toComplexLp (plateSinOp t (Wkp.weakLaplacianCLM u₀))) +
      𝓕 (toComplexLp (plateCosOp t u₁)) := by
    dsimp only [F₁]; rw [toComplexLp_add, fourier_add_lp']
  have hF₂ : F₂ = 𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀))) -
      𝓕 (toComplexLp (plateSinOp t u₁)) := by
    dsimp only [F₂]; rw [toComplexLp_sub, fourier_sub_lp']
  filter_upwards [Lp.coeFn_add (𝓕 (toComplexLp (plateSinOp t (Wkp.weakLaplacianCLM u₀))))
      (𝓕 (toComplexLp (plateCosOp t u₁))),
    Lp.coeFn_sub (𝓕 (toComplexLp (plateCosOp t (Wkp.weakLaplacianCLM u₀))))
      (𝓕 (toComplexLp (plateSinOp t u₁))),
    fourier_toComplexLp_plateSinOp_ae_eq t (Wkp.weakLaplacianCLM u₀),
    fourier_toComplexLp_plateCosOp_ae_eq t u₁,
    fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.weakLaplacianCLM u₀),
    fourier_toComplexLp_plateSinOp_ae_eq t u₁] with ξ h1 h2 hs1 hc1 hc2 hs2
  have hF1_xi : (F₁ : E → ℂ) ξ = (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (A : E → ℂ) ξ +
      (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (B : E → ℂ) ξ := by
    rw [hF₁, h1, Pi.add_apply, hs1, hc1]; rfl
  have hF2_xi : (F₂ : E → ℂ) ξ = (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (A : E → ℂ) ξ -
      (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * (B : E → ℂ) ξ := by
    rw [hF₂, h2, Pi.sub_apply, hc2, hs2]; rfl
  rw [hF1_xi, hF2_xi]
  exact norm_sq_add_norm_sq_rotation (Real.sin_sq_add_cos_sq _) ((A : E → ℂ) ξ) ((B : E → ℂ) ξ)

/-- **Angular-frequency Fourier representation of plate solutions**: for every energy solution $u$
and every $t \in \mathbb{R}$,
$\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u(t)))(\xi)
= \cos(t\|\xi\|^2)\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_0))(\xi)
+ t\,\mathrm{sinc}(t\|\xi\|^2)\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_1))(\xi)$
for almost every $\xi \in E$. -/
theorem angFourierL2_plateSolution_ae_eq
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    (angFourierL2 (toComplexLp (Wkp.value 2 (u t))) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : E → ℂ) ξ +
        ((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (angFourierL2 (toComplexLp u₁) : E → ℂ) ξ := by
  rw [eq_plateSolution_of_isPlateEnergySolution hu, value_plateSolution, toComplexLp_add,
    angFourierL2_add]
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * π)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [Lp.coeFn_add (angFourierL2 (toComplexLp (plateCosOp t (Wkp.value 2 u₀))))
      (angFourierL2 (toComplexLp (plateSincOp t u₁))),
    angFourierL2_ae_eq (toComplexLp (plateCosOp t (Wkp.value 2 u₀))),
    angFourierL2_ae_eq (toComplexLp (plateSincOp t u₁)),
    angFourierL2_ae_eq (toComplexLp (Wkp.value 2 u₀)),
    angFourierL2_ae_eq (toComplexLp u₁),
    hqmp.ae_eq_comp (fourier_toComplexLp_plateCosOp_ae_eq t (Wkp.value 2 u₀)),
    hqmp.ae_eq_comp (fourier_toComplexLp_plateSincOp_ae_eq t u₁)]
    with ξ hadd ha1 ha2 ha0 hau hf1 hf2
  dsimp only [Function.comp_apply] at hf1 hf2
  have hfreq : 4 * π ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos, mul_pow]
    field_simp [Real.pi_ne_zero]; ring
  rw [hadd, Pi.add_apply, ha1, ha2, hf1, hf2, ← ha0, ← hau, hfreq]
  rfl

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Elementary identity converting $t\,\mathrm{sinc}(t\|\xi\|^2)$ to $\sin(t\|\xi\|^2)/\|\xi\|^2$
away from the origin $\xi = 0$. -/
theorem mul_sinc_mul_norm_sq_eq_sin_div_norm_sq {t : ℝ} {ξ : E} (hξ : ξ ≠ 0) :
    t * Real.sinc (t * ‖ξ‖ ^ 2) = Real.sin (t * ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 := by
  by_cases ht : t = 0
  · simp [ht]
  · have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    rw [Real.sinc_of_ne_zero (mul_ne_zero ht hnorm)]
    field_simp [ht, hnorm]

/-- **Angular-frequency $\sin(t\|\xi\|^2)/\|\xi\|^2$ representation** in dimension
$1 \le \dim_{\mathbb{R}} E$: away from the measure-zero origin $\{0\}$,
$\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u(t)))(\xi)
= \cos(t\|\xi\|^2)\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_0))(\xi)
+ \frac{\sin(t\|\xi\|^2)}{\|\xi\|^2}\,\mathcal{F}_{\mathrm{ang}}(\iota_{\mathbb{C}}(u_1))(\xi)$
for almost every $\xi \in E$. -/
theorem angFourierL2_plateSolution_ae_eq_div (hn : 1 ≤ Module.finrank ℝ E)
    {u : ℝ → Wkp (volume : Measure E) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure E) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (hu : IsPlateEnergySolution u u₀ u₁) (t : ℝ) :
    (angFourierL2 (toComplexLp (Wkp.value 2 (u t))) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : E → ℂ) ξ +
        ((Real.sin (t * ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (angFourierL2 (toComplexLp u₁) : E → ℂ) ξ := by
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [angFourierL2_plateSolution_ae_eq hu t, hnull] with ξ hξ hne
  rw [hξ, mul_sinc_mul_norm_sq_eq_sin_div_norm_sq hne]

end EnergyConservationAndAngular

/-! ### Non-Vacuity and Negative Non-Solution Witnesses -/

section Witnesses

/-- In dimension $1 \le \dim_{\mathbb{R}} E$, the weak Laplacian is injective on $W^{2,2}(E)$. -/
theorem eq_zero_of_weakLaplacianCLM_eq_zero (hn : 1 ≤ Module.finrank ℝ E)
    {w : Wkp (volume : Measure E) ⊤ 2 2} (hw : Wkp.weakLaplacianCLM w = 0) :
    w = 0 := by
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hnull : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  have hf_zero : 𝓕 (toComplexLp (Wkp.value 2 w)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq w,
      Lp.coeFn_zero ℂ 2 (volume : Measure E), hnull] with ξ hlap hz hne
    have h0 : ((𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)) : Lp ℂ 2 volume) : E → ℂ) ξ = 0 := by
      rw [hw, toComplexLp_zero]
      change ((Lp.fourierTransformₗᵢ E ℂ 0 : Lp ℂ 2 volume) : E → ℂ) ξ = 0
      rw [map_zero (Lp.fourierTransformₗᵢ E ℂ), hz, Pi.zero_apply]
    rw [h0, smul_eq_mul] at hlap
    have hcoeff : (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) ≠ 0 := by
      have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      rw [neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnorm))
    rw [hz, Pi.zero_apply]
    exact (mul_eq_zero.mp hlap.symm).resolve_left hcoeff
  have htc0 : toComplexLp (Wkp.value 2 w) = 0 :=
    (Lp.fourierTransformₗᵢ E ℂ).injective (by
      change (Lp.fourierTransformₗᵢ E ℂ) (toComplexLp (Wkp.value 2 w)) =
        (Lp.fourierTransformₗᵢ E ℂ) 0
      rw [map_zero (Lp.fourierTransformₗᵢ E ℂ)]; exact hf_zero)
  have hval : Wkp.value 2 w = 0 := toComplexLp_injective (by rw [toComplexLp_zero]; exact htc0)
  exact Wkp.ext 2 (by rw [hval, ← Wkp.valueL_apply 2 0, map_zero])

private lemma exists_nonzero_wkp_gaussian_fin_three :
    ∃ u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2, u₀ ≠ 0 := by
  let gℂ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3)) (b := (1 : ℂ)) (by simp)
  let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := SchwartzMap.postcompCLM Complex.reCLM gℂ
  have heq : Complex.ofRealCLM.compLp (g.toLp 2 volume) = gℂ.toLp 2 volume := Lp.ext (by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (g.toLp 2 volume),
      g.coeFn_toLp two_ne_zero volume, gℂ.coeFn_toLp two_ne_zero volume] with x h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, h3]
    simp only [g, gℂ, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      SchwartzMap.gaussian_apply]
    rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re])
  have hmem_sob : TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (g.toLp 2 volume))) := by
    rw [heq, Lp.toTemperedDistribution_toLp_eq]; exact gℂ.memSobolev
  obtain ⟨u₀, hu₀⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 (g.toLp 2 volume)).1 hmem_sob
  refine ⟨u₀, fun h0 ↦ ?_⟩
  have hz_restr :
      ((0 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))) :
        EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    have heq_ae : ae (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
        ae ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Filter.EventuallyEq, heq_ae]
    exact Lp.coeFn_zero ℝ 2 _
  have hzero : (g : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hu₀, g.coeFn_toLp two_ne_zero volume, hz_restr] with x h1 h2 h3
    have hv0 : Wkp.value 2 u₀ = 0 := by rw [h0, ← Wkp.valueL_apply, map_zero]
    rw [hv0, h3, Pi.zero_apply] at h1
    rw [← h2, ← h1, Pi.zero_apply]
  have hcont : Continuous (g : EuclideanSpace ℝ (Fin 3) → ℝ) := g.continuous
  have heq0 := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hzero
  have hval := congrFun heq0 0
  change g 0 = 0 at hval
  simp only [g, gℂ, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    SchwartzMap.gaussian_apply, norm_zero] at hval
  norm_num at hval

/-- **Positive intended-domain non-vacuity witness**: on `EuclideanSpace ℝ (Fin 3)`, the Gaussian
Cauchy datum yields a nontrivial global biharmonic plate energy solution with strictly positive
energy `0 < plateEnergy u 0`. -/
theorem exists_nontrivial_plateEnergySolution :
    ∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ 0 < plateEnergy u 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_wkp_gaussian_fin_three
  let u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) := 0
  refine ⟨plateSolution u₀ u₁, u₀, u₁, plateSolution_isPlateEnergySolution u₀ u₁, hu₀, ?_⟩
  rw [plateEnergy_zero_of_isPlateEnergySolution (plateSolution_isPlateEnergySolution u₀ u₁)]
  have hlap_ne : Wkp.weakLaplacianCLM u₀ ≠ 0 := fun hlap0 ↦
    hu₀ (eq_zero_of_weakLaplacianCLM_eq_zero (by simp) hlap0)
  have hlap_pos : 0 < ‖Wkp.weakLaplacianCLM u₀‖ := norm_pos_iff.mpr hlap_ne
  positivity

/-- **Negative intended-domain witness**: on `EuclideanSpace ℝ (Fin 3)`, a nonzero
constant-in-time Gaussian trajectory `t ↦ u₀` fails `IsPlateEnergySolution` for every initial
velocity `u₁`, because `Wkp.weakLaplacianCLM u₀ ≠ 0`. -/
theorem exists_not_isPlateEnergySolution_const :
    ∃ u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2,
      u₀ ≠ 0 ∧
      ∀ u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))),
        ¬ IsPlateEnergySolution (fun _ ↦ u₀) u₀ u₁ := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_wkp_gaussian_fin_three
  refine ⟨u₀, hu₀, fun u₁ hsol ↦ ?_⟩
  have hderiv : ∀ s : ℝ, deriv (fun _ : ℝ ↦ Wkp.value 2 u₀) s = 0 :=
    fun s ↦ deriv_const s (Wkp.value 2 u₀)
  have hinner0 : (fun s : ℝ ↦ ⟪deriv (fun _ : ℝ ↦ Wkp.value 2 u₀) s, Wkp.value 2 u₀⟫_ℝ) =
      fun _ ↦ 0 := by
    ext1 s; rw [hderiv s, inner_zero_left]
  have hd1 := hsol.hasDerivAt_inner_velocity u₀ 0
  rw [hinner0] at hd1
  have hneg_lap : -⟪Wkp.weakLaplacianCLM u₀, Wkp.weakLaplacianCLM u₀⟫_ℝ = 0 :=
    hd1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [real_inner_self_eq_norm_sq, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hneg_lap
  exact hu₀ (eq_zero_of_weakLaplacianCLM_eq_zero (by simp) hneg_lap)

end Witnesses

end TauCeti.PDE
