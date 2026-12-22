module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.StochasticHalfKernel
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Shifted Bessel Kernel Calculus, Fourier Injectivity, and Resolvent Identity

This module develops the analytical calculus of shifted Euclidean Bessel potential kernels
$$G_s^{(\lambda)}(x) = \Gamma(s / 2)^{-1} \int_0^\infty t^{s / 2 - 1} e^{-\lambda t}
K_t(x)\,dt$$
needed to derive the distributional Bessel-potential duality identities in `BesselDuality.lean`:

1. **Real Fourier convolution and `L¹` Fourier injectivity**: `fourier_convolution_real`,
   `ae_eq_of_fourier_eq`, and `eq_of_ae_eq_of_continuousOn_ne_zero` (handling all finite
   dimensions including `d = 0`).
2. **Shifted Bessel kernels `shiftedBesselKernel`**: `L¹` integrability, total mass
   `λ^{-s/2}`, explicit Fourier symbol `(λ + 4π² ‖ξ‖²)^{-s/2}`, semigroup convolution laws
   `G_{s₁}^{(λ)} ⋆ G_{s₂}^{(λ)} =ᵐ G_{s₁ + s₂}^{(λ)}` (and pointwise away from zero), and
   `G_1 ⋆ N_u =ᵐ K_u`.
3. **Exact spatial Fréchet derivatives and continuity away from zero**: `hasFDerivAt_heatKernel`,
   `besselRadGrad`, `hasFDerivAt_shiftedBesselKernel`, `fderiv_shiftedBesselKernel`,
   `continuousOn_shiftedBesselKernel`, `continuousOn_besselRadGrad`, and `L¹` integrability of
   `‖fderiv (G_s^{(λ)})‖` for `s > 1`.
4. **Resolvent identity via 1D fundamental theorem of calculus**: for every `φ ∈ C_c²(E)` and
   `λ > 0`, `G_2^{(λ)} ⋆ (λ φ - Δ φ) = φ` pointwise everywhere.
-/

public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal NNReal Real Laplacian FourierTransform RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Real Fourier convolution and `L¹` Fourier injectivity -/

section FourierInjectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of a real `L¹` convolution equals the product of the Fourier transforms. -/
theorem fourier_convolution_real {f g : E → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (ξ : E) :
    𝓕 (fun x : E => ((f ⋆ g) x : ℂ)) ξ =
      𝓕 (fun x : E => (f x : ℂ)) ξ * 𝓕 (fun x : E => (g x : ℂ)) ξ := by
  have hfc : Integrable (fun x : E => (f x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have hgc : Integrable (fun x : E => (g x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hg
  have hconv : (fun x : E => ((f ⋆ g) x : ℂ)) =
      (fun x : E => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x : E => (g x : ℂ)) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul]
    rw [← integral_complex_ofReal]
    congr 1
    ext y
    exact Complex.ofReal_mul (f y) (g (x - y))
  rw [hconv]
  exact Real.fourier_mul_convolution_eq hfc hgc ξ

/-- Convolution of a real `L¹` function with `heatKernel t` (`t > 0`) is continuous everywhere. -/
theorem continuous_heatKernel_convolution_of_integrable {t : ℝ} (ht : 0 < t) {h : E → ℝ}
    (hh : Integrable h volume) : Continuous (heatKernel t ⋆ h) := by
  have heq : heatKernel t ⋆ h = fun x : E => ∫ y : E, heatKernel t (x - y) * h y := by
    ext x
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
  rw [heq]
  set M : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hM : 0 ≤ M := by positivity
  refine continuous_of_dominated (bound := fun y : E => M * ‖h y‖)
    (fun x => ((contDiff_heatKernel (E := E) (k := 0) t).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (fun x => .of_forall fun y => ?_) (hh.norm.const_mul M)
    (.of_forall fun y => ((contDiff_heatKernel (E := E) (k := 0) t).continuous.comp
      (continuous_id.sub continuous_const)).mul continuous_const)
  rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
  exact mul_le_mul_of_nonneg_right (heatKernel_le ht (x - y)) (norm_nonneg _)

/-- Convolution of two real `L¹` functions is integrable. -/
theorem integrable_convolution_real {f g : E → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (f ⋆ g) volume :=
  (hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg).integral_prod_left

/-- `L¹` Fourier injectivity on any finite-dimensional real inner product space (including `d = 0`):
two integrable real functions with identical Fourier transforms are equal almost everywhere. -/
theorem ae_eq_of_fourier_eq {f g : E → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hF : ∀ ξ : E, 𝓕 (fun x : E => (f x : ℂ)) ξ = 𝓕 (fun x : E => (g x : ℂ)) ξ) :
    f =ᵐ[volume] g := by
  let h : E → ℝ := f - g
  have hh : Integrable h volume := hf.sub hg
  have hFh : ∀ ξ : E, 𝓕 (fun x : E => (h x : ℂ)) ξ = 0 := fun ξ => by
    have hfc : Integrable (fun x : E => (f x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hf
    have hgc : Integrable (fun x : E => (g x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hg
    have hsub : (fun x : E => (h x : ℂ)) = (fun x : E => (f x : ℂ)) - (fun x : E => (g x : ℂ)) := by
      ext x; simp [h, Pi.sub_apply]
    rw [hsub, Real.fourier_eq]
    simp only [Pi.sub_apply, smul_sub]
    have hfi : Integrable (fun x : E => 𝐞 (-⟪x, ξ⟫) • (f x : ℂ)) volume := by
      refine hfc.norm.mono' ((Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable
        |>.smul hfc.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [Circle.norm_smul]
    have hgi : Integrable (fun x : E => 𝐞 (-⟪x, ξ⟫) • (g x : ℂ)) volume := by
      refine hgc.norm.mono' ((Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable
        |>.smul hgc.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [Circle.norm_smul]
    rw [integral_sub hfi hgi, ← Real.fourier_eq, ← Real.fourier_eq, hF ξ, sub_self]
  have hconv_zero : ∀ {ε : ℝ}, 0 < ε → heatKernel ε ⋆ h = 0 := fun {ε} hε => by
    have hcont : Continuous (fun x : E => ((heatKernel ε ⋆ h) x : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_heatKernel_convolution_of_integrable hε hh)
    have hint : Integrable (fun x : E => ((heatKernel ε ⋆ h) x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (integrable_convolution_real (integrable_heatKernel hε) hh)
    have hFz : 𝓕 (fun x : E => ((heatKernel ε ⋆ h) x : ℂ)) = 0 := by
      ext ξ
      rw [fourier_convolution_real (integrable_heatKernel hε) hh ξ, hFh ξ, mul_zero]
      rfl
    have h0 := hcont.eq_zero_of_fourier_eq_zero hint hFz
    ext x
    have hx := congrFun h0 x
    exact Complex.ofReal_eq_zero.mp hx
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have hh1 : MemLp h 1 volume := memLp_one_iff_integrable.2 hh
  set hLp : Lp ℝ 1 (volume : Measure E) := hh1.toLp h
  have htend := TauCeti.tendsto_convolutionLp_heatKernel (E := E) (F := ℝ) (p := 1)
    ENNReal.one_ne_top hLp
  have htend0 : Tendsto (fun ε : ℝ => TauCeti.convolutionLp (p := 1) ENNReal.one_ne_top
      (heatKernel ε) (volume : Measure E) hLp) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcoe : (TauCeti.convolutionLp (p := 1) ENNReal.one_ne_top
        (heatKernel ε) (volume : Measure E) hLp : E → ℝ) =ᵐ[volume]
        (heatKernel ε ⋆ h) :=
      TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top (integrable_heatKernel hε) hh1
    rw [hconv_zero hε] at hcoe
    exact (Lp.ext (hcoe.trans (Lp.coeFn_zero ℝ 1 volume).symm)).symm
  have hLp0 : hLp = 0 := tendsto_nhds_unique htend htend0
  have hh0 : h =ᵐ[volume] 0 := by
    have hcoe : (hLp : E → ℝ) =ᵐ[volume] h := hh1.coeFn_toLp
    rw [hLp0] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 1 volume)
  filter_upwards [hh0] with x hx
  exact sub_eq_zero.mp hx

/-- Pointwise upgrade of `f =ᵐ g`: if `f` and `g` are continuous on `{x | x ≠ 0}`, then `f x = g x`
whenever `x ≠ 0 ∨ Module.finrank ℝ E = 0`. -/
theorem eq_of_ae_eq_of_continuousOn_ne_zero {f g : E → ℝ} (hfg : f =ᵐ[volume] g)
    (hf : ContinuousOn f {x : E | x ≠ 0}) (hg : ContinuousOn g {x : E | x ≠ 0})
    {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) : f x = g x := by
  by_contra hne
  rcases hx with hx0 | hd0
  · have hopen : IsOpen ({y : E | y ≠ 0} ∩ {y : E | f y ≠ g y}) := by
      have hcont : ContinuousOn (fun y => f y - g y) {y : E | y ≠ 0} := hf.sub hg
      have h1 : IsOpen {y : E | y ≠ 0} := isOpen_ne
      have h2 := hcont.isOpen_inter_preimage h1 (isOpen_ne (x := (0 : ℝ)))
      have hset : {y : E | y ≠ 0} ∩ (fun y => f y - g y) ⁻¹' {y : ℝ | y ≠ 0} =
          {y : E | y ≠ 0} ∩ {y : E | f y ≠ g y} := by
        ext y; simp [sub_ne_zero]
      rwa [hset] at h2
    have hmem : x ∈ {y : E | y ≠ 0} ∩ {y : E | f y ≠ g y} := ⟨hx0, hne⟩
    have hpos : 0 < volume ({y : E | y ≠ 0} ∩ {y : E | f y ≠ g y}) :=
      hopen.measure_pos volume ⟨x, hmem⟩
    have hzero : volume ({y : E | y ≠ 0} ∩ {y : E | f y ≠ g y}) = 0 :=
      measure_mono_null Set.inter_subset_right (ae_iff.mp hfg)
    exact hpos.ne' hzero
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have huniv : {y : E | f y ≠ g y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [Subsingleton.elim y x]
      exact hne
    have hpos : 0 < volume (Set.univ : Set E) := isOpen_univ.measure_pos volume ⟨x, trivial⟩
    have hzero : volume (Set.univ : Set E) = 0 := huniv ▸ (ae_iff.mp hfg)
    exact hpos.ne' hzero

/-- Convenience corollary: `x ≠ 0 ∨ Module.finrank ℝ E = 0` holds almost everywhere on `E`. -/
theorem ae_ne_zero_or_finrank_zero :
    ∀ᵐ x : E ∂volume, x ≠ 0 ∨ Module.finrank ℝ E = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · exact .of_forall fun _ => Or.inr hd
  · have hnt : Nontrivial E := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hd (Module.finrank_zero_of_subsingleton)
    have h0 : volume ({(0 : E)} : Set E) = 0 := measure_singleton 0
    have hae : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp [h0]
    exact hae.mono fun x hx => Or.inl hx

end FourierInjectivity

/-! ### Section 2: Elementary 1D subordination integrability away from the origin -/

section OneDimDecay

/-- For any `α : ℝ`, `c > 0`, and `M > 0`, `t ^ α * exp (-c / t)` is bounded on `(0, M]`. -/
theorem exists_rpow_mul_exp_neg_div_le_on_Ioc (α : ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ioc (0 : ℝ) M, t ^ α * Real.exp (-(c / t)) ≤ B := by
  let k : ℕ := Nat.ceil (max 0 (-α))
  have hk : -α ≤ (k : ℝ) := (le_max_right 0 (-α)).trans (Nat.le_ceil _)
  have hαk : 0 ≤ α + (k : ℝ) := by linarith
  set B : ℝ := (Nat.factorial k : ℝ) / c ^ k * M ^ (α + (k : ℝ))
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hpow : (c / t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c / t) :=
    Real.pow_div_factorial_le_exp (c / t) (by positivity) k
  have hexp : Real.exp (-(c / t)) ≤ (Nat.factorial k : ℝ) / c ^ k * t ^ (k : ℝ) := by
    rw [Real.exp_neg, Real.rpow_natCast]
    have hpos : 0 < (c / t) ^ k / (Nat.factorial k : ℝ) := by positivity
    have hinv := inv_anti₀ hpos hpow
    refine hinv.trans_eq ?_
    rw [div_pow]
    field_simp
  calc t ^ α * Real.exp (-(c / t))
      ≤ t ^ α * ((Nat.factorial k : ℝ) / c ^ k * t ^ (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Nat.factorial k : ℝ) / c ^ k * (t ^ α * t ^ (k : ℝ)) := by ring
    _ = (Nat.factorial k : ℝ) / c ^ k * t ^ (α + (k : ℝ)) := by rw [← Real.rpow_add ht0]
    _ ≤ B := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 hαk) (by positivity)

/-- For any `α : ℝ`, `lam > 0`, and `c > 0`, `t ↦ t ^ α * exp (-lam * t) * exp (-c / t)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_sub (α : ℝ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
      (Ioi 0) volume := by
  have hm : AEStronglyMeasurable
      (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
      (volume.restrict (Ioi 0)) :=
    (((measurable_id.pow_const α).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id).neg))
      |>.aestronglyMeasurable
  obtain ⟨B, _, hB⟩ := exists_rpow_mul_exp_neg_div_le_on_Ioc α hc zero_lt_one
  have h1 : IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
      (Ioc 0 1) volume := by
    refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t))
        ≤ t ^ α * 1 * Real.exp (-(c / t)) := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = t ^ α * Real.exp (-(c / t)) := by ring
      _ ≤ B := hB t ht
  have h2 : IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
      (Ioi 1) volume := by
    set β : ℝ := max 0 α
    have hdom : IntegrableOn (fun t : ℝ => t ^ β * Real.exp (-(lam * t))) (Ioi 1) volume := by
      have hfull := integrableOn_Ioi_rpow_mul_exp_neg_mul
        (α := β + 1) (c := lam) (by positivity) hlam
      have hrew : (fun t : ℝ => t ^ (β + 1 - 1) * Real.exp (-(lam * t))) =
          fun t : ℝ => t ^ β * Real.exp (-(lam * t)) := by
        ext t; simp
      rw [hrew] at hfull
      exact hfull.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hdom.mono' (hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ α * Real.exp (-(lam * t)) * Real.exp (-(c / t))
        ≤ t ^ α * Real.exp (-(lam * t)) * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hc.le ht0.le))
      _ = t ^ α * Real.exp (-(lam * t)) := mul_one _
      _ ≤ t ^ β * Real.exp (-(lam * t)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le ht.le (le_max_right 0 α)) (Real.exp_pos _).le
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

/-- Polynomial-vs-exponential bound on `[r₀, ∞)`: for any `a > 0`, `r₀ > 0`, and `β : ℝ`,
`r ^ β * exp (-a r)` is uniformly bounded for `r ≥ r₀`. -/
theorem exists_rpow_mul_exp_neg_le_on_Ici (β : ℝ) {a r₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, r₀ ≤ r → r ^ β * Real.exp (-(a * r)) ≤ B := by
  let m : ℕ := Nat.ceil (max 0 β)
  have hm : β ≤ (m : ℝ) := (le_max_right 0 β).trans (Nat.le_ceil _)
  set B : ℝ := max (r₀ ^ (β - (m : ℝ))) 1 * ((Nat.factorial m : ℝ) / a ^ m)
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun r hr => ?_⟩
  have hr0 : 0 < r := hr₀.trans_le hr
  have hpow : (a * r) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (a * r) :=
    Real.pow_div_factorial_le_exp (a * r) (by positivity) m
  have hexp : Real.exp (-(a * r)) ≤ (Nat.factorial m : ℝ) / a ^ m * r ^ (-(m : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hr0.le, Real.rpow_natCast]
    have hpos : 0 < (a * r) ^ m / (Nat.factorial m : ℝ) := by positivity
    refine (inv_anti₀ hpos hpow).trans_eq ?_
    rw [mul_pow]
    field_simp
  have hβm : r ^ (β - (m : ℝ)) ≤ max (r₀ ^ (β - (m : ℝ))) 1 := by
    have hle : β - (m : ℝ) ≤ 0 := by linarith
    exact (Real.rpow_le_rpow_of_nonpos hr₀ hr hle).trans (le_max_left _ _)
  calc r ^ β * Real.exp (-(a * r))
      ≤ r ^ β * ((Nat.factorial m : ℝ) / a ^ m * r ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (r ^ β * r ^ (-(m : ℝ))) * ((Nat.factorial m : ℝ) / a ^ m) := by ring
    _ = r ^ (β - (m : ℝ)) * ((Nat.factorial m : ℝ) / a ^ m) := by
        rw [← Real.rpow_add hr0, sub_eq_add_neg]
    _ ≤ B := mul_le_mul_of_nonneg_right hβm (by positivity)

end OneDimDecay

/-! ### Section 3: Shifted Bessel kernels, Fourier symbol, and convolution identities -/

section ShiftedBesselBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Shifted Euclidean Bessel potential kernel of order `s > 0` and shift `lam > 0`:
`G_s^{(λ)}(x) = Γ(s/2)⁻¹ ∫_{(0, ∞)} t^{s/2 - 1} e^{-λ t} K_t(x) dt`. -/
@[expose] noncomputable def shiftedBesselKernel (lam s : ℝ) (x : E) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x

/-- Definitional formula for `shiftedBesselKernel`. -/
theorem shiftedBesselKernel_def (lam s : ℝ) (x : E) :
    shiftedBesselKernel lam s x =
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x := rfl

/-- At shift `lam = 1`, `shiftedBesselKernel 1 s` agrees with `besselKernel s`. -/
@[simp] theorem shiftedBesselKernel_one (s : ℝ) (x : E) :
    shiftedBesselKernel 1 s x = besselKernel s x := by
  simp [shiftedBesselKernel_def, besselKernel_def]

/-- Evenness of `shiftedBesselKernel`. -/
@[simp] theorem shiftedBesselKernel_neg (lam s : ℝ) (x : E) :
    shiftedBesselKernel lam s (-x) = shiftedBesselKernel lam s x := by
  simp [shiftedBesselKernel_def]

/-- Vanishing of `shiftedBesselKernel` at order `0`. -/
@[simp] theorem shiftedBesselKernel_zero_order (lam : ℝ) (x : E) :
    shiftedBesselKernel lam 0 x = 0 := by
  simp [shiftedBesselKernel_def]

/-- Nonnegativity of `shiftedBesselKernel` for `s > 0`. -/
theorem shiftedBesselKernel_nonneg (lam : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    0 ≤ shiftedBesselKernel lam s x := by
  rw [shiftedBesselKernel_def]
  have hγ : 0 ≤ (Real.Gamma (s / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le
  refine mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  have hK : 0 < heatKernel t x := heatKernel_pos ht0 x
  positivity

end ShiftedBesselBasic

section ShiftedBessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_heatKernel_prod :
    Measurable (fun p : ℝ × E => heatKernel p.1 p.2) := by
  have heq : (fun p : ℝ × E => heatKernel p.1 p.2) = fun p : ℝ × E =>
      (4 * π * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by
    ext p; exact heatKernel_apply p.1 p.2
  rw [heq]
  fun_prop

omit [FiniteDimensional ℝ E] in
private lemma measurable_rpow_exp_heatKernel_time (α lam : ℝ) (x : E) :
    Measurable (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * heatKernel t x) := by
  have hK : Measurable (fun t : ℝ => heatKernel t x) :=
    (measurable_heatKernel_prod (E := E)).comp (measurable_id.prodMk measurable_const)
  exact ((measurable_id.pow_const α).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)).mul hK

omit [FiniteDimensional ℝ E] in
private lemma measurable_shiftedBesselIntegrand (lam s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) =>
      t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x) :=
  ((measurable_fst.pow_const _).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst).neg)).mul
    (measurable_heatKernel_prod (E := E))

/-- Joint product integrability of the shifted Bessel subordination integrand on `(0, ∞) × E`. -/
theorem integrable_shiftedBesselSubordinate_prod {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    Integrable (fun p : ℝ × E =>
        p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × E =>
      p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (measurable_shiftedBesselIntegrand (E := E) lam s).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hrew : (fun p : ℝ × E =>
        ‖p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2‖ₑ) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).prod volume]
      fun p : ℝ × E =>
        ENNReal.ofReal (p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp
    have ht0 : 0 < p.1 := hp
    have hK := (heatKernel_pos ht0 p.2).le
    exact Real.eNorm_eq_ofReal (by positivity)
  rw [lintegral_congr_ae hrew, lintegral_prod (f := fun p : ℝ × E =>
      ENNReal.ofReal (p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2))
    (ENNReal.measurable_ofReal.comp
      (measurable_shiftedBesselIntegrand (E := E) lam s)).aemeasurable]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x) =
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-(lam * t))) := fun t ht => by
    have ht0 : 0 < t := ht
    have hcoeff : 0 ≤ t ^ (s / 2 - 1) * Real.exp (-(lam * t)) := by positivity
    simp_rw [ENNReal.ofReal_mul hcoeff]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht0)
        (.of_forall fun x => (heatKernel_pos ht0 x).le),
      integral_heatKernel ht0, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ := integrableOn_Ioi_rpow_mul_exp_neg_mul (half_pos hs) hlam
  rw [← ofReal_integral_eq_lintegral_ofReal hγ
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by have : 0 < t := ht; positivity)]
  exact ENNReal.ofReal_lt_top

/-- `shiftedBesselKernel lam s` is integrable on `E` for `lam > 0`, `s > 0`. -/
theorem integrable_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    Integrable (shiftedBesselKernel lam s : E → ℝ) volume := by
  have hprod := integrable_shiftedBesselSubordinate_prod (E := E) hlam hs
  have hint : Integrable (fun x : E =>
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x) volume :=
    hprod.integral_prod_right
  have heq : (shiftedBesselKernel lam s : E → ℝ) = fun x : E =>
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x := by
    ext x; exact shiftedBesselKernel_def lam s x
  rw [heq]
  exact hint.const_mul _

/-- Total mass of `shiftedBesselKernel lam s`: `∫ x, G_s^{(λ)}(x) dx = λ^{-s/2}`. -/
theorem integral_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x : E, shiftedBesselKernel lam s x = lam ^ (-(s / 2)) := by
  have hprod := integrable_shiftedBesselSubordinate_prod (E := E) hlam hs
  simp_rw [shiftedBesselKernel_def, integral_const_mul]
  rw [← integral_integral_swap (f := fun (t : ℝ) (x : E) =>
      t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x) hprod]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x : E, t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x =
        t ^ (s / 2 - 1) * Real.exp (-(lam * t)) := fun t ht => by
    rw [integral_const_mul, integral_heatKernel ht, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_Ioi_rpow_mul_exp_neg_mul (half_pos hs) hlam]
  have hγ : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hs)).ne'
  field_simp

/-- Spatial Fourier transform of `shiftedBesselKernel lam s`:
`𝓕 (G_s^{(λ)})(ξ) = (λ + 4π² ‖ξ‖²)^{-s/2}`. -/
theorem fourier_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (ξ : E) :
    𝓕 (fun x : E => (shiftedBesselKernel lam s x : ℂ)) ξ =
      (((lam + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ) := by
  have hprod := integrable_shiftedBesselSubordinate_prod (E := E) hlam hs
  have hprod_c : Integrable (fun p : ℝ × E =>
      𝐞 (-⟪p.2, ξ⟫) •
        ((p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * heatKernel p.1 p.2 : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hchar : Continuous (fun p : ℝ × E => 𝐞 (-⟪p.2, ξ⟫)) :=
      Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg)
    refine hprod.norm.mono' (hchar.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable))
      (.of_forall fun p => ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  rw [Real.fourier_eq]
  have hrew : ∀ x : E,
      𝐞 (-⟪x, ξ⟫) • (shiftedBesselKernel lam s x : ℂ) =
        (((Real.Gamma (s / 2))⁻¹ : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), 𝐞 (-⟪x, ξ⟫) •
            ((t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x : ℝ) : ℂ) := fun x => by
    simp_rw [Circle.smul_def, smul_eq_mul]
    rw [shiftedBesselKernel_def, Complex.ofReal_mul, ← integral_complex_ofReal,
      mul_left_comm, ← integral_const_mul]
  simp_rw [hrew]
  rw [integral_const_mul, ← integral_integral_swap (f := fun (t : ℝ) (x : E) =>
      𝐞 (-⟪x, ξ⟫) • ((t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x : ℝ) : ℂ)) hprod_c]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x : E, 𝐞 (-⟪x, ξ⟫) •
          ((t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x : ℝ) : ℂ) =
        ((t ^ (s / 2 - 1) * Real.exp (-((lam + 4 * π ^ 2 * ‖ξ‖ ^ 2) * t)) : ℝ) : ℂ) :=
    fun t ht => by
      have ht0 : 0 < t := ht
      have hpull : ∀ x : E,
          𝐞 (-⟪x, ξ⟫) •
              ((t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x : ℝ) : ℂ) =
            ((t ^ (s / 2 - 1) * Real.exp (-(lam * t)) : ℝ) : ℂ) *
              (𝐞 (-⟪x, ξ⟫) • (heatKernel t x : ℂ)) := fun x => by
        rw [Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
        ring
      simp_rw [hpull, integral_const_mul]
      have hf := fourier_heatKernel (E := E) ht0 ξ
      rw [Real.fourier_eq] at hf
      rw [hf, ← Complex.ofReal_mul]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  rw [integral_Ioi_rpow_mul_exp_neg_mul (half_pos hs) (by positivity)]
  have hγ : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hs)).ne'
  field_simp

/-- Spatial Fourier transform of the standard Bessel kernel `besselKernel s`:
`𝓕 (G_s)(ξ) = (1 + 4π² ‖ξ‖²)^{-s/2}`. -/
theorem fourier_besselKernel {s : ℝ} (hs : 0 < s) (ξ : E) :
    𝓕 (fun x : E => (besselKernel s x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ) := by
  have h := fourier_shiftedBesselKernel (E := E) zero_lt_one hs ξ
  simpa only [shiftedBesselKernel_one] using h

/-- Semigroup convolution law for shifted Bessel kernels:
`G_{s₁}^{(λ)} ⋆ G_{s₂}^{(λ)} =ᵐ G_{s₁ + s₂}^{(λ)}`. -/
theorem shiftedBesselKernel_conv_shiftedBesselKernel_ae {lam s₁ s₂ : ℝ}
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    shiftedBesselKernel lam s₁ ⋆ shiftedBesselKernel lam s₂ =ᵐ[volume]
      (shiftedBesselKernel lam (s₁ + s₂) : E → ℝ) := by
  have h1 := integrable_shiftedBesselKernel (E := E) hlam hs₁
  have h2 := integrable_shiftedBesselKernel (E := E) hlam hs₂
  have h12 := integrable_shiftedBesselKernel (E := E) hlam (by linarith : 0 < s₁ + s₂)
  refine ae_eq_of_fourier_eq (integrable_convolution_real h1 h2) h12 fun ξ => ?_
  rw [fourier_convolution_real h1 h2 ξ, fourier_shiftedBesselKernel hlam hs₁ ξ,
    fourier_shiftedBesselKernel hlam hs₂ ξ, fourier_shiftedBesselKernel hlam (by linarith) ξ,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_add (by positivity : 0 < lam + 4 * π ^ 2 * ‖ξ‖ ^ 2)]
  congr 1; ring

/-- Semigroup convolution law for standard Bessel kernels:
`G_{s₁} ⋆ G_{s₂} =ᵐ G_{s₁ + s₂}`. -/
theorem besselKernel_conv_besselKernel_ae {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    besselKernel s₁ ⋆ besselKernel s₂ =ᵐ[volume] (besselKernel (s₁ + s₂) : E → ℝ) := by
  have h := shiftedBesselKernel_conv_shiftedBesselKernel_ae (E := E) zero_lt_one hs₁ hs₂
  have e1 : (shiftedBesselKernel 1 s₁ : E → ℝ) = besselKernel s₁ := by ext x; simp
  have e2 : (shiftedBesselKernel 1 s₂ : E → ℝ) = besselKernel s₂ := by ext x; simp
  have e12 : (shiftedBesselKernel 1 (s₁ + s₂) : E → ℝ) = besselKernel (s₁ + s₂) := by ext x; simp
  rwa [e1, e2, e12] at h

/-- Compatibility of `besselKernel 1` with `stochasticHalfKernel d u`:
`G_1 ⋆ N_u =ᵐ K_u` for every `u > 0`. -/
theorem besselKernel_one_conv_stochasticHalfKernel_ae {d : ℕ} {u : ℝ} (hu : 0 < u) :
    besselKernel 1 ⋆ stochasticHalfKernel d u =ᵐ[volume]
      (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have h1 := integrable_besselKernel (E := EuclideanSpace ℝ (Fin d)) zero_lt_one
  have h2 := integrable_stochasticHalfKernel (d := d) hu
  have hK := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hu
  refine ae_eq_of_fourier_eq (integrable_convolution_real h1 h2) hK fun ξ => ?_
  rw [fourier_convolution_real h1 h2 ξ, fourier_besselKernel zero_lt_one ξ,
    fourier_stochasticHalfKernel hu ξ, fourier_heatKernel hu ξ, ← Complex.ofReal_mul]
  congr 1
  have hbase : 0 < 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  rw [← mul_assoc, ← Real.rpow_add hbase]
  have hexp : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

end ShiftedBessel

/-! ### Section 4: Spatial Fréchet derivative, radial gradient factor, and continuity away from 0 -/

section SpatialDerivativesBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial gradient weight `H_s^{(λ)}(x)` of the shifted Bessel kernel, satisfying
`fderiv (G_s^{(λ)}) x v = -⟪x, v⟫ * H_s^{(λ)}(x)` away from `0` (and everywhere if `d = 0`). -/
@[expose] noncomputable def besselRadGrad (lam s : ℝ) (x : E) : ℝ :=
  (Real.Gamma (s / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * ((2 * t)⁻¹ * heatKernel t x)

/-- Definitional formula for `besselRadGrad`. -/
theorem besselRadGrad_def (lam s : ℝ) (x : E) :
    besselRadGrad lam s x =
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
          ((2 * t)⁻¹ * heatKernel t x) := rfl

/-- Evenness of `besselRadGrad`. -/
@[simp] theorem besselRadGrad_neg (lam s : ℝ) (x : E) :
    besselRadGrad lam s (-x) = besselRadGrad lam s x := by
  simp [besselRadGrad_def]

/-- Vanishing of `besselRadGrad` at order `0`. -/
@[simp] theorem besselRadGrad_zero_order (lam : ℝ) (x : E) :
    besselRadGrad lam 0 x = 0 := by
  simp [besselRadGrad_def]

/-- Nonnegativity of `besselRadGrad` for `s > 0`. -/
theorem besselRadGrad_nonneg (lam : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    0 ≤ besselRadGrad lam s x := by
  rw [besselRadGrad_def]
  have hγ : 0 ≤ (Real.Gamma (s / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le
  refine mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := ht
  have hK : 0 < heatKernel t x := heatKernel_pos ht0 x
  positivity

end SpatialDerivativesBasic

section SpatialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact Fréchet derivative of the heat kernel `heatKernel t` (`t > 0`) at any point `x : E`. -/
theorem hasFDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatKernel t : E → ℝ)
      ((-(2 * t)⁻¹ * heatKernel t x) • innerSL ℝ x) x := by
  have heq : (heatKernel t : E → ℝ) = fun y : E =>
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2) := by
    ext y
    rw [heatKernel_apply]
    congr 2; ring
  rw [heq]
  have h1 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v
    simp [nsmul_eq_mul]
  have h2 : HasFDerivAt (fun y : E => -(4 * t)⁻¹ * ‖y‖ ^ 2)
      ((-(4 * t)⁻¹) • ((2 : ℝ) • innerSL ℝ x)) x := h1.const_mul (-(4 * t)⁻¹)
  have h3 : HasFDerivAt (fun y : E => Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2))
      (Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) • ((-(4 * t)⁻¹) • ((2 : ℝ) • innerSL ℝ x))) x :=
    h2.exp
  have h4 := h3.const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  convert h4 using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hneg : -(4 * t)⁻¹ * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (4 * t) := by ring
  rw [hneg]
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise formula for `fderiv ℝ (heatKernel t) x v`. -/
theorem fderiv_heatKernel {t : ℝ} (ht : 0 < t) (x v : E) :
    fderiv ℝ (heatKernel t : E → ℝ) x v = -⟪x, v⟫ * ((2 * t)⁻¹ * heatKernel t x) := by
  rw [(hasFDerivAt_heatKernel ht x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Subordination integrability of `t ↦ t^α * e^{-λ t} * K_t(x)` on `(0, ∞)` whenever `x ≠ 0`. -/
theorem integrableOn_rpow_exp_heatKernel_of_ne_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(lam * t)) * heatKernel t x)
      (Ioi 0) volume := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℝ := ‖x‖ ^ 2 / 4
  have hc : 0 < c := by positivity
  set dE : ℝ := (Module.finrank ℝ E : ℝ)
  have hdom : IntegrableOn (fun t : ℝ => (4 * π) ^ (-dE / 2) *
      (t ^ (α - dE / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))) (Ioi 0) volume :=
    (integrableOn_Ioi_rpow_mul_exp_neg_sub (α - dE / 2) hlam hc).const_mul ((4 * π) ^ (-dE / 2))
  refine hdom.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [heatKernel_apply, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le]
  have hpow : t ^ α * t ^ (-dE / 2) = t ^ (α - dE / 2) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have hexp : -‖x‖ ^ 2 / (4 * t) = -(c / t) := by simp [c]; ring
  rw [hexp]
  calc (4 * π) ^ (-dE / 2) * (t ^ (α - dE / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
      = (4 * π) ^ (-dE / 2) * ((t ^ α * t ^ (-dE / 2)) * Real.exp (-(lam * t)) *
          Real.exp (-(c / t))) := by rw [hpow]
    _ = t ^ α * Real.exp (-(lam * t)) * ((4 * π) ^ (-dE / 2) * t ^ (-dE / 2) *
          Real.exp (-(c / t))) := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Subordination integrability of `shiftedBesselKernel` at `x ≠ 0 ∨ finrank ℝ E = 0`. -/
theorem integrableOn_shiftedBesselSubordinate {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x)
      (Ioi 0) volume := by
  rcases hx with hx0 | hd0
  · exact integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 1) hlam hx0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hK1 : ∀ t ∈ Ioi (0 : ℝ), heatKernel t x = 1 := fun t _ => by
      rw [heatKernel_apply, hd0, Subsingleton.elim x 0]
      simp
    refine (integrableOn_Ioi_rpow_mul_exp_neg_mul (half_pos hs) hlam).congr_fun
      (fun t ht => by rw [hK1 t ht, mul_one]) measurableSet_Ioi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Subordination integrability of `besselRadGrad` at `x ≠ 0`. -/
theorem integrableOn_besselRadGradSubordinate {lam s : ℝ} (hlam : 0 < lam)
    {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
      ((2 * t)⁻¹ * heatKernel t x)) (Ioi 0) volume := by
  have h : IntegrableOn (fun t : ℝ => (2 : ℝ)⁻¹ *
      (t ^ (s / 2 - 2) * Real.exp (-(lam * t)) * heatKernel t x)) (Ioi 0) volume :=
    (integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 2) hlam hx).const_mul (2 : ℝ)⁻¹
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hpow : t ^ (s / 2 - 2) = t ^ (s / 2 - 1) * t⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
  dsimp only
  rw [hpow, mul_inv]
  ring

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_rpow_exp_heatKernel (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun x : E => ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(lam * t)) * heatKernel t x)
      {x : E | x ≠ 0} := by
  intro x₀ hx₀
  have hx₀' : x₀ ≠ 0 := hx₀
  have hr : 0 < ‖x₀‖ / 2 := half_pos (norm_pos_iff.mpr hx₀')
  set c : ℝ := (‖x₀‖ / 2) ^ 2 / 4
  have hc : 0 < c := by positivity
  set dE : ℝ := (Module.finrank ℝ E : ℝ)
  set bound : ℝ → ℝ := fun t =>
    (4 * π) ^ (-dE / 2) * (t ^ (α - dE / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_Ioi_rpow_mul_exp_neg_sub (α - dE / 2) hlam hc).const_mul _
  have hcont_ball : ContinuousOn (fun x : E =>
      ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(lam * t)) * heatKernel t x)
      (Metric.ball x₀ (‖x₀‖ / 2)) := by
    refine continuousOn_of_dominated
      (fun x _ => (measurable_rpow_exp_heatKernel_time α lam x).aestronglyMeasurable)
      (fun x hx => ?_) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hnorm : ‖x₀‖ / 2 ≤ ‖x‖ := by
        have hdist : ‖x - x₀‖ < ‖x₀‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri := norm_sub_norm_le x₀ x
        rw [norm_sub_rev] at htri
        linarith
      rw [Real.norm_of_nonneg (by have := (heatKernel_pos ht x).le; positivity), heatKernel_apply,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
      have hpow : t ^ α * t ^ (-dE / 2) = t ^ (α - dE / 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have hexp : Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤ Real.exp (-(c / t)) := by
        refine Real.exp_le_exp.2 ?_
        have hsq : (‖x₀‖ / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
        simp only [c]
        have h4t : 0 < t * 4 := by positivity
        rw [div_div, mul_comm 4 t, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hsq h4t.le)
      calc t ^ α * Real.exp (-(lam * t)) *
            ((4 * π) ^ (-dE / 2) * t ^ (-dE / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)))
          = (4 * π) ^ (-dE / 2) * ((t ^ α * t ^ (-dE / 2)) * Real.exp (-(lam * t)) *
              Real.exp (-‖x‖ ^ 2 / (4 * t))) := by ring
        _ = (4 * π) ^ (-dE / 2) * (t ^ (α - dE / 2) * Real.exp (-(lam * t)) *
              Real.exp (-‖x‖ ^ 2 / (4 * t))) := by rw [hpow]
        _ ≤ bound t := by dsimp only [bound]; gcongr
    · refine .of_forall fun t => ?_
      exact (continuous_const.mul (contDiff_heatKernel (E := E) (k := 0) t).continuous).continuousOn
  exact (hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    |>.continuousWithinAt

omit [FiniteDimensional ℝ E] in
/-- Continuity of `shiftedBesselKernel lam s` on `E \ {0}`. -/
theorem continuousOn_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam) :
    ContinuousOn (shiftedBesselKernel lam s : E → ℝ) {x : E | x ≠ 0} := by
  have heq : (shiftedBesselKernel lam s : E → ℝ) = fun x : E =>
      (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x := by
    ext x; exact shiftedBesselKernel_def lam s x
  rw [heq]
  exact continuousOn_const.mul (continuousOn_rpow_exp_heatKernel (s / 2 - 1) hlam)

omit [FiniteDimensional ℝ E] in
/-- Continuity of `besselRadGrad lam s` on `E \ {0}`. -/
theorem continuousOn_besselRadGrad {lam s : ℝ} (hlam : 0 < lam) :
    ContinuousOn (besselRadGrad lam s : E → ℝ) {x : E | x ≠ 0} := by
  have heq : (besselRadGrad lam s : E → ℝ) = fun x : E =>
      ((Real.Gamma (s / 2))⁻¹ * (2 : ℝ)⁻¹) *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 2) * Real.exp (-(lam * t)) * heatKernel t x := by
    ext x
    rw [besselRadGrad_def, mul_assoc, ← integral_const_mul (2 : ℝ)⁻¹]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hpow : t ^ (s / 2 - 2) = t ^ (s / 2 - 1) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
    rw [hpow, mul_inv]
    ring
  rw [heq]
  exact continuousOn_const.mul (continuousOn_rpow_exp_heatKernel (s / 2 - 2) hlam)

/-- Exact Fréchet derivative of `shiftedBesselKernel lam s` at every point `x ≠ 0` (and at `x = 0`
when `finrank ℝ E = 0`). -/
theorem hasFDerivAt_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam)
    {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) :
    HasFDerivAt (shiftedBesselKernel lam s : E → ℝ)
      (-(besselRadGrad lam s x) • innerSL ℝ x) x := by
  rcases hx with hx0 | hd0
  · have hr : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx0)
    set sBall : Set E := Metric.ball x (‖x‖ / 2)
    have hs_nhds : sBall ∈ 𝓝 x := Metric.ball_mem_nhds x hr
    set c : ℝ := (‖x‖ / 2) ^ 2 / 4
    have hc : 0 < c := by positivity
    set dE : ℝ := (Module.finrank ℝ E : ℝ)
    set bound : ℝ → ℝ := fun t =>
      (3 / 2 * ‖x‖ * (2 : ℝ)⁻¹ * (4 * π) ^ (-dE / 2)) *
        (t ^ (s / 2 - 2 - dE / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
    have hbound_int : IntegrableOn bound (Ioi 0) volume :=
      (integrableOn_Ioi_rpow_mul_exp_neg_sub (s / 2 - 2 - dE / 2) hlam hc).const_mul _
    let F : E → ℝ → ℝ := fun y t =>
      t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t y
    let F' : E → ℝ → E →L[ℝ] ℝ := fun y t =>
      (-(t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * ((2 * t)⁻¹ * heatKernel t y))) • innerSL ℝ y
    have hF_diff : HasFDerivAt (fun y => ∫ t in Ioi (0 : ℝ), F y t)
        (∫ t in Ioi (0 : ℝ), F' x t) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
        (bound := bound) hs_nhds
        (.of_forall fun y => (measurable_rpow_exp_heatKernel_time (s / 2 - 1) lam y)
          |>.aestronglyMeasurable)
        (integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 1) hlam hx0)
        ?meas' ?hbd hbound_int ?hdiff
      case meas' =>
        have hK : Measurable (fun t : ℝ => heatKernel t x) :=
          (measurable_heatKernel_prod (E := E)).comp (measurable_id.prodMk measurable_const)
        have hscalar : Measurable (fun t : ℝ =>
            -(t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * ((2 * t)⁻¹ * heatKernel t x))) :=
          (((measurable_id.pow_const _).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)).mul
            (((measurable_const.mul measurable_id).inv).mul hK)).neg
        exact (hscalar.smul measurable_const).aestronglyMeasurable
      case hbd =>
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
        have hdist : ‖y - x‖ < ‖x‖ / 2 := by simpa [sBall, Metric.mem_ball, dist_eq_norm] using hy
        have hnorm_lo : ‖x‖ / 2 ≤ ‖y‖ := by
          have htri := norm_sub_norm_le x y
          rw [norm_sub_rev] at htri
          linarith
        have hnorm_hi : ‖y‖ ≤ 3 / 2 * ‖x‖ := by
          have htri := norm_sub_norm_le y x
          linarith
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by have := (heatKernel_pos ht y).le; positivity),
          innerSL_apply_norm, heatKernel_apply,
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
        have hpow : t ^ (s / 2 - 1) * t⁻¹ * t ^ (-dE / 2) = t ^ (s / 2 - 2 - dE / 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 1; ring
        have hexp : Real.exp (-‖y‖ ^ 2 / (4 * t)) ≤ Real.exp (-(c / t)) := by
          refine Real.exp_le_exp.2 ?_
          have hsq : (‖x‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
          simp only [c]
          have h4t : 0 < t * 4 := by positivity
          rw [div_div, mul_comm 4 t, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right hsq h4t.le)
        calc t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
              ((2 * t)⁻¹ * ((4 * π) ^ (-dE / 2) * t ^ (-dE / 2) *
                Real.exp (-‖y‖ ^ 2 / (4 * t)))) * ‖y‖
            = ‖y‖ * (2 : ℝ)⁻¹ * (4 * π) ^ (-dE / 2) *
                ((t ^ (s / 2 - 1) * t⁻¹ * t ^ (-dE / 2)) * Real.exp (-(lam * t)) *
                  Real.exp (-‖y‖ ^ 2 / (4 * t))) := by rw [mul_inv]; ring
          _ = ‖y‖ * (2 : ℝ)⁻¹ * (4 * π) ^ (-dE / 2) *
                (t ^ (s / 2 - 2 - dE / 2) * Real.exp (-(lam * t)) *
                  Real.exp (-‖y‖ ^ 2 / (4 * t))) := by rw [hpow]
          _ ≤ bound t := by dsimp only [bound]; gcongr
      case hdiff =>
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y _
        have hK := (hasFDerivAt_heatKernel ht y).const_mul
          (t ^ (s / 2 - 1) * Real.exp (-(lam * t)))
        convert hK using 1
        ext v
        simp only [F', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          innerSL_apply_apply]
        ring
    have hmul := hF_diff.const_mul (Real.Gamma (s / 2))⁻¹
    have hpull : ∫ t in Ioi (0 : ℝ), F' x t =
        (-(∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
          ((2 * t)⁻¹ * heatKernel t x))) • innerSL ℝ x := by
      simp only [F']
      rw [integral_smul_const, integral_neg]
    have heq_fn : (fun y : E => (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), F y t) =
        shiftedBesselKernel lam s := by
      ext y; exact (shiftedBesselKernel_def lam s y).symm
    rw [heq_fn, hpull] at hmul
    convert hmul using 1
    rw [smul_smul, besselRadGrad_def]
    ring_nf
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hconst : (shiftedBesselKernel lam s : E → ℝ) = fun _ => shiftedBesselKernel lam s x := by
      ext y; rw [Subsingleton.elim y x]
    have hzero : (-(besselRadGrad lam s x) • innerSL ℝ x : E →L[ℝ] ℝ) = 0 := by
      ext v; simp [Subsingleton.elim x 0]
    rw [hconst, hzero]
    exact hasFDerivAt_const _ _

/-- Pointwise formula for `fderiv ℝ (shiftedBesselKernel lam s) x v`. -/
theorem fderiv_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam)
    {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) (v : E) :
    fderiv ℝ (shiftedBesselKernel lam s : E → ℝ) x v = -⟪x, v⟫ * besselRadGrad lam s x := by
  rw [(hasFDerivAt_shiftedBesselKernel hlam hx).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Pointwise formula for `fderiv ℝ (besselKernel s) x v`. -/
theorem fderiv_besselKernel₁ (s : ℝ)
    {x : E} (hx : x ≠ 0 ∨ Module.finrank ℝ E = 0) (v : E) :
    fderiv ℝ (besselKernel s : E → ℝ) x v = -⟪x, v⟫ * besselRadGrad 1 s x := by
  have h := fderiv_shiftedBesselKernel zero_lt_one (s := s) hx v
  have heq : (shiftedBesselKernel 1 s : E → ℝ) = besselKernel s := by
    ext y; exact shiftedBesselKernel_one s y
  rwa [heq] at h

/-- `L¹` integrability of `x ↦ ‖x‖ * besselRadGrad lam s x` for `lam > 0` and `s > 1`. -/
theorem integrable_norm_mul_besselRadGrad {lam s : ℝ} (hlam : 0 < lam) (hs : 1 < s) :
    Integrable (fun x : E => ‖x‖ * besselRadGrad lam s x) volume := by
  have hmeas_prod : Measurable (fun p : ℝ × E =>
      p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * ((2 * p.1)⁻¹ * (‖p.2‖ * heatKernel p.1 p.2))) :=
    (((measurable_fst.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst).neg)).mul
      (((measurable_const.mul measurable_fst).inv).mul
        ((continuous_norm.measurable.comp measurable_snd).mul
          (measurable_heatKernel_prod (E := E)))))
  have hmom_int : Integrable (fun y : E => ‖y‖ * heatKernel 1 y) volume := by
    simpa only [Real.rpow_one] using
      TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) zero_lt_one zero_le_one
  set M₁ : ℝ := ∫ y : E, ‖y‖ * heatKernel 1 y
  have hM₁_nn : 0 ≤ M₁ :=
    integral_nonneg fun y => mul_nonneg (norm_nonneg y) (heatKernel_pos zero_lt_one y).le
  have hscale : ∀ {t : ℝ}, 0 < t →
      ∫ x : E, ‖x‖ * heatKernel t x = t ^ (1 / 2 : ℝ) * M₁ := fun {t} ht => by
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hrew : (fun x : E => ‖x‖ * heatKernel t x) = fun x : E =>
        t ^ (1 / 2 : ℝ) * ((Real.sqrt t)⁻¹ ^ (Module.finrank ℝ E) *
          (‖(Real.sqrt t)⁻¹ • x‖ * heatKernel 1 ((Real.sqrt t)⁻¹ • x))) := by
      ext x
      rw [heatKernel_eq_mul_heatKernel_one_smul ht.le x, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hrt : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
      rw [hrt]
      field_simp
    rw [hrew, integral_const_mul, integral_const_mul]
    have hchg := Measure.integral_comp_inv_smul volume
      (fun y : E => ‖y‖ * heatKernel 1 y) (Real.sqrt t)
    rw [abs_of_nonneg (pow_nonneg hst.le _), smul_eq_mul] at hchg
    rw [hchg]
    have hcancel : (Real.sqrt t)⁻¹ ^ Module.finrank ℝ E *
        Real.sqrt t ^ Module.finrank ℝ E = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hst.ne', one_pow]
    calc t ^ (1 / 2 : ℝ) * ((Real.sqrt t)⁻¹ ^ Module.finrank ℝ E *
            (Real.sqrt t ^ Module.finrank ℝ E * M₁))
        = t ^ (1 / 2 : ℝ) * ((Real.sqrt t)⁻¹ ^ Module.finrank ℝ E *
            Real.sqrt t ^ Module.finrank ℝ E) * M₁ := by ring
      _ = t ^ (1 / 2 : ℝ) * M₁ := by rw [hcancel, mul_one]
  have hprod : Integrable (fun p : ℝ × E =>
      p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) * ((2 * p.1)⁻¹ * (‖p.2‖ * heatKernel p.1 p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hrew : (fun p : ℝ × E =>
          ‖p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) *
            ((2 * p.1)⁻¹ * (‖p.2‖ * heatKernel p.1 p.2))‖ₑ) =ᵐ[
          (volume.restrict (Ioi (0 : ℝ))).prod volume]
        fun p : ℝ × E =>
          ENNReal.ofReal (p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) *
            ((2 * p.1)⁻¹ * (‖p.2‖ * heatKernel p.1 p.2))) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
        with p (hp : 0 < p.1)
      have hK := (heatKernel_pos hp p.2).le
      exact Real.eNorm_eq_ofReal (by positivity)
    rw [lintegral_congr_ae hrew, lintegral_prod (f := fun p : ℝ × E =>
        ENNReal.ofReal (p.1 ^ (s / 2 - 1) * Real.exp (-(lam * p.1)) *
          ((2 * p.1)⁻¹ * (‖p.2‖ * heatKernel p.1 p.2))))
      (ENNReal.measurable_ofReal.comp hmeas_prod).aemeasurable]
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ x : E, ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
            ((2 * t)⁻¹ * (‖x‖ * heatKernel t x))) =
          ENNReal.ofReal ((M₁ / 2) * (t ^ ((s - 1) / 2 - 1) * Real.exp (-(lam * t)))) :=
      fun t (ht : 0 < t) => by
        have hcoeff : 0 ≤ t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * (2 * t)⁻¹ := by positivity
        have hfac : ∀ x : E,
            t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * ((2 * t)⁻¹ * (‖x‖ * heatKernel t x)) =
              (t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * (2 * t)⁻¹) * (‖x‖ * heatKernel t x) :=
          fun _ => by ring
        simp_rw [hfac, ENNReal.ofReal_mul hcoeff]
        have hint_x : Integrable (fun x : E => ‖x‖ * heatKernel t x) volume := by
          simpa only [Real.rpow_one] using
            TauCeti.integrable_norm_rpow_mul_heatKernel (E := E) ht zero_le_one
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hint_x
            (.of_forall fun x => mul_nonneg (norm_nonneg x) (heatKernel_pos ht x).le),
          hscale ht, ← ENNReal.ofReal_mul hcoeff]
        congr 1
        have hpow : t ^ (s / 2 - 1) * t⁻¹ * t ^ (1 / 2 : ℝ) = t ^ ((s - 1) / 2 - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 1; ring
        rw [mul_inv]
        calc t ^ (s / 2 - 1) * Real.exp (-(lam * t)) * (2⁻¹ * t⁻¹) * (t ^ (1 / 2 : ℝ) * M₁)
            = (M₁ / 2) * ((t ^ (s / 2 - 1) * t⁻¹ * t ^ (1 / 2 : ℝ)) * Real.exp (-(lam * t))) := by
              ring
          _ = (M₁ / 2) * (t ^ ((s - 1) / 2 - 1) * Real.exp (-(lam * t))) := by rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hγ := (integrableOn_Ioi_rpow_mul_exp_neg_mul
      (α := (s - 1) / 2) (c := lam) (by linarith) hlam).const_mul (M₁ / 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hγ
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by positivity)]
    exact ENNReal.ofReal_lt_top
  have hint := hprod.integral_prod_right.const_mul (Real.Gamma (s / 2))⁻¹
  refine hint.congr (.of_forall fun x => ?_)
  dsimp only
  rw [besselRadGrad_def, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring

/-- `L¹` integrability of `‖fderiv ℝ (shiftedBesselKernel lam s)‖` for `lam > 0` and `s > 1`. -/
theorem integrable_norm_fderiv_shiftedBesselKernel {lam s : ℝ} (hlam : 0 < lam) (hs : 1 < s) :
    Integrable (fun x : E => ‖fderiv ℝ (shiftedBesselKernel lam s : E → ℝ) x‖) volume := by
  refine (integrable_norm_mul_besselRadGrad (E := E) hlam hs).congr ?_
  filter_upwards [ae_ne_zero_or_finrank_zero (E := E)] with x hx
  rw [(hasFDerivAt_shiftedBesselKernel hlam hx).fderiv, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (besselRadGrad_nonneg lam (by linarith) x), innerSL_apply_norm, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform pointwise upper bound on `shiftedBesselKernel lam s` outside the open ball of radius
`r > 0`. -/
theorem exists_shiftedBesselKernel_le_of_le_norm {lam s r : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, r ≤ ‖z‖ → shiftedBesselKernel lam s z ≤ M := by
  set c : ℝ := r ^ 2 / 4
  have hc : 0 < c := by positivity
  set dE : ℝ := (Module.finrank ℝ E : ℝ)
  set bound : ℝ → ℝ := fun t =>
    (4 * π) ^ (-dE / 2) *
      (t ^ (s / 2 - 1 - dE / 2) * Real.exp (-(lam * t)) * Real.exp (-(c / t)))
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_Ioi_rpow_mul_exp_neg_sub (s / 2 - 1 - dE / 2) hlam hc).const_mul _
  set M : ℝ := (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), bound t
  have hγ : 0 ≤ (Real.Gamma (s / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hs)).le
  have hM : 0 ≤ M := mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by
    dsimp only [bound]; positivity)
  refine ⟨M, hM, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
  have hint := integrableOn_rpow_exp_heatKernel_of_ne_zero (s / 2 - 1) hlam hz0
  rw [shiftedBesselKernel_def]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint hbound_int measurableSet_Ioi fun t (ht : 0 < t) => ?_) hγ
  rw [heatKernel_apply, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht.le]
  have hpow : t ^ (s / 2 - 1) * t ^ (-dE / 2) = t ^ (s / 2 - 1 - dE / 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hexp : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ Real.exp (-(c / t)) := by
    refine Real.exp_le_exp.2 ?_
    have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    simp only [c]
    have h4t : 0 < t * 4 := by positivity
    rw [div_div, mul_comm 4 t, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hsq h4t.le)
  calc t ^ (s / 2 - 1) * Real.exp (-(lam * t)) *
        ((4 * π) ^ (-dE / 2) * t ^ (-dE / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)))
      = (4 * π) ^ (-dE / 2) * ((t ^ (s / 2 - 1) * t ^ (-dE / 2)) * Real.exp (-(lam * t)) *
          Real.exp (-‖z‖ ^ 2 / (4 * t))) := by ring
    _ = (4 * π) ^ (-dE / 2) * (t ^ (s / 2 - 1 - dE / 2) * Real.exp (-(lam * t)) *
          Real.exp (-‖z‖ ^ 2 / (4 * t))) := by rw [hpow]
    _ ≤ bound t := by dsimp only [bound]; gcongr

/-- Away from the origin (`x ≠ 0`), `y ↦ G_{s₁}^{(λ)}(x - y) * G_{s₂}^{(λ)}(y)` is integrable. -/
theorem integrable_shiftedBesselKernel_mul_of_ne_zero {lam s₁ s₂ : ℝ}
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {x : E} (hx : x ≠ 0) :
    Integrable (fun y : E => shiftedBesselKernel lam s₁ (x - y) *
      shiftedBesselKernel lam s₂ y) volume := by
  have hr : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_shiftedBesselKernel_le_of_le_norm (E := E) hlam hs₁ hr
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_shiftedBesselKernel_le_of_le_norm (E := E) hlam hs₂ hr
  have hmeas₁ : AEStronglyMeasurable (fun y : E => shiftedBesselKernel lam s₁ (x - y)) volume :=
    (integrable_shiftedBesselKernel hlam hs₁).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hmeas : AEStronglyMeasurable
      (fun y : E => shiftedBesselKernel lam s₁ (x - y) * shiftedBesselKernel lam s₂ y) volume :=
    hmeas₁.mul (integrable_shiftedBesselKernel hlam hs₂).aestronglyMeasurable
  have hdom : Integrable (fun y : E =>
      M₁ * shiftedBesselKernel lam s₂ y + M₂ * shiftedBesselKernel lam s₁ (x - y)) volume :=
    ((integrable_shiftedBesselKernel hlam hs₂).const_mul M₁).add
      (((integrable_shiftedBesselKernel hlam hs₁).comp_sub_left x).const_mul M₂)
  refine hdom.mono' hmeas (.of_forall fun y => ?_)
  have h1 : 0 ≤ shiftedBesselKernel lam s₁ (x - y) := shiftedBesselKernel_nonneg lam hs₁ _
  have h2 : 0 ≤ shiftedBesselKernel lam s₂ y := shiftedBesselKernel_nonneg lam hs₂ _
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  by_cases hy : ‖x‖ / 2 ≤ ‖y‖
  · calc shiftedBesselKernel lam s₁ (x - y) * shiftedBesselKernel lam s₂ y
        ≤ shiftedBesselKernel lam s₁ (x - y) * M₂ := mul_le_mul_of_nonneg_left (hbd₂ y hy) h1
      _ = M₂ * shiftedBesselKernel lam s₁ (x - y) := mul_comm _ _
      _ ≤ M₁ * shiftedBesselKernel lam s₂ y + M₂ * shiftedBesselKernel lam s₁ (x - y) :=
          le_add_of_nonneg_left (mul_nonneg hM₁ h2)
  · push Not at hy
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le x y
      linarith
    calc shiftedBesselKernel lam s₁ (x - y) * shiftedBesselKernel lam s₂ y
        ≤ M₁ * shiftedBesselKernel lam s₂ y := mul_le_mul_of_nonneg_right (hbd₁ (x - y) hxy) h2
      _ ≤ M₁ * shiftedBesselKernel lam s₂ y + M₂ * shiftedBesselKernel lam s₁ (x - y) :=
          le_add_of_nonneg_right (mul_nonneg hM₂ h1)

private lemma continuousOn_shiftedBesselKernel_conv {lam s₁ s₂ : ℝ}
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ContinuousOn (shiftedBesselKernel lam s₁ ⋆ shiftedBesselKernel lam s₂ : E → ℝ)
      {x : E | x ≠ 0} := by
  intro x₀ (hx₀ : x₀ ≠ 0)
  set r₀ : ℝ := ‖x₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx₀
  let χ : E → ℝ := fun y => max 0 (min 1 (3 * ‖y‖ / r₀ - 1))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_nn : ∀ y : E, 0 ≤ χ y := fun _ => le_max_left _ _
  have hχ_le : ∀ y : E, χ y ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
  have hχ_zero : ∀ {y : E}, ‖y‖ ≤ r₀ / 3 → χ y = 0 := fun {y} hy => by
    have hle : 3 * ‖y‖ / r₀ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hr₀]; linarith
    exact max_eq_left ((min_le_right _ _).trans hle)
  have hχ_one : ∀ {y : E}, 2 * r₀ / 3 ≤ ‖y‖ → χ y = 1 := fun {y} hy => by
    have hge : 1 ≤ 3 * ‖y‖ / r₀ - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hr₀]; linarith
    have hmin : min 1 (3 * ‖y‖ / r₀ - 1) = 1 := min_eq_left hge
    simp [χ, hmin]
  obtain ⟨M₁, hM₁, hbd₁⟩ :=
    exists_shiftedBesselKernel_le_of_le_norm (E := E) hlam hs₁ (by positivity : 0 < r₀ / 6)
  obtain ⟨M₂, hM₂, hbd₂⟩ :=
    exists_shiftedBesselKernel_le_of_le_norm (E := E) hlam hs₂ (by positivity : 0 < r₀ / 3)
  have hmeas_sub : ∀ z : E,
      AEStronglyMeasurable (fun y : E => shiftedBesselKernel lam s₁ (z - y)) volume := fun z =>
    (integrable_shiftedBesselKernel hlam hs₁).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving
  have hF₁ : ContinuousOn
      (fun z : E => ∫ y : E, (1 - χ y) * shiftedBesselKernel lam s₁ (z - y) *
        shiftedBesselKernel lam s₂ y) (Metric.ball x₀ (r₀ / 6)) := by
    refine continuousOn_of_dominated
      (bound := fun y : E => M₁ * shiftedBesselKernel lam s₂ y) ?_ ?_
      ((integrable_shiftedBesselKernel hlam hs₂).const_mul M₁) (.of_forall fun y => ?_)
    · intro z _
      exact ((continuous_const.sub hχ_cont).aestronglyMeasurable.mul (hmeas_sub z)).mul
        (integrable_shiftedBesselKernel hlam hs₂).aestronglyMeasurable
    · intro z hz
      have hdist : ‖z - x₀‖ < r₀ / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      refine .of_forall fun y => ?_
      have h1 : 0 ≤ 1 - χ y := sub_nonneg.mpr (hχ_le y)
      have hG₁ := shiftedBesselKernel_nonneg lam hs₁ (z - y)
      have hG₂ := shiftedBesselKernel_nonneg lam hs₂ y
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 hG₁) hG₂)]
      by_cases hy : 2 * r₀ / 3 ≤ ‖y‖
      · rw [hχ_one hy, sub_self, zero_mul, zero_mul]
        exact mul_nonneg hM₁ hG₂
      · push Not at hy
        have hzy : r₀ / 6 ≤ ‖z - y‖ := by
          have htri1 := norm_sub_norm_le x₀ z
          rw [norm_sub_rev] at htri1
          have htri2 := norm_sub_norm_le z y
          linarith
        calc (1 - χ y) * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y
            ≤ 1 * M₁ * shiftedBesselKernel lam s₂ y := by
              gcongr
              · linarith [hχ_nn y]
              · exact hbd₁ (z - y) hzy
          _ = M₁ * shiftedBesselKernel lam s₂ y := by ring
    · by_cases hy : 2 * r₀ / 3 ≤ ‖y‖
      · simp only [hχ_one hy, sub_self, zero_mul]
        exact continuousOn_const
      · push Not at hy
        have hG₁_cont : ContinuousOn (fun z : E => shiftedBesselKernel lam s₁ (z - y))
            (Metric.ball x₀ (r₀ / 6)) := by
          refine (continuousOn_shiftedBesselKernel hlam).comp
            (continuous_id.sub continuous_const).continuousOn fun z hz => ?_
          have hdist : ‖z - x₀‖ < r₀ / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have htri1 := norm_sub_norm_le x₀ z
          rw [norm_sub_rev] at htri1
          have htri2 := norm_sub_norm_le z y
          exact norm_pos_iff.mp (by linarith)
        exact (continuousOn_const.mul hG₁_cont).mul continuousOn_const
  let g : E → ℝ := fun u => χ u * shiftedBesselKernel lam s₂ u
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      have hnhds : Metric.ball (0 : E) (r₀ / 3) ∈ 𝓝 (0 : E) :=
        Metric.ball_mem_nhds 0 (by positivity)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hnhds] with v hv
      have hv' : ‖v‖ ≤ r₀ / 3 := (mem_ball_zero_iff.mp hv).le
      simp [g, hχ_zero hv']
    · exact hχ_cont.continuousAt.mul
        ((continuousOn_shiftedBesselKernel hlam).continuousAt (isOpen_ne.mem_nhds hu))
  have hg_bd : ∀ u : E, ‖g u‖ ≤ M₂ := fun u => by
    have hG₂ := shiftedBesselKernel_nonneg lam hs₂ u
    rw [Real.norm_of_nonneg (mul_nonneg (hχ_nn u) hG₂)]
    by_cases hu : r₀ / 3 ≤ ‖u‖
    · calc χ u * shiftedBesselKernel lam s₂ u
          ≤ 1 * M₂ := mul_le_mul (hχ_le u) (hbd₂ u hu) hG₂ zero_le_one
        _ = M₂ := one_mul _
    · push Not at hu
      rw [hχ_zero hu.le, zero_mul]
      exact hM₂
  have hF₂ : Continuous (fun z : E => ∫ w : E, shiftedBesselKernel lam s₁ w * g (z - w)) := by
    refine continuous_of_dominated
      (bound := fun w : E => shiftedBesselKernel lam s₁ w * M₂)
      (fun z => (integrable_shiftedBesselKernel hlam hs₁).aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun z => .of_forall fun w => ?_)
      ((integrable_shiftedBesselKernel hlam hs₁).mul_const M₂)
      (.of_forall fun w => continuous_const.mul
        (hg_cont.comp (continuous_id.sub continuous_const)))
    rw [norm_mul, Real.norm_of_nonneg (shiftedBesselKernel_nonneg lam hs₁ w)]
    exact mul_le_mul_of_nonneg_left (hg_bd _) (shiftedBesselKernel_nonneg lam hs₁ w)
  have hconv_eq : Set.EqOn (shiftedBesselKernel lam s₁ ⋆ shiftedBesselKernel lam s₂ : E → ℝ)
      (fun z : E =>
        (∫ y : E, (1 - χ y) * shiftedBesselKernel lam s₁ (z - y) *
          shiftedBesselKernel lam s₂ y) +
        (∫ w : E, shiftedBesselKernel lam s₁ w * g (z - w)))
      (Metric.ball x₀ (r₀ / 6)) := by
    intro z hz
    have hdist : ‖z - x₀‖ < r₀ / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz0 : z ≠ 0 := by
      have htri := norm_sub_norm_le x₀ z
      rw [norm_sub_rev] at htri
      exact norm_pos_iff.mp (by linarith)
    have hint_tot := integrable_shiftedBesselKernel_mul_of_ne_zero hlam hs₁ hs₂ hz0
    have hint₁ : Integrable (fun y : E =>
        (1 - χ y) * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y) volume := by
      refine hint_tot.mono'
        (((continuous_const.sub hχ_cont).aestronglyMeasurable.mul (hmeas_sub z)).mul
          (integrable_shiftedBesselKernel hlam hs₂).aestronglyMeasurable)
        (.of_forall fun y => ?_)
      have hG₁ := shiftedBesselKernel_nonneg lam hs₁ (z - y)
      have hG₂ := shiftedBesselKernel_nonneg lam hs₂ y
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hχ_le y)) hG₁) hG₂),
        mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hG₁ hG₂) (by linarith [hχ_nn y])
    have hint₂ : Integrable (fun y : E =>
        χ y * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y) volume := by
      refine hint_tot.mono'
        ((hχ_cont.aestronglyMeasurable.mul (hmeas_sub z)).mul
          (integrable_shiftedBesselKernel hlam hs₂).aestronglyMeasurable)
        (.of_forall fun y => ?_)
      have hG₁ := shiftedBesselKernel_nonneg lam hs₁ (z - y)
      have hG₂ := shiftedBesselKernel_nonneg lam hs₂ y
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hχ_nn y) hG₁) hG₂), mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hG₁ hG₂) (hχ_le y)
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    have hsplit : (fun y : E => shiftedBesselKernel lam s₁ (z - y) *
          shiftedBesselKernel lam s₂ y) =
        fun y : E =>
          (1 - χ y) * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y +
          χ y * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y := by
      ext y; ring
    rw [hsplit, integral_add hint₁ hint₂]
    congr 1
    rw [← integral_sub_left_eq_self
      (fun y : E => χ y * shiftedBesselKernel lam s₁ (z - y) * shiftedBesselKernel lam s₂ y)
      volume z]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only [g]
    rw [sub_sub_cancel]
    ring
  have hsum_cont : ContinuousOn
      (shiftedBesselKernel lam s₁ ⋆ shiftedBesselKernel lam s₂ : E → ℝ)
      (Metric.ball x₀ (r₀ / 6)) :=
    (hF₁.add hF₂.continuousOn).congr hconv_eq
  exact (hsum_cont.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by positivity)))).continuousWithinAt

/-- Pointwise semigroup convolution law for shifted Bessel kernels away from the origin:
for `lam, s₁, s₂ > 0` and `x ≠ 0`, `y ↦ G_{s₁}^{(λ)}(x - y) * G_{s₂}^{(λ)}(y)` is integrable
and `∫ y, G_{s₁}^{(λ)}(x - y) * G_{s₂}^{(λ)}(y) = G_{s₁ + s₂}^{(λ)}(x)`. -/
theorem shiftedBesselKernel_conv_shiftedBesselKernel_of_ne_zero {lam s₁ s₂ : ℝ}
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {x : E} (hx : x ≠ 0) :
    Integrable (fun y : E => shiftedBesselKernel lam s₁ (x - y) *
        shiftedBesselKernel lam s₂ y) volume ∧
      ∫ y : E, shiftedBesselKernel lam s₁ (x - y) * shiftedBesselKernel lam s₂ y =
        shiftedBesselKernel lam (s₁ + s₂) x := by
  refine ⟨integrable_shiftedBesselKernel_mul_of_ne_zero hlam hs₁ hs₂ hx, ?_⟩
  have hpt := eq_of_ae_eq_of_continuousOn_ne_zero
    (shiftedBesselKernel_conv_shiftedBesselKernel_ae (E := E) hlam hs₁ hs₂)
    (continuousOn_shiftedBesselKernel_conv hlam hs₁ hs₂)
    (continuousOn_shiftedBesselKernel hlam) (Or.inl hx)
  rw [convolution_lsmul_swap] at hpt
  simpa only [smul_eq_mul] using hpt

end SpatialDerivatives

/-! ### Section 5: Resolvent identity via 1D fundamental theorem of calculus -/

section ResolventIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Resolvent identity via 1D FTC**: for any `lam > 0` and `φ ∈ C_c²(E)`,
`∫ y, G_2^{(λ)}(x - y) * (λ φ(y) - Δ φ(y)) dy = φ(x)` at every point `x : E`. -/
theorem shiftedBesselKernel_two_conv_sub_laplacian {lam : ℝ} (hlam : 0 < lam)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (x : E) :
    ∫ y : E, shiftedBesselKernel lam 2 (x - y) * (lam * φ y - Δ φ y) = φ x := by
  let ψ : E → ℝ := fun y => lam * φ y - Δ φ y
  have hψ_cont : Continuous ψ := (continuous_const.mul hφ.continuous).sub hφ.continuous_laplacian
  have hψ_cs : HasCompactSupport ψ := (hc.mul_left).sub hc.laplacian
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨Mψ, hMψ⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0)
  have hMψ_nn : 0 ≤ Mψ := (norm_nonneg (ψ 0)).trans (hMψ 0)
  let F : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * (heatKernel t ⋆ φ) x
  let g : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * (heatKernel t ⋆ ψ) x
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F (-(g t)) t := fun t ht => by
    have hKφ := hasDerivAt_heatKernel_convolution_of_hasCompactSupport hφ hc ht x
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)))
        (-lam * Real.exp (-(lam * t))) t := by
      have hlin : HasDerivAt (fun s : ℝ => (-lam) * s) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      have heq_fn : (fun s : ℝ => Real.exp (-(lam * s))) =
          fun s : ℝ => Real.exp ((-lam) * s) := by
        ext s; congr 1; ring
      rw [heq_fn]
      have hret := hlin.exp
      rw [show (-lam) * t = -(lam * t) by ring, mul_comm] at hret
      exact hret
    have hprod := hexp.mul hKφ
    have hlin_conv : (heatKernel t ⋆ ψ) x =
        lam * (heatKernel t ⋆ φ) x - (heatKernel t ⋆ Δ φ) x := by
      have h1 : Integrable (fun y : E => heatKernel t y * (lam * φ (x - y))) volume := by
        refine ((integrable_heatKernel ht).const_mul (|lam| * Mφ)).mono'
          (((contDiff_heatKernel (E := E) (k := 0) t).continuous.mul
            (continuous_const.mul (hφ.continuous.comp (continuous_const.sub continuous_id))))
            |>.aestronglyMeasurable) (.of_forall fun y => ?_)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_pos ht y).le, Real.norm_eq_abs]
        have hbd := hMφ (x - y)
        have hK_nn : 0 ≤ heatKernel t y := (heatKernel_pos ht y).le
        calc heatKernel t y * (|lam| * ‖φ (x - y)‖)
            ≤ heatKernel t y * (|lam| * Mφ) := by gcongr
          _ = |lam| * Mφ * heatKernel t y := by ring
      have h2 : Integrable (fun y : E => heatKernel t y * Δ φ (x - y)) volume := by
        obtain ⟨MΔ, hMΔ⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
        refine ((integrable_heatKernel ht).const_mul MΔ).mono'
          (((contDiff_heatKernel (E := E) (k := 0) t).continuous.mul
            (hφ.continuous_laplacian.comp (continuous_const.sub continuous_id)))
            |>.aestronglyMeasurable) (.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ht y).le]
        exact (mul_le_mul_of_nonneg_left (hMΔ (x - y)) (heatKernel_pos ht y).le).trans_eq
          (mul_comm _ _)
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ψ]
      have hrew : (fun y : E => heatKernel t y * (lam * φ (x - y) - Δ φ (x - y))) =
          (fun y : E => heatKernel t y * (lam * φ (x - y)) - heatKernel t y * Δ φ (x - y)) := by
        ext y; ring
      rw [hrew, integral_sub h1 h2]
      have hpull : (fun y : E => heatKernel t y * (lam * φ (x - y))) =
          fun y : E => lam * (heatKernel t y * φ (x - y)) := by ext y; ring
      rw [hpull, integral_const_mul]
    convert hprod using 1
    dsimp only [g]
    rw [hlin_conv]
    ring
  have hg_cont : ContinuousOn g (Ioi 0) := fun t (ht : 0 < t) => by
    have hKψ := hasDerivAt_heatKernel_convolution ht (ae_of_all _ hMψ) x
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.mul
      hKψ.continuousAt).continuousWithinAt
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Mψ * Real.exp (-(lam * t))) (Ioi 0) volume := by
      have h1 : IntegrableOn (fun t : ℝ => Mψ * (t ^ ((1 : ℝ) - 1) * Real.exp (-(lam * t))))
          (Ioi 0) volume :=
        (integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1) zero_lt_one hlam).const_mul Mψ
      refine h1.congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hdom.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd := norm_heatKernel_convolution_le ht (ae_of_all _ hMψ) x
    exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 (φ x)) := by
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun t : ℝ => Real.exp (-(lam * t))) 0 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hK0 : Tendsto (fun t : ℝ => (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (φ x)) :=
      (tendsto_heatKernel_convolution hφ.continuous.aestronglyMeasurable (ae_of_all _ hMφ)
        hφ.continuous.continuousAt).comp (tendsto_id.prodMk tendsto_const_nhds)
    simpa using hexp0.mul hK0
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hlim : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hlam))
      simpa using hlim.const_mul Mφ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd := norm_heatKernel_convolution_le ht (ae_of_all _ hMφ) x
    exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hFTC : ∀ R : ℝ, 0 < R → ∫ t in (0 : ℝ)..R, g t = φ x - F R := fun R hR => by
    have hint_R : IntervalIntegrable (fun t => -(g t)) volume 0 R :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (hg_int.mono_set Ioc_subset_Ioi_self)).neg
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR
      (fun t ht => hF_deriv t ht.1) hint_R hF_zero
      ((hF_deriv R hR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_neg] at hsub
    linarith
  have hIoi : ∫ t in Ioi (0 : ℝ), g t = φ x := by
    have ht1 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, g t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
    have ht2 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, g t) atTop (𝓝 (φ x)) := by
      have hsub : Tendsto (fun R : ℝ => φ x - F R) atTop (𝓝 (φ x)) := by
        simpa using tendsto_const_nhds.sub hF_top
      exact hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => (hFTC R hR).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hprod : Integrable (fun p : ℝ × E => Real.exp (-(lam * p.1)) * heatKernel p.1 (x - p.2) *
      ψ p.2) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hbase := integrable_shiftedBesselSubordinate_prod (E := E) hlam (by norm_num : (0 : ℝ) < 2)
    have hflip : Integrable (fun p : ℝ × E =>
        Real.exp (-(lam * p.1)) * heatKernel p.1 (x - p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hmp : MeasurePreserving (fun p : ℝ × E => (p.1, x - p.2))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (MeasurePreserving.id _).prod (Measure.measurePreserving_sub_left volume x)
      have h1 := hmp.integrable_comp_of_integrable hbase
      refine h1.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
        with p (hp : 0 < p.1)
      simp
    refine (hflip.norm.const_mul Mψ).mono'
      (hflip.aestronglyMeasurable.mul (hψ_cont.comp continuous_snd).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : 0 < p.1)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hMψ p.2) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hswap := integral_integral_swap (f := fun (t : ℝ) (y : E) =>
      Real.exp (-(lam * t)) * heatKernel t (x - y) * ψ y) hprod
  have hlhs : ∫ t in Ioi (0 : ℝ), ∫ y : E,
      Real.exp (-(lam * t)) * heatKernel t (x - y) * ψ y = ∫ t in Ioi (0 : ℝ), g t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    dsimp only [g]
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => by ring)
  have hrhs : ∫ y : E, ∫ t in Ioi (0 : ℝ),
      Real.exp (-(lam * t)) * heatKernel t (x - y) * ψ y =
      ∫ y : E, shiftedBesselKernel lam 2 (x - y) * ψ y := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [integral_mul_const, shiftedBesselKernel_def]
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.Gamma_one, inv_one, one_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp
  rw [← hrhs, ← hswap, hlhs, hIoi]

end ResolventIdentity


end ProbabilityTheory
