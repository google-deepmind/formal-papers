module

public import PaperLib.Analysis.FractionalSobolev.RealSpace

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fourier--Gagliardo Equivalence and Absolute-Value Contraction

For a finite-dimensional real inner product space `E` and fractional order `0 < s < 1`, we relate
the Fourier-analytic homogeneous seminorm `RealFracSobolev.fracSeminormSq` to the Gagliardo
difference-quotient integral
`∫⁻ h, ‖h‖ₑ^{-(dim E + 2s)} ∫⁻ x, ‖v(x + h) - v(x)‖ₑ² dx dh`
via Plancherel's theorem and Tonelli's theorem.

First, for every `v ∈ L²(E; ℝ)` and translation step `h ∈ E`, Plancherel's theorem gives
`∫⁻ x, ‖v(x + h) - v(x)‖ₑ² = ∫⁻ ξ, 4 sin²(π ⟪h, ξ⟫) ‖𝓕 v(ξ)‖ₑ²`.
Integrating against `‖h‖ₑ^{-(dim E + 2s)}` and swapping the order of integration via Tonelli yields
the exact Fourier--Gagliardo identity with explicit positive finite constant `gagliardoConst E s`
(whenever `Nontrivial E`), evaluated by rotation and scaling invariance.

As an immediate consequence of the pointwise contraction `||u(x + h)| - |u(x)|| ≤ |u(x + h) - u(x)|`
(and the trivial zero-seminorm case when `Subsingleton E`), the pointwise absolute value `|u|`
belongs to `RealFracSobolev E s` for every `0 < s < 1` and satisfies the Dirichlet contraction
`fracSeminormSq (abs hs₀ hs₁ u) ≤ fracSeminormSq u` and `‖abs hs₀ hs₁ u‖ ≤ ‖u‖`.

## Main declarations

* `TauCeti.RealFracSobolev.gagliardoConst`, `TauCeti.RealFracSobolev.gagliardoConst_eq`,
  `TauCeti.RealFracSobolev.gagliardoConst_pos`, `TauCeti.RealFracSobolev.gagliardoConst_ne_top`:
  Fourier--Gagliardo proportionality constant, rotation invariance, positivity, and finiteness.
* `TauCeti.RealFracSobolev.gagliardoLIntegral`,
  `TauCeti.RealFracSobolev.lintegral_enorm_sub_sq_eq_fourier`,
  `TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier`,
  `TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq`:
  Gagliardo double `lintegral`, Plancherel difference identity, and Fourier--Gagliardo equivalence.
* `TauCeti.RealFracSobolev.abs`, `TauCeti.RealFracSobolev.abs_toLp_ae`,
  `TauCeti.RealFracSobolev.abs_nonneg_ae`, `TauCeti.RealFracSobolev.norm_toLp_abs`,
  `TauCeti.RealFracSobolev.fracSeminormSq_abs_le`, `TauCeti.RealFracSobolev.norm_abs_le`:
  pointwise absolute value in `RealFracSobolev E s` (`0 < s < 1`) and fractional seminorm
  contraction.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section PlancherelDifference

/-- Elementary trigonometric identity: `‖exp(2π i θ) - 1‖² = 4 sin²(π θ)`. -/
private theorem norm_cexp_two_pi_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((2 * π * θ : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (π * θ) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  have hcs := Real.sin_sq_add_cos_sq (2 * π * θ)
  have hcos : Real.cos (2 * π * θ) = 1 - 2 * Real.sin (π * θ) ^ 2 := by
    rw [show 2 * π * θ = 2 * (π * θ) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π * θ)]
  nlinarith

/-- Pointwise phase modulation `ξ ↦ exp(2π i ⟪h, ξ⟫) • f ξ` as an `L²` function. -/
private def phaseModLp (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  have hcont : Continuous (fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I)) := by
    fun_prop
  have hmem : MemLp (fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * f ξ)
      2 volume := by
    refine (Lp.memLp f).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  hmem.toLp _

private theorem coeFn_phaseModLp (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    phaseModLp h f =ᵐ[volume]
      fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * f ξ := by
  unfold phaseModLp
  exact MemLp.coeFn_toLp _

private theorem continuous_phaseModLp (h : E) : Continuous (phaseModLp (E := E) h) := by
  refine Isometry.continuous fun f g ↦ ?_
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, Lp.eNorm_def, Lp.eNorm_def]
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_sub (phaseModLp h f) (phaseModLp h g),
    coeFn_phaseModLp h f, coeFn_phaseModLp h g, Lp.coeFn_sub f g] with ξ h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    h4, Pi.sub_apply]

/-- Fourier transform of an `L²` translation: `𝓕 (τ_h f) = phaseModLp h (𝓕 f)`. -/
private theorem fourier_translateLp (h : E) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 ((volume : Measure E).translateLp 2 h f) = phaseModLp h (𝓕 f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hc1 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦
      𝓕 ((volume : Measure E).translateLp 2 h g)) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp ((volume : Measure E).translateLp 2 h).continuous
  have hc2 : Continuous (fun g : Lp ℂ 2 (volume : Measure E) ↦ phaseModLp h (𝓕 g)) :=
    (continuous_phaseModLp h).comp (Lp.fourierTransformₗᵢ E ℂ).continuous
  refine congrFun (hdense.equalizer hc1 hc2 (funext fun φ ↦ ?_)) f
  change 𝓕 ((volume : Measure E).translateLp 2 h (φ.toLp 2)) = phaseModLp h (𝓕 (φ.toLp 2))
  have hint_t : Integrable (fun x : E ↦ φ (x + h)) volume :=
    (φ.integrable (μ := volume)).comp_add_right h
  have hmem_t : MemLp (fun x : E ↦ φ (x + h)) 2 volume :=
    (φ.memLp 2 two_ne_zero volume).comp_measurePreserving (measurePreserving_add_right volume h)
  have ht_eq : (volume : Measure E).translateLp 2 h (φ.toLp 2) = hmem_t.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Measure.coeFn_translateLp h (φ.toLp 2), hmem_t.coeFn_toLp,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp two_ne_zero volume)] with x h1 h2 h3
    rw [h1, h2]; exact h3
  have hf_t : (𝓕 (fun x : E ↦ φ (x + h))) =
      fun ξ : E ↦ Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) * 𝓕 φ ξ := by
    ext ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hshift := integral_add_right_eq_self (μ := (volume : Measure E))
      (fun x : E ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • φ (x + h)) (-h)
    rw [← hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [neg_add_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_add_left, inner_neg_left]
    push_cast; ring
  refine Lp.ext ?_
  filter_upwards [ht_eq ▸ hint_t.coeFn_fourier_toLp hmem_t,
    coeFn_phaseModLp h (𝓕 (φ.toLp 2)),
    SchwartzMap.toLp_fourier_eq φ ▸ (𝓕 φ).coeFn_toLp two_ne_zero volume] with ξ h1 h2 h3
  rw [h1, h2, h3, hf_t]

/-- Plancherel difference-quotient identity: for every `v ∈ L²(E; ℝ)` and `h ∈ E`,
`∫⁻ x, ‖v(x + h) - v(x)‖ₑ² = ∫⁻ ξ, 4 sin²(π ⟪h, ξ⟫) ‖𝓕 v(ξ)‖ₑ²`. -/
theorem lintegral_enorm_sub_sq_eq_fourier (v : Lp ℝ 2 (volume : Measure E)) (h : E) :
    (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2) =
      ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) *
        ‖(𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set vℂ : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp v
  set d : Lp ℂ 2 (volume : Measure E) := (volume : Measure E).translateLp 2 h vℂ - vℂ
  set fd : Lp ℂ 2 (volume : Measure E) := 𝓕 d
  have hd_ae : d =ᵐ[volume] fun x : E ↦ ((v (x + h) - v x : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub ((volume : Measure E).translateLp 2 h vℂ) vℂ,
      Measure.coeFn_translateLp h vℂ,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (Complex.ofRealCLM.coeFn_compLp v),
      Complex.ofRealCLM.coeFn_compLp v] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h2 h3
    rw [h1, Pi.sub_apply, h2]
    change (Complex.ofRealCLM.compLp v) (x + h) - (Complex.ofRealCLM.compLp v) x = _
    rw [h3, h4]
    simp [Complex.ofReal_sub]
  have hfd_ae : fd =ᵐ[volume]
      fun ξ : E ↦ (Complex.exp ((2 * π * ⟪h, ξ⟫_ℝ : ℝ) * Complex.I) - 1) * (𝓕 vℂ) ξ := by
    have hfd_eq : fd = phaseModLp h (𝓕 vℂ) - 𝓕 vℂ := by
      change Lp.fourierTransformₗᵢ E ℂ _ = _
      rw [map_sub]
      exact congrArg (· - 𝓕 vℂ) (fourier_translateLp h vℂ)
    rw [hfd_eq]
    filter_upwards [Lp.coeFn_sub (phaseModLp h (𝓕 vℂ)) (𝓕 vℂ),
      coeFn_phaseModLp h (𝓕 vℂ)] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2, sub_mul, one_mul]
  have heLp_sq : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm g 2 volume ^ 2 = ∫⁻ x : E, ‖g x‖ₑ ^ 2 := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g)]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hplanch : ∫⁻ x : E, ‖d x‖ₑ ^ 2 = ∫⁻ ξ : E, ‖fd ξ‖ₑ ^ 2 := by
    rw [← heLp_sq d, ← heLp_sq fd]
    have hnorm : eLpNorm d 2 volume = eLpNorm fd 2 volume := by
      rw [← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top d) (Lp.eLpNorm_ne_top fd),
        ← Lp.norm_def, ← Lp.norm_def]
      exact (Lp.norm_fourier_eq d).symm
    rw [hnorm]
  calc (∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2)
      = ∫⁻ x : E, ‖d x‖ₑ ^ 2 := by
          refine lintegral_congr_ae (hd_ae.mono fun x hx ↦ ?_)
          dsimp only
          simp only [hx, ← ofReal_norm, Complex.norm_real]
    _ = ∫⁻ ξ : E, ‖fd ξ‖ₑ ^ 2 := hplanch
    _ = ∫⁻ ξ : E, ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) *
          ‖(𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
          refine lintegral_congr_ae (hfd_ae.mono fun ξ hξ ↦ ?_)
          dsimp only
          rw [hξ, eNorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            norm_cexp_two_pi_mul_I_sub_one_sq]

end PlancherelDifference

section GagliardoConstant

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Existence of a unit vector in any nontrivial real inner product space. -/
private theorem exists_unit_vector [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Existence of a linear isometry sending any unit vector `e₁` to any unit vector `e₂`. -/
private theorem exists_linearIsometryEquiv_unit {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R e₁ = e₂ :=
  ⟨(ℝ ∙ (e₁ - e₂))ᗮ.reflection, Submodule.reflection_sub (h1.trans h2.symm)⟩

/-- The unnormalized directional Gagliardo kernel integral along `ξ : E`. -/
private def dirKernel (s : ℝ) (ξ : E) : ℝ≥0∞ :=
  ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
    ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2)

/-- Rotation invariance of `dirKernel`: any two unit vectors yield the same integral. -/
private theorem dirKernel_eq_of_norm_eq_one {s : ℝ} {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) :
    dirKernel s e₁ = dirKernel s e₂ := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_unit h2 h1
  rw [dirKernel, dirKernel]
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  rw [← hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun h ↦ ?_
  rw [show ‖R h‖ₑ = ‖h‖ₑ by simp [eNorm_eq_nnNorm], ← hR, R.inner_map_map]

/-- Scaling invariance of `dirKernel`: for every `ξ : E`, `0 < s`, and unit vector `e₀`,
`dirKernel s ξ = ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * dirKernel s e₀`. -/
private theorem dirKernel_eq_mul {s : ℝ} (hs : 0 < s) {e₀ : E} (he₀ : ‖e₀‖ = 1) (ξ : E) :
    dirKernel s ξ = ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * dirKernel s e₀ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [dirKernel, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
  · set r : ℝ := ‖ξ‖
    have hr : 0 < r := norm_pos_iff.mpr hξ
    set u : E := r⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    rw [← dirKernel_eq_of_norm_eq_one hu he₀, dirKernel, dirKernel]
    have hmeas : Measurable fun h : E ↦
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) := by fun_prop
    have hmap := Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hr.ne')
    have hchange : (∫⁻ y : E,
        ‖r⁻¹ • y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪r⁻¹ • y, ξ⟫_ℝ) ^ 2)) =
        ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
            ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) := by
      have hl := lintegral_map hmeas (measurable_const_smul r⁻¹) (μ := (volume : Measure E))
      rw [hmap, lintegral_smul_measure] at hl
      have habs : |((r⁻¹) ^ Module.finrank ℝ E)⁻¹| = r ^ Module.finrank ℝ E := by
        rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr _)]
      rw [habs] at hl
      exact hl.symm
    have hpt : ∀ y : E,
        ‖r⁻¹ • y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪r⁻¹ • y, ξ⟫_ℝ) ^ 2) =
        ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (‖y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
            ENNReal.ofReal (4 * Real.sin (π * ⟪y, u⟫_ℝ) ^ 2)) := fun y ↦ by
      by_cases hy : y = 0
      · subst hy; simp
      have hinner : ⟪r⁻¹ • y, ξ⟫_ℝ = ⟪y, u⟫_ℝ := by
        simp [u, inner_smul_left, inner_smul_right]
      rw [hinner, ← mul_assoc]
      congr 1
      have hsmul : ‖r⁻¹ • y‖ₑ = ENNReal.ofReal r⁻¹ * ‖y‖ₑ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hr.le)]
      rw [hsmul, ENNReal.mul_rpow_of_ne_zero (by simp [hr]) (eNorm_ne_zero.mpr hy)]
      congr 1
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le, Real.rpow_neg hr.le,
        inv_inv]
    simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchange
    have hpow : ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
        ENNReal.ofReal (r ^ Module.finrank ℝ E) * ENNReal.ofReal (r ^ (2 * s)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast r (Module.finrank ℝ E),
        ← Real.rpow_add hr]
    rw [hpow, mul_assoc] at hchange
    have hne0 : ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ 0 := by
      simp [pow_pos hr]
    exact ((ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hchange).symm

/-- Positivity of `dirKernel` for any unit vector `e₀`. -/
private theorem dirKernel_pos {s : ℝ} {e₀ : E} (he₀ : ‖e₀‖ = 1) : 0 < dirKernel s e₀ := by
  rw [dirKernel, lintegral_pos_iff_support (by fun_prop)]
  have hsub : ball ((1 / 2 : ℝ) • e₀) (1 / 4) ⊆
      Function.support fun h : E ↦ ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ENNReal.ofReal (4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2) := by
    intro h hh
    rw [mem_ball, dist_eq_norm] at hh
    have hdiff : |⟪h, e₀⟫_ℝ - 1 / 2| < 1 / 4 := by
      have h1 : ⟪h, e₀⟫_ℝ - 1 / 2 = ⟪h - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀]; norm_num
      rw [h1]
      calc |⟪h - (1 / 2 : ℝ) • e₀, e₀⟫_ℝ|
          ≤ ‖h - (1 / 2 : ℝ) • e₀‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
        _ < 1 / 4 := by rw [he₀, mul_one]; exact hh
    have hbounds := abs_lt.mp hdiff
    have hsin : 0 < Real.sin (π * ⟪h, e₀⟫_ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hne0 : h ≠ 0 := by
      intro h0; subst h0; simp at hbounds; linarith
    have hene0 : ‖h‖ₑ ≠ 0 := eNorm_ne_zero.mpr hne0
    have hrpow_ne0 : ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) ≠ 0 := by
      simp [hene0]
    exact Function.mem_support.mpr (mul_ne_zero hrpow_ne0 (by positivity))
  exact (measure_ball_pos volume ((1 / 2 : ℝ) • e₀) (by norm_num)).trans_le (measure_mono hsub)

/-- Finiteness of `dirKernel` for `0 < s < 1` and any unit vector `e₀` (requires `Nontrivial E`). -/
private theorem dirKernel_ne_top [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) : dirKernel s e₀ ≠ ⊤ := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set g : E → ℝ := fun h ↦ ‖h‖ ^ (-(N + 2 * s)) * (4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((measurable_norm.pow_const _).mul
      (by fun_prop : Measurable fun h : E ↦ 4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2)).aestronglyMeasurable
  have hg_ball : IntegrableOn g (ball (0 : E) 1) volume := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow hd (C := 4 * π ^ 2)
      (α := N + 2 * s - 2) (by linarith) (.of_forall fun h ↦ ?_) hg_meas
    have hg_nn : 0 ≤ g h := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    by_cases h0 : h = 0
    · subst h0
      simp only [g, norm_zero, inner_zero_left, mul_zero, Real.sin_zero, zero_pow two_ne_zero]
      positivity
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      have hsin : Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2 ≤ (π * ‖h‖) ^ 2 := by
        have h1 : |Real.sin (π * ⟪h, e₀⟫_ℝ)| ≤ |π * ⟪h, e₀⟫_ℝ| := Real.abs_sin_le_abs
        have h2 : |π * ⟪h, e₀⟫_ℝ| ≤ π * ‖h‖ := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          have hcs := abs_real_inner_le_norm h e₀
          rw [he₀, mul_one] at hcs
          exact mul_le_mul_of_nonneg_left hcs Real.pi_pos.le
        have h3 : |Real.sin (π * ⟪h, e₀⟫_ℝ)| ≤ π * ‖h‖ := h1.trans h2
        rw [← sq_abs (Real.sin _)]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (π * ⟪h, e₀⟫_ℝ))]) h3
      calc ‖h‖ ^ (-(N + 2 * s)) * (4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2)
          ≤ ‖h‖ ^ (-(N + 2 * s)) * (4 * (π * ‖h‖) ^ 2) := by gcongr
        _ = 4 * π ^ 2 * (‖h‖ ^ (-(N + 2 * s)) * ‖h‖ ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = 4 * π ^ 2 * ‖h‖ ^ (-(N + 2 * s - 2)) := by
            rw [← Real.rpow_add hnp]; congr 2; ring
  have hg_compl : IntegrableOn g (ball (0 : E) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun h : E ↦ (4 * 2 ^ (N + 2 * s)) * (1 + ‖h‖) ^ (-(N + 2 * s)))
        (ball (0 : E) 1)ᶜ volume :=
      ((integrable_one_add_norm (μ := (volume : Measure E)) (r := N + 2 * s)
        (by linarith)).const_mul _).integrableOn
    refine hdom.mono' hg_meas.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    have hg_nn : 0 ≤ g h := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    have hge1 : 1 ≤ ‖h‖ := by simpa [mem_ball, dist_zero_right] using hh
    have hsin : Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hrpow : ‖h‖ ^ (-(N + 2 * s)) ≤ 2 ^ (N + 2 * s) * (1 + ‖h‖) ^ (-(N + 2 * s)) := by
      have h1 : (1 + ‖h‖) ^ (-(N + 2 * s)) ≥ (2 * ‖h‖) ^ (-(N + 2 * s)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
      rw [Real.mul_rpow zero_le_two (by linarith : 0 ≤ ‖h‖), Real.rpow_neg zero_le_two] at h1
      calc ‖h‖ ^ (-(N + 2 * s))
          = 2 ^ (N + 2 * s) * ((2 ^ (N + 2 * s))⁻¹ * ‖h‖ ^ (-(N + 2 * s))) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 2 ^ (N + 2 * s) * (1 + ‖h‖) ^ (-(N + 2 * s)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖h‖ ^ (-(N + 2 * s)) * (4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2)
        ≤ ‖h‖ ^ (-(N + 2 * s)) * (4 * 1) := by gcongr
      _ ≤ (2 ^ (N + 2 * s) * (1 + ‖h‖) ^ (-(N + 2 * s))) * 4 := by gcongr; norm_num
      _ = (4 * 2 ^ (N + 2 * s)) * (1 + ‖h‖) ^ (-(N + 2 * s)) := by ring
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    exact hg_ball.union hg_compl
  have hpt : ∀ h : E,
      ‖h‖ₑ ^ (-(N + 2 * s)) * ENNReal.ofReal (4 * Real.sin (π * ⟪h, e₀⟫_ℝ) ^ 2) =
        ENNReal.ofReal (g h) := fun h ↦ by
    by_cases h0 : h = 0
    · subst h0; simp [g]
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      dsimp only [g]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnp, ← ENNReal.ofReal_mul (by positivity)]
  rw [dirKernel]
  simp_rw [show (Module.finrank ℝ E : ℝ) = N from rfl, hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (.of_forall fun h ↦ by dsimp only [g]; positivity)]
  exact ENNReal.ofReal_ne_top

variable (E) in
/-- The Fourier--Gagliardo proportionality constant `C(E, s) ∈ (0, ∞)` (when `Nontrivial E` and
`0 < s < 1`) satisfying
`∫⁻ h, ‖h‖ₑ^{-(dim E + 2s)} ∫⁻ x, ‖v(x + h) - v(x)‖ₑ² = C(E, s) * ∫⁻ ξ, (2π‖ξ‖)^{2s} ‖𝓕 v(ξ)‖ₑ²`.
Defaults to `0` when `Subsingleton E`. -/
def gagliardoConst (s : ℝ) : ℝ≥0∞ :=
  by
    classical
    exact if h : ∃ e : E, ‖e‖ = 1 then
      ENNReal.ofReal ((2 * π) ^ (-(2 * s))) * dirKernel s h.choose
    else 0

/-- Evaluation of `gagliardoConst E s` using any unit vector `e : E`. -/
theorem gagliardoConst_eq {s : ℝ} {e : E} (he : ‖e‖ = 1) :
    gagliardoConst E s =
      ENNReal.ofReal ((2 * π) ^ (-(2 * s))) *
        ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪h, e⟫_ℝ) ^ 2) := by
  have hex : ∃ e₀ : E, ‖e₀‖ = 1 := ⟨e, he⟩
  classical
  simp only [gagliardoConst, hex, ↓reduceDIte]
  rw [dirKernel_eq_of_norm_eq_one hex.choose_spec he, dirKernel]

/-- For a nontrivial finite-dimensional inner product space `E`, `gagliardoConst E s > 0`. -/
theorem gagliardoConst_pos [Nontrivial E] (s : ℝ) : 0 < gagliardoConst E s := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  rw [gagliardoConst_eq he]
  exact ENNReal.mul_pos (by simp [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π)])
    (dirKernel_pos he).ne'

/-- For a nontrivial finite-dimensional inner product space `E` and `0 < s < 1`,
`gagliardoConst E s < ∞`. -/
theorem gagliardoConst_ne_top [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    gagliardoConst E s ≠ ⊤ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  rw [gagliardoConst_eq he]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dirKernel_ne_top hs₀ hs₁ he)

end GagliardoConstant

section GagliardoEquivalence

/-- The Gagliardo double `lintegral` seminorm squared for any `v ∈ L²(E; ℝ)` and `s : ℝ`:
`∫⁻ h, ‖h‖ₑ^{-(dim E + 2s)} ∫⁻ x, ‖v(x + h) - v(x)‖ₑ² dx dh`. -/
def gagliardoLIntegral (s : ℝ) (v : Lp ℝ 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) * ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2

/-- Definitional formula for `RealFracSobolev.gagliardoLIntegral`. -/
theorem gagliardoLIntegral_def (s : ℝ) (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s v =
      ∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
        ∫⁻ x : E, ‖v (x + h) - v x‖ₑ ^ 2 := by rfl

/-- **Fourier--Gagliardo equivalence on `L²(E; ℝ)`**: for a nontrivial finite-dimensional real
inner product space `E`, `0 < s < 1`, and any `v ∈ L²(E; ℝ)`,
`gagliardoLIntegral s v = gagliardoConst E s * ∫⁻ ξ, (2π‖ξ‖)^{2s} ‖𝓕 v(ξ)‖ₑ²`. -/
theorem gagliardoLIntegral_eq_mul_fourier [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (v : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s v =
      gagliardoConst E s *
        ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) *
          ‖(𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (E := E)
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by
    rw [ae_iff]; simp
  have hstep1 : gagliardoLIntegral s v =
      ∫⁻ h : E, ∫⁻ ξ : E,
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2) := by
    rw [gagliardoLIntegral_def]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
    dsimp only
    rw [lintegral_enorm_sub_sq_eq_fourier v h,
      ← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])]
  have hmeas : AEMeasurable
      (Function.uncurry fun h ξ : E ↦
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2))
      (volume.prod volume) := by
    have hm1 : AEMeasurable (fun p : E × E ↦ ‖p.1‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
    have hm2 : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (4 * Real.sin (π * ⟪p.1, p.2⟫_ℝ) ^ 2))
        (volume.prod volume) := (by fun_prop : Measurable _).aemeasurable
    have hm3 : AEMeasurable (fun p : E × E ↦ ‖F p.2‖ₑ ^ 2) (volume.prod volume) :=
      (((Lp.aestronglyMeasurable F).eNorm.pow_const 2).comp_snd)
    exact hm1.mul (hm2.mul hm3)
  rw [hstep1, lintegral_lintegral_swap hmeas]
  have hinner : ∀ ξ : E,
      (∫⁻ h : E, ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2)) =
        gagliardoConst E s * (ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) := fun ξ ↦ by
    have hmul : ∀ h : E,
        ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2) * ‖F ξ‖ₑ ^ 2) =
        (‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
          ENNReal.ofReal (4 * Real.sin (π * ⟪h, ξ⟫_ℝ) ^ 2)) * ‖F ξ‖ₑ ^ 2 := fun h ↦ by
      rw [mul_assoc]
    simp_rw [hmul, lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    change dirKernel s ξ * ‖F ξ‖ₑ ^ 2 = _
    rw [dirKernel_eq_mul hs₀ he₀ ξ, gagliardoConst_eq he₀, ← mul_assoc]
    change ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * dirKernel s e₀ * ‖F ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π) ^ (-(2 * s))) * dirKernel s e₀ *
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2
    congr 1
    rw [mul_right_comm (ENNReal.ofReal ((2 * π) ^ (-(2 * s)))),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (norm_nonneg ξ),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π), neg_add_cancel,
      Real.rpow_zero, one_mul]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (gagliardoConst_ne_top hs₀ hs₁)]

private theorem lintegral_fourier_eq_ofReal_fracSeminormSq {s : ℝ} (hs : 0 ≤ s)
    (u : RealFracSobolev E s) :
    (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖u.fourierLp ξ‖ₑ ^ 2) =
      ENNReal.ofReal (fracSeminormSq u) := by
  have hint : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [weightedFourier_ae hs u] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [fracSeminormSq_eq_integral hs,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Fourier--Gagliardo equivalence on `RealFracSobolev E s`**: for `[Nontrivial E]`,
`0 < s < 1`, and `u : RealFracSobolev E s`,
`gagliardoLIntegral s u.toLp = gagliardoConst E s * ENNReal.ofReal (fracSeminormSq u)`. -/
theorem gagliardoLIntegral_eq_mul_fracSeminormSq [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    gagliardoLIntegral s u.toLp = gagliardoConst E s * ENNReal.ofReal (fracSeminormSq u) := by
  rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ u.toLp, ← fourierLp_def,
    lintegral_fourier_eq_ofReal_fracSeminormSq hs₀.le u]

end GagliardoEquivalence

section AbsContraction

private def absLp (f : Lp ℝ 2 (volume : Measure E)) : Lp ℝ 2 (volume : Measure E) :=
  (Lp.memLp f).norm.toLp _

private theorem coeFn_absLp (f : Lp ℝ 2 (volume : Measure E)) :
    absLp f =ᵐ[volume] fun x : E ↦ |f x| := by
  unfold absLp
  simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm.coeFn_toLp

private theorem norm_absLp (f : Lp ℝ 2 (volume : Measure E)) : ‖absLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_absLp f] with x hx
  simp [hx]

private theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul] at h1

private theorem gagliardoLIntegral_absLp_le (s : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    gagliardoLIntegral s (absLp f) ≤ gagliardoLIntegral s f := by
  rw [gagliardoLIntegral_def, gagliardoLIntegral_def]
  refine lintegral_mono fun h ↦ ?_
  have hinner : (∫⁻ x : E, ‖absLp f (x + h) - absLp f x‖ₑ ^ 2) ≤
      ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2 := by
    refine lintegral_mono_ae ?_
    filter_upwards [coeFn_absLp f,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (coeFn_absLp f)] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    have habs := abs_abs_sub_abs_le_abs_sub (f (x + h)) (f x)
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using habs)
  gcongr

private theorem mem_sobolev_absLp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (absLp u.toLp))) := by
  rw [memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp (absLp u.toLp))
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) = 0 := by
      ext ξ
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow hs₀.ne']
    rw [hzero]
    exact MemLp.zero
  · have hle_gag := gagliardoLIntegral_absLp_le s u.toLp
    rw [gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ (absLp u.toLp),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hle_gag
    have hle_four :
        (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal (fracSeminormSq u) :=
      ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
        (gagliardoConst_ne_top hs₀ hs₁) hle_gag
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
    simp_rw [hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hle_four.trans_lt ENNReal.ofReal_lt_top).ne

/-- Pointwise absolute value `|u|` in `RealFracSobolev E s` for `0 < s < 1`. -/
def abs {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) : RealFracSobolev E s :=
  ⟨absLp u.toLp, mem_sobolev_absLp hs₀ hs₁ u⟩

/-- The `L²` representative of `abs hs₀ hs₁ u` agrees almost everywhere with `x ↦ |u.toLp x|`. -/
theorem abs_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    (abs hs₀ hs₁ u).toLp =ᵐ[volume] fun x : E ↦ |u.toLp x| :=
  coeFn_absLp u.toLp

/-- `abs hs₀ hs₁ u` is nonnegative almost everywhere. -/
theorem abs_nonneg_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ∀ᵐ x ∂volume, 0 ≤ abs hs₀ hs₁ u x :=
  (abs_toLp_ae hs₀ hs₁ u).mono fun _ hx ↦ hx ▸ abs_nonneg _

/-- `‖(abs hs₀ hs₁ u).toLp‖ = ‖u.toLp‖`. -/
@[simp]
theorem norm_toLp_abs {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ‖(abs hs₀ hs₁ u).toLp‖ = ‖u.toLp‖ :=
  norm_absLp u.toLp

/-- **Fractional Dirichlet contraction under absolute value**: for `0 < s < 1` and
`u : RealFracSobolev E s`, `fracSeminormSq (abs hs₀ hs₁ u) ≤ fracSeminormSq u`. -/
theorem fracSeminormSq_abs_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    fracSeminormSq (abs hs₀ hs₁ u) ≤ fracSeminormSq u := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : ∀ w : RealFracSobolev E s, fracSeminormSq w = 0 := fun w ↦ by
      rw [fracSeminormSq_eq_integral hs₀.le]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    rw [hzero, hzero]
  · have hle_gag : gagliardoLIntegral s (abs hs₀ hs₁ u).toLp ≤ gagliardoLIntegral s u.toLp :=
      gagliardoLIntegral_absLp_le s u.toLp
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (abs hs₀ hs₁ u),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ u] at hle_gag
    have hof := ennreal_le_of_mul_le_mul_left (gagliardoConst_pos (E := E) s).ne'
      (gagliardoConst_ne_top hs₀ hs₁) hle_gag
    exact (ENNReal.ofReal_le_ofReal_iff (fracSeminormSq_nonneg u)).mp hof

/-- **Full `H^s` norm contraction under absolute value**: `‖abs hs₀ hs₁ u‖ ≤ ‖u‖`
for `0 < s < 1`. -/
theorem norm_abs_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    ‖abs hs₀ hs₁ u‖ ≤ ‖u‖ := by
  have hsq : ‖abs hs₀ hs₁ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, norm_toLp_abs]
    linarith [fracSeminormSq_abs_le hs₀ hs₁ u]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

end AbsContraction

end TauCeti.RealFracSobolev
