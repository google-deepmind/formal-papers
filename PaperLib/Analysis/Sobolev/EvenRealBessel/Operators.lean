module

public import PaperLib.Analysis.Sobolev.EvenRealBessel.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Operators on Even Real Bessel-Potential Spaces `H_e^s(ℝ)`

This module develops the linear operator calculus on the even real Bessel-potential spaces
`H_e^s(ℝ)` (`BesselPotentialSpace.EvenRealBesselSpace`):

* spatial dilation isomorphisms `S_ε : H_e^s(ℝ) ≃L[ℝ] H_e^s(ℝ)` for `ε ≠ 0` with inverse
  `S_{ε⁻¹}`;
* bounded even real Fourier multipliers `m(D) : H_e^s(ℝ) →L[ℝ] H_e^{s - r}(ℝ)` and their
  physical-frequency counterparts `φ(2π ξ)`;
* the physical Bessel potential isomorphisms `J_{\mathrm{phys}}^r = (1 - ∂_x^2)^{r/2}` with
  norm bounds `(2π)^{\max(r, 0)}` and the classical `C^2` identity
  `(J_{\mathrm{phys}}^2 u)_c = u_c - u_c''` for `s > 5 / 2`;
* multiplication by even real Schwartz functions and its localized Rellich compactness
  `H_e^s(ℝ) →L[ℝ] H_e^r(ℝ)` for `r < s`.

## Main declarations

* `BesselPotentialSpace.evenRealDilation`, `BesselPotentialSpace.evenRealDilation_schwartz`,
  `BesselPotentialSpace.evenRealToC0_evenRealDilation`: spatial dilation group on `H_e^s(ℝ)`.
* `BesselPotentialSpace.evenRealMultiplier`, `BesselPotentialSpace.norm_evenRealMultiplier_le`,
  `BesselPotentialSpace.evenRealMultiplier_comp`: even real Fourier multipliers.
* `BesselPotentialSpace.physBesselSymbol`, `BesselPotentialSpace.evenRealPhysMultiplier`,
  `BesselPotentialSpace.physBesselEquiv`, `BesselPotentialSpace.physBesselEquiv_two_schwartz`,
  `BesselPotentialSpace.physBesselEquiv_two_toDistr`,
  `BesselPotentialSpace.evenRealToC0_physBesselEquiv_two`: physical Bessel potential isomorphisms
  and `C^2` differential characterization for `s > 5 / 2`.
* `BesselPotentialSpace.evenRealSchwartzMul`,
  `BesselPotentialSpace.isCompactOperator_evenRealInclusion_comp_evenRealSchwartzMul`:
  even real Schwartz multiplication and localized Rellich compactness.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexConjugate Real ZeroAtInfty
open scoped LineDeriv ContDiff

namespace BesselPotentialSpace

private theorem qmp_neg' : QuasiMeasurePreserving (fun ξ : ℝ ↦ -ξ) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving

private theorem qmp_smul {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ c • ξ) volume volume :=
  QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c).aemeasurable
    (Measure.map_addHaar_smul (volume : Measure ℝ) hc).le

private theorem memLp_ofReal_top {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    MemLp (fun ξ : ℝ ↦ (a ξ : ℂ)) ∞ volume :=
  Complex.ofRealCLM.comp_memLp' ha

private def l2MulReal {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator ((memLp_ofReal_top ha).toLp _)

private theorem coeFn_l2MulReal {a : ℝ → ℝ} (ha : MemLp a ∞ volume)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2MulReal ha f =ᵐ[volume] fun ξ ↦ (a ξ : ℂ) * f ξ := by
  filter_upwards [Lp.multiplicationOperator_ae ((memLp_ofReal_top ha).toLp _) f,
    (memLp_ofReal_top ha).coeFn_toLp] with ξ h1 h2
  rw [l2MulReal, h1, h2, smul_eq_mul]

private theorem norm_l2MulReal_le {a : ℝ → ℝ} (ha : MemLp a ∞ volume) :
    ‖l2MulReal ha‖ ≤ (eLpNorm a ∞ volume).toReal := by
  refine (Lp.norm_multiplicationOperator_le _).trans ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_ofReal_top ha).coeFn_toLp]
  refine ENNReal.toReal_mono ha.eLpNorm_ne_top ?_
  have hnorm : ∀ᵐ ξ ∂volume, ‖(a ξ : ℂ)‖ = ‖a ξ‖ := .of_forall fun ξ ↦ by simp
  exact (eLpNorm_congr_norm_ae (memLp_ofReal_top ha).aestronglyMeasurable
    ha.aestronglyMeasurable hnorm).le

/-! ### Spatial dilation `S_ε` on `H_e^s(ℝ)` -/

private theorem dilation_weight_bounds {ε : ℝ} (hε : ε ≠ 0) (ξ : ℝ) :
    (min 1 |ε|) ^ 2 ≤ (1 + ξ ^ 2) / (1 + (ξ / ε) ^ 2) ∧
      (1 + ξ ^ 2) / (1 + (ξ / ε) ^ 2) ≤ (max 1 |ε|) ^ 2 := by
  have hden : 0 < 1 + (ξ / ε) ^ 2 := by positivity
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  rw [le_div_iff₀ hden, div_le_iff₀ hden]
  constructor
  · rcases le_total 1 |ε| with h | h
    · rw [min_eq_left h, one_pow, one_mul]
      have hge : 1 ≤ ε ^ 2 := by nlinarith [sq_abs ε]
      have hle : (ξ / ε) ^ 2 ≤ ξ ^ 2 := by rw [div_pow, div_le_iff₀ hε2]; nlinarith [sq_nonneg ξ]
      linarith
    · rw [min_eq_right h, sq_abs]
      have hle : ε ^ 2 ≤ 1 := by nlinarith [sq_abs ε, abs_nonneg ε]
      have hmul : ε ^ 2 * (1 + (ξ / ε) ^ 2) = ε ^ 2 + ξ ^ 2 := by field_simp
      linarith
  · rcases le_total 1 |ε| with h | h
    · rw [max_eq_right h, sq_abs]
      have hge : 1 ≤ ε ^ 2 := by nlinarith [sq_abs ε]
      have hmul : ε ^ 2 * (1 + (ξ / ε) ^ 2) = ε ^ 2 + ξ ^ 2 := by field_simp
      linarith
    · rw [max_eq_left h, one_pow, one_mul]
      have hle : ε ^ 2 ≤ 1 := by nlinarith [sq_abs ε, abs_nonneg ε]
      have hge : ξ ^ 2 ≤ (ξ / ε) ^ 2 := by rw [div_pow, le_div_iff₀ hε2]; nlinarith [sq_nonneg ξ]
      linarith

private theorem dilation_weight_memLp (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    MemLp (fun ξ : ℝ ↦ |ε|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ξ / ε) ^ 2) ^ (s / 2)))
      ∞ volume := by
  have hpos1 (ξ : ℝ) : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hpos2 (ξ : ℝ) : (0 : ℝ) < 1 + (ξ / ε) ^ 2 := by positivity
  have hcont : Continuous (fun ξ : ℝ ↦
      |ε|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ξ / ε) ^ 2) ^ (s / 2))) :=
    continuous_const.mul
      (((continuous_const.add (continuous_id.pow 2)).rpow_const fun ξ ↦ Or.inl (hpos1 ξ).ne').div
        ((continuous_const.add ((continuous_id.div_const ε).pow 2)).rpow_const fun ξ ↦
          Or.inl (hpos2 ξ).ne') fun ξ ↦ (Real.rpow_pos_of_pos (hpos2 ξ) _).ne')
  refine memLp_top_of_bound hcont.aestronglyMeasurable
    (|ε|⁻¹ * max ((min 1 |ε|) ^ s) ((max 1 |ε|) ^ s)) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    ← Real.div_rpow (by positivity) (by positivity) (s / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨hlo, hhi⟩ := dilation_weight_bounds hε ξ
  have hrpow_sq (a : ℝ) (ha : 0 < a) : (a ^ 2) ^ (s / 2) = a ^ s := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
  rcases le_total 0 s with hs | hs
  · exact ((Real.rpow_le_rpow (by positivity) hhi (by linarith)).trans_eq
      (hrpow_sq _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).trans (le_max_right _ _)
  · exact ((Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)).trans_eq
      (hrpow_sq _ (lt_min zero_lt_one (abs_pos.mpr hε)))).trans (le_max_left _ _)

private theorem map_volume_inv_smul {ε : ℝ} (hε : ε ≠ 0) :
    (volume : Measure ℝ).map (fun ξ : ℝ ↦ ε⁻¹ • ξ) ≤ ENNReal.ofReal |ε| • (volume : Measure ℝ) := by
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hε)
  simp only [Module.finrank_self, pow_one, inv_inv] at h; exact h.le

private def l2Dilation (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (l2MulReal (dilation_weight_memLp s hε)).comp
    (Lp.compOfMapLeSmul ℂ (measurable_const_smul ε⁻¹).aemeasurable ENNReal.ofReal_ne_top
      (map_volume_inv_smul hε))

private theorem coeFn_l2Dilation (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2Dilation s hε f =ᵐ[volume]
      fun ξ : ℝ ↦ (((|ε|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ξ / ε) ^ 2) ^ (s / 2)) : ℝ) : ℂ)) *
        f (ξ / ε) := by
  set g := Lp.compOfMapLeSmul ℂ (measurable_const_smul ε⁻¹).aemeasurable ENNReal.ofReal_ne_top
    (map_volume_inv_smul hε) f
  filter_upwards [coeFn_l2MulReal (dilation_weight_memLp s hε) g,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul ε⁻¹).aemeasurable ENNReal.ofReal_ne_top
      (map_volume_inv_smul hε) f] with ξ h1 h2
  change l2MulReal (dilation_weight_memLp s hε) g ξ = _
  rw [h1, h2]; simp [Function.comp_apply, div_eq_inv_mul]

private theorem l2Dilation_comp (s : ℝ) {ε₁ ε₂ : ℝ} (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2Dilation s h₁ (l2Dilation s h₂ f) = l2Dilation s (mul_ne_zero h₁ h₂) f := Lp.ext <| by
  filter_upwards [coeFn_l2Dilation s h₁ (l2Dilation s h₂ f),
    (qmp_smul (inv_ne_zero h₁)).ae_eq_comp (coeFn_l2Dilation s h₂ f),
    coeFn_l2Dilation s (mul_ne_zero h₁ h₂) f] with ξ h1 h2 h3
  simp only [Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul] at h2
  rw [h1, h2, h3, ← mul_assoc]
  have hdiv : ξ / ε₁ / ε₂ = ξ / (ε₁ * ε₂) := div_div ξ ε₁ ε₂
  rw [hdiv]
  congr 1
  have hne : (1 + (ξ / ε₁) ^ 2) ^ (s / 2) ≠ 0 := by positivity
  rw [← Complex.ofReal_mul]; congr 1
  rw [abs_mul, mul_inv]; field_simp [hne]

private theorem l2Dilation_one (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2Dilation s one_ne_zero f = f := Lp.ext <| by
  filter_upwards [coeFn_l2Dilation s one_ne_zero f] with ξ hξ
  have hne : (1 + ξ ^ 2) ^ (s / 2) ≠ 0 := by positivity
  rw [hξ, abs_one, inv_one, one_mul, div_one, div_self hne, Complex.ofReal_one, one_mul]

private theorem l2Dilation_congr {s ε₁ ε₂ : ℝ} (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (heq : ε₁ = ε₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : l2Dilation s h₁ f = l2Dilation s h₂ f := by
  subst heq; rfl

private def evenRealDilationCLM (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearMap.codRestrict
    ((((weightedFourierEquiv s).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).comp ((l2Dilation s hε).restrictScalars ℝ)).comp
        (((weightedFourierEquiv s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
          ℝ).comp (evenRealSubmodule s).subtypeL))
    (evenRealSubmodule s) fun u ↦ by
      rw [mem_evenRealSubmodule_iff]
      have hF' : 𝓕 (((weightedFourierEquiv s).symm (l2Dilation s hε
          (𝓕 (u : H^{s}(ℝ)).toLp))).toLp) = l2Dilation s hε (𝓕 (u : H^{s}(ℝ)).toLp) := by
        rw [← weightedFourierEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
      have hae : ((𝓕 (((weightedFourierEquiv s).symm (l2Dilation s hε
          (𝓕 (u : H^{s}(ℝ)).toLp))).toLp) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ (((|ε|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ξ / ε) ^ 2) ^ (s / 2)) : ℝ) : ℂ)) *
            𝓕 (u : H^{s}(ℝ)).toLp (ξ / ε) :=
        (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hF') ▸
          coeFn_l2Dilation s hε (𝓕 (u : H^{s}(ℝ)).toLp)
      have hu' := mem_evenRealSubmodule_iff.mp u.property
      have hqmp := qmp_smul (inv_ne_zero hε)
      change (∀ᵐ ξ ∂volume, (𝓕 (((weightedFourierEquiv s).symm (l2Dilation s hε
          (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) ξ).im = 0) ∧
        (∀ᵐ ξ ∂volume, 𝓕 (((weightedFourierEquiv s).symm (l2Dilation s hε
          (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) (-ξ) =
          𝓕 (((weightedFourierEquiv s).symm (l2Dilation s hε
            (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) ξ)
      rw [weightedFourierEquiv_apply]
      refine ⟨?_, ?_⟩
      · filter_upwards [hae, hqmp.ae hu'.1] with ξ h1 h2
        simp only [smul_eq_mul, ← div_eq_inv_mul] at h2; simp [h1, Complex.mul_im, h2]
      · filter_upwards [hae, qmp_neg'.ae_eq_comp hae, hqmp.ae hu'.2] with ξ h1 h2 h3
        simp only [Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul, neg_sq, neg_div] at h2 h3
        rw [h1, h2, h3]
        congr 1; push_cast; ring

/-- **Spatial dilation isomorphism `S_ε : H_e^s(ℝ) ≃L[ℝ] H_e^s(ℝ)`** for `ε ≠ 0`, extending
`(S_ε φ)(x) = φ(ε x)` on even real Schwartz functions, with inverse `S_{ε⁻¹}`. -/
def evenRealDilation (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    EvenRealBesselSpace s ≃L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (evenRealDilationCLM s hε) (evenRealDilationCLM s (inv_ne_zero hε))
    (ContinuousLinearMap.ext fun u ↦ by
      apply Subtype.ext; apply (weightedFourierEquiv s).injective
      change weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s hε
        (weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s (inv_ne_zero hε)
          (weightedFourierEquiv s u.val)))))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        l2Dilation_comp, l2Dilation_congr _ one_ne_zero (mul_inv_cancel₀ hε), l2Dilation_one]
      rfl)
    (ContinuousLinearMap.ext fun u ↦ by
      apply Subtype.ext; apply (weightedFourierEquiv s).injective
      change weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s (inv_ne_zero hε)
        (weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s hε
          (weightedFourierEquiv s u.val)))))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        l2Dilation_comp, l2Dilation_congr _ one_ne_zero (inv_mul_cancel₀ hε), l2Dilation_one]
      rfl)

theorem weightedFourierEquiv_evenRealDilation (s : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s) :
    𝓕 ((evenRealDilation s hε u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((|ε|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ξ / ε) ^ 2) ^ (s / 2)) : ℝ) : ℂ)) *
        𝓕 (u : H^{s}(ℝ)).toLp (ξ / ε) := by
  have h : 𝓕 ((evenRealDilation s hε u : H^{s}(ℝ)).toLp) =
      l2Dilation s hε (𝓕 (u : H^{s}(ℝ)).toLp) := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact (weightedFourierEquiv s).apply_symm_apply _
  rw [h]; exact coeFn_l2Dilation s hε (𝓕 (u : H^{s}(ℝ)).toLp)

@[simp]
theorem evenRealDilation_symm (s : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (evenRealDilation s hε).symm = evenRealDilation s (inv_ne_zero hε) := by ext u; rfl

@[simp]
theorem evenRealDilation_one (s : ℝ) (u : EvenRealBesselSpace s) :
    evenRealDilation s one_ne_zero u = u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective
  have h : weightedFourierEquiv s (evenRealDilation s one_ne_zero u : H^{s}(ℝ)) =
      l2Dilation s one_ne_zero (weightedFourierEquiv s u.val) :=
    (weightedFourierEquiv s).apply_symm_apply _
  rw [h, l2Dilation_one]

theorem evenRealDilation_mul (s : ℝ) {ε₁ ε₂ : ℝ} (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0)
    (u : EvenRealBesselSpace s) :
    evenRealDilation s h₁ (evenRealDilation s h₂ u) =
      evenRealDilation s (mul_ne_zero h₁ h₂) u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective
  have hL : weightedFourierEquiv s (evenRealDilation s h₁ (evenRealDilation s h₂ u) : H^{s}(ℝ)) =
      l2Dilation s h₁ (l2Dilation s h₂ (weightedFourierEquiv s u.val)) := by
    change weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s h₁
      (weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2Dilation s h₂
        (weightedFourierEquiv s u.val)))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hR : weightedFourierEquiv s (evenRealDilation s (mul_ne_zero h₁ h₂) u : H^{s}(ℝ)) =
      l2Dilation s (mul_ne_zero h₁ h₂) (weightedFourierEquiv s u.val) :=
    (weightedFourierEquiv s).apply_symm_apply _
  rw [hL, hR, l2Dilation_comp]

/-- On an even real Schwartz function `φ`, `evenRealDilation s hε` acts by `(S_ε φ)(x) = φ(ε x)`. -/
theorem evenRealDilation_schwartz (s : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : evenRealSchwartzSubmodule) :
    evenRealDilation s hε (evenRealSchwartzToSpace s φ) =
      evenRealSchwartzToSpace s
        ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε) : ℝ ≃L[ℝ] ℝ) (φ : 𝓢(ℝ, ℂ)),
          mem_evenRealSchwartzSubmodule_iff.mpr
            ⟨fun x ↦ by simpa using (mem_evenRealSchwartzSubmodule_iff.mp φ.property).1 (ε * x),
              fun x ↦ by
                simpa [mul_neg] using
                  (mem_evenRealSchwartzSubmodule_iff.mp φ.property).2 (ε * x)⟩⟩ := by
  set ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε) : ℝ ≃L[ℝ] ℝ) (φ : 𝓢(ℝ, ℂ))
  have hFψ (ξ : ℝ) : 𝓕 ψ ξ = (|ε|⁻¹ : ℝ) • 𝓕 (φ : 𝓢(ℝ, ℂ)) (ξ / ε) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hfun : (ψ : ℝ → ℂ) = fun x ↦ (φ : 𝓢(ℝ, ℂ)) (ε • x) := rfl
    rw [hfun]
    simpa [Module.finrank_self, div_eq_inv_mul] using
      TauCeti.fourier_comp_smul (E := ℝ) (F := ℂ) ((φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ε ξ
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_evenRealDilation s hε (evenRealSchwartzToSpace s φ),
    (qmp_smul (inv_ne_zero hε)).ae_eq_comp
      (weightedFourierEquiv_toBesselPotentialSpaceCLM s (φ : 𝓢(ℝ, ℂ))),
    weightedFourierEquiv_toBesselPotentialSpaceCLM s ψ] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply, coe_evenRealSchwartzToSpace, Function.comp_apply,
    smul_eq_mul, ← div_eq_inv_mul] at h1 h2 h3 ⊢
  rw [h1, h2, h3, hFψ ξ, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  congr 1; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hne : (1 + (ξ / ε) ^ 2) ^ (s / 2) ≠ 0 := by positivity
  field_simp [hne]

theorem evenRealInclusion_evenRealDilation {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s₂) :
    evenRealInclusion h (evenRealDilation s₂ hε u) =
      evenRealDilation s₁ hε (evenRealInclusion h u) := by
  let T₁ := (evenRealInclusion h).comp (evenRealDilation s₂ hε).toContinuousLinearMap
  let T₂ := (evenRealDilation s₁ hε).toContinuousLinearMap.comp (evenRealInclusion h)
  refine congrArg (fun L : EvenRealBesselSpace s₂ →L[ℝ] EvenRealBesselSpace s₁ ↦ L u)
    (evenReal_continuousLinearMap_ext (T := T₁) (T' := T₂) fun φ ↦ ?_)
  change evenRealInclusion h (evenRealDilation s₂ hε (evenRealSchwartzToSpace s₂ φ)) =
    evenRealDilation s₁ hε (evenRealInclusion h (evenRealSchwartzToSpace s₂ φ))
  have hinc (ψ : evenRealSchwartzSubmodule) :
      evenRealInclusion h (evenRealSchwartzToSpace s₂ ψ) = evenRealSchwartzToSpace s₁ ψ := by
    apply Subtype.ext
    rw [coe_evenRealInclusion, coe_evenRealSchwartzToSpace, coe_evenRealSchwartzToSpace]
    exact inclusion_toBesselPotentialSpaceCLM h _
  rw [evenRealDilation_schwartz, hinc, hinc, evenRealDilation_schwartz]

private def c0EvalCLM (y : ℝ) : C₀(ℝ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun f := f y, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
    fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF y

theorem evenRealToC0_evenRealDilation {s : ℝ} (hs : 1 / 2 < s) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s) (x : ℝ) :
    evenRealToC0 hs (evenRealDilation s hε u) x = evenRealToC0 hs u (ε * x) := by
  let T₁ := (c0EvalCLM x).comp
    ((evenRealToC0 hs).comp (evenRealDilation s hε).toContinuousLinearMap)
  let T₂ := (c0EvalCLM (ε * x)).comp (evenRealToC0 hs)
  refine congrArg (fun L : EvenRealBesselSpace s →L[ℝ] ℝ ↦ L u)
    (evenReal_continuousLinearMap_ext (T := T₁) (T' := T₂) fun φ ↦ ?_)
  change evenRealToC0 hs (evenRealDilation s hε (evenRealSchwartzToSpace s φ)) x =
    evenRealToC0 hs (evenRealSchwartzToSpace s φ) (ε * x)
  rw [evenRealDilation_schwartz, evenRealToC0_schwartz, evenRealToC0_schwartz]; simp

/-! ### Even real Fourier multipliers -/

/-- Helper verifying `MemLp ((1 + ξ^2)^(-r/2) * m ξ) ∞ volume` from `|m ξ| ≤ C (1 + ξ^2)^(r/2)`. -/
theorem memLp_top_besselWeight_mul (r : ℝ) {m : ℝ → ℝ}
    (hm_meas : AEStronglyMeasurable m volume) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂volume, |m ξ| ≤ C * (1 + ξ ^ 2) ^ (r / 2)) :
    MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume := by
  have hw_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2)) volume :=
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ξ ^ 2).ne').aestronglyMeasurable
  refine memLp_top_of_bound (hw_meas.mul hm_meas) C (hm_bound.mono fun ξ hξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ξ ^ 2) ^ (-r / 2))]
  calc (1 + ξ ^ 2) ^ (-r / 2) * |m ξ|
      ≤ (1 + ξ ^ 2) ^ (-r / 2) * (C * (1 + ξ ^ 2) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left hξ (by positivity)
    _ = C * ((1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (r / 2)) := by ring
    _ = C := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
          show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- **Even real Fourier multiplier** `m(D) : H_e^s(ℝ) →L[ℝ] H_e^{s - r}(ℝ)` with symbol `m`. -/
def evenRealMultiplier (s r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (hm_even : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - r) :=
  let Fsr := (weightedFourierEquiv (s - r)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Fs := (weightedFourierEquiv s).toContinuousLinearEquiv.toContinuousLinearMap
  ContinuousLinearMap.codRestrict
    (((Fsr.restrictScalars ℝ).comp ((l2MulReal hm).restrictScalars ℝ)).comp
      ((Fs.restrictScalars ℝ).comp (evenRealSubmodule s).subtypeL))
    (evenRealSubmodule (s - r)) fun u ↦ by
      rw [mem_evenRealSubmodule_iff]
      have hF : 𝓕 (((weightedFourierEquiv (s - r)).symm (l2MulReal hm
          (𝓕 (u : H^{s}(ℝ)).toLp))).toLp) = l2MulReal hm (𝓕 (u : H^{s}(ℝ)).toLp) := by
        rw [← weightedFourierEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
      have hae : ((𝓕 (((weightedFourierEquiv (s - r)).symm (l2MulReal hm
          (𝓕 (u : H^{s}(ℝ)).toLp))).toLp) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * m ξ : ℝ) : ℂ) *
            𝓕 (u : H^{s}(ℝ)).toLp ξ :=
        (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hF) ▸
          coeFn_l2MulReal hm (𝓕 (u : H^{s}(ℝ)).toLp)
      have hu' := mem_evenRealSubmodule_iff.mp u.property
      change (∀ᵐ ξ ∂volume, (𝓕 (((weightedFourierEquiv (s - r)).symm (l2MulReal hm
          (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) ξ).im = 0) ∧
        (∀ᵐ ξ ∂volume, 𝓕 (((weightedFourierEquiv (s - r)).symm (l2MulReal hm
          (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) (-ξ) =
          𝓕 (((weightedFourierEquiv (s - r)).symm (l2MulReal hm
            (weightedFourierEquiv s (u : H^{s}(ℝ))))).toLp) ξ)
      rw [weightedFourierEquiv_apply]
      refine ⟨?_, ?_⟩
      · filter_upwards [hae, hu'.1] with ξ h1 h2; simp [h1, Complex.mul_im, h2]
      · filter_upwards [hae, qmp_neg'.ae_eq_comp hae, hm_even, hu'.2] with ξ h1 h2 h3 h4
        simp only [Function.comp_apply, neg_sq] at h2; simp [h1, h2, h3, h4]

theorem weightedFourierEquiv_evenRealMultiplier (s r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (hm_even : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) (u : EvenRealBesselSpace s) :
    𝓕 ((evenRealMultiplier s r hm hm_even u : H^{s - r}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * m ξ : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
  have h : 𝓕 ((evenRealMultiplier s r hm hm_even u : H^{s - r}(ℝ)).toLp) =
      l2MulReal hm (𝓕 (u : H^{s}(ℝ)).toLp) := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact (weightedFourierEquiv (s - r)).apply_symm_apply _
  rw [h]; exact coeFn_l2MulReal hm (𝓕 (u : H^{s}(ℝ)).toLp)

/-- Sharp operator norm bound `‖m(D)‖ ≤ ‖⟨·⟩^{-r} m‖_{L^∞}`. -/
theorem norm_evenRealMultiplier_le (s r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (hm_even : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) :
    ‖evenRealMultiplier s r hm hm_even‖ ≤
      (eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun u ↦ ?_
  have h : ‖evenRealMultiplier s r hm hm_even u‖ =
      ‖l2MulReal hm (weightedFourierEquiv s (u : H^{s}(ℝ)))‖ := by
    rw [← Submodule.norm_coe, ← (weightedFourierEquiv (s - r)).norm_map]
    exact congrArg norm ((weightedFourierEquiv (s - r)).apply_symm_apply _)
  rw [h]
  calc ‖l2MulReal hm (weightedFourierEquiv s (u : H^{s}(ℝ)))‖
      ≤ ‖l2MulReal hm‖ * ‖weightedFourierEquiv s (u : H^{s}(ℝ))‖ := (l2MulReal hm).le_opNorm _
    _ ≤ (eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume).toReal * ‖u‖ := by
        rw [(weightedFourierEquiv s).norm_map, Submodule.norm_coe]
        exact mul_le_mul_of_nonneg_right (norm_l2MulReal_le hm) (norm_nonneg u)

/-- Operator norm bound `‖m(D)‖ ≤ C` from `|m ξ| ≤ C (1 + ξ^2)^(r/2)`. -/
theorem norm_evenRealMultiplier_le_of_bound (s r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (hm_even : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂volume, |m ξ| ≤ C * (1 + ξ ^ 2) ^ (r / 2)) :
    ‖evenRealMultiplier s r hm hm_even‖ ≤ C := by
  refine (norm_evenRealMultiplier_le s r hm hm_even).trans ?_
  have hle : eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (hm_bound.mono fun ξ hξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ξ ^ 2) ^ (-r / 2))]
    calc (1 + ξ ^ 2) ^ (-r / 2) * |m ξ|
        ≤ (1 + ξ ^ 2) ^ (-r / 2) * (C * (1 + ξ ^ 2) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = C * ((1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (r / 2)) := by ring
      _ = C := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
            show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

theorem evenRealMultiplier_congr (s r : ℝ) {m₁ m₂ : ℝ → ℝ}
    (hm₁ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m₁ ξ) ∞ volume)
    (he₁ : ∀ᵐ ξ ∂volume, m₁ (-ξ) = m₁ ξ)
    (hm₂ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m₂ ξ) ∞ volume)
    (he₂ : ∀ᵐ ξ ∂volume, m₂ (-ξ) = m₂ ξ) (h : m₁ =ᵐ[volume] m₂) :
    evenRealMultiplier s r hm₁ he₁ = evenRealMultiplier s r hm₂ he₂ := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_evenRealMultiplier s r hm₁ he₁ u,
    weightedFourierEquiv_evenRealMultiplier s r hm₂ he₂ u, h] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢; rw [h1, h2, h3]

theorem evenRealMultiplier_add (s r : ℝ) {m₁ m₂ : ℝ → ℝ}
    (hm₁ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m₁ ξ) ∞ volume)
    (he₁ : ∀ᵐ ξ ∂volume, m₁ (-ξ) = m₁ ξ)
    (hm₂ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m₂ ξ) ∞ volume)
    (he₂ : ∀ᵐ ξ ∂volume, m₂ (-ξ) = m₂ ξ)
    (hm₁₂ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * (m₁ ξ + m₂ ξ)) ∞ volume)
    (he₁₂ : ∀ᵐ ξ ∂volume, m₁ (-ξ) + m₂ (-ξ) = m₁ ξ + m₂ ξ) :
    evenRealMultiplier s r hm₁₂ he₁₂ =
      evenRealMultiplier s r hm₁ he₁ + evenRealMultiplier s r hm₂ he₂ := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  have hadd := Lp.coeFn_add (𝓕 (evenRealMultiplier s r hm₁ he₁ u : H^{s - r}(ℝ)).toLp)
    (𝓕 (evenRealMultiplier s r hm₂ he₂ u : H^{s - r}(ℝ)).toLp)
  filter_upwards [weightedFourierEquiv_evenRealMultiplier s r hm₁₂ he₁₂ u,
    weightedFourierEquiv_evenRealMultiplier s r hm₁ he₁ u,
    weightedFourierEquiv_evenRealMultiplier s r hm₂ he₂ u, hadd] with ξ h1 h2 h3 ha
  simp only [add_apply, Submodule.coe_add, weightedFourierEquiv_apply, map_add] at h1 h2 h3 ⊢
  rw [h1, ha, Pi.add_apply, h2, h3]; push_cast; ring

theorem evenRealMultiplier_smul (s r : ℝ) (c : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (he : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ)
    (hcm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * (c * m ξ)) ∞ volume)
    (hce : ∀ᵐ ξ ∂volume, c * m (-ξ) = c * m ξ) :
    evenRealMultiplier s r hcm hce = c • evenRealMultiplier s r hm he := by
  ext1 u; apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  have hsmul := Lp.coeFn_smul (c : ℂ) (𝓕 (evenRealMultiplier s r hm he u : H^{s - r}(ℝ)).toLp)
  have hcoe : (c • evenRealMultiplier s r hm he u : EvenRealBesselSpace (s - r)).val.toLp =
      (c : ℂ) • (evenRealMultiplier s r hm he u : H^{s - r}(ℝ)).toLp := rfl
  filter_upwards [weightedFourierEquiv_evenRealMultiplier s r hcm hce u,
    weightedFourierEquiv_evenRealMultiplier s r hm he u, hsmul] with ξ h1 h2 hs
  simp only [smul_apply, weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, hcoe, FourierTransform.fourier_smul, hs, Pi.smul_apply, h2, smul_eq_mul]; push_cast; ring

/-- Composition of two even real Fourier multipliers multiplies their symbols. -/
theorem evenRealMultiplier_comp (s r₁ r₂ : ℝ) {m₁ m₂ : ℝ → ℝ}
    (hm₁ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r₁ / 2) * m₁ ξ) ∞ volume)
    (he₁ : ∀ᵐ ξ ∂volume, m₁ (-ξ) = m₁ ξ)
    (hm₂ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r₂ / 2) * m₂ ξ) ∞ volume)
    (he₂ : ∀ᵐ ξ ∂volume, m₂ (-ξ) = m₂ ξ)
    (hm₁₂ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-(r₁ + r₂) / 2) * (m₂ ξ * m₁ ξ)) ∞ volume)
    (he₁₂ : ∀ᵐ ξ ∂volume, m₂ (-ξ) * m₁ (-ξ) = m₂ ξ * m₁ ξ) (u : EvenRealBesselSpace s) :
    evenRealCopy (by ring : (s - r₁) - r₂ = s - (r₁ + r₂))
        (evenRealMultiplier (s - r₁) r₂ hm₂ he₂ (evenRealMultiplier s r₁ hm₁ he₁ u)) =
      evenRealMultiplier s (r₁ + r₂) hm₁₂ he₁₂ u := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - (r₁ + r₂))).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_evenRealMultiplier (s - r₁) r₂ hm₂ he₂
      (evenRealMultiplier s r₁ hm₁ he₁ u),
    weightedFourierEquiv_evenRealMultiplier s r₁ hm₁ he₁ u,
    weightedFourierEquiv_evenRealMultiplier s (r₁ + r₂) hm₁₂ he₁₂ u] with ξ h1 h2 h3
  rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply, coe_evenRealCopy,
    toLp_copy _ (by ring), h1, h2, h3]
  have hpowC : (((1 + ξ ^ 2) ^ (-r₂ / 2) : ℝ) : ℂ) * (((1 + ξ ^ 2) ^ (-r₁ / 2) : ℝ) : ℂ) =
      (((1 + ξ ^ 2) ^ (-(r₁ + r₂) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
    congr 2; ring
  push_cast; linear_combination (m₂ ξ : ℂ) * (m₁ ξ : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ * hpowC

theorem evenRealInclusion_evenRealMultiplier {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (he : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) (u : EvenRealBesselSpace s₂) :
    evenRealInclusion (sub_le_sub_right h r) (evenRealMultiplier s₂ r hm he u) =
      evenRealMultiplier s₁ r hm he (evenRealInclusion h u) := by
  apply Subtype.ext; apply (weightedFourierEquiv (s₁ - r)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_evenRealInclusion (sub_le_sub_right h r)
      (evenRealMultiplier s₂ r hm he u),
    weightedFourierEquiv_evenRealMultiplier s₂ r hm he u,
    weightedFourierEquiv_evenRealMultiplier s₁ r hm he (evenRealInclusion h u),
    weightedFourierEquiv_evenRealInclusion h u] with ξ h1 h2 h3 h4
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, show (s₁ - r - (s₂ - r)) / 2 = (s₁ - s₂) / 2 by ring]; push_cast; ring

theorem evenRealMultiplier_schwartz_eq (s r : ℝ) {m : ℝ → ℝ}
    (hm : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * m ξ) ∞ volume)
    (he : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ) (φ ψ : evenRealSchwartzSubmodule)
    (hF : ∀ᵐ ξ ∂volume, 𝓕 (ψ : 𝓢(ℝ, ℂ)) ξ = (m ξ : ℂ) * 𝓕 (φ : 𝓢(ℝ, ℂ)) ξ) :
    evenRealMultiplier s r hm he (evenRealSchwartzToSpace s φ) =
      evenRealSchwartzToSpace (s - r) ψ := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_evenRealMultiplier s r hm he (evenRealSchwartzToSpace s φ),
    weightedFourierEquiv_toBesselPotentialSpaceCLM s (φ : 𝓢(ℝ, ℂ)),
    weightedFourierEquiv_toBesselPotentialSpaceCLM (s - r) (ψ : 𝓢(ℝ, ℂ)), hF]
    with ξ h1 h2 h3 h4
  simp only [weightedFourierEquiv_apply, coe_evenRealSchwartzToSpace] at h1 h2 h3 ⊢
  rw [h1, h2, h3, h4]
  have hpowC : (((1 + ξ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) =
      (((1 + ξ ^ 2) ^ ((s - r) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
    congr 2; ring
  push_cast; linear_combination (m ξ : ℂ) * 𝓕 (φ : 𝓢(ℝ, ℂ)) ξ * hpowC

/-! ### Physical Bessel symbol, physical multipliers, and `J_{\mathrm{phys}}^r` -/

/-- The physical Bessel symbol `ω_{\mathrm{phys}}(ξ) = √(1 + 4π² ξ²)` corresponding to
`(1 - ∂_x^2)^{1/2}` under Mathlib's unitary Fourier normalization. -/
def physBesselSymbol (ξ : ℝ) : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2 * ξ ^ 2)

theorem physBesselSymbol_def (ξ : ℝ) :
    physBesselSymbol ξ = Real.sqrt (1 + 4 * Real.pi ^ 2 * ξ ^ 2) := by rfl

@[simp]
theorem physBesselSymbol_neg (ξ : ℝ) : physBesselSymbol (-ξ) = physBesselSymbol ξ := by
  simp [physBesselSymbol]

theorem physBesselSymbol_pos (ξ : ℝ) : 0 < physBesselSymbol ξ := by
  unfold physBesselSymbol; positivity

theorem one_le_physBesselSymbol (ξ : ℝ) : 1 ≤ physBesselSymbol ξ := by
  unfold physBesselSymbol; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.pi * ξ)])

theorem physBesselSymbol_sq (ξ : ℝ) : physBesselSymbol ξ ^ 2 = 1 + 4 * Real.pi ^ 2 * ξ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_physBesselSymbol : Continuous physBesselSymbol :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))

theorem sqrt_one_add_sq_le_physBesselSymbol (ξ : ℝ) :
    Real.sqrt (1 + ξ ^ 2) ≤ physBesselSymbol ξ := by
  unfold physBesselSymbol; refine Real.sqrt_le_sqrt ?_
  have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg ξ]

theorem physBesselSymbol_le_two_pi_mul_sqrt (ξ : ℝ) :
    physBesselSymbol ξ ≤ 2 * Real.pi * Real.sqrt (1 + ξ ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.sqrt_mul (by positivity)]
  unfold physBesselSymbol; refine Real.sqrt_le_sqrt ?_
  have hpi1 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg ξ]

/-- Pointwise symbol bound `ω_{\mathrm{phys}}(ξ)^r ≤ (2π)^{\max(r, 0)} (1 + ξ^2)^{r/2}`. -/
theorem physBesselSymbol_rpow_le (r ξ : ℝ) :
    (physBesselSymbol ξ) ^ r ≤ (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) := by
  have hsqrt : (1 + ξ ^ 2) ^ (r / 2) = (Real.sqrt (1 + ξ ^ 2)) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hsqrt]
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (physBesselSymbol_pos ξ).le (physBesselSymbol_le_two_pi_mul_sqrt ξ) hr
  · rw [max_eq_right hr, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (sqrt_one_add_sq_le_physBesselSymbol ξ) hr

private theorem ae_bound_two_pi_mul (r : ℝ) {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hφ_bound : ∀ᵐ k ∂volume, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    ∀ᵐ ξ ∂volume, |φ (2 * Real.pi * ξ)| ≤ C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) := by
  have hqmp := qmp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  filter_upwards [hqmp.ae hφ_bound] with ξ hξ
  simp only [smul_eq_mul] at hξ
  have h1 : (1 + (2 * Real.pi * ξ) ^ 2) ^ (r / 2) = (physBesselSymbol ξ) ^ r := by
    rw [physBesselSymbol, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    exact congrArg₂ Real.rpow (by ring) (by ring)
  calc |φ (2 * Real.pi * ξ)|
      ≤ C * (physBesselSymbol ξ) ^ r := by rwa [h1] at hξ
    _ ≤ C * ((2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left (physBesselSymbol_rpow_le r ξ) hC
    _ = C * (2 * Real.pi) ^ max r 0 * (1 + ξ ^ 2) ^ (r / 2) := by ring

/-- Helper verifying the weighted `L^∞` condition for a physical-frequency symbol `φ(2π ξ)`
from `|φ k| ≤ C (1 + k^2)^(r/2)`. -/
theorem memLp_top_besselWeight_mul_two_pi (r : ℝ) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bound : ∀ᵐ k ∂volume, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ)) ∞ volume :=
  memLp_top_besselWeight_mul r
    (hφ_meas.comp_quasiMeasurePreserving (qmp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)))
    (ae_bound_two_pi_mul r hC hφ_bound)

/-- Even real Fourier multiplier associated to a physical-frequency symbol `φ(k)` (evaluated at
`k = 2π ξ` in Mathlib's unitary frequency variable). -/
def evenRealPhysMultiplier (s r : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ)) ∞ volume)
    (hφ_even : ∀ᵐ k ∂volume, φ (-k) = φ k) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - r) :=
  evenRealMultiplier s r hφ (by
    filter_upwards [(qmp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).ae hφ_even] with ξ hξ
    simpa [smul_eq_mul, mul_neg] using hξ)

theorem norm_evenRealPhysMultiplier_le_of_bound (s r : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * φ (2 * Real.pi * ξ)) ∞ volume)
    (hφ_even : ∀ᵐ k ∂volume, φ (-k) = φ k) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bound : ∀ᵐ k ∂volume, |φ k| ≤ C * (1 + k ^ 2) ^ (r / 2)) :
    ‖evenRealPhysMultiplier s r hφ hφ_even‖ ≤ C * (2 * Real.pi) ^ max r 0 :=
  norm_evenRealMultiplier_le_of_bound s r hφ _ (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
    (ae_bound_two_pi_mul r hC hφ_bound)

private theorem physBesselSymbol_rpow_memLp (r : ℝ) :
    MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r) ∞ volume :=
  memLp_top_besselWeight_mul r
    ((continuous_physBesselSymbol.rpow_const fun ξ ↦
      Or.inl (physBesselSymbol_pos ξ).ne').aestronglyMeasurable)
    (.of_forall fun ξ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (physBesselSymbol_pos ξ) r)]
      exact physBesselSymbol_rpow_le r ξ)

private theorem physBesselSymbol_rpow_even (r : ℝ) :
    ∀ᵐ ξ ∂volume, (physBesselSymbol (-ξ)) ^ r = (physBesselSymbol ξ) ^ r :=
  .of_forall fun ξ ↦ by simp

/-- **Physical Bessel potential isomorphism** `J_{\mathrm{phys}}^r : H_e^s(ℝ) ≃L[ℝ] H_e^{s - r}(ℝ)`
with Fourier symbol `(1 + 4π² ξ²)^{r/2}` and inverse `J_{\mathrm{phys}}^{-r}`. -/
def physBesselEquiv (s r : ℝ) : EvenRealBesselSpace s ≃L[ℝ] EvenRealBesselSpace (s - r) :=
  let cpy := (evenRealCopy (by ring : (s - r) - (-r) = s)).toContinuousLinearEquiv
  ContinuousLinearEquiv.ofContinuousLinearMap
    (evenRealMultiplier s r (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r))
    (cpy.toContinuousLinearMap.comp
      (evenRealMultiplier (s - r) (-r) (physBesselSymbol_rpow_memLp (-r))
        (physBesselSymbol_rpow_even (-r))))
    (ContinuousLinearMap.ext fun u ↦ by
      apply Subtype.ext; apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
      filter_upwards [weightedFourierEquiv_evenRealMultiplier s r
          (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r)
          (evenRealCopy (by ring : (s - r) - (-r) = s)
            (evenRealMultiplier (s - r) (-r) (physBesselSymbol_rpow_memLp (-r))
              (physBesselSymbol_rpow_even (-r)) u)),
        weightedFourierEquiv_evenRealMultiplier (s - r) (-r)
          (physBesselSymbol_rpow_memLp (-r)) (physBesselSymbol_rpow_even (-r)) u] with ξ h1 h2
      rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply]
      change (𝓕 (evenRealMultiplier s r (physBesselSymbol_rpow_memLp r)
        (physBesselSymbol_rpow_even r) (evenRealCopy (by ring : (s - r) - (-r) = s)
          (evenRealMultiplier (s - r) (-r) (physBesselSymbol_rpow_memLp (-r))
            (physBesselSymbol_rpow_even (-r)) u)) : H^{s - r}(ℝ)).toLp) ξ = _
      rw [h1, coe_evenRealCopy, toLp_copy _ (by ring), h2, ← mul_assoc]
      have h1' : (1 + ξ ^ 2) ^ (-r / 2) * (1 + ξ ^ 2) ^ (- -r / 2) = 1 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
          show -r / 2 + - -r / 2 = 0 by ring, Real.rpow_zero]
      have h2' : (physBesselSymbol ξ) ^ r * (physBesselSymbol ξ) ^ (-r) = 1 := by
        rw [← Real.rpow_add (physBesselSymbol_pos ξ), add_neg_cancel, Real.rpow_zero]
      have hprod : (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) *
          (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        exact_mod_cast (show (1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r *
          ((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r)) = 1 by
          linear_combination ((physBesselSymbol ξ) ^ r * (physBesselSymbol ξ) ^ (-r)) * h1' + h2')
      rw [hprod, one_mul]; rfl)
    (ContinuousLinearMap.ext fun u ↦ by
      apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
      filter_upwards [weightedFourierEquiv_evenRealMultiplier (s - r) (-r)
          (physBesselSymbol_rpow_memLp (-r)) (physBesselSymbol_rpow_even (-r))
          (evenRealMultiplier s r (physBesselSymbol_rpow_memLp r)
            (physBesselSymbol_rpow_even r) u),
        weightedFourierEquiv_evenRealMultiplier s r
          (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r) u] with ξ h1 h2
      rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply]
      change (𝓕 (evenRealCopy (by ring : (s - r) - (-r) = s)
        (evenRealMultiplier (s - r) (-r) (physBesselSymbol_rpow_memLp (-r))
          (physBesselSymbol_rpow_even (-r))
          (evenRealMultiplier s r (physBesselSymbol_rpow_memLp r)
            (physBesselSymbol_rpow_even r) u)) : H^{s}(ℝ)).toLp) ξ = _
      rw [coe_evenRealCopy, toLp_copy _ (by ring), h1, h2, ← mul_assoc]
      have h1' : (1 + ξ ^ 2) ^ (- -r / 2) * (1 + ξ ^ 2) ^ (-r / 2) = 1 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
          show - -r / 2 + -r / 2 = 0 by ring, Real.rpow_zero]
      have h2' : (physBesselSymbol ξ) ^ (-r) * (physBesselSymbol ξ) ^ r = 1 := by
        rw [← Real.rpow_add (physBesselSymbol_pos ξ), neg_add_cancel, Real.rpow_zero]
      have hprod : (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) *
          (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        exact_mod_cast (show (1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) *
          ((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r) = 1 by
          linear_combination ((physBesselSymbol ξ) ^ (-r) * (physBesselSymbol ξ) ^ r) * h1' + h2')
      rw [hprod, one_mul]; rfl)

theorem weightedFourierEquiv_physBesselEquiv (s r : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((physBesselEquiv s r u : H^{s - r}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_evenRealMultiplier s r
    (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r) u

@[simp]
theorem physBesselEquiv_symm_apply (s r : ℝ) (u : EvenRealBesselSpace (s - r)) :
    (physBesselEquiv s r).symm u =
      evenRealCopy (by ring : (s - r) - (-r) = s) (physBesselEquiv (s - r) (-r) u) := by rfl

theorem norm_physBesselEquiv_le (s r : ℝ) :
    ‖(physBesselEquiv s r : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - r))‖ ≤
      (2 * Real.pi) ^ max r 0 :=
  norm_evenRealMultiplier_le_of_bound s r
    (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r)
    (Real.rpow_nonneg (by positivity) _)
    (.of_forall fun ξ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (physBesselSymbol_pos ξ) r)]
      exact physBesselSymbol_rpow_le r ξ)

theorem norm_physBesselEquiv_symm_le (s r : ℝ) :
    ‖((physBesselEquiv s r).symm : EvenRealBesselSpace (s - r) →L[ℝ] EvenRealBesselSpace s)‖ ≤
      (2 * Real.pi) ^ max (-r) 0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by positivity) _) fun u ↦ ?_
  change ‖evenRealCopy (by ring : (s - r) - (-r) = s) (physBesselEquiv (s - r) (-r) u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((physBesselEquiv (s - r) (-r) :
    EvenRealBesselSpace (s - r) →L[ℝ] EvenRealBesselSpace ((s - r) - (-r))).le_of_opNorm_le
      (norm_physBesselEquiv_le (s - r) (-r)) u)

theorem evenRealInclusion_physBesselEquiv {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (r : ℝ)
    (u : EvenRealBesselSpace s₂) :
    evenRealInclusion (sub_le_sub_right h r) (physBesselEquiv s₂ r u) =
      physBesselEquiv s₁ r (evenRealInclusion h u) :=
  evenRealInclusion_evenRealMultiplier h r
    (physBesselSymbol_rpow_memLp r) (physBesselSymbol_rpow_even r) u

/-- On an even real Schwartz function `φ`, `J_{\mathrm{phys}}^2 φ = φ - φ''`. -/
theorem physBesselEquiv_two_schwartz (s : ℝ) (φ : evenRealSchwartzSubmodule) :
    physBesselEquiv s 2 (evenRealSchwartzToSpace s φ) =
      evenRealSchwartzToSpace (s - 2)
        ⟨(φ : 𝓢(ℝ, ℂ)) - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))), by
          have hderiv (f : 𝓢(ℝ, ℂ)) (x : ℝ) : ∂_{(1 : ℝ)} f x = deriv (f : ℝ → ℂ) x := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
          have hre_deriv (f : 𝓢(ℝ, ℂ)) (hf : ∀ x, (f x).im = 0) (x : ℝ) :
              (∂_{(1 : ℝ)} f x).im = 0 := by
            have h0 : (fun y : ℝ ↦ (f y).im) = fun _ ↦ (0 : ℝ) := funext hf
            have hd := (Complex.imCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
            have hd0 : fderiv ℝ (fun y : ℝ ↦ (f y).im) x = 0 := by
              rw [h0]; exact fderiv_const_apply 0
            have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hd.symm.trans hd0)
            simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using this
          have hφ := mem_evenRealSchwartzSubmodule_iff.mp φ.property
          have hre2 := hre_deriv (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))) (hre_deriv (φ : 𝓢(ℝ, ℂ)) hφ.1)
          have hodd1 (x : ℝ) : ∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ)) (-x) = -∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ)) x := by
            rw [hderiv, hderiv]
            have hcomp := (HasDerivAt.scomp x
              ((φ : 𝓢(ℝ, ℂ)).differentiableAt (x := -x)).hasDerivAt (hasDerivAt_neg x)).deriv
            have heq : (fun y : ℝ ↦ (φ : 𝓢(ℝ, ℂ)) (-y)) = (φ : ℝ → ℂ) := funext hφ.2
            change deriv (fun y : ℝ ↦ (φ : 𝓢(ℝ, ℂ)) (-y)) x = _ at hcomp
            rw [heq, neg_one_smul] at hcomp; linear_combination hcomp
          have heven2 (x : ℝ) :
              ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))) (-x) =
                ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))) x := by
            set ψ : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))
            rw [hderiv ψ, hderiv ψ]
            have hcomp := (HasDerivAt.scomp x
              (ψ.differentiableAt (x := -x)).hasDerivAt (hasDerivAt_neg x)).deriv
            have heq : (fun y : ℝ ↦ ψ (-y)) = -(ψ : ℝ → ℂ) := funext hodd1
            change deriv (fun y : ℝ ↦ ψ (-y)) x = _ at hcomp
            rw [heq, deriv.neg, neg_one_smul] at hcomp; linear_combination hcomp
          exact mem_evenRealSchwartzSubmodule_iff.mpr
            ⟨fun x ↦ by simp [hφ.1 x, hre2 x], fun x ↦ by simp [hφ.2 x, heven2 x]⟩⟩ := by
  refine evenRealMultiplier_schwartz_eq s 2
    (physBesselSymbol_rpow_memLp 2) (physBesselSymbol_rpow_even 2) φ _ (.of_forall fun ξ ↦ ?_)
  have hsub : 𝓕 ((φ : 𝓢(ℝ, ℂ)) - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ)))) ξ =
      𝓕 (φ : 𝓢(ℝ, ℂ)) ξ - 𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ)))) ξ := by
    have h1 := map_sub (fourierCLM ℂ 𝓢(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ))
      (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ))))
    have h2 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f ξ) h1
    simp only [fourierCLM_apply, sub_apply] at h2
    exact h2
  change 𝓕 ((φ : 𝓢(ℝ, ℂ)) - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (φ : 𝓢(ℝ, ℂ)))) ξ = _
  rw [hsub, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, Real.rpow_two, physBesselSymbol_sq]
  simp only [RCLike.inner_apply, conj_trivial, Complex.real_smul]; push_cast; ring

/-- Distributional identity `J_{\mathrm{phys}}^2 u = u - ∂_x^2 u` in `𝓢'(ℝ, ℂ)`. -/
theorem physBesselEquiv_two_toDistr (s : ℝ) (u : EvenRealBesselSpace s) :
    (physBesselEquiv s 2 u : H^{s - 2}(ℝ)).toDistr =
      (u : H^{s}(ℝ)).toDistr - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u : H^{s}(ℝ)).toDistr) := by
  let toDistrCLM (t : ℝ) : EvenRealBesselSpace t →L[ℝ] 𝓢'(ℝ, ℂ) :=
    (((besselPotential ℝ ℂ (-t)).comp
      ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).comp
        (toLpₗᵢ ℝ ℂ t 2).toContinuousLinearEquiv.toContinuousLinearMap)).restrictScalars ℝ).comp
      (evenRealSubmodule t).subtypeL
  have htoDistr (t : ℝ) (w : EvenRealBesselSpace t) : toDistrCLM t w = (w : H^{t}(ℝ)).toDistr := by
    simp only [toDistrCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, toLpₗᵢ_apply,
      Lp.toTemperedDistributionCLM_apply, besselPotential_neg_toLp_eq]
  let D1 : 𝓢'(ℝ, ℂ) →L[ℝ] 𝓢'(ℝ, ℂ) :=
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).restrictScalars ℝ
  let T₁ := (toDistrCLM (s - 2)).comp (physBesselEquiv s 2).toContinuousLinearMap
  let T₂ := toDistrCLM s - D1.comp (D1.comp (toDistrCLM s))
  rw [← htoDistr (s - 2), ← htoDistr s]
  change T₁ u = T₂ u
  refine congrArg (fun L : EvenRealBesselSpace s →L[ℝ] 𝓢'(ℝ, ℂ) ↦ L u)
    (evenReal_continuousLinearMap_ext fun φ ↦ ?_)
  simp only [T₁, T₂, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearEquiv.coe_coe,
    htoDistr, physBesselEquiv_two_schwartz, coe_evenRealSchwartzToSpace,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, D1, ContinuousLinearMap.coe_restrictScalars']
  rw [map_sub, ← TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
    ← TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  rfl

private theorem deriv_mem_realSobolevFunctions_of_evenReal {s : ℝ} (hs : 5 / 2 < s)
    (u : EvenRealBesselSpace s) :
    (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ) ∈
        TemperedDistribution.realSobolevFunctions ℝ s 2 ∧
      deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ) ∈
        TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2 ∧
      deriv (deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ)) ∈
        TemperedDistribution.realSobolevFunctions ℝ (s - 2) 2 := by
  set uc : ℝ → ℝ := ⇑(evenRealToC0 (by linarith : 1 / 2 < s) u)
  have hc2 : ContDiff ℝ 2 uc := contDiff_evenRealToC0 (k := 2) (by norm_num; linarith) u
  have hc1' : ContDiff ℝ 1 (deriv uc) := by simpa using (contDiff_succ_iff_deriv.mp hc2).2.2
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hmem : MemSobolev s 2 ((inclusion hs0 (u : H^{s}(ℝ))).toLp : 𝓢'(ℝ, ℂ)) := by
    rw [← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
    exact (u : H^{s}(ℝ)).memSobolev_toDistr
  have hf : uc ∈ TemperedDistribution.realSobolevFunctions ℝ s 2 :=
    TemperedDistribution.mem_realSobolevFunctions_of_ae_eq_ofReal hmem
      (by simpa only [coe_evenRealInclusion] using coeFn_toLp_ae_eq_evenRealToC0 (by linarith) u)
  have hdf : deriv uc ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 1) 2 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      TemperedDistribution.fderiv_apply_mem_realSobolevFunctions
        ENNReal.one_lt_two ENNReal.ofNat_ne_top (by linarith : (0 : ℝ) ≤ s - 1)
        (hc2.of_le (by norm_num)) (by rwa [sub_add_cancel]) (1 : ℝ)
  have hd2f : deriv (deriv uc) ∈ TemperedDistribution.realSobolevFunctions ℝ (s - 2) 2 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      TemperedDistribution.fderiv_apply_mem_realSobolevFunctions
        ENNReal.one_lt_two ENNReal.ofNat_ne_top (by linarith : (0 : ℝ) ≤ s - 2) hc1'
        (by rwa [show (s - 2) + 1 = s - 1 by ring]) (1 : ℝ)
  exact ⟨hf, hdf, hd2f⟩

/-- For `s > 5 / 2`, the first derivative of the continuous representative of `u ∈ H_e^s(ℝ)`
vanishes at infinity. -/
theorem tendsto_deriv_evenRealToC0 {s : ℝ} (hs : 5 / 2 < s) (u : EvenRealBesselSpace s) :
    Tendsto (deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ)) (cocompact ℝ) (𝓝 0) := by
  have hc2 := contDiff_evenRealToC0 (k := 2) (by norm_num; linarith) u
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self]; push_cast; linarith
  exact TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions hdim
    (deriv_mem_realSobolevFunctions_of_evenReal hs u).2.1 (hc2.continuous_deriv (by norm_num))

/-- For `s > 5 / 2`, the second derivative of the continuous representative of `u ∈ H_e^s(ℝ)`
vanishes at infinity. -/
theorem tendsto_deriv_deriv_evenRealToC0 {s : ℝ} (hs : 5 / 2 < s) (u : EvenRealBesselSpace s) :
    Tendsto (deriv (deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ)))
      (cocompact ℝ) (𝓝 0) := by
  have hc2 := contDiff_evenRealToC0 (k := 2) (by norm_num; linarith) u
  have hc1' : ContDiff ℝ 1 (deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ)) := by
    simpa using (contDiff_succ_iff_deriv.mp hc2).2.2
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 2) := by
    rw [Module.finrank_self]; push_cast; linarith
  exact TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions hdim
    (deriv_mem_realSobolevFunctions_of_evenReal hs u).2.2 (hc1'.continuous_deriv le_rfl)

/-- For `s > 5 / 2`, the continuous representative of `J_{\mathrm{phys}}^2 u` satisfies
`(J_{\mathrm{phys}}^2 u)_c(x) = u_c(x) - u_c''(x)` at every `x ∈ ℝ`. -/
theorem evenRealToC0_physBesselEquiv_two {s : ℝ} (hs : 5 / 2 < s) (u : EvenRealBesselSpace s)
    (x : ℝ) :
    evenRealToC0 (by linarith : 1 / 2 < s - 2) (physBesselEquiv s 2 u) x =
      evenRealToC0 (by linarith : 1 / 2 < s) u x -
        deriv (deriv (evenRealToC0 (by linarith : 1 / 2 < s) u : ℝ → ℝ)) x := by
  set uc : ℝ → ℝ := ⇑(evenRealToC0 (by linarith : 1 / 2 < s) u)
  set wc : ℝ → ℝ := ⇑(evenRealToC0 (by linarith : 1 / 2 < s - 2) (physBesselEquiv s 2 u))
  have hc2 : ContDiff ℝ 2 uc := contDiff_evenRealToC0 (k := 2) (by norm_num; linarith) u
  have hc1' : ContDiff ℝ 1 (deriv uc) := by simpa using (contDiff_succ_iff_deriv.mp hc2).2.2
  obtain ⟨hf, hdf, hd2f⟩ := deriv_mem_realSobolevFunctions_of_evenReal hs u
  have hLp0 : MemLp uc 2 volume := TemperedDistribution.memLp_of_mem_realSobolevFunctions hf
  have hLp1 : MemLp (deriv uc) 2 volume :=
    TemperedDistribution.memLp_of_mem_realSobolevFunctions hdf
  have hLp2 : MemLp (deriv (deriv uc)) 2 volume :=
    TemperedDistribution.memLp_of_mem_realSobolevFunctions hd2f
  set U0 := hLp0.toLp uc; set U1 := hLp1.toLp (deriv uc); set U2 := hLp2.toLp (deriv (deriv uc))
  have hW (f : ℝ → ℝ) (hf1 : ContDiff ℝ 1 f) (hm0 : MemLp f 2 volume)
      (hm1 : MemLp (deriv f) 2 volume) :
      ∂_{(1 : ℝ)} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hm0.toLp f))) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hm1.toLp (deriv f))) := by
    refine (TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
      (hm0.toLp f) (hm1.toLp (deriv f)) 1).mp ?_
    have h := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (μ := (volume : Measure ℝ)) (Ω := ⊤)
      (hf1.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((hf1.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _)
      fun y _ ↦ by
        simpa only [fderiv_apply_one_eq_deriv] using
          (hf1.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt 1
    exact (h.congr_ae (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hm0.coeFn_toLp.symm)).congr_ae_deriv
      (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        hm1.coeFn_toLp.symm)
  have hD1 := hW uc (hc2.of_le (by norm_num)) hLp0 hLp1
  have hD2 := hW (deriv uc) hc1' hLp1 hLp2
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs20 : (0 : ℝ) ≤ s - 2 := by linarith
  have hU0_eq : (Complex.ofRealCLM.compLp U0 : Lp ℂ 2 (volume : Measure ℝ)) =
      (inclusion hs0 (u : H^{s}(ℝ))).toLp := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp U0, hLp0.coeFn_toLp,
      coeFn_toLp_ae_eq_evenRealToC0 (by linarith : 1 / 2 < s) u] with y h1 h2 h3
    simp only [coe_evenRealInclusion, Complex.ofRealCLM_apply] at h1 h3; rw [h1, h2, h3]
  have hLp_eq : (inclusion hs20 (physBesselEquiv s 2 u : H^{s - 2}(ℝ))).toLp =
      Complex.ofRealCLM.compLp U0 - Complex.ofRealCLM.compLp U2 := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_sub]
    have hdistr_u : (u : H^{s}(ℝ)).toDistr =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp U0) := by
      rw [hU0_eq, ← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
        ContinuousLinearMap.id_apply, toDistr_inclusion]
    have hdistr_w : (physBesselEquiv s 2 u : H^{s - 2}(ℝ)).toDistr =
        Lp.toTemperedDistribution
          ((inclusion hs20 (physBesselEquiv s 2 u : H^{s - 2}(ℝ))).toLp) := by
      rw [← (inclusion hs20 (physBesselEquiv s 2 u : H^{s - 2}(ℝ))).bessel_toDistr_eq_toLp,
        besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_inclusion]
    rw [← hdistr_w, physBesselEquiv_two_toDistr, hdistr_u, hD1, hD2]
  have hae : wc =ᵐ[volume] fun y ↦ uc y - deriv (deriv uc) y := by
    filter_upwards [coeFn_toLp_ae_eq_evenRealToC0 (by linarith : 1 / 2 < s - 2)
        (physBesselEquiv s 2 u),
      Lp.coeFn_sub (Complex.ofRealCLM.compLp U0) (Complex.ofRealCLM.compLp U2),
      Complex.ofRealCLM.coeFn_compLp U0, Complex.ofRealCLM.coeFn_compLp U2,
      hLp0.coeFn_toLp, hLp2.coeFn_toLp] with y h1 h2 h3 h4 h5 h6
    simp only [coe_evenRealInclusion, Complex.ofRealCLM_apply] at h1 h3 h4
    rw [hLp_eq, h2, Pi.sub_apply, h3, h4, h5, h6] at h1
    exact Complex.ofReal_injective (by simpa [wc, uc] using h1.symm)
  exact congrFun ((evenRealToC0 (by linarith : 1 / 2 < s - 2)
    (physBesselEquiv s 2 u)).continuous.ae_eq_iff_eq
    volume (hc2.continuous.sub (hc1'.continuous_deriv le_rfl)) |>.mp hae) x

/-! ### Even real Schwartz multiplication and localized compactness -/

/-- Multiplication by an even real Schwartz function `ψ` preserves `H_e^s(ℝ)`. -/
theorem smulLeftCLM_mem_evenRealSubmodule (s : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x)
    {u : H^{s}(ℝ)} (hu : u ∈ evenRealSubmodule s) :
    BesselPotentialSpace.smulLeftCLM s ψ u ∈ evenRealSubmodule s := by
  have hclosed : IsClosed {w : EvenRealBesselSpace s |
      BesselPotentialSpace.smulLeftCLM s ψ (w : H^{s}(ℝ)) ∈ evenRealSubmodule s} :=
    (isClosed_evenRealSubmodule s).preimage
      ((BesselPotentialSpace.smulLeftCLM s ψ).continuous.comp continuous_subtypeVal)
  exact (denseRange_evenRealSchwartzToSpace s).induction_on
    (p := fun w : EvenRealBesselSpace s ↦
      BesselPotentialSpace.smulLeftCLM s ψ (w : H^{s}(ℝ)) ∈ evenRealSubmodule s)
    ⟨u, hu⟩ hclosed fun φ ↦ by
      have heq : BesselPotentialSpace.smulLeftCLM s ψ
          (evenRealSchwartzToSpace s φ : H^{s}(ℝ)) =
          SchwartzMap.toBesselPotentialSpaceCLM s 2
            (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ))) :=
        BesselPotentialSpace.ext (by simp)
      rw [heq]
      refine toBesselPotentialSpaceCLM_mem_evenRealSubmodule s (fun x ↦ ?_) (fun x ↦ ?_)
      · rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul,
          Complex.mul_im, hre x, (mem_evenRealSchwartzSubmodule_iff.mp φ.property).1 x,
          mul_zero, zero_mul, add_zero]
      · rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
          SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, heven x,
          (mem_evenRealSchwartzSubmodule_iff.mp φ.property).2 x]

/-- Multiplication by an even real Schwartz function `ψ` as a continuous `ℝ`-linear endomorphism
of `H_e^s(ℝ)`. -/
def evenRealSchwartzMul (s : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearMap.codRestrict
    (((BesselPotentialSpace.smulLeftCLM s ψ).restrictScalars ℝ).comp
      (evenRealSubmodule s).subtypeL)
    (evenRealSubmodule s) fun u ↦ smulLeftCLM_mem_evenRealSubmodule s hre heven u.property

@[simp]
theorem coe_evenRealSchwartzMul (s : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) (u : EvenRealBesselSpace s) :
    (evenRealSchwartzMul s hre heven u : H^{s}(ℝ)) =
      BesselPotentialSpace.smulLeftCLM s ψ (u : H^{s}(ℝ)) := by rfl

theorem toDistr_evenRealSchwartzMul (s : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) (u : EvenRealBesselSpace s) :
    (evenRealSchwartzMul s hre heven u : H^{s}(ℝ)).toDistr =
      TemperedDistribution.smulLeftCLM ℂ (ψ : ℝ → ℂ) (u : H^{s}(ℝ)).toDistr :=
  toDistr_smulLeftCLM s ψ (u : H^{s}(ℝ))

theorem evenRealInclusion_evenRealSchwartzMul {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) (u : EvenRealBesselSpace s₂) :
    evenRealInclusion h (evenRealSchwartzMul s₂ hre heven u) =
      evenRealSchwartzMul s₁ hre heven (evenRealInclusion h u) :=
  Subtype.ext (BesselPotentialSpace.ext (by simp))

/-- For `s > 1 / 2`, the `C₀` representative of `evenRealSchwartzMul s hre heven u` is the
pointwise product `x ↦ (ψ x).re * u_c(x)`. -/
theorem evenRealToC0_evenRealSchwartzMul {s : ℝ} (hs : 1 / 2 < s) {ψ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) (u : EvenRealBesselSpace s) (x : ℝ) :
    evenRealToC0 hs (evenRealSchwartzMul s hre heven u) x = (ψ x).re * evenRealToC0 hs u x := by
  let T₁ := (c0EvalCLM x).comp ((evenRealToC0 hs).comp (evenRealSchwartzMul s hre heven))
  let T₂ := ((ψ x).re : ℝ) • ((c0EvalCLM x).comp (evenRealToC0 hs))
  refine congrArg (fun L : EvenRealBesselSpace s →L[ℝ] ℝ ↦ L u)
    (evenReal_continuousLinearMap_ext (T := T₁) (T' := T₂) fun φ ↦ ?_)
  have hφ := mem_evenRealSchwartzSubmodule_iff.mp φ.property
  set φψ : evenRealSchwartzSubmodule :=
    ⟨SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)),
      mem_evenRealSchwartzSubmodule_iff.mpr
        ⟨fun y ↦ by
          rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul,
            Complex.mul_im, hre y, hφ.1 y, mul_zero, zero_mul, add_zero],
        fun y ↦ by
          rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
            SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, heven y, hφ.2 y]⟩⟩
  have hmul : evenRealSchwartzMul s hre heven (evenRealSchwartzToSpace s φ) =
      evenRealSchwartzToSpace s φψ :=
    Subtype.ext (BesselPotentialSpace.ext (by simp [φψ]))
  change evenRealToC0 hs (evenRealSchwartzMul s hre heven (evenRealSchwartzToSpace s φ)) x =
    (ψ x).re * evenRealToC0 hs (evenRealSchwartzToSpace s φ) x
  rw [hmul, evenRealToC0_schwartz, evenRealToC0_schwartz]
  simp [φψ, SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, Complex.mul_re,
    hre x, hφ.1 x]

/-- **Localized Rellich compactness on `H_e^s(ℝ)`**: for `r < s` and any even real Schwartz
function `ψ`, multiplication by `ψ` followed by the inclusion `H_e^s(ℝ) ↪ H_e^r(ℝ)` is compact. -/
theorem isCompactOperator_evenRealInclusion_comp_evenRealSchwartzMul {r s : ℝ} (h : r < s)
    {ψ : 𝓢(ℝ, ℂ)} (hre : ∀ x, (ψ x).im = 0) (heven : ∀ x, ψ (-x) = ψ x) :
    IsCompactOperator
      ((evenRealInclusion h.le).comp (evenRealSchwartzMul s hre heven) :
        EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace r) := by
  have hT : IsCompactOperator
      ((inclusion h.le ∘L BesselPotentialSpace.smulLeftCLM s ψ : H^{s}(ℝ) →L[ℂ] H^{r}(ℝ))) :=
    isCompactOperator_inclusion_comp_smulLeftCLM (E := ℝ) (F := ℂ) ψ h
  have hcomp : ((evenRealInclusion h.le).comp (evenRealSchwartzMul s hre heven) :
        EvenRealBesselSpace s → EvenRealBesselSpace r) =
      (evenRealProj r : H^{r}(ℝ) → EvenRealBesselSpace r) ∘
        (((inclusion h.le ∘L BesselPotentialSpace.smulLeftCLM s ψ :
            H^{s}(ℝ) →L[ℂ] H^{r}(ℝ)) : H^{s}(ℝ) → H^{r}(ℝ)) ∘
          ((evenRealSubmodule s).subtypeL : EvenRealBesselSpace s → H^{s}(ℝ))) := by
    ext1 u
    have h1 : (inclusion h.le ∘L BesselPotentialSpace.smulLeftCLM s ψ) (u : H^{s}(ℝ)) =
        ((evenRealInclusion h.le (evenRealSchwartzMul s hre heven u) : EvenRealBesselSpace r) :
          H^{r}(ℝ)) := by
      rw [ContinuousLinearMap.comp_apply, coe_evenRealInclusion, coe_evenRealSchwartzMul]
    change evenRealInclusion h.le (evenRealSchwartzMul s hre heven u) =
      evenRealProj r ((inclusion h.le ∘L BesselPotentialSpace.smulLeftCLM s ψ) (u : H^{s}(ℝ)))
    rw [h1, evenRealProj_coe]
  rw [hcomp]
  exact (hT.comp_clm (evenRealSubmodule s).subtypeL).clm_comp (evenRealProj r)

end BesselPotentialSpace
