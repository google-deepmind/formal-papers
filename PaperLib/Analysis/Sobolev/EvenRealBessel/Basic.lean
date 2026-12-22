module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Even Real Bessel-Potential Spaces `H_e^s(ℝ)`

This module develops the real Hilbert space `H_e^s(ℝ)` (`BesselPotentialSpace.EvenRealBesselSpace`)
of even, real-valued fractional Sobolev distributions on the real line for every `s : ℝ`, together
with its norm-`1` orthogonal projection `P_e`, physical-space characterization for `s ≥ 0`, even
real Schwartz embedding and density, canonical inclusions `H_e^{s₂}(ℝ) →L[ℝ] H_e^{s₁}(ℝ)`,
`C₀(ℝ, ℝ)` Sobolev embedding for `s > 1 / 2` with everywhere-even representatives, and non-vacuity
and sharpness witnesses.

Under Mathlib's unitary Fourier transform `𝓕 φ(ξ) = ∫ e^{-2π i x ξ} φ(x) dx`, an element
`u ∈ H^s(ℝ)` has weighted Fourier profile `𝓕 u.toLp ∈ L²(ℝ; ℂ)` representing
`(1 + ξ^2)^{s/2} 𝓕 u(ξ)`. It belongs to `H_e^s(ℝ)` precisely when `𝓕 u.toLp` is almost everywhere
real-valued and even.

## Main declarations

* `BesselPotentialSpace.weightedFourierEquiv`: the complex linear isometry
  `H^s(ℝ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)` sending `u` to `𝓕 u.toLp`.
* `BesselPotentialSpace.evenRealSubmodule`, `BesselPotentialSpace.EvenRealBesselSpace`,
  `BesselPotentialSpace.evenRealCopy`: closed real Hilbert subspace `H_e^s(ℝ) ⊆ H^s(ℝ)` with
  `CompleteSpace`, `InnerProductSpace ℝ`, and `Nontrivial` instances.
* `BesselPotentialSpace.evenRealProj`, `BesselPotentialSpace.norm_evenRealProj`: the norm-`1`
  orthogonal projection `H^s(ℝ) →L[ℝ] H_e^s(ℝ)`.
* `BesselPotentialSpace.mem_evenRealSubmodule_iff_ae_real_even`: physical-space characterization
  for `s ≥ 0`.
* `BesselPotentialSpace.evenRealInclusion`,
  `BesselPotentialSpace.weightedFourierEquiv_evenRealInclusion`,
  `BesselPotentialSpace.denseRange_evenRealInclusion`:
  canonical norm-`≤ 1` injective inclusions `H_e^{s₂}(ℝ) →L[ℝ] H_e^{s₁}(ℝ)` with dense range.
* `BesselPotentialSpace.evenRealSchwartzSubmodule`, `BesselPotentialSpace.evenRealSchwartzToSpace`,
  `BesselPotentialSpace.ofEvenRealSchwartz`,
  `BesselPotentialSpace.denseRange_evenRealSchwartzToSpace`: even real Schwartz embedding and
  density in `H_e^s(ℝ)`.
* `BesselPotentialSpace.evenRealToC0`, `BesselPotentialSpace.evenRealToC0_neg`,
  `BesselPotentialSpace.contDiff_evenRealToC0`: the `C₀(ℝ, ℝ)` Sobolev embedding for `s > 1 / 2`
  and `C^k` regularity for `s > 1 / 2 + k`.
* `BesselPotentialSpace.exists_notMem_evenRealSubmodule_odd`,
  `BesselPotentialSpace.exists_notMem_evenRealSubmodule_im`: sharpness witnesses showing both
  evenness and realness are strict conditions on `H^s(ℝ)`.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexConjugate Real ZeroAtInfty

namespace BesselPotentialSpace

/-! ### Weighted Fourier transform and `L²` even-real symmetrization -/

private theorem qmp_neg : QuasiMeasurePreserving (fun ξ : ℝ ↦ -ξ) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving

/-- The weighted Fourier transform `u ↦ 𝓕 u.toLp` as a complex linear isometry equivalence from
`H^s(ℝ)` onto `L²(ℝ; ℂ)`. -/
def weightedFourierEquiv (s : ℝ) : H^{s}(ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (toLpₗᵢ ℝ ℂ s 2).trans (Lp.fourierTransformₗᵢ ℝ ℂ)

theorem weightedFourierEquiv_def (s : ℝ) :
    weightedFourierEquiv s = (toLpₗᵢ ℝ ℂ s 2).trans (Lp.fourierTransformₗᵢ ℝ ℂ) := by rfl

@[simp]
theorem weightedFourierEquiv_apply (s : ℝ) (u : H^{s}(ℝ)) :
    weightedFourierEquiv s u = 𝓕 u.toLp := by
  rw [weightedFourierEquiv, LinearIsometryEquiv.trans_apply, toLpₗᵢ_apply]; rfl

theorem weightedFourierEquiv_symm_apply (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (weightedFourierEquiv s).symm f = ofLp s (𝓕⁻ f) := by
  apply (weightedFourierEquiv s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, weightedFourierEquiv_apply, toLp_ofLp,
    fourier_fourierInv_eq]

/-- On a Schwartz function `φ`, the weighted Fourier transform at order `s` is almost everywhere
`ξ ↦ (1 + ξ ^ 2) ^ (s / 2) * 𝓕 φ ξ`. -/
theorem weightedFourierEquiv_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    weightedFourierEquiv s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 φ ξ := by
  have hw : (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h : weightedFourierEquiv s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 φ)).toLp 2 := by
    rw [weightedFourierEquiv_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [h]
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ)) (p := 2) two_ne_zero volume]
    with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw, Real.norm_eq_abs, sq_abs, smul_eq_mul]

private def l2ReCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2 (volume : Measure ℝ)

private def l2NegLI : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ : ℝ ↦ -ξ) (Measure.measurePreserving_neg volume)

private def l2ConjCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

private def l2EvenRealProj : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (1 / 2 : ℝ) • (l2ReCLM + (l2NegLI.toContinuousLinearMap.restrictScalars ℝ).comp l2ReCLM)

private theorem coeFn_l2ReCLM (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2ReCLM f =ᵐ[volume] fun ξ ↦ ((f ξ).re : ℂ) :=
  (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL f

private theorem coeFn_l2NegLI (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2NegLI f =ᵐ[volume] fun ξ ↦ f (-ξ) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private theorem coeFn_l2ConjCLM (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2ConjCLM f =ᵐ[volume] fun ξ ↦ starRingEnd ℂ (f ξ) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

private theorem coeFn_l2EvenRealProj (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2EvenRealProj f =ᵐ[volume] fun ξ ↦ ((((f ξ).re + (f (-ξ)).re) / 2 : ℝ) : ℂ) := by
  have hneg := qmp_neg.ae_eq_comp (coeFn_l2ReCLM f)
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (l2ReCLM f + l2NegLI (l2ReCLM f)),
    Lp.coeFn_add (l2ReCLM f) (l2NegLI (l2ReCLM f)), coeFn_l2ReCLM f,
    coeFn_l2NegLI (l2ReCLM f), hneg] with ξ h1 h2 h3 h4 h5
  change ((1 / 2 : ℝ) • (l2ReCLM f + l2NegLI (l2ReCLM f))) ξ = _
  simp only [Function.comp_apply] at h5
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, h5, Complex.real_smul]; push_cast; ring

private theorem l2EvenRealProj_eq_self_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2EvenRealProj f = f ↔
      (∀ᵐ ξ ∂volume, (f ξ).im = 0) ∧ (∀ᵐ ξ ∂volume, f (-ξ) = f ξ) := by
  constructor
  · intro hf
    have hcoe : (f : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ ((((f ξ).re + (f (-ξ)).re) / 2 : ℝ) : ℂ) :=
      (congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (g : ℝ → ℂ)) hf.symm) ▸
        coeFn_l2EvenRealProj f
    refine ⟨hcoe.mono fun ξ hξ ↦ by rw [hξ, Complex.ofReal_im], ?_⟩
    filter_upwards [hcoe, qmp_neg.ae_eq_comp hcoe] with ξ hξ hξ'
    simp only [Function.comp_apply, neg_neg] at hξ'; rw [hξ', add_comm, ← hξ]
  · rintro ⟨him, heven⟩
    refine Lp.ext ?_
    filter_upwards [coeFn_l2EvenRealProj f, him, heven] with ξ h1 h2 h3
    rw [h1, h3]
    apply Complex.ext
    · simp only [Complex.ofReal_re]; ring
    · simp [h2]

private theorem l2EvenRealProj_idem (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2EvenRealProj (l2EvenRealProj f) = l2EvenRealProj f := by
  rw [l2EvenRealProj_eq_self_iff]
  have h1 := coeFn_l2EvenRealProj f
  refine ⟨h1.mono fun ξ hξ ↦ by rw [hξ, Complex.ofReal_im], ?_⟩
  filter_upwards [h1, qmp_neg.ae_eq_comp h1] with ξ hξ hξ'
  simp only [Function.comp_apply, neg_neg] at hξ'; rw [hξ, hξ', add_comm]

private theorem re_inner_l2EvenRealProj_left (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    (inner ℂ (l2EvenRealProj f) g).re = (inner ℂ (l2EvenRealProj f) (l2EvenRealProj g)).re := by
  have hpf := coeFn_l2EvenRealProj f
  have hpf_neg := qmp_neg.ae_eq_comp hpf
  have hpg := coeFn_l2EvenRealProj g
  have hL : (inner ℂ (l2EvenRealProj f) g).re = ∫ ξ, (l2EvenRealProj f ξ).re * (g ξ).re := by
    rw [L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (l2EvenRealProj f) g)]
    refine integral_congr_ae (hpf.mono fun ξ hξ ↦ ?_)
    simp only [RCLike.re_eq_complex_re, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, hξ, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
      mul_comm]
  have hL_neg : ∫ ξ, (l2EvenRealProj f ξ).re * (g ξ).re =
      ∫ ξ, (l2EvenRealProj f ξ).re * (g (-ξ)).re := by
    rw [← integral_neg_eq_self (fun ξ ↦ (l2EvenRealProj f ξ).re * (g ξ).re)]
    refine integral_congr_ae ?_
    filter_upwards [hpf, hpf_neg] with ξ h1 h2
    simp only [Function.comp_apply, neg_neg] at h2; rw [h1, h2, add_comm]
  have hR : (inner ℂ (l2EvenRealProj f) (l2EvenRealProj g)).re =
      ∫ ξ, (l2EvenRealProj f ξ).re * (((g ξ).re + (g (-ξ)).re) / 2) := by
    rw [L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner (l2EvenRealProj f) (l2EvenRealProj g))]
    refine integral_congr_ae ?_
    filter_upwards [hpf, hpg] with ξ h1 h2
    simp only [RCLike.re_eq_complex_re, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, h1, h2, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
      mul_comm]
  have hint1 : Integrable (fun ξ ↦ (l2EvenRealProj f ξ).re * (g ξ).re) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (l2EvenRealProj f) g).re.congr (hpf.mono fun ξ hξ ↦ ?_)
    simp only [RCLike.re_eq_complex_re, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, hξ, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
      mul_comm]
  have hint2 : Integrable (fun ξ ↦ (l2EvenRealProj f ξ).re * (g (-ξ)).re) volume := by
    refine hint1.comp_neg.congr ?_
    filter_upwards [hpf, hpf_neg] with ξ h1 h2
    simp only [Function.comp_apply, neg_neg] at h2 ⊢; rw [h1, h2, add_comm]
  rw [hL, hR]
  have havg : (fun ξ ↦ (l2EvenRealProj f ξ).re * (((g ξ).re + (g (-ξ)).re) / 2)) =
      fun ξ ↦ (1 / 2 : ℝ) * ((l2EvenRealProj f ξ).re * (g ξ).re +
        (l2EvenRealProj f ξ).re * (g (-ξ)).re) := by ext ξ; ring
  rw [havg, integral_const_mul, integral_add hint1 hint2, ← hL_neg]; ring

private theorem norm_l2EvenRealProj_le (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖l2EvenRealProj f‖ ≤ ‖f‖ := by
  have horth : (inner ℂ (l2EvenRealProj f) (f - l2EvenRealProj f)).re = 0 := by
    rw [inner_sub_right, Complex.sub_re, re_inner_l2EvenRealProj_left, sub_self]
  have hsq : ‖f‖ ^ 2 = ‖l2EvenRealProj f‖ ^ 2 + ‖f - l2EvenRealProj f‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel (l2EvenRealProj f) f).symm]
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖f - l2EvenRealProj f‖, norm_nonneg (l2EvenRealProj f), norm_nonneg f]

/-! ### The even real Bessel-potential space `H_e^s(ℝ)` -/

/-- The closed real subspace `H_e^s(ℝ)` of `H^s(ℝ)` consisting of distributions whose weighted
Fourier transform `𝓕 u.toLp` is almost everywhere real-valued and even. -/
def evenRealSubmodule (s : ℝ) : Submodule ℝ H^{s}(ℝ) where
  carrier := {u | l2EvenRealProj (weightedFourierEquiv s u) = weightedFourierEquiv s u}
  add_mem' {u v} hu hv := by
    change l2EvenRealProj (weightedFourierEquiv s (u + v)) = weightedFourierEquiv s (u + v)
    rw [map_add, map_add, hu, hv]
  zero_mem' := by
    change l2EvenRealProj (weightedFourierEquiv s 0) = weightedFourierEquiv s 0; simp
  smul_mem' c {u} hu := by
    change l2EvenRealProj (weightedFourierEquiv s (c • u)) = weightedFourierEquiv s (c • u)
    have hsm : weightedFourierEquiv s (c • u) = c • weightedFourierEquiv s u :=
      (weightedFourierEquiv s).map_smul (c : ℂ) u
    rw [hsm, map_smul, hu]

@[simp]
theorem mem_evenRealSubmodule_iff {s : ℝ} {u : H^{s}(ℝ)} :
    u ∈ evenRealSubmodule s ↔
      (∀ᵐ ξ ∂volume, (𝓕 u.toLp ξ).im = 0) ∧ (∀ᵐ ξ ∂volume, 𝓕 u.toLp (-ξ) = 𝓕 u.toLp ξ) := by
  change l2EvenRealProj (weightedFourierEquiv s u) = weightedFourierEquiv s u ↔ _
  rw [l2EvenRealProj_eq_self_iff, weightedFourierEquiv_apply]

/-- `H_e^s(ℝ)` is a closed real subspace of `H^s(ℝ)`. -/
theorem isClosed_evenRealSubmodule (s : ℝ) : IsClosed (evenRealSubmodule s : Set H^{s}(ℝ)) :=
  isClosed_eq (l2EvenRealProj.continuous.comp (weightedFourierEquiv s).continuous)
    (weightedFourierEquiv s).continuous

/-- The real Hilbert space `H_e^s(ℝ)` of even real Bessel-potential distributions of order `s`. -/
abbrev EvenRealBesselSpace (s : ℝ) : Type := evenRealSubmodule s

/-- `EvenRealBesselSpace s` is a complete real normed space, as a closed subspace of `H^s(ℝ)`. -/
instance instCompleteSpaceEvenRealBesselSpace (s : ℝ) : CompleteSpace (EvenRealBesselSpace s) :=
  (isClosed_evenRealSubmodule s).completeSpace_coe

/-- Real Hilbert space inner product on `EvenRealBesselSpace s`, given by the real part of the
complex `H^s(ℝ)` inner product. -/
instance instInnerProductSpaceEvenRealBesselSpace (s : ℝ) :
    InnerProductSpace ℝ (EvenRealBesselSpace s) where
  inner u v := (inner ℂ (u : H^{s}(ℝ)) (v : H^{s}(ℝ))).re
  norm_sq_eq_re_inner u := by
    rw [← Submodule.norm_coe u]
    simpa only [RCLike.re_to_real, RCLike.re_eq_complex_re] using
      norm_sq_eq_re_inner (𝕜 := ℂ) (u : H^{s}(ℝ))
  conj_inner_symm u v := by
    simpa only [RCLike.conj_to_real, RCLike.re_eq_complex_re] using
      (inner_re_symm (𝕜 := ℂ) (u : H^{s}(ℝ)) (v : H^{s}(ℝ))).symm
  add_left u v w := by simp only [Submodule.coe_add, inner_add_left, Complex.add_re]
  smul_left u v r := by
    have hsm : ((r • u : EvenRealBesselSpace s) : H^{s}(ℝ)) = (r : ℂ) • (u : H^{s}(ℝ)) := rfl
    change (inner ℂ ((r • u : EvenRealBesselSpace s) : H^{s}(ℝ)) (v : H^{s}(ℝ))).re = _
    rw [hsm, inner_smul_left]; simp

/-- The real inner product on `H_e^s(ℝ)` is the real part of the complex inner product on
`H^s(ℝ)`. -/
theorem evenRealInner_eq_re_inner {s : ℝ} (u v : EvenRealBesselSpace s) :
    inner ℝ u v = (inner ℂ (u : H^{s}(ℝ)) (v : H^{s}(ℝ))).re := rfl

/-- The real inner product on `H_e^s(ℝ)` written as the `L²` integral of the weighted Fourier
profiles. -/
theorem evenRealInner_eq_integral {s : ℝ} (u v : EvenRealBesselSpace s) :
    inner ℝ u v = ∫ ξ : ℝ, (𝓕 (u : H^{s}(ℝ)).toLp ξ).re * (𝓕 (v : H^{s}(ℝ)).toLp ξ).re := by
  have hinner : inner ℂ (u : H^{s}(ℝ)) (v : H^{s}(ℝ)) =
      inner ℂ (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp) := by
    rw [← (weightedFourierEquiv s).inner_map_map, weightedFourierEquiv_apply,
      weightedFourierEquiv_apply]
  rw [evenRealInner_eq_re_inner, hinner, L2.inner_def, ← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp))]
  refine integral_congr_ae ?_
  filter_upwards [(mem_evenRealSubmodule_iff.mp u.property).1,
    (mem_evenRealSubmodule_iff.mp v.property).1]
    with ξ hu hv
  simp [RCLike.inner_apply, hu, hv, mul_comm]

/-- The orthogonal projection `P_e : H^s(ℝ) →L[ℝ] H_e^s(ℝ)` defined on the weighted Fourier side
by `ξ ↦ (Re 𝓕 u.toLp (ξ) + Re 𝓕 u.toLp (-ξ)) / 2`. -/
def evenRealProj (s : ℝ) : H^{s}(ℝ) →L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearMap.codRestrict
    (((weightedFourierEquiv s).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).comp (l2EvenRealProj.comp
        ((weightedFourierEquiv s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)))
    (evenRealSubmodule s) fun u ↦ by
      have h : weightedFourierEquiv s ((weightedFourierEquiv s).symm
          (l2EvenRealProj (weightedFourierEquiv s u))) =
          l2EvenRealProj (weightedFourierEquiv s u) :=
        (weightedFourierEquiv s).apply_symm_apply _
      change l2EvenRealProj (weightedFourierEquiv s ((weightedFourierEquiv s).symm
        (l2EvenRealProj (weightedFourierEquiv s u)))) =
          weightedFourierEquiv s ((weightedFourierEquiv s).symm
            (l2EvenRealProj (weightedFourierEquiv s u)))
      rw [h, l2EvenRealProj_idem]

/-- On the weighted Fourier side, `evenRealProj s` averages the real parts at `ξ` and `-ξ`. -/
theorem weightedFourierEquiv_evenRealProj (s : ℝ) (u : H^{s}(ℝ)) :
    𝓕 ((evenRealProj s u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ ↦ ((((𝓕 u.toLp ξ).re + (𝓕 u.toLp (-ξ)).re) / 2 : ℝ) : ℂ) := by
  have h : 𝓕 ((evenRealProj s u : H^{s}(ℝ)).toLp) = l2EvenRealProj (𝓕 u.toLp) := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact (weightedFourierEquiv s).apply_symm_apply _
  rw [h]; exact coeFn_l2EvenRealProj (𝓕 u.toLp)

@[simp]
theorem evenRealProj_coe (s : ℝ) (u : EvenRealBesselSpace s) :
    evenRealProj s (u : H^{s}(ℝ)) = u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective
  change weightedFourierEquiv s ((weightedFourierEquiv s).symm
    (l2EvenRealProj (weightedFourierEquiv s (u : H^{s}(ℝ))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]; exact u.property

theorem coe_evenRealProj_eq_self_iff {s : ℝ} {u : H^{s}(ℝ)} :
    (evenRealProj s u : H^{s}(ℝ)) = u ↔ u ∈ evenRealSubmodule s :=
  ⟨fun h ↦ h ▸ (evenRealProj s u).property, fun hu ↦ congrArg Subtype.val (evenRealProj_coe s ⟨u,
    hu⟩)⟩

theorem evenRealProj_idem (s : ℝ) (u : H^{s}(ℝ)) :
    evenRealProj s (evenRealProj s u : H^{s}(ℝ)) = evenRealProj s u :=
  evenRealProj_coe s (evenRealProj s u)

/-- Orthogonality of `evenRealProj s`: the residual `u - P_e u` is orthogonal to `H_e^s(ℝ)`. -/
theorem re_inner_sub_evenRealProj_eq_zero (s : ℝ) (u : H^{s}(ℝ)) (v : EvenRealBesselSpace s) :
    (inner ℂ (u - (evenRealProj s u : H^{s}(ℝ))) (v : H^{s}(ℝ))).re = 0 := by
  have hv : l2EvenRealProj (weightedFourierEquiv s (v : H^{s}(ℝ))) =
      weightedFourierEquiv s (v : H^{s}(ℝ)) := v.property
  have hp : weightedFourierEquiv s (evenRealProj s u : H^{s}(ℝ)) =
      l2EvenRealProj (weightedFourierEquiv s u) := (weightedFourierEquiv s).apply_symm_apply _
  rw [← RCLike.re_eq_complex_re, inner_re_symm, RCLike.re_eq_complex_re,
    ← (weightedFourierEquiv s).inner_map_map, map_sub, hp, ← hv, inner_sub_right, Complex.sub_re,
    re_inner_l2EvenRealProj_left, sub_self]

theorem norm_evenRealProj_apply_le (s : ℝ) (u : H^{s}(ℝ)) : ‖evenRealProj s u‖ ≤ ‖u‖ := by
  have h : ‖evenRealProj s u‖ = ‖l2EvenRealProj (weightedFourierEquiv s u)‖ := by
    rw [← Submodule.norm_coe, ← (weightedFourierEquiv s).norm_map]
    exact congrArg norm ((weightedFourierEquiv s).apply_symm_apply _)
  rw [h, ← (weightedFourierEquiv s).norm_map u]
  exact norm_l2EvenRealProj_le (weightedFourierEquiv s u)

theorem norm_evenRealProj_le (s : ℝ) : ‖evenRealProj s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_evenRealProj_apply_le s u

/-- Isometric identification `H_e^{s₁}(ℝ) ≃ₗᵢ[ℝ] H_e^{s₂}(ℝ)` for equal orders `s₁ = s₂`. -/
def evenRealCopy {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    EvenRealBesselSpace s₁ ≃ₗᵢ[ℝ] EvenRealBesselSpace s₂ where
  toFun u := ⟨(u : H^{s₁}(ℝ)).copy s₂ h, by
    subst h; simp [BesselPotentialSpace.ext (toDistr_copy _ _)]⟩
  invFun u := ⟨(u : H^{s₂}(ℝ)).copy s₁ h.symm, by
    subst h; simp [BesselPotentialSpace.ext (toDistr_copy _ _)]⟩
  map_add' _ _ := by subst h; exact Subtype.ext (BesselPotentialSpace.ext (by simp))
  map_smul' c u := by
    subst h
    refine Subtype.ext (BesselPotentialSpace.ext ?_)
    have hcopy : (u : H^{s₁}(ℝ)).copy s₁ rfl = (u : H^{s₁}(ℝ)) :=
      BesselPotentialSpace.ext (toDistr_copy _ rfl)
    simp [hcopy]
  left_inv _ := by subst h; exact Subtype.ext (BesselPotentialSpace.ext (by simp))
  right_inv _ := by subst h; exact Subtype.ext (BesselPotentialSpace.ext (by simp))
  norm_map' u := by
    subst h
    change ‖((u : H^{s₁}(ℝ)).copy s₁ rfl)‖ = ‖u‖
    rw [BesselPotentialSpace.ext (toDistr_copy _ rfl), Submodule.norm_coe]

@[simp]
theorem coe_evenRealCopy {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : EvenRealBesselSpace s₁) :
    (evenRealCopy h u : H^{s₂}(ℝ)) = (u : H^{s₁}(ℝ)).copy s₂ h := by rfl

@[simp]
theorem evenRealCopy_symm {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    (evenRealCopy h).symm = evenRealCopy h.symm := by rfl

@[simp]
theorem evenRealCopy_refl (s : ℝ) (u : EvenRealBesselSpace s) :
    evenRealCopy rfl u = u := Subtype.ext (BesselPotentialSpace.ext (toDistr_copy _ rfl))

/-! ### Physical-space characterization and canonical inclusions -/

private theorem fourier_toLp_inclusion_real {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ)) :
    𝓕 (inclusion h u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) * 𝓕 u.toLp ξ := by
  set w : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hw_le (ξ : ℝ) : ‖w ξ‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
      (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
  have hmem : MemLp (fun ξ ↦ w ξ • 𝓕 u.toLp ξ) 2 (volume : Measure ℝ) :=
    (Lp.memLp (𝓕 u.toLp)).of_le ((hw.1.continuous.aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable (𝓕 u.toLp))) (.of_forall fun ξ ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw_le ξ))
  have hG : 𝓕 (inclusion h u).toLp = hmem.toLp := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [← Lp.fourier_toTemperedDistribution_eq, ← (inclusion h u).bessel_toDistr_eq_toLp,
      toDistr_inclusion, fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    have hweight : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) =
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w := by
      ext ξ; simp only [w, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 2; ring
    have hG₀ : TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
      rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
        Lp.fourier_toTemperedDistribution_eq]
    rw [hweight, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (g₁ := fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop) hw, hG₀]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ])
  rw [hG]; filter_upwards [hmem.coeFn_toLp] with ξ hξ
  rw [hξ]; simp only [w, Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- For `r ≤ s`, `inclusion h u` belongs to `H_e^r(ℝ)` if and only if `u` belongs to `H_e^s(ℝ)`. -/
theorem inclusion_mem_evenRealSubmodule_iff {r s : ℝ} (h : r ≤ s) {u : H^{s}(ℝ)} :
    inclusion h u ∈ evenRealSubmodule r ↔ u ∈ evenRealSubmodule s := by
  have hae := fourier_toLp_inclusion_real h u
  have hae_neg := qmp_neg.ae_eq_comp hae
  have hwpos (ξ : ℝ) : (0 : ℝ) < (1 + ξ ^ 2) ^ ((r - s) / 2) := by positivity
  simp only [mem_evenRealSubmodule_iff]
  constructor
  · rintro ⟨him, heven⟩; refine ⟨?_, ?_⟩
    · filter_upwards [hae, him] with ξ h1 h2
      rw [h1, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hwpos ξ).ne'
    · filter_upwards [hae, hae_neg, heven] with ξ h1 h2 h3
      simp only [Function.comp_apply, neg_sq] at h2; rw [h1, h2] at h3
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hwpos ξ).ne') h3
  · rintro ⟨him, heven⟩; refine ⟨?_, ?_⟩
    · filter_upwards [hae, him] with ξ h1 h2
      rw [h1, Complex.mul_im, Complex.ofReal_im, zero_mul, h2, mul_zero, add_zero]
    · filter_upwards [hae, hae_neg, heven] with ξ h1 h2 h3
      simp only [Function.comp_apply, neg_sq] at h2; rw [h1, h2, h3]

private theorem fourier_comp_neg_schwartz (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ φ (-x)) ξ = 𝓕 (φ : ℝ → ℂ) (-ξ) := by
  simpa [Module.finrank_self] using
    TauCeti.fourier_comp_smul (E := ℝ) (F := ℂ) (φ : ℝ → ℂ) (-1 : ℝ) ξ

private theorem fourier_conj_schwartz (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ starRingEnd ℂ (φ x)) ξ = starRingEnd ℂ (𝓕 (φ : ℝ → ℂ) (-ξ)) := by
  simp only [Real.fourier_eq]
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg]
  have hconj : starRingEnd ℂ (𝐞 (inner ℝ x ξ) : ℂ) = (𝐞 (-inner ℝ x ξ) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  rw [hconj]

private theorem fourier_l2NegLI (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (l2NegLI f) = l2NegLI (𝓕 f) := by
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  change (F.comp l2NegLI.toContinuousLinearMap) f = (l2NegLI.toContinuousLinearMap.comp F) f
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top).equalizer
    (F.comp l2NegLI.toContinuousLinearMap).continuous
    (l2NegLI.toContinuousLinearMap.comp F).continuous (funext fun φ ↦ ?_)) f
  set φneg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ) φ
  have hφneg : l2NegLI (φ.toLp 2) = φneg.toLp 2 := Lp.ext <| by
    filter_upwards [coeFn_l2NegLI (φ.toLp 2),
      qmp_neg.ae_eq_comp (φ.coeFn_toLp (p := 2) two_ne_zero),
      φneg.coeFn_toLp (p := 2) two_ne_zero] with x h1 h2 h3
    simp only [Function.comp_apply] at h2; rw [h1, h2, h3]; rfl
  change 𝓕 (l2NegLI (φ.toLp 2)) = l2NegLI (𝓕 (φ.toLp 2))
  rw [hφneg, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 φneg).coeFn_toLp (p := 2) two_ne_zero, coeFn_l2NegLI ((𝓕 φ).toLp 2),
    qmp_neg.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_comp_neg_schwartz φ ξ

private theorem fourier_l2ConjCLM (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (l2ConjCLM f) = l2NegLI (l2ConjCLM (𝓕 f)) := by
  let F :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let T₁ := F.comp l2ConjCLM
  let T₂ := (l2NegLI.toContinuousLinearMap.restrictScalars ℝ).comp (l2ConjCLM.comp F)
  change T₁ f = T₂ f
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top).equalizer T₁.continuous T₂.continuous
    (funext fun φ ↦ ?_)) f
  set φconj : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hφconj : l2ConjCLM (φ.toLp 2) = φconj.toLp 2 := Lp.ext <| by
    filter_upwards [coeFn_l2ConjCLM (φ.toLp 2), φ.coeFn_toLp (p := 2) two_ne_zero,
      φconj.coeFn_toLp (p := 2) two_ne_zero] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  change 𝓕 (l2ConjCLM (φ.toLp 2)) = l2NegLI (l2ConjCLM (𝓕 (φ.toLp 2)))
  rw [hφconj, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 φconj).coeFn_toLp (p := 2) two_ne_zero,
    coeFn_l2NegLI (l2ConjCLM ((𝓕 φ).toLp 2)),
    qmp_neg.ae_eq_comp (coeFn_l2ConjCLM ((𝓕 φ).toLp 2)),
    qmp_neg.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero)] with ξ h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 h4
  rw [h1, h2, h3, h4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_conj_schwartz φ ξ

private theorem l2_ae_real_even_iff_fourier (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((∀ᵐ x ∂volume, (f x).im = 0) ∧ (∀ᵐ x ∂volume, f (-x) = f x)) ↔
      ((∀ᵐ ξ ∂volume, (𝓕 f ξ).im = 0) ∧ (∀ᵐ ξ ∂volume, 𝓕 f (-ξ) = 𝓕 f ξ)) := by
  have heven_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
      (∀ᵐ x ∂volume, g (-x) = g x) ↔ l2NegLI g = g := by
    refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
    · filter_upwards [coeFn_l2NegLI g, h] with x h1 h2; rw [h1, h2]
    · filter_upwards [coeFn_l2NegLI g] with x hx; rw [h] at hx; exact hx.symm
  have hreal_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
      (∀ᵐ x ∂volume, (g x).im = 0) ↔ l2ConjCLM g = g := by
    refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
    · filter_upwards [coeFn_l2ConjCLM g, h] with x h1 h2; rw [h1, Complex.conj_eq_iff_im.mpr h2]
    · filter_upwards [coeFn_l2ConjCLM g] with x hx
      rw [h] at hx; exact Complex.conj_eq_iff_im.mp hx.symm
  have hneg_inv (g : Lp ℂ 2 (volume : Measure ℝ)) : l2NegLI (l2NegLI g) = g := Lp.ext <| by
    filter_upwards [coeFn_l2NegLI (l2NegLI g), qmp_neg.ae_eq_comp (coeFn_l2NegLI g)] with ξ h1 h2
    simp only [Function.comp_apply, neg_neg] at h2; rw [h1, h2]
  rw [heven_iff f, hreal_iff f, heven_iff (𝓕 f), hreal_iff (𝓕 f)]
  constructor
  · rintro ⟨hconj, hneg⟩
    have hFneg : l2NegLI (𝓕 f) = 𝓕 f := by rw [← fourier_l2NegLI, hneg]
    exact ⟨by rw [← hneg_inv (l2ConjCLM (𝓕 f)), ← fourier_l2ConjCLM, hconj, hFneg], hFneg⟩
  · rintro ⟨hFconj, hFneg⟩
    refine ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_, (Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_⟩
    · change 𝓕 (l2ConjCLM f) = 𝓕 f; rw [fourier_l2ConjCLM, hFconj, hFneg]
    · change 𝓕 (l2NegLI f) = 𝓕 f; rw [fourier_l2NegLI, hFneg]

/-- **Physical-space characterization of `H_e^s(ℝ)` for `s ≥ 0`**: `u ∈ H^s(ℝ)` lies in `H_e^s(ℝ)`
if and only if its underlying `L²` function `(inclusion hs u).toLp` is almost everywhere
real-valued and even. -/
theorem mem_evenRealSubmodule_iff_ae_real_even {s : ℝ} (hs : 0 ≤ s) {u : H^{s}(ℝ)} :
    u ∈ evenRealSubmodule s ↔
      (∀ᵐ x ∂volume, ((inclusion hs u).toLp x).im = 0) ∧
        (∀ᵐ x ∂volume, (inclusion hs u).toLp (-x) = (inclusion hs u).toLp x) := by
  rw [← inclusion_mem_evenRealSubmodule_iff hs, mem_evenRealSubmodule_iff,
    ← l2_ae_real_even_iff_fourier]

/-- The canonical inclusion `H_e^{s₂}(ℝ) →L[ℝ] H_e^{s₁}(ℝ)` for `s₁ ≤ s₂`. -/
def evenRealInclusion {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    EvenRealBesselSpace s₂ →L[ℝ] EvenRealBesselSpace s₁ :=
  ContinuousLinearMap.codRestrict
    (((inclusion h).restrictScalars ℝ).comp (evenRealSubmodule s₂).subtypeL)
    (evenRealSubmodule s₁) fun u ↦ (inclusion_mem_evenRealSubmodule_iff h).mpr u.property

@[simp]
theorem coe_evenRealInclusion {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : EvenRealBesselSpace s₂) :
    (evenRealInclusion h u : H^{s₁}(ℝ)) = inclusion h (u : H^{s₂}(ℝ)) := by rfl

theorem toDistr_evenRealInclusion {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : EvenRealBesselSpace s₂) :
    (evenRealInclusion h u : H^{s₁}(ℝ)).toDistr = (u : H^{s₂}(ℝ)).toDistr :=
  toDistr_inclusion h (u : H^{s₂}(ℝ))

theorem norm_evenRealInclusion_apply_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : EvenRealBesselSpace s₂) :
    ‖evenRealInclusion h u‖ ≤ ‖u‖ := norm_inclusion_apply_le h (u : H^{s₂}(ℝ))

theorem norm_evenRealInclusion_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : ‖evenRealInclusion h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_evenRealInclusion_apply_le h u

theorem evenRealInclusion_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (evenRealInclusion h) := fun _ _ huv ↦ Subtype.ext <|
  BesselPotentialSpace.ext <| by
    simpa using congrArg (fun w : EvenRealBesselSpace s₁ ↦ (w : H^{s₁}(ℝ)).toDistr) huv

@[simp]
theorem evenRealInclusion_self {s : ℝ} (u : EvenRealBesselSpace s) :
    evenRealInclusion le_rfl u = u := Subtype.ext (inclusion_self (u : H^{s}(ℝ)))

@[simp]
theorem evenRealInclusion_comp {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : EvenRealBesselSpace s₃) :
    evenRealInclusion h₁ (evenRealInclusion h₂ u) = evenRealInclusion (h₁.trans h₂) u :=
  Subtype.ext (inclusion_inclusion h₂ h₁ (u : H^{s₃}(ℝ)))

/-- Weighted Fourier profile of the canonical inclusion `evenRealInclusion h u` for `s₁ ≤ s₂`. -/
theorem weightedFourierEquiv_evenRealInclusion {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    (u : EvenRealBesselSpace s₂) :
    𝓕 (evenRealInclusion h u : H^{s₁}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ ((s₁ - s₂) / 2) : ℝ) : ℂ) *
        𝓕 (u : H^{s₂}(ℝ)).toLp ξ :=
  fourier_toLp_inclusion_real h (u : H^{s₂}(ℝ))

/-- For `s ≥ 0`, the inner product on `H_e^s(ℝ)` equals
`∫ (1 + ξ^2)^s (Re 𝓕 u_0(ξ)) (Re 𝓕 v_0(ξ)) dξ`. -/
theorem evenRealInner_eq_integral_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u v : EvenRealBesselSpace s) :
    inner ℝ u v =
      ∫ ξ : ℝ, (1 + ξ ^ 2) ^ s *
        ((𝓕 (evenRealInclusion hs u : H^{0}(ℝ)).toLp ξ).re *
          (𝓕 (evenRealInclusion hs v : H^{0}(ℝ)).toLp ξ).re) := by
  rw [evenRealInner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_inclusion_real hs (u : H^{s}(ℝ)),
    fourier_toLp_inclusion_real hs (v : H^{s}(ℝ))] with ξ hu hv
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  simp only [coe_evenRealInclusion]
  rw [hu, hv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpow : (1 + ξ ^ 2) ^ s * ((1 + ξ ^ 2) ^ ((0 - s) / 2) * (1 + ξ ^ 2) ^ ((0 - s) / 2)) =
      1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
      show s + ((0 - s) / 2 + (0 - s) / 2) = 0 by ring, Real.rpow_zero]
  linear_combination -(𝓕 (u : H^{s}(ℝ)).toLp ξ).re * (𝓕 (v : H^{s}(ℝ)).toLp ξ).re * hpow

/-! ### Even real Schwartz functions, density, and witnesses -/

/-- The real submodule `𝓢_e(ℝ; ℝ)` of complex Schwartz functions that are real-valued and even
everywhere. -/
def evenRealSchwartzSubmodule : Submodule ℝ 𝓢(ℝ, ℂ) where
  carrier := {φ | (∀ x, (φ x).im = 0) ∧ (∀ x, φ (-x) = φ x)}
  add_mem' {φ ψ} hφ hψ :=
    ⟨fun x ↦ by simp [hφ.1 x, hψ.1 x], fun x ↦ by simp [hφ.2 x, hψ.2 x]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {φ} hφ := ⟨fun x ↦ by simp [hφ.1 x], fun x ↦ by simp [hφ.2 x]⟩

@[simp]
theorem mem_evenRealSchwartzSubmodule_iff {φ : 𝓢(ℝ, ℂ)} :
    φ ∈ evenRealSchwartzSubmodule ↔ (∀ x, (φ x).im = 0) ∧ (∀ x, φ (-x) = φ x) := Iff.rfl

/-- Every even real Schwartz function belongs to `evenRealSubmodule s` for every `s : ℝ`. -/
theorem toBesselPotentialSpaceCLM_mem_evenRealSubmodule (s : ℝ) {φ : 𝓢(ℝ, ℂ)}
    (hre : ∀ x, (φ x).im = 0) (heven : ∀ x, φ (-x) = φ x) :
    SchwartzMap.toBesselPotentialSpaceCLM s 2 φ ∈ evenRealSubmodule s := by
  rw [mem_evenRealSubmodule_iff]
  have hF (ξ : ℝ) : (𝓕 φ ξ).im = 0 ∧ 𝓕 φ (-ξ) = 𝓕 φ ξ := by
    have h1 : 𝓕 φ (-ξ) = 𝓕 φ ξ := by
      rw [SchwartzMap.fourier_coe, ← fourier_comp_neg_schwartz φ ξ]
      exact congrArg (fun f : ℝ → ℂ ↦ 𝓕 f ξ) (funext heven)
    have h2 : starRingEnd ℂ (𝓕 φ ξ) = 𝓕 φ ξ := by
      rw [← h1, SchwartzMap.fourier_coe, ← fourier_conj_schwartz φ ξ,
        show (fun x : ℝ ↦ starRingEnd ℂ (φ x)) = (φ : ℝ → ℂ) from
          funext fun x ↦ Complex.conj_eq_iff_im.mpr (hre x),
        ← SchwartzMap.fourier_coe, h1]
    exact ⟨Complex.conj_eq_iff_im.mp h2, h1⟩
  have hae := weightedFourierEquiv_toBesselPotentialSpaceCLM s φ
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with ξ hξ
    simp only [weightedFourierEquiv_apply] at hξ
    rw [hξ, Complex.mul_im, Complex.ofReal_im, zero_mul, (hF ξ).1, mul_zero, add_zero]
  · filter_upwards [hae, qmp_neg.ae_eq_comp hae] with ξ h1 h2
    simp only [weightedFourierEquiv_apply, Function.comp_apply, neg_sq] at h1 h2
    rw [h1, h2, (hF ξ).2]

/-- The continuous `ℝ`-linear embedding of even real Schwartz functions into `H_e^s(ℝ)`. -/
def evenRealSchwartzToSpace (s : ℝ) : evenRealSchwartzSubmodule →L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearMap.codRestrict
    (((SchwartzMap.toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) s 2).restrictScalars ℝ).comp
      evenRealSchwartzSubmodule.subtypeL)
    (evenRealSubmodule s) fun φ ↦
      toBesselPotentialSpaceCLM_mem_evenRealSubmodule s φ.property.1 φ.property.2

@[simp]
theorem coe_evenRealSchwartzToSpace (s : ℝ) (φ : evenRealSchwartzSubmodule) :
    (evenRealSchwartzToSpace s φ : H^{s}(ℝ)) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ : 𝓢(ℝ, ℂ)) := by rfl

/-- Embed an even real-valued Schwartz function `φ : 𝓢(ℝ, ℝ)` into `H_e^s(ℝ)`. -/
def ofEvenRealSchwartz (s : ℝ) (φ : 𝓢(ℝ, ℝ)) (heven : ∀ x, φ (-x) = φ x) :
    EvenRealBesselSpace s :=
  evenRealSchwartzToSpace s
    ⟨φ.postcompCLM Complex.ofRealCLM, fun x ↦ by simp, fun x ↦ by simp [heven x]⟩

@[simp]
theorem coe_ofEvenRealSchwartz (s : ℝ) (φ : 𝓢(ℝ, ℝ)) (heven : ∀ x, φ (-x) = φ x) :
    (ofEvenRealSchwartz s φ heven : H^{s}(ℝ)) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ.postcompCLM Complex.ofRealCLM) := by rfl

private def schwartzEvenRealSymm (ψ : 𝓢(ℝ, ℂ)) : evenRealSchwartzSubmodule :=
  let ψre : 𝓢(ℝ, ℂ) := ψ.postcompCLM (Complex.ofRealCLM.comp Complex.reCLM)
  let ψneg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) ψre
  ⟨(1 / 2 : ℝ) • (ψre + ψneg), by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · change ((1 / 2 : ℝ) • (((ψ x).re : ℂ) + ((ψ (-x)).re : ℂ))).im = 0
      rw [Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_im]
    · change (1 / 2 : ℝ) • (((ψ (-x)).re : ℂ) + ((ψ (- -x)).re : ℂ)) =
        (1 / 2 : ℝ) • (((ψ x).re : ℂ) + ((ψ (-x)).re : ℂ))
      rw [neg_neg, add_comm]⟩

private theorem evenRealSchwartzToSpace_symm (s : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    evenRealSchwartzToSpace s (schwartzEvenRealSymm ψ) =
      evenRealProj s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ) := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  have h1 := weightedFourierEquiv_toBesselPotentialSpaceCLM s (schwartzEvenRealSymm ψ : 𝓢(ℝ, ℂ))
  have h2 := weightedFourierEquiv_evenRealProj s (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ)
  have h3 := weightedFourierEquiv_toBesselPotentialSpaceCLM s ψ
  have hFsymm (ξ : ℝ) :
      𝓕 (schwartzEvenRealSymm ψ : 𝓢(ℝ, ℂ)) ξ =
        ((((𝓕 ψ ξ).re + (𝓕 ψ (-ξ)).re) / 2 : ℝ) : ℂ) := by
    let ψconj : 𝓢(ℝ, ℂ) := ψ.postcompCLM Complex.conjCLE.toContinuousLinearMap
    let ψneg : 𝓢(ℝ, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ
    let ψnegConj : 𝓢(ℝ, ℂ) := ψneg.postcompCLM Complex.conjCLE.toContinuousLinearMap
    have hEq : (schwartzEvenRealSymm ψ : 𝓢(ℝ, ℂ)) =
        (1 / 4 : ℂ) • ((ψ + ψconj) + (ψneg + ψnegConj)) := by
      ext x
      have hre (z : ℂ) : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
        rw [Complex.add_conj]; push_cast; ring
      change (1 / 2 : ℝ) • (((ψ x).re : ℂ) + ((ψ (-x)).re : ℂ)) =
        (1 / 4 : ℂ) * ((ψ x + starRingEnd ℂ (ψ x)) + (ψ (-x) + starRingEnd ℂ (ψ (-x))))
      rw [hre (ψ x), hre (ψ (-x)), Complex.real_smul]; push_cast; ring
    rw [hEq, FourierTransform.fourier_smul, FourierTransform.fourier_add,
      FourierTransform.fourier_add, FourierTransform.fourier_add]
    change (1 / 4 : ℂ) * ((𝓕 ψ ξ + 𝓕 ψconj ξ) + (𝓕 ψneg ξ + 𝓕 ψnegConj ξ)) = _
    have hFc : 𝓕 ψconj ξ = starRingEnd ℂ (𝓕 ψ (-ξ)) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]; exact fourier_conj_schwartz ψ ξ
    have hFn : 𝓕 ψneg ξ = 𝓕 ψ (-ξ) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]; exact fourier_comp_neg_schwartz ψ ξ
    have hFnc : 𝓕 ψnegConj ξ = starRingEnd ℂ (𝓕 ψ ξ) := by
      have hfun : (ψnegConj : ℝ → ℂ) = fun x ↦ starRingEnd ℂ (ψneg x) := rfl
      have hfn : (ψneg : ℝ → ℂ) = fun x ↦ ψ (-x) := rfl
      rw [SchwartzMap.fourier_coe, hfun, fourier_conj_schwartz ψneg ξ, hfn,
        fourier_comp_neg_schwartz ψ (-ξ), neg_neg, ← SchwartzMap.fourier_coe]
    rw [hFc, hFn, hFnc]
    have hre (z : ℂ) : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
      rw [Complex.add_conj]; push_cast; ring
    have hperm : 𝓕 ψ ξ + starRingEnd ℂ (𝓕 ψ (-ξ)) + (𝓕 ψ (-ξ) + starRingEnd ℂ (𝓕 ψ ξ)) =
        (𝓕 ψ ξ + starRingEnd ℂ (𝓕 ψ ξ)) + (𝓕 ψ (-ξ) + starRingEnd ℂ (𝓕 ψ (-ξ))) := by ring
    rw [hperm, hre (𝓕 ψ ξ), hre (𝓕 ψ (-ξ))]; push_cast; ring
  filter_upwards [h1, h2, h3, qmp_neg.ae_eq_comp h3] with ξ ha hb hc hd
  simp only [weightedFourierEquiv_apply, coe_evenRealSchwartzToSpace, Function.comp_apply,
    neg_sq] at ha hb hc hd ⊢
  rw [ha, hb, hc, hd, hFsymm ξ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  push_cast; ring

/-- **Density of even real Schwartz functions in `H_e^s(ℝ)`**. -/
theorem denseRange_evenRealSchwartzToSpace (s : ℝ) :
    DenseRange (evenRealSchwartzToSpace s) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) s
      ENNReal.ofNat_ne_top) (u : H^{s}(ℝ)) ε hε
  refine ⟨schwartzEvenRealSymm ψ, ?_⟩
  rw [dist_eq_norm, evenRealSchwartzToSpace_symm, ← evenRealProj_coe s u, ← map_sub]
  exact (norm_evenRealProj_apply_le s _).trans_lt (by simpa only [dist_eq_norm] using hψ)

/-- Two continuous `ℝ`-linear maps out of `H_e^s(ℝ)` into a Hausdorff space coincide if they agree
on all even real Schwartz functions. -/
theorem evenReal_continuousLinearMap_ext {G : Type*} [AddCommMonoid G] [Module ℝ G]
    [TopologicalSpace G] [T2Space G] {s : ℝ} {T T' : EvenRealBesselSpace s →L[ℝ] G}
    (h : ∀ φ : evenRealSchwartzSubmodule,
      T (evenRealSchwartzToSpace s φ) = T' (evenRealSchwartzToSpace s φ)) :
    T = T' :=
  ContinuousLinearMap.ext fun u ↦ congrFun
    ((denseRange_evenRealSchwartzToSpace s).equalizer T.continuous T'.continuous (funext h)) u

/-- The canonical inclusion `H_e^{s₂}(ℝ) →L[ℝ] H_e^{s₁}(ℝ)` has dense range. -/
theorem denseRange_evenRealInclusion {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    DenseRange (evenRealInclusion h) := by
  have hcomp : evenRealSchwartzToSpace s₁ = evenRealInclusion h ∘ evenRealSchwartzToSpace s₂ := by
    ext1 φ; exact Subtype.ext (inclusion_toBesselPotentialSpaceCLM h (φ : 𝓢(ℝ, ℂ))).symm
  exact (denseRange_evenRealSchwartzToSpace s₁).mono (by
    rw [hcomp, Set.range_comp]; exact Set.image_subset_range _ _)

private def unitGaussianSchwartz : evenRealSchwartzSubmodule :=
  ⟨SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num),
    fun x ↦ by
      simp only [SchwartzMap.gaussian_apply, neg_mul, one_mul, Real.norm_eq_abs]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_im],
    fun x ↦ by simp [SchwartzMap.gaussian_apply]⟩

private theorem evenRealSchwartzToSpace_unitGaussian_ne_zero (s : ℝ) :
    evenRealSchwartzToSpace s unitGaussianSchwartz ≠ 0 := by
  intro h
  have hd : ((unitGaussianSchwartz : 𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = 0 := by
    simpa [coe_evenRealSchwartzToSpace] using
      congrArg (fun w : EvenRealBesselSpace s ↦ (w : H^{s}(ℝ)).toDistr) h
  have hlp : (unitGaussianSchwartz : 𝓢(ℝ, ℂ)).toLp 2 = (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simpa [Lp.toTemperedDistribution_toLp_eq] using hd
  have hae : ((unitGaussianSchwartz : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [(unitGaussianSchwartz : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) two_ne_zero,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
    rw [hlp] at h1; rw [← h1, h2]
  have h0 := congrFun (((unitGaussianSchwartz : 𝓢(ℝ, ℂ)).continuous.ae_eq_iff_eq
    (volume : Measure ℝ) continuous_zero).mp hae) 0
  simp [unitGaussianSchwartz, SchwartzMap.gaussian_apply] at h0

/-- `EvenRealBesselSpace s` is nontrivial for every `s : ℝ`, witnessed by the unit Gaussian. -/
instance instNontrivialEvenRealBesselSpace (s : ℝ) : Nontrivial (EvenRealBesselSpace s) :=
  ⟨⟨evenRealSchwartzToSpace s unitGaussianSchwartz, 0,
    evenRealSchwartzToSpace_unitGaussian_ne_zero s⟩⟩

/-- The orthogonal projection `evenRealProj s` has operator norm strictly equal to `1`. -/
theorem norm_evenRealProj (s : ℝ) : ‖evenRealProj s‖ = 1 := by
  refine le_antisymm (norm_evenRealProj_le s) ?_
  set u := evenRealSchwartzToSpace s unitGaussianSchwartz
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (evenRealSchwartzToSpace_unitGaussian_ne_zero s)
  have hle : 1 * ‖u‖ ≤ ‖evenRealProj s‖ * ‖u‖ := by
    simpa only [evenRealProj_coe, Submodule.norm_coe, one_mul] using
      (evenRealProj s).le_opNorm (u : H^{s}(ℝ))
  exact le_of_mul_le_mul_right hle hu

/-- Sharpness witness: for every `s : ℝ`, the odd real Gaussian `x ↦ x * exp (-x ^ 2)` belongs to
`H^s(ℝ)` but not to `evenRealSubmodule s`. -/
theorem exists_notMem_evenRealSubmodule_odd (s : ℝ) :
    ∃ u : H^{s}(ℝ), u ∉ evenRealSubmodule s := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let gOdd : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) g
  have htg : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hodd : ∀ x : ℝ, gOdd (-x) = -gOdd x := fun x ↦ by
    simp [gOdd, g, SchwartzMap.smulLeftCLM_apply_apply htg]
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM s 2 gOdd, fun hmem ↦ ?_⟩
  have hmem' := mem_evenRealSubmodule_iff.mp hmem
  have hFodd (ξ : ℝ) : 𝓕 gOdd (-ξ) = -𝓕 gOdd ξ := by
    rw [SchwartzMap.fourier_coe, ← fourier_comp_neg_schwartz gOdd ξ]
    have hfun : (fun x : ℝ ↦ gOdd (-x)) = fun x ↦ -gOdd x := funext hodd
    rw [hfun]; simp [Real.fourier_eq, integral_neg]
  have hae := weightedFourierEquiv_toBesselPotentialSpaceCLM s gOdd
  have hF0 : ((𝓕 gOdd : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hae, qmp_neg.ae_eq_comp hae, hmem'.2] with ξ h1 h2 h3
    simp only [weightedFourierEquiv_apply, Function.comp_apply, neg_sq] at h1 h2
    rw [h1, h2, hFodd ξ, mul_neg] at h3
    have hw : (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul : (2 : ℂ) * ((((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 gOdd ξ) = 0 := by
      linear_combination -h3
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left two_ne_zero)).resolve_left hw
  have hF_eq : (𝓕 gOdd : 𝓢(ℝ, ℂ)) = 0 :=
    SchwartzMap.ext (congrFun (((𝓕 gOdd).continuous.ae_eq_iff_eq volume continuous_zero).mp hF0))
  have hgOdd0 : gOdd = 0 := by simpa using congrArg (𝓕⁻ : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) hF_eq
  have hval := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 1) hgOdd0
  simp [gOdd, g, SchwartzMap.smulLeftCLM_apply_apply htg, Complex.exp_ne_zero] at hval

/-- Sharpness witness: for every `s : ℝ`, a purely imaginary nonzero even element `I • u` belongs
to `H^s(ℝ)` but not to `evenRealSubmodule s`. -/
theorem exists_notMem_evenRealSubmodule_im (s : ℝ) :
    ∃ u : H^{s}(ℝ), u ∉ evenRealSubmodule s := by
  let u := evenRealSchwartzToSpace s unitGaussianSchwartz
  refine ⟨Complex.I • (u : H^{s}(ℝ)), fun hmem ↦ ?_⟩
  have hmem' := mem_evenRealSubmodule_iff.mp hmem
  have hu' := mem_evenRealSubmodule_iff.mp u.property
  have hI : ((𝓕 (Complex.I • (u : H^{s}(ℝ))).toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] fun ξ ↦ Complex.I * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
    rw [toLp_smul, FourierTransform.fourier_smul]
    filter_upwards [Lp.coeFn_smul Complex.I (𝓕 (u : H^{s}(ℝ)).toLp)] with ξ hξ
    simpa [smul_eq_mul] using hξ
  have h0 : 𝓕 (u : H^{s}(ℝ)).toLp = 0 := Lp.ext <| by
    filter_upwards [hI, hmem'.1, hu'.1, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2 h3 h4
    rw [h1, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h2
    rw [h4]; exact Complex.ext h2 h3
  have hu0 : (u : H^{s}(ℝ)) = 0 := (weightedFourierEquiv s).injective <| by
    rw [weightedFourierEquiv_apply, h0, map_zero]
  exact evenRealSchwartzToSpace_unitGaussian_ne_zero s (Subtype.ext hu0)

/-! ### `C₀(ℝ, ℝ)` Sobolev embedding for `s > 1 / 2` and `C^k` regularity -/

private theorem exists_even_zeroAtInfty_ae_eq {s : ℝ} (hs : 1 / 2 < s) (u : EvenRealBesselSpace s) :
    ∃ g : C₀(ℝ, ℝ),
      ((evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (g x : ℂ) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hmem : MemSobolev s 2 ((inclusion hs0 (u : H^{s}(ℝ))).toLp : 𝓢'(ℝ, ℂ)) := by
    rw [← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
    exact (u : H^{s}(ℝ)).memSobolev_toDistr
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  obtain ⟨g, hg⟩ := hmem.exists_zeroAtInftyContinuousMap_ae_eq hdim
  have him : ∀ x : ℝ, (g x).im = 0 :=
    congrFun (((Complex.continuous_im.comp g.continuous).ae_eq_iff_eq
      volume continuous_zero).mp <| by
        filter_upwards [hg,
          ((mem_evenRealSubmodule_iff_ae_real_even hs0).mp u.property).1] with x h1 h2
        change (g x).im = 0; rw [← h1, h2])
  let gRe : C₀(ℝ, ℝ) :=
    ⟨⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩, by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp g.zero_at_infty'⟩
  refine ⟨gRe, hg.mono fun x hx ↦ ?_⟩
  change ((inclusion hs0 (u : H^{s}(ℝ))).toLp : ℝ → ℂ) x = (gRe x : ℂ)
  rw [hx]; exact Complex.ext (by simp [gRe]) (by simp [him x])

private theorem eq_of_toLp_ae_eq_c0 {s : ℝ} (hs : 1 / 2 < s) {u : EvenRealBesselSpace s}
    {g₁ g₂ : C₀(ℝ, ℝ)}
    (h₁ : ((evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (g₁ x : ℂ))
    (h₂ : ((evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (g₂ x : ℂ)) : g₁ = g₂ :=
  ZeroAtInftyContinuousMap.ext <| congrFun <|
    (g₁.continuous.ae_eq_iff_eq volume g₂.continuous).mp <| by
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      exact Complex.ofReal_injective (hx₁.symm.trans hx₂)

private def evenRealToC0Linear {s : ℝ} (hs : 1 / 2 < s) :
    EvenRealBesselSpace s →ₗ[ℝ] C₀(ℝ, ℝ) where
  toFun u := (exists_even_zeroAtInfty_ae_eq hs u).choose
  map_add' u v := eq_of_toLp_ae_eq_c0 hs (exists_even_zeroAtInfty_ae_eq hs (u + v)).choose_spec
    <| by
    have hadd := Lp.coeFn_add (evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp
      (evenRealInclusion (by linarith : (0 : ℝ) ≤ s) v : H^{0}(ℝ)).toLp
    filter_upwards [(exists_even_zeroAtInfty_ae_eq hs u).choose_spec,
      (exists_even_zeroAtInfty_ae_eq hs v).choose_spec, hadd] with x hu hv ha
    simp only [map_add, Submodule.coe_add, toLp_add]
    rw [ha, Pi.add_apply, hu, hv]; simp
  map_smul' c u := eq_of_toLp_ae_eq_c0 hs (exists_even_zeroAtInfty_ae_eq hs (c • u)).choose_spec
    <| by
    have hsmul := Lp.coeFn_smul (c : ℂ)
      (evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp
    have hcoe : (evenRealInclusion (by linarith : (0 : ℝ) ≤ s) (c • u) : H^{0}(ℝ)).toLp =
        (c : ℂ) • (evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp := by
      rw [map_smul]; rfl
    filter_upwards [(exists_even_zeroAtInfty_ae_eq hs u).choose_spec, hsmul] with x hu hs'
    rw [hcoe, hs', Pi.smul_apply, hu]; simp [smul_eq_mul]

private theorem exists_norm_evenRealToC0Linear_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ, ∀ u : EvenRealBesselSpace s, ‖evenRealToC0Linear hs u‖ ≤ C * ‖u‖ := by
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  obtain ⟨C, hC0, hC⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := ℝ) (F := ℂ) hdim
  refine ⟨C, fun u ↦ ?_⟩
  let g : C₀(ℝ, ℝ) := (exists_even_zeroAtInfty_ae_eq hs u).choose
  change ‖g‖ ≤ C * ‖u‖
  have hg := (exists_even_zeroAtInfty_ae_eq hs u).choose_spec
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hmem : MemSobolev s 2 ((inclusion hs0 (u : H^{s}(ℝ))).toLp : 𝓢'(ℝ, ℂ)) := by
    rw [← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
    exact (u : H^{s}(ℝ)).memSobolev_toDistr
  have hnorm : ‖hmem.toBesselPotentialSpace‖ = ‖u‖ := by
    have heq : hmem.toBesselPotentialSpace = (u : H^{s}(ℝ)) := BesselPotentialSpace.ext <| by
      rw [MemSobolev.toBesselPotentialSpace_toDistr,
        ← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
        ContinuousLinearMap.id_apply, toDistr_inclusion]
    rw [heq, Submodule.norm_coe]
  have hae_le : ∀ᵐ x ∂volume, ‖g x‖ ≤ C * ‖u‖ := by
    filter_upwards [hg, hC hmem] with x hx1 hx2
    rw [hnorm] at hx2
    have hx1' : ((inclusion hs0 (u : H^{s}(ℝ))).toLp : ℝ → ℂ) x = (g x : ℂ) := hx1
    rwa [hx1', Complex.norm_real] at hx2
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))).mpr fun x ↦ ?_
  have hopen : IsOpen {y : ℝ | C * ‖u‖ < ‖g y‖} :=
    isOpen_lt continuous_const (Continuous.norm g.continuous)
  have hvol : volume {y : ℝ | C * ‖u‖ < ‖g y‖} = 0 := by
    rw [ae_iff] at hae_le; simpa only [not_le] using hae_le
  have hempty : {y : ℝ | C * ‖u‖ < ‖g y‖} = ∅ :=
    (hopen.measure_eq_zero_iff (μ := (volume : Measure ℝ))).mp hvol
  by_contra hlt; push Not at hlt; exact Set.notMem_empty x (hempty ▸ hlt)

/-- **Sobolev embedding `H_e^s(ℝ) →L[ℝ] C₀(ℝ, ℝ)`** for `s > 1 / 2`: sends `u` to its unique
continuous real-valued representative vanishing at infinity. -/
def evenRealToC0 {s : ℝ} (hs : 1 / 2 < s) : EvenRealBesselSpace s →L[ℝ] C₀(ℝ, ℝ) :=
  (evenRealToC0Linear hs).mkContinuous (exists_norm_evenRealToC0Linear_le hs).choose
    (exists_norm_evenRealToC0Linear_le hs).choose_spec

theorem coeFn_toLp_ae_eq_evenRealToC0 {s : ℝ} (hs : 1 / 2 < s) (u : EvenRealBesselSpace s) :
    ((evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (evenRealToC0 hs u x : ℂ) :=
  (exists_even_zeroAtInfty_ae_eq hs u).choose_spec

/-- The `C₀` representative of an element of `H_e^s(ℝ)` (`s > 1 / 2`) is even everywhere. -/
@[simp]
theorem evenRealToC0_neg {s : ℝ} (hs : 1 / 2 < s) (u : EvenRealBesselSpace s) (x : ℝ) :
    evenRealToC0 hs u (-x) = evenRealToC0 hs u x := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h1 := coeFn_toLp_ae_eq_evenRealToC0 hs u
  have hae : (fun y : ℝ ↦ evenRealToC0 hs u (-y)) =ᵐ[volume] fun y : ℝ ↦ evenRealToC0 hs u y := by
    filter_upwards [h1, qmp_neg.ae_eq_comp h1,
      ((mem_evenRealSubmodule_iff_ae_real_even hs0).mp u.property).2] with y hy1 hy2 hy3
    simp only [coe_evenRealInclusion, Function.comp_apply] at hy1 hy2
    exact Complex.ofReal_injective (by rw [← hy2, hy3, hy1])
  exact congrFun (((evenRealToC0 hs u).continuous.comp continuous_neg).ae_eq_iff_eq
    volume (evenRealToC0 hs u).continuous |>.mp hae) x

theorem evenRealToC0_eq_iff {s : ℝ} (hs : 1 / 2 < s) (u : EvenRealBesselSpace s) (g : C₀(ℝ, ℝ)) :
    evenRealToC0 hs u = g ↔
      ((evenRealInclusion (by linarith : (0 : ℝ) ≤ s) u : H^{0}(ℝ)).toLp : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (g x : ℂ) :=
  ⟨fun h ↦ h ▸ coeFn_toLp_ae_eq_evenRealToC0 hs u,
    fun h ↦ eq_of_toLp_ae_eq_c0 hs (coeFn_toLp_ae_eq_evenRealToC0 hs u) h⟩

theorem evenRealToC0_injective {s : ℝ} (hs : 1 / 2 < s) :
    Function.Injective (evenRealToC0 hs) := fun u v huv ↦
  evenRealInclusion_injective (by linarith : (0 : ℝ) ≤ s) <| Subtype.ext <|
    BesselPotentialSpace.injective_toLp ℝ ℂ 0 2 <| Lp.ext <| by
      filter_upwards [coeFn_toLp_ae_eq_evenRealToC0 hs u,
        coeFn_toLp_ae_eq_evenRealToC0 hs v] with x hu hv
      rw [hu, hv, huv]

theorem evenRealToC0_evenRealInclusion {s₁ s₂ : ℝ} (hs : 1 / 2 < s₁) (h : s₁ ≤ s₂)
    (u : EvenRealBesselSpace s₂) :
    evenRealToC0 hs (evenRealInclusion h u) = evenRealToC0 (hs.trans_le h) u := by
  rw [evenRealToC0_eq_iff]
  simpa only [evenRealInclusion_comp] using coeFn_toLp_ae_eq_evenRealToC0 (hs.trans_le h) u

theorem evenRealToC0_schwartz {s : ℝ} (hs : 1 / 2 < s) (φ : evenRealSchwartzSubmodule) (x : ℝ) :
    evenRealToC0 hs (evenRealSchwartzToSpace s φ) x = ((φ : 𝓢(ℝ, ℂ)) x).re := by
  let g : C₀(ℝ, ℝ) :=
    ⟨⟨fun y ↦ ((φ : 𝓢(ℝ, ℂ)) y).re, Complex.continuous_re.comp (φ : 𝓢(ℝ, ℂ)).continuous⟩, by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp (φ : 𝓢(ℝ, ℂ)).toZeroAtInfty.zero_at_infty'⟩
  have heq : evenRealToC0 hs (evenRealSchwartzToSpace s φ) = g := by
    rw [evenRealToC0_eq_iff]
    have h0 : (evenRealInclusion (by linarith : (0 : ℝ) ≤ s)
        (evenRealSchwartzToSpace s φ) : H^{0}(ℝ)).toLp = (φ : 𝓢(ℝ, ℂ)).toLp 2 := by
      simp
    rw [h0]
    filter_upwards [(φ : 𝓢(ℝ, ℂ)).coeFn_toLp (p := 2) two_ne_zero] with y hy
    rw [hy]; exact Complex.ext (by simp [g]) (φ.property.1 y)
  exact congrArg (fun f : C₀(ℝ, ℝ) ↦ f x) heq

theorem norm_evenRealToC0_apply_le {s : ℝ} (hs : 1 / 2 < s) (u : EvenRealBesselSpace s) (x : ℝ) :
    |evenRealToC0 hs u x| ≤ ‖evenRealToC0 hs‖ * ‖u‖ := by
  have h1 : ‖evenRealToC0 hs u x‖ ≤ ‖evenRealToC0 hs u‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (evenRealToC0 hs u).toBCF x
  exact h1.trans ((evenRealToC0 hs).le_opNorm u)

/-- **Classical `C^k` regularity for `s > 1 / 2 + k`**: every `u ∈ H_e^s(ℝ)` has a `C^k` even real
representative. -/
theorem contDiff_evenRealToC0 {s : ℝ} {k : ℕ} (hs : 1 / 2 + (k : ℝ) < s)
    (u : EvenRealBesselSpace s) :
    ContDiff ℝ k (evenRealToC0 (by linarith [k.cast_nonneg (α := ℝ)] : 1 / 2 < s) u : ℝ → ℝ) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [k.cast_nonneg (α := ℝ)]
  have hmem : MemSobolev s 2 ((inclusion hs0 (u : H^{s}(ℝ))).toLp : 𝓢'(ℝ, ℂ)) := by
    rw [← (inclusion hs0 (u : H^{s}(ℝ))).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
    exact (u : H^{s}(ℝ)).memSobolev_toDistr
  have hf : (evenRealToC0 (by linarith [k.cast_nonneg (α := ℝ)] : 1 / 2 < s) u : ℝ → ℝ) ∈
      TemperedDistribution.realSobolevFunctions ℝ s 2 :=
    TemperedDistribution.mem_realSobolevFunctions_of_ae_eq_ofReal hmem
      (coeFn_toLp_ae_eq_evenRealToC0 _ u)
  have hdim : (Module.finrank ℝ ℝ : ℝ) + 2 * (k : ℝ) < 2 * s := by
    rw [Module.finrank_self]; push_cast; linarith
  exact TemperedDistribution.contDiff_of_mem_realSobolevFunctions hdim hf
    (evenRealToC0 _ u).continuous

end BesselPotentialSpace
