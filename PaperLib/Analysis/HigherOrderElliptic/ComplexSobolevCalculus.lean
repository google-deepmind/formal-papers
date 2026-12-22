/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.ComplexSobolev

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Sets.Opens

/-!
# Multi-Index Weak Derivatives, Cutoff Leibniz Formula, and Local Weak Derivatives

This module constructs multi-index weak partial derivatives `weakMultiDerivWkpL`,
`weakMultiDerivL`, and `weakMultiDeriv` on `ComplexWkp μ Ω p k`, establishes distributional
integration by parts `weakMultiDeriv_ibp`, proves the multi-index weak Leibniz formula for smooth
compactly supported cutoffs (`exists_mem_complexWkp0Submodule_toLp_ae_eq_mul`,
`weakMultiDeriv_cutoff_ae_eq`), and constructs glued local weak multi-index derivatives
`localWeakMultiDeriv` on `MemComplexWkpLoc`.

## Main declarations

* `HigherOrderElliptic.weakMultiDerivWkpL`, `HigherOrderElliptic.weakMultiDerivL`,
  `HigherOrderElliptic.weakMultiDeriv`, `HigherOrderElliptic.weakMultiDeriv_add_index`,
  `HigherOrderElliptic.weakMultiDeriv_contDiff_compat`, `HigherOrderElliptic.weakMultiDeriv_ibp`.
* `HigherOrderElliptic.exists_mem_complexWkp0Submodule_toLp_ae_eq_mul`,
  `HigherOrderElliptic.weakMultiDeriv_cutoff_ae_eq`,
  `HigherOrderElliptic.weakMultiDeriv_cutoff_split_ae_eq`.
* `HigherOrderElliptic.localWeakMultiDeriv`, `HigherOrderElliptic.localWeakMultiDeriv_ae_eq`,
  `HigherOrderElliptic.localWeakMultiDeriv_contDiff_compat`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

section WeakMultiDeriv

variable {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))} [μ.IsAddHaarMeasure]
  {Ω U : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma ae_eq_of_integral_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : E → F} (hf : LocallyIntegrableOn f Ω μ)
    (hg : LocallyIntegrableOn g Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, (φ x : ℝ) • f x ∂μ = ∫ x, (φ x : ℝ) • g x ∂μ) :
    f =ᵐ[μ.restrict Ω] g := by
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    fun φ hφ hφc hφs ↦ by
      let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
      have hi1 := Φ.integrable_smul hf
      have hi2 := Φ.integrable_smul hg
      have heq : (fun x ↦ φ x • (f - g) x) =
          fun x ↦ (Φ x • f x) - (Φ x • g x) := by funext x; simp [Φ, smul_sub]
      rw [heq, integral_sub hi1 hi2, sub_eq_zero.2 (h Φ)]
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

private lemma eq_of_integral_mul_coordinateDeriv_eq (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l.length)) (d : TauCeti.Wkp μ Ω p m)
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Wkp.value (m + l.length) w x * TauCeti.coordinateDeriv l (φ : _ → ℝ) x ∂μ =
        (-1 : ℝ) ^ l.length * ∫ x, Wkp.value m d x * φ x ∂μ) :
    d = weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w := by
  refine Wkp.ext m (Lp.ext (ae_eq_of_integral_mul_eq
    (Lp.locallyIntegrableOn _ Fact.out) (Lp.locallyIntegrableOn _ Fact.out) fun φ ↦ ?_))
  have hpow : ((-1 : ℝ) ^ l.length) ≠ 0 := by simp
  have h1 := (h φ).symm.trans (integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l m w φ)
  simpa only [smul_eq_mul, mul_comm (φ _ : ℝ) _] using mul_left_cancel₀ hpow h1

/-- Multi-index weak derivative on real Sobolev spaces `Wkp μ Ω p k →L[ℝ] Wkp μ Ω p (k - |α|)`. -/
def weakMultiDerivWkpL (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k) :
    TauCeti.Wkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p (k - MultiIndex.degree α) :=
  (weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α)).comp
    ((wkpCastOrder (μ := μ) (Ω := Ω) (p := p)
      (by rw [length_multiIndexCoordList, Nat.sub_add_cancel hα])).toLinearIsometry
        |>.toContinuousLinearMap)

theorem weakMultiDerivWkpL_apply (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (w : TauCeti.Wkp μ Ω p k) :
    weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) α hα w =
      weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α)
        (wkpCast w (by rw [length_multiIndexCoordList, Nat.sub_add_cancel hα])) := by
  simp [weakMultiDerivWkpL, wkpCast_def]

/-- Multi-index weak derivative on `ComplexWkp μ Ω p k →L[ℂ] ComplexWkp μ Ω p (k - |α|)`. -/
def weakMultiDerivL (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k) :
    ComplexWkp μ Ω p k →L[ℂ] ComplexWkp μ Ω p (k - MultiIndex.degree α) :=
  (weakMultiDerivWkpL α hα).complexify

/-- Weak multi-index derivative `D^α : W^{k, p}(Ω, μ; ℂ) →L[ℂ] L^p(Ω, μ; ℂ)` for `|α| ≤ k`. -/
def weakMultiDeriv (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k) :
    ComplexWkp μ Ω p k →L[ℂ] Lp ℂ p (μ.restrict Ω) :=
  ComplexWkp.toLp.comp (weakMultiDerivL α hα)

@[simp] theorem re_weakMultiDerivL (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp μ Ω p k) :
    (weakMultiDerivL α hα u).re = weakMultiDerivWkpL α hα u.re :=
  ContinuousLinearMap.complexify_apply_re _ _

@[simp] theorem im_weakMultiDerivL (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp μ Ω p k) :
    (weakMultiDerivL α hα u).im = weakMultiDerivWkpL α hα u.im :=
  ContinuousLinearMap.complexify_apply_im _ _

theorem norm_weakMultiDerivWkpL_value_le (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k) (w : TauCeti.Wkp μ Ω p k) :
    ‖Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα w)‖ ≤ ‖w‖ := by
  have hc : k = k - MultiIndex.degree α + (multiIndexCoordList α).length := by
    rw [length_multiIndexCoordList, Nat.sub_add_cancel hα]
  simpa [weakMultiDerivWkpL, LinearIsometryEquiv.norm_map] using
    norm_value_weakCoordDerivWkpAddL_le (multiIndexCoordList α) (k - MultiIndex.degree α)
      (wkpCastOrder (μ := μ) (Ω := Ω) (p := p) hc w)

theorem norm_weakMultiDeriv_le (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp μ Ω p k) :
    ‖weakMultiDeriv α hα u‖ ≤ 2 * ‖u‖ := by
  let L := Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p
  have hof : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  have hre : ‖L (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re))‖ ≤
      ‖u.re‖ :=
    (ContinuousLinearMap.norm_compLp_le Complex.ofRealCLM _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hof).trans
        (norm_weakMultiDerivWkpL_value_le α hα u.re))
  have him : ‖L (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im))‖ ≤
      ‖u.im‖ :=
    (ContinuousLinearMap.norm_compLp_le Complex.ofRealCLM _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hof).trans
        (norm_weakMultiDerivWkpL_value_le α hα u.im))
  have hdef : weakMultiDeriv α hα u =
      L (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re)) +
        Complex.I • L (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im)) := by
    simp [weakMultiDeriv, ComplexWkp.toLp_apply, L]
  rw [hdef]
  calc ‖L (Wkp.value _ (weakMultiDerivWkpL α hα u.re)) +
          Complex.I • L (Wkp.value _ (weakMultiDerivWkpL α hα u.im))‖
      ≤ ‖L (Wkp.value _ (weakMultiDerivWkpL α hα u.re))‖ +
          ‖Complex.I • L (Wkp.value _ (weakMultiDerivWkpL α hα u.im))‖ := norm_add_le _ _
    _ = ‖L (Wkp.value _ (weakMultiDerivWkpL α hα u.re))‖ +
          ‖L (Wkp.value _ (weakMultiDerivWkpL α hα u.im))‖ := by simp [norm_smul]
    _ ≤ ‖u.re‖ + ‖u.im‖ := add_le_add hre him
    _ ≤ ‖u‖ + ‖u‖ := add_le_add (TauCeti.Complexification.norm_re_le u)
        (TauCeti.Complexification.norm_im_le u)
    _ = 2 * ‖u‖ := by ring

/-- Integration by parts for `weakMultiDerivWkpL` against real test functions. -/
theorem integral_mul_coordMultiDeriv_weakMultiDerivWkpL (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k) (w : TauCeti.Wkp μ Ω p k) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Wkp.value k w x * coordMultiDeriv α (φ : _ → ℝ) x ∂μ =
      (-1 : ℝ) ^ MultiIndex.degree α *
        ∫ x, Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα w) x * φ x ∂μ := by
  have hc : k = k - MultiIndex.degree α + (multiIndexCoordList α).length := by
    rw [length_multiIndexCoordList, Nat.sub_add_cancel hα]
  have h1 := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL (multiIndexCoordList α)
    (k - MultiIndex.degree α) (wkpCast w hc) φ
  have hv : Wkp.value (k - MultiIndex.degree α + (multiIndexCoordList α).length)
      (wkpCast w hc) = Wkp.value k w := value_wkpCast w hc
  have hl : (-1 : ℝ) ^ (multiIndexCoordList α).length = (-1 : ℝ) ^ MultiIndex.degree α := by
    rw [length_multiIndexCoordList]
  have hweak : weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α)
      (wkpCast w hc) = weakMultiDerivWkpL α hα w := rfl
  rw [hv, hl, hweak] at h1
  exact h1

/-- Integration by parts for `weakMultiDeriv` against real test functions. -/
theorem weakMultiDeriv_ibp_real (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp μ Ω p k) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin N) → ℂ) x *
        ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x, (weakMultiDeriv α hα u : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ x : ℂ) ∂μ := by
  have hre := integral_mul_coordMultiDeriv_weakMultiDerivWkpL α hα u.re φ
  have him := integral_mul_coordMultiDeriv_weakMultiDerivWkpL α hα u.im φ
  let dφ : 𝓓(Ω, ℝ) := coordMultiDerivTest α φ
  have h1' : Integrable (fun x ↦ Wkp.value k u.re x * dφ x) μ := by
    have hfun : (fun x ↦ Wkp.value k u.re x * dφ x) = fun x ↦ dφ x • Wkp.value k u.re x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact dφ.integrable_smul (Lp.locallyIntegrableOn (Wkp.value k u.re) Fact.out)
  have h2' : Integrable (fun x ↦ Wkp.value k u.im x * dφ x) μ := by
    have hfun : (fun x ↦ Wkp.value k u.im x * dφ x) = fun x ↦ dφ x • Wkp.value k u.im x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact dφ.integrable_smul (Lp.locallyIntegrableOn (Wkp.value k u.im) Fact.out)
  have h3' : Integrable (fun x ↦
      Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x * φ x) μ := by
    have hfun : (fun x ↦ Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x *
        φ x) = fun x ↦ φ x • Wkp.value (k - MultiIndex.degree α)
          (weakMultiDerivWkpL α hα u.re) x := funext fun x ↦ mul_comm _ _
    rw [hfun]
    exact φ.integrable_smul (Lp.locallyIntegrableOn
      (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re)) Fact.out)
  have h4' : Integrable (fun x ↦
      Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x * φ x) μ := by
    have hfun : (fun x ↦ Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x *
        φ x) = fun x ↦ φ x • Wkp.value (k - MultiIndex.degree α)
          (weakMultiDerivWkpL α hα u.im) x := funext fun x ↦ mul_comm _ _
    rw [hfun]
    exact φ.integrable_smul (Lp.locallyIntegrableOn
      (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im)) Fact.out)
  have hl_re : Integrable (fun x ↦ (Wkp.value k u.re x : ℂ) * (dφ x : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      Complex.ofRealCLM.integrable_comp h1'
  have hl_im : Integrable (fun x ↦ Complex.I * ((Wkp.value k u.im x : ℂ) * (dφ x : ℂ))) μ :=
    Integrable.const_mul (by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp h2') _
  have hr_re : Integrable (fun x ↦
      (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x : ℂ) * (φ x : ℂ)) μ :=
    by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      Complex.ofRealCLM.integrable_comp h3'
  have hr_im : Integrable (fun x ↦ Complex.I *
      ((Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x : ℂ) *
        (φ x : ℂ))) μ :=
    Integrable.const_mul (by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp h4') _
  have hl_ae : (fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
        ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ))
      =ᵐ[μ] fun x ↦ (Wkp.value k u.re x : ℂ) * (dφ x : ℂ) +
        Complex.I * ((Wkp.value k u.im x : ℂ) * (dφ x : ℂ)) := by
    have hres := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (ComplexWkp.toLp_ae_eq u)
    filter_upwards [hres] with x hx
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [hx hxΩ]; simp only [dφ, coe_coordMultiDerivTest]; ring
    · have h0 : dφ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (dφ.tsupport_subset hm)
      have h0' : coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
        rw [coe_coordMultiDerivTest] at h0; exact h0
      simp [dφ, h0, h0']
  have hr_ae : (fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * (φ x : ℂ)) =ᵐ[μ]
      fun x ↦ (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x : ℂ) *
          (φ x : ℂ) +
        Complex.I * ((Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x : ℂ) *
          (φ x : ℂ)) := by
    have hres := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      (ComplexWkp.toLp_ae_eq (weakMultiDerivL α hα u))
    filter_upwards [hres] with x hx
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hw : (weakMultiDeriv α hα u : _ → ℂ) x =
          (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x : ℂ) +
            Complex.I *
              (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x : ℂ) :=
        by simpa [weakMultiDeriv] using hx hxΩ
      rw [hw]; ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm)
      simp [h0]
  rw [integral_congr_ae hl_ae, integral_congr_ae hr_ae, integral_add hl_re hl_im,
    integral_add hr_re hr_im, integral_const_mul, integral_const_mul]
  have hid : ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f μ),
      ∫ x, (f x : ℂ) ∂μ = Complex.ofReal (∫ x, f x ∂μ) := fun hf ↦
    Complex.ofRealCLM.integral_comp_comm hf
  have heq_l : ∫ x, (Wkp.value k u.re x : ℂ) * (dφ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value k u.re x * dφ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid h1'
  have heq_li : ∫ x, (Wkp.value k u.im x : ℂ) * (dφ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value k u.im x * dφ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid h2'
  have heq_r : ∫ x, (Wkp.value (k - MultiIndex.degree α)
        (weakMultiDerivWkpL α hα u.re) x : ℂ) * (φ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value (k - MultiIndex.degree α)
        (weakMultiDerivWkpL α hα u.re) x * φ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid h3'
  have heq_ri : ∫ x, (Wkp.value (k - MultiIndex.degree α)
        (weakMultiDerivWkpL α hα u.im) x : ℂ) * (φ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value (k - MultiIndex.degree α)
        (weakMultiDerivWkpL α hα u.im) x * φ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid h4'
  rw [heq_l, heq_li, heq_r, heq_ri]
  have hre' : ∫ x, Wkp.value k u.re x * dφ x ∂μ = (-1 : ℝ) ^ MultiIndex.degree α *
      ∫ x, Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) x * φ x ∂μ := hre
  have him' : ∫ x, Wkp.value k u.im x * dφ x ∂μ = (-1 : ℝ) ^ MultiIndex.degree α *
      ∫ x, Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) x * φ x ∂μ := him
  rw [hre', him']
  push_cast
  ring

/-- Integration by parts for `weakMultiDeriv` against complex test functions `𝓓(Ω, ℂ)`. -/
theorem weakMultiDeriv_ibp (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    (u : ComplexWkp μ Ω p k) (φ : 𝓓(Ω, ℂ)) :
    ∫ x, (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin N) → ℂ) x *
        coordMultiDeriv α (φ : _ → ℂ) x ∂μ =
      (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x, (weakMultiDeriv α hα u : EuclideanSpace ℝ (Fin N) → ℂ) x * φ x ∂μ := by
  let φre : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM φ
  let φim : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM φ
  have h1 := weakMultiDeriv_ibp_real α hα u φre
  have h2 := weakMultiDeriv_ibp_real α hα u φim
  have hsplit_l : (fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x * coordMultiDeriv α (φ : _ → ℂ) x) =
      fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
          ((coordMultiDeriv α (φre : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) +
        Complex.I * ((ComplexWkp.toLp u : _ → ℂ) x *
          ((coordMultiDeriv α (φim : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ)) := by
    funext x
    have hcd : coordMultiDeriv α (φ : _ → ℂ) x =
        ((coordMultiDeriv α (φre : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) +
          Complex.I * ((coordMultiDeriv α (φim : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) := by
      have hre' := coordMultiDeriv_re α (φ.contDiff.contDiffAt.of_le (by simp)) (x := x)
      have him' := coordMultiDeriv_im α (φ.contDiff.contDiffAt.of_le (by simp)) (x := x)
      have hreEq : (φre : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ (φ y).re := rfl
      have himEq : (φim : EuclideanSpace ℝ (Fin N) → ℝ) = fun y ↦ (φ y).im := rfl
      rw [hreEq, himEq, hre', him', mul_comm Complex.I _]
      exact (Complex.re_add_im _).symm
    rw [hcd]; ring
  have hsplit_r : (fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * φ x) =
      fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * (φre x : ℂ) +
        Complex.I * ((weakMultiDeriv α hα u : _ → ℂ) x * (φim x : ℂ)) := by
    funext x
    have hφ : φ x = (φre x : ℂ) + Complex.I * (φim x : ℂ) := by
      have hreEq : φre x = (φ x).re := rfl
      have himEq : φim x = (φ x).im := rfl
      rw [hreEq, himEq, mul_comm Complex.I _]
      exact (Complex.re_add_im (φ x)).symm
    rw [hφ]; ring
  let dφre : 𝓓(Ω, ℝ) := coordMultiDerivTest α φre
  let dφim : 𝓓(Ω, ℝ) := coordMultiDerivTest α φim
  have hi_l1 : Integrable (fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
      ((coordMultiDeriv α (φre : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ)) μ := by
    have hi := dφre.integrable_smul (Lp.locallyIntegrableOn (ComplexWkp.toLp u) Fact.out)
    have hfun : (fun x ↦ dφre x • (ComplexWkp.toLp u : _ → ℂ) x) =
        fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
          ((coordMultiDeriv α (φre : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) := by
      funext x
      rw [Complex.real_smul, mul_comm]
      rfl
    rwa [← hfun]
  have hi_l2 : Integrable (fun x ↦ Complex.I * ((ComplexWkp.toLp u : _ → ℂ) x *
      ((coordMultiDeriv α (φim : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ))) μ := by
    refine Integrable.const_mul ?_ _
    have hi := dφim.integrable_smul (Lp.locallyIntegrableOn (ComplexWkp.toLp u) Fact.out)
    have hfun : (fun x ↦ dφim x • (ComplexWkp.toLp u : _ → ℂ) x) =
        fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
          ((coordMultiDeriv α (φim : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) := by
      funext x
      rw [Complex.real_smul, mul_comm]
      rfl
    rwa [← hfun]
  have hi_r1 : Integrable (fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * (φre x : ℂ)) μ := by
    have hi := φre.integrable_smul (Lp.locallyIntegrableOn (weakMultiDeriv α hα u) Fact.out)
    have hfun : (fun x ↦ φre x • (weakMultiDeriv α hα u : _ → ℂ) x) =
        fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * (φre x : ℂ) := by
      funext x; rw [Complex.real_smul, mul_comm]
    rwa [← hfun]
  have hi_r2 : Integrable (fun x ↦ Complex.I *
      ((weakMultiDeriv α hα u : _ → ℂ) x * (φim x : ℂ))) μ := by
    refine Integrable.const_mul ?_ _
    have hi := φim.integrable_smul (Lp.locallyIntegrableOn (weakMultiDeriv α hα u) Fact.out)
    have hfun : (fun x ↦ φim x • (weakMultiDeriv α hα u : _ → ℂ) x) =
        fun x ↦ (weakMultiDeriv α hα u : _ → ℂ) x * (φim x : ℂ) := by
      funext x; rw [Complex.real_smul, mul_comm]
    rwa [← hfun]
  rw [hsplit_l, hsplit_r, integral_add hi_l1 hi_l2, integral_add hi_r1 hi_r2,
    integral_const_mul, integral_const_mul, h1, h2]
  ring

theorem weakMultiDeriv_eq_iff_integral (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k) (u : ComplexWkp μ Ω p k) (g : Lp ℂ p (μ.restrict Ω)) :
    g = weakMultiDeriv α hα u ↔
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x, (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin N) → ℂ) x *
            ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ =
          (-1 : ℂ) ^ MultiIndex.degree α *
            ∫ x, (g : EuclideanSpace ℝ (Fin N) → ℂ) x * (φ x : ℂ) ∂μ := by
  refine ⟨fun h φ ↦ h ▸ weakMultiDeriv_ibp_real α hα u φ, fun h ↦ Lp.ext ?_⟩
  refine ae_eq_of_integral_mul_eq (Lp.locallyIntegrableOn g Fact.out)
    (Lp.locallyIntegrableOn _ Fact.out) fun φ ↦ ?_
  have hpow : ((-1 : ℂ) ^ MultiIndex.degree α) ≠ 0 := by simp
  have heq := (h φ).symm.trans (weakMultiDeriv_ibp_real α hα u φ)
  simpa only [Complex.real_smul, mul_comm (φ _ : ℂ) _] using mul_left_cancel₀ hpow heq

@[simp] theorem weakMultiDeriv_zero (k : ℕ) (u : ComplexWkp μ Ω p k) :
    weakMultiDeriv (0 : MultiIndex N) (by simp) u = ComplexWkp.toLp u := by
  symm; rw [weakMultiDeriv_eq_iff_integral]; intro φ; simp

theorem weakMultiDeriv_lowerOrder {m k : ℕ} (α : MultiIndex N) (hm : MultiIndex.degree α ≤ m)
    (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    weakMultiDeriv α hm (ComplexWkp.lowerOrderLe hmk u) =
      weakMultiDeriv α (hm.trans hmk) u := by
  symm; rw [weakMultiDeriv_eq_iff_integral]; intro φ
  have h := weakMultiDeriv_ibp_real α (hm.trans hmk) u φ
  rw [← ComplexWkp.toLp_lowerOrderLe hmk u] at h
  exact h

theorem weakMultiDeriv_add_index (α β : MultiIndex N) {k : ℕ}
    (hab : MultiIndex.degree (α + β) ≤ k)
    (hb : MultiIndex.degree β ≤ k :=
      (by rw [MultiIndex.degree_add] at hab; omega))
    (ha : MultiIndex.degree α ≤ k - MultiIndex.degree β :=
      (by rw [MultiIndex.degree_add] at hab; omega))
    (u : ComplexWkp μ Ω p k) :
    weakMultiDeriv (α + β) hab u = weakMultiDeriv α ha (weakMultiDerivL β hb u) := by
  symm
  rw [weakMultiDeriv_eq_iff_integral]
  intro φ
  let dφ := coordMultiDerivTest α φ
  have h1 := weakMultiDeriv_ibp_real α ha (weakMultiDerivL β hb u) φ
  have h2 := weakMultiDeriv_ibp_real β hb u dφ
  have hcd : coordMultiDeriv β (dφ : EuclideanSpace ℝ (Fin N) → ℝ) =
      coordMultiDeriv (α + β) (φ : EuclideanSpace ℝ (Fin N) → ℝ) := by
    funext x
    simpa [dφ, add_comm β α] using
      (coordMultiDeriv_add_index β α (φ.contDiff.contDiffAt.of_le (by simp))).symm
  have h2' : ∫ x, (ComplexWkp.toLp u : _ → ℂ) x *
      ((coordMultiDeriv (α + β) (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ =
      (-1 : ℂ) ^ MultiIndex.degree β *
        ∫ x, (ComplexWkp.toLp (weakMultiDerivL β hb u) : _ → ℂ) x *
          ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ := by
    rw [← hcd]
    exact h2
  change ∫ x, (ComplexWkp.toLp (weakMultiDerivL β hb u) : _ → ℂ) x *
      ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ =
    (-1 : ℂ) ^ MultiIndex.degree α *
      ∫ x, (weakMultiDeriv α ha (weakMultiDerivL β hb u) : _ → ℂ) x * (φ x : ℂ) ∂μ at h1
  rw [h2', h1, MultiIndex.degree_add α β, pow_add]
  ring

private lemma re_complexCastOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) (u : ComplexWkp μ Ω p k₁) :
    (ComplexWkp.castOrder h u).re = wkpCast u.re h := by
  subst h
  exact Wkp.ext k₁ (Lp.ext (by rw [value_wkpCast]; rfl))

private lemma im_complexCastOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) (u : ComplexWkp μ Ω p k₁) :
    (ComplexWkp.castOrder h u).im = wkpCast u.im h := by
  subst h
  exact Wkp.ext k₁ (Lp.ext (by rw [value_wkpCast]; rfl))

theorem weakMultiDeriv_single_one (i : Fin N) {k : ℕ} (hk : 1 ≤ k)
    (u : ComplexWkp μ Ω p k) :
    weakMultiDeriv (Pi.single i 1) (by simpa [MultiIndex.degree_single] using hk) u =
      ComplexWkp.toLp (weakLineDerivComplexWkpL (k - 1) (EuclideanSpace.single i 1)
        (ComplexWkp.castOrder (by omega) u)) := by
  symm
  rw [weakMultiDeriv_eq_iff_integral]
  intro φ
  have hpow : MultiIndex.degree (Pi.single i 1 : MultiIndex N) = 1 := MultiIndex.degree_single i 1
  rw [hpow, pow_one]
  have hibp_re := (hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p)
    (EuclideanSpace.single i 1)
    (wkpCast u.re (by omega : k = k - 1 + 1))).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hibp_im := (hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p)
    (EuclideanSpace.single i 1)
    (wkpCast u.im (by omega : k = k - 1 + 1))).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hc_re : (ComplexWkp.castOrder (by omega : k = k - 1 + 1) u).re =
      wkpCast u.re (by omega : k = k - 1 + 1) :=
    re_complexCastOrder (by omega : k = k - 1 + 1) u
  have hc_im : (ComplexWkp.castOrder (by omega : k = k - 1 + 1) u).im =
      wkpCast u.im (by omega : k = k - 1 + 1) :=
    im_complexCastOrder (by omega : k = k - 1 + 1) u
  let dφ : 𝓓(Ω, ℝ) := coordMultiDerivTest (Pi.single i 1) φ
  have hdφ : ∀ x, dφ x = lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) := fun x ↦ by
    have hld := ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      (v := EuclideanSpace.single i 1)).symm
    rw [coe_coordMultiDerivTest, coordMultiDeriv_single_one, hld]
  have hid : ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f μ),
      ∫ x, (f x : ℂ) ∂μ = Complex.ofReal (∫ x, f x ∂μ) := fun hf ↦
    Complex.ofRealCLM.integral_comp_comm hf
  have hl_ae : (fun x ↦ (ComplexWkp.toLp u : _ → ℂ) x *
      ((coordMultiDeriv (Pi.single i 1) (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ)) =ᵐ[μ]
      fun x ↦ (Wkp.value k u.re x : ℂ) * (dφ x : ℂ) +
        Complex.I * ((Wkp.value k u.im x : ℂ) * (dφ x : ℂ)) := by
    have hres := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (ComplexWkp.toLp_ae_eq u)
    filter_upwards [hres] with x hx
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [hx hxΩ]; simp only [dφ, coe_coordMultiDerivTest]; ring
    · have h0 : dφ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (dφ.tsupport_subset hm)
      have h0' : coordMultiDeriv (Pi.single i 1)
          (φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
        rw [coe_coordMultiDerivTest] at h0; exact h0
      simp [dφ, h0, h0']
  have hr_ae : (fun x ↦ (ComplexWkp.toLp (weakLineDerivComplexWkpL (k - 1)
      (EuclideanSpace.single i 1) (ComplexWkp.castOrder (by omega) u)) : _ → ℂ) x * (φ x : ℂ))
      =ᵐ[μ] fun x ↦
        (Wkp.value (k - 1) (weakLineDerivWkpL (k - 1) (EuclideanSpace.single i 1)
          (wkpCast u.re (by omega : k = k - 1 + 1))) x : ℂ) * (φ x : ℂ) +
        Complex.I * ((Wkp.value (k - 1) (weakLineDerivWkpL (k - 1) (EuclideanSpace.single i 1)
          (wkpCast u.im (by omega : k = k - 1 + 1))) x : ℂ) * (φ x : ℂ)) := by
    have hres := (ae_restrict_iff' Ω.isOpen.measurableSet).1
      (ComplexWkp.toLp_ae_eq (weakLineDerivComplexWkpL (k - 1)
        (EuclideanSpace.single i 1) (ComplexWkp.castOrder (by omega) u)))
    filter_upwards [hres] with x hx
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [hx hxΩ]
      have hr : (weakLineDerivComplexWkpL (μ := μ) (Ω := Ω) (p := p) (k - 1)
          (EuclideanSpace.single i 1) (ComplexWkp.castOrder (by omega : k = k - 1 + 1) u)).re =
          weakLineDerivWkpL (k - 1) (EuclideanSpace.single i 1)
            (wkpCast u.re (by omega : k = k - 1 + 1)) := by
        rw [re_weakLineDerivComplexWkpL, hc_re]
      have hi : (weakLineDerivComplexWkpL (μ := μ) (Ω := Ω) (p := p) (k - 1)
          (EuclideanSpace.single i 1) (ComplexWkp.castOrder (by omega : k = k - 1 + 1) u)).im =
          weakLineDerivWkpL (k - 1) (EuclideanSpace.single i 1)
            (wkpCast u.im (by omega : k = k - 1 + 1)) := by
        rw [im_weakLineDerivComplexWkpL, hc_im]
      rw [hr, hi]
      ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm)
      simp [h0]
  have hl1 : Integrable (fun x ↦ Wkp.value k u.re x * dφ x) μ := by
    have hfun : (fun x ↦ Wkp.value k u.re x * dφ x) = fun x ↦ dφ x • Wkp.value k u.re x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact dφ.integrable_smul (Lp.locallyIntegrableOn _ Fact.out)
  have hl2 : Integrable (fun x ↦ Wkp.value k u.im x * dφ x) μ := by
    have hfun : (fun x ↦ Wkp.value k u.im x * dφ x) = fun x ↦ dφ x • Wkp.value k u.im x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact dφ.integrable_smul (Lp.locallyIntegrableOn _ Fact.out)
  have hr1 : Integrable (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
      (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x * φ x) μ := by
    have hfun : (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x * φ x) =
        fun x ↦ φ x • Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
          (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact φ.integrable_smul (Lp.locallyIntegrableOn _ Fact.out)
  have hr2 : Integrable (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
      (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x * φ x) μ := by
    have hfun : (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x * φ x) =
        fun x ↦ φ x • Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
          (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun]; exact φ.integrable_smul (Lp.locallyIntegrableOn _ Fact.out)
  have hl1' : Integrable (fun x ↦ (Wkp.value k u.re x : ℂ) * (dφ x : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      Complex.ofRealCLM.integrable_comp hl1
  have hl2' : Integrable (fun x ↦ Complex.I * ((Wkp.value k u.im x : ℂ) * (dφ x : ℂ))) μ :=
    Integrable.const_mul (by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp hl2) _
  have hr1' : Integrable (fun x ↦ (Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
      (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x : ℂ) *
      (φ x : ℂ)) μ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      Complex.ofRealCLM.integrable_comp hr1
  have hr2' : Integrable (fun x ↦ Complex.I * ((Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
      (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x : ℂ) *
      (φ x : ℂ))) μ :=
    Integrable.const_mul (by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
        Complex.ofRealCLM.integrable_comp hr2) _
  rw [integral_congr_ae hl_ae, integral_congr_ae hr_ae,
    integral_add hl1' hl2', integral_add hr1' hr2',
    integral_const_mul, integral_const_mul]
  have ha1 : ∫ x, (Wkp.value k u.re x : ℂ) * (dφ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value k u.re x * dφ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid hl1
  have ha2 : ∫ x, (Wkp.value k u.im x : ℂ) * (dφ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value k u.im x * dφ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid hl2
  have hb1 : ∫ x, (Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1)
        (wkpCast u.re (by omega : k = k - 1 + 1))) x : ℂ) * (φ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1)
        (wkpCast u.re (by omega : k = k - 1 + 1))) x * φ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid hr1
  have hb2 : ∫ x, (Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1)
        (wkpCast u.im (by omega : k = k - 1 + 1))) x : ℂ) * (φ x : ℂ) ∂μ =
      Complex.ofReal (∫ x, Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1)
        (wkpCast u.im (by omega : k = k - 1 + 1))) x * φ x ∂μ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hid hr2
  rw [ha1, ha2, hb1, hb2]
  have heq_re : ∫ x, Wkp.value k u.re x * dφ x ∂μ =
      -∫ x, Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x * φ x ∂μ := by
    have hfun1 : (fun x ↦ Wkp.value k u.re x * dφ x) =
        fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) •
          Wkp.value (k - 1 + 1) (wkpCast u.re (by omega : k = k - 1 + 1)) x := by
      funext x; rw [hdφ x, value_wkpCast, smul_eq_mul, mul_comm]
    have hfun2 : (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x * φ x) =
        fun x ↦ φ x • Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
          (EuclideanSpace.single i 1) (wkpCast u.re (by omega : k = k - 1 + 1))) x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun1, hfun2]
    exact hibp_re
  have heq_im : ∫ x, Wkp.value k u.im x * dφ x ∂μ =
      -∫ x, Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x * φ x ∂μ := by
    have hfun1 : (fun x ↦ Wkp.value k u.im x * dφ x) =
        fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) •
          Wkp.value (k - 1 + 1) (wkpCast u.im (by omega : k = k - 1 + 1)) x := by
      funext x; rw [hdφ x, value_wkpCast, smul_eq_mul, mul_comm]
    have hfun2 : (fun x ↦ Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
        (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x * φ x) =
        fun x ↦ φ x • Wkp.value (k - 1) (weakLineDerivWkpL (k - 1)
          (EuclideanSpace.single i 1) (wkpCast u.im (by omega : k = k - 1 + 1))) x :=
      funext fun x ↦ mul_comm _ _
    rw [hfun1, hfun2]
    exact hibp_im
  rw [heq_re, heq_im]
  push_cast
  ring

theorem weakMultiDeriv_contDiff_compat (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k) (u : ComplexWkp μ Ω p k)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : ContDiffOn ℝ k f Ω)
    (huf : (ComplexWkp.toLp u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω] f) :
    (weakMultiDeriv α hα u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω]
      coordMultiDeriv α f := by
  refine ae_eq_of_integral_mul_eq (Lp.locallyIntegrableOn _ Fact.out)
    ((contDiffOn_coordMultiDeriv (k := 0) Ω.isOpen hf α
      (by simpa using hα)).continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet) fun φ ↦ ?_
  have hpow : ((-1 : ℂ) ^ MultiIndex.degree α) ≠ 0 := by simp
  have hibp := weakMultiDeriv_ibp_real α hα u φ
  have hcl := integral_mul_coordMultiDeriv_eq (μ := μ) α (hf.of_le (by norm_cast))
    (TestFunction.postcompCLM Complex.ofRealCLM φ)
  have hlhs : ∫ x, (ComplexWkp.toLp u : _ → ℂ) x *
        ((coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x : ℝ) : ℂ) ∂μ =
      ∫ x, f x * coordMultiDeriv α (fun y ↦ (φ y : ℂ)) x ∂μ := by
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' Ω.isOpen.measurableSet).1 huf
    filter_upwards [hres] with x hx
    by_cases hxΩ : x ∈ (Ω : Set _)
    · rw [hx hxΩ, coordMultiDeriv_ofReal α (φ.contDiff.contDiffAt.of_le (by simp))]
    · have h0 : coordMultiDeriv α (φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ
          ((coordinateDeriv_hasCompactSupport_tsupport φ (multiIndexCoordList α)).2 hm)
      rw [coordMultiDeriv_ofReal α (φ.contDiff.contDiffAt.of_le (by simp))]
      simp [h0]
  have hofEq : (TestFunction.postcompCLM Complex.ofRealCLM φ : _ → ℂ) = fun y ↦ (φ y : ℂ) := rfl
  rw [hofEq] at hcl
  have heq := hibp.symm.trans (hlhs.trans hcl)
  simpa only [Complex.real_smul, mul_comm (φ _ : ℂ) _] using mul_left_cancel₀ hpow heq

theorem weakMultiDeriv_restrictL (hU : U ≤ Ω) (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k) (u : ComplexWkp μ Ω p k) :
    (weakMultiDeriv α hα (ComplexWkp.restrictL hU k u) :
        EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict U]
      weakMultiDeriv α hα u := by
  have hc : k = k - MultiIndex.degree α + (multiIndexCoordList α).length := by
    rw [length_multiIndexCoordList, Nat.sub_add_cancel hα]
  have hcast_eq : ∀ (w : TauCeti.Wkp μ Ω p k),
      wkpCast (Wkp.restrictL hU k w) hc =
        Wkp.restrictL hU (k - MultiIndex.degree α + (multiIndexCoordList α).length)
          (wkpCast w hc) := fun w ↦ by
    refine Wkp.ext _ (Lp.ext ?_)
    filter_upwards [Wkp.value_restrictL_ae hU _ (wkpCast w hc),
      Wkp.value_restrictL_ae hU k w] with x h1 h2
    rw [value_wkpCast] at h1 ⊢
    rw [h1, h2]
  have hre : Wkp.restrictL hU (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re) =
      weakMultiDerivWkpL α hα (Wkp.restrictL hU k u.re) := by
    dsimp only [weakMultiDerivWkpL, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
    change Wkp.restrictL hU (k - MultiIndex.degree α)
      (weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α) (wkpCast u.re hc)) =
      weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α)
        (wkpCast (Wkp.restrictL hU k u.re) hc)
    rw [weakCoordDerivWkpAddL_restrictL, hcast_eq]
  have him : Wkp.restrictL hU (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im) =
      weakMultiDerivWkpL α hα (Wkp.restrictL hU k u.im) := by
    dsimp only [weakMultiDerivWkpL, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
    change Wkp.restrictL hU (k - MultiIndex.degree α)
      (weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α) (wkpCast u.im hc)) =
      weakCoordDerivWkpAddL (multiIndexCoordList α) (k - MultiIndex.degree α)
        (wkpCast (Wkp.restrictL hU k u.im) hc)
    rw [weakCoordDerivWkpAddL_restrictL, hcast_eq]
  filter_upwards [ComplexWkp.toLp_ae_eq (weakMultiDerivL α hα (ComplexWkp.restrictL hU k u)),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
      (ComplexWkp.toLp_ae_eq (weakMultiDerivL α hα u)),
    Wkp.value_restrictL_ae hU (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.re),
    Wkp.value_restrictL_ae hU (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα u.im)]
    with x h1 h2 h3 h4
  simp only [weakMultiDeriv, ContinuousLinearMap.comp_apply, re_weakMultiDerivL,
    im_weakMultiDerivL, ComplexWkp.re_restrictL, ComplexWkp.im_restrictL] at h1 h2 ⊢
  rw [h1, h2, ← hre, ← him, h3, h4]

/-! ### Cutoff Existence and Multi-Index Weak Leibniz Rule -/

theorem exists_mem_complexWkp0Submodule_toLp_ae_eq_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hp : p ≠ ⊤) {η : E → ℝ}
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η) (hcpt : HasCompactSupport η) (hts : tsupport η ⊆ Ω)
    (k : ℕ) (u : ComplexWkp μ Ω p k) :
    ∃ v ∈ complexWkp0Submodule μ Ω p k,
      (ComplexWkp.toLp v : E → ℂ) =ᵐ[μ.restrict Ω] fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x := by
  obtain ⟨vre, hvre, hre_ae⟩ :=
    Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp hη hcpt hts k u.re
  obtain ⟨vim, hvim, him_ae⟩ :=
    Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp hη hcpt hts k u.im
  refine ⟨⟨vre, vim⟩, ⟨hvre, hvim⟩, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (⟨vre, vim⟩ : ComplexWkp μ Ω p k),
    ComplexWkp.toLp_ae_eq u, hre_ae, him_ae] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  push_cast
  ring

private lemma hasWeakLineDerivOn_weakMultiDerivWkpL_single_add
    {k : ℕ} (i : Fin N) (α : MultiIndex N) (hα : MultiIndex.degree α + 1 ≤ k)
    (heα : MultiIndex.degree (Pi.single i 1 + α) ≤ k)
    (w : TauCeti.Wkp μ Ω p k) :
    HasWeakLineDerivOn μ Ω
      (Wkp.value (k - MultiIndex.degree α)
        ((weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) α (Nat.le_of_succ_le hα)) w))
      (Wkp.value (k - MultiIndex.degree (Pi.single i 1 + α))
        (DFunLike.coe
          (weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) (k := k) (Pi.single i 1 + α) heα) w))
      (EuclideanSpace.single i 1) := by
  have hperm : (multiIndexCoordList (Pi.single i 1 + α)).Perm (i :: multiIndexCoordList α) :=
    multiIndexCoordList_single_add_perm i α
  have hdeg : MultiIndex.degree (Pi.single i 1 + α) = MultiIndex.degree α + 1 := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
  let m := k - MultiIndex.degree (Pi.single i 1 + α)
  have hm1 : m + 1 = k - MultiIndex.degree α := by omega
  have hmc : k = m + (i :: multiIndexCoordList α).length := by
    simp only [m, List.length_cons, length_multiIndexCoordList]; omega
  let wcast : TauCeti.Wkp μ Ω p (m + (i :: multiIndexCoordList α).length) :=
    wkpCast w hmc
  have heq : weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) (Pi.single i 1 + α) heα w =
      weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) (i :: multiIndexCoordList α) m wcast := by
    rw [weakMultiDerivWkpL_apply, weakCoordDerivWkpAddL_perm hperm m]
    congr 1
    exact Wkp.ext _ (by simp [wcast, value_wkpCast])
  have hsub : weakCoordDerivWkpAddL (multiIndexCoordList α) (m + 1)
      (wkpCast wcast (Nat.succ_add m (multiIndexCoordList α).length).symm) =
      wkpCast (weakMultiDerivWkpL α (Nat.le_of_succ_le hα) w) hm1.symm := by
    symm
    refine eq_of_integral_mul_coordinateDeriv_eq (multiIndexCoordList α) (m + 1) _ _ fun φ ↦ ?_
    have h0 := integral_mul_coordMultiDeriv_weakMultiDerivWkpL α (Nat.le_of_succ_le hα) w φ
    have hval1 : Wkp.value ((m + 1) + (multiIndexCoordList α).length)
        (wkpCast wcast (Nat.succ_add m (multiIndexCoordList α).length).symm) =
        Wkp.value k w := by rw [value_wkpCast, value_wkpCast]
    have hval2 : Wkp.value (m + 1)
        (wkpCast (weakMultiDerivWkpL α (Nat.le_of_succ_le hα) w) hm1.symm) =
        Wkp.value (k - MultiIndex.degree α)
          (weakMultiDerivWkpL α (Nat.le_of_succ_le hα) w) :=
      value_wkpCast _ hm1.symm
    have hpow : (-1 : ℝ) ^ (multiIndexCoordList α).length = (-1 : ℝ) ^ MultiIndex.degree α := by
      rw [length_multiIndexCoordList]
    rw [hval1, hval2, hpow, ← coordMultiDeriv_def]
    exact h0
  rw [heq]
  have hstep : weakCoordDerivWkpAddL (i :: multiIndexCoordList α) m wcast =
      weakLineDerivWkpL m (EuclideanSpace.single i 1)
        (weakCoordDerivWkpAddL (multiIndexCoordList α) (m + 1)
          (wkpCast wcast (Nat.succ_add m (multiIndexCoordList α).length).symm)) :=
    weakCoordDerivWkpAddL_cons i (multiIndexCoordList α) m wcast
  rw [hstep, hsub]
  simpa only [value_wkpCast] using
    hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p)
      (EuclideanSpace.single i 1)
      (wkpCast (weakMultiDerivWkpL α (Nat.le_of_succ_le hα) w) hm1.symm)

/-- Real multi-index weak Leibniz formula on `Wkp μ Ω p k` for a smooth factor `η`. -/
theorem weakMultiDerivWkpL_cutoff_ae_eq {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η) {k : ℕ} {w v : TauCeti.Wkp μ Ω p k}
    (hv : (Wkp.value k v : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ η x * Wkp.value k w x)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα v) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ.restrict Ω] fun x ↦
      ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) * coordMultiDeriv (α - β) η x *
        if hβ : MultiIndex.degree β ≤ k then
          Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
        else 0 := by
  have aux : ∀ (n : ℕ) (α : MultiIndex N), MultiIndex.degree α = n →
      ∀ hα : MultiIndex.degree α ≤ k,
      (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα v) :
          EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ.restrict Ω] fun x ↦
        ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) * coordMultiDeriv (α - β) η x *
          if hβ : MultiIndex.degree β ≤ k then
            Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
          else 0 := by
    intro n
    induction n with
    | zero =>
      intro α hn hα
      have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
      subst hα0
      have hid : ∀ (m : ℕ) (l : List (Fin N)) (hl : l = []) (hm : m = k)
          (z : TauCeti.Wkp μ Ω p (m + l.length)),
          Wkp.value m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m z) =
            Wkp.value k (wkpCast z (by subst hl hm; simp)) := by
        intro m l hl hm z
        subst hl hm
        rw [weakCoordDerivWkpAddL_nil, value_wkpCast]
        rfl
      have h0 : Wkp.value (k - MultiIndex.degree (0 : MultiIndex N))
          (weakMultiDerivWkpL (0 : MultiIndex N) hα v) = Wkp.value k v := by
        rw [weakMultiDerivWkpL_apply, hid (k - MultiIndex.degree (0 : MultiIndex N))
          (multiIndexCoordList (0 : MultiIndex N)) (multiIndexCoordList_zero N) (by simp) _,
          value_wkpCast, value_wkpCast]
      have hw0 : Wkp.value (k - MultiIndex.degree (0 : MultiIndex N))
          (weakMultiDerivWkpL (0 : MultiIndex N) hα w) = Wkp.value k w := by
        rw [weakMultiDerivWkpL_apply, hid (k - MultiIndex.degree (0 : MultiIndex N))
          (multiIndexCoordList (0 : MultiIndex N)) (multiIndexCoordList_zero N) (by simp) _,
          value_wkpCast, value_wkpCast]
      filter_upwards [hv] with x hx
      simp only [MultiIndex.iicFinset_zero, Finset.sum_singleton, MultiIndex.choose_self,
        Nat.cast_one, one_mul, show (0 - 0 : MultiIndex N) = 0 from funext fun _ ↦ rfl,
        coordMultiDeriv_zero]
      split_ifs
      rw [h0, hw0]
      exact hx
    | succ n ih =>
      intro α hn hα
      have hα_ne : α ≠ 0 := by intro h; subst h; simp at hn
      have ⟨i, _⟩ : ∃ i : Fin N, 0 < α i := by
        by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
      let e : MultiIndex N := Pi.single i 1
      let α' : MultiIndex N := α - e
      have hα_eq : α = e + α' := by
        ext j; by_cases hji : j = i
        · subst hji; simp [α', e]; omega
        · simp [α', e, hji]
      have hα'_deg : MultiIndex.degree α' = n := by
        have h := congrArg MultiIndex.degree hα_eq
        rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
      have hα'le : MultiIndex.degree α' + 1 ≤ k := by omega
      have hih := ih α' hα'_deg (Nat.le_of_succ_le hα'le)
      have hweak_v : HasWeakLineDerivOn μ Ω
          (Wkp.value (k - MultiIndex.degree α')
            (weakMultiDerivWkpL α' (Nat.le_of_succ_le hα'le) v))
          (Wkp.value (k - MultiIndex.degree α) (weakMultiDerivWkpL α hα v))
          (EuclideanSpace.single i 1) := by
        have hαeq' : MultiIndex.degree (e + α') ≤ k := by rw [← hα_eq]; exact hα
        have hv_eq : Wkp.value (k - MultiIndex.degree α)
            (weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) α hα v) =
            Wkp.value (k - MultiIndex.degree (e + α'))
              (weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) (e + α') hαeq' v) := by
          have hgen : ∀ (β : MultiIndex N) (hβ : MultiIndex.degree β ≤ k) (hba : β = α),
              Wkp.value (k - MultiIndex.degree α)
                (weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) α hα v) =
                Wkp.value (k - MultiIndex.degree β)
                  (weakMultiDerivWkpL (μ := μ) (Ω := Ω) (p := p) β hβ v) := by
            intro β hβ hba; subst hba; rfl
          exact hgen (e + α') hαeq' hα_eq.symm
        rw [hv_eq]
        exact hasWeakLineDerivOn_weakMultiDerivWkpL_single_add i α' hα'le hαeq' v
      have hweak_sum : HasWeakLineDerivOn μ Ω
          (fun x ↦ ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : ℝ) *
            coordMultiDeriv (α' - β) η x *
            if hβ : MultiIndex.degree β ≤ k then
              Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
            else 0)
          (fun x ↦ ∑ γ ∈ MultiIndex.iicFinset α, (α.choose γ : ℝ) *
            coordMultiDeriv (α - γ) η x *
            if hγ : MultiIndex.degree γ ≤ k then
              Wkp.value (k - MultiIndex.degree γ) (weakMultiDerivWkpL γ hγ w) x
            else 0)
          (EuclideanSpace.single i 1) := by
        have hterm : ∀ β ∈ MultiIndex.iicFinset α',
            HasWeakLineDerivOn μ Ω
              (fun x ↦ (α'.choose β : ℝ) * coordMultiDeriv (α' - β) η x *
                if hβ : MultiIndex.degree β ≤ k then
                  Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
                else 0)
              (fun x ↦ (α'.choose β : ℝ) *
                (coordMultiDeriv (α' - β) η x *
                  (if heβ : MultiIndex.degree (e + β) ≤ k then
                    Wkp.value (k - MultiIndex.degree (e + β))
                      (weakMultiDerivWkpL (e + β) heβ w) x
                  else 0) +
                 coordMultiDeriv (e + α' - β) η x *
                  (if hβ : MultiIndex.degree β ≤ k then
                    Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
                  else 0)))
              (EuclideanSpace.single i 1) := by
          intro β hβmem
          have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβmem
          have hβdeg : MultiIndex.degree β ≤ MultiIndex.degree α' :=
            Finset.sum_le_sum fun j _ ↦ hβle j
          have hβk : MultiIndex.degree β + 1 ≤ k := by omega
          have heβk : MultiIndex.degree (e + β) ≤ k := by
            rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]; exact hβk
          have hbase :=
            (hasWeakLineDerivOn_weakMultiDerivWkpL_single_add i β hβk heβk w).contDiff_smul
              (contDiff_coordMultiDeriv hη (α' - β))
          have hsmul := hbase.const_smul (α'.choose β : ℝ)
          refine (hsmul.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
            (Eventually.of_forall fun x ↦ ?_)
          · simp [Nat.le_of_succ_le hβk, smul_eq_mul, mul_assoc]
          · have hfd : fderiv ℝ (coordMultiDeriv (α' - β) η) x (EuclideanSpace.single i 1) =
                coordMultiDeriv (e + α' - β) η x := by
              rw [← coordMultiDeriv_single_add i (α' - β) ((hη.contDiffAt).of_le (by simp))]
              congr 1
              ext j
              have hβj : β j ≤ α' j := hβle j
              change (Pi.single i (1 : ℕ) : MultiIndex N) j + (α' j - β j) =
                ((Pi.single i (1 : ℕ) : MultiIndex N) j + α' j) - β j
              simp only [Pi.single_apply]
              split_ifs <;> omega
            simp only [Nat.le_of_succ_le hβk, ↓reduceDIte, heβk, Pi.smul_apply, smul_eq_mul]
            rw [hfd]
        refine (HasWeakLineDerivOn.sum (MultiIndex.iicFinset α') hterm).congr_ae_deriv
          (Eventually.of_forall fun x ↦ ?_)
        · let Ffn : MultiIndex N → ℝ := fun γ ↦ coordMultiDeriv (e + α' - γ) η x *
            if hγ : MultiIndex.degree γ ≤ k then
              Wkp.value (k - MultiIndex.degree γ) (weakMultiDerivWkpL γ hγ w) x
            else 0
          have heq1 :
              ∑ β ∈ MultiIndex.iicFinset α', (α'.choose β : ℝ) *
                (coordMultiDeriv (α' - β) η x *
                  (if heβ : MultiIndex.degree (e + β) ≤ k then
                    Wkp.value (k - MultiIndex.degree (e + β))
                      (weakMultiDerivWkpL (e + β) heβ w) x
                  else 0) +
                 coordMultiDeriv (e + α' - β) η x *
                  (if hβ : MultiIndex.degree β ≤ k then
                    Wkp.value (k - MultiIndex.degree β) (weakMultiDerivWkpL β hβ w) x
                  else 0)) =
              ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn (e + β) +
                ∑ β ∈ MultiIndex.iicFinset α', α'.choose β • Ffn β := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun β hβmem ↦ ?_
            have hβle : β ≤ α' := MultiIndex.mem_iicFinset_iff.mp hβmem
            have hβdeg : MultiIndex.degree β ≤ MultiIndex.degree α' :=
              Finset.sum_le_sum fun j _ ↦ hβle j
            have heβk : MultiIndex.degree (e + β) ≤ k := by
              rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
            have hsub : e + α' - (e + β) = α' - β := by
              ext j; simp only [Pi.add_apply, Pi.sub_apply]; omega
            simp only [Ffn, hsub, heβk, ↓reduceDIte, show MultiIndex.degree β ≤ k by omega,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, mul_add]
          dsimp only
          rw [heq1, sum_iicFinset_single_add i α' Ffn, ← hα_eq]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp [Ffn, hα_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, mul_assoc]
      exact hweak_v.ae_eq (hweak_sum.congr_ae hih.symm)
  exact aux (MultiIndex.degree α) α rfl hα

/-- Multi-index weak Leibniz formula for `weakMultiDeriv` under a smooth cutoff `η`. -/
theorem weakMultiDeriv_cutoff_ae_eq {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η) {k : ℕ} {u v : ComplexWkp μ Ω p k}
    (hv : (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω]
      fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    (weakMultiDeriv α hα v : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω] fun x ↦
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℂ) * ((coordMultiDeriv (α - β) η x : ℝ) : ℂ) *
          if hβ : MultiIndex.degree β ≤ k then
            (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x
          else 0 := by
  have hv_re : (Wkp.value k v.re : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ η x * Wkp.value k u.re x := by
    filter_upwards [ComplexWkp.toLp_ae_eq v, ComplexWkp.toLp_ae_eq u, hv] with x h1 h2 h3
    simpa [h1, h2] using congrArg Complex.re h3
  have hv_im : (Wkp.value k v.im : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ η x * Wkp.value k u.im x := by
    filter_upwards [ComplexWkp.toLp_ae_eq v, ComplexWkp.toLp_ae_eq u, hv] with x h1 h2 h3
    simpa [h1, h2] using congrArg Complex.im h3
  have hre := weakMultiDerivWkpL_cutoff_ae_eq hη hv_re α hα
  have him := weakMultiDerivWkpL_cutoff_ae_eq hη hv_im α hα
  have hall : ∀ᵐ x ∂μ.restrict Ω, ∀ β : ↑(MultiIndex.iicFinset α),
      ∀ hβ : MultiIndex.degree β.val ≤ k,
        (weakMultiDeriv β.val hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x =
          (Wkp.value (k - MultiIndex.degree β.val) (weakMultiDerivWkpL β.val hβ u.re) x : ℂ) +
            Complex.I * (Wkp.value (k - MultiIndex.degree β.val)
              (weakMultiDerivWkpL β.val hβ u.im) x : ℂ) := by
    refine ae_all_iff.2 fun β ↦ ?_
    by_cases hβ : MultiIndex.degree β.val ≤ k
    · filter_upwards [ComplexWkp.toLp_ae_eq (weakMultiDerivL β.val hβ u)] with x hx _
      simpa [weakMultiDeriv] using hx
    · exact Eventually.of_forall fun x hβ' ↦ absurd hβ' hβ
  filter_upwards [ComplexWkp.toLp_ae_eq (weakMultiDerivL α hα v), hre, him, hall]
    with x hvx hxre hxim hβs
  change (ComplexWkp.toLp (weakMultiDerivL α hα v) : _ → ℂ) x = _
  rw [hvx]
  simp only [re_weakMultiDerivL, im_weakMultiDerivL]
  rw [hxre, hxim]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβmem ↦ ?_
  have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβmem
  have hβ : MultiIndex.degree β ≤ k :=
    (Finset.sum_le_sum fun j _ ↦ hβle j).trans hα
  simp only [hβ, ↓reduceDIte, hβs ⟨β, hβmem⟩ hβ]
  ring

theorem weakMultiDeriv_cutoff_split_ae_eq {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ (∞ : ℕ∞ω) η) {k : ℕ} {u v : ComplexWkp μ Ω p k}
    (hv : (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω]
      fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    (weakMultiDeriv α hα v : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[μ.restrict Ω] fun x ↦
      (η x : ℂ) * (weakMultiDeriv α hα u : EuclideanSpace ℝ (Fin N) → ℂ) x +
        ∑ β ∈ (MultiIndex.iicFinset α).erase α,
          (α.choose β : ℂ) * ((coordMultiDeriv (α - β) η x : ℝ) : ℂ) *
            if hβ : MultiIndex.degree β ≤ k then
              (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x
            else 0 := by
  filter_upwards [weakMultiDeriv_cutoff_ae_eq hη hv α hα] with x hx
  rw [hx, ← Finset.add_sum_erase _ _ (MultiIndex.self_mem_iicFinset α)]
  simp [hα, show α - α = 0 from funext fun _ ↦ Nat.sub_self _]

/-! ### Local Weak Multi-Index Derivatives -/

private lemma exists_localWeakMultiDeriv_data {k : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℂ)
    (hu : MemComplexWkpLoc Ω p k u) (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℂ,
      ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
        ∀ w : ComplexWkp volume U p k,
          (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict U] u →
            g =ᵐ[volume.restrict U] weakMultiDeriv α hα w := by
  classical
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty
  · let Cov := {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω}
    have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) = ⋃ V : Cov, (V.val : Set _) := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
        have hcb : Metric.closedBall x (r / 2) ⊆ Ω :=
          (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
        exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
          isCompactlyContained_ball hcb⟩, Metric.mem_ball_self (half_pos hr)⟩
      · obtain ⟨V, hxV⟩ := Set.mem_iUnion.1 hx
        exact V.property.le hxV
    obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun V : Cov ↦ (V.val : Set (EuclideanSpace ℝ (Fin N)))) (fun V ↦ V.val.isOpen)
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      rw [hcov, ← hTu] at hx
      obtain ⟨V, hVT, _⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨V, hVT⟩
    have : Nonempty T := ⟨⟨hTne.some, hTne.some_mem⟩⟩
    have : Countable T := hTc.to_subtype
    obtain ⟨seq, hseq⟩ := exists_surjective_nat T
    let V : ℕ → Cov := fun n ↦ (seq n).val
    let w : ∀ n : ℕ, ComplexWkp volume (V n).val p k := fun n ↦ (hu (V n).val (V n).property).choose
    have hw : ∀ n : ℕ, (ComplexWkp.toLp (w n) : _ → ℂ) =ᵐ[volume.restrict (V n).val] u :=
      fun n ↦ (hu (V n).val (V n).property).choose_spec
    let a : ℕ → EuclideanSpace ℝ (Fin N) → ℂ := fun n ↦ weakMultiDeriv α hα (w n)
    have hcompat : ∀ m n : ℕ, a m =ᵐ[volume.restrict ((V m).val ∩ (V n).val : Set _)] a n := by
      intro m n
      have hWm : ComplexWkp.restrictL (inf_le_left : (V m).val ⊓ (V n).val ≤ (V m).val) k (w m) =
          ComplexWkp.restrictL (inf_le_right : (V m).val ⊓ (V n).val ≤ (V n).val) k (w n) := by
        apply ComplexWkp.toLp_injective
        apply Lp.ext
        exact ((ComplexWkp.toLp_restrictL_ae (inf_le_left : (V m).val ⊓ (V n).val ≤ (V m).val) k
            (w m)).trans
          (ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.2 (inf_le_left : (V m).val ⊓ (V n).val ≤
                (V m).val)) (hw m))).trans
          (((ComplexWkp.toLp_restrictL_ae (inf_le_right : (V m).val ⊓ (V n).val ≤ (V n).val) k
              (w n)).trans
            (ae_restrict_of_ae_restrict_of_subset
              (SetLike.coe_subset_coe.2 (inf_le_right : (V m).val ⊓ (V n).val ≤ (V n).val))
              (hw n))).symm)
      have h1 := weakMultiDeriv_restrictL (U := (V m).val ⊓ (V n).val) inf_le_left α hα (w m)
      have h2 := weakMultiDeriv_restrictL (U := (V m).val ⊓ (V n).val) inf_le_right α hα (w n)
      rw [hWm] at h1
      exact h1.symm.trans h2
    obtain ⟨g, hg⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
      (fun n ↦ (V n).val.isOpen.measurableSet) hcompat
    refine ⟨g, fun U hU wU hwU ↦ ?_⟩
    have hUcov : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆
        ⋃ n : ℕ, ((V n).val : Set (EuclideanSpace ℝ (Fin N))) := by
      intro x hx
      have hxΩ : x ∈ (Ω : Set _) := hU.le hx
      rw [hcov, ← hTu] at hxΩ
      obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.1 hxΩ
      obtain ⟨n, hn⟩ := hseq ⟨s, hsT⟩
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      change x ∈ ((seq n).val.val : Set (EuclideanSpace ℝ (Fin N)))
      rw [congrArg Subtype.val hn]
      exact hxs
    refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (fun n ↦ (U ⊓ (V n).val).isOpen)
      (fun x hx ↦ let ⟨n, hn⟩ := Set.mem_iUnion.1 (hUcov hx); Set.mem_iUnion.2 ⟨n, hx, hn⟩)
      fun n ↦ ?_
    have heq_w : ComplexWkp.restrictL (inf_le_left : U ⊓ (V n).val ≤ U) k wU =
        ComplexWkp.restrictL (inf_le_right : U ⊓ (V n).val ≤ (V n).val) k (w n) := by
      apply ComplexWkp.toLp_injective
      apply Lp.ext
      exact ((ComplexWkp.toLp_restrictL_ae (inf_le_left : U ⊓ (V n).val ≤ U) k wU).trans
        (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 (inf_le_left : U ⊓ (V n).val ≤ U)) hwU)).trans
        (((ComplexWkp.toLp_restrictL_ae (inf_le_right : U ⊓ (V n).val ≤ (V n).val) k (w n)).trans
          (ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.2 (inf_le_right : U ⊓ (V n).val ≤ (V n).val)) (hw n))).symm)
    have h1 := weakMultiDeriv_restrictL (U := U ⊓ (V n).val)
      (inf_le_left : U ⊓ (V n).val ≤ U) α hα wU
    have h2 := weakMultiDeriv_restrictL (U := U ⊓ (V n).val)
      (inf_le_right : U ⊓ (V n).val ≤ (V n).val) α hα (w n)
    rw [heq_w] at h1
    have hgV : g =ᵐ[volume.restrict
        ((U : Set (EuclideanSpace ℝ (Fin N))) ∩ ((V n).val : Set (EuclideanSpace ℝ (Fin N))))]
        a n :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.inter_subset_right :
          (U : Set (EuclideanSpace ℝ (Fin N))) ∩ ((V n).val : Set (EuclideanSpace ℝ (Fin N))) ⊆
            ((V n).val : Set (EuclideanSpace ℝ (Fin N)))) (hg n)
    have h12 : a n =ᵐ[volume.restrict
        ((U : Set (EuclideanSpace ℝ (Fin N))) ∩ ((V n).val : Set (EuclideanSpace ℝ (Fin N))))]
        weakMultiDeriv α hα wU :=
      ae_restrict_of_ae_restrict_of_subset (by rw [Opens.coe_inf]) (h2.symm.trans h1)
    rw [Opens.coe_inf]
    exact hgV.trans h12
  · refine ⟨0, fun U hU wU _ ↦ ?_⟩
    have hUe : (U : Set (EuclideanSpace ℝ (Fin N))) = ∅ :=
      Set.eq_empty_of_subset_empty fun x hx ↦ hne ⟨x, hU.le hx⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ absurd (hUe ▸ hx) (Set.notMem_empty x)

/-- Glued local weak multi-index partial derivative `D^α_loc u` for `u ∈ W^{k, p}_loc(Ω; ℂ)`. -/
def localWeakMultiDeriv (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u) :
    EuclideanSpace ℝ (Fin N) → ℂ :=
  (exists_localWeakMultiDeriv_data Ω u hu α hα).choose

theorem localWeakMultiDeriv_ae_eq (α : MultiIndex N) {k : ℕ} (hα : MultiIndex.degree α ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u)
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : IsCompactlyContained U Ω)
    (w : ComplexWkp volume U p k)
    (hw : (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict U] u) :
    localWeakMultiDeriv α hα hu =ᵐ[volume.restrict U] weakMultiDeriv α hα w :=
  (exists_localWeakMultiDeriv_data Ω u hu α hα).choose_spec U hU w hw

theorem localWeakMultiDeriv_contDiff_compat (α : MultiIndex N) {k : ℕ}
    (hα : MultiIndex.degree α ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc Ω p k u) (hf : ContDiffOn ℝ k f Ω)
    (huf : u =ᵐ[volume.restrict (Ω : Set _)] f) :
    localWeakMultiDeriv α hα hu =ᵐ[volume.restrict (Ω : Set _)] coordMultiDeriv α f := by
  have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ⋃ V : {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω},
          (V.val : Set _) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
      exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
        isCompactlyContained_ball ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)⟩,
        Metric.mem_ball_self (half_pos hr)⟩
    · obtain ⟨V, hxV⟩ := Set.mem_iUnion.1 hx
      exact V.property.le hxV
  refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (fun V ↦ V.val.isOpen) hcov.subset fun V ↦ ?_
  obtain ⟨w, hw⟩ := hu V.val V.property
  have hw_f : (ComplexWkp.toLp w : _ → ℂ) =ᵐ[volume.restrict V.val] f :=
    hw.trans (ae_restrict_of_ae_restrict_of_subset V.property.le huf)
  exact (localWeakMultiDeriv_ae_eq α hα hu V.property w hw).trans
    (weakMultiDeriv_contDiff_compat α hα w (hf.mono V.property.le) hw_f)

end WeakMultiDeriv

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

variable {N : ℕ}

/-- Any nonempty open domain `Ω` admits a nonzero element of `W^{k, p}_0(Ω, μ; ℂ)` (hence also
satisfying `HasZeroDirichletTraceM m hmk` for all `m ≤ k`), built from a `ContDiffBump`. -/
theorem exists_ne_zero_mem_complexWkp0Submodule
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    ∃ u ∈ complexWkp0Submodule μ Ω p k,
      ComplexWkp.toLp u ≠ 0 ∧ ∀ (m : ℕ) (hmk : m ≤ k), HasZeroDirichletTraceM m hmk u := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hts : tsupport (b : _ → ℝ) ⊆ Ω := by
    have hcb : Metric.closedBall x₀ (r / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    simpa [b.tsupport_eq] using hcb
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hts⟩
  let u : ComplexWkp μ Ω p k := ComplexWkp.ofTestFunction k φ
  have hu0 : u ∈ complexWkp0Submodule μ Ω p k := by
    rw [mem_complexWkp0Submodule_iff, ComplexWkp.re_ofTestFunction, ComplexWkp.im_ofTestFunction]
    exact ⟨Wkp.ofTestFunctionₗ_mem_wkp0Submodule k φ, (TauCeti.wkp0Submodule μ Ω p k).zero_mem⟩
  refine ⟨u, hu0, fun hzero ↦ ?_, fun m hmk ↦
    hasZeroDirichletTraceM_of_mem_complexWkp0Submodule m hmk hu0⟩
  have hae : (ComplexWkp.toLp u : _ → ℂ) =ᵐ[μ.restrict Ω] fun x ↦ (φ x : ℂ) :=
    ComplexWkp.toLp_ofTestFunction_ae k φ
  have hzero_ae : (ComplexWkp.toLp u : _ → ℂ) =ᵐ[μ.restrict Ω] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero ℂ p (μ.restrict Ω)] with x hx
    rw [hzero, hx]
    rfl
  have hsub : Metric.ball x₀ (r / 4) ⊆ (Ω : Set _) :=
    (Metric.ball_subset_ball (by linarith)).trans hball
  have hball_ae : (fun x ↦ (φ x : ℂ)) =ᵐ[μ.restrict (Metric.ball x₀ (r / 4))] fun _ ↦ 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub (hae.symm.trans hzero_ae)
  have hzero_set : Metric.ball x₀ (r / 4) ⊆ {y | ¬ ((φ y : ℂ) = 0)} := fun y hy ↦ by
    have h1 : φ y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [h1]
  have hnull : μ (Metric.ball x₀ (r / 4)) = 0 := by
    have ha : ∀ᵐ y ∂μ.restrict (Metric.ball x₀ (r / 4)), (φ y : ℂ) = 0 := hball_ae
    rw [ae_iff] at ha
    have h0 := measure_mono_null hzero_set ha
    simpa [Measure.restrict_apply Metric.isOpen_ball.measurableSet] using h0
  exact (Metric.measure_ball_pos μ x₀ (by positivity)).ne' hnull

private lemma coordMultiDeriv_zero_fun (β : MultiIndex (N + 1)) :
    coordMultiDeriv β (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℂ) = 0 := by
  induction hn : MultiIndex.degree β generalizing β with
  | zero =>
    rw [MultiIndex.eq_zero_of_degree_eq_zero hn, coordMultiDeriv_zero]
  | succ n ih =>
    have hne : β ≠ 0 := fun h0 ↦ by simp [h0] at hn
    obtain ⟨j, _⟩ : ∃ j : Fin (N + 1), 0 < β j := by
      by_contra! h; exact hne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let β' := β - Pi.single j 1
    have hβeq : β = β' + Pi.single j 1 := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp [β']; omega
      · simp [β', hrj]
    have hdeg : MultiIndex.degree β' = n := by
      have h := congrArg MultiIndex.degree hβeq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h; omega
    have h0 : coordMultiDeriv (Pi.single j 1) (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℂ) = 0 :=
      funext fun z ↦ by simp [coordMultiDeriv_single_one]
    funext x
    have hzero_cd : ContDiffAt ℝ (MultiIndex.degree (β' + Pi.single j 1))
        (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℂ) x := contDiff_const.contDiffAt
    change coordMultiDeriv β (0 : EuclideanSpace ℝ (Fin (N + 1)) → ℂ) x = 0
    rw [hβeq, coordMultiDeriv_add_index β' (Pi.single j 1) (by simpa [hβeq] using hzero_cd),
      h0, ih β' hdeg]
    rfl

private lemma coordMultiDeriv_affine_const (α : MultiIndex (N + 1))
    (hpos : 1 ≤ MultiIndex.degree α) :
    ∀ x y : EuclideanSpace ℝ (Fin (N + 1)),
      coordMultiDeriv α (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ (z 0 : ℂ) + Complex.I) x =
        coordMultiDeriv α (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ (z 0 : ℂ) + Complex.I) y := by
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℂ := fun z ↦ (z 0 : ℂ) + Complex.I
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) f :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).contDiff).add
      contDiff_const
  have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  obtain ⟨i, _⟩ : ∃ i : Fin (N + 1), 0 < α i := by
    by_contra! h; exact hne (funext fun j ↦ Nat.eq_zero_of_le_zero (h j))
  let α' := α - Pi.single i 1
  have hαeq : α = α' + Pi.single i 1 := by
    ext j; by_cases hji : j = i
    · subst hji; simp [α']; omega
    · simp [α', hji]
  have hfd : ∀ z, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y 0 : ℂ) + Complex.I) z =
      Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1))) := fun z ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y 0 : ℂ) + Complex.I)
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))) z :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).hasFDerivAt.add_const
        Complex.I
    exact h1.fderiv
  have h1 : coordMultiDeriv (Pi.single i 1) f = fun _ ↦ if i = 0 then (1 : ℂ) else 0 := by
    funext z
    rw [coordMultiDeriv_single_one, hfd z]
    by_cases hi0 : i = 0
    · subst hi0; simp [EuclideanSpace.proj]
    · simp [hi0, EuclideanSpace.proj]
  intro x y
  rw [hαeq, coordMultiDeriv_add_index α' (Pi.single i 1) ((hcd.contDiffAt).of_le (by simp)),
    coordMultiDeriv_add_index α' (Pi.single i 1) ((hcd.contDiffAt).of_le (by simp)), h1]
  by_cases hα'0 : α' = 0
  · simp [hα'0]
  · obtain ⟨j, _⟩ : ∃ j : Fin (N + 1), 0 < α' j := by
      by_contra! h; exact hα'0 (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let α'' := α' - Pi.single j 1
    have hα'eq : α' = α'' + Pi.single j 1 := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp [α'']; omega
      · simp [α'', hrj]
    have h0 : coordMultiDeriv (Pi.single j 1)
        (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ if i = 0 then (1 : ℂ) else 0) = 0 :=
      funext fun z ↦ by simp [coordMultiDeriv_single_one]
    rw [hα'eq, coordMultiDeriv_add_index α'' (Pi.single j 1) (contDiff_const.contDiffAt),
      coordMultiDeriv_add_index α'' (Pi.single j 1) (contDiff_const.contDiffAt), h0,
      coordMultiDeriv_zero_fun]
    rfl

/-- On `EuclideanSpace ℝ (Fin (N + 1))`, `x ↦ (x 0 : ℂ) + Complex.I` is a genuine nontrivial
member of `C^{k, γ}_loc(Ω; ℂ) ∩ W^{k, p}_loc(Ω; ℂ)` whose first coordinate local weak derivative
equals `1` almost everywhere on `Ω`. -/
theorem exists_mem_complexCkHolderLoc_and_memComplexWkpLoc_ne_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin (N + 1)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let f : EuclideanSpace ℝ (Fin (N + 1)) → ℂ := fun x ↦ (x 0 : ℂ) + Complex.I
    ∃ (hu : MemComplexWkpLoc Ω p (k + 1) f),
      MemComplexCkHolderLoc Ω k γ f ∧
      localWeakMultiDeriv (Pi.single 0 1 : MultiIndex (N + 1))
        (by simp : MultiIndex.degree (Pi.single 0 1 : MultiIndex (N + 1)) ≤ k + 1)
        hu =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ 1 := by
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℂ := fun x ↦ (x 0 : ℂ) + Complex.I
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) f :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).contDiff).add
      contDiff_const
  have hhol : MemComplexCkHolderLoc Ω k γ f := by
    refine ⟨hγ0, hγ1, f, EventuallyEq.rfl, (hcd.of_le (by simp)).contDiffOn,
      fun α hα K _ hKc ↦ ?_⟩
    by_cases hk : k = 0
    · subst hk
      have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hα
      subst hα0
      obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
      let Rnn : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
      have hbd : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ (2 * Rnn : ℝ≥0) := fun x hx y hy ↦ by
        have hxR : dist x 0 ≤ Rnn := (Metric.mem_closedBall.1 (hR hx)).trans (le_max_left _ _)
        have hyR : dist y 0 ≤ Rnn := (Metric.mem_closedBall.1 (hR hy)).trans (le_max_left _ _)
        rw [edist_dist]
        have htri : dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        rw [dist_comm 0 y] at htri
        have hle : dist x y ≤ ((2 * Rnn : ℝ≥0) : ℝ) := by push_cast; linarith
        exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
      have h1 : HolderOnWith 1 1 (coordMultiDeriv 0 f) K := by
        rw [coordMultiDeriv_zero]
        refine LipschitzOnWith.holderOnWith fun x _ y _ ↦ ?_
        simp only [ENNReal.coe_one, one_mul, edist_dist, f]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Complex.dist_eq, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real]
        exact (PiLp.norm_apply_le (x - y) 0).trans_eq (dist_eq_norm x y).symm
      exact ⟨_, h1.of_le hbd hγ1⟩
    · refine ⟨0, fun x _ y _ ↦ ?_⟩
      dsimp [f]
      rw [coordMultiDeriv_affine_const α (by omega) x y]
      simp
  have hhol1 : MemComplexCkHolderLoc Ω (k + 1) γ f :=
    ⟨hγ0, hγ1, f, EventuallyEq.rfl, (hcd.of_le (by simp)).contDiffOn,
      fun α hα K _ _ ↦ ⟨0, fun x _ y _ ↦ by
        dsimp [f]
        rw [coordMultiDeriv_affine_const α (by omega) x y]
        simp⟩⟩
  have hu : MemComplexWkpLoc Ω p (k + 1) f := hhol1.memComplexWkpLoc
  refine ⟨hu, hhol, ?_⟩
  have hcomp := localWeakMultiDeriv_contDiff_compat (Pi.single 0 1 : MultiIndex (N + 1))
    (by simp) hu ((hcd.of_le (by simp)).contDiffOn) EventuallyEq.rfl
  refine hcomp.trans (Eventually.of_forall fun x ↦ ?_)
  rw [coordMultiDeriv_single_one]
  have hL : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y 0 : ℂ) + Complex.I) x =
      Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1))) := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y 0 : ℂ) + Complex.I)
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))) x :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).hasFDerivAt.add_const
        Complex.I
    exact h1.fderiv
  simp [f, hL, EuclideanSpace.proj]

end NonVacuity

end HigherOrderElliptic
