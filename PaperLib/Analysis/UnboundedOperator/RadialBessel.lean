/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Minimal Radial Bessel Operators on `L²((0, ∞), r dr)`

Paper-independent operator setup, Liouville unitary equivalence, symmetry, and nonnegativity for
the minimal second-order radial Bessel differential operator
`h_0(σ) f(r) = -f''(r) - r⁻¹ f'(r) + (σ / r²) f(r)` on
`C_c^∞((0, ∞), ℂ) ⊂ L²((0, ∞), r dr; ℂ)` for real coupling `σ : ℝ`.

## Main declarations

* `MeasureTheory.radialWeightMeasure`, `MeasureTheory.radialWeightL2Isometry`,
  `MeasureTheory.ae_radialWeightMeasure_iff`, `MeasureTheory.memLp_radialWeightMeasure_iff`,
  `MeasureTheory.locallyIntegrableOn_mul_radialWeightMeasure`,
  `MeasureTheory.inner_radialWeightMeasure_eq`: weighted measure `r dr` on `(0, ∞)`, inner-product
  and local-integrability lemmas, and unitary Liouville equivalence
  `L²((0, ∞), r dr; ℂ) ≃ₗᵢ[ℂ] L²((0, ∞), dr; ℂ)`.
* `MeasureTheory.radialBesselPreOp`, `MeasureTheory.liouvilleBesselPreOp`: minimal radial Bessel
  and Liouville-transformed operators on `C_c^∞((0, ∞), ℂ)`, with
  `MeasureTheory.unitaryConj_radialBesselPreOp`, `MeasureTheory.radialBesselPreOp_denseDomain`,
  `MeasureTheory.radialBesselPreOp_isFormalAdjoint`, and
  `MeasureTheory.radialBesselPreOp_isNonnegative`.

## References

* Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G.
  Amorin, *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in
  curved space*, arXiv:1502.07151 (2015) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace LinearPMap Topology Real

namespace MeasureTheory

/-! ### 1. Weighted measure `r dr`, Liouville isometry, and minimal Bessel operator -/

private abbrev ioiOpen : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Weighted radial measure `r dr` on `(0, ∞)`. -/
def radialWeightMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r : ℝ ↦ ENNReal.ofReal r

/-- Definitional expansion of `MeasureTheory.radialWeightMeasure`. -/
theorem radialWeightMeasure_def :
    radialWeightMeasure =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r : ℝ ↦ ENNReal.ofReal r := by rfl

private lemma ae_pos_radialWeightBase : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r :=
  ae_restrict_mem measurableSet_Ioi

private lemma radialWeight_ac_base :
    radialWeightMeasure ≪ volume.restrict (Ioi (0 : ℝ)) :=
  withDensity_absolutelyContinuous _ _

private lemma base_ac_radialWeight :
    volume.restrict (Ioi (0 : ℝ)) ≪ radialWeightMeasure :=
  absolutelyContinuous_withDensity_ofReal measurable_id.aemeasurable ae_pos_radialWeightBase

/-- Almost-everywhere equivalence between `MeasureTheory.radialWeightMeasure` and Lebesgue
measure restricted to `(0, ∞)`. -/
theorem ae_radialWeightMeasure_iff {P : ℝ → Prop} :
    (∀ᵐ r ∂radialWeightMeasure, P r) ↔ ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P r :=
  ⟨fun h ↦ h.filter_mono base_ac_radialWeight.ae_le,
    fun h ↦ h.filter_mono radialWeight_ac_base.ae_le⟩

/-- `MeasureTheory.radialWeightMeasure` is finite on compact subsets of `ℝ`. -/
instance instIsFiniteMeasureOnCompactsRadialWeightMeasure :
    IsFiniteMeasureOnCompacts radialWeightMeasure := by
  refine ⟨fun K hK ↦ ?_⟩
  rcases eq_empty_or_nonempty K with rfl | _
  · simp
  · obtain ⟨R, hKR⟩ := hK.bddAbove
    set B : ℝ := max R 0
    have hle : radialWeightMeasure K ≤ ENNReal.ofReal B * volume K := by
      rw [radialWeightMeasure_def, withDensity_apply _ hK.measurableSet,
        Measure.restrict_restrict hK.measurableSet]
      calc ∫⁻ r in K ∩ Ioi 0, ENNReal.ofReal r ∂volume
          ≤ ∫⁻ _ in K ∩ Ioi 0, ENNReal.ofReal B ∂volume :=
            setLIntegral_mono' (hK.measurableSet.inter measurableSet_Ioi) fun r hr ↦
              ENNReal.ofReal_le_ofReal ((hKR hr.1).trans (le_max_left _ _))
        _ = ENNReal.ofReal B * volume (K ∩ Ioi 0) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal B * volume K :=
            mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- Unitary Liouville transform `U : L²((0, ∞), r dr; ℂ) ≃ₗᵢ[ℂ] L²((0, ∞), dr; ℂ)` given by
multiplication by `√r`. -/
def radialWeightL2Isometry :
    Lp ℂ 2 radialWeightMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  TauCeti.weightL2Isometry ℂ (volume.restrict (Ioi (0 : ℝ))) id
    ae_pos_radialWeightBase measurable_id.aemeasurable

/-- Forward almost-everywhere action of `MeasureTheory.radialWeightL2Isometry`. -/
theorem coeFn_radialWeightL2Isometry (f : Lp ℂ 2 radialWeightMeasure) :
    radialWeightL2Isometry f =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ √r • f r :=
  TauCeti.coeFn_weightL2Isometry ℂ (volume.restrict (Ioi (0 : ℝ))) id
    ae_pos_radialWeightBase measurable_id.aemeasurable f

/-- Inverse almost-everywhere action of `MeasureTheory.radialWeightL2Isometry`. -/
theorem coeFn_radialWeightL2Isometry_symm (g : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    radialWeightL2Isometry.symm g =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ ↦ (√r)⁻¹ • g r :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ (volume.restrict (Ioi (0 : ℝ))) id
    ae_pos_radialWeightBase measurable_id.aemeasurable g

private lemma radialWeight_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    ∫ r, F r ∂radialWeightMeasure = ∫ r in Ioi (0 : ℝ), r • F r := by
  have hfn : (fun r : ℝ ↦ ENNReal.ofReal r) = (fun r : ℝ ↦ ENNReal.ofReal (id r)) := rfl
  rw [radialWeightMeasure_def, hfn,
    integral_withDensity_eq_integral_toReal_smul measurable_id.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [id_eq, ENNReal.toReal_ofReal hr.le]

private lemma radialWeight_integrable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    Integrable F radialWeightMeasure ↔ IntegrableOn (fun r : ℝ ↦ r • F r) (Ioi (0 : ℝ)) := by
  have hfn : (fun r : ℝ ↦ ENNReal.ofReal r) = (fun r : ℝ ↦ ENNReal.ofReal (id r)) := rfl
  rw [radialWeightMeasure_def, hfn, integrable_withDensity_iff_integrable_smul'
    measurable_id.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_pos_radialWeightBase] with r (hr : 0 < r)
  rw [id_eq, ENNReal.toReal_ofReal hr.le]

/-- Equivalence between `MemLp f 2 radialWeightMeasure` and square-integrability of `r ‖f r‖²`
on `(0, ∞)`. -/
theorem memLp_radialWeightMeasure_iff {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp f 2 radialWeightMeasure ↔ IntegrableOn (fun r : ℝ ↦ r * ‖f r‖ ^ 2) (Ioi (0 : ℝ)) := by
  have hfn : (fun r : ℝ ↦ ENNReal.ofReal r) = (fun r : ℝ ↦ ENNReal.ofReal (id r)) := rfl
  have heq : eLpNorm f 2 radialWeightMeasure =
      eLpNorm (fun r : ℝ ↦ √r • f r) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [radialWeightMeasure_def, hfn]
    exact (TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (volume.restrict (Ioi (0 : ℝ))) id
      measurable_id.aemeasurable hf).symm
  have hsqrt_m : AEStronglyMeasurable (fun r : ℝ ↦ √r • f r) (volume.restrict (Ioi (0 : ℝ))) :=
    Real.continuous_sqrt.aestronglyMeasurable.smul hf
  have hmem : MemLp f 2 radialWeightMeasure ↔
      MemLp (fun r : ℝ ↦ √r • f r) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero, heq]
  rw [hmem, memLp_two_iff_integrable_sq_norm hsqrt_m]
  refine integrable_congr ?_
  filter_upwards [ae_pos_radialWeightBase] with r (hr : 0 < r)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr.le]

/-- Radial Bessel differential expression `-f''(r) - r⁻¹ f'(r) + (σ / r²) f(r)`. -/
def radialBesselDiffExpr (σ : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((σ : ℂ) / (r : ℂ) ^ 2) * f r

/-- Definitional expansion of `MeasureTheory.radialBesselDiffExpr`. -/
theorem radialBesselDiffExpr_def :
    radialBesselDiffExpr = fun (σ : ℝ) (f : ℝ → ℂ) (r : ℝ) ↦
      -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((σ : ℂ) / (r : ℂ) ^ 2) * f r := by rfl

/-- Evaluation formula for `MeasureTheory.radialBesselDiffExpr`. -/
@[simp]
theorem radialBesselDiffExpr_apply (σ : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    radialBesselDiffExpr σ f r =
      -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((σ : ℂ) / (r : ℂ) ^ 2) * f r := by rfl

/-- Liouville-transformed Schrödinger differential expression `-g''(r) + (μ / r²) g(r)`. -/
def liouvilleBesselDiffExpr (μ : ℝ) (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv g) r + ((μ : ℂ) / (r : ℂ) ^ 2) * g r

/-- Definitional expansion of `MeasureTheory.liouvilleBesselDiffExpr`. -/
theorem liouvilleBesselDiffExpr_def :
    liouvilleBesselDiffExpr = fun (μ : ℝ) (g : ℝ → ℂ) (r : ℝ) ↦
      -deriv (deriv g) r + ((μ : ℂ) / (r : ℂ) ^ 2) * g r := by rfl

/-- Evaluation formula for `MeasureTheory.liouvilleBesselDiffExpr`. -/
@[simp]
theorem liouvilleBesselDiffExpr_apply (μ : ℝ) (g : ℝ → ℂ) (r : ℝ) :
    liouvilleBesselDiffExpr μ g r = -deriv (deriv g) r + ((μ : ℂ) / (r : ℂ) ^ 2) * g r := by rfl

private lemma radialTest_exists_Ioo (φ : 𝓓(ioiOpen, ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Ioo a b := by
  have hc : IsCompact (tsupport φ) := φ.hasCompactSupport
  rcases eq_empty_or_nonempty (tsupport φ) with he | hne
  · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [he]⟩
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hc.exists_isMinOn hne continuousOn_id
    obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hc.exists_isMaxOn hne continuousOn_id
    have ha₀_pos : 0 < a₀ := φ.tsupport_subset ha₀_mem
    refine ⟨a₀ / 2, b₀ + 1, half_pos ha₀_pos, ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
    · linarith [show a₀ ≤ b₀ from ha₀_min hb₀_mem]
    · linarith [show a₀ ≤ r from ha₀_min hr]
    · linarith [show r ≤ b₀ from hb₀_max hr]

private lemma mul_testFunction_of_contDiffOn_Ioi {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (φ : 𝓓(ioiOpen, ℂ)) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ g r * φ r) ∧ HasCompactSupport (fun r : ℝ ↦ g r * φ r) ∧
      tsupport (fun r : ℝ ↦ g r * φ r) ⊆ ioiOpen := by
  have hts : tsupport (fun r : ℝ ↦ g r * φ r) ⊆ tsupport φ := tsupport_mul_subset_right
  have hsub : tsupport (fun r : ℝ ↦ g r * φ r) ⊆ ioiOpen := hts.trans φ.tsupport_subset
  refine ⟨contDiff_iff_contDiffAt.mpr fun r ↦ ?_, φ.hasCompactSupport.mul_left, hsub⟩
  by_cases hr : 0 < r
  · exact (hg.contDiffAt (isOpen_Ioi.mem_nhds hr)).mul φ.contDiff.contDiffAt
  · have hr_not : r ∉ tsupport φ := fun h ↦ hr (φ.tsupport_subset h)
    have hev : (fun s : ℝ ↦ g s * φ s) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hr_not] with s hs
      simp [hs]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

private lemma contDiff_testDeriv (φ : 𝓓(ioiOpen, ℂ)) : ContDiff ℝ ∞ (deriv φ) := by
  have heq : deriv φ = fun r : ℝ ↦ fderiv ℝ φ r 1 := by
    ext r; rw [fderiv_eq_smul_deriv, one_smul]
  rw [heq]
  exact ((φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)

private lemma tsupport_radialBesselDiffExpr_subset (σ : ℝ) (φ : 𝓓(ioiOpen, ℂ)) :
    tsupport (radialBesselDiffExpr σ φ) ⊆ tsupport φ := by
  intro r hr
  by_contra hr_not
  have h0 : (φ : ℝ → ℂ) =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp hr_not
  have h1 : deriv φ =ᶠ[𝓝 r] 0 := h0.deriv.trans (by simp)
  have h2 : deriv (deriv φ) =ᶠ[𝓝 r] 0 := h1.deriv.trans (by simp)
  have hev : radialBesselDiffExpr σ φ =ᶠ[𝓝 r] 0 := by
    filter_upwards [h0, h1, h2] with s hs0 hs1 hs2
    simp only [radialBesselDiffExpr_apply, hs0, hs1, hs2, Pi.zero_apply, neg_zero, mul_zero,
      sub_zero, add_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hr

private lemma tsupport_liouvilleBesselDiffExpr_subset (μ : ℝ) (ψ : 𝓓(ioiOpen, ℂ)) :
    tsupport (liouvilleBesselDiffExpr μ ψ) ⊆ tsupport ψ := by
  intro r hr
  by_contra hr_not
  have h0 : (ψ : ℝ → ℂ) =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp hr_not
  have h1 : deriv ψ =ᶠ[𝓝 r] 0 := h0.deriv.trans (by simp)
  have h2 : deriv (deriv ψ) =ᶠ[𝓝 r] 0 := h1.deriv.trans (by simp)
  have hev : liouvilleBesselDiffExpr μ ψ =ᶠ[𝓝 r] 0 := by
    filter_upwards [h0, h2] with s hs0 hs2
    simp only [liouvilleBesselDiffExpr_apply, hs0, hs2, Pi.zero_apply, neg_zero, mul_zero,
      add_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hr

private def radialBesselTestMap (σ : ℝ) (φ : 𝓓(ioiOpen, ℂ)) : 𝓓(ioiOpen, ℂ) :=
  let d1 : ℝ → ℂ := deriv φ
  let d2 : ℝ → ℂ := deriv d1
  let hd1 : ContDiff ℝ ∞ d1 := contDiff_testDeriv φ
  let hd2 : ContDiff ℝ ∞ d2 := by
    have heq : d2 = fun r : ℝ ↦ fderiv ℝ d1 r 1 := by
      ext r; rw [fderiv_eq_smul_deriv, one_smul]
    rw [heq]
    exact ((hd1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  let hinv : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (r : ℂ)⁻¹) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.contDiffOn.inv fun r (hr : 0 < r) ↦
      Complex.ofReal_ne_zero.mpr hr.ne'
  let hinv2 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (σ : ℂ) * ((r : ℂ) ^ 2)⁻¹) (Ioi 0) :=
    contDiff_const.contDiffOn.mul
      ((Complex.ofRealCLM.contDiff.contDiffOn.pow 2).inv fun r (hr : 0 < r) ↦
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))
  let hd1_test : 𝓓(ioiOpen, ℂ) :=
    ⟨d1, hd1, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      tsupport_deriv_subset, tsupport_deriv_subset.trans φ.tsupport_subset⟩
  have hm1 := mul_testFunction_of_contDiffOn_Ioi hinv hd1_test
  have hm2 := mul_testFunction_of_contDiffOn_Ioi hinv2 φ
  have hcd : ContDiff ℝ ∞ (radialBesselDiffExpr σ φ) := by
    have heq : radialBesselDiffExpr σ φ =
        fun r ↦ (-d2 r - (r : ℂ)⁻¹ * d1 r) + ((σ : ℂ) * ((r : ℂ) ^ 2)⁻¹) * φ r := by
      ext r; simp only [radialBesselDiffExpr_apply, div_eq_mul_inv, d1, d2]
    rw [heq]
    exact (hd2.neg.sub hm1.1).add hm2.1
  have hts : tsupport (radialBesselDiffExpr σ φ) ⊆ tsupport φ :=
    tsupport_radialBesselDiffExpr_subset σ φ
  ⟨radialBesselDiffExpr σ φ, hcd,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans φ.tsupport_subset⟩

private def liouvilleBesselTestMap (μ : ℝ) (ψ : 𝓓(ioiOpen, ℂ)) : 𝓓(ioiOpen, ℂ) :=
  let d1 : ℝ → ℂ := deriv ψ
  let d2 : ℝ → ℂ := deriv d1
  let hd1 : ContDiff ℝ ∞ d1 := contDiff_testDeriv ψ
  let hd2 : ContDiff ℝ ∞ d2 := by
    have heq : d2 = fun r : ℝ ↦ fderiv ℝ d1 r 1 := by
      ext r; rw [fderiv_eq_smul_deriv, one_smul]
    rw [heq]
    exact ((hd1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  let hinv2 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (μ : ℂ) * ((r : ℂ) ^ 2)⁻¹) (Ioi 0) :=
    contDiff_const.contDiffOn.mul
      ((Complex.ofRealCLM.contDiff.contDiffOn.pow 2).inv fun r (hr : 0 < r) ↦
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))
  have hm2 := mul_testFunction_of_contDiffOn_Ioi hinv2 ψ
  have hcd : ContDiff ℝ ∞ (liouvilleBesselDiffExpr μ ψ) := by
    have heq : liouvilleBesselDiffExpr μ ψ =
        fun r ↦ -d2 r + ((μ : ℂ) * ((r : ℂ) ^ 2)⁻¹) * ψ r := by
      ext r; simp only [liouvilleBesselDiffExpr_apply, div_eq_mul_inv, d1, d2]
    rw [heq]
    exact hd2.neg.add hm2.1
  have hts : tsupport (liouvilleBesselDiffExpr μ ψ) ⊆ tsupport ψ :=
    tsupport_liouvilleBesselDiffExpr_subset μ ψ
  ⟨liouvilleBesselDiffExpr μ ψ, hcd,
    ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ψ.tsupport_subset⟩

private lemma contDiffOn_ofReal_sqrt :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ (√r : ℂ)) (Ioi 0) := fun r (hr : 0 < r) ↦ by
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (√t : ℂ)) r := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.contDiffAt.comp r (Real.contDiffAt_sqrt (n := ∞) hr.ne')
  exact h1.contDiffWithinAt

private def sqrtMulTestMap (φ : 𝓓(ioiOpen, ℂ)) : 𝓓(ioiOpen, ℂ) :=
  have hm := mul_testFunction_of_contDiffOn_Ioi contDiffOn_ofReal_sqrt φ
  ⟨fun r ↦ (√r : ℂ) * φ r, hm.1, hm.2.1, hm.2.2⟩

private def invSqrtMulTestMap (ψ : 𝓓(ioiOpen, ℂ)) : 𝓓(ioiOpen, ℂ) :=
  have hg : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (√r : ℂ)⁻¹) (Ioi 0) :=
    contDiffOn_ofReal_sqrt.inv fun r (hr : 0 < r) ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hm := mul_testFunction_of_contDiffOn_Ioi hg ψ
  ⟨fun r ↦ (√r : ℂ)⁻¹ * ψ r, hm.1, hm.2.1, hm.2.2⟩

private lemma sqrtMulTestMap_invSqrtMulTestMap (ψ : 𝓓(ioiOpen, ℂ)) :
    sqrtMulTestMap (invSqrtMulTestMap ψ) = ψ := by
  ext r
  change (√r : ℂ) * ((√r : ℂ)⁻¹ * ψ r) = ψ r
  by_cases hr : 0 < r
  · rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'),
      one_mul]
  · have h0 : ψ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hr (ψ.tsupport_subset h)
    simp [h0]

private lemma invSqrtMulTestMap_sqrtMulTestMap (φ : 𝓓(ioiOpen, ℂ)) :
    invSqrtMulTestMap (sqrtMulTestMap φ) = φ := by
  ext r
  change (√r : ℂ)⁻¹ * ((√r : ℂ) * φ r) = φ r
  by_cases hr : 0 < r
  · rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'),
      one_mul]
  · have h0 : φ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h)
    simp [h0]

private lemma ambientToLp_radialWeight_injective :
    Function.Injective (TestFunction.ambientToLp (n := ⊤) (F := ℂ) (Ω := ioiOpen)
      ℂ 2 radialWeightMeasure) := by
  intro φ₁ φ₂ h
  have hae : (φ₁ : ℝ → ℂ) =ᵐ[radialWeightMeasure] (φ₂ : ℝ → ℂ) :=
    (TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := radialWeightMeasure) φ₁).symm.trans <|
      (Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 radialWeightMeasure ↦ ⇑u) h)).trans
        (TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := radialWeightMeasure) φ₂)
  have heq : EqOn (φ₁ : ℝ → ℂ) (φ₂ : ℝ → ℂ) (Ioi (0 : ℝ)) :=
    Measure.eqOn_open_of_ae_eq (ae_radialWeightMeasure_iff.mp hae) isOpen_Ioi
      φ₁.continuous.continuousOn φ₂.continuous.continuousOn
  ext r
  by_cases hr : 0 < r
  · exact heq hr
  · rw [image_eq_zero_of_notMem_tsupport fun h1 ↦ hr (φ₁.tsupport_subset h1),
      image_eq_zero_of_notMem_tsupport fun h2 ↦ hr (φ₂.tsupport_subset h2)]

private lemma ambientToLp_Ioi_injective :
    Function.Injective (TestFunction.ambientToLp (n := ⊤) (F := ℂ) (Ω := ioiOpen)
      ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) := by
  intro ψ₁ ψ₂ h
  have hae : (ψ₁ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] (ψ₂ : ℝ → ℂ) :=
    (TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2)
      (ν := volume.restrict (Ioi (0 : ℝ))) ψ₁).symm.trans <|
      (Filter.EventuallyEq.of_eq
        (congrArg (fun u : Lp ℂ 2 (volume.restrict (Ioi 0)) ↦ ⇑u) h)).trans
        (TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) ψ₂)
  have heq : EqOn (ψ₁ : ℝ → ℂ) (ψ₂ : ℝ → ℂ) (Ioi (0 : ℝ)) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
      ψ₁.continuous.continuousOn ψ₂.continuous.continuousOn
  ext r
  by_cases hr : 0 < r
  · exact heq hr
  · rw [image_eq_zero_of_notMem_tsupport fun h1 ↦ hr (ψ₁.tsupport_subset h1),
      image_eq_zero_of_notMem_tsupport fun h2 ↦ hr (ψ₂.tsupport_subset h2)]

private lemma radialBesselTestMap_add (σ : ℝ) (φ₁ φ₂ : 𝓓(ioiOpen, ℂ)) :
    radialBesselTestMap σ (φ₁ + φ₂) =
      radialBesselTestMap σ φ₁ + radialBesselTestMap σ φ₂ := by
  ext r
  change radialBesselDiffExpr σ ⇑(φ₁ + φ₂) r =
    radialBesselDiffExpr σ φ₁ r + radialBesselDiffExpr σ φ₂ r
  have hd : deriv (fun s ↦ φ₁ s + φ₂ s) = fun s ↦ deriv φ₁ s + deriv φ₂ s := funext fun s ↦
    deriv_add (φ₁.contDiff.differentiable (by simp) s) (φ₂.contDiff.differentiable (by simp) s)
  have hd2 : deriv (deriv (fun s ↦ φ₁ s + φ₂ s)) r =
      deriv (deriv φ₁) r + deriv (deriv φ₂) r := by
    rw [hd]
    exact deriv_add ((contDiff_testDeriv φ₁).differentiable (by simp) r)
      ((contDiff_testDeriv φ₂).differentiable (by simp) r)
  simp only [radialBesselDiffExpr_apply, FunLike.coe_add, Pi.add_apply]
  have h1 : deriv (⇑φ₁ + ⇑φ₂) r = deriv φ₁ r + deriv φ₂ r := congrFun hd r
  have h2 : deriv (deriv (⇑φ₁ + ⇑φ₂)) r = deriv (deriv φ₁) r + deriv (deriv φ₂) r := hd2
  rw [h1, h2]; ring

private lemma radialBesselTestMap_smul (σ : ℝ) (c : ℂ) (φ : 𝓓(ioiOpen, ℂ)) :
    radialBesselTestMap σ (c • φ) = c • radialBesselTestMap σ φ := by
  ext r
  change radialBesselDiffExpr σ ⇑(c • φ) r = c * radialBesselDiffExpr σ φ r
  have hd : deriv (fun s ↦ c * φ s) = fun s ↦ c * deriv φ s := funext fun s ↦
    deriv_const_mul c (φ.contDiff.differentiable (by simp) s)
  have hd2 : deriv (deriv (fun s ↦ c * φ s)) r = c * deriv (deriv φ) r := by
    rw [hd]
    exact deriv_const_mul c ((contDiff_testDeriv φ).differentiable (by simp) r)
  simp only [radialBesselDiffExpr_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : deriv (c • ⇑φ) r = c * deriv φ r := congrFun hd r
  have h2 : deriv (deriv (c • ⇑φ)) r = c * deriv (deriv φ) r := hd2
  rw [h1, h2]; ring

private lemma liouvilleBesselTestMap_add (μ : ℝ) (ψ₁ ψ₂ : 𝓓(ioiOpen, ℂ)) :
    liouvilleBesselTestMap μ (ψ₁ + ψ₂) =
      liouvilleBesselTestMap μ ψ₁ + liouvilleBesselTestMap μ ψ₂ := by
  ext r
  change liouvilleBesselDiffExpr μ ⇑(ψ₁ + ψ₂) r =
    liouvilleBesselDiffExpr μ ψ₁ r + liouvilleBesselDiffExpr μ ψ₂ r
  have hd : deriv (fun s ↦ ψ₁ s + ψ₂ s) = fun s ↦ deriv ψ₁ s + deriv ψ₂ s := funext fun s ↦
    deriv_add (ψ₁.contDiff.differentiable (by simp) s) (ψ₂.contDiff.differentiable (by simp) s)
  have hd2 : deriv (deriv (fun s ↦ ψ₁ s + ψ₂ s)) r =
      deriv (deriv ψ₁) r + deriv (deriv ψ₂) r := by
    rw [hd]
    exact deriv_add ((contDiff_testDeriv ψ₁).differentiable (by simp) r)
      ((contDiff_testDeriv ψ₂).differentiable (by simp) r)
  have h2 : deriv (deriv (⇑ψ₁ + ⇑ψ₂)) r = deriv (deriv ψ₁) r + deriv (deriv ψ₂) r := hd2
  simp only [liouvilleBesselDiffExpr_apply, FunLike.coe_add, Pi.add_apply, h2]; ring

private lemma liouvilleBesselTestMap_smul (μ : ℝ) (c : ℂ) (ψ : 𝓓(ioiOpen, ℂ)) :
    liouvilleBesselTestMap μ (c • ψ) = c • liouvilleBesselTestMap μ ψ := by
  ext r
  change liouvilleBesselDiffExpr μ ⇑(c • ψ) r = c * liouvilleBesselDiffExpr μ ψ r
  have hd : deriv (fun s ↦ c * ψ s) = fun s ↦ c * deriv ψ s := funext fun s ↦
    deriv_const_mul c (ψ.contDiff.differentiable (by simp) s)
  have hd2 : deriv (deriv (fun s ↦ c * ψ s)) r = c * deriv (deriv ψ) r := by
    rw [hd]
    exact deriv_const_mul c ((contDiff_testDeriv ψ).differentiable (by simp) r)
  have h2 : deriv (deriv (c • ⇑ψ)) r = c * deriv (deriv ψ) r := hd2
  simp only [liouvilleBesselDiffExpr_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    h2]
  ring

private def ambientToLpRadial :
    𝓓(ioiOpen, ℂ) →ₗ[ℂ] Lp ℂ 2 radialWeightMeasure :=
  (TestFunction.ambientToLp ℂ 2 radialWeightMeasure).toLinearMap

private lemma coeFn_ambientToLpRadial (φ : 𝓓(ioiOpen, ℂ)) :
    (ambientToLpRadial φ : ℝ → ℂ) =ᵐ[radialWeightMeasure] φ :=
  TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := radialWeightMeasure) φ

private def ambientToLpIoi :
    𝓓(ioiOpen, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))).toLinearMap

private lemma coeFn_ambientToLpIoi (ψ : 𝓓(ioiOpen, ℂ)) :
    (ambientToLpIoi ψ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] ψ :=
  TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) ψ

/-- Domain of `MeasureTheory.radialBesselPreOp`: classes of `C_c^∞((0, ∞), ℂ)` test functions in
`L²((0, ∞), r dr; ℂ)`. -/
def radialBesselPreOpDomain : Submodule ℂ (Lp ℂ 2 radialWeightMeasure) :=
  LinearMap.range ambientToLpRadial

/-- Membership characterization for `MeasureTheory.radialBesselPreOpDomain`. -/
@[simp]
theorem mem_radialBesselPreOpDomain_iff (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ radialBesselPreOpDomain ↔
      ∃ φ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
        TestFunction.ambientToLp ℂ 2 radialWeightMeasure φ = u := Iff.rfl

/-- Carrier equality for `MeasureTheory.radialBesselPreOpDomain`. -/
theorem radialBesselPreOpDomain_def :
    (radialBesselPreOpDomain : Set (Lp ℂ 2 radialWeightMeasure)) =
      Set.range (TestFunction.ambientToLp (n := ⊤) (Ω := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩) (F := ℂ)
        ℂ 2 radialWeightMeasure) :=
  Set.ext mem_radialBesselPreOpDomain_iff

private def testEquivRadialDomain : 𝓓(ioiOpen, ℂ) ≃ₗ[ℂ] radialBesselPreOpDomain :=
  LinearEquiv.ofInjective ambientToLpRadial ambientToLp_radialWeight_injective

private def liouvillePreOpDomain : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  LinearMap.range ambientToLpIoi

private def testEquivLiouvilleDomain : 𝓓(ioiOpen, ℂ) ≃ₗ[ℂ] liouvillePreOpDomain :=
  LinearEquiv.ofInjective ambientToLpIoi ambientToLp_Ioi_injective

/-- Minimal radial Bessel operator `h_0(σ) f = -f'' - r⁻¹ f' + (σ / r²) f` on
`C_c^∞((0, ∞), ℂ) ⊂ L²((0, ∞), r dr; ℂ)`. -/
def radialBesselPreOp (σ : ℝ) : Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure where
  domain := radialBesselPreOpDomain
  toFun := ambientToLpRadial.comp <|
    ({ toFun := radialBesselTestMap σ
       map_add' := radialBesselTestMap_add σ
       map_smul' := radialBesselTestMap_smul σ } : 𝓓(ioiOpen, ℂ) →ₗ[ℂ] 𝓓(ioiOpen, ℂ)).comp
      testEquivRadialDomain.symm.toLinearMap

/-- Domain of `MeasureTheory.radialBesselPreOp σ`. -/
@[simp]
theorem radialBesselPreOp_domain (σ : ℝ) :
    (radialBesselPreOp σ).domain = radialBesselPreOpDomain := by
  rw [radialBesselPreOp]

private lemma radialBesselPreOp_apply_eq (σ : ℝ) (φ : 𝓓(ioiOpen, ℂ)) :
    radialBesselPreOp σ ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩ =
      ambientToLpRadial (radialBesselTestMap σ φ) := by
  dsimp only [radialBesselPreOp]
  have heq : (⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩ : radialBesselPreOpDomain) =
      testEquivRadialDomain φ := rfl
  change ambientToLpRadial (radialBesselTestMap σ (testEquivRadialDomain.symm
    ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩)) = _
  rw [heq, testEquivRadialDomain.symm_apply_apply]

/-- Almost-everywhere evaluation of `MeasureTheory.radialBesselPreOp σ` on a smooth test
function. -/
theorem radialBesselPreOp_apply_ae (σ : ℝ) (φ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hx : TestFunction.ambientToLp ℂ 2 radialWeightMeasure φ ∈ (radialBesselPreOp σ).domain) :
    ((radialBesselPreOp σ ⟨_, hx⟩ : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) =ᵐ[radialWeightMeasure]
      radialBesselDiffExpr σ φ := by
  have h1 : (⟨_, hx⟩ : (radialBesselPreOp σ).domain) = ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩ := rfl
  rw [h1, radialBesselPreOp_apply_eq]
  filter_upwards [coeFn_ambientToLpRadial (radialBesselTestMap σ φ)] with r hr
  exact hr

/-- Minimal Liouville-transformed radial Schrödinger operator `-g'' + (μ / r²) g` on
`C_c^∞((0, ∞), ℂ) ⊂ L²((0, ∞), dr; ℂ)`. -/
def liouvilleBesselPreOp (μ : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  domain := liouvillePreOpDomain
  toFun := ambientToLpIoi.comp <|
    ({ toFun := liouvilleBesselTestMap μ
       map_add' := liouvilleBesselTestMap_add μ
       map_smul' := liouvilleBesselTestMap_smul μ } : 𝓓(ioiOpen, ℂ) →ₗ[ℂ] 𝓓(ioiOpen, ℂ)).comp
      testEquivLiouvilleDomain.symm.toLinearMap

private lemma liouvilleBesselPreOp_apply_eq (μ : ℝ) (ψ : 𝓓(ioiOpen, ℂ)) :
    liouvilleBesselPreOp μ ⟨ambientToLpIoi ψ, ⟨ψ, rfl⟩⟩ =
      ambientToLpIoi (liouvilleBesselTestMap μ ψ) := by
  dsimp only [liouvilleBesselPreOp]
  have heq : (⟨ambientToLpIoi ψ, ⟨ψ, rfl⟩⟩ : liouvillePreOpDomain) =
      testEquivLiouvilleDomain ψ := rfl
  change ambientToLpIoi (liouvilleBesselTestMap μ (testEquivLiouvilleDomain.symm
    ⟨ambientToLpIoi ψ, ⟨ψ, rfl⟩⟩)) = _
  rw [heq, testEquivLiouvilleDomain.symm_apply_apply]

/-- Almost-everywhere evaluation of `MeasureTheory.liouvilleBesselPreOp μ` on a smooth test
function. -/
theorem liouvilleBesselPreOp_apply_ae (μ : ℝ) (ψ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hx : (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ψ) ∈
      (liouvilleBesselPreOp μ).domain) :
    ((liouvilleBesselPreOp μ ⟨_, hx⟩ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] liouvilleBesselDiffExpr μ ψ := by
  have h1 : (⟨_, hx⟩ : (liouvilleBesselPreOp μ).domain) = ⟨ambientToLpIoi ψ, ⟨ψ, rfl⟩⟩ := rfl
  rw [h1, liouvilleBesselPreOp_apply_eq]
  filter_upwards [coeFn_ambientToLpIoi (liouvilleBesselTestMap μ ψ)] with r hr
  exact hr

private lemma radialWeightL2Isometry_ambientToLp (φ : 𝓓(ioiOpen, ℂ)) :
    radialWeightL2Isometry (ambientToLpRadial φ) = ambientToLpIoi (sqrtMulTestMap φ) := by
  apply Lp.ext
  filter_upwards [coeFn_radialWeightL2Isometry (ambientToLpRadial φ),
    (coeFn_ambientToLpRadial φ).filter_mono base_ac_radialWeight.ae_le,
    coeFn_ambientToLpIoi (sqrtMulTestMap φ)] with r h1 h2 h3
  rw [h1, h2, h3, Complex.real_smul]; rfl

private lemma sqrtMul_radialBesselDiffExpr (σ : ℝ) (φ : 𝓓(ioiOpen, ℂ)) {r : ℝ} (hr : 0 < r) :
    (√r : ℂ) * radialBesselDiffExpr σ φ r =
      liouvilleBesselDiffExpr (σ - 1 / 4) (sqrtMulTestMap φ) r := by
  let s : ℝ → ℂ := fun t ↦ (√t : ℂ)
  have hs0 : HasDerivAt s (((2 * √r : ℝ)⁻¹ : ℝ) : ℂ) r := by
    have hd := (Real.hasDerivAt_sqrt hr.ne').ofReal_comp
    simpa [s, one_div] using hd
  have hs1 : HasDerivAt (fun t : ℝ ↦ (((2 * √t : ℝ)⁻¹ : ℝ) : ℂ))
      ((-((2 * √r) ^ 2)⁻¹ * (2 * (2 * √r)⁻¹) : ℝ) : ℂ) r := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * √t) (2 * (2 * √r)⁻¹) r :=
      ((Real.hasDerivAt_sqrt hr.ne').const_mul 2).congr_deriv (by rw [one_div])
    exact (h2.inv (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hr).ne')).ofReal_comp.congr_deriv
      (by push_cast; ring)
  have hφ1 : HasDerivAt φ (deriv φ r) r :=
    (φ.contDiff.differentiable (by simp) r).hasDerivAt
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
    ((contDiff_testDeriv φ).differentiable (by simp) r).hasDerivAt
  have hg1 : ∀ t : ℝ, 0 < t → deriv (sqrtMulTestMap φ) t =
      (((2 * √t : ℝ)⁻¹ : ℝ) : ℂ) * φ t + s t * deriv φ t := fun t ht ↦ by
    have hst : HasDerivAt s (((2 * √t : ℝ)⁻¹ : ℝ) : ℂ) t := by
      have hd := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
      simpa [s, one_div] using hd
    have hφt : HasDerivAt φ (deriv φ t) t :=
      (φ.contDiff.differentiable (by simp) t).hasDerivAt
    exact (hst.mul hφt).deriv
  have hev : deriv (sqrtMulTestMap φ) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (((2 * √t : ℝ)⁻¹ : ℝ) : ℂ) * φ t + s t * deriv φ t := by
    filter_upwards [eventually_gt_nhds hr] with t ht using hg1 t ht
  have hd2_g : deriv (deriv (sqrtMulTestMap φ)) r =
      ((-((2 * √r) ^ 2)⁻¹ * (2 * (2 * √r)⁻¹) : ℝ) : ℂ) * φ r +
        2 * (((2 * √r : ℝ)⁻¹ : ℝ) : ℂ) * deriv φ r + (√r : ℂ) * deriv (deriv φ) r := by
    have hsum := ((hs1.mul hφ1).add (hs0.mul hφ2)).congr_of_eventuallyEq hev
    rw [hsum.deriv]; dsimp only [s]; ring
  rw [radialBesselDiffExpr_apply, liouvilleBesselDiffExpr_apply, hd2_g]
  have heq_f : (sqrtMulTestMap φ) r = (√r : ℂ) * φ r := rfl
  rw [heq_f]
  have hsq : ((√r : ℂ) ^ 2) = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hsr : (√r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  push_cast
  calc (√r : ℂ) * (-deriv (deriv φ) r - (r : ℂ)⁻¹ * deriv φ r + (σ : ℂ) / (r : ℂ) ^ 2 * φ r)
      = -(√r : ℂ) * deriv (deriv φ) r - ((√r : ℂ) / (r : ℂ)) * deriv φ r +
          ((σ : ℂ) * (√r : ℂ) / (r : ℂ) ^ 2) * φ r := by ring
    _ = _ := by
      have h1 : (√r : ℂ) / (r : ℂ) = 2 * ((2 * (√r : ℂ))⁻¹) := by
        rw [← hsq]; field_simp [hsr]
      have h2 : -((2 * (√r : ℂ)) ^ 2)⁻¹ * (2 * (2 * (√r : ℂ))⁻¹) =
          -(1 / 4 : ℂ) * (√r : ℂ) / (r : ℂ) ^ 2 := by
        calc -((2 * (√r : ℂ)) ^ 2)⁻¹ * (2 * (2 * (√r : ℂ))⁻¹)
            = -(1 / 4 : ℂ) * (√r : ℂ) / (√r : ℂ) ^ 4 := by field_simp [hsr]; ring
          _ = -(1 / 4 : ℂ) * (√r : ℂ) / (r : ℂ) ^ 2 := by
              rw [show (√r : ℂ) ^ 4 = ((√r : ℂ) ^ 2) ^ 2 by ring, hsq]
      rw [h1]; linear_combination φ r * h2

/-- **Liouville unitary equivalence**: conjugating `MeasureTheory.radialBesselPreOp σ` by the
weighted `L²` isometry `U f(r) = √r f(r)` yields `MeasureTheory.liouvilleBesselPreOp (σ - 1 / 4)`.
-/
theorem unitaryConj_radialBesselPreOp (σ : ℝ) :
    (radialBesselPreOp σ).conj radialWeightL2Isometry.toContinuousLinearEquiv.toLinearEquiv =
      liouvilleBesselPreOp (σ - 1 / 4) := by
  refine LinearPMap.ext ?_ ?_
  · ext u
    rw [LinearPMap.mem_conj_domain_iff]
    change radialWeightL2Isometry.symm u ∈ LinearMap.range ambientToLpRadial ↔
      u ∈ LinearMap.range ambientToLpIoi
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨sqrtMulTestMap φ, ?_⟩
      rw [← radialWeightL2Isometry_ambientToLp, hφ, radialWeightL2Isometry.apply_symm_apply]
    · rintro ⟨ψ, rfl⟩
      refine ⟨invSqrtMulTestMap ψ, ?_⟩
      apply radialWeightL2Isometry.injective
      rw [radialWeightL2Isometry.apply_symm_apply, radialWeightL2Isometry_ambientToLp,
        sqrtMulTestMap_invSqrtMulTestMap]
  · intro u hu hv
    have hv' : u ∈ (liouvilleBesselPreOp (σ - 1 / 4)).domain := hv
    rcases hv' with ⟨ψ, hψ⟩
    let φ : 𝓓(ioiOpen, ℂ) := invSqrtMulTestMap ψ
    have hu_eq : radialWeightL2Isometry.symm u = ambientToLpRadial φ := by
      apply radialWeightL2Isometry.injective
      rw [radialWeightL2Isometry.apply_symm_apply, radialWeightL2Isometry_ambientToLp,
        sqrtMulTestMap_invSqrtMulTestMap]
      exact hψ.symm
    have hstep :
        (radialBesselPreOp σ).conj radialWeightL2Isometry.toContinuousLinearEquiv.toLinearEquiv
            ⟨u, hu⟩ =
          radialWeightL2Isometry (radialBesselPreOp σ ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩) := by
      rw [LinearPMap.conj_apply]
      exact congrArg radialWeightL2Isometry (congrArg (radialBesselPreOp σ) (Subtype.ext hu_eq))
    have hv_eq : (⟨u, hv⟩ : (liouvilleBesselPreOp (σ - 1 / 4)).domain) =
        ⟨ambientToLpIoi (sqrtMulTestMap φ), ⟨sqrtMulTestMap φ, rfl⟩⟩ :=
      Subtype.ext (by dsimp only; rw [← hψ, sqrtMulTestMap_invSqrtMulTestMap])
    rw [hstep, radialBesselPreOp_apply_eq, radialWeightL2Isometry_ambientToLp, hv_eq,
      liouvilleBesselPreOp_apply_eq]
    apply congrArg ambientToLpIoi
    ext r
    by_cases hr : 0 < r
    · change (√r : ℂ) * radialBesselDiffExpr σ φ r =
        liouvilleBesselDiffExpr (σ - 1 / 4) (sqrtMulTestMap φ) r
      exact sqrtMul_radialBesselDiffExpr σ φ hr
    · have h1 : (radialBesselTestMap σ φ) r = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hr ((radialBesselTestMap σ φ).tsupport_subset h)
      have h2 : (liouvilleBesselTestMap (σ - 1 / 4) (sqrtMulTestMap φ)) r = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hr ((liouvilleBesselTestMap (σ - 1 / 4) (sqrtMulTestMap φ)).tsupport_subset h)
      change (√r : ℂ) * (radialBesselTestMap σ φ) r =
        (liouvilleBesselTestMap (σ - 1 / 4) (sqrtMulTestMap φ)) r
      rw [h1, h2, mul_zero]

/-- Multiplication by `r` makes any `u ∈ L²((0, ∞), r dr; ℂ)` locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_mul_radialWeightMeasure (u : Lp ℂ 2 radialWeightMeasure) :
    LocallyIntegrableOn (fun r : ℝ ↦ (r : ℂ) * u r) (Ioi (0 : ℝ)) := by
  intro x (hx : 0 < x)
  have hmem : MemLp (fun r : ℝ ↦ (√r : ℂ) * u r) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hae : (fun r : ℝ ↦ (√r : ℂ) * u r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        radialWeightL2Isometry u := by
      filter_upwards [coeFn_radialWeightL2Isometry u] with r hr
      rw [hr, Complex.real_smul]
    exact (Lp.memLp (radialWeightL2Isometry u)).ae_eq hae.symm
  have : IsFiniteMeasure (volume.restrict (Icc (x / 2) (x + 1))) := ⟨by simp⟩
  have hsub : Icc (x / 2) (x + 1) ⊆ Ioi (0 : ℝ) := fun _ hr ↦
    lt_of_lt_of_le (half_pos hx) hr.1
  have hmem' : MemLp (fun r : ℝ ↦ (√r : ℂ) * u r) 2 (volume.restrict (Icc (x / 2) (x + 1))) :=
    hmem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hs_int : IntegrableOn (fun r : ℝ ↦ (√r : ℂ) * u r) (Icc (x / 2) (x + 1)) volume :=
    hmem'.integrable one_le_two
  have hmul : IntegrableOn (fun r : ℝ ↦ (√r : ℂ) * ((√r : ℂ) * u r))
      (Icc (x / 2) (x + 1)) volume := by
    refine hs_int.bdd_mul (c := √(x + 1))
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn.aestronglyMeasurable
        measurableSet_Icc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    exact Real.sqrt_le_sqrt hr.2
  have hIcc_int : IntegrableOn (fun r : ℝ ↦ (r : ℂ) * u r) (Icc (x / 2) (x + 1)) volume := by
    refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Icc
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ((half_pos hx).le.trans hr.1)]
  exact ⟨Icc (x / 2) (x + 1), nhdsWithin_le_nhds (Icc_mem_nhds (half_lt_self hx) (lt_add_one x)),
    hIcc_int⟩

/-- Inner product formula on `L²((0, ∞), r dr; ℂ)`. -/
theorem inner_radialWeightMeasure_eq (u v : Lp ℂ 2 radialWeightMeasure) :
    ⟪u, v⟫_ℂ = ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (u r) * v r) := by
  rw [L2.inner_def, radialWeight_integral_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [Complex.real_smul, RCLike.inner_apply']

/-- **Density of the minimal domain**: `C_c^∞((0, ∞), ℂ)` is dense in `L²((0, ∞), r dr; ℂ)`. -/
theorem radialBesselPreOp_denseDomain (σ : ℝ) :
    Dense ((radialBesselPreOp σ).domain : Set (Lp ℂ 2 radialWeightMeasure)) := by
  rw [radialBesselPreOp_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi (0 : ℝ) →
      ∫ r : ℝ, ψ r • ((r : ℂ) * u r) = 0 := fun ψ hψ hψc hψs ↦ by
    let ψC : 𝓓(ioiOpen, ℂ) :=
      ⟨fun r ↦ (ψ r : ℂ), Complex.ofRealCLM.contDiff.comp hψ, hψc.comp_left Complex.ofReal_zero,
        (closure_mono fun r hr ↦ by simpa using hr).trans hψs⟩
    have horth : ⟪ambientToLpRadial ψC, u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ u).mp hu (ambientToLpRadial ψC) ⟨ψC, rfl⟩
    rw [inner_radialWeightMeasure_eq] at horth
    have hae : (ambientToLpRadial ψC : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun r ↦ (ψ r : ℂ) :=
      (coeFn_ambientToLpRadial ψC).filter_mono base_ac_radialWeight.ae_le
    have hcongr : ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (ambientToLpRadial ψC r) * u r) =
        ∫ r in Ioi (0 : ℝ), ψ r • ((r : ℂ) * u r) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with r hr
      rw [hr, Complex.conj_ofReal, Complex.real_smul]; ring
    rw [hcongr] at horth
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_, horth]
    have h0 : ψ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hr (hψs h)
    simp [h0]
  have hae0 := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_mul_radialWeightMeasure u) hzero
  refine Lp.ext (ae_radialWeightMeasure_iff.mpr ?_)
  filter_upwards [ae_pos_radialWeightBase, (ae_restrict_iff' measurableSet_Ioi).mpr hae0,
    (Lp.coeFn_zero ℂ 2 radialWeightMeasure).filter_mono base_ac_radialWeight.ae_le]
    with r hr hru hz
  have hu0 : (r : ℂ) * u r = 0 := hru
  have : u r = 0 := (mul_eq_zero.mp hu0).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  simpa [this] using hz.symm

/-! ### 2. Symmetry and nonnegativity -/

private lemma setIntegral_Ioi_eq_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ∀ r : ℝ, r ∉ Ioo a b → f r = 0) :
    ∫ r in Ioi (0 : ℝ), f r = ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_of_le hab.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
    hf r fun h ↦ hr (ha.trans h.1)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun r hr ↦
      hf r fun h ↦ hr ⟨h.1, h.2.le⟩).symm

private lemma inner_radialWeight_test (χ ψ : 𝓓(ioiOpen, ℂ)) :
    ⟪ambientToLpRadial χ, ambientToLpRadial ψ⟫_ℂ =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) * (starRingEnd ℂ (χ r) * ψ r) := by
  rw [inner_radialWeightMeasure_eq]
  refine integral_congr_ae ?_
  filter_upwards [(coeFn_ambientToLpRadial χ).filter_mono base_ac_radialWeight.ae_le,
    (coeFn_ambientToLpRadial ψ).filter_mono base_ac_radialWeight.ae_le] with r h1 h2
  rw [h1, h2]

private lemma radialTest_pair_exists_Ioo (φ ψ : 𝓓(ioiOpen, ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Ioo a b ∧ tsupport ψ ⊆ Ioo a b := by
  obtain ⟨a₁, b₁, ha₁, hab₁, h₁⟩ := radialTest_exists_Ioo φ
  obtain ⟨a₂, b₂, ha₂, hab₂, h₂⟩ := radialTest_exists_Ioo ψ
  refine ⟨min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) hab₁) (le_max_left _ _)
  · exact fun r hr ↦ ⟨lt_of_le_of_lt (min_le_left _ _) (h₁ hr).1,
      lt_of_lt_of_le (h₁ hr).2 (le_max_left _ _)⟩
  · exact fun r hr ↦ ⟨lt_of_le_of_lt (min_le_right _ _) (h₂ hr).1,
      lt_of_lt_of_le (h₂ hr).2 (le_max_right _ _)⟩

private lemma radialTest_eq_zero_of_notMem {φ : 𝓓(ioiOpen, ℂ)} {a b r : ℝ}
    (hs : tsupport φ ⊆ Ioo a b) (hr : r ∉ Ioo a b) : φ r = 0 ∧ deriv φ r = 0 := by
  have hrn : r ∉ tsupport φ := fun h ↦ hr (hs h)
  have hev : (φ : ℝ → ℂ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) :=
    notMem_tsupport_iff_eventuallyEq.mp hrn
  exact ⟨hev.eq_of_nhds, hev.deriv_eq.trans (deriv_const r 0)⟩

private lemma inner_radialBesselPreOp_eq_dirichletForm (σ : ℝ) (φ ψ : 𝓓(ioiOpen, ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hψ : tsupport ψ ⊆ Ioo a b) :
    ⟪radialBesselPreOp σ ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩, ambientToLpRadial ψ⟫_ℂ =
      ∫ r in a..b, ((r : ℂ) * (starRingEnd ℂ (deriv φ r) * deriv ψ r) +
        ((σ : ℂ) / (r : ℂ)) * (starRingEnd ℂ (φ r) * ψ r)) := by
  rw [radialBesselPreOp_apply_eq, inner_radialWeight_test]
  have hzero : ∀ r : ℝ, r ∉ Ioo a b →
      (r : ℂ) * (starRingEnd ℂ (radialBesselTestMap σ φ r) * ψ r) = 0 := fun r hr ↦ by
    have hψ0 := (radialTest_eq_zero_of_notMem hψ hr).1
    simp [hψ0]
  rw [setIntegral_Ioi_eq_intervalIntegral ha hab hzero]
  let g : ℝ → ℂ := fun r ↦ (r : ℂ) * (starRingEnd ℂ (deriv φ r) * ψ r)
  let g' : ℝ → ℂ := fun r ↦
    starRingEnd ℂ (deriv φ r) * ψ r +
      (r : ℂ) * (starRingEnd ℂ (deriv (deriv φ) r) * ψ r +
        starRingEnd ℂ (deriv φ r) * deriv ψ r)
  let rhs : ℝ → ℂ := fun r ↦
    (r : ℂ) * (starRingEnd ℂ (deriv φ r) * deriv ψ r) +
      ((σ : ℂ) / (r : ℂ)) * (starRingEnd ℂ (φ r) * ψ r)
  have hg_deriv : ∀ r ∈ uIcc a b, HasDerivAt g (g' r) r := fun r _ ↦ by
    have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
      ((contDiff_testDeriv φ).differentiable (by simp) r).hasDerivAt
    have hc1 : HasDerivAt (fun t ↦ starRingEnd ℂ (deriv φ t))
        (starRingEnd ℂ (deriv (deriv φ) r)) r := by
      simpa only [Complex.star_def] using hφ2.star
    have hψ1 : HasDerivAt ψ (deriv ψ r) r := (ψ.contDiff.differentiable (by simp) r).hasDerivAt
    have hr1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) r := (hasDerivAt_id r).ofReal_comp
    exact (hr1.mul (hc1.mul hψ1)).congr_deriv (by simp [g'])
  have hcd1 : Continuous (deriv φ) := (contDiff_testDeriv φ).continuous
  have hcd2 : Continuous (deriv (deriv φ)) := (contDiff_testDeriv φ).continuous_deriv (by simp)
  have hψd : Continuous (deriv ψ) := (contDiff_testDeriv ψ).continuous
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    ((continuous_conj.comp hcd1).mul ψ.continuous).add
      (Complex.continuous_ofReal.mul (((continuous_conj.comp hcd2).mul ψ.continuous).add
        ((continuous_conj.comp hcd1).mul hψd))) |>.continuousOn
  have hrhs_cont : ContinuousOn rhs (Icc a b) := by
    refine (Complex.continuous_ofReal.continuousOn.mul
      (((continuous_conj.comp hcd1).mul hψd).continuousOn)).add ?_
    refine ContinuousOn.mul ?_
      (((continuous_conj.comp φ.continuous).mul ψ.continuous).continuousOn)
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun r hr ↦ Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
  have hcongr : EqOn (fun r : ℝ ↦ (r : ℂ) * (starRingEnd ℂ (radialBesselTestMap σ φ r) * ψ r))
      (fun r : ℝ ↦ rhs r - g' r) (uIcc a b) := fun r hr ↦ by
    rw [uIcc_of_le hab.le] at hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hr.1).ne'
    change (r : ℂ) * (starRingEnd ℂ (radialBesselDiffExpr σ φ r) * ψ r) = rhs r - g' r
    simp only [radialBesselDiffExpr_apply, rhs, g', map_add, map_sub, map_neg, map_mul,
      map_div₀, map_inv₀, Complex.conj_ofReal, map_pow]
    field_simp [hr0]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hrhs_cont.intervalIntegrable_of_Icc hab.le)
      (hg'_cont.intervalIntegrable_of_Icc hab.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hg'_cont.intervalIntegrable_of_Icc hab.le)]
  have hga : g a = 0 := by
    simp [g, (radialTest_eq_zero_of_notMem hψ (r := a) (by simp)).1]
  have hgb : g b = 0 := by
    simp [g, (radialTest_eq_zero_of_notMem hψ (r := b) (by simp)).1]
  rw [hga, hgb, sub_zero, sub_zero]

/-- **Formal symmetry**: `MeasureTheory.radialBesselPreOp σ` is symmetric (`IsFormalAdjoint`) on
`C_c^∞((0, ∞), ℂ)`. -/
theorem radialBesselPreOp_isFormalAdjoint (σ : ℝ) :
    (radialBesselPreOp σ).IsFormalAdjoint (radialBesselPreOp σ) := by
  rintro ⟨_, hφ⟩ ⟨_, hψ⟩
  rcases (mem_radialBesselPreOpDomain_iff _).mp ((radialBesselPreOp_domain σ) ▸ hφ) with
    ⟨φ, rfl⟩
  rcases (mem_radialBesselPreOpDomain_iff _).mp ((radialBesselPreOp_domain σ) ▸ hψ) with
    ⟨ψ, rfl⟩
  change ⟪radialBesselPreOp σ ⟨ambientToLpRadial φ, hφ⟩, ambientToLpRadial ψ⟫_ℂ =
    ⟪ambientToLpRadial φ, radialBesselPreOp σ ⟨ambientToLpRadial ψ, hψ⟩⟫_ℂ
  obtain ⟨a, b, ha, hab, hφs, hψs⟩ := radialTest_pair_exists_Ioo φ ψ
  have h1 := inner_radialBesselPreOp_eq_dirichletForm σ φ ψ ha hab hψs
  have h2 := inner_radialBesselPreOp_eq_dirichletForm σ ψ φ ha hab hφs
  have hx : (⟨ambientToLpRadial φ, hφ⟩ : (radialBesselPreOp σ).domain) =
      ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩ := rfl
  have hy : (⟨ambientToLpRadial ψ, hψ⟩ : (radialBesselPreOp σ).domain) =
      ⟨ambientToLpRadial ψ, ⟨ψ, rfl⟩⟩ := rfl
  have hrhs : ⟪ambientToLpRadial φ, radialBesselPreOp σ ⟨ambientToLpRadial ψ, hψ⟩⟫_ℂ =
      starRingEnd ℂ ⟪radialBesselPreOp σ ⟨ambientToLpRadial ψ, ⟨ψ, rfl⟩⟩,
        ambientToLpRadial φ⟫_ℂ := by
    rw [hy, inner_conj_symm]
  rw [hx, h1, hrhs, h2, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- **Nonnegativity**: for `0 ≤ σ`, `MeasureTheory.radialBesselPreOp σ` is nonnegative
(`0 ≤ RCLike.re ⟪x, h_0(σ) x⟫`). -/
theorem radialBesselPreOp_isNonnegative {σ : ℝ} (hσ : 0 ≤ σ) :
    (radialBesselPreOp σ).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  rintro ⟨_, hx⟩
  rcases (mem_radialBesselPreOpDomain_iff _).mp ((radialBesselPreOp_domain σ) ▸ hx) with ⟨φ, rfl⟩
  change 0 ≤ RCLike.re ⟪ambientToLpRadial φ, radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩⟫_ℂ
  obtain ⟨a, b, ha, hab, hφs⟩ := radialTest_exists_Ioo φ
  have hx' : (⟨ambientToLpRadial φ, hx⟩ : (radialBesselPreOp σ).domain) =
      ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩ := rfl
  have hdir := inner_radialBesselPreOp_eq_dirichletForm σ φ φ ha hab hφs
  have hin : ⟪ambientToLpRadial φ, radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩⟫_ℂ =
      starRingEnd ℂ ⟪radialBesselPreOp σ ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩,
        ambientToLpRadial φ⟫_ℂ := by
    rw [hx', inner_conj_symm]
  have hre : RCLike.re ⟪ambientToLpRadial φ, radialBesselPreOp σ ⟨ambientToLpRadial φ, hx⟩⟫_ℂ =
      (⟪radialBesselPreOp σ ⟨ambientToLpRadial φ, ⟨φ, rfl⟩⟩, ambientToLpRadial φ⟫_ℂ).re := by
    rw [hin, RCLike.re_eq_complex_re, Complex.conj_re]
  rw [hre, hdir]
  have hreal : (∫ r in a..b, ((r : ℂ) * (starRingEnd ℂ (deriv φ r) * deriv φ r) +
      ((σ : ℂ) / (r : ℂ)) * (starRingEnd ℂ (φ r) * φ r))) =
      ((∫ r in a..b, (r * ‖deriv φ r‖ ^ 2 + (σ / r) * ‖φ r‖ ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hnd : starRingEnd ℂ (deriv φ r) * deriv φ r = ((‖deriv φ r‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_mul']
    have hnf : starRingEnd ℂ (φ r) * φ r = ((‖φ r‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_mul']
    rw [hnd, hnf]; push_cast; ring
  rw [hreal, Complex.ofReal_re]
  refine intervalIntegral.integral_nonneg hab.le fun r hr ↦ ?_
  have hr0 : 0 ≤ r := (ha.trans_le hr.1).le
  positivity

end MeasureTheory

end
