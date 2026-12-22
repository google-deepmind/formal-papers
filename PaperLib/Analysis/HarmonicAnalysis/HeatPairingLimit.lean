/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HeatExtensionSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.RieszTransformLp
public import PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous Heat-Extension Pairing and Riesz Tensor Limit

This module develops the canonical scalar directional space-time heat-extension pairing
`scalarHeatPairing`, proves its Plancherel representation, continuity in time on `[0, ∞)` for
every `d : ℕ`, and `T → ∞` convergence to the `L^2` pairing with iterated directional real Riesz
transforms `R_u R_v`, and derives the generalized `Fintype`-indexed multi-column and matrix-valued
pairings (`heatPairing`, `continuousOn_heatPairing_integrand`, `tendsto_heatPairing_sum_top`,
`tendsto_heatPairing_top`) as corollaries.

## Main definitions

* `PaperLib.HarmonicAnalysis.scalarHeatPairing`: continuous space-time heat-extension pairing
  between real-valued Schwartz functions along directions `u, v ∈ ℝ^d` over `[0, T]`.
* `PaperLib.HarmonicAnalysis.heatPairing`: continuous space-time heat-extension pairing
  between `Fin d × ι`-valued Schwartz functions on `EuclideanSpace ℝ (Fin d)` over `[0, T]`.

## Main results

* `PaperLib.HarmonicAnalysis.integral_heatExt_lineDerivOp_mul_plancherel`: Plancherel identity
  for spatial heat-gradient pairings along arbitrary directions `u, v`.
* `PaperLib.HarmonicAnalysis.continuousOn_scalarHeatPairing_integrand`: continuity on `[0, ∞)` of
  the scalar spatial heat-gradient pairing integrand for all `d : ℕ`.
* `PaperLib.HarmonicAnalysis.integral_rieszTransformRealLp_comp_mul_plancherel`: Plancherel
  representation for the `L^2` pairing with `R_u R_v`.
* `PaperLib.HarmonicAnalysis.tendsto_scalarHeatPairing_top`: convergence of
  `scalarHeatPairing u v f g T` as `T → ∞` to `∫ x, (R_u R_v f) x * g x`.
* `PaperLib.HarmonicAnalysis.heatPairing_eq_sum_scalarHeatPairing`,
  `PaperLib.HarmonicAnalysis.continuousOn_heatPairing_integrand`,
  `PaperLib.HarmonicAnalysis.tendsto_heatPairing_sum_top`,
  `PaperLib.HarmonicAnalysis.tendsto_heatPairing_top`: multi-column and matrix corollaries.

## References

* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling--Ahlfors and Riesz transforms*, Duke Math. J. 80 (1995), 575–600.
* F. Nazarov and A. Volberg, *Heating of the Ahlfors--Beurling operator and estimates of its
  norm*, St. Petersburg Math. J. 15 (2004), 563–573.

All results are proved under standard Lean axioms.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform RealInnerProductSpace InnerProductSpace

namespace PaperLib.HarmonicAnalysis

/-! ### Private Plancherel and coordinate helpers -/

private lemma postcompCLM_ofReal_lineDerivOp {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (LineDeriv.lineDerivOp v f) =
      LineDeriv.lineDerivOp v (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f) := by
  ext x
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply, Complex.ofRealCLM_apply]
  have hdiff := f.differentiableAt (x := x)
  change ((lineDeriv ℝ (f : _ → _) x v : ℝ) : ℂ) = lineDeriv ℝ (Complex.ofRealCLM ∘ f) x v
  rw [hdiff.lineDeriv_eq_fderiv,
    (Complex.ofRealCLM.differentiableAt.comp x hdiff).lineDeriv_eq_fderiv,
    fderiv_comp _ Complex.ofRealCLM.differentiableAt hdiff,
    Complex.ofRealCLM.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

private lemma fourier_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) ξ =
      Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) h :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
  let hℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) h
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun η ↦
    Complex.exp (-((4 * Real.pi ^ 2 * t * ‖η‖ ^ 2 : ℝ) : ℂ)) • 𝓕 (hℂ : _ → ℂ) η
  have hcoe : (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) = 𝓕⁻ φ := by
    funext x
    have hfun : (hℂ : EuclideanSpace ℝ (Fin d) → ℂ) = fun y ↦ ((h y : ℝ) : ℂ) := rfl
    have h1 := coe_heatExt_eq_fourierInv h ht x
    simpa [φ, hfun] using h1
  have hnorm_le : ∀ η : EuclideanSpace ℝ (Fin d), ‖φ η‖ ≤ ‖(𝓕 hℂ) η‖ := fun η ↦ by
    dsimp only [φ]
    rw [smul_eq_mul, norm_mul]
    have hexp : ‖Complex.exp (-((4 * Real.pi ^ 2 * t * ‖η‖ ^ 2 : ℝ) : ℂ))‖ =
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖η‖ ^ 2)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hφ_int : Integrable φ volume :=
    ((𝓕 hℂ).integrable.norm).mono' (Continuous.aestronglyMeasurable (by
      refine Continuous.smul (Complex.continuous_exp.comp (Continuous.neg ?_)) (𝓕 hℂ).continuous
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))))
      (Filter.Eventually.of_forall hnorm_le)
  have hFφ_eq : 𝓕 φ = fun x ↦ ((heatExt h t (-x) : ℝ) : ℂ) := by
    funext x
    have h1 := Real.fourierInv_eq_fourier_neg φ (-x)
    simp only [neg_neg] at h1
    rw [← h1, ← hcoe]
  have hFφ_int : Integrable (𝓕 φ) volume := by
    rw [hFφ_eq]
    have h1 : Integrable (fun x ↦ (heatExt h t x : ℝ)) volume :=
      memLp_one_iff_integrable.mp (memLp_heatExt h le_rfl ht)
    exact (Complex.ofRealCLM.integrable_comp h1).comp_neg
  have hφ_cont : ContinuousAt φ ξ := Continuous.continuousAt <| by
    refine Continuous.smul (Complex.continuous_exp.comp (Continuous.neg ?_)) (𝓕 hℂ).continuous
    exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
  rw [hcoe]
  simpa [φ, hℂ, smul_eq_mul] using hφ_int.fourier_fourierInv_eq hFφ_int hφ_cont

private lemma memLp_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hm := memLp_heatExt h (by norm_num : (1 : ENNReal) ≤ 2) ht
  refine hm.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact Complex.continuous_ofReal.comp ((continuousOn_heatExt h).comp_continuous
      (Continuous.prodMk (continuous_const (y := t)) continuous_id)
      (fun y ↦ ⟨ht, Set.mem_univ _⟩))
  · simp

private lemma integrable_heatExt_coe {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ ((heatExt h t x : ℝ) : ℂ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Complex.ofRealCLM.integrable_comp (memLp_one_iff_integrable.mp (memLp_heatExt h le_rfl ht))

private lemma abs_inner_mul_inner_le {d : ℕ} (u v ξ : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ u ξ * inner ℝ v ξ| ≤ ‖u‖ * ‖v‖ * ‖ξ‖ ^ 2 := by
  rw [abs_mul]
  calc |inner ℝ u ξ| * |inner ℝ v ξ|
      ≤ (‖u‖ * ‖ξ‖) * (‖v‖ * ‖ξ‖) :=
        mul_le_mul (abs_real_inner_le_norm u ξ) (abs_real_inner_le_norm v ξ)
          (abs_nonneg _) (by positivity)
    _ = ‖u‖ * ‖v‖ * ‖ξ‖ ^ 2 := by ring

private lemma scalarHeatPairing_fourier_term_bound {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
        (inner ℝ u ξ * inner ℝ v ξ) *
          (inner ℂ
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)).re‖ ≤
      4 * Real.pi ^ 2 * (‖u‖ * ‖v‖) *
        (SchwartzMap.seminorm ℝ 2 0)
          (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f)) *
        ‖(𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g)) ξ‖ := by
  let fℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  have hexp : Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
      linarith)
  have hinner := abs_inner_mul_inner_le u v ξ
  have hin : |(inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re| ≤
      ‖(𝓕 fℂ) ξ‖ * ‖(𝓕 gℂ) ξ‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hdec := SchwartzMap.le_seminorm ℝ 2 0 (𝓕 fℂ) ξ
  rw [norm_iteratedFDeriv_zero] at hdec
  have hpos : 0 ≤ 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpos]
  calc 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
        |inner ℝ u ξ * inner ℝ v ξ| * |(inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re|
      ≤ 4 * Real.pi ^ 2 * 1 * (‖u‖ * ‖v‖ * ‖ξ‖ ^ 2) *
          (‖(𝓕 fℂ) ξ‖ * ‖(𝓕 gℂ) ξ‖) := by gcongr
    _ = 4 * Real.pi ^ 2 * (‖u‖ * ‖v‖) * (‖ξ‖ ^ 2 * ‖(𝓕 fℂ) ξ‖) * ‖(𝓕 gℂ) ξ‖ := by ring
    _ ≤ _ := by gcongr

/-! ### Scalar directional heat-extension pairing -/

/-- Continuous space-time heat-extension pairing between real-valued Schwartz functions `f`
and `g` along directions `u, v ∈ EuclideanSpace ℝ (Fin d)` over `[0, T]`. -/
def scalarHeatPairing {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (T : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin d),
    heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x

/-- Definitional unfolding of `scalarHeatPairing`. -/
theorem scalarHeatPairing_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (T : ℝ) :
    scalarHeatPairing u v f g T =
      -2 * ∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin d),
        heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x := by
  rw [scalarHeatPairing]

/-- Plancherel formula for the `L^2` inner product of arbitrary directional spatial derivatives
of heat extensions of real-valued Schwartz functions. -/
theorem integral_heatExt_lineDerivOp_mul_plancherel {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d))
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
          (inner ℝ u ξ * inner ℝ v ξ) *
            (inner ℂ (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
                EuclideanSpace ℝ (Fin d) → ℂ) ξ)
              (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g :
                EuclideanSpace ℝ (Fin d) → ℂ) ξ)).re := by
  let df := LineDeriv.lineDerivOp u f
  let dg := LineDeriv.lineDerivOp v g
  let x_u := (memLp_heatExt_coe df ht).toLp (fun x ↦ ((heatExt df t x : ℝ) : ℂ))
  let x_v := (memLp_heatExt_coe dg ht).toLp (fun x ↦ ((heatExt dg t x : ℝ) : ℂ))
  have huv_re : ∫ x : EuclideanSpace ℝ (Fin d), heatExt df t x * heatExt dg t x =
      (inner ℂ x_u x_v).re := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℂ (x_u x) (x_v x)) =ᵐ[volume]
        fun x ↦ ((heatExt df t x * heatExt dg t x : ℝ) : ℂ) := by
      filter_upwards [(memLp_heatExt_coe df ht).coeFn_toLp,
        (memLp_heatExt_coe dg ht).coeFn_toLp] with x hux hvx
      rw [hux, hvx, RCLike.inner_apply]; simp [mul_comm, Complex.conj_ofReal]
    change _ = RCLike.re (∫ a, inner ℂ (x_u a) (x_v a))
    rw [← integral_re (L2.integrable_inner x_u x_v)]
    refine (integral_congr_ae (hae.mono fun x hx ↦ ?_)).symm
    dsimp only at hx; rw [hx]; simp
  rw [huv_re,
    ← (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map x_u x_v]
  let Fu : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 x_u
  let Fv : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 x_v
  let fℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  have hFu_ae : (Fu : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * Real.pi * Complex.I) * (inner ℝ u ξ : ℂ) * 𝓕 (fℂ : _ → ℂ) ξ) := by
    filter_upwards [(integrable_heatExt_coe df ht).coeFn_fourier_toLp
      (memLp_heatExt_coe df ht)] with ξ hξ
    dsimp only [Fu, x_u] at hξ ⊢
    rw [hξ, fourier_heatExt_coe df ht ξ]
    congr 1
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM df)) ξ = _
    rw [postcompCLM_ofReal_lineDerivOp, SchwartzMap.fourier_lineDerivOp_eq]
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [Complex.real_smul, real_inner_comm ξ u, fℂ, SchwartzMap.fourier_coe]
    ring
  have hFv_ae : (Fv : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((2 * Real.pi * Complex.I) * (inner ℝ v ξ : ℂ) * 𝓕 (gℂ : _ → ℂ) ξ) := by
    filter_upwards [(integrable_heatExt_coe dg ht).coeFn_fourier_toLp
      (memLp_heatExt_coe dg ht)] with ξ hξ
    dsimp only [Fv, x_v] at hξ ⊢
    rw [hξ, fourier_heatExt_coe dg ht ξ]
    congr 1
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM dg)) ξ = _
    rw [postcompCLM_ofReal_lineDerivOp, SchwartzMap.fourier_lineDerivOp_eq]
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [Complex.real_smul, real_inner_comm ξ v, gℂ, SchwartzMap.fourier_coe]
    ring
  change (inner ℂ Fu Fv).re = _
  rw [MeasureTheory.L2.inner_def]
  have hint_ae : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ inner ℂ (Fu ξ) (Fv ξ)) =ᵐ[volume]
      fun ξ ↦ ((4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
          (inner ℝ u ξ * inner ℝ v ξ) : ℝ) : ℂ) *
        inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ) := by
    filter_upwards [hFu_ae, hFv_ae] with ξ hξu hξv
    rw [hξu, hξv, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hexp_real : Complex.exp (-((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
        ↑(Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 1; ring_nf
    have hexp_sq : Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
          Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) =
        Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_real, Complex.conj_ofReal]
    calc _ = (↑(Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
                Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) *
              (-(4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2)) *
              (↑(inner ℝ u ξ) * ↑(inner ℝ v ξ)) *
              (𝓕 (gℂ : _ → ℂ) ξ * starRingEnd ℂ (𝓕 (fℂ : _ → ℂ) ξ)) := by
            push_cast; ring
      _ = _ := by rw [hexp_sq, Complex.I_sq]; push_cast; ring
  change RCLike.re (∫ ξ, inner ℂ (Fu ξ) (Fv ξ)) = _
  rw [← integral_re (L2.integrable_inner Fu Fv)]
  rw [integral_congr_ae (hint_ae.mono fun ξ hξ ↦ congrArg RCLike.re hξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [fℂ, gℂ]
  change ((4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) *
      (inner ℝ u ξ * inner ℝ v ξ) : ℝ) *
      inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re = _
  rw [Complex.re_ofReal_mul, mul_assoc]

/-- Continuity on `[0, ∞)` of the scalar spatial heat-gradient pairing integrand for all
`d : ℕ` and arbitrary directions `u, v`. -/
theorem continuousOn_scalarHeatPairing_integrand {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x)
      (Set.Ici 0) := by
  let fℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ξ ↦
    (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
      (inner ℝ u ξ * inner ℝ v ξ) *
        (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    4 * Real.pi ^ 2 * (‖u‖ * ‖v‖) * (SchwartzMap.seminorm ℝ 2 0) (𝓕 fℂ) * ‖(𝓕 gℂ) ξ‖
  have hbound_int : Integrable bound volume :=
    ((𝓕 gℂ).integrable.norm).const_mul _
  have hcont : Continuous (fun t : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d), Φ (max t 0) ξ) := by
    refine continuous_of_dominated (bound := bound)
      (fun t ↦ Continuous.aestronglyMeasurable ?_)
      (fun t ↦ Filter.Eventually.of_forall fun ξ ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · refine ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.pow 2)))).mul
        ((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id))).mul ?_
      exact Complex.continuous_re.comp ((𝓕 fℂ).continuous.inner (𝓕 gℂ).continuous)
    · simpa [Φ, bound, fℂ, gℂ] using
        scalarHeatPairing_fourier_term_bound u v f g (le_max_right t 0) ξ
    · dsimp only [Φ]; fun_prop
  have hcont_fn : ContinuousOn (fun t : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d), Φ t ξ) (Set.Ici 0) :=
    hcont.continuousOn.congr fun t ht ↦ by simp [max_eq_left (Set.mem_Ici.mp ht)]
  refine hcont_fn.congr fun t ht ↦ ?_
  exact integral_heatExt_lineDerivOp_mul_plancherel u v f g (Set.mem_Ici.mp ht)

private lemma continuous_scalarHeatPairing_integrand {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x) := by
  have hc : Continuous (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      heatExt (LineDeriv.lineDerivOp u f) (max t 0) x *
        heatExt (LineDeriv.lineDerivOp v g) (max t 0) x) :=
    (continuousOn_scalarHeatPairing_integrand u v f g).comp_continuous
      (continuous_id.max continuous_const) (fun t ↦ Set.mem_Ici.mpr (le_max_right t 0))
  refine hc.congr fun t ↦ ?_
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [heatExt_of_nonpos _ ht, heatExt_zero, heatExt_of_nonpos _ ht, heatExt_zero]
  · rw [max_eq_left ht]

/-- Plancherel representation for the `L^2` pairing of a doubly iterated directional real Riesz
transform `R_u (R_v f)` with `g` for real-valued Schwartz functions `f` and `g`. -/
theorem integral_rieszTransformRealLp_comp_mul_plancherel {d : ℕ} [NeZero d]
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        ((MeasureTheory.rieszTransformRealLp u 2 (by norm_num) ENNReal.ofNat_ne_top)
          ((MeasureTheory.rieszTransformRealLp v 2 (by norm_num) ENNReal.ofNat_ne_top)
            (f.toLp 2 volume)) x) *
          (g.toLp 2 volume x) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) *
          (inner ℂ
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)).re := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let fℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  let f_lp := f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let g_lp := g.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let Rf_lp := MeasureTheory.rieszTransformRealLp u 2 (by norm_num) ENNReal.ofNat_ne_top
    (MeasureTheory.rieszTransformRealLp v 2 (by norm_num) ENNReal.ofNat_ne_top f_lp)
  let fℂ_lp := Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) f_lp
  let gℂ_lp := Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) g_lp
  let Rfℂ_lp := Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) Rf_lp
  have hRf_eq : Rfℂ_lp = MeasureTheory.rieszTransformLp ℂ u 2 (by norm_num) ENNReal.ofNat_ne_top
      (MeasureTheory.rieszTransformLp ℂ v 2 (by norm_num) ENNReal.ofNat_ne_top fℂ_lp) := by
    dsimp only [Rfℂ_lp, Rf_lp]
    rw [MeasureTheory.compLpL_ofReal_rieszTransformRealLp,
      MeasureTheory.compLpL_ofReal_rieszTransformRealLp]
  have hre : ∫ x : EuclideanSpace ℝ (Fin d), (Rf_lp x) * (g_lp x) =
      (inner ℂ Rfℂ_lp gℂ_lp).re := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ inner ℂ (Rfℂ_lp x) (gℂ_lp x)) =ᵐ[volume]
        fun x ↦ ((Rf_lp x * g_lp x : ℝ) : ℂ) := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL Rf_lp,
        Complex.ofRealCLM.coeFn_compLpL g_lp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      simp only [Complex.ofRealCLM_apply, Complex.conj_ofReal]; push_cast; ring
    change _ = RCLike.re (∫ x, inner ℂ (Rfℂ_lp x) (gℂ_lp x))
    rw [← integral_re (L2.integrable_inner Rfℂ_lp gℂ_lp)]
    refine (integral_congr_ae (hae.mono fun x hx ↦ ?_)).symm
    dsimp only at hx; rw [hx]; simp
  have hiso := (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map
    Rfℂ_lp gℂ_lp
  let FR : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 Rfℂ_lp
  let FG : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 gℂ_lp
  let FF : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 fℂ_lp
  have hFR_ae : (FR : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2) : ℝ) : ℂ) * 𝓕 (fℂ : _ → ℂ) ξ := by
    have h1 := MeasureTheory.coeFn_fourier_rieszTransformLp_two u (by norm_num) ENNReal.ofNat_ne_top
      (MeasureTheory.rieszTransformLp ℂ v 2 (by norm_num) ENNReal.ofNat_ne_top fℂ_lp)
    have h2 := MeasureTheory.coeFn_fourier_rieszTransformLp_two v (by norm_num) ENNReal.ofNat_ne_top
      fℂ_lp
    have hFF_ae : (FF : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 (fℂ : _ → ℂ) := by
      have hf_eq : fℂ_lp = (fℂ.memLp 2 two_ne_zero).toLp ⇑fℂ := by
        refine MeasureTheory.Lp.ext ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLpL f_lp,
          f.coeFn_toLp (p := 2) two_ne_zero volume,
          (fℂ.memLp 2 two_ne_zero).coeFn_toLp] with z hz1 hz2 hz3
        rw [hz1, hz2, hz3]; rfl
      have h1' : (FF : EuclideanSpace ℝ (Fin d) → ℂ) =
          ↑↑(𝓕 ((fℂ.memLp 2 two_ne_zero).toLp ⇑fℂ) :
            MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
        congrArg (fun x : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
          (↑↑(𝓕 x : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ)) hf_eq
      rw [h1']
      exact fℂ.integrable.coeFn_fourier_toLp (fℂ.memLp 2 two_ne_zero)
    have hFR_eq : FR = 𝓕 (MeasureTheory.rieszTransformLp ℂ u 2 (by norm_num) ENNReal.ofNat_ne_top
        (MeasureTheory.rieszTransformLp ℂ v 2 (by norm_num) ENNReal.ofNat_ne_top fℂ_lp)) := by
      dsimp only [FR]; rw [hRf_eq]
    rw [hFR_eq]
    filter_upwards [h1, h2, hFF_ae] with ξ hu hv hf
    rw [hu, hv]
    change (-Complex.I * ↑(inner ℝ ξ u / ‖ξ‖)) *
        ((-Complex.I * ↑(inner ℝ ξ v / ‖ξ‖)) * (FF : EuclideanSpace ℝ (Fin d) → ℂ) ξ) = _
    rw [hf]
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
      calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    calc (-Complex.I * ↑(inner ℝ ξ u / ‖ξ‖)) *
          ((-Complex.I * ↑(inner ℝ ξ v / ‖ξ‖)) * 𝓕 (fℂ : _ → ℂ) ξ)
        = ((-Complex.I) * (-Complex.I)) * (↑(inner ℝ ξ u / ‖ξ‖) * ↑(inner ℝ ξ v / ‖ξ‖)) *
          𝓕 (fℂ : _ → ℂ) ξ := by ring
      _ = _ := by rw [hI2, real_inner_comm ξ u, real_inner_comm ξ v]; push_cast; ring
  have hFG_ae : (FG : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 (gℂ : _ → ℂ) := by
    have hg_eq : gℂ_lp = (gℂ.memLp 2 two_ne_zero).toLp ⇑gℂ := by
      refine MeasureTheory.Lp.ext ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL g_lp,
        g.coeFn_toLp (p := 2) two_ne_zero volume,
        (gℂ.memLp 2 two_ne_zero).coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3]; rfl
    have h1 : (FG : EuclideanSpace ℝ (Fin d) → ℂ) =
        ↑↑(𝓕 ((gℂ.memLp 2 two_ne_zero).toLp ⇑gℂ) :
          MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      congrArg (fun x : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
        (↑↑(𝓕 x : MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ)) hg_eq
    rw [h1]
    exact gℂ.integrable.coeFn_fourier_toLp (gℂ.memLp 2 two_ne_zero)
  rw [hre, ← hiso]
  change RCLike.re (inner ℂ FR FG) = _
  rw [MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner FR FG)]
  refine integral_congr_ae ?_
  filter_upwards [hFR_ae, hFG_ae] with ξ hR hG
  rw [hR, hG, RCLike.inner_apply, RCLike.inner_apply, (starRingEnd ℂ).map_mul,
    Complex.conj_ofReal]
  have hmul : (𝓕 (gℂ : _ → ℂ) ξ *
        (↑(-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) * starRingEnd ℂ (𝓕 (fℂ : _ → ℂ) ξ))) =
      ↑(-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) *
        (𝓕 (gℂ : _ → ℂ) ξ * starRingEnd ℂ (𝓕 (fℂ : _ → ℂ) ξ)) := by ring
  change (𝓕 (gℂ : _ → ℂ) ξ *
    (↑(-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) * starRingEnd ℂ (𝓕 (fℂ : _ → ℂ) ξ))).re = _
  rw [hmul, Complex.re_ofReal_mul]

private lemma scalarHeatPairing_eq_fourier {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {T : ℝ} (hT : 0 ≤ T) :
    scalarHeatPairing u v f g T =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (-(1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) *
          (inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) *
          (inner ℂ
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)
            (𝓕 (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ)).re := by
  let fℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  rw [scalarHeatPairing_apply]
  have hpl : ∀ t ∈ Set.Icc 0 T,
      (∫ x : EuclideanSpace ℝ (Fin d),
        heatExt (LineDeriv.lineDerivOp u f) t x * heatExt (LineDeriv.lineDerivOp v g) t x) =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
            (inner ℝ u ξ * inner ℝ v ξ) *
              (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re := fun t ht ↦
    integral_heatExt_lineDerivOp_mul_plancherel u v f g ht.1
  rw [intervalIntegral.integral_congr (fun t ht ↦ hpl t (by rwa [Set.uIcc_of_le hT] at ht)),
    intervalIntegral.integral_of_le hT]
  let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ξ ↦
    (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
      (inner ℝ u ξ * inner ℝ v ξ) *
        (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμT_fin : IsFiniteMeasure μT := ⟨by simp⟩
  have hΨ_int : Integrable (Function.uncurry Ψ) (μT.prod volume) := by
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
      4 * Real.pi ^ 2 * (‖u‖ * ‖v‖) * (SchwartzMap.seminorm ℝ 2 0) (𝓕 fℂ) * ‖(𝓕 gℂ) ξ‖
    have hbound_int : Integrable bound volume := ((𝓕 gℂ).integrable.norm).const_mul _
    have haesm : AEStronglyMeasurable (Function.uncurry Ψ) (μT.prod volume) := by
      have h_exp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * p.1 * ‖p.2‖ ^ 2)) :=
        continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).mul ((continuous_norm.comp continuous_snd).pow 2)))
      have h_dir : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ u p.2 * inner ℝ v p.2) :=
        (continuous_const.inner continuous_snd).mul (continuous_const.inner continuous_snd)
      have h_re : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (inner ℂ ((𝓕 fℂ) p.2) ((𝓕 gℂ) p.2)).re) :=
        Complex.continuous_re.comp
          (((𝓕 fℂ).continuous.comp continuous_snd).inner ((𝓕 gℂ).continuous.comp continuous_snd))
      have h_eq : Function.uncurry Ψ = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * p.1 * ‖p.2‖ ^ 2)) *
            (inner ℝ u p.2 * inner ℝ v p.2) *
            (inner ℂ ((𝓕 fℂ) p.2) ((𝓕 gℂ) p.2)).re := by
        ext ⟨t, ξ⟩
        simp only [Function.uncurry, Ψ, SchwartzMap.fourier_coe]
      rw [h_eq]
      exact ((h_exp.mul h_dir).mul h_re).aestronglyMeasurable
    refine (hbound_int.comp_snd (μ := μT)).mono' haesm ?_
    have h_ae_mem : ∀ᵐ (p : ℝ × EuclideanSpace ℝ (Fin d)) ∂(μT.prod volume),
        p.1 ∈ Set.Ioc 0 T := by
      rw [show μT.prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
          (volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.univ) by
        conv_lhs => rw [← Measure.restrict_univ (μ :=
          (volume : Measure (EuclideanSpace ℝ (Fin d))))]
        rw [Measure.prod_restrict]]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨t, ξ⟩ ht
      exact ht.1
    filter_upwards [h_ae_mem] with ⟨t, ξ⟩ ht_mem
    dsimp only [Function.uncurry, Ψ, bound]
    exact scalarHeatPairing_fourier_term_bound u v f g ht_mem.1.le ξ
  rw [integral_integral_swap hΨ_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Ψ]
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_mul_const]
  by_cases hξ0 : ‖ξ‖ = 0
  · have hξ_eq : ξ = 0 := norm_eq_zero.mp hξ0
    subst hξ_eq; simp
  · have hftc : ∫ t in (0 : ℝ)..T, 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) =
        (1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) / (2 * ‖ξ‖ ^ 2) := by
      let f_anti : ℝ → ℝ := fun t ↦
        (-Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) / (2 * ‖ξ‖ ^ 2)
      have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt f_anti
          (4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) t := fun t _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -8 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)
            (-8 * Real.pi ^ 2 * 1 * ‖ξ‖ ^ 2) t :=
          ((hasDerivAt_id t).const_mul (-8 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)
        have hd2 := ((hd1.exp).neg).div_const (2 * ‖ξ‖ ^ 2)
        refine hd2.congr_deriv ?_
        field_simp [hξ0]; ring
      have hint : IntervalIntegrable
          (fun t ↦ 4 * Real.pi ^ 2 * Real.exp (-8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) volume 0 T :=
        Continuous.intervalIntegrable (by fun_prop) 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp only [f_anti]; simp; ring
    rw [hftc]
    field_simp [hξ0]
    rfl

/-- As `T → ∞`, the scalar directional heat-extension pairing `scalarHeatPairing u v f g T`
converges to the `L^2` pairing `∫ x, (R_u (R_v f)) x * g x`. -/
theorem tendsto_scalarHeatPairing_top {d : ℕ} [NeZero d]
    (u v : EuclideanSpace ℝ (Fin d)) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Filter.Tendsto (fun T : ℝ ↦ scalarHeatPairing u v f g T) Filter.atTop
      (nhds (∫ x : EuclideanSpace ℝ (Fin d),
        ((MeasureTheory.rieszTransformRealLp u 2 (by norm_num) ENNReal.ofNat_ne_top)
          ((MeasureTheory.rieszTransformRealLp v 2 (by norm_num) ENNReal.ofNat_ne_top)
            (f.toLp 2 volume)) x) *
          (g.toLp 2 volume x))) := by
  let fℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) g
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    (‖u‖ * ‖v‖) * (SchwartzMap.seminorm ℝ 0 0) (𝓕 fℂ) * ‖(𝓕 gℂ) ξ‖
  have hbound_int : Integrable bound volume := ((𝓕 gℂ).integrable.norm).const_mul _
  have hdom : Filter.Tendsto
      (fun T : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
        (-(1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) *
          (inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) *
          (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re)
      Filter.atTop
      (nhds (∫ ξ : EuclideanSpace ℝ (Fin d),
        (-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) *
          (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.mp (eventually_ge_atTop 0) (Eventually.of_forall fun T _ ↦ ?_)
      refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          -(1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) *
            (inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)) :=
        ((measurable_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2))).measurable).neg.mul
          (((continuous_const.inner continuous_id).mul
            (continuous_const.inner continuous_id)).measurable.div
            (continuous_norm.pow 2).measurable))
      have h2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re) := by
        simp_rw [← SchwartzMap.fourier_coe]
        exact Complex.continuous_re.comp ((𝓕 fℂ).continuous.inner (𝓕 gℂ).continuous)
      exact h1.mul h2.measurable
    · refine Eventually.mp (eventually_ge_atTop 0) (Eventually.of_forall fun T hT ↦
        Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hexp0 : 0 ≤ 1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2 := by positivity
          linarith))
      have hexp1 : 1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2) ≤ 1 := by
        linarith [Real.exp_pos (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)]
      have hq : |inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2| ≤ ‖u‖ * ‖v‖ := by
        by_cases hξ0 : ‖ξ‖ = 0
        · rw [hξ0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, abs_zero]
          positivity
        · rw [abs_div, abs_pow, abs_of_nonneg (norm_nonneg ξ),
            div_le_iff₀ (sq_pos_of_ne_zero hξ0)]
          exact abs_inner_mul_inner_le u v ξ
      have hin : |(inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re| ≤
          ‖(𝓕 fℂ) ξ‖ * ‖(𝓕 gℂ) ξ‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hdec := SchwartzMap.le_seminorm ℝ 0 0 (𝓕 fℂ) ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hdec
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hexp0]
      calc (1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) *
            |inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2| *
            |(inner ℂ (𝓕 (fℂ : _ → ℂ) ξ) (𝓕 (gℂ : _ → ℂ) ξ)).re|
          ≤ 1 * (‖u‖ * ‖v‖) * (‖(𝓕 fℂ) ξ‖ * ‖(𝓕 gℂ) ξ‖) := by gcongr
        _ = (‖u‖ * ‖v‖) * (‖(𝓕 fℂ) ξ‖ * ‖(𝓕 gℂ) ξ‖) := by ring
        _ ≤ (‖u‖ * ‖v‖) * ((SchwartzMap.seminorm ℝ 0 0) (𝓕 fℂ) * ‖(𝓕 gℂ) ξ‖) := by gcongr
        _ = bound ξ := by dsimp only [bound]; ring
    · refine Eventually.of_forall fun ξ ↦ ?_
      by_cases hξ0 : ‖ξ‖ = 0
      · have hξ_eq : ξ = 0 := norm_eq_zero.mp hξ0
        subst hξ_eq; simp
      · have hpos : 0 < 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
        have hexp_lim : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2))
            Filter.atTop (nhds 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [Filter.tendsto_atBot]
          intro b
          refine eventually_atTop.mpr ⟨(-b) / (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2), fun T hT ↦ ?_⟩
          have h1 := (div_le_iff₀ hpos).mp hT
          linarith
        have hlim : Filter.Tendsto
            (fun T : ℝ ↦ -(1 - Real.exp (-8 * Real.pi ^ 2 * T * ‖ξ‖ ^ 2)) *
              (inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2))
            Filter.atTop (nhds (-(inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2))) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).neg.mul_const
            (inner ℝ u ξ * inner ℝ v ξ / ‖ξ‖ ^ 2)
        exact hlim.mul_const _
  rw [integral_rieszTransformRealLp_comp_mul_plancherel u v f g]
  exact hdom.congr' (Eventually.mp (eventually_ge_atTop 0)
    (Eventually.of_forall fun T hT ↦ (scalarHeatPairing_eq_fourier u v f g hT).symm))

/-! ### Multi-column and matrix heat-extension pairings -/

private def compProj {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (p : Fin d × ι) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj p) F

private lemma heatExt_compProj_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (p : Fin d × ι) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (heatExt F t x).ofLp p = heatExt (compProj F p) t x := by
  change (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ) (heatExt F t x) = _
  exact clm_heatExt_eq (EuclideanSpace.proj p) F t x

private lemma compProj_lineDerivOp {d : ℕ} {ι : Type*} [Fintype ι]
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (u : EuclideanSpace ℝ (Fin d)) (p : Fin d × ι) :
    compProj (LineDeriv.lineDerivOp u F) p = LineDeriv.lineDerivOp u (compProj F p) := by
  ext x
  rw [compProj, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply,
    SchwartzMap.lineDerivOp_apply]
  have hdiff : DifferentiableAt ℝ
      (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × ι)) x :=
    F.differentiableAt
  have h1 : lineDeriv ℝ (fun y ↦ compProj F p y) x u =
      (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ)
        (lineDeriv ℝ (F : _ → _) x u) := by
    change lineDeriv ℝ ((EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ) ∘ F) x u =
      _
    rw [hdiff.lineDeriv_eq_fderiv,
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ).differentiableAt.comp x
        hdiff).lineDeriv_eq_fderiv,
      fderiv_comp _ (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ).differentiableAt
        hdiff,
      (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d × ι) →L[ℝ] ℝ).fderiv,
      ContinuousLinearMap.comp_apply]
  exact h1.symm

private lemma integrable_heatExt_compProj_mul {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (t : ℝ) (i m : Fin d) (l : ι) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)) volume := by
  let f := LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (compProj F (m, l))
  let g := LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) (compProj G (i, l))
  have h1 : MemLp (heatExt f (max t 0)) 2 volume :=
    memLp_heatExt f (by norm_num : (1 : ENNReal) ≤ 2) (le_max_right t 0)
  have h2 : MemLp (heatExt g (max t 0)) 2 volume :=
    memLp_heatExt g (by norm_num : (1 : ENNReal) ≤ 2) (le_max_right t 0)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)) =
      fun x ↦ heatExt f (max t 0) x * heatExt g (max t 0) x := by
    funext x
    rw [heatExt_compProj_eq, compProj_lineDerivOp, heatExt_compProj_eq, compProj_lineDerivOp]
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, heatExt_of_nonpos _ ht, heatExt_zero,
        heatExt_of_nonpos _ ht, heatExt_zero]
    · rw [max_eq_left ht]
  rw [heq]
  exact h1.integrable_mul h2

/-- Continuous space-time heat-extension pairing between `Fin d × ι`-valued Schwartz
functions `F` and `G` over `[0, T]`, defined for all `d : ℕ` and `[Fintype ι]`. -/
def heatPairing {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι)))
    (T : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin d),
    ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)

/-- Definitional unfolding of `heatPairing`. -/
theorem heatPairing_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι))) (T : ℝ) :
    heatPairing F G T =
      -2 * ∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l) := by
  rw [heatPairing]

private lemma integral_heatPairing_spatial_eq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι))) (t : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)) =
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        ∫ x : EuclideanSpace ℝ (Fin d),
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
            (SchwartzMap.postcompCLM (EuclideanSpace.proj (m, l)) F)) t x *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ))
            (SchwartzMap.postcompCLM (EuclideanSpace.proj (i, l)) G)) t x := by
  have hint := fun i m l ↦ integrable_heatExt_compProj_mul F G t i m l
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint i m l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    hint i m l]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint i m l]
  refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x).ofLp (m, l) *
    (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x).ofLp (i, l) = _
  rw [heatExt_compProj_eq, compProj_lineDerivOp, heatExt_compProj_eq, compProj_lineDerivOp]
  rfl

private lemma intervalIntegrable_finset_sum {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  convert IntervalIntegrable.sum s hf using 1
  ext t
  simp only [Finset.sum_apply]

private lemma intervalIntegral_finset_sum {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    rw [show (fun t ↦ f i t + ∑ j ∈ s, f j t) = fun t ↦ f i t + (∑ j ∈ s, f j) t by
        ext t; simp,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (IntervalIntegrable.sum s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))),
      show (fun t ↦ (∑ j ∈ s, f j) t) = fun t ↦ ∑ j ∈ s, f j t by ext t; simp,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Decomposition of the multi-column heat pairing `heatPairing F G T` as a finite sum of
canonical scalar pairings `scalarHeatPairing`. -/
theorem heatPairing_eq_sum_scalarHeatPairing {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι))) (T : ℝ) :
    heatPairing F G T =
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        scalarHeatPairing (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single m (1 : ℝ))
          (SchwartzMap.postcompCLM (EuclideanSpace.proj (m, l)) F)
          (SchwartzMap.postcompCLM (EuclideanSpace.proj (i, l)) G) T := by
  let S : Fin d → Fin d → ι → ℝ → ℝ := fun i m l t ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (compProj F (m, l))) t x *
      heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) (compProj G (i, l))) t x
  have hint_t : ∀ i m : Fin d, ∀ l : ι, IntervalIntegrable (S i m l) volume 0 T := fun i m l ↦
    (continuous_scalarHeatPairing_integrand
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single m (1 : ℝ))
      (compProj F (m, l)) (compProj G (i, l))).intervalIntegrable 0 T
  rw [heatPairing_apply]
  have h1 : (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)) =
      fun t ↦ ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι, S i m l t :=
    funext fun t ↦ integral_heatPairing_spatial_eq_sum F G t
  have h_int_m : ∀ (i m : Fin d),
      IntervalIntegrable (fun t ↦ ∑ l : ι, S i m l t) volume 0 T := fun i m ↦
    intervalIntegrable_finset_sum Finset.univ fun l _ ↦ hint_t i m l
  have h_int_i : ∀ i : Fin d,
      IntervalIntegrable (fun t ↦ ∑ m : Fin d, ∑ l : ι, S i m l t) volume 0 T := fun i ↦
    intervalIntegrable_finset_sum Finset.univ fun m _ ↦ h_int_m i m
  rw [h1, intervalIntegral_finset_sum Finset.univ
    (f := fun i t ↦ ∑ m : Fin d, ∑ l : ι, S i m l t) (fun i _ ↦ h_int_i i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ
    (f := fun m t ↦ ∑ l : ι, S i m l t) (fun m _ ↦ h_int_m i m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ (f := fun l t ↦ S i m l t) fun l _ ↦
    hint_t i m l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (scalarHeatPairing_apply _ _ _ _ T).symm

/-- Continuity on `[0, ∞)` of the multi-column spatial heat-gradient pairing integrand for all
`d : ℕ` and `[Fintype ι]`. -/
theorem continuousOn_heatPairing_integrand {d : ℕ} {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι))) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l))
      (Set.Ici 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ ∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        ∫ x : EuclideanSpace ℝ (Fin d),
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
            (SchwartzMap.postcompCLM (EuclideanSpace.proj (m, l)) F)) t x *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ))
            (SchwartzMap.postcompCLM (EuclideanSpace.proj (i, l)) G)) t x) :=
    continuous_multiset_sum Finset.univ.val fun i _ ↦
      continuous_multiset_sum Finset.univ.val fun m _ ↦
        continuous_multiset_sum Finset.univ.val fun l _ ↦
          continuous_scalarHeatPairing_integrand _ _ _ _
  exact hcont.continuousOn.congr fun t _ ↦ integral_heatPairing_spatial_eq_sum F G t

/-- As `T → ∞`, the generalized `Fintype`-column pairing `heatPairing F G T` converges to the
sum of `L^2` pairings with `R_{e_i} R_{e_m}`. -/
theorem tendsto_heatPairing_sum_top {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × ι))) :
    Filter.Tendsto (fun T : ℝ ↦ heatPairing F G T) Filter.atTop
      (nhds (∑ i : Fin d, ∑ m : Fin d, ∑ l : ι,
        ∫ x : EuclideanSpace ℝ (Fin d),
          ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2
            (by norm_num) ENNReal.ofNat_ne_top)
            ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single m (1 : ℝ)) 2
              (by norm_num) ENNReal.ofNat_ne_top)
              ((SchwartzMap.postcompCLM (EuclideanSpace.proj (m, l)) F).toLp 2 volume)) x) *
            ((SchwartzMap.postcompCLM (EuclideanSpace.proj (i, l)) G).toLp 2 volume x))) := by
  simp_rw [heatPairing_eq_sum_scalarHeatPairing]
  refine tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_finsetSum Finset.univ fun l _ ↦ ?_
  exact tendsto_scalarHeatPairing_top _ _ _ _

/-- As `T → ∞`, the continuous heat-extension pairing `heatPairing F G T` converges to the
`L^2` inner product
`∫ x, inner ℝ (rieszTensorMatrixLp d hd 2 ... (F.toLp 2 volume) x) (G.toLp 2 volume x)`. -/
theorem tendsto_heatPairing_top {d : ℕ} (hd : 2 ≤ d)
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    Filter.Tendsto (fun T : ℝ ↦ heatPairing F G T) Filter.atTop
      (nhds (∫ x : EuclideanSpace ℝ (Fin d),
        inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
          (F.toLp 2 volume) x) (G.toLp 2 volume x))) := by
  have : NeZero d := ⟨by omega⟩
  let F₂ := F.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let G₂ := G.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let Rop := MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
  have htarget_eq :
      ∫ x : EuclideanSpace ℝ (Fin d), inner ℝ (Rop F₂ x) (G₂ x) =
        ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          ∫ x : EuclideanSpace ℝ (Fin d),
            ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2
              (by norm_num) ENNReal.ofNat_ne_top)
              ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single m (1 : ℝ)) 2
                (by norm_num) ENNReal.ofNat_ne_top)
                ((compProj F (m, l)).toLp 2 volume)) x) *
              ((compProj G (i, l)).toLp 2 volume x) := by
    have hcoord_inner : ∀ x : EuclideanSpace ℝ (Fin d),
        inner ℝ (Rop F₂ x) (G₂ x) =
          ∑ i : Fin d, ∑ l : Fin d, (Rop F₂ x).ofLp (i, l) * (G₂ x).ofLp (i, l) := fun x ↦ by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hint_il : ∀ i l : Fin d,
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (Rop F₂ x).ofLp (i, l) * (G₂ x).ofLp (i, l)) volume := fun i l ↦ by
      have h1 : MemLp (fun x ↦ (Rop F₂ x).ofLp (i, l)) 2 volume :=
        (Lp.memLp _).ae_eq
          ((EuclideanSpace.proj (i, l) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).coeFn_compLpL
            (Rop F₂))
      have h2 : MemLp (fun x ↦ (G₂ x).ofLp (i, l)) 2 volume :=
        (Lp.memLp _).ae_eq
          ((EuclideanSpace.proj (i, l) : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).coeFn_compLpL
            G₂)
      change Integrable ((fun x ↦ (Rop F₂ x).ofLp (i, l)) * (fun x ↦ (G₂ x).ofLp (i, l))) volume
      exact h1.integrable_mul h2
    simp_rw [hcoord_inner]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      hint_il i l]
    simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint_il _ l]
    have hterm_il : ∀ i l : Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d), (Rop F₂ x).ofLp (i, l) * (G₂ x).ofLp (i, l) =
          ∑ m : Fin d, ∫ x : EuclideanSpace ℝ (Fin d),
            ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2
              (by norm_num) ENNReal.ofNat_ne_top)
              ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single m (1 : ℝ)) 2
                (by norm_num) ENNReal.ofNat_ne_top)
                ((compProj F (m, l)).toLp 2 volume)) x) *
              ((compProj G (i, l)).toLp 2 volume x) := by
      intro i l
      have hcoord_ae := MeasureTheory.rieszTensorMatrixLp_coord_ae d hd 2 (by norm_num)
        ENNReal.ofNat_ne_top F₂ i l
      have hG_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦ (G₂ x).ofLp (i, l)) =ᵐ[volume]
          fun x ↦ compProj G (i, l) x := by
        filter_upwards [G.coeFn_toLp (p := 2) two_ne_zero volume] with x hx
        rw [hx]; rfl
      have hFm : ∀ m : Fin d,
          ((EuclideanSpace.proj (m, l) : _ →L[ℝ] ℝ).compLpL 2 volume F₂) =
            (compProj F (m, l)).toLp 2 volume := by
        intro m
        refine MeasureTheory.Lp.ext ?_
        have h4 := (EuclideanSpace.proj (m, l) : _ →L[ℝ] ℝ).coeFn_compLpL F₂
        filter_upwards [h4, F.coeFn_toLp (p := 2) two_ne_zero volume,
          (compProj F (m, l)).coeFn_toLp (p := 2) two_ne_zero volume] with z hz1 hz2 hz3
        rw [hz1, hz2, hz3]; rfl
      have hmul_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (Rop F₂ x).ofLp (i, l) * (G₂ x).ofLp (i, l)) =ᵐ[volume]
          fun x ↦ ∑ m : Fin d,
            ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2
              (by norm_num) ENNReal.ofNat_ne_top)
              ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single m (1 : ℝ)) 2
                (by norm_num) ENNReal.ofNat_ne_top)
                ((compProj F (m, l)).toLp 2 volume)) x) *
              ((compProj G (i, l)).toLp 2 volume x) := by
        filter_upwards [hcoord_ae, hG_ae,
          (compProj G (i, l)).coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2 h3
        change (Rop F₂ x).ofLp (i, l) * (G₂ x).ofLp (i, l) = _
        rw [h1, h2, ← h3, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hFm m]
      rw [integral_congr_ae hmul_ae]
      have hint_m : ∀ m : Fin d,
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2
              (by norm_num) ENNReal.ofNat_ne_top)
              ((MeasureTheory.rieszTransformRealLp (EuclideanSpace.single m (1 : ℝ)) 2
                (by norm_num) ENNReal.ofNat_ne_top)
                ((compProj F (m, l)).toLp 2 volume)) x) *
              ((compProj G (i, l)).toLp 2 volume x)) volume := fun m ↦
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      exact integral_finsetSum Finset.univ fun m _ ↦ hint_m m
    simp_rw [hterm_il]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [htarget_eq]
  exact tendsto_heatPairing_sum_top F G

end PaperLib.HarmonicAnalysis

end

end
