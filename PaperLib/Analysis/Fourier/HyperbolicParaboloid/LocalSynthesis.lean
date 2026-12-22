/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SlabExtension
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SmallCapGeometry

import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Projection
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Localized $L^q$ Synthesis Bounds for Small-Cap Frequency Partitions

Slice extraction `hpFinSliceCLM` and smooth small-cap synthesis operator `hpSmallCapSynthCLM` on
`ℓ²(L²(ℝ^{m + 1}))`, together with the sharp `(q, q)` simple-function estimate (`2 < q`)
`exists_eLpNorm_hpSmallCapSynthCLM_Lq_le` proved by spatial bump localization, the parabolic slab
extension bound (`SlabExtension`), bounded cube overlap (`SmallCapGeometry`), Hausdorff–Young,
weighted Hölder interpolation, dilation identities, and Young's convolution inequality.

## Main declarations

* `MeasureTheory.hpFinSliceCLM`, `MeasureTheory.coeFn_hpFinSliceCLM`: continuous coordinate slice
  extraction `Lp ℂ 2 (count.prod volume) →L[ℂ] Lp ℂ 2 volume`.
* `MeasureTheory.eLpNorm_finCount_prod_eq`, `MeasureTheory.eLpNorm_finCount_prod_two_sq`:
  identification of `Lp` norms on `Fin k × EuclideanSpace ℝ (Fin d)` with `ℓ^p(L^p)` sums.
* `MeasureTheory.hpSmallCapSynthCLM`, `MeasureTheory.hpSmallCapSynthCLM_def`,
  `MeasureTheory.hpSmallCapSynthCLM_apply`: smooth small-cap synthesis operator
  `∑ j, M_{η_j} ∘ hpFinSliceCLM j`.
* `MeasureTheory.exists_eLpNorm_hpSmallCapSynthCLM_Lq_le`: localized `(q, q)` simple-function
  bound with scale factor `R ^ (m - (2 m + 1) / q)`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise SchwartzMap Convolution

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Product `ℓ^p(L^p)` norms, slice extraction, and synthesis operator -/

section SliceAndSynthesisOp

private theorem eLpNorm_rpow_ofReal_eq_lintegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hf, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one]

private theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (⇑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem eLpNorm_count_fin {k : ℕ} (g : Fin k → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm g p Measure.count = (∑ j : Fin k, g j ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (Measurable.of_discrete (f := g)).aestronglyMeasurable]
  simp only [eNorm_eq_self, lintegral_count, tsum_fintype]

/-- The `L^p` norm (`0 < p < ∞`) on `Fin k × EuclideanSpace ℝ (Fin d)` equipped with
`Measure.count.prod volume` equals
`(∑ j, eLpNorm (f (j, ·)) p volume ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem eLpNorm_finCount_prod_eq {d k : ℕ} {f : Fin k × EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hf : AEStronglyMeasurable f ((Measure.count : Measure (Fin k)).prod volume)) :
    eLpNorm f p ((Measure.count : Measure (Fin k)).prod volume) =
      (∑ j : Fin k, eLpNorm (fun y ↦ f (j, y)) p volume ^ p.toReal) ^ (1 / p.toReal) := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf, eLpNorm_count_fin _ hp0 hp_top]

/-- Squared `L²` norm identity for elements of `Lp ℂ 2 (Measure.count.prod volume)`. -/
theorem eLpNorm_finCount_prod_two_sq {d k : ℕ}
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    eLpNorm u 2 ((Measure.count : Measure (Fin k)).prod volume) ^ (2 : ℝ) =
      ∑ j : Fin k, eLpNorm (fun y ↦ u (j, y)) 2 volume ^ (2 : ℝ) := by
  rw [eLpNorm_finCount_prod_eq two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
    ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]

private theorem memLp_fin_slice_two {d k : ℕ}
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) (j : Fin k) :
    MemLp (fun x ↦ u (j, x)) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((by
    rw [← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2),
      eLpNorm_finCount_prod_two_sq u]
    exact Finset.single_le_sum (f := fun i : Fin k ↦ eLpNorm (fun y ↦ u (i, y)) 2 volume ^ (2 : ℝ))
      (fun _ _ ↦ zero_le) (Finset.mem_univ j) :
    eLpNorm (fun x ↦ u (j, x)) 2 volume ≤
      eLpNorm u 2 ((Measure.count : Measure (Fin k)).prod volume)).trans_lt (Lp.eLpNorm_lt_top u))

/-- Continuous coordinate-slice extraction `u ↦ u (j, ·)` on `Lp ℂ 2 (count.prod volume)`. -/
def hpFinSliceCLM {d k : ℕ} (j : Fin k) :
    Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_fin_slice_two u j).toLp (fun x ↦ u (j, x))
      map_add' := fun u₁ u₂ ↦ Lp.ext <| by
        have hae := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_add u₁ u₂)) j
        filter_upwards [(memLp_fin_slice_two (u₁ + u₂) j).coeFn_toLp,
          (memLp_fin_slice_two u₁ j).coeFn_toLp, (memLp_fin_slice_two u₂ j).coeFn_toLp,
          Lp.coeFn_add ((memLp_fin_slice_two u₁ j).toLp _)
            ((memLp_fin_slice_two u₂ j).toLp _), hae] with x h12 h1 h2 hadd hx
        rw [h12, hx, Pi.add_apply, hadd, Pi.add_apply, h1, h2]
      map_smul' := fun c u ↦ Lp.ext <| by
        have hae := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)) j
        filter_upwards [(memLp_fin_slice_two (c • u) j).coeFn_toLp,
          (memLp_fin_slice_two u j).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fin_slice_two u j).toLp _), hae] with x hcu hu hsm hx
        rw [hcu, hx, Pi.smul_apply, RingHom.id_apply, hsm, Pi.smul_apply, hu] }
    1 fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (by
        rw [← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2),
          eLpNorm_finCount_prod_two_sq u]
        exact Finset.single_le_sum
          (f := fun i : Fin k ↦ eLpNorm (fun y ↦ u (i, y)) 2 volume ^ (2 : ℝ))
          (fun _ _ ↦ zero_le) (Finset.mem_univ j))

/-- Almost-everywhere representative of `hpFinSliceCLM j u`. -/
theorem coeFn_hpFinSliceCLM {d k : ℕ} (j : Fin k)
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    ⇑(hpFinSliceCLM j u) =ᵐ[volume] fun x ↦ u (j, x) :=
  (memLp_fin_slice_two u j).coeFn_toLp

/-- Smooth small-cap Fourier synthesis operator on `Lp ℂ 2 (count.prod volume)` associated to
centers `hpSmallCapCenter v R (cOf j)` and symbol radius `K * R⁻¹` (`0 < K * R⁻¹`). -/
def hpSmallCapSynthCLM {m k : ℕ} (v : Fin m → ℝ) {R K : ℝ} (hK : 0 < K * R⁻¹)
    (cOf : Fin k → Fin m → ℤ) :
    Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) :=
  ∑ j : Fin k, (Lp.fourierMultiplierCLM ℂ
    ((smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hK).toLp ∞ volume)).comp
      (hpFinSliceCLM j)

theorem hpSmallCapSynthCLM_def {m k : ℕ} (v : Fin m → ℝ) {R K : ℝ} (hK : 0 < K * R⁻¹)
    (cOf : Fin k → Fin m → ℤ) :
    hpSmallCapSynthCLM v hK cOf = ∑ j : Fin k, (Lp.fourierMultiplierCLM ℂ
      ((smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hK).toLp ∞ volume)).comp
        (hpFinSliceCLM j) := by
  unfold hpSmallCapSynthCLM; rfl

@[simp]
theorem hpSmallCapSynthCLM_apply {m k : ℕ} (v : Fin m → ℝ) {R K : ℝ} (hK : 0 < K * R⁻¹)
    (cOf : Fin k → Fin m → ℤ)
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))) :
    hpSmallCapSynthCLM v hK cOf u = ∑ j : Fin k,
      (Lp.fourierMultiplierCLM ℂ
        ((smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hK).toLp ∞ volume))
        (hpFinSliceCLM j u) := by
  rw [hpSmallCapSynthCLM_def, sum_apply]; rfl

end SliceAndSynthesisOp

/-! ### Localization, weighted Hölder, and `(q, q)` simple-function estimate -/

section LocalSlabBound

private theorem eLpNorm_fourierInv_smoothCubeSymbol {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    eLpNorm (𝓕⁻ (smoothCubeSymbol a hr : EuclideanSpace ℝ (Fin d) → ℂ)) 1 volume =
      eLpNorm (𝓕⁻ (cubeBumpSchwartz d : EuclideanSpace ℝ (Fin d) → ℂ)) 1 volume := by
  let Ar : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  rw [show smoothCubeSymbol a hr = affineSchwartz (cubeBumpSchwartz d) Ar (-(r⁻¹ • a)) by
    ext ξ; simp [Ar, smoothCubeSymbol_apply, affineSchwartz_apply, sub_eq_add_neg],
    eLpNorm_fourierInv_affineSchwartz]

private theorem schwartz_fourierInv_conv_props {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume) :
    let G : EuclideanSpace ℝ (Fin d) → ℂ :=
      ⇑(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f
    Continuous G ∧ Integrable G volume ∧ (∀ ξ, 𝓕 G ξ = σ ξ * 𝓕 f ξ) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
        eLpNorm G p volume ≤
          eLpNorm (𝓕⁻ (σ : EuclideanSpace ℝ (Fin d) → ℂ)) 1 volume * eLpNorm f p volume := by
  intro G
  have hcont : Continuous G := by
    obtain ⟨C, _, hC⟩ := (𝓕⁻ σ).decay 0 0
    rw [show G = fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ t : EuclideanSpace ℝ (Fin d),
          ((𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x - t) : ℂ) * f t by
      ext x; rw [show G x = _ from MeasureTheory.convolution_eq_swap ..]; simp]
    refine continuous_of_dominated (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (bound := fun t ↦ C * ‖f t‖)
      (fun x ↦ (((𝓕⁻ σ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        |>.mul hf_int.aestronglyMeasurable))
      (fun x ↦ ae_of_all _ fun t ↦ by
        rw [norm_mul]; gcongr
        simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC (x - t))
      (hf_int.norm.const_mul C) (ae_of_all _ fun t ↦
        ((𝓕⁻ σ).continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
  refine ⟨hcont, (𝓕⁻ σ).integrable.integrable_convolution (ContinuousLinearMap.lsmul ℂ ℂ) hf_int,
    fun ξ ↦ ?_, fun {p} hp ↦ ?_⟩
  · rw [Real.fourier_smul_convolution_eq (𝓕⁻ σ).integrable hf_int ξ,
      ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, smul_eq_mul]
  · rw [← SchwartzMap.fourierInv_coe]
    refine (eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℂ ℂ)
      (𝓕⁻ σ).continuous.aestronglyMeasurable hf_int.aestronglyMeasurable hp).trans ?_
    grw [ContinuousLinearMap.opENorm_lsmul_le, one_mul]

private theorem fourier_schwartz_mul_integrable {d : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume) (ζ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ φ x * f x) ζ =
      ∫ ω, 𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) ω * 𝓕 f (ζ - ω) := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
  have hΦ_eq : 𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) = Φ := (SchwartzMap.fourier_coe φ).symm
  have hinv : ∀ x, φ x = ∫ ω, (Real.fourierChar ⟪ω, x⟫ : ℂ) * Φ ω := fun x ↦ by
    have h := congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable
      (hΦ_eq ▸ (𝓕 φ).integrable)) x
    simp only [hΦ_eq, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul] at h; exact h.symm
  let P (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
    (Real.fourierChar (-⟪p.1, ζ⟫) : ℂ) * ((Real.fourierChar ⟪p.2, p.1⟫ : ℂ) * Φ p.2) * f p.1
  have hP_int : Integrable P (volume.prod volume) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar (-⟪p.1, ζ⟫) : ℂ) * ((Real.fourierChar ⟪p.2, p.1⟫ : ℂ) * Φ p.2) :=
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_const).neg)).mul
        ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_fst))).mul ((𝓕 φ).continuous.comp continuous_snd))
    exact (hf_int.norm.mul_prod (𝓕 φ).integrable.norm).mono'
      (hc.aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_fst)
      (ae_of_all _ fun p ↦ by simp [P, Φ, mul_comm ‖(𝓕 φ) p.2‖ ‖f p.1‖])
  have hlhs : 𝓕 (fun x ↦ φ x * f x) ζ = ∫ x, ∫ ω, P (x, ω) := by
    rw [Real.fourier_eq]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, hinv x, P]
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hlhs, integral_integral_swap hP_int, hΦ_eq]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hchar : ∀ x : EuclideanSpace ℝ (Fin d),
      P (x, ω) = Φ ω * ((Real.fourierChar (-⟪x, ζ - ω⟫) : ℂ) * f x) := fun x ↦ by
    have h2 : (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪ω, x⟫ : ℂ) =
        (Real.fourierChar (-⟪x, ζ - ω⟫) : ℂ) := by
      rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
        show -⟪x, ζ⟫ + ⟪ω, x⟫ = -⟪x, ζ - ω⟫ by rw [real_inner_comm x ω, inner_sub_right]; ring]
    dsimp only [P]
    calc (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * ((Real.fourierChar ⟪ω, x⟫ : ℂ) * Φ ω) * f x
        = Φ ω * (((Real.fourierChar (-⟪x, ζ⟫) : ℂ) * (Real.fourierChar ⟪ω, x⟫ : ℂ)) * f x) := by
          ring
      _ = Φ ω * ((Real.fourierChar (-⟪x, ζ - ω⟫) : ℂ) * f x) := by rw [h2]
  simp_rw [hchar]; rw [integral_const_mul, Real.fourier_eq]; simp [Circle.smul_def]

private theorem lintegral_locBump_rpow_x {d : ℕ} {R : ℝ} (hR : 0 < R) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ x, ‖locBump hR y x‖ₑ ^ s) = ENNReal.ofReal (R ^ d) * ∫⁻ z, ‖unitLocBump d z‖ₑ ^ s := by
  rw [show (fun x ↦ ‖locBump hR y x‖ₑ ^ s) = fun x ↦ ‖unitLocBump d (R⁻¹ • (-y + x))‖ₑ ^ s by
      ext x; simp [locBump_apply, sub_eq_add_neg, add_comm],
    lintegral_add_left_eq_self (fun u ↦ ‖unitLocBump d (R⁻¹ • u)‖ₑ ^ s) (-y),
    Measure.lintegral_comp_inv_smul volume (fun z ↦ ‖unitLocBump d z‖ₑ ^ s) hR.ne',
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR d)]

private theorem lintegral_locBump_rpow_y {d : ℕ} {R : ℝ} (hR : 0 < R) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ y, ‖locBump hR y x‖ₑ ^ s) = ENNReal.ofReal (R ^ d) * ∫⁻ z, ‖unitLocBump d z‖ₑ ^ s := by
  rw [show (fun y ↦ ‖locBump hR y x‖ₑ ^ s) = fun y ↦ ‖unitLocBump d ((-R⁻¹) • (-x + y))‖ₑ ^ s by
      ext y; simp only [locBump_apply]; congr 2
      rw [smul_sub, neg_smul, smul_add, smul_neg, neg_add, neg_neg, sub_eq_add_neg],
    lintegral_add_left_eq_self (fun u ↦ ‖unitLocBump d ((-R⁻¹) • u)‖ₑ ^ s) (-x),
    Measure.lintegral_comp_smul volume (fun z ↦ ‖unitLocBump d z‖ₑ ^ s)
      (neg_ne_zero.mpr (inv_ne_zero hR.ne')),
    finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos hR, inv_pow, inv_inv]

private theorem unitLocBump_lintegral_pos_lt_top (d : ℕ) {s : ℝ} (hs1 : 1 ≤ s) :
    0 < (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖unitLocBump d z‖ₑ ^ s) ∧
      (∫⁻ z : EuclideanSpace ℝ (Fin d), ‖unitLocBump d z‖ₑ ^ s) < ∞ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  refine ⟨(Metric.measure_ball_pos (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 0
      zero_lt_one).trans_le ?_, ?_⟩
  · calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
        = ∫⁻ _z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖unitLocBump d z‖ₑ ^ s :=
          setLIntegral_mono' measurableSet_ball fun z hz ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hz
            have h1 : (1 : ℝ≥0∞) ≤ ‖unitLocBump d z‖ₑ := by
              rw [← ofReal_norm]; exact ENNReal.one_le_ofReal.mpr (one_le_norm_unitLocBump hz.le)
            simpa using ENNReal.rpow_le_rpow h1 hs0.le
      _ ≤ ∫⁻ z, ‖unitLocBump d z‖ₑ ^ s := setLIntegral_le_lintegral _ _
  · have hmem : MemLp (unitLocBump d) (ENNReal.ofReal s) volume :=
      MemLp.of_le_of_le (memLp_one_iff_integrable.mpr (unitLocBump d).integrable)
        ((unitLocBump d).memLp ∞ ENNReal.top_ne_zero volume) one_ne_zero
        (ENNReal.one_le_ofReal.mpr hs1) le_top
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne'
        ENNReal.ofReal_ne_top (unitLocBump d).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs0.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hs0)).mp hlt

private theorem weighted_holder_locBump {d : ℕ} {q : ℝ} (hq2 : 2 < q)
    (ψ g : EuclideanSpace ℝ (Fin d) → ℂ) (hψ : Measurable ψ) (hg : Measurable g) :
    (∫⁻ x, ‖ψ x * g x‖ₑ ^ (q / (q - 1))) ^ (q - 1) ≤
      (∫⁻ x, ‖ψ x‖ₑ ^ (q / (q - 1))) ^ (q - 2) *
        ∫⁻ x, ‖ψ x‖ₑ ^ (q / (q - 1)) * ‖g x‖ₑ ^ q := by
  let q' : ℝ := q / (q - 1); let r₁ : ℝ := q - 1; let r₂ : ℝ := (q - 1) / (q - 2)
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  have hr₁_gt1 : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  have hr₂_pos : 0 < r₂ := div_pos hr₁_pos hqm2
  have hq'_pos : 0 < q' := div_pos hq0 hqm1
  have hr_conj : Real.HolderConjugate r₁ r₂ := by
    rw [Real.holderConjugate_iff]
    exact ⟨hr₁_gt1, by dsimp [r₁, r₂]; field_simp [hqm1.ne', hqm2.ne']; ring⟩
  have hsplit : ∀ x, ‖ψ x * g x‖ₑ ^ q' =
      (‖ψ x‖ₑ ^ (q' / r₁) * ‖g x‖ₑ ^ q') * (‖ψ x‖ₑ ^ (q' / r₂)) := fun x ↦ by
    have hexp : q' / r₁ + q' / r₂ = q' := by
      dsimp [r₁, r₂]; field_simp [hqm1.ne', hqm2.ne']; ring
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
      show ‖ψ x‖ₑ ^ q' = ‖ψ x‖ₑ ^ (q' / r₁) * ‖ψ x‖ₑ ^ (q' / r₂) by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hexp]]; ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hr_conj
    ((hψ.eNorm.pow_const (q' / r₁)).mul (hg.eNorm.pow_const q')).aemeasurable
    (hψ.eNorm.pow_const (q' / r₂)).aemeasurable
  have hpow := ENNReal.rpow_le_rpow ((lintegral_congr hsplit).trans_le hhold) hr₁_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr₁_pos.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (1 / r₂) * r₁ = q - 2 by dsimp [r₁, r₂]; rw [one_div_div, div_mul_cancel₀ _ hr₁_pos.ne'],
    mul_comm] at hpow
  refine hpow.trans_eq <| congrArg₂ (· * ·) (congrArg (· ^ (q - 2)) (lintegral_congr fun x ↦ ?_))
    (lintegral_congr fun x ↦ ?_)
  · dsimp only [q', r₂]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hr₂_pos.ne']
  · dsimp only [Pi.mul_apply, q', r₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr₁_pos.le, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hqm1.ne', ← ENNReal.rpow_mul, div_mul_cancel₀ _ hqm1.ne']

private def scS1 (m : ℕ) : ℝ := (3 / 2) * hpSmallCapRadiusConst m + 1

private def scN (m : ℕ) : ℕ := hpSlabBoxDim (scS1 m)

private def scL (m : ℕ) : ℝ := hpSlabWidthConst m (scS1 m)

private def scBumpC (m : ℕ) : ℝ :=
  (eLpNorm (𝓕⁻ (cubeBumpSchwartz (m + 1) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) 1 volume).toReal + 1

private def scIq (m : ℕ) (r : ℝ) : ℝ :=
  (∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)), ‖unitLocBump (m + 1) z‖ₑ ^ r).toReal

private def scC1 (m : ℕ) (q : ℝ) (Cr : ℝ≥0) : ℝ :=
  ((2 * scN m) ^ m : ℝ) * Cr * (2 * scL m) ^ (1 - 1 / q) *
    (hpOverlapCount m (scS1 m) : ℝ) ^ (1 - 1 / q) *
    ((scIq m (q / (q - 1)) + 1) ^ ((q - 1) / q) / scIq m q ^ (1 / q)) * scBumpC m

private theorem scS1_pos (m : ℕ) : 0 < scS1 m := by
  unfold scS1; have := hpSmallCapRadiusConst_pos m; positivity

private theorem scL_pos (m : ℕ) : 0 < scL m := hpSlabWidthConst_pos m (scS1_pos m).le

private theorem scBumpC_pos (m : ℕ) : 0 < scBumpC m := by unfold scBumpC; positivity

private theorem scBump_lt (m : ℕ) :
    eLpNorm (𝓕⁻ (cubeBumpSchwartz (m + 1) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) 1 volume < ∞ := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (memLp_one_iff_integrable.mpr (𝓕⁻ (cubeBumpSchwartz (m + 1))).integrable).eLpNorm_lt_top

private theorem scIq_pos (m : ℕ) {r : ℝ} (hr : 1 ≤ r) : 0 < scIq m r := by
  obtain ⟨h1, h2⟩ := unitLocBump_lintegral_pos_lt_top (m + 1) hr
  exact ENNReal.toReal_pos h1.ne' h2.ne

private theorem scC1_pos (m : ℕ) {q : ℝ} (hq : 2 < q) {Cr : ℝ≥0} (hCr : 0 < (Cr : ℝ)) :
    0 < scC1 m q Cr := by
  have hI := scIq_pos m (by linarith : 1 ≤ q)
  have hI' := scIq_pos m (by rw [le_div_iff₀ (by linarith)]; linarith : 1 ≤ q / (q - 1))
  have hN : 0 < (scN m : ℝ) := by exact_mod_cast hpSlabBoxDim_pos (scS1 m)
  have hL := scL_pos m
  have hOv : 0 < (hpOverlapCount m (scS1 m) : ℝ) := by exact_mod_cast hpOverlapCount_pos m _
  have hB := scBumpC_pos m; unfold scC1; positivity

private theorem synth_slice_hy {m k : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {q : ℝ} (hq2 : 2 < q) {Cr : ℝ≥0} (hCr : 0 < (Cr : ℝ))
    (hExt : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (Cr : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)))
    {R : ℝ} (hR : 1 ≤ R) {cOf : Fin k → Fin m → ℤ} (hc_inj : Function.Injective cOf)
    (hc_ne : ∀ j : Fin k, (hpGridPiece v (hpSmallCapExp m) R (cOf j)).Nonempty)
    (hr : 0 < hpSmallCapRadiusConst m * R⁻¹)
    {sSlice : Fin k → SimpleFunc (EuclideanSpace ℝ (Fin (m + 1))) ℂ}
    (hs_int : ∀ j : Fin k, Integrable (sSlice j) volume) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let q' := q / (q - 1)
    let Cslab := ((2 * scN m) ^ m : ℝ) * Cr * (2 * scL m) ^ (1 - 1 / q)
    let K_num := Cslab ^ q * (hpOverlapCount m (scS1 m) : ℝ) ^ (q - 1) *
      R ^ (-(q - 1)) * (R ^ (m + 1) * (scIq m q' + 1)) ^ (q - 2)
    let η (j : Fin k) := smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hr
    let g (j : Fin k) : E → ℂ :=
      ⇑(𝓕⁻ (η j) : 𝓢(E, ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] ⇑(sSlice j)
    let G : E → ℂ := fun x ↦ ∑ j : Fin k, g j x
    Continuous G ∧ (∀ j, Continuous (g j) ∧ Integrable (g j) volume ∧
      ∀ {r : ℝ≥0∞}, 1 ≤ r →
        eLpNorm (g j) r volume ≤
          eLpNorm (𝓕⁻ (η j : E → ℂ)) 1 volume * eLpNorm (sSlice j) r volume) ∧
      ∀ y : E, (∫⁻ x : E, ‖locBump (zero_lt_one.trans_le hR) y x * G x‖ₑ ^ q) ≤
        ENNReal.ofReal K_num *
          ∑ j : Fin k, ∫⁻ x : E, ‖locBump (zero_lt_one.trans_le hR) y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q := by
  intro E q' Cslab K_num η g G
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hq0 : 0 < q := by linarith
  have hq'_ge1 : 1 ≤ q' := by dsimp [q']; rw [le_div_iff₀ (by linarith)]; linarith
  have hq'_le2 : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (by linarith)]; linarith
  have hq'_pos : 0 < q' := zero_lt_one.trans_le hq'_ge1
  obtain ⟨_, hIq'_lt⟩ := unitLocBump_lintegral_pos_lt_top (m + 1) hq'_ge1
  have hCslab_pos : 0 < Cslab := by
    have : 0 < (scN m : ℝ) := by exact_mod_cast hpSlabBoxDim_pos (scS1 m)
    have := scL_pos m; positivity
  let a (j : Fin k) : E := hpSmallCapCenter v R (cOf j)
  have ha_coord : ∀ (j : Fin k) (i : Fin m), a j i.castSucc = ((cOf j i : ℝ) + 1 / 2) * R⁻¹ :=
    fun j i ↦ by simp [a]
  have hg_props := fun j ↦ schwartz_fourierInv_conv_props (η j) (hs_int j)
  have hG_cont : Continuous G := continuous_finsetSum Finset.univ fun j _ ↦ (hg_props j).1
  refine ⟨hG_cont, fun j ↦ ⟨(hg_props j).1, (hg_props j).2.1, (hg_props j).2.2.2⟩, fun y ↦ ?_⟩
  let h_yj (j : Fin k) : E → ℂ := fun x ↦ locBump hR_pos y x * g j x
  let H_y : E → ℂ := fun x ↦ locBump hR_pos y x * G x
  have hh_int : ∀ j : Fin k, Integrable (h_yj j) volume := fun j ↦ by
    obtain ⟨Cψ, _, hCψ⟩ := (locBump hR_pos y).decay 0 0
    refine ((hg_props j).2.1.norm.const_mul Cψ).mono'
      (((locBump hR_pos y).continuous.mul (hg_props j).1).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]; gcongr; simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hCψ x)
  have hH_cont : Continuous H_y := (locBump hR_pos y).continuous.mul hG_cont
  have hH_int : Integrable H_y volume := by
    rw [show H_y = fun x ↦ ∑ j : Fin k, h_yj j x by ext x; simp [H_y, G, h_yj, Finset.mul_sum]]
    exact integrable_finsetSum _ fun j _ ↦ hh_int j
  have hFh_supp : ∀ (j : Fin k) (ζ : E),
      ζ ∉ closedCube (a j) (scS1 m * R⁻¹) → 𝓕 (h_yj j) ζ = 0 := by
    intro j ζ hnot; rw [fourier_schwartz_mul_integrable (locBump hR_pos y) (hg_props j).2.1 ζ]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ Metric.closedBall (0 : E) R⁻¹
    · rw [Metric.mem_closedBall, dist_zero_right] at hω
      rw [mem_closedCube_iff] at hnot; push Not at hnot; obtain ⟨idx, hidx⟩ := hnot
      have hω_i : |ω idx| ≤ R⁻¹ := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le ω idx).trans hω
      have hη0 : η j (ζ - ω) = 0 := by
        dsimp only [η]; rw [smoothCubeSymbol_apply]
        refine cubeBumpSchwartz_eq_zero_of_exists_ge ⟨idx, ?_⟩
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
        rw [le_inv_mul_iff₀ hr]
        have htri : |ζ idx - a j idx| ≤ |ζ idx - ω idx - a j idx| + |ω idx| := by
          rw [show ζ idx - a j idx = (ζ idx - ω idx - a j idx) + ω idx by ring]
          exact abs_add_le _ _
        have hS1 : scS1 m * R⁻¹ = (3 / 2) * hpSmallCapRadiusConst m * R⁻¹ + R⁻¹ := by
          change ((3 / 2) * hpSmallCapRadiusConst m + 1) * R⁻¹ = _; ring
        dsimp only [a] at hidx htri ⊢
        change _ ≤ |ζ idx - ω idx - hpSmallCapCenter v R (cOf j) idx|; linarith
      change 𝓕 (locBump hR_pos y : E → ℂ) ω * 𝓕 (g j) (ζ - ω) = 0
      rw [(hg_props j).2.2.1 (ζ - ω), hη0, zero_mul, mul_zero]
    · have h0 : 𝓕 (locBump hR_pos y : E → ℂ) ω = 0 :=
        by_contra fun hne ↦ hω (tsupport_fourier_locBump hR_pos y (subset_tsupport _ hne))
      change 𝓕 (locBump hR_pos y : E → ℂ) ω * 𝓕 (g j) (ζ - ω) = 0; rw [h0, zero_mul]
  have hFH_sum : ∀ ζ : E, 𝓕 H_y ζ = ∑ j : Fin k, 𝓕 (h_yj j) ζ := fun ζ ↦ by
    simp only [Real.fourier_eq]
    simp_rw [show ∀ x, Real.fourierChar (-⟪x, ζ⟫) • H_y x =
        ∑ j : Fin k, Real.fourierChar (-⟪x, ζ⟫) • h_yj j x from fun x ↦ by
      simp [H_y, G, h_yj, Finset.mul_sum, Finset.smul_sum]]
    exact integral_finsetSum _ fun j _ ↦ by
      have hc : Continuous fun x : E ↦ (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * h_yj j x :=
        (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg)).mul
          ((locBump hR_pos y).continuous.mul (hg_props j).1)
      exact (hh_int j).norm.mono' (by simpa only [Circle.smul_def, smul_eq_mul] using
        hc.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp [Circle.norm_smul])
  have hFH_slab : ∀ ζ : E,
      ¬ ((∀ i : Fin m, hpHorizProj ζ i ∈ Set.Icc (-(scN m : ℝ)) (scN m : ℝ)) ∧
          |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| ≤ scL m * R⁻¹) → 𝓕 H_y ζ = 0 := by
    intro ζ hnot; rw [hFH_sum ζ]
    exact Finset.sum_eq_zero fun j _ ↦ hFh_supp j ζ fun hmem ↦
      hnot (closedCube_subset_slab hv hR (scS1_pos m).le (hc_ne j) hmem)
  have hq'_hc : ENNReal.HolderConjugate (ENNReal.ofReal q') (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq'_pos,
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show q'⁻¹ + q⁻¹ = 1 by dsimp [q']; field_simp [(by linarith : q - 1 ≠ 0), hq0.ne']; ring,
      ENNReal.ofReal_one]
  have hslab_q := ENNReal.rpow_le_rpow
    (eLpNorm_le_of_fourier_support_slab hv (one_lt_two.trans hq2) hExt (scL_pos m) hR_pos
      hH_cont hH_int hFH_slab) hq0.le
  rw [eLpNorm_rpow_ofReal_eq_lintegral hq0 hH_cont.aestronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    eLpNorm_rpow_ofReal_eq_lintegral hq0 hH_int.continuous_fourier.aestronglyMeasurable] at hslab_q
  have hover : (∫⁻ ζ : E, ‖𝓕 H_y ζ‖ₑ ^ q) ≤ (hpOverlapCount m (scS1 m) : ℝ≥0∞) ^ (q - 1) *
      ∑ j : Fin k, ∫⁻ ζ : E, ‖𝓕 (h_yj j) ζ‖ₑ ^ q :=
    calc (∫⁻ ζ : E, ‖𝓕 H_y ζ‖ₑ ^ q)
        ≤ ∫⁻ ζ : E, (hpOverlapCount m (scS1 m) : ℝ≥0∞) ^ (q - 1) *
            ∑ j : Fin k, ‖𝓕 (h_yj j) ζ‖ₑ ^ q := lintegral_mono fun ζ ↦ by
          rw [hFH_sum ζ]
          exact norm_sum_rpow_le_overlap hc_inj hR_pos (one_lt_two.trans hq2) ha_coord ζ _
            (hFh_supp · ζ)
      _ = (hpOverlapCount m (scS1 m) : ℝ≥0∞) ^ (q - 1) *
            ∑ j : Fin k, ∫⁻ ζ : E, ‖𝓕 (h_yj j) ζ‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)),
            lintegral_finsetSum' _ fun j _ ↦
              ((hh_int j).continuous_fourier.aestronglyMeasurable.eNorm.pow_const q)]
  have hhy_j : ∀ j : Fin k, (∫⁻ ζ : E, ‖𝓕 (h_yj j) ζ‖ₑ ^ q) ≤
      ENNReal.ofReal ((R ^ (m + 1) * (scIq m q' + 1)) ^ (q - 2)) *
        ∫⁻ x : E, ‖locBump hR_pos y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q := fun j ↦ by
    have hhy := (hh_int j).eLpNorm_fourier_le (p := ENNReal.ofReal q')
      (ENNReal.one_le_ofReal.mpr hq'_ge1)
      ((ENNReal.ofReal_le_ofReal hq'_le2).trans_eq (ENNReal.ofReal_ofNat (n := 2)))
    rw [hq'_hc.conjExponent_eq] at hhy
    have hhy_q := ENNReal.rpow_le_rpow hhy hq0.le
    rw [eLpNorm_rpow_ofReal_eq_lintegral hq0 (hh_int j).continuous_fourier.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'_pos).ne'
        ENNReal.ofReal_ne_top (hh_int j).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq'_pos.le, ← ENNReal.rpow_mul,
      show (1 / q') * q = q - 1 by dsimp [q']; rw [one_div_div, div_mul_cancel₀ _ hq0.ne']] at hhy_q
    refine (hhy_q.trans (weighted_holder_locBump hq2 (locBump hR_pos y) (g j)
      (locBump hR_pos y).continuous.measurable (hg_props j).1.measurable)).trans ?_
    gcongr; rw [lintegral_locBump_rpow_x hR_pos q' y]
    have hI_le : (∫⁻ z : E, ‖unitLocBump (m + 1) z‖ₑ ^ q') ≤ ENNReal.ofReal (scIq m q' + 1) := by
      rw [← ENNReal.ofReal_toReal hIq'_lt.ne]
      exact ENNReal.ofReal_le_ofReal (by unfold scIq; linarith)
    calc (ENNReal.ofReal (R ^ (m + 1)) * ∫⁻ z : E, ‖unitLocBump (m + 1) z‖ₑ ^ q') ^ (q - 2)
        ≤ (ENNReal.ofReal (R ^ (m + 1)) * ENNReal.ofReal (scIq m q' + 1)) ^ (q - 2) :=
          ENNReal.rpow_le_rpow (mul_le_mul_right hI_le _) (by linarith)
      _ = ENNReal.ofReal ((R ^ (m + 1) * (scIq m q' + 1)) ^ (q - 2)) := by
          have hI1_nn : 0 ≤ scIq m q' + 1 := by unfold scIq; positivity
          rw [← ENNReal.ofReal_mul (pow_nonneg hR_pos.le _),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hR_pos.le _) hI1_nn)
              (by linarith)]
  have hsum_j : (∑ j : Fin k, ∫⁻ ζ : E, ‖𝓕 (h_yj j) ζ‖ₑ ^ q) ≤
      ENNReal.ofReal ((R ^ (m + 1) * (scIq m q' + 1)) ^ (q - 2)) *
        ∑ j : Fin k, ∫⁻ x : E, ‖locBump hR_pos y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hhy_j j
  refine ((hslab_q.trans (mul_le_mul_right hover _)).trans
    (mul_le_mul_right (mul_le_mul_right hsum_j _) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc]; congr 1
  have hRq : (Cslab * R ^ (-(1 - 1 / q))) ^ q = Cslab ^ q * R ^ (-(q - 1)) := by
    rw [Real.mul_rpow hCslab_pos.le (by positivity), ← Real.rpow_mul hR_pos.le]
    congr 2; field_simp [hq0.ne']
  have hK_nn : 0 ≤ K_num := by
    have hI1_nn : 0 ≤ scIq m q' + 1 := by unfold scIq; positivity
    have := hpOverlapCount_pos m (scS1 m); dsimp only [K_num]; positivity
  rw [show ((2 * scN m) ^ m : ℝ) * Cr * (2 * scL m) ^ (1 - 1 / q) * R ^ (-(1 - 1 / q)) =
      Cslab * R ^ (-(1 - 1 / q)) from rfl,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCslab_pos.le (Real.rpow_nonneg hR_pos.le _)) hq0.le,
    hRq, show ((hpOverlapCount m (scS1 m) : ℝ≥0∞) ^ (q - 1)) =
      ENNReal.ofReal ((hpOverlapCount m (scS1 m) : ℝ) ^ (q - 1)) by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith),
        ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCslab_pos.le _) (by positivity)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [K_num]; ring

/-- Sharp `(q, q)` simple-function bound (`2 < q`) for the smooth small-cap synthesis operator
`hpSmallCapSynthCLM`, yielding a positive constant `C₁` independent of `R`, `k`, and `cOf` with
scale factor `R ^ (m - (2 m + 1) / q)`. -/
theorem exists_eLpNorm_hpSmallCapSynthCLM_Lq_le {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {q : ℝ} (hq2 : 2 < q) {Cr : ℝ≥0} (hCr : 0 < (Cr : ℝ))
    (hExt : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (Cr : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {R : ℝ} (hR : 1 ≤ R) {k : ℕ} {cOf : Fin k → Fin m → ℤ},
      Function.Injective cOf →
        (∀ j : Fin k, (hpGridPiece v (hpSmallCapExp m) R (cOf j)).Nonempty) →
          ∀ (s : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin (m + 1))) ℂ)
            (hs : MemLp s 2 ((Measure.count : Measure (Fin k)).prod volume)),
            let hr : 0 < hpSmallCapRadiusConst m * R⁻¹ :=
              mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr (zero_lt_one.trans_le hR))
            eLpNorm (hpSmallCapSynthCLM v hr cOf (hs.toLp s)) (ENNReal.ofReal q) volume ≤
              (((C₁ * R ^ ((m : ℝ) - (2 * (m : ℝ) + 1) / q)).toNNReal : ℝ≥0) : ℝ≥0∞) *
                eLpNorm s (ENNReal.ofReal q) ((Measure.count : Measure (Fin k)).prod volume) := by
  refine ⟨scC1 m q Cr, scC1_pos m hq2 hCr, fun {R} hR {k} {cOf} hc_inj hc_ne s hs ↦ ?_⟩
  intro hr
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let η (j : Fin k) : 𝓢(E, ℂ) := smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hr
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hq0 : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  let q' := q / (q - 1)
  have hq'_ge1 : 1 ≤ q' := by dsimp [q']; rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨_, hIq_lt⟩ := unitLocBump_lintegral_pos_lt_top (m + 1) (by linarith : 1 ≤ q)
  obtain ⟨_, hIq'_lt⟩ := unitLocBump_lintegral_pos_lt_top (m + 1) hq'_ge1
  have hIq_rpos : 0 < scIq m q := scIq_pos m (by linarith : 1 ≤ q)
  have hIq'_nn : 0 ≤ scIq m q' := ENNReal.toReal_nonneg
  let sSlice (j : Fin k) : SimpleFunc E ℂ :=
    s.comp (Prod.mk j) (measurable_const.prodMk measurable_id)
  have hs_int : ∀ j : Fin k, Integrable (sSlice j) volume := fun j ↦ by
    have h2 : MemLp (sSlice j) 2 volume := (memLp_fin_slice_two (hs.toLp s) j).ae_eq
      (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hs.coeFn_toLp) j)
    exact (SimpleFunc.integrable_toLp ENNReal.ofNat_ne_top h2).congr h2.coeFn_toLp
  let g (j : Fin k) : E → ℂ :=
    ⇑(𝓕⁻ (η j) : 𝓢(E, ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] ⇑(sSlice j)
  let G : E → ℂ := fun x ↦ ∑ j : Fin k, g j x
  obtain ⟨hG_cont, hg_props, hy_slice⟩ :=
    synth_slice_hy hv hq2 hCr hExt hR hc_inj hc_ne hr hs_int
  have hTG_ae : ⇑(hpSmallCapSynthCLM v hr cOf (hs.toLp s)) =ᵐ[volume] G := by
    have hsum_coe : ⇑(hpSmallCapSynthCLM v hr cOf (hs.toLp s)) =ᵐ[volume] fun x ↦ ∑ j : Fin k,
        ⇑(Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j (hs.toLp s))) x := by
      rw [hpSmallCapSynthCLM_apply]
      exact lp_coeFn_finset_sum Finset.univ fun j : Fin k ↦
        Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j (hs.toLp s))
    have hall : ∀ᵐ x ∂volume, ∀ j : Fin k,
        ⇑(Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j (hs.toLp s))) x =
          g j x := by
      rw [eventually_all]; intro j
      have hslice_eq : ⇑(hpFinSliceCLM j (hs.toLp s)) =ᵐ[volume] ⇑(sSlice j) :=
        (coeFn_hpFinSliceCLM j (hs.toLp s)).trans
          (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hs.coeFn_toLp) j)
      filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp (η j)
        (hpFinSliceCLM j (hs.toLp s))] with x hx
      rw [hx]; dsimp only [g]; rw [MeasureTheory.convolution_eq_swap]
      exact integral_congr_ae (hslice_eq.mono fun y hy ↦ by simp [hy])
    filter_upwards [hsum_coe, hall] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hloc_joint_cont : Continuous fun p : E × E ↦ locBump hR_pos p.1 p.2 := by
    have heq : (fun p : E × E ↦ locBump hR_pos p.1 p.2) =
        fun p ↦ unitLocBump (m + 1) (R⁻¹ • (p.2 - p.1)) := by ext p; simp [locBump_apply]
    rw [heq]
    exact (unitLocBump (m + 1)).continuous.comp
      ((continuous_const (y := R⁻¹)).smul (continuous_snd.sub continuous_fst))
  have hlhs_y : (∫⁻ y : E, ∫⁻ x : E, ‖locBump hR_pos y x * G x‖ₑ ^ q) =
      ENNReal.ofReal (R ^ (m + 1) * scIq m q) * ∫⁻ x : E, ‖G x‖ₑ ^ q := by
    rw [lintegral_lintegral_swap
      ((hloc_joint_cont.mul (hG_cont.comp continuous_snd)).eNorm.measurable.pow_const
        q).aemeasurable]
    have hsec : ∀ x : E, (∫⁻ y : E, ‖locBump hR_pos y x * G x‖ₑ ^ q) =
        ENNReal.ofReal (R ^ (m + 1) * scIq m q) * ‖G x‖ₑ ^ q := fun x ↦ by
      simp_rw [show ∀ y : E, ‖locBump hR_pos y x * G x‖ₑ ^ q =
          ‖locBump hR_pos y x‖ₑ ^ q * ‖G x‖ₑ ^ q from
        fun y ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]]
      rw [lintegral_mul_const'' (f := fun y : E ↦ ‖locBump hR_pos y x‖ₑ ^ q) (‖G x‖ₑ ^ q)
          ((hloc_joint_cont.comp (continuous_id.prodMk continuous_const)).eNorm.measurable.pow_const
            q).aemeasurable,
        lintegral_locBump_rpow_y hR_pos q x,
        show (∫⁻ z : E, ‖unitLocBump (m + 1) z‖ₑ ^ q) = ENNReal.ofReal (scIq m q) from
          (ENNReal.ofReal_toReal hIq_lt.ne).symm,
        ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le _)]
    simp_rw [hsec]
    exact lintegral_const_mul'' _ (hG_cont.eNorm.measurable.pow_const q).aemeasurable
  have hrhs_j : ∀ j : Fin k, (∫⁻ y : E, ∫⁻ x : E, ‖locBump hR_pos y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q) ≤
      ENNReal.ofReal (R ^ (m + 1) * (scIq m q' + 1)) * ∫⁻ x : E, ‖g j x‖ₑ ^ q := fun j ↦ by
    rw [lintegral_lintegral_swap
      ((hloc_joint_cont.eNorm.measurable.pow_const q').mul
        (((hg_props j).1.comp continuous_snd).eNorm.measurable.pow_const q)).aemeasurable]
    refine (lintegral_mono fun x ↦ ?_).trans_eq
      (lintegral_const_mul'' _ ((hg_props j).1.eNorm.measurable.pow_const q).aemeasurable)
    rw [lintegral_mul_const'' (f := fun y : E ↦ ‖locBump hR_pos y x‖ₑ ^ q') (‖g j x‖ₑ ^ q)
        ((hloc_joint_cont.comp (continuous_id.prodMk continuous_const)).eNorm.measurable.pow_const
          q').aemeasurable,
      lintegral_locBump_rpow_y hR_pos q' x, ENNReal.ofReal_mul (by positivity)]
    have hI_le : (∫⁻ z : E, ‖unitLocBump (m + 1) z‖ₑ ^ q') ≤ ENNReal.ofReal (scIq m q' + 1) := by
      rw [← ENNReal.ofReal_toReal hIq'_lt.ne]
      exact ENNReal.ofReal_le_ofReal (by unfold scIq; linarith)
    gcongr
  let Cslab := ((2 * scN m) ^ m : ℝ) * Cr * (2 * scL m) ^ (1 - 1 / q)
  let K_num := Cslab ^ q * (hpOverlapCount m (scS1 m) : ℝ) ^ (q - 1) *
    R ^ (-(q - 1)) * (R ^ (m + 1) * (scIq m q' + 1)) ^ (q - 2)
  have hK_pos : 0 < K_num := by
    have : 0 < (scN m : ℝ) := by exact_mod_cast hpSlabBoxDim_pos (scS1 m)
    have := scL_pos m; have := hpOverlapCount_pos m (scS1 m); positivity
  have hint_y : ENNReal.ofReal (R ^ (m + 1) * scIq m q) * (∫⁻ x : E, ‖G x‖ₑ ^ q) ≤
      ENNReal.ofReal (R ^ (m + 1)) *
        (ENNReal.ofReal (K_num * (scIq m q' + 1)) * ∑ j : Fin k, ∫⁻ x : E, ‖g j x‖ₑ ^ q) := by
    rw [← hlhs_y]
    calc (∫⁻ y : E, ∫⁻ x : E, ‖locBump hR_pos y x * G x‖ₑ ^ q)
        ≤ ∫⁻ y : E, ENNReal.ofReal K_num *
            ∑ j : Fin k, ∫⁻ x : E, ‖locBump hR_pos y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q :=
          lintegral_mono hy_slice
      _ = ENNReal.ofReal K_num *
            ∑ j : Fin k, ∫⁻ y : E, ∫⁻ x : E, ‖locBump hR_pos y x‖ₑ ^ q' * ‖g j x‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_finsetSum' _ fun j _ ↦
            (((hloc_joint_cont.eNorm.measurable.pow_const q').mul
              (((hg_props j).1.comp continuous_snd).eNorm.measurable.pow_const
                q)).lintegral_prod_right').aemeasurable
      _ ≤ ENNReal.ofReal K_num *
            ∑ j : Fin k, ENNReal.ofReal (R ^ (m + 1) * (scIq m q' + 1)) *
              ∫⁻ x : E, ‖g j x‖ₑ ^ q := by
          gcongr with j _; exact hrhs_j j
      _ = ENNReal.ofReal (R ^ (m + 1)) *
            (ENNReal.ofReal (K_num * (scIq m q' + 1)) * ∑ j : Fin k, ∫⁻ x : E, ‖g j x‖ₑ ^ q) := by
          have hI1_nn : 0 ≤ scIq m q' + 1 := by linarith
          simp_rw [← Finset.mul_sum, ← mul_assoc,
            ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le _),
            ← ENNReal.ofReal_mul hK_pos.le]
          congr 2; ring
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc] at hint_y
  have hcancel_R := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (pow_pos hR_pos (m + 1))).ne' ENNReal.ofReal_ne_top).mp hint_y
  have hcancel_Iq : (∫⁻ x : E, ‖G x‖ₑ ^ q) ≤
      ENNReal.ofReal (K_num * (scIq m q' + 1) / scIq m q) *
        ∑ j : Fin k, ∫⁻ x : E, ‖g j x‖ₑ ^ q := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hIq_rpos,
      mul_assoc]
    have hmul := mul_le_mul_right hcancel_R (ENNReal.ofReal (scIq m q))⁻¹
    rw [← mul_assoc _ _ (∫⁻ x : E, ‖G x‖ₑ ^ q),
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hIq_rpos).ne' ENNReal.ofReal_ne_top,
      one_mul] at hmul
    exact hmul
  have hyoung_j : ∀ j : Fin k, (∫⁻ x : E, ‖g j x‖ₑ ^ q) ≤
      ENNReal.ofReal (scBumpC m ^ q) *
        eLpNorm (sSlice j) (ENNReal.ofReal q) volume ^ q := fun j ↦ by
    have hy := (hg_props j).2.2 (r := ENNReal.ofReal q)
      (ENNReal.one_le_ofReal.mpr (by linarith))
    rw [eLpNorm_fourierInv_smoothCubeSymbol _ hr] at hy
    have hb_le : eLpNorm (𝓕⁻ (cubeBumpSchwartz (m + 1) : E → ℂ)) 1 volume ≤
        ENNReal.ofReal (scBumpC m) := by
      rw [← ENNReal.ofReal_toReal (scBump_lt m).ne]
      exact ENNReal.ofReal_le_ofReal (by unfold scBumpC; linarith)
    have hy_q := ENNReal.rpow_le_rpow (hy.trans (mul_le_mul_left hb_le _)) hq0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
        (hg_props j).1.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (scBumpC_pos m).le hq0.le] at hy_q
    exact hy_q
  have hG_q : (∫⁻ x : E, ‖G x‖ₑ ^ q) ≤
      ENNReal.ofReal (K_num * (scIq m q' + 1) / scIq m q * scBumpC m ^ q) *
        ∑ j : Fin k, eLpNorm (sSlice j) (ENNReal.ofReal q) volume ^ q := by
    refine (hcancel_Iq.trans
      (mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ hyoung_j j) _)).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [eLpNorm_congr_ae hTG_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
      hG_cont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, eLpNorm_finCount_prod_eq hq_ne0 ENNReal.ofReal_ne_top
      s.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hroot := ENNReal.rpow_le_rpow hG_q (by positivity : 0 ≤ 1 / q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hroot
  refine hroot.trans_eq <| congrArg (· * _) ?_
  let α_q : ℝ := (m : ℝ) - (2 * (m : ℝ) + 1) / q
  have hK_eq : (K_num * (scIq m q' + 1) / scIq m q * scBumpC m ^ q) ^ (1 / q) =
      scC1 m q Cr * R ^ α_q := by
    have hR_exp : R ^ (-(q - 1)) * (R ^ (m + 1)) ^ (q - 2) = (R ^ α_q) ^ q := by
      rw [← Real.rpow_natCast R (m + 1), ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_add hR_pos, ← Real.rpow_mul hR_pos.le]
      congr 1; dsimp [α_q]; push_cast; field_simp [hq0.ne']; ring
    have hIq'_exp : ((scIq m q' + 1) ^ (q - 2) * (scIq m q' + 1)) =
        ((scIq m q' + 1) ^ ((q - 1) / q)) ^ q := by
      have hI1_pos : 0 < scIq m q' + 1 := by linarith
      rw [← Real.rpow_mul hI1_pos.le, div_mul_cancel₀ _ hq0.ne',
        show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hI1_pos, Real.rpow_one]
    have hIq_exp : scIq m q = (scIq m q ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul hIq_rpos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hover_exp : (hpOverlapCount m (scS1 m) : ℝ) ^ (q - 1) =
        ((hpOverlapCount m (scS1 m) : ℝ) ^ (1 - 1 / q)) ^ q := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; field_simp [hq0.ne']
    have hall_q : K_num * (scIq m q' + 1) / scIq m q * scBumpC m ^ q =
        (scC1 m q Cr * R ^ α_q) ^ q := by
      have hCslab_nn : 0 ≤ Cslab := by
        have : 0 ≤ (scN m : ℝ) := Nat.cast_nonneg _
        have := scL_pos m; dsimp [Cslab]; positivity
      have hSC1_eq : scC1 m q Cr = Cslab *
          (hpOverlapCount m (scS1 m) : ℝ) ^ (1 - 1 / q) *
          ((scIq m q' + 1) ^ ((q - 1) / q) / scIq m q ^ (1 / q)) * scBumpC m := rfl
      have hBC_nn : 0 ≤ scBumpC m := (scBumpC_pos m).le
      have hI1_pos : 0 < scIq m q' + 1 := by linarith
      rw [hSC1_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
        Real.mul_rpow (by positivity) hBC_nn,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hCslab_nn (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        ← hover_exp, ← hIq'_exp, ← hIq_exp, ← hR_exp]
      dsimp only [K_num]
      rw [Real.mul_rpow (pow_nonneg hR_pos.le _) hI1_pos.le]
      ring
    have hSC1_nn : 0 ≤ scC1 m q Cr := (scC1_pos m hq2 hCr).le
    rw [hall_q, ← Real.rpow_mul (mul_nonneg hSC1_nn (Real.rpow_nonneg hR_pos.le _)),
      mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hK_nn : 0 ≤ K_num * (scIq m q' + 1) / scIq m q * scBumpC m ^ q := by
    have := scBumpC_pos m; positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hK_nn (by positivity), hK_eq,
    ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (mul_nonneg (scC1_pos m hq2 hCr).le (Real.rpow_nonneg hR_pos.le _))]

end LocalSlabBound

end MeasureTheory

end
