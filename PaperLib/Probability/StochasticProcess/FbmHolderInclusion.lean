module

public import PaperLib.Probability.StochasticProcess.FbmSobolevSpace

import PaperLib.Analysis.FractionalSobolev.Gagliardo
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier--Gagliardo Criterion for Hölder Paths in the fBM Cameron--Martin Space

For Hurst parameter `0 < H < 1 / 2`, a classical result in fractional Brownian motion analysis
(Nualart 2006; Decreusefond--Üstünel 1999) states that every `α`-Hölder continuous path
`h : [0, 1] → ℝ` vanishing at `0` with exponent `H + 1 / 2 < α ≤ 1` belongs to the intrinsic
Cameron--Martin reproducing kernel Hilbert space, in the sense that there exists
`u : FbmSobolevSpace H hH0 hH1` satisfying `⟪u, indicator hH0 hH1 t ht⟫_ℝ = h t` for every
`t ∈ [0, 1]`.

In this module we establish both a general Fourier-multiplier representation criterion and the
full Hölder embedding criterion:
1. Given an integrable Fourier density `F : ℝ → ℂ` whose weighted frequency profile
   `ξ ↦ |ξ|^{H + 1 / 2} F(ξ)` lies in `L²(ℝ)` and such that
   `(h t : ℂ) = ∫ ξ, (e^{2π i ξ t} - 1) F(ξ)` for every `t ∈ [0, 1]`, Riesz representation on
   `FbmSobolevSpace H hH0 hH1` combined with the weighted Fourier isometry `weightedFourierMap`
   and the explicit indicator Fourier formula `fourierLp_indicator_ae` produces `u` with
   `⟪u, indicator hH0 hH1 t ht⟫_ℝ = h t` and an explicit Hilbert norm bound.
2. Any `α`-Hölder function `h : ℝ → ℝ` on `[0, 1]` with `h 0 = 0`, `H + 1 / 2 < α ≤ 1`, and
   seminorm `L ≥ 0` admits a compactly supported global `α`-Hölder extension `h̃` on `[0, 2]` with
   finite `(H + 1 / 2)`-Gagliardo energy. By Fourier--Gagliardo equivalence
   (`gagliardoLIntegral_eq_mul_fourier`), Cauchy--Schwarz in frequency,
   and Fourier inversion (`Continuous.fourierInv_fourier_eq`), `F = 𝓕 (ofReal ∘ h̃)` satisfies the
   Fourier criterion, yielding `exists_inner_indicator_eq_of_holder` together with Lipschitz and
   concrete power/linear specializations.

## Main declarations

* `ProbabilityTheory.FbmSobolevSpace.exists_inner_indicator_eq_of_fourier`:
  Fourier-analytic criterion producing `u : FbmSobolevSpace H hH0 hH1` with
  `⟪u, indicator hH0 hH1 t ht⟫_ℝ = h t` and explicit `L²`-weighted Fourier norm bound.
* `ProbabilityTheory.FbmSobolevSpace.exists_inner_indicator_eq_of_holder`:
  every `α`-Hölder function on `[0, 1]` with `h 0 = 0` and `H + 1 / 2 < α ≤ 1` is represented by
  an element of `FbmSobolevSpace H hH0 hH1`.
* `ProbabilityTheory.FbmSobolevSpace.exists_inner_indicator_eq_of_lipschitz`:
  Lipschitz specialization (`α = 1`) on `[0, 1]`.
* `ProbabilityTheory.FbmSobolevSpace.exists_inner_indicator_eq_rpow`,
  `ProbabilityTheory.FbmSobolevSpace.exists_inner_indicator_eq_id`:
  concrete non-degenerate specializations to `t ↦ t ^ α` (`H + 1 / 2 < α ≤ 1`) and `t ↦ t`,
  witnessing positive norm in `FbmSobolevSpace H hH0 hH1`.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory.FbmSobolevSpace

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

/-! ### Section 1: Fourier-multiplier representation criterion -/

section FourierCriterion

private def dualProfile (H : ℝ) (F : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if ξ = 0 then 0
  else
    ((Real.sqrt (fbmFourierConst H))⁻¹ : ℝ) *
      ((2 * Real.pi * ξ * Complex.I) / (((2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ)) * F ξ

private theorem dualProfile_aestronglyMeasurable (H : ℝ) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (dualProfile H F) volume := by
  have h1 : Measurable (fun ξ : ℝ ↦
      if ξ = 0 then (0 : ℂ)
      else ((Real.sqrt (fbmFourierConst H))⁻¹ : ℝ) *
        ((2 * Real.pi * ξ * Complex.I) / (((2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ))) := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    have hw : Measurable (fun ξ : ℝ ↦ (((2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        ((measurable_const.mul continuous_abs.measurable).pow_const _)
    exact measurable_const.mul ((by fun_prop : Measurable fun ξ : ℝ ↦
      (2 * Real.pi * ξ * Complex.I : ℂ)).div hw)
  refine (h1.aestronglyMeasurable.mul hF).congr (.of_forall fun ξ ↦ ?_)
  dsimp only [dualProfile]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [hξ]

private theorem norm_dualProfile (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (F : ℝ → ℂ) (ξ : ℝ) :
    ‖dualProfile H F ξ‖ =
      (Real.sqrt (fbmFourierConst H))⁻¹ * (2 * Real.pi * |ξ|) ^ (H + 1 / 2) * ‖F ξ‖ := by
  dsimp only [dualProfile]
  split_ifs with hξ0
  · subst hξ0
    rw [norm_zero, abs_zero, mul_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul]
  · have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hξ0)
    have hc_pos : 0 < Real.sqrt (fbmFourierConst H) :=
      Real.sqrt_pos.mpr (fbmFourierConst_pos hH0 hH1)
    have h2pi : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      norm_div, norm_mul, norm_mul, h2pi, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    congr 1
    have hmul_eq : 2 * Real.pi * |ξ| / (2 * Real.pi * |ξ|) ^ (1 / 2 - H) =
        (2 * Real.pi * |ξ|) ^ (H + 1 / 2) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hpos _).ne', ← Real.rpow_add hpos]
      have hexp : (H + 1 / 2) + (1 / 2 - H) = 1 := by ring
      rw [hexp, Real.rpow_one]
    rw [hmul_eq]

private theorem dualProfile_memLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {F : ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_weight : MemLp (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ (H + 1 / 2) : ℝ) • F ξ) 2 volume) :
    MemLp (dualProfile H F) 2 volume := by
  have hc_nn : 0 ≤ (Real.sqrt (fbmFourierConst H))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine (hF_weight.const_smul (Real.sqrt (fbmFourierConst H))⁻¹).mono
    (dualProfile_aestronglyMeasurable H hF_meas) (.of_forall fun ξ ↦ ?_)
  rw [norm_dualProfile H hH0 hH1 F ξ, Pi.smul_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg (by positivity), mul_assoc]

private theorem star_indicator_weighted_mul_dualProfile {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (F : ℝ → ℂ) (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    star (((Real.sqrt (fbmFourierConst H) * (2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ) *
      ((1 - Complex.exp (-2 * Real.pi * ξ * t * Complex.I)) / (2 * Real.pi * ξ * Complex.I))) *
      dualProfile H F ξ =
      (Complex.exp (2 * Real.pi * ξ * t * Complex.I) - 1) * F ξ := by
  set c : ℂ := (Real.sqrt (fbmFourierConst H) : ℂ)
  set w : ℂ := (((2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ)
  set z : ℂ := 2 * Real.pi * ξ * Complex.I
  have hc_ne : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (fbmFourierConst_pos hH0 hH1)).ne'
  have hw_pos : 0 < (2 * Real.pi * |ξ|) ^ (1 / 2 - H) :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (abs_pos.mpr hξ)) _
  have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hz_ne : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hξ))
      Complex.I_ne_zero
  dsimp only [dualProfile]
  rw [ite_eq_right_iff.mpr fun h0 ↦ (hξ h0).elim]
  have hstar_z : star z = -z := by simp [z]
  have hstar_exp :
      star (1 - Complex.exp (-2 * Real.pi * ξ * t * Complex.I)) =
        1 - Complex.exp (2 * Real.pi * ξ * t * Complex.I) := by
    rw [star_sub, star_one, RCLike.star_def, ← Complex.exp_conj]
    congr 2
    have h1 : (-2 * Real.pi * ξ * t * Complex.I : ℂ) =
        ((-2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (2 * Real.pi * ξ * t * Complex.I : ℂ) =
        ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hcast1 :
      ((Real.sqrt (fbmFourierConst H) * (2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ) = c * w :=
    Complex.ofReal_mul _ _
  have hcast2 : (((Real.sqrt (fbmFourierConst H))⁻¹ : ℝ) : ℂ) = c⁻¹ := Complex.ofReal_inv _
  have hcast3 : (2 * Real.pi * ξ * Complex.I : ℂ) = z := rfl
  have hcast4 : (((2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) : ℂ) = w := rfl
  rw [hcast1, hcast2, hcast3, hcast4]
  have hstar_cw : star (c * w) = c * w := by
    simp [c, w]
  rw [star_mul, hstar_cw, star_div₀, hstar_exp, hstar_z]
  field_simp [hc_ne, hw_ne, hz_ne]
  ring

/-- **Fourier-multiplier criterion for Cameron--Martin membership**: if `F : ℝ → ℂ` is measurable,
its weighted profile `ξ ↦ (2π|ξ|)^{H + 1/2} F(ξ)` belongs to `L²(ℝ)`, and for every `t ∈ [0, 1]`
the increment `(e^{2π i ξ t} - 1) F(ξ)` has integral `(h t : ℂ)`, then there exists
`u : FbmSobolevSpace H hH0 hH1` representing `h` via `⟪u, indicator hH0 hH1 t ht⟫_ℝ = h t` and
satisfying `‖u‖ ≤ (√(fbmFourierConst H))⁻¹ * ‖ξ ↦ (2π|ξ|)^{H + 1/2} F(ξ)‖_{L²}`. -/
theorem exists_inner_indicator_eq_of_fourier {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {h : ℝ → ℝ} {F : ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_weight : MemLp (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ (H + 1 / 2) : ℝ) • F ξ) 2 volume)
    (hF_rep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ ξ : ℝ, (Complex.exp (2 * Real.pi * ξ * t * Complex.I) - 1) * F ξ) = (h t : ℂ)) :
    ∃ u : FbmSobolevSpace H hH0 hH1,
      (∀ (t : ℝ≥0) (ht : t ≤ 1), ⟪u, indicator hH0 hH1 t ht⟫_ℝ = h (t : ℝ)) ∧
      ‖u‖ ≤ (Real.sqrt (fbmFourierConst H))⁻¹ * ‖hF_weight.toLp _‖ := by
  have hψ_mem : MemLp (dualProfile H F) 2 volume := dualProfile_memLp hH0 hH1 hF_meas hF_weight
  set ψ : Lp ℂ 2 (volume : Measure ℝ) := hψ_mem.toLp (dualProfile H F)
  let φlin : FbmSobolevSpace H hH0 hH1 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ RCLike.re ⟪weightedFourierMap v, ψ⟫_ℂ
      map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_left, map_add]
      map_smul' := fun c v ↦ by
        have hsmul : c • weightedFourierMap v = (c : ℂ) • weightedFourierMap v :=
          (Complex.coe_smul c _).symm
        rw [map_smul, hsmul, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, RCLike.re_to_complex] }
  have hφ_bound : ∀ v : FbmSobolevSpace H hH0 hH1, |φlin v| ≤ ‖ψ‖ * ‖v‖ := fun v ↦ by
    calc |φlin v|
        = |RCLike.re ⟪weightedFourierMap v, ψ⟫_ℂ| := rfl
      _ ≤ ‖⟪weightedFourierMap v, ψ⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖weightedFourierMap v‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖v‖ := by rw [norm_weightedFourierMap, mul_comm]
  let φ : StrongDual ℝ (FbmSobolevSpace H hH0 hH1) :=
    φlin.mkContinuous ‖ψ‖ fun v ↦ by simpa [Real.norm_eq_abs] using hφ_bound v
  set u : FbmSobolevSpace H hH0 hH1 :=
    (InnerProductSpace.toDual ℝ (FbmSobolevSpace H hH0 hH1)).symm φ
  refine ⟨u, fun t ht ↦ ?_, ?_⟩
  · have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.coe_nonneg, NNReal.coe_le_one.mpr ht⟩
    rw [InnerProductSpace.toDual_symm_apply]
    change RCLike.re ⟪weightedFourierMap (indicator hH0 hH1 t ht), ψ⟫_ℂ = h (t : ℝ)
    rw [L2.inner_def, RCLike.re_to_complex]
    have hae_ne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    have hint_eq :
        (∫ ξ : ℝ, ⟪weightedFourierMap (indicator hH0 hH1 t ht) ξ, ψ ξ⟫_ℂ) =
          ∫ ξ : ℝ, (Complex.exp (2 * Real.pi * ξ * (t : ℝ) * Complex.I) - 1) * F ξ := by
      refine integral_congr_ae ?_
      filter_upwards [weightedFourierMap_ae (indicator hH0 hH1 t ht),
        fourierLp_indicator_ae hH0 hH1 t ht, hψ_mem.coeFn_toLp, hae_ne] with ξ hw hfour hψξ hξ0
      rw [toLp_def, ← PaperLib.RealFracSobolev.fourierLp_def] at hw
      rw [RCLike.inner_apply, mul_comm (ψ ξ), hw, hψξ, hfour,
        ite_eq_right_iff.mpr fun h0 ↦ (hξ0 h0).elim, Complex.real_smul]
      exact star_indicator_weighted_mul_dualProfile hH0 hH1 F (t : ℝ) hξ0
    rw [hint_eq, hF_rep (t : ℝ) ht_mem, Complex.ofReal_re]
  · have hu_norm : ‖u‖ ≤ ‖ψ‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact φlin.mkContinuous_norm_le (norm_nonneg ψ) fun v ↦ by
        simpa [Real.norm_eq_abs] using hφ_bound v
    refine hu_norm.trans ?_
    have hc_nn : 0 ≤ (Real.sqrt (fbmFourierConst H))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hψ_eq : ‖ψ‖ = ‖(Real.sqrt (fbmFourierConst H))⁻¹ • hF_weight.toLp _‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hψ_mem.coeFn_toLp,
        Lp.coeFn_smul (Real.sqrt (fbmFourierConst H))⁻¹ (hF_weight.toLp _),
        hF_weight.coeFn_toLp] with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, norm_dualProfile H hH0 hH1 F ξ, norm_smul, norm_smul,
        Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg (by positivity), mul_assoc]
    rw [hψ_eq, norm_smul, Real.norm_of_nonneg hc_nn]

end FourierCriterion

/-! ### Section 2: Compactly supported global Hölder extension and Gagliardo bound -/

section HolderExtension

private def holderExt (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then h t else if t ≤ 2 then h 1 * (2 - t) else 0

private theorem holderExt_of_nonpos (h : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : holderExt h t = 0 := by
  simp [holderExt, ht]

private theorem holderExt_zero (h : ℝ → ℝ) : holderExt h 0 = 0 :=
  holderExt_of_nonpos h le_rfl

private theorem holderExt_eq_on_Icc {h : ℝ → ℝ} (hh0 : h 0 = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : holderExt h t = h t := by
  dsimp only [holderExt]
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp [hh0]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hpos hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2).elim]

private theorem holderExt_eq_ramp {h : ℝ → ℝ} {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    holderExt h t = h 1 * (2 - t) := by
  dsimp only [holderExt]
  have hn0 : ¬ t ≤ 0 := by linarith
  rw [ite_eq_right_iff.mpr fun hle ↦ (hn0 hle).elim]
  rcases ht1.eq_or_lt with rfl | hgt1
  · norm_num
  · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hgt1 hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ht2).elim]

private theorem holderExt_of_two_le (h : ℝ → ℝ) {t : ℝ} (ht : 2 ≤ t) : holderExt h t = 0 := by
  dsimp only [holderExt]
  have hn0 : ¬ t ≤ 0 := by linarith
  have hn1 : ¬ t ≤ 1 := by linarith
  rw [ite_eq_right_iff.mpr fun hle ↦ (hn0 hle).elim,
    ite_eq_right_iff.mpr fun hle ↦ (hn1 hle).elim]
  rcases ht.eq_or_lt with rfl | hgt2
  · norm_num
  · exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hgt2 hle).elim

private theorem holderExt_support_subset (h : ℝ → ℝ) :
    Function.support (holderExt h) ⊆ Set.Icc (0 : ℝ) 2 := by
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt0 | hgt2
  · exact ht (holderExt_of_nonpos h hlt0.le)
  · exact ht (holderExt_of_two_le h hgt2.le)

private theorem abs_holderExt_le {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 ≤ α) (hL : 0 ≤ L)
    (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α)
    (t : ℝ) : |holderExt h t| ≤ L := by
  have hh1 : |h 1| ≤ L := by
    have h1 := hhold 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simpa [hh0, Real.one_rpow] using h1
  by_cases ht0 : t ≤ 0
  · rw [holderExt_of_nonpos h ht0, abs_zero]; exact hL
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · rw [holderExt_eq_on_Icc hh0 ⟨ht0.le, ht1⟩]
      have hb := hhold 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht0.le, ht1⟩
      rw [hh0, sub_zero, sub_zero, abs_of_pos ht0] at hb
      exact hb.trans (mul_le_of_le_one_right hL (Real.rpow_le_one ht0.le ht1 hα0))
    · push Not at ht1
      by_cases ht2 : t ≤ 2
      · have h2t : |2 - t| = 2 - t := abs_of_nonneg (by linarith)
        rw [holderExt_eq_ramp ht1.le ht2, abs_mul, h2t]
        calc |h 1| * (2 - t) ≤ L * 1 :=
              mul_le_mul hh1 (by linarith) (by linarith) hL
          _ = L := mul_one L
      · push Not at ht2
        rw [holderExt_of_two_le h ht2.le, abs_zero]; exact hL

private theorem abs_holderExt_sub_le_near {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    ∀ x y : ℝ, x ≤ y → |holderExt h y - holderExt h x| ≤ 2 * L * (y - x) ^ α := by
  have hh1 : |h 1| ≤ L := by
    have h1 := hhold 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simpa [hh0, Real.one_rpow] using h1
  have hramp : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
      |holderExt h b - holderExt h a| ≤ L * (b - a) ^ α := fun a b ha1 hab hb2 ↦ by
    rw [holderExt_eq_ramp ha1 (hab.trans hb2), holderExt_eq_ramp (ha1.trans hab) hb2]
    have hsub : h 1 * (2 - b) - h 1 * (2 - a) = -(h 1 * (b - a)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hba_le1 : b - a ≤ 1 := by linarith
    have hpow : b - a ≤ (b - a) ^ α := by
      rcases (sub_nonneg.mpr hab).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hα0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hba_le1 hα1
    exact mul_le_mul hh1 hpow (sub_nonneg.mpr hab) hL
  have hIcc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |holderExt h b - holderExt h a| ≤ L * (b - a) ^ α := fun a b ha0 hab hb1 ↦ by
    rw [holderExt_eq_on_Icc hh0 ⟨ha0, hab.trans hb1⟩, holderExt_eq_on_Icc hh0 ⟨ha0.trans hab, hb1⟩]
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
      hhold a ⟨ha0, hab.trans hb1⟩ b ⟨ha0.trans hab, hb1⟩
  intro x y hxy
  by_cases hyx1 : 1 ≤ y - x
  · calc |holderExt h y - holderExt h x|
        ≤ |holderExt h y| + |holderExt h x| := abs_sub _ _
      _ ≤ L + L := add_le_add (abs_holderExt_le hα0.le hL hh0 hhold y)
            (abs_holderExt_le hα0.le hL hh0 hhold x)
      _ = 2 * L * 1 := by ring
      _ ≤ 2 * L * (y - x) ^ α :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hyx1 hα0.le) (by positivity)
  · push Not at hyx1
    have hpow_mono : ∀ u : ℝ, 0 ≤ u → u ≤ y - x → u ^ α ≤ (y - x) ^ α := fun u hu huy ↦
      Real.rpow_le_rpow hu huy hα0.le
    by_cases hx0 : x ≤ 0
    · rw [holderExt_of_nonpos h hx0, sub_zero]
      by_cases hy0 : y ≤ 0
      · rw [holderExt_of_nonpos h hy0, abs_zero]; positivity
      · push Not at hy0
        have hy1 : y ≤ 1 := by linarith
        have hb := hIcc 0 y le_rfl hy0.le hy1
        rw [holderExt_zero, sub_zero, sub_zero] at hb
        calc |holderExt h y| ≤ L * y ^ α := hb
          _ ≤ L * (y - x) ^ α := mul_le_mul_of_nonneg_left (hpow_mono y hy0.le (by linarith)) hL
          _ ≤ 2 * L * (y - x) ^ α :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
    · push Not at hx0
      by_cases hx1 : x ≤ 1
      · by_cases hy1 : y ≤ 1
        · calc |holderExt h y - holderExt h x|
              ≤ L * (y - x) ^ α := hIcc x y hx0.le hxy hy1
            _ ≤ 2 * L * (y - x) ^ α :=
                  mul_le_mul_of_nonneg_right (by linarith)
                    (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
        · push Not at hy1
          have hy2 : y ≤ 2 := by linarith
          calc |holderExt h y - holderExt h x|
              ≤ |holderExt h y - holderExt h 1| + |holderExt h 1 - holderExt h x| :=
                abs_sub_le _ _ _
            _ ≤ L * (y - 1) ^ α + L * (1 - x) ^ α :=
                add_le_add (hramp 1 y le_rfl hy1.le hy2) (hIcc x 1 hx0.le hx1 le_rfl)
            _ ≤ L * (y - x) ^ α + L * (y - x) ^ α := add_le_add
                (mul_le_mul_of_nonneg_left (hpow_mono (y - 1) (by linarith) (by linarith)) hL)
                (mul_le_mul_of_nonneg_left (hpow_mono (1 - x) (by linarith) (by linarith)) hL)
            _ = 2 * L * (y - x) ^ α := by ring
      · push Not at hx1
        by_cases hx2 : x ≤ 2
        · by_cases hy2 : y ≤ 2
          · calc |holderExt h y - holderExt h x|
                ≤ L * (y - x) ^ α := hramp x y hx1.le hxy hy2
              _ ≤ 2 * L * (y - x) ^ α :=
                    mul_le_mul_of_nonneg_right (by linarith)
                      (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
          · push Not at hy2
            rw [holderExt_of_two_le h hy2.le, zero_sub, abs_neg]
            have hb := hramp x 2 hx1.le hx2 le_rfl
            rw [holderExt_of_two_le h le_rfl, zero_sub, abs_neg] at hb
            calc |holderExt h x| ≤ L * (2 - x) ^ α := hb
              _ ≤ L * (y - x) ^ α :=
                    mul_le_mul_of_nonneg_left (hpow_mono (2 - x) (by linarith) (by linarith)) hL
              _ ≤ 2 * L * (y - x) ^ α :=
                    mul_le_mul_of_nonneg_right (by linarith)
                      (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
        · push Not at hx2
          rw [holderExt_of_two_le h hx2.le, holderExt_of_two_le h (hx2.le.trans hxy),
            sub_self, abs_zero]
          positivity

private theorem abs_holderExt_sub_le {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α)
    (x y : ℝ) : |holderExt h x - holderExt h y| ≤ 2 * L * |x - y| ^ α := by
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_holderExt_sub_le_near hα0 hα1 hL hh0 hhold y x hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_holderExt_sub_le_near hα0 hα1 hL hh0 hhold x y hxy

private theorem continuous_holderExt {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    Continuous (holderExt h) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hL0 : L = 0
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hb := abs_holderExt_sub_le hα0 hα1 hL hh0 hhold y x
    rw [hL0, mul_zero, zero_mul] at hb
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hb hε
  · have hLpos : 0 < 2 * L := by positivity
    set δ : ℝ := (ε / (2 * L)) ^ α⁻¹
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hLpos) _
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hlt_δ : |y - x| < δ := hy.trans (half_lt_self hδ)
    rcases (abs_nonneg (y - x)).eq_or_lt with heq | hpos
    · have h0 : y - x = 0 := abs_eq_zero.mp heq.symm
      rw [sub_eq_zero.mp h0, sub_self, abs_zero]
      exact hε
    · have hpow_lt : |y - x| ^ α < ε / (2 * L) := by
        calc |y - x| ^ α < δ ^ α := Real.rpow_lt_rpow (abs_nonneg _) hlt_δ hα0
          _ = ε / (2 * L) := by
              rw [← Real.rpow_mul (div_nonneg hε.le hLpos.le), inv_mul_cancel₀ hα0.ne',
                Real.rpow_one]
      calc |holderExt h y - holderExt h x|
          ≤ 2 * L * |y - x| ^ α := abs_holderExt_sub_le hα0 hα1 hL hh0 hhold y x
        _ < 2 * L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hpow_lt hLpos
        _ = ε := mul_div_cancel₀ ε hLpos.ne'

private theorem hasCompactSupport_holderExt (h : ℝ → ℝ) :
    HasCompactSupport (holderExt h) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (holderExt_support_subset h)

private theorem integrable_holderExt {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    Integrable (holderExt h) volume :=
  (continuous_holderExt hα0 hα1 hL hh0 hhold).integrable_of_hasCompactSupport
    (hasCompactSupport_holderExt h)

private theorem memLp_holderExt {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    MemLp (holderExt h) 2 volume := by
  have hcont := continuous_holderExt hα0 hα1 hL hh0 hhold
  have hdom : MemLp (Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ ↦ L)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet L
      (Or.inr (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := 2)).ne)
  refine hdom.mono hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hL, Real.norm_eq_abs]
    exact abs_holderExt_le hα0.le hL hh0 hhold x
  · have hx0 : holderExt h x = 0 := by
      by_contra hne
      exact hx (holderExt_support_subset h hne)
    simp [hx0, Set.indicator_of_notMem hx]

private theorem inner_shift_diff_bound {h : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α)
    (u : ℝ) :
    (∫⁻ x : ℝ, ‖holderExt h (x + u) - holderExt h x‖ₑ ^ 2) ≤
      ENNReal.ofReal (16 * L ^ 2 * min (|u| ^ (2 * α)) 1) := by
  set S : Set ℝ := Set.Icc (0 : ℝ) 2 ∪ Set.Icc (-u) (2 - u)
  have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hS_vol : volume S ≤ ENNReal.ofReal 4 := by
    calc volume S
        ≤ volume (Set.Icc (0 : ℝ) 2) + volume (Set.Icc (-u) (2 - u)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 - 0) + ENNReal.ofReal ((2 - u) - (-u)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal 4 := by
          have h2 : (2 - u) - (-u) = 2 := by ring
          rw [sub_zero, h2, ← ENNReal.ofReal_add zero_le_two zero_le_two]
          norm_num
  set C : ℝ := 4 * L ^ 2 * min (|u| ^ (2 * α)) 1
  have hpt : ∀ x : ℝ, ‖holderExt h (x + u) - holderExt h x‖ₑ ^ 2 ≤
      Set.indicator S (fun _ ↦ ENNReal.ofReal C) x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb1 : |holderExt h (x + u) - holderExt h x| ^ 2 ≤ 4 * L ^ 2 * |u| ^ (2 * α) := by
        have hh := abs_holderExt_sub_le hα0 hα1 hL hh0 hhold (x + u) x
        rw [add_sub_cancel_left] at hh
        have hsq : |holderExt h (x + u) - holderExt h x| ^ 2 ≤ (2 * L * |u| ^ α) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hh 2
        calc |holderExt h (x + u) - holderExt h x| ^ 2
            ≤ 4 * L ^ 2 * (|u| ^ α) ^ 2 := by linarith
          _ = 4 * L ^ 2 * |u| ^ (2 * α) := by
              rw [← Real.rpow_natCast (|u| ^ α) 2, ← Real.rpow_mul (abs_nonneg u)]
              norm_num [mul_comm]
      have hb2 : |holderExt h (x + u) - holderExt h x| ^ 2 ≤ 4 * L ^ 2 * 1 := by
        have hsum : |holderExt h (x + u) - holderExt h x| ≤ 2 * L := by
          calc |holderExt h (x + u) - holderExt h x|
              ≤ |holderExt h (x + u)| + |holderExt h x| := abs_sub _ _
            _ ≤ L + L := add_le_add (abs_holderExt_le hα0.le hL hh0 hhold (x + u))
                  (abs_holderExt_le hα0.le hL hh0 hhold x)
            _ = 2 * L := by ring
        have hsq : |holderExt h (x + u) - holderExt h x| ^ 2 ≤ (2 * L) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsum 2
        linarith
      dsimp only [C]
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hb1 hb2
    · rw [Set.indicator_of_notMem hx]
      have hx1 : x ∉ Set.Icc (0 : ℝ) 2 := fun h1 ↦ hx (Or.inl h1)
      have hx2 : x + u ∉ Set.Icc (0 : ℝ) 2 := fun h2 ↦
        hx (Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      have hz1 : holderExt h x = 0 := by
        by_contra hne; exact hx1 (holderExt_support_subset h hne)
      have hz2 : holderExt h (x + u) = 0 := by
        by_contra hne; exact hx2 (holderExt_support_subset h hne)
      rw [hz1, hz2, sub_self, eNorm_zero, zero_pow two_ne_zero]
  calc (∫⁻ x : ℝ, ‖holderExt h (x + u) - holderExt h x‖ₑ ^ 2)
      ≤ ∫⁻ x : ℝ, Set.indicator S (fun _ ↦ ENNReal.ofReal C) x := lintegral_mono hpt
    _ = ENNReal.ofReal C * volume S := lintegral_indicator_const hS_meas _
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal 4 := mul_le_mul_right hS_vol _
    _ = ENNReal.ofReal (16 * L ^ 2 * min (|u| ^ (2 * α)) 1) := by
        rw [← ENNReal.ofReal_mul (by dsimp only [C]; positivity)]
        congr 1; dsimp only [C]; ring

private theorem integrable_gagliardo_majorant {s α : ℝ} (hs : 0 < s) (hsα : s < α) :
    Integrable
      (fun u : ℝ ↦ if u = 0 then (0 : ℝ) else |u| ^ (-(1 + 2 * s)) * min (|u| ^ (2 * α)) 1)
      volume := by
  set g : ℝ → ℝ := fun u ↦ if u = 0 then 0 else |u| ^ (-(1 + 2 * s)) * min (|u| ^ (2 * α)) 1
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp only [g]
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, abs_neg]
  have hg_Ioo : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α - 1 - 2 * s)) (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine h0.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only [g]
    have hne : u ≠ 0 := hu.1.ne'
    have hle1 : u ^ (2 * α) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith)
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim, abs_of_pos hu.1, min_eq_left hle1,
      ← Real.rpow_add hu.1]
    congr 1; ring
  have hg_Ioi : IntegrableOn g (Ioi (1 : ℝ)) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    have hpos : 0 < u := zero_lt_one.trans hu
    have hge1 : 1 ≤ u ^ (2 * α) := Real.one_le_rpow hu.le (by linarith)
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hpos.ne' h0).elim, abs_of_pos hpos, min_eq_right hge1,
      mul_one]
  have hg_pos : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have hsub : Ioi (0 : ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
      have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := Ioo_union_Ici_eq_Ioi zero_lt_one
      rw [← hunion]
      exact EventuallyEqSet.union Filter.EventuallyEqSet.rfl Ioi_ae_eq_Ici.symm
    exact (hg_Ioo.union hg_Ioi).congr_set_ae hsub
  have hg_neg : IntegrableOn g (Iio (0 : ℝ)) volume := by
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hg_pos
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp
    rw [hpre] at h1
    exact h1.congr_fun (fun u _ ↦ hg_even u) measurableSet_Iio
  have hunion_all : (Set.univ : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
    have hset : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext u
      simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm
    rw [hset]
    exact (ae_eq_univ.mpr (by simp)).symm
  rw [← integrableOn_univ]
  exact (hg_neg.union hg_pos).congr_set_ae hunion_all

private theorem gagliardoLIntegral_holderExt_lt_top {H α L : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hHα : H + 1 / 2 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    TauCeti.RealFracSobolev.gagliardoLIntegral (H + 1 / 2)
      ((memLp_holderExt (by linarith) hα1 hL hh0 hhold).toLp (holderExt h)) < ⊤ := by
  have hα0 : 0 < α := by linarith
  set hmem := memLp_holderExt hα0 hα1 hL hh0 hhold
  set v : Lp ℝ 2 (volume : Measure ℝ) := hmem.toLp (holderExt h)
  set s : ℝ := H + 1 / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  set g : ℝ → ℝ := fun u ↦
    (16 * L ^ 2) * (if u = 0 then 0 else |u| ^ (-(1 + 2 * s)) * min (|u| ^ (2 * α)) 1)
  have hg_int : Integrable g volume :=
    (integrable_gagliardo_majorant hs0 hHα).const_mul (16 * L ^ 2)
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦ by
    dsimp only [g]
    split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _)
        (le_min (Real.rpow_nonneg (abs_nonneg u) _) zero_le_one))
  rw [TauCeti.RealFracSobolev.gagliardoLIntegral_def]
  have hfin_dim : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  rw [hfin_dim]
  have hae_ne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  have hle :
      (∫⁻ u : ℝ, ‖u‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖v (x + u) - v x‖ₑ ^ 2) ≤
        ∫⁻ u : ℝ, ENNReal.ofReal (g u) := by
    refine lintegral_mono_ae (hae_ne.mono fun u hu ↦ ?_)
    have hcongr : (∫⁻ x : ℝ, ‖v (x + u) - v x‖ₑ ^ 2) =
        ∫⁻ x : ℝ, ‖holderExt h (x + u) - holderExt h x‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp,
        (measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp
          hmem.coeFn_toLp] with x hx hxu
      simp only [Function.comp_apply] at hxu
      rw [hxu, hx]
    rw [hcongr]
    have h1 := inner_shift_diff_bound hα0 hα1 hL hh0 hhold u
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hrpow : ‖u‖ₑ ^ (-(1 + 2 * s)) = ENNReal.ofReal (|u| ^ (-(1 + 2 * s))) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hu_pos]
    calc ‖u‖ₑ ^ (-(1 + 2 * s)) * ∫⁻ x : ℝ, ‖holderExt h (x + u) - holderExt h x‖ₑ ^ 2
        ≤ ENNReal.ofReal (|u| ^ (-(1 + 2 * s))) *
            ENNReal.ofReal (16 * L ^ 2 * min (|u| ^ (2 * α)) 1) := by
          rw [hrpow]; exact mul_le_mul_right h1 _
      _ = ENNReal.ofReal (g u) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg u) _)]
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h0 ↦ (hu h0).elim]
          congr 1; ring
  refine lt_of_le_of_lt hle ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn)]
  exact ENNReal.ofReal_lt_top

end HolderExtension

/-! ### Section 3: Fourier integrability, main Hölder theorem, and specializations -/

section MainTheorem

private theorem integrable_of_memLp_two_and_rpow_weight {F : ℝ → ℂ} {s : ℝ} (hs : 1 / 2 < s)
    (hF2 : MemLp F 2 volume)
    (hFw : MemLp (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ s : ℝ) • F ξ) 2 volume) :
    Integrable F volume := by
  have hF_ball : IntegrableOn F (Set.Icc (-1 : ℝ) 1) volume := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact (hF2.restrict (Set.Icc (-1 : ℝ) 1)).integrable (by norm_num)
  have hw_inv : MemLp
      (Set.indicator (Set.Icc (-1 : ℝ) 1)ᶜ
        (fun ξ : ℝ ↦ (((2 * Real.pi * |ξ|) ^ (-s) : ℝ) : ℂ)))
      2 volume := by
    have h2s : -2 * s < -1 := by linarith
    have hpos : IntegrableOn (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (-2 * s)) (Ioi (1 : ℝ)) volume := by
      have h0 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-2 * s)) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt h2s zero_lt_one
      have h0' : IntegrableOn (fun ξ : ℝ ↦ (2 * Real.pi) ^ (-2 * s) * ξ ^ (-2 * s))
          (Ioi (1 : ℝ)) volume := h0.const_mul ((2 * Real.pi) ^ (-2 * s))
      refine h0'.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
      have hξ0 : 0 ≤ ξ := zero_le_one.trans hξ.le
      exact (Real.mul_rpow (by positivity) hξ0).symm
    have hneg :
        IntegrableOn (fun ξ : ℝ ↦ (2 * Real.pi * |ξ|) ^ (-2 * s)) (Iio (-1 : ℝ)) volume := by
      have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hpos
      have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
        ext ξ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      rw [hpre] at h1
      refine h1.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Iio
      have hlt0 : ξ < 0 := lt_trans (mem_Iio.mp hξ) (by norm_num)
      change (2 * Real.pi * (-ξ)) ^ (-2 * s) = (2 * Real.pi * |ξ|) ^ (-2 * s)
      rw [abs_of_neg hlt0]
    have hpos' :
        IntegrableOn (fun ξ : ℝ ↦ (2 * Real.pi * |ξ|) ^ (-2 * s)) (Ioi (1 : ℝ)) volume :=
      hpos.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos (zero_lt_one.trans hξ)]) measurableSet_Ioi
    have hcompl_eq : (Set.Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
      ext ξ; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
    have hint_compl : Integrable
        (Set.indicator (Set.Icc (-1 : ℝ) 1)ᶜ (fun ξ : ℝ ↦ (2 * Real.pi * |ξ|) ^ (-2 * s)))
        volume := by
      rw [integrable_indicator_iff measurableSet_Icc.compl, hcompl_eq]
      exact hneg.union hpos'
    have hmeas_ind : AEStronglyMeasurable
        (Set.indicator (Set.Icc (-1 : ℝ) 1)ᶜ
          (fun ξ : ℝ ↦ (((2 * Real.pi * |ξ|) ^ (-s) : ℝ) : ℂ)))
        volume :=
      ((Complex.measurable_ofReal.comp
        ((measurable_const.mul continuous_abs.measurable).pow_const (-s))).indicator
        measurableSet_Icc.compl).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas_ind]
    refine hint_compl.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hξ : ξ ∈ (Set.Icc (-1 : ℝ) 1)ᶜ
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    · simp [Set.indicator_of_notMem hξ]
  have hprod : Integrable
      (Set.indicator (Set.Icc (-1 : ℝ) 1)ᶜ
          (fun η : ℝ ↦ (((2 * Real.pi * |η|) ^ (-s) : ℝ) : ℂ)) *
        fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ s : ℝ) • F ξ)
      volume :=
    hw_inv.integrable_mul hFw
  have hF_compl : IntegrableOn F (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_Icc.compl]
    refine hprod.congr (.of_forall fun ξ ↦ ?_)
    rw [Pi.mul_apply]
    by_cases hξ : ξ ∈ (Set.Icc (-1 : ℝ) 1)ᶜ
    · have hne : ξ ≠ 0 := fun h0 ↦ hξ (by subst h0; exact ⟨by norm_num, by norm_num⟩)
      have hpos : 0 < 2 * Real.pi * |ξ| := mul_pos (by positivity) (abs_pos.mpr hne)
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one, one_mul]
    · simp [Set.indicator_of_notMem hξ]
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact hF_ball.union hF_compl

/-- **Hölder embedding into the fBM Cameron--Martin space (`0 < H < 1 / 2`)**: every real function
`h : ℝ → ℝ` with `h 0 = 0` that is `α`-Hölder on `[0, 1]` for some `H + 1 / 2 < α ≤ 1` and `0 ≤ L`
admits a Riesz representative `u : FbmSobolevSpace H hH0 hH1` satisfying
`⟪u, indicator hH0 hH1 t ht⟫_ℝ = h t` for all `t ∈ [0, 1]`. -/
theorem exists_inner_indicator_eq_of_holder {H α L : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hHα : H + 1 / 2 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s| ^ α) :
    ∃ u : FbmSobolevSpace H hH0 hH1,
      ∀ (t : ℝ≥0) (ht : t ≤ 1), ⟪u, indicator hH0 hH1 t ht⟫_ℝ = h (t : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < H + 1 / 2 := by linarith
  have hs1 : H + 1 / 2 < 1 := by linarith
  have hcont_re : Continuous (holderExt h) := continuous_holderExt hα0 hα1 hL hh0 hhold
  have hint_re : Integrable (holderExt h) volume := integrable_holderExt hα0 hα1 hL hh0 hhold
  have hmem_re : MemLp (holderExt h) 2 volume := memLp_holderExt hα0 hα1 hL hh0 hhold
  set fℂ : ℝ → ℂ := fun t ↦ (holderExt h t : ℂ)
  have hcont_ℂ : Continuous fℂ := Complex.continuous_ofReal.comp hcont_re
  have hint_ℂ : Integrable fℂ volume := Complex.ofRealCLM.integrable_comp hint_re
  have hmem_ℂ : MemLp fℂ 2 volume := hmem_re.ofReal
  set F : ℝ → ℂ := 𝓕 fℂ
  set v : Lp ℝ 2 (volume : Measure ℝ) := hmem_re.toLp (holderExt h)
  have hcomp_eq : Complex.ofRealCLM.compLp v = hmem_ℂ.toLp fℂ := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v, hmem_re.coeFn_toLp, hmem_ℂ.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hFLp_ae : (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] F := by
    rw [hcomp_eq]
    exact hint_ℂ.coeFn_fourier_toLp hmem_ℂ
  have hF_mem2 : MemLp F 2 volume :=
    (Lp.memLp (𝓕 (Complex.ofRealCLM.compLp v))).ae_eq hFLp_ae
  have hgag := gagliardoLIntegral_holderExt_lt_top hH0 hH1 hHα hα1 hL hh0 hhold
  rw [TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs0 hs1 v] at hgag
  have hfour_lt_top :
      (∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * (H + 1 / 2))) *
        ‖(𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2) < ⊤ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top
      (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) (H + 1 / 2)).ne'] at hgag
    exact lt_irrefl ⊤ hgag
  have hF_weight : MemLp (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ (H + 1 / 2) : ℝ) • F ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ|) ^ (H + 1 / 2) : ℝ) • F ξ) volume :=
      ((continuous_const.mul continuous_abs).rpow_const
        (fun _ ↦ Or.inr hs0.le)).aestronglyMeasurable.smul hF_mem2.aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have hcongr :
        (∫⁻ ξ : ℝ, ‖((2 * Real.pi * |ξ|) ^ (H + 1 / 2) : ℝ) • F ξ‖ₑ ^ 2) =
          ∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (2 * (H + 1 / 2))) *
            ‖(𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 := by
      refine lintegral_congr_ae (hFLp_ae.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [← hξ, Real.norm_eq_abs, eNorm_smul, mul_pow,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm _ 2]
    rw [hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt_top.ne
  have hF_int : Integrable F volume :=
    integrable_of_memLp_two_and_rpow_weight (by linarith) hF_mem2 hF_weight
  have hinv : 𝓕⁻ F = fℂ := hcont_ℂ.fourierInv_fourier_eq hint_ℂ hF_int
  have hF_rep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ ξ : ℝ, (Complex.exp (2 * Real.pi * ξ * t * Complex.I) - 1) * F ξ) = (h t : ℂ) := by
    intro t ht
    have ht_eq := congrFun hinv t
    have h0_eq := congrFun hinv 0
    rw [Real.fourierInv_eq'] at ht_eq h0_eq
    have hexp_int : Integrable
        (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * ξ * t * Complex.I) * F ξ) volume := by
      refine hF_int.mono ((by fun_prop : Continuous _).aestronglyMeasurable.mul
        hF_int.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
      have heq : (2 * Real.pi * ξ * t * Complex.I : ℂ) =
          ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsub_int :
        (∫ ξ : ℝ, (Complex.exp (2 * Real.pi * ξ * t * Complex.I) - 1) * F ξ) =
          (∫ ξ : ℝ, Complex.exp (2 * Real.pi * ξ * t * Complex.I) * F ξ) - ∫ ξ : ℝ, F ξ := by
      simp_rw [sub_mul, one_mul]
      exact integral_sub hexp_int hF_int
    rw [hsub_int]
    have ht_int : (∫ ξ : ℝ, Complex.exp (2 * Real.pi * ξ * t * Complex.I) * F ξ) = fℂ t := by
      rw [← ht_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 1
      congr 1; push_cast; ring
    have h0_int : (∫ ξ : ℝ, F ξ) = fℂ 0 := by
      rw [← h0_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp
    rw [ht_int, h0_int]
    dsimp only [fℂ]
    rw [holderExt_eq_on_Icc hh0 ht, holderExt_zero, Complex.ofReal_zero, sub_zero]
  obtain ⟨u, hu, _⟩ :=
    exists_inner_indicator_eq_of_fourier hH0 hH1 hF_mem2.aestronglyMeasurable hF_weight hF_rep
  exact ⟨u, hu⟩

/-- **Lipschitz specialization**: every real function `h : ℝ → ℝ` with `h 0 = 0` that is Lipschitz
on `[0, 1]` is represented by an element of `FbmSobolevSpace H hH0 hH1` for every
`0 < H < 1 / 2`. -/
theorem exists_inner_indicator_eq_of_lipschitz {H L : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hL : 0 ≤ L) {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t - h s| ≤ L * |t - s|) :
    ∃ u : FbmSobolevSpace H hH0 hH1,
      ∀ (t : ℝ≥0) (ht : t ≤ 1), ⟪u, indicator hH0 hH1 t ht⟫_ℝ = h (t : ℝ) :=
  exists_inner_indicator_eq_of_holder hH0 hH1 (by linarith) le_rfl hL hh0 fun s hs t ht ↦ by
    simpa [Real.rpow_one] using hlip s hs t ht

/-- **Non-degenerate power-path specialization (`h(t) = t^α`)**: for every `0 < H < 1 / 2` and
`H + 1 / 2 < α ≤ 1`, there exists a nonzero element `u : FbmSobolevSpace H hH0 hH1` (`0 < ‖u‖`)
such that `⟪u, indicator hH0 hH1 t ht⟫_ℝ = t ^ α` for every `t ∈ [0, 1]`. -/
theorem exists_inner_indicator_eq_rpow {H α : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hHα : H + 1 / 2 < α) (hα1 : α ≤ 1) :
    ∃ u : FbmSobolevSpace H hH0 hH1,
      (∀ (t : ℝ≥0) (ht : t ≤ 1), ⟪u, indicator hH0 hH1 t ht⟫_ℝ = (t : ℝ) ^ α) ∧ 0 < ‖u‖ := by
  have hα0 : 0 < α := by linarith
  have hhold : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |max t 0 ^ α - max s 0 ^ α| ≤ 1 * |t - s| ^ α := by
    intro s hs t ht
    rw [max_eq_left hs.1, max_eq_left ht.1, one_mul]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hst hα0.le)),
        abs_of_nonneg (sub_nonneg.mpr hst)]
      have hadd := Real.rpow_add_le_add_rpow hs.1 (sub_nonneg.mpr hst) hα0.le hα1
      rw [add_sub_cancel] at hadd
      linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht.1 hts hα0.le)),
        abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      have hadd := Real.rpow_add_le_add_rpow ht.1 (sub_nonneg.mpr hts) hα0.le hα1
      rw [add_sub_cancel] at hadd
      linarith
  obtain ⟨u, hu⟩ := exists_inner_indicator_eq_of_holder hH0 hH1 hHα hα1 zero_le_one
    (h := fun t : ℝ ↦ max t 0 ^ α) (by simp [Real.zero_rpow hα0.ne']) hhold
  refine ⟨u, fun t ht ↦ ?_, ?_⟩
  · simpa [max_eq_left t.coe_nonneg] using hu t ht
  · refine norm_pos_iff.mpr fun hu0 ↦ ?_
    have h1 := hu 1 le_rfl
    rw [hu0, inner_zero_left, NNReal.coe_one, max_eq_left zero_le_one, Real.one_rpow] at h1
    exact zero_ne_one h1

/-- **Non-degenerate linear-drift specialization (`h(t) = t`)**: for every `0 < H < 1 / 2`, there
exists a nonzero element `u : FbmSobolevSpace H hH0 hH1` (`1 ≤ ‖u‖`) such that
`⟪u, indicator hH0 hH1 t ht⟫_ℝ = t` for every `t ∈ [0, 1]`. -/
theorem exists_inner_indicator_eq_id {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ u : FbmSobolevSpace H hH0 hH1,
      (∀ (t : ℝ≥0) (ht : t ≤ 1), ⟪u, indicator hH0 hH1 t ht⟫_ℝ = (t : ℝ)) ∧ 1 ≤ ‖u‖ := by
  obtain ⟨u, hu, _⟩ := exists_inner_indicator_eq_rpow hH0 hH1 (α := 1) (by linarith) le_rfl
  refine ⟨u, fun t ht ↦ by simpa [Real.rpow_one] using hu t ht, ?_⟩
  have h1 : (1 : ℝ) = ⟪u, indicator hH0 hH1 1 le_rfl⟫_ℝ := by
    symm; simpa [NNReal.coe_one, Real.one_rpow] using hu 1 le_rfl
  have hcs := real_inner_le_norm u (indicator hH0 hH1 1 le_rfl)
  have hnorm_ind : ‖indicator hH0 hH1 1 le_rfl‖ = 1 := by
    have hsq := norm_sq_indicator hH0 hH1 1 le_rfl
    rw [NNReal.coe_one, Real.one_rpow] at hsq
    nlinarith [norm_nonneg (indicator hH0 hH1 1 le_rfl)]
  rw [← h1, hnorm_ind, mul_one] at hcs
  exact hcs

end MainTheorem

end ProbabilityTheory.FbmSobolevSpace
