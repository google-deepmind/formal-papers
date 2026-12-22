module

public import PaperLib.Analysis.Fourier.TorusGaussianWindow
public import PaperLib.Analysis.Fourier.TorusMultiplier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Gaussian-Windowed de Leeuw Transference and the Torus Mihlin--Hörmander Theorem

This module proves $d$-dimensional Gaussian-windowed de Leeuw transference from $\mathbb{R}^d$ to
the unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` and deduces the Mihlin--Hörmander multiplier
theorem on `UnitAddTorus (Fin d)` for $1 < p < \infty$, strictly under standard Lean axioms.

## Main declarations

* `UnitAddTorus.eLpNorm_torusTrigPoly_multiplier_le`, `UnitAddTorus.torusLpMultiplierCLM`,
  `UnitAddTorus.norm_torusLpMultiplierCLM_le`, `UnitAddTorus.torusLpMultiplierCLM_trigPoly`,
  `UnitAddTorus.torusLpMultiplierCLM_smooth_ae`, `UnitAddTorus.deLeeuwTransference`: de Leeuw
  transference of $L^p(\mathbb{R}^d)$ Fourier multipliers with continuous bounded symbols to
  $L^p(\mathbb{T}^d)$.
* `UnitAddTorus.eLpNorm_torusTrigPoly_mihlin_le`,
  `UnitAddTorus.eLpNorm_torusTrigPoly_mihlin_zero_mean_le`,
  `UnitAddTorus.torusMihlinMultiplierCLM`, `UnitAddTorus.norm_torusMihlinMultiplierCLM_le`,
  `UnitAddTorus.torusMihlinMultiplierCLM_trigPoly`,
  `UnitAddTorus.eLpNorm_scalarMultiplierCLM_smooth_le`,
  `UnitAddTorus.eLpNorm_scalarMultiplierCLM_smooth_zero_mean_le`: the Torus Mihlin--Hörmander
  multiplier theorem for $1 < p < \infty$.

## References

* Niko Nikov, Leonardo Tolomeo, *Gaussian measures under the Navier-Stokes and heat flows are
  mutually singular*, arXiv:2610.23591 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped ComplexConjugate ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace UnitAddTorus

/-! ### 1. Gaussian-Windowed de Leeuw Transference ($\mathbb{R}^d \to \mathbb{T}^d$) -/

section DeLeeuwTransference

private lemma mFourierCoeff_congr_ae {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (h : f =ᵐ[volume] g) (k : Fin d → ℤ) : mFourierCoeff f k = mFourierCoeff g k := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma norm_le_of_continuous_ae_eq_lp_top {d : ℕ} {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖M ξ‖ ≤ ‖M_lp‖ := by
  have hae : ∀ᵐ η : EuclideanSpace ℝ (Fin d), ‖M η‖ ≤ ‖M_lp‖ := by
    have hb : ∀ᵐ η : EuclideanSpace ℝ (Fin d), ‖M_lp η‖ₑ ≤ ‖M_lp‖ₑ := by
      rw [MeasureTheory.Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable M_lp)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hM_ae, hb] with η h1 h2
    rw [← h1]
    simpa only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using h2
  by_contra! hlt
  let U : Set (Fin d → ℝ) := {x | ‖M_lp‖ < ‖M (WithLp.toLp 2 x)‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (hM_cont.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous).norm
  have hpre : WithLp.toLp 2 ⁻¹' {η : EuclideanSpace ℝ (Fin d) | ‖M_lp‖ < ‖M η‖} = U := rfl
  have hU_null : (volume : Measure (Fin d → ℝ)) U = 0 := by
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (isOpen_lt continuous_const hM_cont.norm).measurableSet.nullMeasurableSet]
    rw [ae_iff] at hae
    convert hae using 2
    ext η; simp
  have hU_empty : U = ∅ :=
    (hU_open.measure_eq_zero_iff (μ := (volume : Measure (Fin d → ℝ)))).1 hU_null
  have hmem : ξ.ofLp ∈ U := by simpa [U] using hlt
  rw [hU_empty] at hmem
  exact hmem

private def gaussWindowTrigPoly {d : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((ε ^ ((d : ℝ) / (2 * r)) : ℝ) : ℂ) •
    ∑ k ∈ s, c k • gaussWindowTerm (div_pos hε hr) k

private lemma fourier_gaussWindowTrigPoly_apply {d : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussWindowTrigPoly hε hr s c) ξ =
      ∑ k ∈ s, c k * (((ε ^ ((d : ℝ) / (2 * r)) : ℝ) : ℂ) *
        𝓕 (gaussWindowTerm (div_pos hε hr) k) ξ) := by
  rw [gaussWindowTrigPoly, FourierTransform.fourier_smul, FourierTransform.fourier_sum,
    smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
  ring

private lemma eLpNorm_gaussianWindow_trigPoly_le {d : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    eLpNorm (gaussWindowTrigPoly hε (zero_lt_one.trans_le hr) s c :
        EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / r)) *
        eLpNorm (torusTrigPoly s c) (ENNReal.ofReal r) volume := by
  let U := gaussWindowTrigPoly hε (zero_lt_one.trans_le hr) s c
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
  have hrt : ENNReal.ofReal r ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hU_apply (x : EuclideanSpace ℝ (Fin d)) :
      U x = ((ε ^ ((d : ℝ) / (2 * r)) * Real.exp (-Real.pi * (ε / r) * ‖x‖ ^ 2) : ℝ) : ℂ) *
        torusTrigPoly s c (fun i ↦ (x i : UnitAddCircle)) := by
    dsimp only [U, gaussWindowTrigPoly]
    rw [smul_apply, sum_apply, smul_eq_mul, Complex.ofReal_mul,
      Finset.mul_sum, torusTrigPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, gaussWindowTerm_apply]
    ring
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖U x‖ₑ ^ r = ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-Real.pi * ε * ‖x‖ ^ 2)) *
          ‖torusTrigPoly s c (fun i ↦ (x i : UnitAddCircle))‖ₑ ^ r) := by
    rw [hU_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul hε.le, ← Real.exp_mul, ENNReal.ofReal_mul (by positivity)]
    have h1 : (d : ℝ) / (2 * r) * r = (d : ℝ) / 2 := by field_simp [hr_pos.ne']
    have h2 : -Real.pi * (ε / r) * ‖x‖ ^ 2 * r = -Real.pi * ε * ‖x‖ ^ 2 := by
      field_simp [hr_pos.ne']
    rw [h1, h2, mul_assoc]
  have hU_meas : AEStronglyMeasurable (U : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
    U.continuous.aestronglyMeasurable
  have hP_meas : AEStronglyMeasurable (torusTrigPoly s c) volume :=
    (continuous_torusTrigPoly s c).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hU_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hP_meas,
    ENNReal.toReal_ofReal hr_pos.le, one_div]
  have hcoe_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (fun i ↦ (x i : UnitAddCircle)) :=
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
  have hlin : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖U x‖ₑ ^ r) ≤
      ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) *
        ∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r := by
    simp_rw [hpt]
    have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-Real.pi * ε * ‖x‖ ^ 2)) *
          ‖torusTrigPoly s c (fun i ↦ (x i : UnitAddCircle))‖ₑ ^ r :=
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).measurable.ennreal_ofReal).mul
        (((continuous_torusTrigPoly s c).measurable.comp hcoe_meas).eNorm.pow_const r))
    rw [lintegral_const_mul _ hf_meas]
    have hper := lintegral_gaussianWindow_mul_periodic_le (d := d) hε
      (F := fun y ↦ ‖torusTrigPoly s c y‖ₑ ^ r)
      ((continuous_torusTrigPoly s c).measurable.eNorm.pow_const r)
    have hprod_eq : ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal ((ε ^ (-(1 / 2 : ℝ)) + 2) ^ d) =
        ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : ε ^ ((d : ℝ) / 2) = (ε ^ (1 / 2 : ℝ)) ^ d := by
        rw [← Real.rpow_mul_natCast hε.le]; congr 1; ring
      have hmul1 : ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hε]; simp
      calc ε ^ ((d : ℝ) / 2) * (ε ^ (-(1 / 2 : ℝ)) + 2) ^ d
          = (ε ^ (1 / 2 : ℝ)) ^ d * (ε ^ (-(1 / 2 : ℝ)) + 2) ^ d := by rw [hpow]
        _ = (ε ^ (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) + 2)) ^ d := by rw [← mul_pow]
        _ = (1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d := by
            congr 1; rw [mul_add, hmul1]; ring
    calc ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Real.exp (-Real.pi * ε * ‖x‖ ^ 2)) *
              ‖torusTrigPoly s c (fun i ↦ (x i : UnitAddCircle))‖ₑ ^ r
        ≤ ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
            (ENNReal.ofReal ((ε ^ (-(1 / 2 : ℝ)) + 2) ^ d) *
              ∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r) :=
          mul_le_mul_right hper _
      _ = ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) *
            ∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r := by
          rw [← mul_assoc, hprod_eq]
  calc (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖U x‖ₑ ^ r) ^ r⁻¹
      ≤ (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) *
          ∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow hlin (by positivity)
    _ = (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d)) ^ r⁻¹ *
          (∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r) ^ r⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / r)) *
          (∫⁻ y : UnitAddTorus (Fin d), ‖torusTrigPoly s c y‖ₑ ^ r) ^ r⁻¹ := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]

private lemma integral_torusTrigPoly_multiplier_mul_conj_le {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (s₁ s₂ : Finset (Fin d → ℤ)) (c₁ c₂ : (Fin d → ℤ) → ℂ) :
    ‖∫ x : UnitAddTorus (Fin d),
        torusTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) x *
          conj (torusTrigPoly s₂ c₂ x)‖ₑ ≤
      ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s₁ c₁) p volume *
        eLpNorm (torusTrigPoly s₂ c₂) (ENNReal.conjExponent p) volume := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hp1 : 1 ≤ p := hp.le
  have hpq_e : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq_top : q ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 (ne_of_gt hp)
  have hpq_r : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_pos : 0 < p.toReal := hpq_r.pos
  have hq_pos : 0 < q.toReal := hpq_r.symm.pos
  have hp1_r : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top hp1
  have hq1_r : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hq_top (ENNReal.HolderConjugate.one_le q p)
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have hq_ofReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
  let B : ℝ := ‖M_lp‖
  have hM_bd : ∀ ξ, ‖M ξ‖ ≤ B := norm_le_of_continuous_ae_eq_lp_top hM_cont M_lp hM_ae
  have hε_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let U : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun n ↦ gaussWindowTrigPoly (hε_pos n) hp_pos s₁ c₁
  let V : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun n ↦ gaussWindowTrigPoly (hε_pos n) hq_pos s₂ c₂
  let lhs : ℕ → ℂ := fun n ↦
    inner ℂ ((V n).toLp 2) (Lp.fourierMultiplierCLM ℂ M_lp ((U n).toLp 2))
  have hlhs_eq (n : ℕ) :
      lhs n = ∑ k ∈ s₁, ∑ ℓ ∈ s₂, c₁ k * conj (c₂ ℓ) *
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          M ξ * ((((1 / ((n : ℝ) + 1)) ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos (hε_pos n) hp_pos) k) ξ) *
            conj ((((1 / ((n : ℝ) + 1)) ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos (hε_pos n) hq_pos) ℓ) ξ) := by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := hε_pos n
    dsimp only [lhs]
    rw [Lp.inner_fourierMultiplierCLM_apply]
    have hae_int :
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ M_lp ξ * inner ℂ
          ((𝓕 ((V n).toLp 2) : Lp ℂ 2 volume) ξ)
          ((𝓕 ((U n).toLp 2) : Lp ℂ 2 volume) ξ)) =ᵐ[volume]
        fun ξ ↦ M ξ * 𝓕 (U n) ξ * conj (𝓕 (V n) ξ) := by
      rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      filter_upwards [hM_ae, (𝓕 (U n)).coeFn_toLp (p := 2) (by norm_num) volume,
        (𝓕 (V n)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply]
      ring
    rw [integral_congr_ae hae_int]
    have hFU (ξ : EuclideanSpace ℝ (Fin d)) :
        𝓕 (U n) ξ = ∑ k ∈ s₁, c₁ k *
          (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hp_pos) k) ξ) :=
      fourier_gaussWindowTrigPoly_apply hε hp_pos s₁ c₁ ξ
    have hFV (ξ : EuclideanSpace ℝ (Fin d)) :
        conj (𝓕 (V n) ξ) = ∑ ℓ ∈ s₂, conj (c₂ ℓ) *
          conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ) ξ) := by
      rw [show V n = gaussWindowTrigPoly hε hq_pos s₂ c₂ from rfl,
        fourier_gaussWindowTrigPoly_apply, map_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ map_mul _ _ _
    have hint_kl (k ℓ : Fin d → ℤ) :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          c₁ k * conj (c₂ ℓ) * (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hp_pos) k) ξ) *
            conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ) ξ))) volume := by
      let f₁ := 𝓕 (gaussWindowTerm (div_pos hε hp_pos) k)
      let f₂ := 𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ)
      have hmul_int :
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ f₁ ξ * conj (f₂ ξ)) volume := by
        have hm1 : MemLp (f₁ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := f₁.memLp 2 (by norm_num)
        have hm2 : MemLp (fun ξ ↦ conj (f₂ ξ)) 2 volume :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp' (f₂.memLp 2 (by norm_num))
        exact hm1.integrable_mul hm2
      have hM_meas : AEStronglyMeasurable M volume := hM_cont.aestronglyMeasurable
      have hprod_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          M ξ * (f₁ ξ * conj (f₂ ξ))) volume :=
        Integrable.bdd_mul hmul_int hM_meas (Eventually.of_forall hM_bd)
      have hrew : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          c₁ k * conj (c₂ ℓ) * (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) * f₁ ξ) *
            conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) * f₂ ξ))) =
          fun ξ ↦ (c₁ k * conj (c₂ ℓ) * ((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
            conj ((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ)) *
            (M ξ * (f₁ ξ * conj (f₂ ξ))) := by
        ext ξ; rw [map_mul]; ring
      rw [hrew]
      exact hprod_int.const_mul _
    have hexp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ M ξ * 𝓕 (U n) ξ * conj (𝓕 (V n) ξ)) =
        fun ξ ↦ ∑ k ∈ s₁, ∑ ℓ ∈ s₂, c₁ k * conj (c₂ ℓ) *
          (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hp_pos) k) ξ) *
            conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ) ξ)) := by
      ext ξ
      rw [hFU, hFV]
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hexp, integral_finsetSum s₁ fun k _ ↦ integrable_finsetSum s₂ fun ℓ _ ↦ hint_kl k ℓ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum s₂ fun ℓ _ ↦ hint_kl k ℓ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact integral_const_mul _ _
  have hlhs_tendsto : Tendsto lhs atTop
      (𝓝 (∫ x : UnitAddTorus (Fin d),
        torusTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) x *
          conj (torusTrigPoly s₂ c₂ x))) := by
    rw [integral_torusTrigPoly_mul_conj]
    have heq_lim :
        (∑ k ∈ s₁, ∑ ℓ ∈ s₂, c₁ k * conj (c₂ ℓ) *
          (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) =
        ∑ k ∈ s₁ ∩ s₂, (M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) * conj (c₂ k) := by
      have hinner (k : Fin d → ℤ) :
          (∑ ℓ ∈ s₂, c₁ k * conj (c₂ ℓ) *
            (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) =
            if k ∈ s₂ then (M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) * conj (c₂ k) else 0 := by
        have hterm (ℓ : Fin d → ℤ) : c₁ k * conj (c₂ ℓ) *
            (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0) =
            if k = ℓ then (M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) * conj (c₂ k) else 0 := by
          by_cases hkl : k = ℓ
          · subst hkl; simp only [ite_true]; ring
          · simp [hkl]
        simp_rw [hterm]
        simp [Finset.sum_ite_eq]
      simp_rw [hinner, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp [Finset.mem_inter]) fun _ _ ↦ rfl
    rw [← heq_lim, funext hlhs_eq]
    refine tendsto_finsetSum s₁ fun k _ ↦ tendsto_finsetSum s₂ fun ℓ _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_gaussian_window_pairing hpq_r hM_cont hM_bd k ℓ)
  let EP : ℝ≥0∞ := eLpNorm (torusTrigPoly s₁ c₁) p volume
  let EQ : ℝ≥0∞ := eLpNorm (torusTrigPoly s₂ c₂) q volume
  have hP_memLp : MemLp (torusTrigPoly s₁ c₁) p volume :=
    (continuous_torusTrigPoly s₁ c₁).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hQ_memLp : MemLp (torusTrigPoly s₂ c₂) q volume :=
    (continuous_torusTrigPoly s₂ c₂).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hEP_ne : EP ≠ (∞ : ℝ≥0∞) := hP_memLp.eLpNorm_ne_top
  have hEQ_ne : EQ ≠ (∞ : ℝ≥0∞) := hQ_memLp.eLpNorm_ne_top
  have hlhs_bd (n : ℕ) :
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      ‖lhs n‖ ≤ C_M * ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) * EP.toReal) *
        ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) * EQ.toReal) := by
    intro ε
    have hε : 0 < ε := hε_pos n
    have he_bd : ‖lhs n‖ₑ ≤
        ENNReal.ofReal C_M *
          (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP) *
          (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ) := by
      have hpair : ‖lhs n‖ₑ ≤
          eLpNorm ((V n).toLp 2) q volume *
            eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp ((U n).toLp 2)) p volume := by
        dsimp only [lhs]
        rw [L2.inner_def]
        have : q.HolderConjugate p := hpq_e.symm
        exact TauCeti.enorm_integral_inner_le (p := q) (q := p)
      have hV_norm : eLpNorm ((V n).toLp 2) q volume =
          eLpNorm (V n : EuclideanSpace ℝ (Fin d) → ℂ) q volume :=
        eLpNorm_congr_ae ((V n).coeFn_toLp (p := 2) (by norm_num) volume)
      have hU_norm : eLpNorm ((U n).toLp 2) p volume =
          eLpNorm (U n : EuclideanSpace ℝ (Fin d) → ℂ) p volume :=
        eLpNorm_congr_ae ((U n).coeFn_toLp (p := 2) (by norm_num) volume)
      have hU_le : eLpNorm (U n : EuclideanSpace ℝ (Fin d) → ℂ) p volume ≤
          ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP := by
        have h := eLpNorm_gaussianWindow_trigPoly_le hε hp1_r s₁ c₁
        rwa [hp_ofReal] at h
      have hV_le : eLpNorm (V n : EuclideanSpace ℝ (Fin d) → ℂ) q volume ≤
          ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ := by
        have h := eLpNorm_gaussianWindow_trigPoly_le hε hq1_r s₂ c₂
        rwa [hq_ofReal] at h
      have h1 := hT ((U n).toLp 2 volume)
      rw [hU_norm] at h1
      have hTU_le := h1.trans (mul_le_mul_right hU_le (ENNReal.ofReal C_M))
      rw [hV_norm] at hpair
      exact (hpair.trans (mul_le_mul' hV_le hTU_le)).trans_eq (mul_comm _ _)
    rw [← ofReal_norm] at he_bd
    have hrhs_ne :
        ENNReal.ofReal C_M *
            (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP) *
            (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ) =
          ENNReal.ofReal (C_M * ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) * EP.toReal) *
            ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) * EQ.toReal)) := by
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal hEP_ne, ← ENNReal.ofReal_toReal hEQ_ne]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_M,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs_ne] at he_bd
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he_bd
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun _ ↦ by simp [one_div]
  have hfac_tendsto (a : ℝ) :
      Tendsto (fun n : ℕ ↦ (1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ a)
        atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))
        atTop (𝓝 1) := by
      have hrp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hε0
      rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hrp
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hrp)
    simpa [Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ C_M *
          ((1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) *
            EP.toReal) *
          ((1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) *
            EQ.toReal))
        atTop (𝓝 (C_M * EP.toReal * EQ.toReal)) := by
    have h1 := ((hfac_tendsto ((d : ℝ) / p.toReal)).mul_const EP.toReal)
    have h2 := ((hfac_tendsto ((d : ℝ) / q.toReal)).mul_const EQ.toReal)
    simpa using (tendsto_const_nhds.mul h1).mul h2
  have hnorm_lim :
      ‖∫ x : UnitAddTorus (Fin d),
          torusTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) x *
            conj (torusTrigPoly s₂ c₂ x)‖ ≤ C_M * EP.toReal * EQ.toReal :=
    le_of_tendsto_of_tendsto hlhs_tendsto.norm hrhs_tendsto (Eventually.of_forall hlhs_bd)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∫ x : UnitAddTorus (Fin d),
          torusTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c₁ k) x *
            conj (torusTrigPoly s₂ c₂ x)‖
      ≤ ENNReal.ofReal (C_M * EP.toReal * EQ.toReal) := ENNReal.ofReal_le_ofReal hnorm_lim
    _ = ENNReal.ofReal C_M * EP * EQ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC_M,
          ENNReal.ofReal_toReal hEP_ne, ENNReal.ofReal_toReal hEQ_ne]

/-- **de Leeuw transference on finite trigonometric polynomials**: an $L^p(\mathbb{R}^d)$ Fourier
multiplier with continuous bounded symbol $M$ transfers to trigonometric polynomials on
$\mathbb{T}^d$ with the same $L^p$ operator norm bound. -/
theorem eLpNorm_torusTrigPoly_multiplier_le {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    eLpNorm (torusTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k)) p volume ≤
      ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hp1 : 1 ≤ p := hp.le
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq_top : q ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 (ne_of_gt hp)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let h : UnitAddTorus (Fin d) → ℂ :=
    torusTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k)
  have hh_memLp : MemLp h p volume :=
    (continuous_torusTrigPoly _ _).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine hh_memLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q) hp_top
    fun g hg ↦ ?_
  let glp : Lp ℂ q volume := hg.toLp g
  have hdense := dense_torusTrigPoly_lp (d := d) hq_top
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      ‖∫ x : UnitAddTorus (Fin d), h x * g x‖ₑ ≤
        (ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume) *
          (eLpNorm g q volume + ENNReal.ofReal δ) +
          eLpNorm h p volume * ENNReal.ofReal δ := by
    obtain ⟨Qlp, ⟨s₂, c₂, rfl⟩, hQ_dist⟩ :=
      Metric.mem_closure_iff.1 (hdense.closure_eq ▸ Set.mem_univ glp) δ hδ
    let Q₀ : UnitAddTorus (Fin d) → ℂ := torusTrigPoly s₂ c₂
    let Q_conj : UnitAddTorus (Fin d) → ℂ :=
      torusTrigPoly (s₂.image Neg.neg) (fun k ↦ conj (c₂ (-k)))
    have hQ_conj_eq (x : UnitAddTorus (Fin d)) : conj (Q_conj x) = Q₀ x := by
      dsimp only [Q_conj]
      rw [← conj_torusTrigPoly s₂ c₂ x, conj_conj]
    have hQ_trig : ‖∫ x : UnitAddTorus (Fin d), h x * Q₀ x‖ₑ ≤
        ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume * eLpNorm Q₀ q volume := by
      have heq : (fun x ↦ h x * Q₀ x) = fun x ↦ h x * conj (Q_conj x) :=
        funext fun x ↦ by rw [hQ_conj_eq]
      have hnorm_conj : eLpNorm Q_conj q volume = eLpNorm Q₀ q volume := by
        have : Q_conj = conj Q₀ := funext fun x ↦ (conj_torusTrigPoly s₂ c₂ x).symm
        rw [this, eLpNorm_conj]
      rw [heq, ← hnorm_conj]
      exact integral_torusTrigPoly_multiplier_mul_conj_le hp hp_top hM_cont M_lp hM_ae hC_M hT
        s (s₂.image Neg.neg) c (fun k ↦ conj (c₂ (-k)))
    let Qlp₀ : Lp ℂ q volume :=
      ContinuousMap.toLp q volume ℂ ⟨Q₀, continuous_torusTrigPoly s₂ c₂⟩
    have hdiff_ae : ((glp - Qlp₀ : Lp ℂ q volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ g x - Q₀ x := by
      filter_upwards [Lp.coeFn_sub glp Qlp₀, hg.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) volume
          ⟨Q₀, continuous_torusTrigPoly s₂ c₂⟩] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      rfl
    have hdiff_eLp : eLpNorm (fun x ↦ g x - Q₀ x) q volume ≤ ENNReal.ofReal δ := by
      rw [← eLpNorm_congr_ae hdiff_ae, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa [Qlp₀, dist_eq_norm] using hQ_dist.le)
    have hQ_eLp : eLpNorm Q₀ q volume ≤ eLpNorm g q volume + ENNReal.ofReal δ := by
      have htri : eLpNorm Q₀ q volume ≤
          eLpNorm (g : UnitAddTorus (Fin d) → ℂ) q volume +
            eLpNorm (fun x ↦ Q₀ x - g x) q volume := by
        have heq : Q₀ = (g : UnitAddTorus (Fin d) → ℂ) + fun x ↦ Q₀ x - g x := by
          ext x; simp
        calc eLpNorm Q₀ q volume
            = eLpNorm ((g : UnitAddTorus (Fin d) → ℂ) + fun x ↦ Q₀ x - g x) q volume := by
                rw [← heq]
          _ ≤ eLpNorm (g : UnitAddTorus (Fin d) → ℂ) q volume +
                eLpNorm (fun x ↦ Q₀ x - g x) q volume :=
              eLpNorm_add_le (Fact.out : 1 ≤ q)
      have hneg : eLpNorm (fun x ↦ Q₀ x - g x) q volume =
          eLpNorm (fun x ↦ g x - Q₀ x) q volume := by
        have : (fun x ↦ Q₀ x - g x) = -(fun x ↦ g x - Q₀ x) := by ext x; simp
        rw [this, eLpNorm_neg]
      exact htri.trans (add_le_add_right (hneg ▸ hdiff_eLp) _)
    have hQ₀_memLp : MemLp Q₀ q volume :=
      (continuous_torusTrigPoly s₂ c₂).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ h x * Q₀ x) volume :=
      hh_memLp.integrable_mul hQ₀_memLp
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ h x * (g x - Q₀ x)) volume :=
      hh_memLp.integrable_mul (hg.sub hQ₀_memLp)
    have hsplit : ∫ x : UnitAddTorus (Fin d), h x * g x =
        (∫ x : UnitAddTorus (Fin d), h x * Q₀ x) +
          ∫ x : UnitAddTorus (Fin d), h x * (g x - Q₀ x) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hrem : ‖∫ x : UnitAddTorus (Fin d), h x * (g x - Q₀ x)‖ₑ ≤
        eLpNorm h p volume * ENNReal.ofReal δ :=
      (TauCeti.enorm_integral_mul_le (p := p) (q := q)).trans (mul_le_mul_right hdiff_eLp _)
    calc ‖∫ x : UnitAddTorus (Fin d), h x * g x‖ₑ
        ≤ ‖∫ x : UnitAddTorus (Fin d), h x * Q₀ x‖ₑ +
            ‖∫ x : UnitAddTorus (Fin d), h x * (g x - Q₀ x)‖ₑ := by
              rw [hsplit]; exact eNorm_add_le _ _
      _ ≤ (ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume) * eLpNorm Q₀ q volume +
            eLpNorm h p volume * ENNReal.ofReal δ := add_le_add hQ_trig hrem
      _ ≤ (ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume) *
            (eLpNorm g q volume + ENNReal.ofReal δ) +
            eLpNorm h p volume * ENNReal.ofReal δ := by gcongr
  have hRHS_tendsto : Tendsto (fun δ : ℝ ↦
      (ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume) *
        (eLpNorm g q volume + ENNReal.ofReal δ) +
        eLpNorm h p volume * ENNReal.ofReal δ) (𝓝[>] 0)
      (𝓝 ((ENNReal.ofReal C_M * eLpNorm (torusTrigPoly s c) p volume) * eLpNorm g q volume)) := by
    have hδ0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := (tendsto_const_nhds (x := eLpNorm g q volume)).add hδ0
    have h2 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal C_M *
      eLpNorm (torusTrigPoly s c) p volume))
      (Or.inr (by simpa using hg.eLpNorm_ne_top)) h1 (Or.inr (by
        have : eLpNorm (torusTrigPoly s c) p volume ≠ ⊤ :=
          ((continuous_torusTrigPoly s c).memLp_of_hasCompactSupport
            (.of_compactSpace _)).eLpNorm_ne_top
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top this))
    have h3 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := eLpNorm h p volume))
      (Or.inr ENNReal.zero_ne_top) hδ0 (Or.inr hh_memLp.eLpNorm_ne_top)
    simpa using h2.add h3
  exact ge_of_tendsto hRHS_tendsto (eventually_nhdsWithin_of_forall fun δ hδ ↦ hbound δ hδ)

private noncomputable def trigPolyFinsupp {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) →₀ ℂ := by
  classical
  exact Finsupp.onFinset s (fun k ↦ if k ∈ s then c k else 0) fun k hk ↦ by
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
    exact hk.1

private noncomputable def trigPolyEmbed {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  Finsupp.linearCombination ℂ fun k ↦
    ContinuousMap.toLp p volume ℂ ⟨mFourier k, (mFourier k).continuous⟩

private lemma trigPolyEmbed_apply {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (Fin d → ℤ) →₀ ℂ) :
    trigPolyEmbed p c = ContinuousMap.toLp p volume ℂ
      ⟨torusTrigPoly c.support c, continuous_torusTrigPoly c.support c⟩ := by
  simp only [trigPolyEmbed, Finsupp.linearCombination_apply, Finsupp.sum, ← map_smul, ← map_sum]
  congr 1
  ext x
  simp [torusTrigPoly_apply]

private lemma trigPolyEmbed_trigPolyFinsupp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    trigPolyEmbed p (trigPolyFinsupp s c) =
      ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩ := by
  classical
  rw [trigPolyEmbed_apply]
  congr 1
  ext x
  simp only [ContinuousMap.coe_mk, torusTrigPoly_apply, trigPolyFinsupp]
  rw [Finset.sum_subset Finsupp.support_onFinset_subset]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · intro k _ hk
    simp only [Finsupp.mem_support_iff, not_not] at hk
    rw [hk, zero_mul]

private lemma denseRange_trigPolyEmbed {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ (∞ : ℝ≥0∞)) : DenseRange (trigPolyEmbed (d := d) p) := by
  refine (dense_torusTrigPoly_lp hp_top).mono ?_
  rintro _ ⟨s, c, rfl⟩
  exact ⟨trigPolyFinsupp s c, trigPolyEmbed_trigPolyFinsupp p s c⟩

private noncomputable def trigPolyMulMap {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (m : (Fin d → ℤ) → ℂ) :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  Finsupp.linearCombination ℂ fun k ↦
    m k • ContinuousMap.toLp p volume ℂ ⟨mFourier k, (mFourier k).continuous⟩

private lemma trigPolyMulMap_apply {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) →₀ ℂ) :
    trigPolyMulMap p m c = ContinuousMap.toLp p volume ℂ
      ⟨torusTrigPoly c.support (fun k ↦ m k * c k), continuous_torusTrigPoly _ _⟩ := by
  simp only [trigPolyMulMap, Finsupp.linearCombination_apply, Finsupp.sum, ← map_smul, ← map_sum]
  congr 1
  ext x
  simp only [ContinuousMap.coe_mk, torusTrigPoly_apply, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trigPolyMulMap_trigPolyFinsupp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (m : (Fin d → ℤ) → ℂ) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    trigPolyMulMap p m (trigPolyFinsupp s c) =
      ContinuousMap.toLp p volume ℂ
        ⟨torusTrigPoly s (fun k ↦ m k * c k), continuous_torusTrigPoly _ _⟩ := by
  classical
  rw [trigPolyMulMap_apply]
  congr 1
  ext x
  simp only [ContinuousMap.coe_mk, torusTrigPoly_apply, trigPolyFinsupp]
  rw [Finset.sum_subset Finsupp.support_onFinset_subset]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · intro k _ hk
    simp only [Finsupp.mem_support_iff, not_not] at hk
    rw [hk, mul_zero, zero_mul]

private lemma exists_extendTrigPolyCLM {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      eLpNorm (torusTrigPoly s (fun k ↦ m k * c k)) p volume ≤
        ENNReal.ofReal C * eLpNorm (torusTrigPoly s c) p volume) :
    ∃ T : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
        Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))),
      ‖T‖ ≤ C ∧
      (∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        T (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
          ContinuousMap.toLp p volume ℂ
            ⟨torusTrigPoly s (fun k ↦ m k * c k), continuous_torusTrigPoly _ _⟩) := by
  have hnorm (c : (Fin d → ℤ) →₀ ℂ) :
      ‖trigPolyMulMap p m c‖ ≤ C * ‖trigPolyEmbed p c‖ := by
    rw [trigPolyMulMap_apply, trigPolyEmbed_apply, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume _),
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume _)]
    have he := hbd c.support c
    have hP_ne : eLpNorm (torusTrigPoly c.support c) p volume ≠ (∞ : ℝ≥0∞) :=
      ((continuous_torusTrigPoly c.support c).memLp_of_hasCompactSupport
        (.of_compactSpace _)).eLpNorm_ne_top
    calc (eLpNorm (torusTrigPoly c.support (fun k ↦ m k * c k)) p volume).toReal
        ≤ (ENNReal.ofReal C * eLpNorm (torusTrigPoly c.support c) p volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ne) he
      _ = C * (eLpNorm (torusTrigPoly c.support c) p volume).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  let T := (trigPolyMulMap p m).extendOfNorm (trigPolyEmbed p)
  refine ⟨T, T.opNorm_le_bound hC
    (LinearMap.norm_extendOfNorm_apply_le (f := trigPolyMulMap p m) (e := trigPolyEmbed p)
      (denseRange_trigPolyEmbed hp_top) C hnorm),
    fun s c ↦ ?_⟩
  rw [← trigPolyEmbed_trigPolyFinsupp p s c, ← trigPolyMulMap_trigPolyFinsupp p m s c]
  exact LinearMap.extendOfNorm_eq (f := trigPolyMulMap p m) (e := trigPolyEmbed p)
    (denseRange_trigPolyEmbed hp_top) ⟨C, hnorm⟩ (trigPolyFinsupp s c)

private lemma exists_torusLpMultiplierCLM {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume) :
    ∃ T : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
        Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))),
      ‖T‖ ≤ C_M ∧
      (∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        T (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
          ContinuousMap.toLp p volume ℂ
            ⟨torusTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k),
              continuous_torusTrigPoly _ _⟩) :=
  exists_extendTrigPolyCLM hp_top (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hC_M
    (eLpNorm_torusTrigPoly_multiplier_le hp hp_top hM_cont M_lp hM_ae hC_M hT)

/-- **Transferred $L^p(\mathbb{T}^d)$ Fourier multiplier operator** associated via de Leeuw
transference to a continuous bounded $L^p(\mathbb{R}^d)$ Fourier multiplier symbol `M`. -/
def torusLpMultiplierCLM {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  (exists_torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT).choose

/-- **Operator-norm bound** for `torusLpMultiplierCLM`. -/
theorem norm_torusLpMultiplierCLM_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume) :
    ‖torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT‖ ≤ C_M :=
  (exists_torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT).choose_spec.1

/-- **Action on trigonometric polynomials**: `torusLpMultiplierCLM` multiplies the `k`-th Fourier
coefficient of `torusTrigPoly s c` by `M(k)`. -/
theorem torusLpMultiplierCLM_trigPoly {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT
        (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
      ContinuousMap.toLp p volume ℂ
        ⟨torusTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k),
          continuous_torusTrigPoly _ _⟩ :=
  (exists_torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT).choose_spec.2 s c

/-- **Smooth-function agreement**: for any smooth function `f` on `UnitAddTorus (Fin d)`,
`torusLpMultiplierCLM` agrees almost everywhere with the $L^2(\mathbb{T}^d)$ multiplier with
symbol `k ↦ M(k)`. -/
theorem torusLpMultiplierCLM_smooth_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (hm_bd : ∃ B, ∀ k : Fin d → ℤ, ‖M (WithLp.toLp 2 fun i ↦ (k i : ℝ))‖ ≤ B)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    (torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT
      (ContinuousMap.toLp p volume ℂ
        ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      (scalarMultiplierCLM (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hm_bd
        (ContinuousMap.toLp 2 volume ℂ
          ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
        UnitAddTorus (Fin d) → ℂ) := by
  let m : (Fin d → ℤ) → ℂ := fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ))
  let fCont : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩
  let eCont : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℂ) := fun k ↦
    ⟨mFourier k, (mFourier k).continuous⟩
  have heCont_norm (k : Fin d → ℤ) : ‖eCont k‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ (norm_mFourier_apply k x).le
  have hsum_f : Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff f k‖ := by
    simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf le_rfl 0
  have hSumm_fC : Summable fun k : Fin d → ℤ ↦ mFourierCoeff f k • eCont k :=
    Summable.of_norm_bounded hsum_f fun k ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (heCont_norm k)
  have hf_hasSum : HasSum (fun k : Fin d → ℤ ↦ mFourierCoeff f k • eCont k) fCont := by
    have hs := hSumm_fC.hasSum
    have heval (x : UnitAddTorus (Fin d)) :
        (∑' k : Fin d → ℤ, mFourierCoeff f k • eCont k) x = fCont x := by
      have hx2 := (ContinuousMap.evalCLM ℂ x).hasSum hSumm_fC.hasSum
      have hpt2 := Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hf) x
      exact hx2.unique hpt2
    convert hs
    ext x
    exact (heval x).symm
  rcases hm_bd with ⟨B, hB⟩
  have hSumm_gC : Summable fun k : Fin d → ℤ ↦ (m k * mFourierCoeff f k) • eCont k :=
    Summable.of_norm_bounded (hsum_f.mul_left B) fun k ↦ by
      rw [norm_smul, norm_mul]
      calc ‖m k‖ * ‖mFourierCoeff f k‖ * ‖eCont k‖
          ≤ (B * ‖mFourierCoeff f k‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)) (heCont_norm k)
              (norm_nonneg _) (mul_nonneg ((norm_nonneg (m k)).trans (hB k)) (norm_nonneg _))
        _ = B * ‖mFourierCoeff f k‖ := mul_one _
  let gCont : C(UnitAddTorus (Fin d), ℂ) :=
    ∑' k : Fin d → ℤ, (m k * mFourierCoeff f k) • eCont k
  have hg_hasSum : HasSum (fun k : Fin d → ℤ ↦ (m k * mFourierCoeff f k) • eCont k) gCont :=
    hSumm_gC.hasSum
  let T := torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT
  let S₂ := scalarMultiplierCLM m ⟨B, hB⟩
  have hp_out : T (ContinuousMap.toLp p volume ℂ fCont) = ContinuousMap.toLp p volume ℂ gCont := by
    have h1 := (T.comp (ContinuousMap.toLp p volume ℂ)).hasSum hf_hasSum
    have h2 := (ContinuousMap.toLp p volume ℂ).hasSum hg_hasSum
    have heq (k : Fin d → ℤ) :
        T (ContinuousMap.toLp p volume ℂ (mFourierCoeff f k • eCont k)) =
          ContinuousMap.toLp p volume ℂ ((m k * mFourierCoeff f k) • eCont k) := by
      have hek : eCont k = ⟨torusTrigPoly {k} (fun _ ↦ 1), continuous_torusTrigPoly _ _⟩ := by
        ext x; simp [torusTrigPoly_apply, eCont]
      have hmk : (⟨torusTrigPoly {k} (fun j ↦ M (WithLp.toLp 2 fun i ↦ (j i : ℝ)) * 1),
          continuous_torusTrigPoly _ _⟩ : C(UnitAddTorus (Fin d), ℂ)) = m k • eCont k := by
        ext x; simp [torusTrigPoly_apply, m, eCont]
      have hTe : T (ContinuousMap.toLp p volume ℂ (eCont k)) =
          ContinuousMap.toLp p volume ℂ (m k • eCont k) := by
        dsimp only [T]
        rw [hek, torusLpMultiplierCLM_trigPoly hp hp_top hM_cont M_lp hM_ae hC_M hT {k}
          (fun _ ↦ 1), hmk, hek]
      rw [map_smul, map_smul, hTe, ← map_smul, smul_smul, mul_comm]
    simp only [ContinuousLinearMap.comp_apply] at h1
    simp_rw [heq] at h1
    exact h1.unique h2
  have h2_out : S₂ (ContinuousMap.toLp 2 volume ℂ fCont) = ContinuousMap.toLp 2 volume ℂ gCont := by
    have h1 := (S₂.comp (ContinuousMap.toLp 2 volume ℂ)).hasSum hf_hasSum
    have h2 := (ContinuousMap.toLp 2 volume ℂ).hasSum hg_hasSum
    have heq (k : Fin d → ℤ) :
        S₂ (ContinuousMap.toLp 2 volume ℂ (mFourierCoeff f k • eCont k)) =
          ContinuousMap.toLp 2 volume ℂ ((m k * mFourierCoeff f k) • eCont k) := by
      have hek : eCont k = ⟨torusTrigPoly {k} (fun _ ↦ 1), continuous_torusTrigPoly _ _⟩ := by
        ext x; simp [torusTrigPoly_apply, eCont]
      have hmk : m k • eCont k =
          ⟨torusTrigPoly {k} (fun _ ↦ m k), continuous_torusTrigPoly _ _⟩ := by
        ext x; simp [torusTrigPoly_apply, eCont]
      have hSe : S₂ (ContinuousMap.toLp 2 volume ℂ (eCont k)) =
          ContinuousMap.toLp 2 volume ℂ (m k • eCont k) := by
        refine eq_of_mFourierCoeff_eq fun j ↦ ?_
        dsimp only [S₂]
        rw [mFourierCoeff_scalarMultiplierCLM, hmk, hek,
          mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _),
          mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _)]
        simp only [ContinuousMap.coe_mk, mFourierCoeff_torusTrigPoly, Finset.mem_singleton]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      rw [map_smul, map_smul, hSe, ← map_smul, smul_smul, mul_comm]
    simp only [ContinuousLinearMap.comp_apply] at h1
    simp_rw [heq] at h1
    exact h1.unique h2
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume gCont,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume gCont] with x hp_x h2_x
  rw [hp_out, h2_out, hp_x, h2_x]

/-- **de Leeuw Transference Theorem ($\mathbb{R}^d \to \mathbb{T}^d$)**: every continuous bounded
symbol `M : ℝ^d → ℂ` defining a bounded $L^p(\mathbb{R}^d)$ Fourier multiplier induces a bounded
linear operator $T_{\mathbb{T}^d}$ on $L^p(\mathbb{T}^d, \mathbb{C})$ with the same operator norm
bound, acting by Fourier coefficient multiplication on trigonometric polynomials and agreeing almost
everywhere with the $L^2(\mathbb{T}^d)$ multiplier on smooth functions. -/
theorem deLeeuwTransference {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume) :
    ∃ T : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
        Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))),
      ‖T‖ ≤ C_M ∧
      (∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        T (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
          ContinuousMap.toLp p volume ℂ
            ⟨torusTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k),
              continuous_torusTrigPoly _ _⟩) ∧
      (∀ (hm_bd : ∃ B, ∀ k : Fin d → ℤ, ‖M (WithLp.toLp 2 fun i ↦ (k i : ℝ))‖ ≤ B)
        {f : UnitAddTorus (Fin d) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)),
        (T (ContinuousMap.toLp p volume ℂ
          ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
          UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          (scalarMultiplierCLM (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hm_bd
            (ContinuousMap.toLp 2 volume ℂ
              ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
            UnitAddTorus (Fin d) → ℂ)) :=
  ⟨torusLpMultiplierCLM hp hp_top hM_cont M_lp hM_ae hC_M hT,
    norm_torusLpMultiplierCLM_le hp hp_top hM_cont M_lp hM_ae hC_M hT,
    torusLpMultiplierCLM_trigPoly hp hp_top hM_cont M_lp hM_ae hC_M hT,
    fun hm_bd _ hf ↦
      torusLpMultiplierCLM_smooth_ae hp hp_top hM_cont M_lp hM_ae hC_M hT hm_bd hf⟩

end DeLeeuwTransference

/-! ### 2. The Torus Mihlin--Hörmander Multiplier Theorem -/

section TorusMihlin

private def mihlinBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private def mihlinCutoffSymbol (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((1 - mihlinBump d ξ : ℝ) : ℂ) * (if ξ = 0 then 0 else m ξ)

private lemma mihlinCutoffSymbol_eq_zero_of_norm_lt {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ < 1 / 4) :
    mihlinCutoffSymbol d m ξ = 0 := by
  have h1 : mihlinBump d ξ = 1 :=
    (mihlinBump d).one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      simpa [mihlinBump] using hξ.le))
  simp [mihlinCutoffSymbol, h1]

private lemma mihlinCutoffSymbol_eq_self_of_norm_gt {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 3 / 4 < ‖ξ‖) :
    mihlinCutoffSymbol d m ξ = m ξ := by
  have h0 : mihlinBump d ξ = 0 :=
    (mihlinBump d).zero_of_le_dist (by simpa [mihlinBump, dist_zero_right] using hξ.le)
  have hne : ξ ≠ 0 := fun h ↦ by simp [h] at hξ; linarith
  simp [mihlinCutoffSymbol, h0, hne]

private lemma mihlinCutoffSymbol_lattice {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) :
    mihlinCutoffSymbol d m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) =
      if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    have hzero : (WithLp.toLp 2 fun _ : Fin d ↦ ((0 : ℤ) : ℝ)) = 0 := by ext; simp
    simp only [Pi.zero_apply, ↓reduceIte]
    rw [hzero]
    simp [mihlinCutoffSymbol]
  · simp only [hk, ↓reduceIte]
    have hne_i : ∃ i, k i ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext h)
    obtain ⟨i, hi⟩ := hne_i
    have hge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 fun j ↦ (k j : ℝ)‖ := by
      have hi1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hcoord : |(k i : ℝ)| ≤ ‖WithLp.toLp 2 fun j ↦ (k j : ℝ)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦ (k j : ℝ)) i
      exact hi1.trans hcoord
    exact mihlinCutoffSymbol_eq_self_of_norm_gt m (by linarith)

private lemma contDiff_mihlinCutoffSymbol {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) : ContDiff ℝ ∞ (mihlinCutoffSymbol d m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] fun _ ↦ 0 :=
      eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun η hη ↦
        mihlinCutoffSymbol_eq_zero_of_norm_lt m
          (by simpa [Metric.mem_ball, dist_zero_right] using hη)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ]
        fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ) * m η :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
        simp [mihlinCutoffSymbol, hη]
    have hsmooth_bump : ContDiffAt ℝ ∞ (fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ)) ξ :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (mihlinBump d).contDiff)).contDiffAt
    have hm_at : ContDiffAt ℝ ∞ m ξ := hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)
    exact (hsmooth_bump.mul hm_at).congr_of_eventuallyEq hev

private lemma norm_mihlinCutoffSymbol_le {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖mihlinCutoffSymbol d m ξ‖ ≤ A := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa [mihlinCutoffSymbol] using hA
  · simp only [mihlinCutoffSymbol, hξ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ mihlinBump d ξ := (mihlinBump d).nonneg
    have h1 : mihlinBump d ξ ≤ 1 := (mihlinBump d).le_one
    have hab : |1 - mihlinBump d ξ| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul hab (hm0 ξ hξ) (norm_nonneg _) zero_le_one).trans (one_mul A).le

private lemma exists_mihlinCutoffSymbol_const (d N : ℕ) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
        ∀ k ≤ N, ∀ ξ ≠ 0,
          ‖iteratedFDeriv ℝ k (mihlinCutoffSymbol d m) ξ‖ ≤ ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (mihlinBump d).contDiff)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (3 / 4)
  have hB_cpt : IsCompact B := isCompact_closedBall 0 (3 / 4)
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hM (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ B, ‖iteratedFDeriv ℝ i ψ η‖ ≤ M := by
    have hcont : Continuous fun η ↦ ‖iteratedFDeriv ℝ i ψ η‖ :=
      (hψ_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨η₀, -, hmax⟩ := hB_cpt.exists_isMaxOn hB_ne hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ i ψ η₀‖, norm_nonneg _, fun η hη ↦ hmax hη⟩
  choose M hM_nn hM_bd using hM
  let K₀ : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * M i
  have hK₀_ge : 1 ≤ K₀ := by
    dsimp only [K₀]
    have hs : 0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * M i :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hM_nn i)
    linarith
  let K : ℝ≥0 := ⟨K₀, zero_le_one.trans hK₀_ge⟩
  refine ⟨K, hK₀_ge, fun {m} hm {A} hmA k hk ξ hξ ↦ ?_⟩
  rcases lt_or_ge ‖ξ‖ (1 / 4) with hlt | hge
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) ∈ 𝓝 ξ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
    have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) :=
      eventually_of_mem hball fun η hη ↦ mihlinCutoffSymbol_eq_zero_of_norm_lt m
        (by simpa [Metric.mem_ball, dist_zero_right] using hη)
    have hzero : iteratedFDeriv ℝ k (mihlinCutoffSymbol d m) ξ = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      rcases k with rfl | k
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℂ)]; rfl
    rw [hzero, norm_zero]
    positivity
  · rcases lt_or_ge (3 / 4) ‖ξ‖ with hgt | hle
    · have hopen : IsOpen {η : EuclideanSpace ℝ (Fin d) | 3 / 4 < ‖η‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] m :=
        eventually_of_mem (hopen.mem_nhds hgt) fun η hη ↦
          mihlinCutoffSymbol_eq_self_of_norm_gt m hη
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      refine (hmA k hk ξ hξ).trans ?_
      rw [NNReal.coe_mul, mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg A.coe_nonneg (pow_nonneg (norm_nonneg _) _)) hK₀_ge
    · have hmem : ξ ∈ B := mem_closedBall_zero_iff.2 hle
      have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] fun η ↦ ψ η * m η :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
          simp [mihlinCutoffSymbol, ψ, hη]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      have hleib : ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ := by
        have hw := norm_iteratedFDerivWithin_mul_le hψ_smooth.contDiffOn hm
          isOpen_compl_singleton.uniqueDiffOn (Set.mem_compl_singleton_iff.2 hξ)
          (n := k) (mod_cast le_top)
        rw [iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton
          (Set.mem_compl_singleton_iff.2 hξ)] at hw
        refine hw.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton
            (Set.mem_compl_singleton_iff.2 hξ),
          iteratedFDerivWithin_of_isOpen (k - i) isOpen_compl_singleton
            (Set.mem_compl_singleton_iff.2 hξ)]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hξ_le1 : ‖ξ‖ ≤ 1 := hle.trans (by norm_num)
      have hterm (i : ℕ) (_ : i ∈ Finset.range (k + 1)) :
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤
            ((k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
        have hm_sub : ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ (k - i) :=
          hmA (k - i) ((Nat.sub_le k i).trans hk) ξ hξ
        have hpow_le : (A : ℝ) / ‖ξ‖ ^ (k - i) ≤ (A : ℝ) / ‖ξ‖ ^ k :=
          div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hξ_pos k)
            (pow_le_pow_of_le_one hξ_pos.le hξ_le1 (Nat.sub_le k i))
        have hMi : 0 ≤ M i := hM_nn i
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖
            ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ (k - i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd i ξ hmem) (Nat.cast_nonneg _))
                hm_sub (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMi)
          _ ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) hMi)
      calc ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ := hleib
        _ ≤ ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) :=
              Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
              rw [← Finset.sum_mul]
        _ ≤ K₀ * ((A : ℝ) / ‖ξ‖ ^ k) := by
              gcongr
              dsimp only [K₀]
              have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
              have hsub := Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) * M i)
                (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
                hk_mem
              linarith
        _ = ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
              rw [NNReal.coe_mul, mul_div_assoc']; rfl

/-- **Torus Mihlin--Hörmander bound on finite trigonometric polynomials**: for $d \ge 1$,
$2N > d$, and $1 < p < \infty$, there exists $C = C(d, N, p) \ge 0$ such that any symbol `m`
satisfying Mihlin's condition of order $N$ with constant $A$ gives an $L^p(\mathbb{T}^d)$
trigonometric-polynomial multiplier bound with constant $C A$ (setting mode $0$ to $0$). -/
theorem eLpNorm_torusTrigPoly_mihlin_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        eLpNorm (torusTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k)) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (torusTrigPoly s c) p volume := by
  have : NeZero d := ⟨by omega⟩
  have hN' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < 2 * N := by
    simpa [finrank_euclideanSpace_fin] using hN
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := EuclideanSpace ℝ (Fin d)) (F := ℂ) hN' hp hp_top
  obtain ⟨K, -, hK⟩ := exists_mihlinCutoffSymbol_const d N
  refine ⟨C₀ * K, fun {m} hm {A} hmA s c ↦ ?_⟩
  let mCut := mihlinCutoffSymbol d m
  have hmCut_cont : Continuous mCut := (contDiff_mihlinCutoffSymbol hm).continuous
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le N) ξ hξ
  have hmCut_mem : MemLp mCut (∞ : ℝ≥0∞) volume :=
    memLp_top_of_bound hmCut_cont.aestronglyMeasurable A
      (Eventually.of_forall (norm_mihlinCutoffSymbol_le A.coe_nonneg hm0))
  let mCut_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hmCut_mem.toLp mCut
  have hmCut_ae : mCut_lp =ᵐ[volume] mCut := hmCut_mem.coeFn_toLp
  have hT : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ mCut_lp f) p volume ≤
        ENNReal.ofReal ((C₀ * K * A : ℝ≥0) : ℝ) * eLpNorm f p volume := by
    intro f
    have hf := hC₀ ((contDiff_mihlinCutoffSymbol hm).of_le (mod_cast le_top)).contDiffOn
      (hK hm hmA) mCut_lp hmCut_ae f
    simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using hf
  have htrans := eLpNorm_torusTrigPoly_multiplier_le hp hp_top hmCut_cont mCut_lp hmCut_ae
    (C₀ * K * A).coe_nonneg hT s c
  have hcoeff : (fun k : Fin d → ℤ ↦ mCut (WithLp.toLp 2 fun i ↦ (k i : ℝ)) * c k) =
      fun k ↦ (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k := by
    ext k; dsimp only [mCut]; rw [mihlinCutoffSymbol_lattice]
  rw [hcoeff] at htrans
  simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using htrans

/-- **Torus Mihlin--Hörmander bound on mean-zero trigonometric polynomials**: when `c 0 = 0`, any
extension `m'` agreeing with `m` on `k ≠ 0` satisfies the same bound. -/
theorem eLpNorm_torusTrigPoly_mihlin_zero_mean_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ {m' : (Fin d → ℤ) → ℂ},
        (∀ k ≠ 0, m' k = m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ), c 0 = 0 →
        eLpNorm (torusTrigPoly s (fun k ↦ m' k * c k)) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (torusTrigPoly s c) p volume := by
  obtain ⟨C, hC⟩ := eLpNorm_torusTrigPoly_mihlin_le hd hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA {m'} hm' s c hc0 ↦ ?_⟩
  have heq : torusTrigPoly s (fun k ↦ m' k * c k) =
      torusTrigPoly s (fun k ↦
        (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k) := by
    ext x
    simp only [torusTrigPoly_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · simp [hk, hm' k hk]
  rw [heq]
  exact hC hm hmA s c

private noncomputable def mihlinConst {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) : ℝ≥0 :=
  (eLpNorm_torusTrigPoly_mihlin_le hd hN hp hp_top).choose

private lemma exists_torusMihlinMultiplierCLM {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) :
    ∃ T : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
        Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))),
      ‖T‖ ≤ (mihlinConst hd hN hp hp_top : ℝ) * (A : ℝ) ∧
      (∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        T (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
          ContinuousMap.toLp p volume ℂ
            ⟨torusTrigPoly s (fun k ↦
                (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k),
              continuous_torusTrigPoly _ _⟩) := by
  have hbd := (eLpNorm_torusTrigPoly_mihlin_le hd hN hp hp_top).choose_spec hm hmA
  change ∀ s c, eLpNorm (torusTrigPoly s (fun k ↦
      (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k)) p volume ≤
    (mihlinConst hd hN hp hp_top : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (torusTrigPoly s c) p volume at hbd
  refine exists_extendTrigPolyCLM hp_top
    (fun k ↦ if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ)))
    (mul_nonneg (mihlinConst hd hN hp hp_top).coe_nonneg A.coe_nonneg) fun s c ↦ ?_
  calc eLpNorm (torusTrigPoly s (fun k ↦
          (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k)) p volume
      ≤ (mihlinConst hd hN hp hp_top : ℝ≥0∞) * (A : ℝ≥0∞) *
          eLpNorm (torusTrigPoly s c) p volume := hbd s c
    _ = ENNReal.ofReal ((mihlinConst hd hN hp hp_top : ℝ) * (A : ℝ)) *
          eLpNorm (torusTrigPoly s c) p volume := by
        rw [ENNReal.ofReal_mul (mihlinConst hd hN hp hp_top).coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Torus Mihlin--Hörmander multiplier operator** on $L^p(\mathbb{T}^d, \mathbb{C})$ for
$d \ge 1$, $2N > d$, and $1 < p < \infty$. -/
def torusMihlinMultiplierCLM {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) :
    Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
  (exists_torusMihlinMultiplierCLM hd hN hp hp_top hm hmA).choose

/-- **Uniform operator-norm bound** for `torusMihlinMultiplierCLM` with constant $C(d, N, p) A$. -/
theorem norm_torusMihlinMultiplierCLM_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
      {A : ℝ≥0} (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k),
        ‖torusMihlinMultiplierCLM hd hN hp hp_top hm hmA‖ ≤ (C : ℝ) * (A : ℝ) :=
  ⟨mihlinConst hd hN hp hp_top,
    fun {_} hm {_} hmA ↦ (exists_torusMihlinMultiplierCLM hd hN hp hp_top hm hmA).choose_spec.1⟩

/-- **Action of `torusMihlinMultiplierCLM` on trigonometric polynomials**. -/
theorem torusMihlinMultiplierCLM_trigPoly {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ≥0}
    (hmA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusMihlinMultiplierCLM hd hN hp hp_top hm hmA
        (ContinuousMap.toLp p volume ℂ ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩) =
      ContinuousMap.toLp p volume ℂ
        ⟨torusTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k),
          continuous_torusTrigPoly _ _⟩ :=
  (exists_torusMihlinMultiplierCLM hd hN hp hp_top hm hmA).choose_spec.2 s c

/-- **$L^p(\mathbb{T}^d)$ Mihlin--Hörmander bound for smooth functions**: for $d \ge 1$,
$2N > d$, and $1 < p < \infty$, there exists $C = C(d, N, p) \ge 0$ such that for every Mihlin
symbol `m` of order $N$ with constant $A$ and every smooth function `f` on `UnitAddTorus (Fin d)`,
the $L^2$ multiplier with zero-cut symbol $m_0$ satisfies
`‖T_{m_0} f‖_{L^p} ≤ C A ‖f‖_{L^p}`. -/
theorem eLpNorm_scalarMultiplierCLM_smooth_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (hm₀ : ∃ B, ∀ k : Fin d → ℤ,
          ‖if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))‖ ≤ B)
        {f : UnitAddTorus (Fin d) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)),
        eLpNorm (scalarMultiplierCLM
          (fun k ↦ if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hm₀
          (ContinuousMap.toLp 2 volume ℂ
            ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
          UnitAddTorus (Fin d) → ℂ) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm f p volume := by
  have : NeZero d := ⟨by omega⟩
  have hN' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < 2 * N := by
    simpa [finrank_euclideanSpace_fin] using hN
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := EuclideanSpace ℝ (Fin d)) (F := ℂ) hN' hp hp_top
  obtain ⟨K, -, hK⟩ := exists_mihlinCutoffSymbol_const d N
  refine ⟨C₀ * K, fun {m} hm {A} hmA hm₀ f hf ↦ ?_⟩
  let mCut := mihlinCutoffSymbol d m
  have hmCut_cont : Continuous mCut := (contDiff_mihlinCutoffSymbol hm).continuous
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le N) ξ hξ
  have hmCut_mem : MemLp mCut (∞ : ℝ≥0∞) volume :=
    memLp_top_of_bound hmCut_cont.aestronglyMeasurable A
      (Eventually.of_forall (norm_mihlinCutoffSymbol_le A.coe_nonneg hm0))
  let mCut_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hmCut_mem.toLp mCut
  have hmCut_ae : mCut_lp =ᵐ[volume] mCut := hmCut_mem.coeFn_toLp
  have hT : ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ mCut_lp g) p volume ≤
        ENNReal.ofReal ((C₀ * K * A : ℝ≥0) : ℝ) * eLpNorm g p volume := by
    intro g
    have hg := hC₀ ((contDiff_mihlinCutoffSymbol hm).of_le (mod_cast le_top)).contDiffOn
      (hK hm hmA) mCut_lp hmCut_ae g
    simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using hg
  have hmCut_bd : ∃ B, ∀ k : Fin d → ℤ, ‖mCut (WithLp.toLp 2 fun i ↦ (k i : ℝ))‖ ≤ B :=
    ⟨A, fun _ ↦ norm_mihlinCutoffSymbol_le A.coe_nonneg hm0 _⟩
  have hae := torusLpMultiplierCLM_smooth_ae hp hp_top hmCut_cont mCut_lp hmCut_ae
    (C₀ * K * A).coe_nonneg hT hmCut_bd hf
  have hsym_eq : scalarMultiplierCLM (fun k ↦ mCut (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hmCut_bd =
      scalarMultiplierCLM (fun k ↦ if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) hm₀
      := by
    ext g : 1
    refine eq_of_mFourierCoeff_eq fun k ↦ ?_
    simp [mCut, mihlinCutoffSymbol_lattice]
  rw [hsym_eq] at hae
  rw [← eLpNorm_congr_ae hae]
  let fCont : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩
  have hnorm_T : ‖torusLpMultiplierCLM hp hp_top hmCut_cont mCut_lp hmCut_ae
      (C₀ * K * A).coe_nonneg hT (ContinuousMap.toLp p volume ℂ fCont)‖ ≤
      ((C₀ * K * A : ℝ≥0) : ℝ) * ‖ContinuousMap.toLp p volume ℂ fCont‖ :=
    (torusLpMultiplierCLM hp hp_top hmCut_cont mCut_lp hmCut_ae (C₀ * K * A).coe_nonneg
      hT).le_of_opNorm_le (norm_torusLpMultiplierCLM_le hp hp_top hmCut_cont mCut_lp hmCut_ae
        (C₀ * K * A).coe_nonneg hT) _
  have hf_eq : eLpNorm f p volume =
      eLpNorm (ContinuousMap.toLp p volume ℂ fCont : UnitAddTorus (Fin d) → ℂ) p volume :=
    (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume fCont)).symm
  rw [← MeasureTheory.Lp.eNorm_def, hf_eq]
  calc ‖torusLpMultiplierCLM hp hp_top hmCut_cont mCut_lp hmCut_ae (C₀ * K * A).coe_nonneg hT
          (ContinuousMap.toLp p volume ℂ fCont)‖ₑ
      = ENNReal.ofReal ‖torusLpMultiplierCLM hp hp_top hmCut_cont mCut_lp hmCut_ae
          (C₀ * K * A).coe_nonneg hT (ContinuousMap.toLp p volume ℂ fCont)‖ :=
          (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (((C₀ * K * A : ℝ≥0) : ℝ) * ‖ContinuousMap.toLp p volume ℂ fCont‖) :=
          ENNReal.ofReal_le_ofReal hnorm_T
    _ = ((C₀ * K : ℝ≥0) : ℝ≥0∞) * (A : ℝ≥0∞) * ‖ContinuousMap.toLp p volume ℂ fCont‖ₑ := by
          rw [ENNReal.ofReal_mul (C₀ * K * A).coe_nonneg, ofReal_norm, NNReal.coe_mul]
          simp [ENNReal.ofReal_coe_nnreal, mul_assoc]
    _ = ((C₀ * K : ℝ≥0) : ℝ≥0∞) * (A : ℝ≥0∞) *
          eLpNorm (ContinuousMap.toLp p volume ℂ fCont : UnitAddTorus (Fin d) → ℂ) p volume := by
          rw [MeasureTheory.Lp.eNorm_def]

/-- **$L^p(\mathbb{T}^d)$ Mihlin--Hörmander bound for mean-zero smooth functions**: when
`mFourierCoeff f 0 = 0`, any bounded extension `m'` agreeing with `m` on `k ≠ 0` satisfies the
same $L^p(\mathbb{T}^d)$ bound. -/
theorem eLpNorm_scalarMultiplierCLM_smooth_zero_mean_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ}
    (hN : d < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ {m' : (Fin d → ℤ) → ℂ},
        (∀ k ≠ 0, m' k = m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) →
      ∀ (hm' : ∃ B, ∀ k : Fin d → ℤ, ‖m' k‖ ≤ B)
        {f : UnitAddTorus (Fin d) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)),
        mFourierCoeff f 0 = 0 →
        eLpNorm (scalarMultiplierCLM m' hm' (ContinuousMap.toLp 2 volume ℂ
          ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) :
          UnitAddTorus (Fin d) → ℂ) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := eLpNorm_scalarMultiplierCLM_smooth_le hd hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA {m'} hm'_eq hm' {f} hf hf0 ↦ ?_⟩
  let m₀ : (Fin d → ℤ) → ℂ := fun k ↦ if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))
  have hm₀ : ∃ B, ∀ k : Fin d → ℤ, ‖m₀ k‖ ≤ B := by
    obtain ⟨B, hB⟩ := hm'
    refine ⟨max 0 B, fun k ↦ ?_⟩
    by_cases hk : k = 0
    · simp [m₀, hk]
    · simp only [m₀, hk, ↓reduceIte, ← hm'_eq k hk]; exact (hB k).trans (le_max_right _ _)
  have heq_l2 : scalarMultiplierCLM m' hm' (ContinuousMap.toLp 2 volume ℂ
      ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) =
      scalarMultiplierCLM m₀ hm₀ (ContinuousMap.toLp 2 volume ℂ
      ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩) := by
    refine eq_of_mFourierCoeff_eq fun k ↦ ?_
    simp only [mFourierCoeff_scalarMultiplierCLM]
    by_cases hk : k = 0
    · subst hk
      rw [mFourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _)]
      change m' 0 * mFourierCoeff f 0 = m₀ 0 * mFourierCoeff f 0
      rw [hf0, mul_zero, mul_zero]
    · simp [m₀, hk, hm'_eq k hk]
  rw [heq_l2]
  exact hC hm hmA hm₀ hf

end TorusMihlin

end UnitAddTorus
