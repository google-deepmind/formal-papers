module

public import PaperLib.Probability.LevyProcess.GeneralizedTemperedStable.CharExp
public import PaperLib.Probability.LevyProcess.ParametricStable
public import TauCeti.Probability.Cdf

import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Distributions.CompoundPoisson.Support
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Generalized Tempered Stable Fourier Decay, Regularity, Tail Bounds, and Moments

This module proves Fourier decay, smooth density existence, strict CDF monotonicity, exponential
moments and finite mean, upper- and lower-tail asymptotics, reflection identities, and concrete
benchmark witnesses for Generalized Tempered Stable (GTS) laws `ProbabilityTheory.gtsMeasure`:

1. **Fourier decay & smooth density**: `ProbabilityTheory.norm_charFun_gtsMeasure_le_of_sum_pos`,
   `ProbabilityTheory.norm_charFun_gtsMeasure_le`, `ProbabilityTheory.hasPDF_gtsMeasure`,
   `ProbabilityTheory.nullSingletonClass_gtsMeasure`, `ProbabilityTheory.continuous_cdf_gtsMeasure`,
   and `ProbabilityTheory.strictMono_cdf_gtsMeasure`.
2. **Exponential moments, tail asymptotics & reflection**:
   `ProbabilityTheory.integrable_exp_mul_gtsMeasure`, `ProbabilityTheory.integrable_id_gtsMeasure`,
   `ProbabilityTheory.gtsMeasure_upperTail_upper_bound`,
   `ProbabilityTheory.gtsMeasure_upperTail_lower_bound`,
   `ProbabilityTheory.gtsMeasure_map_neg`, `ProbabilityTheory.gtsMeasure_map_neg_eq_self`,
   `ProbabilityTheory.gtsMeasure_lowerTail_upper_bound`, and
   `ProbabilityTheory.gtsMeasure_lowerTail_lower_bound`.
3. **Concrete benchmark witnesses**: `ProbabilityTheory.witness_gts_interior`,
   `ProbabilityTheory.witness_gts_infiniteVariation`, and
   `ProbabilityTheory.witness_gts_zeroActivity`.

## Main declarations

- `ProbabilityTheory.norm_charFun_gtsMeasure_le_of_sum_pos`,
  `ProbabilityTheory.norm_charFun_gtsMeasure_le`, `ProbabilityTheory.hasPDF_gtsMeasure`,
  `ProbabilityTheory.nullSingletonClass_gtsMeasure`, `ProbabilityTheory.continuous_cdf_gtsMeasure`,
  `ProbabilityTheory.strictMono_cdf_gtsMeasure`.
- `ProbabilityTheory.integrable_exp_mul_gtsMeasure`, `ProbabilityTheory.integrable_id_gtsMeasure`,
  `ProbabilityTheory.gtsMeasure_upperTail_upper_bound`,
  `ProbabilityTheory.gtsMeasure_upperTail_lower_bound`,
  `ProbabilityTheory.gtsMeasure_map_neg`, `ProbabilityTheory.gtsMeasure_map_neg_eq_self`,
  `ProbabilityTheory.gtsMeasure_lowerTail_upper_bound`,
  `ProbabilityTheory.gtsMeasure_lowerTail_lower_bound`.
- `ProbabilityTheory.witness_gts_interior`, `ProbabilityTheory.witness_gts_infiniteVariation`,
  `ProbabilityTheory.witness_gts_zeroActivity`.

## References

* A. H. Nzokem, *Comparing Bitcoin and Ethereum tail behavior via Q-Q analysis of cryptocurrency
  returns*, arXiv:2507.01983 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (compoundPoissonMeasure compoundPoissonMeasure_zero
  charFun_compoundPoissonMeasure hasSum_compoundPoissonMeasure_real_apply
  integrable_exp_mul_compoundPoissonMeasure list_sum_mem_support_compoundPoissonMeasure
  mgf_compoundPoissonMeasure_cond)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. Characteristic-function decay, smooth density, and strict CDF monotonicity -/

section DecayDensityAndStrictMono

private lemma isSubordinatorLevyMeasure_restrict {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (s : Set ℝ) :
    IsSubordinatorLevyMeasure (Q.restrict s) := by
  rw [isSubordinatorLevyMeasure_iff, isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  refine ⟨⟨⟨le_antisymm ((Measure.restrict_apply_le s {0}).trans_eq hQ.1.1.1) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hQ.1.1.2⟩,
    le_antisymm ((Measure.restrict_apply_le s (Iic 0)).trans_eq hQ.1.2) bot_le⟩,
    (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
      le_rfl).trans_lt hQ.2⟩

private lemma re_gtsPosTerm_le_zero {α β lam : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (ξ : ℝ) :
    ((α : ℂ) * Complex.Gamma (-β) *
      (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))).re ≤ 0 := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp
  · rw [← neg_subordinatorCharExponent_oneSided hα_pos.le hβ0 hβ1 hlam ξ, Complex.neg_re,
      neg_nonpos]
    let p : GTSParameters := ⟨0, β, β, α, α, lam, lam⟩
    have hp : p.IsFiniteVar :=
      ⟨hβ0.le, hβ1, hβ0.le, hβ1, hα_pos.le, hα_pos.le, hlam.le, hlam.le⟩
    exact re_subordinatorCharExponent_nonneg
      (isSubordinatorLevyMeasure_gtsPosLevyMeasure hp (Or.inr (Or.inl hlam))) ξ

private lemma re_gtsPosTerm_le_of_le_abs {α β lam ξ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hξ : lam ≤ |ξ|) :
    ((α : ℂ) * Complex.Gamma (-β) *
      (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))).re ≤
      -(α * Real.exp (-Real.pi) / (2 * Real.pi ^ β)) * |ξ| ^ β := by
  let Q := volume.withDensity fun x ↦
    ENNReal.ofReal (if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0)
  have hQ_eq : Q = temperedStableLevyMeasure β α lam := by
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, temperedStableLevyDensity_of_pos hβ0 (by linarith) hα hlam hx,
        add_comm 1 β, neg_mul]
    · rw [ite_eq_right hx, temperedStableLevyDensity_of_nonpos (not_lt.mp hx)]
  have hsub_ts : IsSubordinatorLevyMeasure (temperedStableLevyMeasure β α lam) := by
    have hsp := isSpectrallyPositiveLevyMeasure_temperedStableLevyMeasure hβ0 (by linarith) hα hlam
    refine isSubordinatorLevyMeasure_iff.mpr ⟨hsp, ?_⟩
    rw [← hQ_eq]
    let p : GTSParameters := ⟨0, β, β, α, α, lam, lam⟩
    have hp : p.IsFiniteVar := ⟨hβ0.le, hβ1, hβ0.le, hβ1, hα.le, hα.le, hlam.le, hlam.le⟩
    exact (isSubordinatorLevyMeasure_iff.mp
      (isSubordinatorLevyMeasure_gtsPosLevyMeasure hp (Or.inr (Or.inl hlam)))).2
  have hre_eq : ((α : ℂ) * Complex.Gamma (-β) *
      (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))).re =
      (temperedStableCharExp β α lam ξ).re := by
    rw [← neg_subordinatorCharExponent_oneSided hα.le hβ0 hβ1 hlam ξ]
    change (-subordinatorCharExponent Q ξ).re = (temperedStableCharExp β α lam ξ).re
    rw [hQ_eq, re_temperedStableCharExp_eq hβ0 (by linarith) hα hlam ξ, Complex.neg_re,
      re_subordinatorCharExponent hsub_ts ξ, temperedStableLevyMeasure_def,
      restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_temperedStableLevyDensity β α lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (temperedStableLevyDensity_nonneg β α lam x),
      temperedStableLevyDensity_of_pos hβ0 (by linarith) hα hlam hx, smul_eq_mul]; ring
  rw [hre_eq]
  exact re_temperedStableCharExp_le hβ0 (by linarith) hα hlam hξ

/-- Stretched-exponential decay of `‖charFun (gtsMeasure p 1) ξ‖` when `0 < β₊, β₋ < 1`,
`0 < α₊ + α₋`, `0 ≤ α₊, α₋`, and `0 < λ₊, λ₋`. -/
theorem norm_charFun_gtsMeasure_le_of_sum_pos {p : GTSParameters}
    (hβPos0 : 0 < p.βPos) (hβPos1 : p.βPos < 1)
    (hβNeg0 : 0 < p.βNeg) (hβNeg1 : p.βNeg < 1)
    (hα : 0 < p.αPos + p.αNeg) (hαPos : 0 ≤ p.αPos) (hαNeg : 0 ≤ p.αNeg)
    (hlamPos : 0 < p.lamPos) (hlamNeg : 0 < p.lamNeg) :
    ∃ c > 0, ∃ β > (0 : ℝ), ∃ R ≥ 0, ∀ ξ : ℝ, R ≤ |ξ| →
      ‖charFun (gtsMeasure p 1) ξ‖ ≤ Real.exp (-c * |ξ| ^ β) := by
  have hcf : ∀ ξ : ℝ, ‖charFun (gtsMeasure p 1) ξ‖ = Real.exp ((gtsCharExp p ξ).re) := fun ξ ↦ by
    rw [charFun_gtsMeasure hβPos0 hβPos1 hβNeg0 hβNeg1 hαPos hαNeg hlamPos hlamNeg zero_le_one ξ,
      Complex.ofReal_one, one_mul, Complex.norm_exp]
  have hre_split : ∀ ξ : ℝ, (gtsCharExp p ξ).re =
      ((p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
        (((p.lamPos : ℂ) - Complex.I * ξ) ^ (p.βPos : ℂ) - (p.lamPos : ℂ) ^ (p.βPos : ℂ))).re +
      ((p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
        (((p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βNeg : ℂ) -
          (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))).re := fun ξ ↦ by
    rw [gtsCharExp_def, Complex.add_re, Complex.add_re,
      show (Complex.I * (p.μ : ℂ) * (ξ : ℂ)).re = 0 by simp, zero_add]
    congr 2
    rw [show (p.lamNeg : ℂ) + Complex.I * (ξ : ℂ) = (p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) by
      push_cast; ring]
  rcases lt_or_ge 0 p.αPos with hPos | hPos
  · refine ⟨p.αPos * Real.exp (-Real.pi) / (2 * Real.pi ^ p.βPos), by positivity,
      p.βPos, hβPos0, p.lamPos, hlamPos.le, fun ξ hξ ↦ ?_⟩
    rw [hcf ξ]; refine Real.exp_le_exp.mpr ?_; rw [hre_split ξ]
    linarith [re_gtsPosTerm_le_of_le_abs hPos hβPos0 hβPos1 hlamPos hξ,
      re_gtsPosTerm_le_zero hαNeg hβNeg0 hβNeg1 hlamNeg (-ξ)]
  · have hNeg : 0 < p.αNeg := by linarith
    refine ⟨p.αNeg * Real.exp (-Real.pi) / (2 * Real.pi ^ p.βNeg), by positivity,
      p.βNeg, hβNeg0, p.lamNeg, hlamNeg.le, fun ξ hξ ↦ ?_⟩
    have hNeg_bd : ((p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
        (((p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βNeg : ℂ) -
          (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))).re ≤
        -(p.αNeg * Real.exp (-Real.pi) / (2 * Real.pi ^ p.βNeg)) * |ξ| ^ p.βNeg := by
      simpa only [abs_neg] using
        re_gtsPosTerm_le_of_le_abs hNeg hβNeg0 hβNeg1 hlamNeg (ξ := -ξ) (by simpa using hξ)
    rw [hcf ξ]; refine Real.exp_le_exp.mpr ?_; rw [hre_split ξ]
    linarith [re_gtsPosTerm_le_zero hαPos hβPos0 hβPos1 hlamPos ξ, hNeg_bd]

/-- **Characteristic-function decay for interior GTS parameters**: when `p.IsInterior`,
`‖charFun (gtsMeasure p 1) ξ‖ ≤ exp (-c * |ξ|^β)` for `|ξ| ≥ R`. -/
theorem norm_charFun_gtsMeasure_le {p : GTSParameters} (hp : p.IsInterior) :
    ∃ c > 0, ∃ β > (0 : ℝ), ∃ R ≥ 0, ∀ ξ : ℝ, R ≤ |ξ| →
      ‖charFun (gtsMeasure p 1) ξ‖ ≤ Real.exp (-c * |ξ| ^ β) :=
  norm_charFun_gtsMeasure_le_of_sum_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    (add_pos hp.2.2.2.2.1 hp.2.2.2.2.2.1) hp.2.2.2.2.1.le hp.2.2.2.2.2.1.le
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2

/-- **Continuous bounded probability density for interior GTS laws** via Fourier inversion. -/
theorem hasPDF_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) :
    Integrable (charFun (gtsMeasure p 1)) ∧
      gtsMeasure p 1 =
        volume.withDensity (fun x ↦ ENNReal.ofReal ((gtsMeasure p 1).charFunDensity x)) ∧
      Continuous (gtsMeasure p 1).charFunDensity ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ (gtsMeasure p 1).charFunDensity x ∧
        (gtsMeasure p 1).charFunDensity x ≤ M := by
  obtain ⟨c, hc, β, hβ, R, hR, hdecay⟩ := norm_charFun_gtsMeasure_le hp
  have hdecay' : ∀ ξ : ℝ, R ≤ |ξ| → ‖charFun (gtsMeasure p 1) ξ‖ ≤ 1 * Real.exp (-c * |ξ| ^ β) :=
    fun ξ hξ ↦ (hdecay ξ hξ).trans_eq (one_mul _).symm
  exact ⟨integrable_charFun_of_exp_rpow_decay (α := β) (c := c) (C := 1) (R := R) hβ hc hR hdecay',
    hasPDF_of_charFun_exp_rpow_decay (α := β) (c := c) (C := 1) (R := R) hβ hc hR hdecay'⟩

/-- Atomlessness of `gtsMeasure p 1` in the interior regime. -/
theorem nullSingletonClass_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) :
    NullSingletonClass (gtsMeasure p 1) := by
  obtain ⟨_, hwd, _, _⟩ := hasPDF_gtsMeasure hp
  exact ⟨fun x ↦ hwd ▸ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Continuity of the cumulative distribution function `cdf (gtsMeasure p 1)` in the interior
regime. -/
theorem continuous_cdf_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) :
    Continuous (cdf (gtsMeasure p 1)) := by
  have : NullSingletonClass (gtsMeasure p 1) := nullSingletonClass_gtsMeasure hp
  exact Measure.continuous_cdf_of_noAtoms (gtsMeasure p 1)

private lemma isFiniteMeasure_restrict_Ici_of_isLevyMeasure {Q : Measure ℝ} (hQ : IsLevyMeasure Q)
    {r : ℝ} (hr : 0 < r) : IsFiniteMeasure (Q.restrict (Ici r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hsub : Ici r ⊆ {x : ℝ | r ≤ ‖x‖} := fun x (hx : r ≤ x) ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hr.le.trans hx)] using hx
  exact (measure_mono hsub).trans_lt (hQ.measure_norm_ge_lt_top hr)

private lemma charFun_compoundPoisson_cond_eq {ν : Measure ℝ} [IsFiniteMeasure ν] (ξ : ℝ) :
    charFun (compoundPoissonMeasure (ν Set.univ).toNNReal (ProbabilityTheory.cond ν Set.univ)) ξ =
      Complex.exp (∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂ν) := by
  by_cases h0 : ν Set.univ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [hν0, charFun_dirac]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν Set.univ) :=
      cond_isProbabilityMeasure h0
    rw [charFun_compoundPoissonMeasure]; congr 1
    have hint : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ξ * x))
        (ProbabilityTheory.cond ν Set.univ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply_real]
    simp_rw [show ∀ x : ℝ, (ξ : ℂ) * (x : ℂ) * Complex.I = Complex.I * (ξ : ℂ) * (x : ℂ) from
      fun x ↦ by ring]
    have h1_int : (1 : ℂ) = ∫ _, (1 : ℂ) ∂(ProbabilityTheory.cond ν Set.univ) := by simp
    nth_rw 1 [h1_int]
    rw [← integral_sub hint (integrable_const (1 : ℂ)),
      ProbabilityTheory.cond, Measure.restrict_univ,
      integral_smul_measure, ENNReal.toReal_inv,
      show ((ν Set.univ).toNNReal : ℝ) = (ν Set.univ).toReal from rfl,
      Complex.real_smul, ← mul_assoc]
    have hpos : (ν Set.univ).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top ν Set.univ⟩
    rw [show (((ν Set.univ).toReal : ℝ) : ℂ) * (((ν Set.univ).toReal⁻¹ : ℝ) : ℂ) = 1 by
        push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos), one_mul]

private lemma neg_subordinatorCharExponent_eq_integral {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂Q = -subordinatorCharExponent Q u := by
  have hIic : ∀ᵐ x ∂Q, x ∈ Ioi (0 : ℝ) :=
    ae_iff.mpr (by convert hQ.1.2 using 2; ext x; simp)
  rw [subordinatorCharExponent_def, Measure.restrict_eq_self_of_ae_mem hIic, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma map_prmSubordinator_one_of_isFiniteMeasure {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) [IsFiniteMeasure Q] :
    ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw.map (prmSubordinator Q 1) =
      compoundPoissonMeasure (Q Set.univ).toNNReal (ProbabilityTheory.cond Q Set.univ) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  have hm : Measurable (prmSubordinator Q 1) := measurable_prmSubordinator_uncond Q 1
  have : IsProbabilityMeasure (P.map (prmSubordinator Q 1)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  by_cases h0 : Q Set.univ = 0
  · have hQ0 : Q = 0 := Measure.measure_univ_eq_zero.mp h0
    have hcp0 : compoundPoissonMeasure (Q Set.univ).toNNReal (ProbabilityTheory.cond Q Set.univ) =
        Measure.dirac 0 := by simp [h0, compoundPoissonMeasure_zero]
    rw [hcp0]
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [show ∀ x : ℝ, (ξ : ℂ) * (x : ℂ) * Complex.I = Complex.I * (ξ : ℂ) * (x : ℂ) from
      fun x ↦ by ring]
    rw [charFun_prmSubordinator hQ zero_le_one ξ, hQ0]
    simp [subordinatorCharExponent_def, charFun_dirac]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond Q Set.univ) :=
      cond_isProbabilityMeasure h0
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [show ∀ x : ℝ, (ξ : ℂ) * (x : ℂ) * Complex.I = Complex.I * (ξ : ℂ) * (x : ℂ) from
      fun x ↦ by ring]
    rw [charFun_prmSubordinator hQ zero_le_one ξ, charFun_compoundPoisson_cond_eq,
      neg_subordinatorCharExponent_eq_integral hQ ξ, Complex.ofReal_one, neg_one_mul]

private lemma integral_cexp_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) (ξ : ℝ) :
    ∫ ω, Complex.exp ((ξ : ℂ) * (prmSubordinator Q 1 ω : ℝ) * Complex.I)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw =
      Complex.exp (-subordinatorCharExponent Q ξ) := by
  simp_rw [show ∀ ω, (ξ : ℂ) * (prmSubordinator Q 1 ω : ℝ) * Complex.I =
      Complex.I * (ξ : ℂ) * (prmSubordinator Q 1 ω : ℝ) from fun ω ↦ by ring]
  rw [charFun_prmSubordinator hQ zero_le_one ξ, Complex.ofReal_one, neg_one_mul]

private lemma ae_prmGood_gts {Q : Measure ℝ} [SigmaFinite Q] (hQ : IsSubordinatorLevyMeasure Q) :
    ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  let P := Λ.poissonLaw
  rw [ae_all_iff]; intro n
  let S (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω
  have hI : MeasurableSet (Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hSm : MeasurableSet {ω | S ω < ∞} :=
    measurableSet_lt (measurable_prmJumpSum hI) measurable_const
  have hmin : Integrable (fun x : ℝ ↦ min x 1) (Q.restrict (Ioi 0)) := by
    refine ⟨(continuous_id.min continuous_const).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← Ioo_union_Ici_eq_Ioi zero_lt_one,
      Measure.restrict_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo (0 : ℝ) 1) (h2 : _ ∈ Ici (1 : ℝ)) ↦
          not_lt_of_ge h2 h1.2) measurableSet_Ici,
      lintegral_add_measure]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_lt hQ.2
      rw [Real.eNorm_eq_ofReal (le_min hx.1.le zero_le_one)]
      exact ENNReal.ofReal_le_ofReal (min_le_left x 1)
    · have hge1 : Q (Ici 1) < ∞ :=
        (measure_mono (show Ici (1 : ℝ) ⊆ {x | 1 ≤ ‖x‖} from
          fun x (hx : (1 : ℝ) ≤ x) ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
          (hQ.1.1.measure_norm_ge_lt_top zero_lt_one)
      refine (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_Ici
        fun x hx ↦ ?_).trans_lt (by simpa [setLIntegral_const] using hge1)
      rw [Real.eNorm_eq_ofReal (le_min (zero_lt_one.trans_le hx).le zero_le_one)]
      exact (ENNReal.ofReal_le_ofReal (min_le_right x 1)).trans_eq ENNReal.ofReal_one
  let c (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ 1 - Real.exp (-c k * x)) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ min x 1)
      (fun _ ↦ by fun_prop) hmin
      (fun k ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hc0 : 0 ≤ c k := by positivity
        have hc1 : c k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))),
          neg_mul]
        refine le_min ?_ (by linarith [Real.exp_pos (-(c k * x))])
        calc 1 - Real.exp (-(c k * x)) ≤ c k * x := by
              linarith [Real.add_one_le_exp (-(c k * x))]
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right hc1 hx.le
          _ = x := one_mul x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have h0 : Tendsto (fun k : ℕ ↦ -c k * x) atTop (𝓝 0) := by
          simpa [c] using ((tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg).mul_const x
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (Real.continuous_exp.continuousAt.tendsto.comp h0))
    rwa [integral_zero] at h
  have hlim1 : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ∫ x in Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim_int.const_mul (-(n : ℝ))))
  have hlap : ∀ k : ℕ, ∫⁻ ω, ENNReal.expNeg (ENNReal.ofReal (c k) * S ω) ∂P =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ∫ x in Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)) := by
    intro k
    have hck : 0 ≤ c k := by positivity
    let f : ℝ × ℝ → ℝ≥0∞ :=
      (Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)).indicator (fun p ↦ ENNReal.ofReal (c k * p.2))
    have hf : Measurable f :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator hI
    have hlhs : ∫⁻ ω, ENNReal.expNeg (ENNReal.ofReal (c k) * S ω) ∂P =
        P.laplaceFunctional id f := by
      rw [Measure.laplaceFunctional_def]
      refine lintegral_congr fun ω ↦
        congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞)) (congrArg ENNReal.expNeg ?_)
      rw [lintegral_indicator hI, id_eq,
        ← lintegral_const_mul _ (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (by fun_prop)]
      exact (setLIntegral_congr_fun hI fun _ _ ↦ ENNReal.ofReal_mul hck).symm
    rw [hlhs, Measure.laplaceFunctional_poissonLaw Λ hf,
      show (fun p : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) =
          (Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)).indicator
            (fun p ↦ ENNReal.ofReal (1 - Real.exp (-c k * p.2))) by
        ext p; by_cases hp : p ∈ Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)
        · have hnn : 0 ≤ c k * p.2 := mul_nonneg hck hp.2.le
          simp only [f, indicator_of_mem hp]
          rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.expNeg_coe,
            show ((ENNReal.ofReal (c k * p.2)).toNNReal : ℝ) = c k * p.2 from
              ENNReal.toReal_ofReal hnn]
          change 1 - ENNReal.ofReal (Real.exp (-(c k * p.2))) = _
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), neg_mul]
        · simp [f, indicator_of_notMem hp],
      lintegral_indicator hI, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 - Real.exp (-c k * p.2))) (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    have hnn : ∀ᵐ x ∂Q.restrict (Ioi 0), 0 ≤ 1 - Real.exp (-c k * x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))
    have hint_c : Integrable (fun x : ℝ ↦ 1 - Real.exp (-c k * x)) (Q.restrict (Ioi 0)) := by
      refine (hmin.const_mul (max (c k) 1)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))),
        neg_mul]
      have hbound : 1 - Real.exp (-(c k * x)) ≤ min (c k * x) 1 :=
        le_min (by linarith [Real.add_one_le_exp (-(c k * x))])
          (by linarith [Real.exp_pos (-(c k * x))])
      refine hbound.trans ?_
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_left hx1]
        exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
      · rw [min_eq_right hx1, mul_one]; exact (min_le_right _ _).trans (le_max_right _ _)
    rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal hint_c hnn,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.expNeg_coe,
      show ((ENNReal.ofReal ((n : ℝ) * ∫ x in Ioi 0, 1 - Real.exp (-c k * x) ∂Q)).toNNReal : ℝ) =
          (n : ℝ) * ∫ x in Ioi 0, 1 - Real.exp (-c k * x) ∂Q from
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg_of_ae hnn)),
      neg_mul]
    rfl
  have h1 : 1 ≤ P {ω | S ω < ∞} := le_of_tendsto hlim1 (.of_forall fun k ↦ by
    rw [← hlap k, ← lintegral_indicator_one hSm]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : S ω < ∞
    · rw [indicator_of_mem hω]; exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    · have htop : S ω = ∞ := top_unique (le_of_not_gt hω)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < c k)).ne',
        ENNReal.expNeg_top]; exact zero_le)
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (μ := P) hSm).mpr (le_antisymm prob_le_one h1)

private lemma map_restrict_Ioc_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBIoi : B ⊆ Ioi (0 : ℝ)) :
    ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw.map
        (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ q in Ioc 0 1 ×ˢ B, ENNReal.ofReal q.2 ∂ω).toReal) =
      ((volume.restrict (Ioi (0 : ℝ))).prod (Q.restrict B)).poissonLaw.map
        (prmSubordinator (Q.restrict B) 1) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  let P := Λ.poissonLaw
  let R : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := fun ω ↦ ω.restrict (univ ×ˢ B)
  have hRm : Measurable R :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa only [R, Measure.restrict_apply hA, comp_apply] using
        Measure.measurable_coe (hA.inter (MeasurableSet.univ.prod hBm))
  have hmapR : P.map R = ((volume.restrict (Ioi (0 : ℝ))).prod (Q.restrict B)).poissonLaw := by
    have h1 : TauCeti.Probability.IsPoissonRandomMeasure P R
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.restrict B)) := by
      have hr := (TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf)).restrict
        (MeasurableSet.univ.prod hBm)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at hr
    have h2 := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.restrict B)) hf)
    simpa using (h1.identDistrib h2).map_eq
  have hQ' : IsSubordinatorLevyMeasure (Q.restrict B) := isSubordinatorLevyMeasure_restrict hQ B
  have hae : (fun ω : Measure (ℝ × ℝ) ↦
        (∫⁻ q in Ioc 0 1 ×ˢ B, ENNReal.ofReal q.2 ∂ω).toReal) =ᵐ[P]
      fun ω ↦ prmSubordinator (Q.restrict B) 1 (R ω) := by
    filter_upwards [ae_prmGood_gts hQ] with ω hω
    have hωR : ∀ n : ℕ, ∫⁻ q in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal q.2 ∂(R ω) < ∞ :=
      fun n ↦ (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
        le_rfl).trans_lt (hω n)
    classical
    rw [prmSubordinator_def, ite_eq_left ⟨hQ', zero_le_one, hωR⟩]
    have hI : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
      measurableSet_Ioc.prod measurableSet_Ioi
    have hset : Ioc (0 : ℝ) 1 ×ˢ B = (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ∩ (Set.univ ×ˢ B) := by
      ext p
      simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hBIoi h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [Measure.restrict_restrict hI, hset]
  rw [Measure.map_congr hae]
  change P.map ((prmSubordinator (Q.restrict B) 1) ∘ R) = _
  rw [← Measure.map_map (measurable_prmSubordinator_uncond _ 1) hRm, hmapR]

private lemma mem_support_gtsPos_of_gt {p : GTSParameters} (hp : p.IsInterior) {x : ℝ}
    (hx : 1 < x) : x ∈ ((gtsPosLevyMeasure p).restrict (Ioi 1)).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨a, b, hxab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let a' := max a 1
  have ha'x : a' < x := max_lt hxab.1 hx
  have hsub : Ioo a' b ⊆ U ∩ Ioi 1 := fun y hy ↦
    ⟨habU ⟨(le_max_left a 1).trans_lt hy.1, hy.2⟩, (le_max_right a 1).trans_lt hy.1⟩
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [gtsPosLevyMeasure_def, withDensity_apply _ measurableSet_Ioo]
  have hc_pos : 0 < p.αPos * Real.exp (-p.lamPos * b) / b ^ (1 + p.βPos) := by
    have hb0 : 0 < b := by linarith [hx, hxab.2]
    have hα : 0 < p.αPos := hp.2.2.2.2.1
    have hβ : 0 < 1 + p.βPos := by linarith [hp.1]
    positivity
  have hle : ENNReal.ofReal (p.αPos * Real.exp (-p.lamPos * b) / b ^ (1 + p.βPos)) *
      volume (Ioo a' b) ≤
      ∫⁻ y in Ioo a' b, ENNReal.ofReal
        (if 0 < y then p.αPos * Real.exp (-p.lamPos * y) / y ^ (1 + p.βPos) else 0) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae
      ((Measurable.ite measurableSet_Ioi (by fun_prop)
        measurable_const).ennreal_ofReal.aemeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := by linarith [le_max_right a 1, hy.1]
    rw [ite_eq_left hy0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-p.lamPos * b) ≤ Real.exp (-p.lamPos * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.2.le (by linarith [hp.2.2.2.2.2.2.1]))
    have hrpow : y ^ (1 + p.βPos) ≤ b ^ (1 + p.βPos) :=
      Real.rpow_le_rpow hy0.le hy.2.le (by linarith [hp.1])
    exact div_le_div₀ (mul_nonneg hp.2.2.2.2.1.le (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left hexp hp.2.2.2.2.1.le) (Real.rpow_pos_of_pos hy0 _) hrpow
  refine lt_of_lt_of_le ?_ hle
  rw [Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha'x.trans hxab.2))).ne'

private lemma strictMono_cdf_conv_of_strictMono {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h2 : StrictMono (cdf μ₂)) : StrictMono (cdf (μ₁ ∗ μ₂)) := by
  intro a b hab
  rw [Measure.cdf_conv μ₁ μ₂ a, Measure.cdf_conv μ₁ μ₂ b, ← sub_pos]
  have hint : ∀ c : ℝ, Integrable (fun y : ℝ ↦ cdf μ₂ (c - y)) μ₁ := fun c ↦
    Integrable.of_bound
      ((monotone_cdf μ₂).measurable.comp (measurable_const_sub c)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ₂ _)]; exact cdf_le_one μ₂ _)
  rw [← integral_sub (hint b) (hint a)]
  have hnn : 0 ≤ᵐ[μ₁] fun y ↦ cdf μ₂ (b - y) - cdf μ₂ (a - y) :=
    ae_of_all _ fun y ↦ sub_nonneg.mpr (monotone_cdf μ₂ (by linarith))
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn ((hint b).sub (hint a))).mp h0.symm
  obtain ⟨y, hy⟩ := hae.exists
  dsimp only [Pi.zero_apply] at hy
  linarith [h2 (show a - y < b - y by linarith), hy]

/-- **Strict monotonicity of the GTS cumulative distribution function**: when `p.IsInterior`,
`cdf (gtsMeasure p 1)` is strictly increasing on all of `ℝ`. -/
theorem strictMono_cdf_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) :
    StrictMono (cdf (gtsMeasure p 1)) := by
  have hQPos := isSubordinatorLevyMeasure_gtsPosLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.1))
  have hQNeg := isSubordinatorLevyMeasure_gtsNegLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.2))
  let QPosSmall := (gtsPosLevyMeasure p).restrict (Ioo 0 1)
  let QPosBig := (gtsPosLevyMeasure p).restrict (Ici 1)
  let QNegSmall := (gtsNegLevyMeasure p).restrict (Ioo 0 1)
  let QNegBig := (gtsNegLevyMeasure p).restrict (Ici 1)
  have hQPosS := isSubordinatorLevyMeasure_restrict hQPos (Ioo 0 1)
  have hQPosB := isSubordinatorLevyMeasure_restrict hQPos (Ici 1)
  have hQNegS := isSubordinatorLevyMeasure_restrict hQNeg (Ioo 0 1)
  have hQNegB := isSubordinatorLevyMeasure_restrict hQNeg (Ici 1)
  have hfinPosB := isFiniteMeasure_restrict_Ici_of_isLevyMeasure hQPos.1.1 zero_lt_one
  have hfinNegB := isFiniteMeasure_restrict_Ici_of_isLevyMeasure hQNeg.1.1 zero_lt_one
  have hsplitQ : ∀ {Q : Measure ℝ}, IsSubordinatorLevyMeasure Q →
      Q = Q.restrict (Ioo 0 1) + Q.restrict (Ici 1) := by
    intro Q hQ
    have hIoi : Q.restrict (Ioi 0) = Q :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by convert hQ.1.2 using 2; ext x; simp))
    nth_rw 1 [← hIoi, ← Ioo_union_Ici_eq_Ioi zero_lt_one]
    exact Measure.restrict_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo (0 : ℝ) 1)
      (h2 : _ ∈ Ici (1 : ℝ)) ↦ not_lt_of_ge h2 h1.2) measurableSet_Ici
  let PPosS := ((volume.restrict (Ioi (0 : ℝ))).prod QPosSmall).poissonLaw
  let PNegS := ((volume.restrict (Ioi (0 : ℝ))).prod QNegSmall).poissonLaw
  let μSmall : Measure ℝ := (PPosS.prod PNegS).map fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
    p.μ + prmSubordinator QPosSmall 1 q.1 - prmSubordinator QNegSmall 1 q.2
  have hmSmall : Measurable fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      p.μ + prmSubordinator QPosSmall 1 q.1 - prmSubordinator QNegSmall 1 q.2 :=
    (measurable_const.add ((measurable_prmSubordinator_uncond _ 1).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond _ 1).comp measurable_snd)
  have : IsProbabilityMeasure μSmall :=
    (Measure.isProbabilityMeasure_map_iff hmSmall.aemeasurable).mpr inferInstance
  let νBig : Measure ℝ := QPosBig + QNegBig.map Neg.neg
  have hνBig_pos : νBig Set.univ ≠ 0 := by
    intro h0
    have h0' : QPosBig Set.univ + (QNegBig.map Neg.neg) Set.univ = 0 := by
      simpa only [νBig, add_apply] using h0
    have h2 : QPosBig (Ioo 1 2) = 0 := measure_mono_null (subset_univ _) (add_eq_zero.mp h0').1
    have hmem : (3 / 2 : ℝ) ∈ (QPosBig.restrict (Ioi 1)).support := by
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left Ioi_subset_Ici_self]
      exact mem_support_gtsPos_of_gt hp (by norm_num)
    have hpos := (Measure.mem_support_iff_forall (3 / 2 : ℝ)).mp hmem (Ioo 1 2)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
    rw [Measure.restrict_apply measurableSet_Ioo] at hpos
    exact hpos.ne' (measure_mono_null inter_subset_left h2)
  have : IsProbabilityMeasure (ProbabilityTheory.cond νBig Set.univ) :=
    cond_isProbabilityMeasure hνBig_pos
  let rBig : ℝ≥0 := (νBig Set.univ).toNNReal
  have hrBig : rBig ≠ 0 := fun hr ↦
    ((ENNReal.toNNReal_eq_zero_iff (νBig Set.univ)).mp hr).elim
      hνBig_pos (measure_ne_top νBig Set.univ)
  let μBig := compoundPoissonMeasure rBig (ProbabilityTheory.cond νBig Set.univ)
  have hconv_eq : gtsMeasure p 1 = μSmall ∗ μBig := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_gtsMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.le
      hp.2.2.2.2.2.1.le hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 zero_le_one ξ,
      Complex.ofReal_one, one_mul, charFun_conv]
    have hcf_small : charFun μSmall ξ = Complex.exp (Complex.I * p.μ * ξ -
        subordinatorCharExponent QPosSmall ξ - subordinatorCharExponent QNegSmall (-ξ)) := by
      rw [charFun_apply_real, integral_map hmSmall.aemeasurable (by fun_prop)]
      have hsp : (fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
            Complex.exp ((ξ : ℂ) * (p.μ + prmSubordinator QPosSmall 1 q.1 -
              prmSubordinator QNegSmall 1 q.2 : ℝ) * Complex.I)) =
          fun q ↦ Complex.exp (Complex.I * p.μ * ξ) *
            (Complex.exp ((ξ : ℂ) * (prmSubordinator QPosSmall 1 q.1 : ℝ) * Complex.I) *
              Complex.exp (((-ξ : ℝ) : ℂ) * (prmSubordinator QNegSmall 1 q.2 : ℝ) *
                Complex.I)) := by
        ext q; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsp, integral_const_mul,
        MeasureTheory.integral_prod_mul
          (fun ω ↦ Complex.exp ((ξ : ℂ) * (prmSubordinator QPosSmall 1 ω : ℝ) * Complex.I))
          (fun ω ↦ Complex.exp (((-ξ : ℝ) : ℂ) * (prmSubordinator QNegSmall 1 ω : ℝ) * Complex.I)),
        integral_cexp_prmSubordinator hQPosS ξ, integral_cexp_prmSubordinator hQNegS (-ξ),
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hcf_big : charFun μBig ξ = Complex.exp (-subordinatorCharExponent QPosBig ξ -
        subordinatorCharExponent QNegBig (-ξ)) := by
      rw [charFun_compoundPoisson_cond_eq]; congr 1
      have hbd : ∀ (μ : Measure ℝ), [IsFiniteMeasure μ] →
          Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ξ * x) - 1) μ := fun μ _ ↦
        Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
          calc ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) - 1‖
              ≤ ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by
                  push_cast; ring, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
      rw [integral_add_measure (hbd QPosBig) (hbd (QNegBig.map Neg.neg)),
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      have hI1 : ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂QPosBig =
          -subordinatorCharExponent QPosBig ξ :=
        neg_subordinatorCharExponent_eq_integral hQPosB ξ
      have hI2 : ∫ x, (Complex.exp (Complex.I * ξ * ((-x : ℝ) : ℂ)) - 1) ∂QNegBig =
          -subordinatorCharExponent QNegBig (-ξ) := by
        rw [← neg_subordinatorCharExponent_eq_integral hQNegB (-ξ)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Complex.ofReal_neg, mul_neg, neg_mul]
      rw [hI1, show (∫ x, (Complex.exp (Complex.I * (ξ : ℂ) * ((-x : ℝ) : ℂ)) - 1) ∂QNegBig) =
        -subordinatorCharExponent QNegBig (-ξ) from hI2]; ring
    rw [hcf_small, hcf_big, ← Complex.exp_add]; congr 1
    have hpos_add : subordinatorCharExponent (gtsPosLevyMeasure p) ξ =
        subordinatorCharExponent QPosSmall ξ + subordinatorCharExponent QPosBig ξ := by
      have h := subordinatorCharExponent_add hQPosS hQPosB ξ; rwa [← hsplitQ hQPos] at h
    have hneg_add : subordinatorCharExponent (gtsNegLevyMeasure p) (-ξ) =
        subordinatorCharExponent QNegSmall (-ξ) + subordinatorCharExponent QNegBig (-ξ) := by
      have h := subordinatorCharExponent_add hQNegS hQNegB (-ξ); rwa [← hsplitQ hQNeg] at h
    rw [gtsCharExp_def, ← neg_subordinatorCharExponent_oneSided hp.2.2.2.2.1.le hp.1 hp.2.1
      hp.2.2.2.2.2.2.1 ξ, ← gtsPosLevyMeasure_def, hpos_add,
      show (p.lamNeg : ℂ) + Complex.I * ξ = (p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) by
        push_cast; ring,
      ← neg_subordinatorCharExponent_oneSided hp.2.2.2.2.2.1.le hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2.2.2.2 (-ξ), ← gtsNegLevyMeasure_def, hneg_add]
    ring
  have hsupp : μBig.support = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have hgt1 : ∀ y : ℝ, 1 < y → y ∈ (ProbabilityTheory.cond νBig Set.univ).support := by
      intro y hy
      rw [Measure.mem_support_iff_forall]; intro U hU
      have hpos : 0 < (QPosBig.restrict (Ioi 1)) U := by
        dsimp only [QPosBig]
        rw [Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_self_of_subset_left Ioi_subset_Ici_self]
        exact (Measure.mem_support_iff_forall y).mp (mem_support_gtsPos_of_gt hp hy) U hU
      rw [ProbabilityTheory.cond, Measure.restrict_univ, smul_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top νBig Set.univ)) ?_
      intro hU0
      rw [add_apply] at hU0
      exact hpos.ne' (le_antisymm
        ((Measure.restrict_apply_le (Ioi 1) U).trans_eq (add_eq_zero.mp hU0).1) bot_le)
    have hltneg1 : ∀ y : ℝ, y < -1 → y ∈ (ProbabilityTheory.cond νBig Set.univ).support := by
      intro y hy
      rw [Measure.mem_support_iff_forall]; intro U hU
      obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
      have hpos : 0 < (QNegBig.restrict (Ioi 1)) (Neg.neg ⁻¹' V) := by
        have hmem := mem_support_gtsPos_of_gt hp.swapNeg (by linarith : 1 < -y)
        rw [gtsPosLevyMeasure_swapNeg] at hmem
        dsimp only [QNegBig]
        rw [Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_self_of_subset_left Ioi_subset_Ici_self]
        exact (Measure.mem_support_iff_forall (-y)).mp hmem (Neg.neg ⁻¹' V)
          ((hVo.preimage continuous_neg).mem_nhds (by simpa using hyV))
      rw [ProbabilityTheory.cond, Measure.restrict_univ, smul_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top νBig Set.univ)) ?_
      intro hU0
      rw [add_apply] at hU0
      have hV0 : (QNegBig.restrict (Ioi 1)) (Neg.neg ⁻¹' V) = 0 := by
        have h2 : (QNegBig.map Neg.neg) V = 0 := measure_mono_null hVU (add_eq_zero.mp hU0).2
        rw [Measure.map_apply measurable_neg hVo.measurableSet] at h2
        exact le_antisymm ((Measure.restrict_apply_le (Ioi 1) (Neg.neg ⁻¹' V)).trans_eq h2) bot_le
      exact hpos.ne' hV0
    have hsum : [max x 0 + 2, x - (max x 0 + 2)].sum = x := by simp
    rw [← hsum]
    exact list_sum_mem_support_compoundPoissonMeasure hrBig _ fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hgt1 _ (by linarith [le_max_right x 0])
      · exact hltneg1 _ (by linarith [le_max_left x 0])
  rw [hconv_eq]
  have hmono : StrictMonoOn (cdf μBig) Set.univ :=
    Measure.strictMonoOn_cdf_of_subset_support μBig ordConnected_univ (by rw [hsupp])
  exact strictMono_cdf_conv_of_strictMono fun a b hab ↦ hmono (mem_univ a) (mem_univ b) hab

end DecayDensityAndStrictMono

/-! ### 2. Exponential moments, tail asymptotics, and reflection -/

section TailBoundsAndReflection

private lemma integrable_exp_mul_gtsMeasure_nonneg {p : GTSParameters} (hp : p.IsInterior)
    {θ : ℝ} (hθ0 : 0 < θ) (hθlam : θ < p.lamPos) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure p 1) ∧
      ∃ M : ℝ, ∫ y, Real.exp (θ * y) ∂(gtsMeasure p 1) ≤ Real.exp (θ * p.μ + M) := by
  let Q := gtsPosLevyMeasure p
  have hQ := isSubordinatorLevyMeasure_gtsPosLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.1))
  let PPos := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsNegLevyMeasure p)).poissonLaw
  have hint_Q : Integrable (fun x : ℝ ↦ Real.exp (θ * x) - 1) Q := by
    let dens : ℝ → ℝ := fun x ↦
      if 0 < x then p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) else 0
    have hdens_nn : ∀ x, 0 ≤ dens x := fun x ↦ by
      dsimp [dens]; have hα := hp.2.2.2.2.1; split_ifs <;> positivity
    have hdens_m : Measurable dens :=
      Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    dsimp only [Q]
    rw [gtsPosLevyMeasure_def, integrable_withDensity_iff hdens_m.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsplit : (univ : Set ℝ) = (Iic 0 ∪ Ioo 0 1) ∪ Ici 1 := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
      rcases le_or_gt x 0 with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases lt_or_ge x 1 with hx1 | hx1
        · exact Or.inl (Or.inr ⟨hx, hx1⟩)
        · exact Or.inr hx1
    rw [← integrableOn_univ, hsplit]
    refine (IntegrableOn.union ?_ ?_).union ?_
    · exact integrableOn_zero.congr_fun (fun x hx ↦ by
        simp [dens, not_lt.mpr hx]) measurableSet_Iic
    · have hpow : IntegrableOn (fun x : ℝ ↦ (θ * Real.exp θ * p.αPos) * x ^ (-p.βPos))
          (Ioo 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
          (by linarith [hp.2.1])).const_mul _
      refine hpow.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_pos hθ0 hx.1).le)),
        Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (hdens_nn x),
        show dens x = p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) by
          dsimp [dens]; exact ite_eq_left hx.1]
      have hmvt : Real.exp (θ * x) - 1 ≤ (θ * Real.exp θ) * x := by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp
          (mul_pos hθ0 hx.1) Real.continuous_exp.continuousOn
          (fun z _ ↦ Real.hasDerivAt_exp z)
        simp only [Real.exp_zero, sub_zero] at hslope
        have hcle : Real.exp c ≤ Real.exp θ :=
          Real.exp_le_exp.mpr (by nlinarith [hc.2, hx.2])
        have heq : Real.exp (θ * x) - 1 = (θ * x) * Real.exp c := by
          rw [hslope, mul_div_cancel₀ _ (mul_pos hθ0 hx.1).ne']
        rw [heq]
        calc (θ * x) * Real.exp c ≤ (θ * x) * Real.exp θ :=
              mul_le_mul_of_nonneg_left hcle (mul_pos hθ0 hx.1).le
          _ = (θ * Real.exp θ) * x := by ring
      have hexp : Real.exp (-p.lamPos * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hp.2.2.2.2.2.2.1, hx.1])
      calc (Real.exp (θ * x) - 1) * (p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos))
          ≤ ((θ * Real.exp θ) * x) * (p.αPos * 1 / x ^ (1 + p.βPos)) :=
            mul_le_mul hmvt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hp.2.2.2.2.1.le) (Real.rpow_nonneg hx.1.le _))
              (div_nonneg (mul_nonneg hp.2.2.2.2.1.le (Real.exp_nonneg _))
                (Real.rpow_nonneg hx.1.le _)) (mul_nonneg (by positivity) hx.1.le)
        _ = (θ * Real.exp θ * p.αPos) * (x ^ (1 : ℝ) * x ^ (-(1 + p.βPos))) := by
            rw [mul_one, div_eq_mul_inv, ← Real.rpow_neg hx.1.le, Real.rpow_one]; ring
        _ = (θ * Real.exp θ * p.αPos) * x ^ (-p.βPos) := by
            rw [← Real.rpow_add hx.1]; congr 2; ring
    · have hexp : IntegrableOn (fun x : ℝ ↦ p.αPos * Real.exp (-(p.lamPos - θ) * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by linarith) 1)).const_mul p.αPos
      refine hexp.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : (1 : ℝ) ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_pos hθ0 hx0).le)),
        Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (hdens_nn x),
        show dens x = p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) by
          dsimp [dens]; exact ite_eq_left hx0]
      have hsub1 : Real.exp (θ * x) - 1 ≤ Real.exp (θ * x) := by linarith
      calc (Real.exp (θ * x) - 1) * (p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos))
          ≤ Real.exp (θ * x) * (p.αPos * Real.exp (-p.lamPos * x) / 1) :=
            mul_le_mul hsub1 (div_le_div_of_nonneg_left
              (mul_nonneg hp.2.2.2.2.1.le (Real.exp_nonneg _)) zero_lt_one
              (Real.one_le_rpow hx (by linarith [hp.1])))
              (div_nonneg (mul_nonneg hp.2.2.2.2.1.le (Real.exp_nonneg _))
                (Real.rpow_nonneg hx0.le _)) (Real.exp_nonneg _)
        _ = p.αPos * Real.exp (-(p.lamPos - θ) * x) := by
            rw [div_one, ← mul_assoc, mul_comm (Real.exp (θ * x)) p.αPos, mul_assoc,
              ← Real.exp_add]; congr 2; ring
  let M : ℝ := ∫ x, (Real.exp (θ * x) - 1) ∂Q
  have hQ_nn : ∀ᵐ x ∂Q, 0 ≤ Real.exp (θ * x) - 1 := by
    have hIoi : ∀ᵐ x ∂Q, x ∈ Ioi (0 : ℝ) :=
      ae_iff.mpr (by convert hQ.1.2 using 2; ext x; simp)
    filter_upwards [hIoi] with x hx
    exact sub_nonneg.mpr (Real.one_le_exp (mul_pos hθ0 hx).le)
  let S (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ :=
    (∫⁻ q in Ioc 0 1 ×ˢ Ici (((n : ℝ) + 1)⁻¹), ENNReal.ofReal q.2 ∂ω).toReal
  have hSn_bd : ∀ n : ℕ, ∫ y, Real.exp (θ * y) ∂(PPos.map (S n)) ≤ Real.exp M := by
    intro n
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let Qn := Q.restrict (Ici ε)
    have hQn_sub : IsSubordinatorLevyMeasure Qn := isSubordinatorLevyMeasure_restrict hQ (Ici ε)
    have hQn_fin := isFiniteMeasure_restrict_Ici_of_isLevyMeasure hQ.1.1 hε
    rw [map_restrict_Ioc_prmSubordinator hQ measurableSet_Ici (fun _ hx ↦ hε.trans_le hx),
      map_prmSubordinator_one_of_isFiniteMeasure hQn_sub]
    by_cases h0 : Qn Set.univ = 0
    · have hcp0 : compoundPoissonMeasure (Qn Set.univ).toNNReal
          (ProbabilityTheory.cond Qn Set.univ) = Measure.dirac 0 := by
        simp [h0, compoundPoissonMeasure_zero]
      rw [hcp0, integral_dirac _ (0 : ℝ), mul_zero, Real.exp_zero, ← Real.exp_zero, Real.exp_le_exp]
      exact integral_nonneg_of_ae hQ_nn
    · have : IsProbabilityMeasure (ProbabilityTheory.cond Qn Set.univ) :=
        cond_isProbabilityMeasure h0
      have hint_Qn : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) Qn := by
        have h1 := (hint_Q.integrableOn (s := Ici ε)).add (integrable_const (1 : ℝ) (μ := Qn))
        exact h1.congr (ae_of_all _ fun x ↦ by simp)
      change ProbabilityTheory.mgf (AddMonoidHom.id ℝ)
          (compoundPoissonMeasure (Qn Set.univ).toNNReal (ProbabilityTheory.cond Qn Set.univ)) θ ≤
        Real.exp M
      rw [mgf_compoundPoissonMeasure_cond measurable_id (measure_ne_top Qn Set.univ)
        hint_Qn.integrableOn]
      refine Real.exp_le_exp.mpr ?_
      simp only [AddMonoidHom.coe_id, id_eq, setIntegral_univ]
      rw [show Qn.real Set.univ = ∫ _, (1 : ℝ) ∂Qn by simp,
        ← integral_sub hint_Qn (integrable_const (1 : ℝ) (μ := Qn)),
        ← setIntegral_univ, Measure.restrict_univ,
        ← integral_indicator (μ := Q) measurableSet_Ici]
      refine MeasureTheory.integral_mono_ae
        (hint_Q.indicator measurableSet_Ici) hint_Q ?_
      filter_upwards [hQ_nn] with x hx
      by_cases hxε : x ∈ Ici ε
      · rw [indicator_of_mem hxε]
      · rw [indicator_of_notMem hxε]; exact hx
  have hS_lim : ∀ᵐ ω ∂PPos,
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (θ * S n ω))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (θ * prmSubordinator Q 1 ω)))) := by
    filter_upwards [ae_prmGood_gts hQ] with ω hω
    classical
    rw [prmSubordinator_def, ite_eq_left ⟨hQ, zero_le_one, hω⟩]
    let ν := ω.withDensity (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2)
    let A (n : ℕ) : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ici (((n : ℝ) + 1)⁻¹)
    have hUnion : ⋃ n : ℕ, A n = Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
      ext ⟨t, x⟩; simp only [A, mem_iUnion, mem_prod, mem_Ioc, mem_Ici, mem_Ioi]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le (by positivity) h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h2
      exact ⟨n, h1, by simpa [one_div] using hn.le⟩
    have hlim_ν : Tendsto (fun n : ℕ ↦ ν (A n)) atTop (𝓝 (ν (Ioc 0 1 ×ˢ Ioi 0))) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop (fun n m hnm ↦ Set.prod_mono Subset.rfl
        (Ici_subset_Ici.mpr (inv_anti₀ (by positivity) (by gcongr))))
    have hfin : ν (Ioc 0 1 ×ˢ Ioi 0) ≠ ∞ := by
      rw [withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)]
      simpa using (hω 1).ne
    have hlim_S : Tendsto (fun n : ℕ ↦ S n ω) atTop
        (𝓝 (∫⁻ q in Ioc 0 1 ×ˢ Ioi 0, ENNReal.ofReal q.2 ∂ω).toReal) := by
      simp_rw [S, ← withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ici)]
      rw [← withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ioi)]
      exact (ENNReal.continuousAt_toReal hfin).tendsto.comp hlim_ν
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim_S.const_mul θ)))
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * prmSubordinator Q 1 ω)) ∂PPos ≤
      ENNReal.ofReal (Real.exp M) := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * prmSubordinator Q 1 ω)) ∂PPos =
        ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (θ * S n ω))) atTop ∂PPos := by
      refine lintegral_congr_ae ?_
      filter_upwards [hS_lim] with ω hω
      exact hω.liminf_eq.symm
    rw [hcongr]
    refine (lintegral_liminf_le fun n ↦ (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_prmJumpSum
          (measurableSet_Ioc.prod measurableSet_Ici)).ennreal_toReal))))).trans
      (Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently)
    have hmS : Measurable (S n) :=
      (measurable_prmJumpSum (measurableSet_Ioc.prod measurableSet_Ici)).ennreal_toReal
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let Qn := Q.restrict (Ici ε)
    have hQn_sub : IsSubordinatorLevyMeasure Qn := isSubordinatorLevyMeasure_restrict hQ (Ici ε)
    have hQn_fin := isFiniteMeasure_restrict_Ici_of_isLevyMeasure hQ.1.1 hε
    have hmap_eq : PPos.map (S n) =
        compoundPoissonMeasure (Qn Set.univ).toNNReal (ProbabilityTheory.cond Qn Set.univ) := by
      rw [map_restrict_Ioc_prmSubordinator hQ measurableSet_Ici (fun _ hx ↦ hε.trans_le hx),
        map_prmSubordinator_one_of_isFiniteMeasure hQn_sub]
    have hintS : Integrable (fun y ↦ Real.exp (θ * y)) (PPos.map (S n)) := by
      rw [hmap_eq]
      by_cases h0 : Qn Set.univ = 0
      · have hcp0 : compoundPoissonMeasure (Qn Set.univ).toNNReal
            (ProbabilityTheory.cond Qn Set.univ) = Measure.dirac 0 := by
          simp [h0, compoundPoissonMeasure_zero]
        rw [hcp0]
        exact integrable_dirac' (by fun_prop) (by simp)
      · have hint_Qn : Integrable (fun x : ℝ ↦ Real.exp (θ * (AddMonoidHom.id ℝ) x)) Qn := by
          simp only [AddMonoidHom.coe_id, id_eq]
          exact ((hint_Q.integrableOn (s := Ici ε)).add (integrable_const (1 : ℝ) (μ := Qn))).congr
            (ae_of_all _ fun x ↦ by simp)
        have hint_cond : Integrable (fun x : ℝ ↦ Real.exp (θ * (AddMonoidHom.id ℝ) x))
            (ProbabilityTheory.cond Qn Set.univ) := by
          rw [ProbabilityTheory.cond, Measure.restrict_univ]
          exact hint_Qn.smul_measure (ENNReal.inv_ne_top.mpr h0)
        exact integrable_exp_mul_compoundPoissonMeasure
          (Qn Set.univ).toNNReal (f := AddMonoidHom.id ℝ) measurable_id hint_cond
    have hmexp : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (θ * y))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S n ω)) ∂PPos
        = ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(PPos.map (S n)) :=
            (lintegral_map hmexp hmS).symm
      _ = ENNReal.ofReal (∫ y, Real.exp (θ * y) ∂(PPos.map (S n))) :=
            (ofReal_integral_eq_lintegral_ofReal hintS
              (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
      _ ≤ ENNReal.ofReal (Real.exp M) := ENNReal.ofReal_le_ofReal (hSn_bd n)
  have hXPos_int : Integrable (fun ω ↦ Real.exp (θ * prmSubordinator Q 1 ω)) PPos := by
    refine ⟨(Real.measurable_exp.comp
      (measurable_const.mul (measurable_prmSubordinator_uncond Q 1))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    exact (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_nonneg _)).trans_lt
      (hfatou.trans_lt ENNReal.ofReal_lt_top)
  have hXPos_le : ∫ ω, Real.exp (θ * prmSubordinator Q 1 ω) ∂PPos ≤ Real.exp M := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg M),
      ofReal_integral_eq_lintegral_ofReal hXPos_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact hfatou
  let f : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ := fun q ↦
    p.μ * 1 + prmSubordinator Q 1 q.1 - prmSubordinator (gtsNegLevyMeasure p) 1 q.2
  have hm_f : Measurable f :=
    (measurable_const.add ((measurable_prmSubordinator_uncond Q 1).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond (gtsNegLevyMeasure p) 1).comp measurable_snd)
  have hXNeg_nn : ∀ ω, 0 ≤ prmSubordinator (gtsNegLevyMeasure p) 1 ω := fun ω ↦ by
    rw [prmSubordinator_def]; split_ifs <;> positivity
  have hpt : ∀ q, Real.exp (θ * f q) ≤
      Real.exp (θ * p.μ) * Real.exp (θ * prmSubordinator Q 1 q.1) := fun q ↦ by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [f]; nlinarith [hXNeg_nn q.2])
  have hdom_int : Integrable
      (fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        Real.exp (θ * p.μ) * Real.exp (θ * prmSubordinator Q 1 q.1)) (PPos.prod PNeg) := by
    have hprod := hXPos_int.mul_prod (integrable_const (1 : ℝ) (μ := PNeg))
    exact (hprod.congr (ae_of_all _ fun q ↦ by simp)).const_mul _
  have hf_int : Integrable (fun q ↦ Real.exp (θ * f q)) (PPos.prod PNeg) :=
    hdom_int.mono' (by fun_prop) (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hpt q)
  have hint_gts : Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure p 1) := by
    rw [gtsMeasure_def]
    exact (integrable_map_measure (by fun_prop) hm_f.aemeasurable).mpr hf_int
  refine ⟨hint_gts, M, ?_⟩
  rw [gtsMeasure_def, integral_map hm_f.aemeasurable (by fun_prop)]
  refine (integral_mono hf_int hdom_int hpt).trans ?_
  have hprod_eq : (∫ q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ),
        Real.exp (θ * prmSubordinator Q 1 q.1) ∂(PPos.prod PNeg)) =
      ∫ ω, Real.exp (θ * prmSubordinator Q 1 ω) ∂PPos := by
    simpa using MeasureTheory.integral_prod_mul
      (fun ω ↦ Real.exp (θ * prmSubordinator Q 1 ω)) (fun _ ↦ (1 : ℝ)) (μ := PPos) (ν := PNeg)
  rw [integral_const_mul, hprod_eq, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hXPos_le (Real.exp_nonneg _)

/-- **Exponential upper bound on the upper tail**: when `p.IsInterior` and `0 < θ < p.lamPos`,
`1 - cdf (gtsMeasure p 1) x ≤ C * exp (-θ * x)` for all `x : ℝ`. -/
theorem gtsMeasure_upperTail_upper_bound {p : GTSParameters} (hp : p.IsInterior) {θ : ℝ}
    (hθ0 : 0 < θ) (hθlam : θ < p.lamPos) :
    ∃ C > 0, ∀ x : ℝ, 1 - cdf (gtsMeasure p 1) x ≤ C * Real.exp (-θ * x) := by
  obtain ⟨hint_gts, M, hint_gts_le⟩ := integrable_exp_mul_gtsMeasure_nonneg hp hθ0 hθlam
  refine ⟨Real.exp (θ * p.μ + M), Real.exp_pos _, fun x ↦ ?_⟩
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hsub : Ioi x ⊆ {y : ℝ | Real.exp (θ * x) ≤ Real.exp (θ * y)} := fun y (hy : x < y) ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.le hθ0.le)
  have hchernoff : Real.exp (θ * x) *
      (gtsMeasure p 1).real {y : ℝ | Real.exp (θ * x) ≤ Real.exp (θ * y)} ≤
      ∫ y, Real.exp (θ * y) ∂(gtsMeasure p 1) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hint_gts
      (Real.exp (θ * x))
  have hmeas_le : (gtsMeasure p 1).real (Ioi x) ≤
      (gtsMeasure p 1).real {y : ℝ | Real.exp (θ * x) ≤ Real.exp (θ * y)} :=
    measureReal_mono hsub
  have hmul_le : Real.exp (θ * x) * (gtsMeasure p 1).real (Ioi x) ≤ Real.exp (θ * p.μ + M) :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_nonneg _)).trans (hchernoff.trans hint_gts_le)
  calc (gtsMeasure p 1).real (Ioi x)
      = (Real.exp (θ * x) * (gtsMeasure p 1).real (Ioi x)) * Real.exp (-θ * x) := by
        rw [mul_assoc, mul_comm ((gtsMeasure p 1).real (Ioi x)) _, ← mul_assoc,
          ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (θ * p.μ + M) * Real.exp (-θ * x) :=
        mul_le_mul_of_nonneg_right hmul_le (Real.exp_nonneg _)

private lemma one_sub_cdf_conv_ge_of_Ioi (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (a x : ℝ) :
    μ₁.real (Ioi a) * (1 - cdf μ₂ (x - a)) ≤ 1 - cdf (μ₁ ∗ μ₂) x := by
  have hint : Integrable (fun y : ℝ ↦ cdf μ₂ (x - y)) μ₁ :=
    Integrable.of_bound
      ((monotone_cdf μ₂).measurable.comp (measurable_const_sub x)).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ₂ _)]
        exact cdf_le_one μ₂ _)
  have h1 : (1 : ℝ) - cdf (μ₁ ∗ μ₂) x = ∫ y, (1 - cdf μ₂ (x - y)) ∂μ₁ := by
    have h1_eq : (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ₁ := by simp
    rw [Measure.cdf_conv μ₁ μ₂ x]
    nth_rw 1 [h1_eq]
    rw [← integral_sub (integrable_const (1 : ℝ)) hint]
  have hint' : Integrable (fun y : ℝ ↦ 1 - cdf μ₂ (x - y)) μ₁ := (integrable_const 1).sub hint
  have hnn : 0 ≤ᵐ[μ₁] fun y : ℝ ↦ 1 - cdf μ₂ (x - y) :=
    ae_of_all _ fun y ↦ sub_nonneg.mpr (cdf_le_one μ₂ _)
  have hset : ∫ _ in Ioi a, (1 - cdf μ₂ (x - a)) ∂μ₁ ≤
      ∫ y in Ioi a, (1 - cdf μ₂ (x - y)) ∂μ₁ := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ₁ _))
      hint'.integrableOn measurableSet_Ioi fun y (hy : a < y) ↦ ?_
    exact sub_le_sub_left (monotone_cdf μ₂ (by linarith)) 1
  rw [setIntegral_const, smul_eq_mul] at hset
  exact hset.trans ((setIntegral_le_integral hint' hnn).trans_eq h1.symm)

private lemma one_jump_compoundPoisson_cond_le (Q : Measure ℝ) [IsFiniteMeasure Q]
    (hQ0 : Q Set.univ ≠ 0) (z : ℝ) :
    Real.exp (-(Q Set.univ).toReal) * Q.real (Ioi z) ≤
      1 - cdf
        (compoundPoissonMeasure (Q Set.univ).toNNReal (ProbabilityTheory.cond Q Set.univ)) z := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond Q Set.univ) := cond_isProbabilityMeasure hQ0
  let r : ℝ≥0 := (Q Set.univ).toNNReal
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hsum :=
    hasSum_compoundPoissonMeasure_real_apply r (ProbabilityTheory.cond Q Set.univ) (Ioi z)
  have h1 := hsum.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  rw [hsum.tsum_eq] at h1
  have hr_eq : (r : ℝ) = Q.real Set.univ := rfl
  have hcond_eq : ((ProbabilityTheory.cond Q Set.univ).convolutionPower 1).real (Ioi z) =
      (Q.real Set.univ)⁻¹ * Q.real (Ioi z) := by
    rw [Measure.convolutionPower_one, ProbabilityTheory.cond, Measure.restrict_univ,
      measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      measureReal_def, measureReal_def]
  have hpos : Q.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hQ0, measure_ne_top Q Set.univ⟩
  refine le_trans (le_of_eq ?_) h1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hr_eq, hcond_eq]
  rw [← measureReal_def]
  field_simp [hpos]

private lemma gtsPosLevyMeasure_real_Ioi_ge {p : GTSParameters} (hp : p.IsInterior)
    {z : ℝ} (hz : 1 ≤ z) :
    p.αPos * Real.exp (-p.lamPos) * (z + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * z) ≤
      (gtsPosLevyMeasure p).real (Ioi z) := by
  have hQPos := isSubordinatorLevyMeasure_gtsPosLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.1))
  have hfin_Ici : gtsPosLevyMeasure p (Ici 1) < ∞ :=
    (measure_mono (show Ici (1 : ℝ) ⊆ {x | 1 ≤ ‖x‖} from fun x (hx : (1 : ℝ) ≤ x) ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
      (hQPos.1.1.measure_norm_ge_lt_top zero_lt_one)
  have hsub : Ioo z (z + 1) ⊆ Ioi z := fun _ hy ↦ hy.1
  have hIoi_sub : Ioi z ⊆ Ici 1 := fun _ hy ↦ hz.trans hy.le
  have hfin_Ioi : gtsPosLevyMeasure p (Ioi z) ≠ ∞ :=
    ((measure_mono hIoi_sub).trans_lt hfin_Ici).ne
  have hfin_Ioo : gtsPosLevyMeasure p (Ioo z (z + 1)) ≠ ∞ :=
    ((measure_mono (hsub.trans hIoi_sub)).trans_lt hfin_Ici).ne
  let c : ℝ := p.αPos * Real.exp (-p.lamPos * (z + 1)) / (z + 1) ^ (1 + p.βPos)
  have hz0 : 0 < z + 1 := by linarith
  have hc_nn : 0 ≤ c := by
    have hα : 0 < p.αPos := hp.2.2.2.2.1
    positivity
  have hmeas_le : ENNReal.ofReal c ≤ gtsPosLevyMeasure p (Ioo z (z + 1)) := by
    have hvol : volume (Ioo z (z + 1)) = 1 := by
      rw [Real.volume_Ioo]
      norm_num
    rw [← mul_one (ENNReal.ofReal c), ← hvol, gtsPosLevyMeasure_def,
      withDensity_apply _ measurableSet_Ioo, ← setLIntegral_const]
    have hm_dens : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (if 0 < x then p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos)
          else 0)) :=
      (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
    refine setLIntegral_mono_ae hm_dens.aemeasurable ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := by linarith [hz, hy.1]
    rw [ite_eq_left hy0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-p.lamPos * (z + 1)) ≤ Real.exp (-p.lamPos * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.2.le (by linarith [hp.2.2.2.2.2.2.1]))
    have hrpow : y ^ (1 + p.βPos) ≤ (z + 1) ^ (1 + p.βPos) :=
      Real.rpow_le_rpow hy0.le hy.2.le (by linarith [hp.1])
    exact div_le_div₀ (mul_nonneg hp.2.2.2.2.1.le (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left hexp hp.2.2.2.2.1.le) (Real.rpow_pos_of_pos hy0 _) hrpow
  have hc_real : c ≤ (gtsPosLevyMeasure p).real (Ioo z (z + 1)) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_Ioo).mp hmeas_le
  have hmono_real : (gtsPosLevyMeasure p).real (Ioo z (z + 1)) ≤
      (gtsPosLevyMeasure p).real (Ioi z) :=
    measureReal_mono hsub hfin_Ioi
  have hid : p.αPos * Real.exp (-p.lamPos) * (z + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * z) =
      c := by
    dsimp [c]
    rw [Real.rpow_neg hz0.le, show -p.lamPos * (z + 1) = -p.lamPos + (-p.lamPos * z) by ring,
      Real.exp_add]
    ring
  rw [hid]
  exact hc_real.trans hmono_real

/-- **Polynomial-times-exponential lower bound on the upper tail**: when `p.IsInterior`, there
exist `c > 0` and `M : ℝ` such that
`c * (x + 1) ^ (-(1 + p.βPos)) * exp (-p.lamPos * x) ≤ 1 - cdf (gtsMeasure p 1) x` for all
`x ≥ M`. -/
theorem gtsMeasure_upperTail_lower_bound {p : GTSParameters} (hp : p.IsInterior) :
    ∃ c > 0, ∃ M : ℝ, ∀ x ≥ M,
      c * (x + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * x) ≤ 1 - cdf (gtsMeasure p 1) x := by
  have hQPos := isSubordinatorLevyMeasure_gtsPosLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.1))
  have hQNeg := isSubordinatorLevyMeasure_gtsNegLevyMeasure hp.isFiniteVar
    (Or.inr (Or.inl hp.2.2.2.2.2.2.2))
  let QPosSmall := (gtsPosLevyMeasure p).restrict (Ioo 0 1)
  let QPosBig := (gtsPosLevyMeasure p).restrict (Ici 1)
  have hQPosS := isSubordinatorLevyMeasure_restrict hQPos (Ioo 0 1)
  have hQPosB := isSubordinatorLevyMeasure_restrict hQPos (Ici 1)
  have hfinPosB := isFiniteMeasure_restrict_Ici_of_isLevyMeasure hQPos.1.1 zero_lt_one
  let PPosS := ((volume.restrict (Ioi (0 : ℝ))).prod QPosSmall).poissonLaw
  let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsNegLevyMeasure p)).poissonLaw
  let μRest : Measure ℝ := (PPosS.prod PNeg).map fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
    p.μ + prmSubordinator QPosSmall 1 q.1 - prmSubordinator (gtsNegLevyMeasure p) 1 q.2
  have hmRest : Measurable fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      p.μ + prmSubordinator QPosSmall 1 q.1 - prmSubordinator (gtsNegLevyMeasure p) 1 q.2 :=
    (measurable_const.add ((measurable_prmSubordinator_uncond _ 1).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond _ 1).comp measurable_snd)
  have : IsProbabilityMeasure μRest :=
    (Measure.isProbabilityMeasure_map_iff hmRest.aemeasurable).mpr inferInstance
  have hQPosBig_pos : QPosBig Set.univ ≠ 0 := by
    intro h0
    have h2 : QPosBig (Ioo 1 2) = 0 := measure_mono_null (subset_univ _) h0
    have hmem : (3 / 2 : ℝ) ∈ (QPosBig.restrict (Ioi 1)).support := by
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left Ioi_subset_Ici_self]
      exact mem_support_gtsPos_of_gt hp (by norm_num)
    have hpos := (Measure.mem_support_iff_forall (3 / 2 : ℝ)).mp hmem (Ioo 1 2)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
    rw [Measure.restrict_apply measurableSet_Ioo] at hpos
    exact hpos.ne' (measure_mono_null inter_subset_left h2)
  have : IsProbabilityMeasure (ProbabilityTheory.cond QPosBig Set.univ) :=
    cond_isProbabilityMeasure hQPosBig_pos
  let rPosBig : ℝ≥0 := (QPosBig Set.univ).toNNReal
  let μPosBig := compoundPoissonMeasure rPosBig (ProbabilityTheory.cond QPosBig Set.univ)
  have hconv_eq : gtsMeasure p 1 = μRest ∗ μPosBig := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_gtsMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.le
      hp.2.2.2.2.2.1.le hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 zero_le_one ξ,
      Complex.ofReal_one, one_mul, charFun_conv]
    have hcf_rest : charFun μRest ξ = Complex.exp (Complex.I * p.μ * ξ -
        subordinatorCharExponent QPosSmall ξ -
        subordinatorCharExponent (gtsNegLevyMeasure p) (-ξ)) := by
      rw [charFun_apply_real, integral_map hmRest.aemeasurable (by fun_prop)]
      have hsp : (fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
            Complex.exp ((ξ : ℂ) * (p.μ + prmSubordinator QPosSmall 1 q.1 -
              prmSubordinator (gtsNegLevyMeasure p) 1 q.2 : ℝ) * Complex.I)) =
          fun q ↦ Complex.exp (Complex.I * p.μ * ξ) *
            (Complex.exp ((ξ : ℂ) * (prmSubordinator QPosSmall 1 q.1 : ℝ) * Complex.I) *
              Complex.exp (((-ξ : ℝ) : ℂ) * (prmSubordinator (gtsNegLevyMeasure p) 1 q.2 : ℝ) *
                Complex.I)) := by
        ext q; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsp, integral_const_mul,
        MeasureTheory.integral_prod_mul
          (fun ω ↦ Complex.exp ((ξ : ℂ) * (prmSubordinator QPosSmall 1 ω : ℝ) * Complex.I))
          (fun ω ↦ Complex.exp (((-ξ : ℝ) : ℂ) *
            (prmSubordinator (gtsNegLevyMeasure p) 1 ω : ℝ) * Complex.I)),
        integral_cexp_prmSubordinator hQPosS ξ, integral_cexp_prmSubordinator hQNeg (-ξ),
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hcf_big : charFun μPosBig ξ = Complex.exp (-subordinatorCharExponent QPosBig ξ) := by
      rw [charFun_compoundPoisson_cond_eq, neg_subordinatorCharExponent_eq_integral hQPosB ξ]
    rw [hcf_rest, hcf_big, ← Complex.exp_add]; congr 1
    have hIoi : (gtsPosLevyMeasure p).restrict (Ioi 0) = gtsPosLevyMeasure p :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by convert hQPos.1.2 using 2; ext x; simp))
    have hsplitQ : gtsPosLevyMeasure p = QPosSmall + QPosBig := by
      rw [← hIoi, ← Ioo_union_Ici_eq_Ioi zero_lt_one,
        Measure.restrict_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo (0 : ℝ) 1)
          (h2 : _ ∈ Ici (1 : ℝ)) ↦ not_lt_of_ge h2 h1.2) measurableSet_Ici]
    have hpos_add : subordinatorCharExponent (gtsPosLevyMeasure p) ξ =
        subordinatorCharExponent QPosSmall ξ + subordinatorCharExponent QPosBig ξ := by
      have h := subordinatorCharExponent_add hQPosS hQPosB ξ; rwa [← hsplitQ] at h
    rw [gtsCharExp_def, ← neg_subordinatorCharExponent_oneSided hp.2.2.2.2.1.le hp.1 hp.2.1
      hp.2.2.2.2.2.2.1 ξ, ← gtsPosLevyMeasure_def, hpos_add,
      show (p.lamNeg : ℂ) + Complex.I * ξ = (p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) by
        push_cast; ring,
      ← neg_subordinatorCharExponent_oneSided hp.2.2.2.2.2.1.le hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2.2.2.2 (-ξ), ← gtsNegLevyMeasure_def]
    ring
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μRest).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have ha_mass : (1 / 2 : ℝ) ≤ μRest.real (Ioi a) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; linarith
  let K : ℝ := max (1 - a) 1
  have hK1 : 1 ≤ K := le_max_right (1 - a) 1
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  let c0 : ℝ := Real.exp (-(QPosBig Set.univ).toReal) * p.αPos * Real.exp (-p.lamPos) *
    Real.exp (p.lamPos * a) * K ^ (-(1 + p.βPos))
  have hc0 : 0 < c0 := by
    have hα : 0 < p.αPos := hp.2.2.2.2.1
    positivity
  refine ⟨(1 / 2) * c0, by positivity, max (a + 1) 0, fun x hx ↦ ?_⟩
  have hxa : 1 ≤ x - a := by linarith [le_max_left (a + 1) 0]
  have hx0 : 0 ≤ x := (le_max_right (a + 1) 0).trans hx
  have hQBig_eq : QPosBig.real (Ioi (x - a)) = (gtsPosLevyMeasure p).real (Ioi (x - a)) := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_Ioi,
      inter_eq_self_of_subset_left (show Ioi (x - a) ⊆ Ici 1 from
        fun y (hy : x - a < y) ↦ hxa.trans hy.le)]
  have hstep1 := one_sub_cdf_conv_ge_of_Ioi μRest μPosBig a x
  have hstep2 := one_jump_compoundPoisson_cond_le QPosBig hQPosBig_pos (x - a)
  have hstep3 := gtsPosLevyMeasure_real_Ioi_ge hp hxa
  have hrpow : K ^ (-(1 + p.βPos)) * (x + 1) ^ (-(1 + p.βPos)) ≤
      ((x - a) + 1) ^ (-(1 + p.βPos)) := by
    have hzx : (x - a) + 1 ≤ K * (x + 1) := by
      have h1a : 1 - a ≤ K := le_max_left (1 - a) 1
      nlinarith
    rw [← Real.mul_rpow hK0.le (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hzx (by linarith [hp.1])
  have hexp_split : Real.exp (-p.lamPos * (x - a)) =
      Real.exp (p.lamPos * a) * Real.exp (-p.lamPos * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc0_le : c0 * (x + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * x) ≤
      1 - cdf μPosBig (x - a) := by
    have hconst_nn : 0 ≤ Real.exp (-(QPosBig Set.univ).toReal) * p.αPos * Real.exp (-p.lamPos) := by
      have hα : 0 < p.αPos := hp.2.2.2.2.1
      positivity
    calc c0 * (x + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * x)
        = (Real.exp (-(QPosBig Set.univ).toReal) * p.αPos * Real.exp (-p.lamPos)) *
            (K ^ (-(1 + p.βPos)) * (x + 1) ^ (-(1 + p.βPos))) *
            (Real.exp (p.lamPos * a) * Real.exp (-p.lamPos * x)) := by
          dsimp [c0]; ring
      _ ≤ (Real.exp (-(QPosBig Set.univ).toReal) * p.αPos * Real.exp (-p.lamPos)) *
            ((x - a) + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * (x - a)) := by
          rw [hexp_split]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow hconst_nn)
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = Real.exp (-(QPosBig Set.univ).toReal) *
            (p.αPos * Real.exp (-p.lamPos) * ((x - a) + 1) ^ (-(1 + p.βPos)) *
              Real.exp (-p.lamPos * (x - a))) := by ring
      _ ≤ Real.exp (-(QPosBig Set.univ).toReal) * QPosBig.real (Ioi (x - a)) := by
          rw [hQBig_eq]
          exact mul_le_mul_of_nonneg_left hstep3 (Real.exp_nonneg _)
      _ ≤ 1 - cdf μPosBig (x - a) := hstep2
  have h1c_nn : 0 ≤ 1 - cdf μPosBig (x - a) := sub_nonneg.mpr (cdf_le_one μPosBig _)
  rw [hconv_eq]
  calc ((1 / 2) * c0) * (x + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * x)
      = (1 / 2) * (c0 * (x + 1) ^ (-(1 + p.βPos)) * Real.exp (-p.lamPos * x)) := by ring
    _ ≤ μRest.real (Ioi a) * (1 - cdf μPosBig (x - a)) :=
        mul_le_mul ha_mass hc0_le (by positivity) (by positivity)
    _ ≤ 1 - cdf (μRest ∗ μPosBig) x := hstep1

/-- **Reflection identity for GTS marginals**: negating a `gtsMeasure p t` sample swaps positive and
negative parameters and negates the drift:
`(gtsMeasure p t).map Neg.neg = gtsMeasure p.swapNeg t`. -/
theorem gtsMeasure_map_neg (p : GTSParameters) (t : ℝ) :
    (gtsMeasure p t).map Neg.neg = gtsMeasure p.swapNeg t := by
  let QPos := gtsPosLevyMeasure p
  let QNeg := gtsNegLevyMeasure p
  let PPos := ((volume.restrict (Ioi (0 : ℝ))).prod QPos).poissonLaw
  let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod QNeg).poissonLaw
  have hm1 : Measurable fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      p.μ * t + prmSubordinator QPos t q.1 - prmSubordinator QNeg t q.2 :=
    (measurable_const.add ((measurable_prmSubordinator_uncond QPos t).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond QNeg t).comp measurable_snd)
  have hswap_eq : gtsMeasure p.swapNeg t =
      (PNeg.prod PPos).map fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        (-p.μ) * t + prmSubordinator QNeg t q.1 - prmSubordinator QPos t q.2 := rfl
  rw [gtsMeasure_def, hswap_eq]
  change ((PPos.prod PNeg).map _).map Neg.neg = (PNeg.prod PPos).map _
  rw [Measure.map_map measurable_neg hm1, ← Measure.prod_swap (μ := PNeg) (ν := PPos),
    Measure.map_map (measurable_neg.comp hm1) measurable_swap]
  congr 1
  ext ⟨ω₁, ω₂⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  ring

/-- **Negation invariance of symmetric GTS laws**: when `p.μ = 0`, `p.βPos = p.βNeg`,
`p.αPos = p.αNeg`, and `p.lamPos = p.lamNeg`, `(gtsMeasure p t).map Neg.neg = gtsMeasure p t`. -/
theorem gtsMeasure_map_neg_eq_self {p : GTSParameters} (hμ : p.μ = 0) (hβ : p.βPos = p.βNeg)
    (hα : p.αPos = p.αNeg) (hlam : p.lamPos = p.lamNeg) (t : ℝ) :
    (gtsMeasure p t).map Neg.neg = gtsMeasure p t := by
  rw [gtsMeasure_map_neg]
  congr 1
  ext <;> simp [GTSParameters.swapNeg_def, hμ, hβ, hα, hlam]

/-- **Two-sided exponential moment existence**: when `p.IsInterior` and
`-p.lamNeg < θ < p.lamPos`, `y ↦ exp (θ * y)` is integrable under `gtsMeasure p 1`. -/
theorem integrable_exp_mul_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) {θ : ℝ}
    (hθNeg : -p.lamNeg < θ) (hθPos : θ < p.lamPos) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure p 1) := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hswap := (integrable_exp_mul_gtsMeasure_nonneg hp.swapNeg (neg_pos.mpr hlt)
      (by simpa [GTSParameters.swapNeg_def] using neg_lt.mp hθNeg)).1
    rw [← gtsMeasure_map_neg, integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
      at hswap
    exact hswap.congr (ae_of_all _ fun y ↦ by simp [Function.comp_apply, mul_comm])
  · exact (integrable_const (1 : ℝ)).congr (ae_of_all _ fun y ↦ by simp)
  · exact (integrable_exp_mul_gtsMeasure_nonneg hp hgt hθPos).1

/-- **Finite first moment**: every interior GTS law `gtsMeasure p 1` has an integrable identity
observable `id`. -/
theorem integrable_id_gtsMeasure {p : GTSParameters} (hp : p.IsInterior) :
    Integrable id (gtsMeasure p 1) := by
  let θ : ℝ := min p.lamPos p.lamNeg / 2
  have hθ0 : 0 < θ := half_pos (lt_min hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2)
  have hθPos : θ < p.lamPos :=
    (half_lt_self (lt_min hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2)).trans_le (min_le_left _ _)
  have hθNeg : θ < p.lamNeg :=
    (half_lt_self (lt_min hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2)).trans_le (min_le_right _ _)
  have hintPos := integrable_exp_mul_gtsMeasure hp (θ := θ)
    (by linarith [hθ0, hp.2.2.2.2.2.2.2]) hθPos
  have hintNeg := integrable_exp_mul_gtsMeasure hp (θ := -θ)
    (by linarith [hθNeg]) (by linarith [hθ0, hp.2.2.2.2.2.2.1])
  have hintSum : Integrable (fun y : ℝ ↦ Real.exp (θ * y) + Real.exp (-θ * y))
      (gtsMeasure p 1) := hintPos.add hintNeg
  refine (hintSum.const_mul θ⁻¹).mono' measurable_id.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [id_eq, Real.norm_eq_abs]
  have hbound : θ * |y| ≤ Real.exp (θ * y) + Real.exp (-θ * y) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.add_one_le_exp (θ * y), Real.exp_pos (-θ * y)]
    · rw [abs_of_nonpos hy]
      linarith [Real.add_one_le_exp (-θ * y), Real.exp_pos (θ * y)]
  calc |y| = θ⁻¹ * (θ * |y|) := by field_simp [hθ0.ne']
    _ ≤ θ⁻¹ * (Real.exp (θ * y) + Real.exp (-θ * y)) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hθ0).le

/-- **Exponential upper bound on the lower tail**: when `p.IsInterior` and `0 < θ < p.lamNeg`,
`cdf (gtsMeasure p 1) (-x) ≤ C * exp (-θ * x)` for all `x : ℝ`. -/
theorem gtsMeasure_lowerTail_upper_bound {p : GTSParameters} (hp : p.IsInterior) {θ : ℝ}
    (hθ0 : 0 < θ) (hθlam : θ < p.lamNeg) :
    ∃ C > 0, ∀ x : ℝ, cdf (gtsMeasure p 1) (-x) ≤ C * Real.exp (-θ * x) := by
  obtain ⟨C, hC, hbd⟩ := gtsMeasure_upperTail_upper_bound hp.swapNeg hθ0 hθlam
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hsing : (gtsMeasure p.swapNeg 1) {-(-x)} = 0 :=
    (Measure.continuousAt_cdf_iff (gtsMeasure p.swapNeg 1) (-(-x))).1
      (continuous_cdf_gtsMeasure hp.swapNeg).continuousAt
  have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero hsing
  rw [Measure.neg_def, gtsMeasure_map_neg, GTSParameters.swapNeg_swapNeg, neg_neg] at hneg
  have hle := hbd x
  change 1 - cdf (gtsMeasure p.swapNeg 1) x ≤ C * Real.exp (-θ * x) at hle
  linarith

/-- **Polynomial-times-exponential lower bound on the lower tail**: when `p.IsInterior`, there
exist `c > 0` and `M : ℝ` such that
`c * (x + 1) ^ (-(1 + p.βNeg)) * exp (-p.lamNeg * x) ≤ cdf (gtsMeasure p 1) (-x)` for all
`x ≥ M`. -/
theorem gtsMeasure_lowerTail_lower_bound {p : GTSParameters} (hp : p.IsInterior) :
    ∃ c > 0, ∃ M : ℝ, ∀ x ≥ M,
      c * (x + 1) ^ (-(1 + p.βNeg)) * Real.exp (-p.lamNeg * x) ≤ cdf (gtsMeasure p 1) (-x) := by
  obtain ⟨c, hc, M, hbd⟩ := gtsMeasure_upperTail_lower_bound hp.swapNeg
  refine ⟨c, hc, M, fun x hx ↦ ?_⟩
  have hsing : (gtsMeasure p.swapNeg 1) {-(-x)} = 0 :=
    (Measure.continuousAt_cdf_iff (gtsMeasure p.swapNeg 1) (-(-x))).1
      (continuous_cdf_gtsMeasure hp.swapNeg).continuousAt
  have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero hsing
  rw [Measure.neg_def, gtsMeasure_map_neg, GTSParameters.swapNeg_swapNeg, neg_neg] at hneg
  have hle := hbd x hx
  change c * (x + 1) ^ (-(1 + p.βNeg)) * Real.exp (-p.lamNeg * x) ≤
    1 - cdf (gtsMeasure p.swapNeg 1) x at hle
  linarith

end TailBoundsAndReflection

/-! ### 3. Concrete benchmark witnesses -/

section Witnesses

/-- Concrete interior GTS benchmark witness: `(0, 1/2, 1/2, 1, 1, 1, 1)` lies in
`GTSParameters.IsInterior`. -/
theorem witness_gts_interior :
    (⟨0, 1 / 2, 1 / 2, 1, 1, 1, 1⟩ : GTSParameters).IsInterior := by
  rw [GTSParameters.isInterior_iff]
  norm_num

/-- Boundary sharpness witness: `(0, 1, 1/2, 1, 1, 1, 1)` at `β₊ = 1` fails finite variation. -/
theorem witness_gts_infiniteVariation :
    ¬ IsFiniteVariationLevyMeasure
      (gtsLevyMeasure (⟨0, 1, 1 / 2, 1, 1, 1, 1⟩ : GTSParameters)) :=
  not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le le_rfl one_pos one_pos

/-- Zero-activity witness: `(0, 1/2, 1/2, 0, 0, 1, 1)` has zero Lévy measure mass. -/
theorem witness_gts_zeroActivity :
    gtsLevyMeasure (⟨0, 1 / 2, 1 / 2, 0, 0, 1, 1⟩ : GTSParameters) Set.univ = 0 :=
  gtsLevyMeasure_univ_eq_zero_of_alpha_zero ⟨rfl, rfl⟩

end Witnesses

end ProbabilityTheory
