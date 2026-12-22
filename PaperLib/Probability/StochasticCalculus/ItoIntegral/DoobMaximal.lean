module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.Probability.Martingale.ContinuousStopping

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Continuous-Time Doob `L²` Maximal Inequality and Witnesses

This module establishes the continuous-time Doob `L²` maximal inequality in `sSup` form on
`Set.Icc 0 T`, the pushforward identity for `timeMeasure`, maximal bounds for the Brownian Itô
integral, and domain-authentic `[Nontrivial]` witnesses (and re-exports
`MeasureTheory.Martingale.stoppedProcess_of_continuous` from
`TauCeti.Probability.Martingale.ContinuousStopping`):
1. Continuous-time Doob `L²` maximal inequality (`MeasureTheory.Martingale.memLp_sSup_abs_Icc`,
   `MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le`), derived from
   `TauCeti.Probability.Martingale.MaximalInequality.Lp`.
2. Lebesgue pushforward of `timeMeasure` (`TauCeti.Probability.map_coe_timeMeasure`) and Doob `L²`
   maximal bounds for `IsFilteredPreBrownianReal.itoIntegral`.
3. Positive and negative witnesses on nontrivial probability spaces
   (`ProbabilityTheory.exists_isBrownianItoIntegral_sq_eq_one_third`,
   `ProbabilityTheory.exists_not_isBrownianItoIntegral`,
   `ProbabilityTheory.exists_isStronglyPredictable_not_brownianIntegrable`).

## Main declarations

* `MeasureTheory.Martingale.memLp_sSup_abs_Icc`,
  `MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le`
* `TauCeti.Probability.map_coe_timeMeasure`
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_sSup_abs_itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_sSup_abs_itoIntegral_le`
* `ProbabilityTheory.exists_isBrownianItoIntegral_sq_eq_one_third`,
  `ProbabilityTheory.exists_not_isBrownianItoIntegral`,
  `ProbabilityTheory.exists_isStronglyPredictable_not_brownianIntegrable`

## References

* Xi Wang, Victor Solo, *Geometry-preserving Numerical Scheme for Riemannian Stochastic
  Differential Equations*, arXiv:2504.12631 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Continuous-time Doob `L²` maximal inequality -/

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

omit [IsFiniteMeasure P] in
private lemma toReal_iSup_eNorm_Iic_eq_sSup_abs {T : ℝ≥0}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∀ᵐ ω ∂P,
      (⨆ t ≤ T, ‖M t ω‖ₑ).toReal = sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) := by
  filter_upwards [hc] with ω hω
  have hbdd : BddAbove ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image hω.abs).bddAbove
  have hne : ((fun t ↦ |M t ω|) '' Set.Icc 0 T).Nonempty :=
    ⟨|M 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have heq : (⨆ t ≤ T, ‖M t ω‖ₑ) = ENNReal.ofReal (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩)
    · obtain ⟨t₀, ht₀, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le⟩ hω.abs.continuousOn
      have hS_le : sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) ≤ |M t₀ ω| :=
        csSup_le hne fun _ ⟨t, ht, h⟩ ↦ h ▸ hmax ht
      refine (ENNReal.ofReal_le_ofReal hS_le).trans ?_
      rw [← Real.eNorm_eq_ofReal_abs]
      exact le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖M t ω‖ₑ) t₀ ht₀.2
  have hnn : 0 ≤ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    (abs_nonneg (M 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [heq, ENNReal.toReal_ofReal hnn]

/-- Running maximum `sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` of an a.s. continuous `L²(P)`
martingale belongs to `L²(P)`. -/
theorem memLp_sSup_abs_Icc (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) 2 P :=
  (hM.memLp_toReal_iSup_eNorm (hc.mono fun _ hω _ _ ↦ hω.continuousWithinAt)
    (by norm_num) ENNReal.ofNat_ne_top hMT).ae_eq (toReal_iSup_eNorm_Iic_eq_sSup_abs hc)

/-- **Continuous-time Doob `L²` maximal inequality** on `[0, T]`. -/
theorem integral_sq_sSup_abs_Icc_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
  have heq : (fun ω ↦ (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ 2) =ᵐ[P]
      fun ω ↦ (⨆ t ≤ T, ‖M t ω‖ₑ).toReal ^ (2 : ℝ) :=
    (toReal_iSup_eNorm_Iic_eq_sSup_abs hc).mono fun ω hω ↦ by
      dsimp only; rw [← hω, Real.rpow_two]
  rw [integral_congr_ae heq]
  have hdoob := hM.integral_toReal_iSup_eNorm_rpow_le
    (hc.mono fun _ hω _ _ ↦ hω.continuousWithinAt) (p := 2) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hMT)
  simpa only [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_two,
    Real.norm_eq_abs, sq_abs] using hdoob

end MeasureTheory.Martingale

namespace TauCeti.Probability

/-- Pushing `timeMeasure T` forward along `(↑) : ℝ≥0 → ℝ` yields Lebesgue measure restricted to
`(0, T]`. -/
theorem map_coe_timeMeasure (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T) = volume.restrict (Set.Ioc 0 (T : ℝ)) := by
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [timeMeasure_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
    Set.inter_eq_right.mpr hsub]

end TauCeti.Probability

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section DoobMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}

/-- The running maximum of `|hW.itoIntegral H|` over `[0, T]` belongs to `L²(P)`. -/
theorem memLp_sSup_abs_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.martingale_itoIntegral hc hH).memLp_sSup_abs_Icc
    (hW.ae_continuous_itoIntegral hc hH) T (hW.memLp_itoIntegral hc hH T)

/-- **Doob `L²` maximal inequality for the Brownian Itô integral.** -/
theorem integral_sq_sSup_abs_itoIntegral_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      4 * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← hW.integral_sq_itoIntegral hc hH T]
  exact (hW.martingale_itoIntegral hc hH).integral_sq_sSup_abs_Icc_le
    (hW.ae_continuous_itoIntegral hc hH) T (hW.memLp_itoIntegral hc hH T)

end DoobMaximal

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic positive and negative witnesses -/

namespace ProbabilityTheory

private lemma exists_wiener_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧ W 0 = 0 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    continuous_gluedWienerProcess, funext gluedWienerProcess_zero⟩

/-- **Positive witness**: on a nontrivial Wiener probability space, `H t _ = t` is
`BrownianIntegrable` and its Itô integral `I` satisfies `∫ ω, (I 1 ω) ^ 2 ∂P = 1 / 3`. -/
theorem exists_isBrownianItoIntegral_sq_eq_one_third :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W H I : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      BrownianIntegrable ℱ P H ∧ IsBrownianItoIntegral ℱ W P H I ∧
      ∫ ω, (I 1 ω) ^ 2 ∂P = 1 / 3 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, -⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ (t : ℝ)
  have hH : BrownianIntegrable ℱ P H :=
    brownianIntegrable_fst NNReal.continuous_coe.measurable
      (fun T ↦ NNReal.continuous_coe.memLp_timeMeasure 2 T)
  refine ⟨Ω, mΩ, P, hP, ℱ, W, H, hW.itoIntegral H, hnt, hW, hcW, hH,
    hW.isBrownianItoIntegral_itoIntegral hc hH, ?_⟩
  have hint_t : ∫ t : ℝ≥0, (t : ℝ) ^ 2 ∂timeMeasure 1 = ∫ x in Set.Ioc 0 (1 : ℝ), x ^ 2 := by
    rw [← NNReal.coe_one, ← map_coe_timeMeasure 1,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  rw [hW.integral_sq_itoIntegral hc hH 1,
    show (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) = fun p ↦ ((p.1 : ℝ) ^ 2) * (1 : ℝ) by ext p; simp [H],
    integral_prod_mul (f := fun t : ℝ≥0 ↦ (t : ℝ) ^ 2) (g := fun _ : Ω ↦ (1 : ℝ)),
    integral_const, probReal_univ, smul_eq_mul, mul_one, hint_t,
    ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_pow]

/-- **Negative witness**: `0` fails `IsBrownianItoIntegral ℱ W P 1 0`. -/
theorem exists_not_isBrownianItoIntegral :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W H I : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      BrownianIntegrable ℱ P H ∧ ¬ IsBrownianItoIntegral ℱ W P H I := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hW0⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨Ω, mΩ, P, hP, ℱ, W, 1, 0, hnt, hW, hcW, h1, fun h0 ↦ ?_⟩
  have hae1 := ((hW.indist_of_isBrownianItoIntegral hc h1 h0).trans
    (hW.itoIntegral_one_indist hc)).ae_eq_eval 1
  have hc0 : (fun ω ↦ (W 1 ω - 0) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae1] with ω hω; simp [← hω]
  have hvar0 : ∫ ω, (W 1 ω - 0) ^ 2 ∂P = 0 := by rw [integral_congr_ae hc0]; simp
  have hvar1 : ∫ ω, (W 1 ω - W 0 ω) ^ 2 ∂P = 1 := by
    simpa using hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
  rw [hW0] at hvar1; simp only [Pi.zero_apply] at hvar1; linarith

/-- **Negative witness for `BrownianIntegrable`**: `H t _ = (t : ℝ)⁻¹` is `IsStronglyPredictable`
on `(ℝ, gaussianReal 0 1)` but fails `BrownianIntegrable`. -/
theorem exists_isStronglyPredictable_not_brownianIntegrable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsStronglyPredictable ℱ H ∧ ¬ BrownianIntegrable ℱ P H := by
  let mℝ : MeasurableSpace ℝ := inferInstance
  let P : @Measure ℝ mℝ := gaussianReal 0 1
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℝ, mℝ, P, inferInstance, ℱ, fun t _ ↦ (t : ℝ)⁻¹, inferInstance,
    (NNReal.continuous_coe.measurable.inv.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    fun hbi ↦ ?_⟩
  have hsec := (integrable_prod_iff (by fun_prop : AEStronglyMeasurable
    (fun p : ℝ≥0 × ℝ ↦ ((p.1 : ℝ)⁻¹) ^ 2) ((timeMeasure 1).prod P))).mp
    (hbi.memLp_timeMeasure 1).integrable_sq
  have hsec2 := hsec.2
  rw [show (fun t : ℝ≥0 ↦ ∫ _ : ℝ, ‖((t : ℝ)⁻¹) ^ 2‖ ∂P) =
    (fun x : ℝ ↦ x⁻¹ ^ 2) ∘ ((↑) : ℝ≥0 → ℝ) by
    ext t; rw [Function.comp_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.norm_of_nonneg (sq_nonneg _)]] at hsec2
  have hint_real : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Ioc 0 1) volume := by
    rwa [IntegrableOn, ← NNReal.coe_one, ← map_coe_timeMeasure 1,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 1) volume :=
    (hint_real.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x _ ↦ by
        dsimp only; rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          zpow_neg, zpow_two, ← sq, inv_pow])
      measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow]

end ProbabilityTheory

end
end
