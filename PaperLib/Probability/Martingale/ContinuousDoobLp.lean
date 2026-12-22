module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Continuous-Time Doob `L^p` Maximal Inequality (`1 < p`)

This module provides `sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` specializations of the
continuous-time Doob `L^p` maximal inequalities from
`TauCeti.Probability.Martingale.MaximalInequality.Lp` (`memLp_toReal_iSup_eNorm`,
`integral_toReal_iSup_eNorm_rpow_le`, and `eLpNorm_iSup_eNorm_le`).

## Main declarations

* `MeasureTheory.Martingale.memLp_sSup_abs_Icc_ofReal`: for `1 < p`, a finite measure `P`, and a
  sample-path continuous `P`-martingale `M` with `M T ∈ L^p(P)`, the running maximum
  `ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` lies in `L^p(P)`.
* `MeasureTheory.Martingale.eLpNorm_sSup_abs_Icc_le_ofReal`: `L^p` seminorm bound
  `eLpNorm M*_T (ENNReal.ofReal p) P ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) _ P`.
* `MeasureTheory.Martingale.integral_rpow_sSup_abs_Icc_le`: `p`-th moment bound
  `∫ ω, (M*_T ω) ^ p ∂P ≤ (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P`.

## References

* Michael B. Giles, *Strong convergence of path sensitivities*, arXiv:2411.15930 (2024) (source
  licensed under CC BY 4.0).
-/

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma iSup_eNorm_Iic_eq_ofReal_sSup_abs {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∀ᵐ ω ∂P,
      (⨆ t ≤ T, ‖M t ω‖ₑ) = ENNReal.ofReal (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) := by
  filter_upwards [hc] with ω hω
  have hbdd : BddAbove ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image hω.abs).bddAbove
  have hne : ((fun t ↦ |M t ω|) '' Set.Icc 0 T).Nonempty :=
    ⟨|M 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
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

private lemma toReal_iSup_eNorm_Iic_eq_sSup_abs {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∀ᵐ ω ∂P,
      (⨆ t ≤ T, ‖M t ω‖ₑ).toReal = sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) := by
  filter_upwards [iSup_eNorm_Iic_eq_ofReal_sSup_abs hc, hc] with ω hω hcont
  have hnn : 0 ≤ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    (abs_nonneg (M 0 ω)).trans
      (le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [hω, ENNReal.toReal_ofReal hnn]

public section

variable [IsFiniteMeasure P]

/-- Running maximum `sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` of an a.s. continuous `L^p(P)`
martingale (`1 < p`) belongs to `L^p(P)`. -/
theorem memLp_sSup_abs_Icc_ofReal (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P := by
  have hp_gt : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t :=
    hc.mono fun _ hω t _ ↦ hω.continuousWithinAt
  exact (hM.memLp_toReal_iSup_eNorm hcont hp_gt ENNReal.ofReal_ne_top hMT).ae_eq
    (toReal_iSup_eNorm_Iic_eq_sSup_abs hc)

/-- **Continuous-time Doob `L^p` maximal inequality (`1 < p`)** on `[0, T]`. -/
theorem integral_rpow_sSup_abs_Icc_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P := by
  have hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t :=
    hc.mono fun _ hω t _ ↦ hω.continuousWithinAt
  have heq : (fun ω ↦ (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ p) =ᵐ[P]
      fun ω ↦ (⨆ t ≤ T, ‖M t ω‖ₑ).toReal ^ p :=
    (toReal_iSup_eNorm_Iic_eq_sSup_abs hc).mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae heq]
  simpa only [Real.norm_eq_abs] using hM.integral_toReal_iSup_eNorm_rpow_le hcont hp hMT

/-- **Continuous-time Doob `L^p` maximal inequality (`eLpNorm` form, `1 < p`)** on `[0, T]`. -/
theorem eLpNorm_sSup_abs_Icc_le_ofReal (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) {p : ℝ} (hp : 1 < p)
    (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_gt : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Ioi t) t :=
    hc.mono fun _ hω t _ ↦ hω.continuousWithinAt
  have hmem := hM.memLp_sSup_abs_Icc_ofReal hc T hp hMT
  have heq : (fun ω ↦ ‖sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)‖ₑ) =ᵐ[P]
      fun ω ↦ ⨆ t ≤ T, ‖M t ω‖ₑ := by
    filter_upwards [iSup_eNorm_Iic_eq_ofReal_sSup_abs hc, hc] with ω hω hcontω
    have hnn : 0 ≤ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
      (abs_nonneg (M 0 ω)).trans
        (le_csSup (isCompact_Icc.image hcontω.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [Real.eNorm_eq_ofReal hnn, hω]
  rw [← eLpNorm_eNorm _ hmem.aestronglyMeasurable, eLpNorm_congr_ae heq]
  have hconst : ENNReal.ofReal p / (ENNReal.ofReal p - 1) = ENNReal.ofReal (p / (p - 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_div_of_pos hp1]
  rw [← hconst]
  exact hM.eLpNorm_iSup_eNorm_le hcont hp_gt ENNReal.ofReal_ne_top

end

end MeasureTheory.Martingale
