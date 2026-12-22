module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reverse Hölder Inequality for Muckenhoupt $A_p(\mathbb{R})$ Weights

This module proves the classical Reverse Hölder inequality for Muckenhoupt $A_p(\mathbb{R})$ weights
($1 < p < \infty$) with explicit exponent `reverseHolderExponent p K` and absolute constant `4`,
via the dyadic Calderón–Zygmund decomposition and $A_\infty$ subset decay.

## Main declarations

* `MeasureTheory.reverseHolderDecayFactor`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_le_of_volume_le_half_Ioo`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_le_of_volume_le_half_Ico`: interval transfer and
  $A_\infty$ subset decay on `ℝ`.
* `MeasureTheory.dyadicSubinterval`, `MeasureTheory.IsMaximalDyadic`,
  `MeasureTheory.calderonZygmundSet`,
  `MeasureTheory.pairwiseDisjoint_dyadicSubinterval_of_isMaximalDyadic`,
  `MeasureTheory.setLAverage_dyadicSubinterval_le_two_mul`,
  `MeasureTheory.ae_le_of_not_mem_calderonZygmundSet`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_calderonZygmundSet_four_mul_le`: dyadic
  Calderón–Zygmund decomposition and level-step decay.
* `MeasureTheory.reverseHolderExponent`,
  `MeasureTheory.IsMuckenhouptWeight.setLIntegral_rpow_one_add_Ico_le`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_setLAverage_Ico_le_four_mul`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_setLAverage_Ioo_le_four_mul`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_setLAverage_Icc_le_four_mul`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_setLAverage_ball_le_four_mul`,
  `MeasureTheory.IsMuckenhouptWeight.exists_reverseHolder_Ioo`,
  `MeasureTheory.IsMuckenhouptWeight.exists_reverseHolder_ball`: Reverse Hölder inequalities on `ℝ`.
* `MeasureTheory.exists_reverseHolder_realPowerWeight_neg_half`,
  `MeasureTheory.setLIntegral_Ioo_neg_one_one_realPowerWeight_neg_one_rpow_eq_top`,
  `MeasureTheory.not_reverseHolder_realPowerWeight_neg_one`,
  `MeasureTheory.isMaximalDyadic_indicator_Ico_half`,
  `MeasureTheory.not_isMaximalDyadic_const`: positive and negative witnesses.

## References

* Dariusz Kosz, Javier Martínez Perales, Victoria Paternostro, Ezequiel Rela, Luz Roncal,
  *Maximal operators on the infinite-dimensional torus*, arXiv:2109.04811 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Interval Transfer and $A_\infty$ Subset Decay on `ℝ` -/

section IntervalTransfer

private lemma Ioo_eq_ball_midpoint (a b : ℝ) : Ioo a b = ball ((a + b) / 2) ((b - a) / 2) := by
  rw [Real.ball_eq_Ioo]; congr 1 <;> ring

private lemma withDensity_Ico_eq_Ioo (w : ℝ → ℝ≥0∞) (a b : ℝ) :
    (volume.withDensity w) (Ico a b) = (volume.withDensity w) (Ioo a b) := by
  rw [withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ico]

/-- Every Muckenhoupt $A_p(\mathrm{d}x)$ weight on `ℝ` (`1 < p`) has characteristic at least `1`. -/
theorem IsMuckenhouptWeight.one_le_muckenhouptConst_real {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) :
    1 ≤ muckenhouptConst (volume : Measure ℝ) p w :=
  one_le_muckenhouptConst hp hw.1 (x₀ := (0 : ℝ)) zero_lt_one
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top) (ae_restrict_of_ae hw.2.1)

/-- Nonempty open intervals `Ioo a b` (`a < b`) have positive weighted mass for `w ∈ A_p`. -/
theorem IsMuckenhouptWeight.withDensity_Ioo_pos {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) {a b : ℝ} (hab : a < b) :
    0 < (volume.withDensity w) (Ioo a b) := by
  rw [Ioo_eq_ball_midpoint]; exact hw.withDensity_ball_pos
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith))

/-- Nonempty open intervals `Ioo a b` (`a < b`) have finite weighted mass (`1 < p`). -/
theorem IsMuckenhouptWeight.withDensity_Ioo_lt_top {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {a b : ℝ} (hab : a < b) :
    (volume.withDensity w) (Ioo a b) < ∞ := by
  rw [Ioo_eq_ball_midpoint]; exact hw.withDensity_ball_lt_top hp (by linarith)
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top)

/-- Nonempty half-open intervals `Ico a b` (`a < b`) have positive weighted mass for `w ∈ A_p`. -/
theorem IsMuckenhouptWeight.withDensity_Ico_pos {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) {a b : ℝ} (hab : a < b) :
    0 < (volume.withDensity w) (Ico a b) :=
  (withDensity_Ico_eq_Ioo w a b).symm ▸ hw.withDensity_Ioo_pos hab

/-- Nonempty half-open intervals `Ico a b` (`a < b`) have finite weighted mass (`1 < p`). -/
theorem IsMuckenhouptWeight.withDensity_Ico_lt_top {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {a b : ℝ} (hab : a < b) :
    (volume.withDensity w) (Ico a b) < ∞ :=
  (withDensity_Ico_eq_Ioo w a b).symm ▸ hw.withDensity_Ioo_lt_top hp hab

/-- Subset concentration for `w ∈ A_p(volume)` (`1 < p`) on open intervals `Ioo a b` (`a < b`). -/
theorem IsMuckenhouptWeight.rpow_div_measure_mul_withDensity_Ioo_le {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {a b : ℝ} (hab : a < b)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSI : S ⊆ Ioo a b) :
    (volume S / volume (Ioo a b)) ^ p * (volume.withDensity w) (Ioo a b) ≤
      muckenhouptConst volume p w * (volume.withDensity w) S := by
  rw [Ioo_eq_ball_midpoint] at hSI ⊢
  exact hw.rpow_div_measure_mul_withDensity_ball_le hp (by linarith)
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) hSm hSI

/-- Subset concentration for `w ∈ A_p(volume)` (`1 < p`) on half-open intervals `Ico a b`. -/
theorem IsMuckenhouptWeight.rpow_div_measure_mul_withDensity_Ico_le {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {a b : ℝ} (hab : a < b)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSI : S ⊆ Ico a b) :
    (volume S / volume (Ico a b)) ^ p * (volume.withDensity w) (Ico a b) ≤
      muckenhouptConst volume p w * (volume.withDensity w) S := by
  have hS_ae : S ∩ Ioo a b =ᵐ[volume] S := by
    have h1 : S ∩ Ioo a b =ᵐ[volume] S ∩ Ico a b := EventuallyEqSet.inter .rfl Ioo_ae_eq_Ico
    rwa [inter_eq_left.mpr hSI] at h1
  have hμw_S : (volume.withDensity w) (S ∩ Ioo a b) = (volume.withDensity w) S := by
    rw [withDensity_apply _ (hSm.inter measurableSet_Ioo), withDensity_apply _ hSm,
      Measure.restrict_congr_set hS_ae]
  simpa only [measure_congr hS_ae, measure_congr Ioo_ae_eq_Ico, ← withDensity_Ico_eq_Ioo, hμw_S]
    using hw.rpow_div_measure_mul_withDensity_Ioo_le hp hab (hSm.inter measurableSet_Ioo)
      inter_subset_right

/-- One-step $A_\infty$ decay factor `1 - (2 ^ p * K)⁻¹` for exponent `p` and $A_p$ bound `K`. -/
noncomputable def reverseHolderDecayFactor (p : ℝ) (K : ℝ≥0) : ℝ := 1 - (2 ^ p * (K : ℝ))⁻¹

theorem reverseHolderDecayFactor_def (p : ℝ) (K : ℝ≥0) :
    reverseHolderDecayFactor p K = 1 - (2 ^ p * (K : ℝ))⁻¹ := rfl

/-- Nonnegativity of `reverseHolderDecayFactor p K` for `0 ≤ p` and `1 ≤ K`. -/
theorem reverseHolderDecayFactor_nonneg {p : ℝ} (hp : 0 ≤ p) {K : ℝ≥0} (hK : 1 ≤ K) :
    0 ≤ reverseHolderDecayFactor p K := by
  rw [reverseHolderDecayFactor_def, sub_nonneg]
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp
  exact inv_le_one_of_one_le₀ (by nlinarith [show (1 : ℝ) ≤ K by exact_mod_cast hK])

/-- Strict upper bound `reverseHolderDecayFactor p K < 1` whenever `0 < K`. -/
theorem reverseHolderDecayFactor_lt_one (p : ℝ) {K : ℝ≥0} (hK : 0 < K) :
    reverseHolderDecayFactor p K < 1 := by
  rw [reverseHolderDecayFactor_def]
  linarith [inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos p) (NNReal.coe_pos.mpr hK))]

private lemma withDensity_le_of_volume_le_half_aux {p : ℝ} (hp : 1 < p) {K : ℝ≥0} (hK1 : 1 ≤ K)
    {w : ℝ → ℝ≥0∞} {I E : Set ℝ} (hIm : MeasurableSet I) (hEm : MeasurableSet E) (hEI : E ⊆ I)
    (hI_pos : 0 < volume I) (hI_top : volume I ≠ ∞) (hμw_top : (volume.withDensity w) I ≠ ∞)
    (hE_half : volume E ≤ volume I / 2)
    (hconc : (volume (I \ E) / volume I) ^ p * (volume.withDensity w) I ≤
      (K : ℝ≥0∞) * (volume.withDensity w) (I \ E)) :
    (volume.withDensity w) E ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K) * (volume.withDensity w) I := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hhalf_le : volume I / 2 ≤ volume (I \ E) :=
    (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hI_top (measure_mono hEI))).mp <|
      (add_le_add_left hE_half _).trans_eq ((ENNReal.add_halves _).trans
        (by rw [← measure_union disjoint_sdiff_self_right (hIm.diff hEm), union_sdiff_cancel hEI]))
  have hratio : ((2 : ℝ≥0∞) ^ p)⁻¹ ≤ (volume (I \ E) / volume I) ^ p :=
    (ENNReal.inv_rpow 2 p).symm.trans_le <| ENNReal.rpow_le_rpow ((le_of_eq (by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
        ENNReal.inv_mul_cancel hI_pos.ne' hI_top, mul_one])).trans
      (ENNReal.div_le_div_right hhalf_le _)) hp_pos.le
  let c : ℝ := (2 ^ p * (K : ℝ))⁻¹
  have hc_pos : 0 < c :=
    inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos p) (NNReal.coe_pos.mpr hK_pos))
  have hc_eq : ENNReal.ofReal c = ((2 : ℝ≥0∞) ^ p * (K : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos p)
      (NNReal.coe_pos.mpr hK_pos)), ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
      ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_coe_nnreal]; norm_num
  have hcompl_ge : ENNReal.ofReal c * (volume.withDensity w) I ≤
      (volume.withDensity w) (I \ E) := by
    rw [hc_eq, ENNReal.mul_inv (.inl (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne')
      (.inl (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top)),
      mul_comm ((2 : ℝ≥0∞) ^ p)⁻¹, mul_assoc]
    exact (mul_le_mul_right ((mul_le_mul_left hratio _).trans hconc) _).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hK_pos.ne')
        ENNReal.coe_ne_top, one_mul])
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hμw_top)).mp
    ((add_le_add_right hcompl_ge _).trans_eq ?_)
  rw [← measure_union disjoint_sdiff_self_right (hIm.diff hEm), union_sdiff_cancel hEI, ← add_mul,
    ← ENNReal.ofReal_add (reverseHolderDecayFactor_nonneg hp_pos.le hK1) hc_pos.le,
    reverseHolderDecayFactor_def, sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- $A_\infty$ subset decay on open intervals `Ioo a b` for measurable `E ⊆ Ioo a b` of at most
half the Lebesgue measure. -/
theorem IsMuckenhouptWeight.withDensity_le_of_volume_le_half_Ioo {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEI : E ⊆ Ioo a b)
    (hE_half : volume E ≤ volume (Ioo a b) / 2) :
    (volume.withDensity w) E ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K) * (volume.withDensity w) (Ioo a b) :=
  withDensity_le_of_volume_le_half_aux hp
    (ENNReal.coe_le_coe.mp ((hw.one_le_muckenhouptConst_real hp).trans hK)) measurableSet_Ioo
    hEm hEI (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (hw.withDensity_Ioo_lt_top hp hab).ne
    hE_half ((hw.rpow_div_measure_mul_withDensity_Ioo_le hp hab (measurableSet_Ioo.diff hEm)
      sdiff_subset).trans (mul_le_mul_left hK _))

/-- $A_\infty$ subset decay on half-open intervals `Ico a b` for measurable `E ⊆ Ico a b` of at most
half the Lebesgue measure. -/
theorem IsMuckenhouptWeight.withDensity_le_of_volume_le_half_Ico {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEI : E ⊆ Ico a b)
    (hE_half : volume E ≤ volume (Ico a b) / 2) :
    (volume.withDensity w) E ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K) * (volume.withDensity w) (Ico a b) :=
  withDensity_le_of_volume_le_half_aux hp
    (ENNReal.coe_le_coe.mp ((hw.one_le_muckenhouptConst_real hp).trans hK)) measurableSet_Ico
    hEm hEI (by rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (hw.withDensity_Ico_lt_top hp hab).ne
    hE_half ((hw.rpow_div_measure_mul_withDensity_Ico_le hp hab (measurableSet_Ico.diff hEm)
      sdiff_subset).trans (mul_le_mul_left hK _))

end IntervalTransfer

/-! ### 2. Dyadic Calderón–Zygmund Decomposition on Bounded Intervals -/

section DyadicCalderonZygmund

/-- The `j`-th dyadic subinterval of `Ico a b` at generation `n`. -/
noncomputable def dyadicSubinterval (a b : ℝ) (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Ico (a + (j : ℝ) * (b - a) / 2 ^ n) (a + ((j : ℝ) + 1) * (b - a) / 2 ^ n)

theorem dyadicSubinterval_def (a b : ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicSubinterval a b n j =
      Ico (a + (j : ℝ) * (b - a) / 2 ^ n) (a + ((j : ℝ) + 1) * (b - a) / 2 ^ n) := rfl

@[simp] theorem dyadicSubinterval_zero (a b : ℝ) (j : Fin (2 ^ 0)) :
    dyadicSubinterval a b 0 j = Ico a b := by simp [dyadicSubinterval_def]

/-- Every dyadic subinterval `dyadicSubinterval a b n j` is measurable. -/
theorem measurableSet_dyadicSubinterval (a b : ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    MeasurableSet (dyadicSubinterval a b n j) := measurableSet_Ico

/-- Lebesgue measure of `dyadicSubinterval a b n j` equals `ENNReal.ofReal ((b - a) / 2 ^ n)`. -/
theorem volume_dyadicSubinterval (a b : ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    volume (dyadicSubinterval a b n j) = ENNReal.ofReal ((b - a) / 2 ^ n) := by
  rw [dyadicSubinterval_def, Real.volume_Ico]; congr 1; ring

/-- Every dyadic subinterval of `Ico a b` (`a ≤ b`) is contained in `Ico a b`. -/
theorem dyadicSubinterval_subset_Ico {a b : ℝ} (hab : a ≤ b) (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicSubinterval a b n j ⊆ Ico a b := by
  rw [dyadicSubinterval_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine Ico_subset_Ico
    (by linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg j.val) hba) h2n.le]) ?_
  have hj_le : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast j.isLt
  linarith [(div_le_iff₀ h2n).mpr (by nlinarith : ((j : ℝ) + 1) * (b - a) ≤ (b - a) * 2 ^ n)]

private def dyadicAncestor {n m : ℕ} (hmn : m ≤ n) (j : Fin (2 ^ n)) : Fin (2 ^ m) :=
  ⟨j.val / 2 ^ (n - m),
    Nat.div_lt_of_lt_mul <| by rw [← pow_add, Nat.sub_add_cancel hmn]; exact j.isLt⟩

private lemma dyadicSubinterval_subset_ancestor {a b : ℝ} (hab : a ≤ b) {n m : ℕ} (hmn : m ≤ n)
    (j : Fin (2 ^ n)) :
    dyadicSubinterval a b n j ⊆ dyadicSubinterval a b m (dyadicAncestor hmn j) := by
  rw [dyadicSubinterval_def, dyadicSubinterval_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hlo : ((dyadicAncestor hmn j : ℕ) : ℝ) / 2 ^ m ≤ (j : ℝ) / 2 ^ n := by
    have : (2 : ℝ) ^ (n - m) * ((j.val / 2 ^ (n - m) : ℕ) : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.mul_div_le j.val (2 ^ (n - m))
    dsimp [dyadicAncestor]; rw [div_le_div_iff₀ h2m h2n, hpow]; nlinarith
  have hhi : ((j : ℝ) + 1) / 2 ^ n ≤ (((dyadicAncestor hmn j : ℕ) : ℝ) + 1) / 2 ^ m := by
    have : (j.val : ℝ) + 1 ≤ (2 : ℝ) ^ (n - m) * (((j.val / 2 ^ (n - m) : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ j.val (by positivity : 0 < 2 ^ (n - m))
    dsimp [dyadicAncestor]; rw [div_le_div_iff₀ h2n h2m, hpow]; nlinarith
  refine Ico_subset_Ico ?_ ?_ <;> [have h := mul_le_mul_of_nonneg_right hlo hba;
    have h := mul_le_mul_of_nonneg_right hhi hba] <;>
    (rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at h; linarith)

private lemma disjoint_dyadicSubinterval_same_gen {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {j₁ j₂ : Fin (2 ^ n)} (hne : j₁ ≠ j₂) :
    Disjoint (dyadicSubinterval a b n j₁) (dyadicSubinterval a b n j₂) := by
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)).symm
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [dyadicSubinterval_def, mem_Ico] at hx₁ hx₂
  have hk : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab))
    (by positivity : (0 : ℝ) ≤ 2 ^ n)]

private lemma dyadicSubinterval_subset_or_disjoint_of_le {a b : ℝ} (hab : a ≤ b) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) (j₁ : Fin (2 ^ n₁)) (j₂ : Fin (2 ^ n₂)) :
    dyadicSubinterval a b n₂ j₂ ⊆ dyadicSubinterval a b n₁ j₁ ∨
      Disjoint (dyadicSubinterval a b n₁ j₁) (dyadicSubinterval a b n₂ j₂) := by
  by_cases heq : dyadicAncestor hle j₂ = j₁
  · exact Or.inl (heq ▸ dyadicSubinterval_subset_ancestor hab hle j₂)
  · exact Or.inr ((disjoint_dyadicSubinterval_same_gen hab heq).mono_left
      (dyadicSubinterval_subset_ancestor hab hle j₂)).symm

/-- Dyadic dichotomy: any two dyadic subintervals of `Ico a b` (`a ≤ b`) are nested or disjoint. -/
theorem dyadicSubinterval_dichotomy {a b : ℝ} (hab : a ≤ b) {n₁ n₂ : ℕ}
    (j₁ : Fin (2 ^ n₁)) (j₂ : Fin (2 ^ n₂)) :
    dyadicSubinterval a b n₁ j₁ ⊆ dyadicSubinterval a b n₂ j₂ ∨
      dyadicSubinterval a b n₂ j₂ ⊆ dyadicSubinterval a b n₁ j₁ ∨
      Disjoint (dyadicSubinterval a b n₁ j₁) (dyadicSubinterval a b n₂ j₂) := by
  rcases le_total n₁ n₂ with hle | hle
  · exact Or.inr (dyadicSubinterval_subset_or_disjoint_of_le hab hle j₁ j₂)
  · exact (dyadicSubinterval_subset_or_disjoint_of_le hab hle j₂ j₁).imp id fun h ↦ Or.inr h.symm

private lemma exists_mem_dyadicSubinterval {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Ico a b)
    (n : ℕ) : ∃ j : Fin (2 ^ n), x ∈ dyadicSubinterval a b n j := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  let t : ℝ := (x - a) / (b - a) * 2 ^ n
  have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba.le) h2n.le
  have ht_lt : t < 2 ^ n := by nlinarith [(div_lt_one hba).mpr (by linarith [hx.2] : x - a < b - a)]
  let k : ℕ := Nat.floor t
  refine ⟨⟨k, by exact_mod_cast (show (k : ℝ) ≤ t from Nat.floor_le ht0).trans_lt ht_lt⟩, ?_⟩
  rw [dyadicSubinterval_def, mem_Ico]; dsimp only
  have hlo : (k : ℝ) * (b - a) ≤ (x - a) * 2 ^ n := by
    have h := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ t from Nat.floor_le ht0) hba.le
    dsimp only [t] at h; rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hba.ne'] at h
  have hhi : (x - a) * 2 ^ n < ((k : ℝ) + 1) * (b - a) := by
    have h := mul_lt_mul_of_pos_right (show t < (k : ℝ) + 1 from Nat.lt_floor_add_one t) hba
    dsimp only [t] at h; rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hba.ne'] at h
  exact ⟨by linarith [(div_le_iff₀ h2n).mpr hlo], by linarith [(lt_div_iff₀ h2n).mpr hhi]⟩

/-- A dyadic subinterval index `q` of `Ico a b` is maximal for `w` at level `t` if `t < ⨍⁻_{Q_q} w`
and every strictly larger ancestor dyadic subinterval has average at most `t`. -/
def IsMaximalDyadic (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) (q : Σ n : ℕ, Fin (2 ^ n)) : Prop :=
  t < ⨍⁻ x in dyadicSubinterval a b q.1 q.2, w x ∂volume ∧
    ∀ m < q.1, ∀ j : Fin (2 ^ m), dyadicSubinterval a b q.1 q.2 ⊆ dyadicSubinterval a b m j →
      ⨍⁻ x in dyadicSubinterval a b m j, w x ∂volume ≤ t

theorem isMaximalDyadic_def (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) (q : Σ n : ℕ, Fin (2 ^ n)) :
    IsMaximalDyadic a b w t q = (t < ⨍⁻ x in dyadicSubinterval a b q.1 q.2, w x ∂volume ∧
      ∀ m < q.1, ∀ j : Fin (2 ^ m), dyadicSubinterval a b q.1 q.2 ⊆ dyadicSubinterval a b m j →
        ⨍⁻ x in dyadicSubinterval a b m j, w x ∂volume ≤ t) := rfl

@[simp, grind =]
theorem isMaximalDyadic_iff {a b : ℝ} {w : ℝ → ℝ≥0∞} {t : ℝ≥0∞} {q : Σ n : ℕ, Fin (2 ^ n)} :
    IsMaximalDyadic a b w t q ↔ t < ⨍⁻ x in dyadicSubinterval a b q.1 q.2, w x ∂volume ∧
      ∀ m < q.1, ∀ j : Fin (2 ^ m), dyadicSubinterval a b q.1 q.2 ⊆ dyadicSubinterval a b m j →
        ⨍⁻ x in dyadicSubinterval a b m j, w x ∂volume ≤ t := Iff.rfl

/-- The Calderón–Zygmund union of all maximal dyadic subintervals of `Ico a b` at level `t`. -/
noncomputable def calderonZygmundSet (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) : Set ℝ :=
  ⋃ q : {q : Σ n : ℕ, Fin
      (2 ^ n) // IsMaximalDyadic a b w t q}, dyadicSubinterval a b q.val.1 q.val.2

theorem calderonZygmundSet_def (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calderonZygmundSet a b w t = ⋃ q : {q : Σ n : ℕ, Fin (2 ^ n) // IsMaximalDyadic a b w t q},
      dyadicSubinterval a b q.val.1 q.val.2 := rfl

/-- The Calderón–Zygmund set `calderonZygmundSet a b w t` is measurable. -/
theorem measurableSet_calderonZygmundSet (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    MeasurableSet (calderonZygmundSet a b w t) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_dyadicSubinterval _ _ _ _

/-- For `a ≤ b`, `calderonZygmundSet a b w t` is contained in `Ico a b`. -/
theorem calderonZygmundSet_subset_Ico {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calderonZygmundSet a b w t ⊆ Ico a b :=
  iUnion_subset fun q ↦ dyadicSubinterval_subset_Ico hab q.val.1 q.val.2

/-- Pairwise disjointness of maximal dyadic subintervals at level `t` (`a ≤ b`). -/
theorem pairwiseDisjoint_dyadicSubinterval_of_isMaximalDyadic {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    Pairwise (Disjoint on fun q : {q : Σ n : ℕ, Fin (2 ^ n) // IsMaximalDyadic a b w t q} ↦
      dyadicSubinterval a b q.val.1 q.val.2) := by
  rintro ⟨⟨n₁, j₁⟩, h₁⟩ ⟨⟨n₂, j₂⟩, h₂⟩ hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (dyadicSubinterval_subset_or_disjoint_of_le hab hlt.le j₁ j₂).resolve_left fun hsub ↦
      not_le.mpr h₁.1 (h₂.2 n₁ hlt j₁ hsub)
  · exact disjoint_dyadicSubinterval_same_gen hab fun heq ↦
      hne (Subtype.ext (Sigma.ext rfl (heq_of_eq heq)))
  · exact (dyadicSubinterval_subset_or_disjoint_of_le hab hgt.le j₂ j₁).resolve_left (fun hsub ↦
      not_le.mpr h₂.1 (h₁.2 n₂ hgt j₂ hsub)) |>.symm

private lemma dyadicSubinterval_nonempty {a b : ℝ} (hab : a < b) (q : Σ n : ℕ, Fin (2 ^ n)) :
    a + (q.2 : ℝ) * (b - a) / 2 ^ q.1 < a + ((q.2 : ℝ) + 1) * (b - a) / 2 ^ q.1 := by
  linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < 2 ^ q.1),
    show a + ((q.2 : ℝ) + 1) * (b - a) / 2 ^ q.1 =
      a + (q.2 : ℝ) * (b - a) / 2 ^ q.1 + (b - a) / 2 ^ q.1 by ring]

private lemma exists_maximal_ancestor {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞} {t : ℝ≥0∞}
    {q : Σ n : ℕ, Fin (2 ^ n)} (hq : t < ⨍⁻ x in dyadicSubinterval a b q.1 q.2, w x ∂volume) :
    ∃ r : Σ n : ℕ, Fin (2 ^ n), IsMaximalDyadic a b w t r ∧
      dyadicSubinterval a b q.1 q.2 ⊆ dyadicSubinterval a b r.1 r.2 := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ hmn : m ≤ q.1,
    t < ⨍⁻ x in dyadicSubinterval a b m (dyadicAncestor hmn q.2), w x ∂volume
  have hP : ∃ m, P m := ⟨q.1, le_rfl, by
    rwa [show dyadicAncestor (le_refl q.1) q.2 = q.2 by ext; simp [dyadicAncestor]]⟩
  obtain ⟨hm₀_le, hm₀_gt⟩ := Nat.find_spec hP
  refine ⟨⟨Nat.find hP, dyadicAncestor hm₀_le q.2⟩, ⟨hm₀_gt, fun m hm j hsub ↦ ?_⟩,
    dyadicSubinterval_subset_ancestor hab.le hm₀_le q.2⟩
  have hm_le : m ≤ q.1 := hm.le.trans hm₀_le
  have hj_eq : j = dyadicAncestor hm_le q.2 := by
    by_contra hne
    have hx := left_mem_Ico.mpr (dyadicSubinterval_nonempty hab q)
    exact disjoint_left.mp (disjoint_dyadicSubinterval_same_gen hab.le hne)
      (hsub (dyadicSubinterval_subset_ancestor hab.le hm₀_le q.2 hx))
      (dyadicSubinterval_subset_ancestor hab.le hm_le q.2 hx)
  rw [hj_eq]; exact not_lt.mp fun hgt ↦ Nat.find_min hP hm ⟨hm_le, hgt⟩

private lemma mem_calderonZygmundSet_iff {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞} {t : ℝ≥0∞}
    {x : ℝ} : x ∈ calderonZygmundSet a b w t ↔ ∃ q : Σ n : ℕ, Fin (2 ^ n),
      t < ⨍⁻ y in dyadicSubinterval a b q.1 q.2, w y ∂volume ∧
        x ∈ dyadicSubinterval a b q.1 q.2 := by
  rw [calderonZygmundSet_def, mem_iUnion]
  refine ⟨fun ⟨⟨q, hq⟩, hx⟩ ↦ ⟨q, hq.1, hx⟩, fun ⟨q, hq, hx⟩ ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := exists_maximal_ancestor hab hq; exact ⟨⟨r, hr⟩, hsub hx⟩

/-- Antitonicity of `calderonZygmundSet a b w` in the threshold `t` (`a < b`). -/
theorem calderonZygmundSet_anti {a b : ℝ} (hab : a < b) (w : ℝ → ℝ≥0∞) :
    Antitone (calderonZygmundSet a b w) := fun _ _ hle _ hx ↦ by
  rw [mem_calderonZygmundSet_iff hab] at hx ⊢
  obtain ⟨q, hq, hxq⟩ := hx; exact ⟨q, hle.trans_lt hq, hxq⟩

/-- On every maximal dyadic subinterval `q` at level `t ≥ ⨍⁻_{Ico a b} w`, `⨍⁻_{Q_q} w ≤ 2 * t`. -/
theorem setLAverage_dyadicSubinterval_le_two_mul {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0∞} (ht : ⨍⁻ x in Ico a b, w x ∂volume ≤ t) {q : Σ n : ℕ, Fin (2 ^ n)}
    (hq : IsMaximalDyadic a b w t q) :
    ⨍⁻ x in dyadicSubinterval a b q.1 q.2, w x ∂volume ≤ 2 * t := by
  rcases q with ⟨_ | m, j⟩
  · have hgt := hq.1; rw [dyadicSubinterval_zero] at hgt; exact absurd ht (not_le.mpr hgt)
  · let p : Fin (2 ^ m) := dyadicAncestor (Nat.le_succ m) j
    have hsub := dyadicSubinterval_subset_ancestor hab.le (Nat.le_succ m) j
    have hvol_parent : volume (dyadicSubinterval a b m p) =
        2 * volume (dyadicSubinterval a b (m + 1) j) := by
      rw [volume_dyadicSubinterval, volume_dyadicSubinterval,
        show (b - a) / (2 : ℝ) ^ m = 2 * ((b - a) / (2 : ℝ) ^ (m + 1)) by rw [pow_succ]; ring,
        ENNReal.ofReal_mul zero_le_two]; norm_num
    have hvol_pos : volume (dyadicSubinterval a b (m + 1) j) ≠ 0 := by
      rw [volume_dyadicSubinterval]
      exact (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hab) (by positivity))).ne'
    rw [setLAverage_eq]
    refine (ENNReal.div_le_div_right (lintegral_mono_set hsub) _).trans ?_
    rw [← measure_mul_setLAverage _ (by rw [volume_dyadicSubinterval]; exact ENNReal.ofReal_ne_top),
      hvol_parent, ENNReal.div_eq_inv_mul,
      show (volume (dyadicSubinterval a b (m + 1) j))⁻¹ *
          (2 * volume (dyadicSubinterval a b (m + 1) j) *
            ⨍⁻ x in dyadicSubinterval a b m p, w x ∂volume) =
        2 * (((volume (dyadicSubinterval a b (m + 1) j))⁻¹ *
          volume (dyadicSubinterval a b (m + 1) j)) *
          ⨍⁻ x in dyadicSubinterval a b m p, w x ∂volume) by ring,
      ENNReal.inv_mul_cancel hvol_pos
        (by rw [volume_dyadicSubinterval]; exact ENNReal.ofReal_ne_top), one_mul]
    exact mul_le_mul_right (hq.2 m (Nat.lt_succ_self m) p hsub) 2

/-- Lebesgue differentiation on `Ico a b \ calderonZygmundSet a b w t`: `w x ≤ t` a.e. -/
theorem ae_le_of_not_mem_calderonZygmundSet {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) (hw_int : ∫⁻ x in Ico a b, w x ∂volume ≠ ∞) (t : ℝ≥0∞) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ico a b \ calderonZygmundSet a b w t → w x ≤ t := by
  let f : ℝ → ℝ≥0∞ := (Ico a b).indicator w
  have hdiff :=
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_lintegral_div
      (hw_meas.indicator measurableSet_Ico) (by rwa [lintegral_indicator measurableSet_Ico])
  filter_upwards [hdiff] with x hx_tendsto hx_mem
  choose j hj using fun n : ℕ ↦ exists_mem_dyadicSubinterval hab hx_mem.1 n
  let c : ℕ → ℝ := fun n ↦ a + ((j n : ℝ) + 1 / 2) * (b - a) / 2 ^ n
  let r : ℕ → ℝ := fun n ↦ (b - a) / 2 ^ (n + 1)
  have hcb_eq : ∀ n, closedBall (c n) (r n) =
      Icc (a + (j n : ℝ) * (b - a) / 2 ^ n) (a + ((j n : ℝ) + 1) * (b - a) / 2 ^ n) := fun n ↦ by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> dsimp [c, r] <;> rw [pow_succ] <;> ring
  have hr_tendsto : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).const_mul ((b - a) / 2) :
        Tendsto (fun n : ℕ ↦ ((b - a) / 2) * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0)).congr fun n ↦ by
        dsimp [r]; rw [pow_succ, inv_pow]; ring,
      Eventually.of_forall fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)⟩
  have hseq : Tendsto (fun n ↦ (∫⁻ y in closedBall (c n) (r n), f y ∂volume) /
      volume (closedBall (c n) (r n))) atTop (𝓝 (w x)) := by
    rw [← indicator_of_mem hx_mem.1 w]
    exact hx_tendsto.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (volume : Measure ℝ)
      c r hr_tendsto (Eventually.of_forall fun n ↦ by
        rw [one_mul, hcb_eq n]; exact Ico_subset_Icc_self (hj n)))
  refine le_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
  have hae_set : dyadicSubinterval a b n (j n) =ᵐ[volume] closedBall (c n) (r n) := by
    rw [hcb_eq n, dyadicSubinterval_def]; exact Ico_ae_eq_Icc
  rw [show (∫⁻ y in closedBall (c n) (r n), f y ∂volume) / volume (closedBall (c n) (r n)) =
      ⨍⁻ y in dyadicSubinterval a b n (j n), w y ∂volume by
    rw [setLAverage_eq, ← measure_congr hae_set, ← Measure.restrict_congr_set hae_set]
    congr 1; exact setLIntegral_congr_fun (measurableSet_dyadicSubinterval a b n (j n)) fun y hy ↦
      indicator_of_mem (dyadicSubinterval_subset_Ico hab.le n (j n) hy) w]
  exact not_lt.mp fun hgt ↦ hx_mem.2 ((mem_calderonZygmundSet_iff hab).mpr ⟨⟨n, j n⟩, hgt, hj n⟩)

private def maximalDyadicPiece (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞)
    (q : Σ n : ℕ, Fin (2 ^ n)) : Set ℝ :=
  {x ∈ dyadicSubinterval a b q.1 q.2 | IsMaximalDyadic a b w t q}

private lemma calderonZygmundSet_eq_iUnion_piece (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    calderonZygmundSet a b w t = ⋃ q : Σ n : ℕ, Fin (2 ^ n), maximalDyadicPiece a b w t q := by
  ext x; rw [calderonZygmundSet_def, mem_iUnion, mem_iUnion]
  exact ⟨fun ⟨⟨q, hq⟩, hx⟩ ↦ ⟨q, hx, hq⟩, fun ⟨q, hx, hq⟩ ↦ ⟨⟨q, hq⟩, hx⟩⟩

private lemma measurableSet_maximalDyadicPiece (a b : ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ≥0∞)
    (q : Σ n : ℕ, Fin (2 ^ n)) : MeasurableSet (maximalDyadicPiece a b w t q) := by
  by_cases hq : IsMaximalDyadic a b w t q
  · rw [show maximalDyadicPiece a b w t q = dyadicSubinterval a b q.1 q.2 from
      ext fun _ ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hq⟩⟩]
    exact measurableSet_dyadicSubinterval _ _ _ _
  · rw [show maximalDyadicPiece a b w t q = ∅ from ext fun _ ↦ ⟨fun h ↦ (hq h.2).elim, False.elim⟩]
    exact MeasurableSet.empty

private lemma pairwiseDisjoint_maximalDyadicPiece {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ≥0∞)
    (t : ℝ≥0∞) : Pairwise (Disjoint on maximalDyadicPiece a b w t) :=
  fun q₁ q₂ hne ↦ disjoint_left.mpr fun _ hx₁ hx₂ ↦
    disjoint_left.mp (pairwiseDisjoint_dyadicSubinterval_of_isMaximalDyadic hab w t
      (fun h : (⟨q₁, hx₁.2⟩ : {q // IsMaximalDyadic a b w t q}) = ⟨q₂, hx₂.2⟩ ↦
        hne (congrArg Subtype.val h))) hx₁.1 hx₂.1

private lemma inter_calderonZygmundSet_eq_iUnion_piece {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞}
    {t₁ t₂ : ℝ≥0∞} (ht : t₁ ≤ t₂) {q : Σ n : ℕ, Fin (2 ^ n)} (hq : IsMaximalDyadic a b w t₁ q) :
    dyadicSubinterval a b q.1 q.2 ∩ calderonZygmundSet a b w t₂ = ⋃ r : Σ n : ℕ, Fin (2 ^ n),
      {x ∈ maximalDyadicPiece a b w t₂ r |
        dyadicSubinterval a b r.1 r.2 ⊆ dyadicSubinterval a b q.1 q.2} := by
  ext x; rw [calderonZygmundSet_eq_iUnion_piece]; simp only [mem_inter_iff, mem_iUnion]
  refine ⟨fun ⟨hxQ, r, hxR, hr⟩ ↦ ⟨r, ⟨hxR, hr⟩, ?_⟩, fun ⟨_, ⟨hxR, hr⟩, hsub⟩ ↦
    ⟨hsub hxR, _, hxR, hr⟩⟩
  rcases le_or_gt q.1 r.1 with hle | hlt
  · exact (dyadicSubinterval_subset_or_disjoint_of_le hab.le hle q.2 r.2).resolve_right fun hd ↦
      disjoint_left.mp hd hxQ hxR
  · rcases dyadicSubinterval_subset_or_disjoint_of_le hab.le hlt.le r.2 q.2 with hs | hd
    · exact absurd (ht.trans_lt hr.1) (not_lt.mpr (hq.2 r.1 hlt r.2 hs))
    · exact (disjoint_left.mp hd hxR hxQ).elim

private lemma volume_inter_calderonZygmundSet_four_mul_le_half {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ≥0∞} {t : ℝ≥0∞} (ht_ge : ⨍⁻ x in Ico a b, w x ∂volume ≤ t) (ht_pos : 0 < t)
    (ht_top : t ≠ ∞) {q : Σ n : ℕ, Fin (2 ^ n)} (hq : IsMaximalDyadic a b w t q) :
    volume (dyadicSubinterval a b q.1 q.2 ∩ calderonZygmundSet a b w (4 * t)) ≤
      volume (dyadicSubinterval a b q.1 q.2) / 2 := by
  let Q : Set ℝ := dyadicSubinterval a b q.1 q.2
  let P : (Σ n : ℕ, Fin (2 ^ n)) → Set ℝ := fun r ↦
    {x ∈ maximalDyadicPiece a b w (4 * t) r | dyadicSubinterval a b r.1 r.2 ⊆ Q}
  have hE_union : Q ∩ calderonZygmundSet a b w (4 * t) = ⋃ r, P r :=
    inter_calderonZygmundSet_eq_iUnion_piece hab
      (le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)) hq
  have hdisj_P : Pairwise (Disjoint on P) := fun _ _ hne ↦
    (pairwiseDisjoint_maximalDyadicPiece hab.le w (4 * t) hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hmeas_P : ∀ r, MeasurableSet (P r) := fun r ↦ by
    by_cases hsub : dyadicSubinterval a b r.1 r.2 ⊆ Q
    · rw [show P r = maximalDyadicPiece a b w (4 * t) r from
        ext fun _ ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub⟩⟩]
      exact measurableSet_maximalDyadicPiece _ _ _ _ r
    · rw [show P r = ∅ from ext fun _ ↦ ⟨fun h ↦ (hsub h.2).elim, False.elim⟩]
      exact MeasurableSet.empty
  have h4t_le : (4 * t) * volume (Q ∩ calderonZygmundSet a b w (4 * t)) ≤ (2 * t) * volume Q := by
    rw [hE_union, measure_iUnion hdisj_P hmeas_P, ← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum (g := fun r ↦ ∫⁻ x in P r, w x ∂volume) fun r ↦ ?_).trans ?_
    · dsimp only
      by_cases h : IsMaximalDyadic a b w (4 * t) r ∧ dyadicSubinterval a b r.1 r.2 ⊆ Q
      · rw [show P r = dyadicSubinterval a b r.1 r.2 from
          ext fun _ ↦ ⟨fun hx ↦ hx.1.1, fun hx ↦ ⟨⟨hx, h.1⟩, h.2⟩⟩,
          ← measure_mul_setLAverage w
            (by rw [volume_dyadicSubinterval]; exact ENNReal.ofReal_ne_top), mul_comm (volume _)]
        exact mul_le_mul_left h.1.1.le _
      · simp [show P r = ∅ from ext fun _ ↦ ⟨fun hx ↦ (h ⟨hx.1.2, hx.2⟩).elim, False.elim⟩]
    · rw [← lintegral_iUnion hmeas_P hdisj_P, ← hE_union]
      refine (lintegral_mono_set inter_subset_left).trans ?_
      rw [← measure_mul_setLAverage w
        (by dsimp [Q]; rw [volume_dyadicSubinterval]; exact ENNReal.ofReal_ne_top), mul_comm]
      exact mul_le_mul_left (setLAverage_dyadicSubinterval_le_two_mul hab ht_ge hq) _
  have h2_le : volume (Q ∩ calderonZygmundSet a b w (4 * t)) * 2 ≤ volume Q := by
    rw [mul_comm]
    refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht_pos.ne')
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ht_top)).mp ?_
    exact (show (2 * t) * (2 * volume (Q ∩ calderonZygmundSet a b w (4 * t))) =
      (4 * t) * volume (Q ∩ calderonZygmundSet a b w (4 * t)) by rw [← mul_assoc]; congr 1; ring
      ).trans_le h4t_le
  exact (ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top).symm.trans_le (ENNReal.div_le_div_right h2_le 2)

/-- Level-step weighted decay for the Calderón–Zygmund decomposition on `Ico a b` (`a < b`). -/
theorem IsMuckenhouptWeight.withDensity_calderonZygmundSet_four_mul_le {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {t : ℝ≥0∞} (ht_ge : ⨍⁻ x in Ico a b, w x ∂volume ≤ t) (ht_pos : 0 < t) (ht_top : t ≠ ∞) :
    (volume.withDensity w) (calderonZygmundSet a b w (4 * t)) ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K) *
        (volume.withDensity w) (calderonZygmundSet a b w t) := by
  have hdisj := pairwiseDisjoint_maximalDyadicPiece hab.le w t
  have hmeas := measurableSet_maximalDyadicPiece a b w t
  have hU_part : calderonZygmundSet a b w (4 * t) = ⋃ q : Σ n : ℕ, Fin (2 ^ n),
      maximalDyadicPiece a b w t q ∩ calderonZygmundSet a b w (4 * t) := by
    rw [← iUnion_inter, ← calderonZygmundSet_eq_iUnion_piece, inter_eq_right.mpr
      (calderonZygmundSet_anti hab w (le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)))]
  rw [hU_part, measure_iUnion (fun _ _ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left)
    (fun q ↦ (hmeas q).inter (measurableSet_calderonZygmundSet _ _ _ _))]
  conv_rhs =>
    rw [calderonZygmundSet_eq_iUnion_piece, measure_iUnion hdisj hmeas, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q ↦ ?_
  by_cases hq : IsMaximalDyadic a b w t q
  · rw [show maximalDyadicPiece a b w t q = dyadicSubinterval a b q.1 q.2 from
      ext fun _ ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hq⟩⟩]
    exact hw.withDensity_le_of_volume_le_half_Ico hp hK (dyadicSubinterval_nonempty hab q)
      ((measurableSet_dyadicSubinterval _ _ _ _).inter (measurableSet_calderonZygmundSet _ _ _ _))
      inter_subset_left
      (volume_inter_calderonZygmundSet_four_mul_le_half hab ht_ge ht_pos ht_top hq)
  · simp [show maximalDyadicPiece a b w t q = ∅ from
      ext fun _ ↦ ⟨fun h ↦ (hq h.2).elim, False.elim⟩]

private lemma setLAverage_Ico_pos_and_ne_top {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {a b : ℝ} (hab : a < b) :
    0 < ⨍⁻ x in Ico a b, w x ∂volume ∧ ⨍⁻ x in Ico a b, w x ∂volume ≠ ∞ := by
  have hpos : 0 < volume (Ico a b) := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [setLAverage_eq, ← withDensity_apply w measurableSet_Ico]
  exact ⟨ENNReal.div_pos (hw.withDensity_Ico_pos hab).ne'
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    ENNReal.div_ne_top (hw.withDensity_Ico_lt_top hp hab).ne hpos.ne'⟩

private lemma withDensity_calderonZygmundSet_pow_four_le {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b) (k : ℕ) :
    (volume.withDensity w)
        (calderonZygmundSet a b w ((4 : ℝ≥0∞) ^ k * ⨍⁻ x in Ico a b, w x ∂volume)) ≤
      ENNReal.ofReal (reverseHolderDecayFactor p K ^ k) * (volume.withDensity w) (Ico a b) := by
  have hβ0 : 0 ≤ reverseHolderDecayFactor p K :=
    reverseHolderDecayFactor_nonneg (zero_lt_one.trans hp).le
      (ENNReal.coe_le_coe.mp ((hw.one_le_muckenhouptConst_real hp).trans hK))
  obtain ⟨hA_pos, hA_top⟩ := setLAverage_Ico_pos_and_ne_top hw hp hab
  induction k with
  | zero => simpa only [pow_zero, one_mul, ENNReal.ofReal_one] using
      measure_mono (calderonZygmundSet_subset_Ico hab.le w _)
  | succ k ih =>
    have hstep := hw.withDensity_calderonZygmundSet_four_mul_le hp hK hab
      (le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 4)))
      (ENNReal.mul_pos (pow_ne_zero k (by norm_num : (4 : ℝ≥0∞) ≠ 0)) hA_pos.ne')
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hA_top)
    rw [show (4 : ℝ≥0∞) * ((4 : ℝ≥0∞) ^ k * ⨍⁻ x in Ico a b, w x ∂volume) =
      (4 : ℝ≥0∞) ^ (k + 1) * ⨍⁻ x in Ico a b, w x ∂volume by rw [pow_succ']; ring] at hstep
    exact (hstep.trans (mul_le_mul_right ih _)).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hβ0, pow_succ'])

end DyadicCalderonZygmund

/-! ### 3. Reverse Hölder Inequality on `ℝ` -/

section ReverseHolder

/-- Explicit Reverse Hölder exponent `Real.log (1 + (2 ^ p * K)⁻¹ / 2) / Real.log 4` on `ℝ`. -/
noncomputable def reverseHolderExponent (p : ℝ) (K : ℝ≥0) : ℝ :=
  Real.log (1 + (2 ^ p * (K : ℝ))⁻¹ / 2) / Real.log 4

theorem reverseHolderExponent_def (p : ℝ) (K : ℝ≥0) :
    reverseHolderExponent p K = Real.log (1 + (2 ^ p * (K : ℝ))⁻¹ / 2) / Real.log 4 := rfl

/-- Strict positivity of `reverseHolderExponent p K` whenever `0 < K`. -/
theorem reverseHolderExponent_pos (p : ℝ) {K : ℝ≥0} (hK : 0 < K) :
    0 < reverseHolderExponent p K := by
  rw [reverseHolderExponent_def]
  have hc : 0 < (2 ^ p * (K : ℝ))⁻¹ / 2 :=
    div_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos p) (NNReal.coe_pos.mpr hK))) two_pos
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

/-- Evaluation `4 ^ reverseHolderExponent p K = 1 + (2 ^ p * K)⁻¹ / 2` for `0 < K`. -/
theorem four_rpow_reverseHolderExponent (p : ℝ) {K : ℝ≥0} (hK : 0 < K) :
    (4 : ℝ) ^ reverseHolderExponent p K = 1 + (2 ^ p * (K : ℝ))⁻¹ / 2 := by
  have hc : 0 < (2 ^ p * (K : ℝ))⁻¹ / 2 :=
    div_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos p) (NNReal.coe_pos.mpr hK))) two_pos
  rw [reverseHolderExponent_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne', Real.exp_log (by linarith)]

private lemma telescoping_partial_sum_eq (a M : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    (M - u 0) + ∑ k ∈ Finset.range N, a ^ (k + 1) * (u k - u (k + 1)) =
      M + (a - 1) * (∑ k ∈ Finset.range N, a ^ k * u k) - a ^ N * u N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ, pow_succ]; ring

private lemma telescoping_sum_le_two_mul {a β M : ℝ} (ha : 1 ≤ a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (ha_le : a ≤ 1 + (1 - β) / 2) (hM : 0 ≤ M) {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_bound : ∀ k, u k ≤ β ^ k * M) (N : ℕ) :
    (M - u 0) + ∑ k ∈ Finset.range N, a ^ (k + 1) * (u k - u (k + 1)) ≤ 2 * M := by
  have haβ_lt : a * β < 1 := by
    have := mul_le_mul_of_nonneg_right ha_le hβ0; nlinarith [sq_nonneg (1 - β)]
  have h1sub : 0 < 1 - a * β := sub_pos.mpr haβ_lt
  have hgeom : ∑ k ∈ Finset.range N, a ^ k * u k ≤ M / (1 - a * β) := by
    refine (Finset.sum_le_sum (g := fun k ↦ (a * β) ^ k * M) fun k _ ↦ ?_).trans ?_
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu_bound k) (pow_nonneg (zero_le_one.trans ha) k)
    · rw [← Finset.sum_mul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ hM
      rw [geom_sum_eq haβ_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1sub.le)
        (sub_le_self 1 (pow_nonneg (mul_nonneg (zero_le_one.trans ha) hβ0) N))
  have hcoef : (a - 1) / (1 - a * β) ≤ 1 := by
    rw [div_le_one h1sub]
    nlinarith [mul_le_mul_of_nonneg_right ha_le (by linarith : 0 ≤ 1 + β), sq_nonneg (1 - β)]
  rw [telescoping_partial_sum_eq]
  linarith [mul_nonneg (pow_nonneg (zero_le_one.trans ha) N) (hu_nonneg N),
    mul_le_mul_of_nonneg_left hgeom (sub_nonneg.mpr ha), mul_le_mul_of_nonneg_right hcoef hM,
    show (a - 1) * (M / (1 - a * β)) = ((a - 1) / (1 - a * β)) * M by ring]

/-- Quantitative integral Reverse Hölder bound on `Ico a b` (`a < b`). -/
theorem IsMuckenhouptWeight.setLIntegral_rpow_one_add_Ico_le {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    ∫⁻ x in Ico a b, w x ^ (1 + δ) ∂volume ≤
      2 * (⨍⁻ x in Ico a b, w x ∂volume) ^ δ * (volume.withDensity w) (Ico a b) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hK1 : 1 ≤ K := ENNReal.coe_le_coe.mp ((hw.one_le_muckenhouptConst_real hp).trans hK)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let ν : Measure ℝ := volume.withDensity w
  let I : Set ℝ := Ico a b
  let A : ℝ≥0∞ := ⨍⁻ x in I, w x ∂volume
  let U : ℕ → Set ℝ := fun k ↦ calderonZygmundSet a b w ((4 : ℝ≥0∞) ^ k * A)
  let β : ℝ := reverseHolderDecayFactor p K
  have hβ0 : 0 ≤ β := reverseHolderDecayFactor_nonneg hp_pos.le hK1
  have hβ1 : β < 1 := reverseHolderDecayFactor_lt_one p hK_pos
  have hνI_top : ν I ≠ ∞ := (hw.withDensity_Ico_lt_top hp hab).ne
  have hU_meas : ∀ k, MeasurableSet (U k) := fun _ ↦ measurableSet_calderonZygmundSet _ _ _ _
  have hU_sub_I : ∀ k, U k ⊆ I := fun _ ↦ calderonZygmundSet_subset_Ico hab.le _ _
  have hU_anti : Antitone U := fun _ _ hmn ↦ calderonZygmundSet_anti hab w
    (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 4) hmn) A)
  have hU_decay : ∀ k, ν (U k) ≤ ENNReal.ofReal (β ^ k) * ν I :=
    withDensity_calderonZygmundSet_pow_four_le hw hp hK hab
  have hU_top : ∀ k, ν (U k) ≠ ∞ := fun k ↦ ne_top_of_le_ne_top hνI_top (measure_mono (hU_sub_I k))
  have hinter_zero : ν (⋂ k, U k) = 0 := by
    have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (β ^ k)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (.inr hνI_top))
      fun k ↦ (measure_mono (iInter_subset U k)).trans (hU_decay k)) bot_le
  have hI_part : I = (I \ U 0) ∪ (⋃ k : ℕ, U k \ U (k + 1)) ∪ (⋂ k : ℕ, U k) := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hx0 : x ∈ U 0
      · by_cases hall : ∀ k, x ∈ U k
        · exact Or.inr (mem_iInter.mpr hall)
        · push Not at hall; classical
          cases hm : Nat.find hall with
          | zero => exact (Nat.find_spec hall (hm ▸ hx0)).elim
          | succ k => exact Or.inl (Or.inr (mem_iUnion.mpr
              ⟨k, not_not.mp fun hnk ↦ Nat.find_min hall (hm ▸ Nat.lt_succ_self k) hnk,
                hm ▸ Nat.find_spec hall⟩))
      · exact Or.inl (Or.inl ⟨hx, hx0⟩)
    · rintro ((⟨hx, _⟩ | hx) | hx)
      · exact hx
      · obtain ⟨k, hxk, _⟩ := mem_iUnion.mp hx; exact hU_sub_I k hxk
      · exact hU_sub_I 0 (mem_iInter.mp hx 0)
  have hdisj_shell : Pairwise (Disjoint on fun k : ℕ ↦ U k \ U (k + 1)) := by
    intro j k hne
    wlog hlt : j < k generalizing j k
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    exact disjoint_left.mpr fun _ hxj hxk ↦ hxj.2 (hU_anti (Nat.succ_le_of_lt hlt) hxk.1)
  have hdisj_0_shell : Disjoint (I \ U 0) (⋃ k : ℕ, U k \ U (k + 1)) :=
    disjoint_left.mpr fun _ hx0 hxs ↦ by
      obtain ⟨k, hxk, _⟩ := mem_iUnion.mp hxs; exact hx0.2 (hU_anti (Nat.zero_le k) hxk)
  have hdisj_inter : Disjoint ((I \ U 0) ∪ (⋃ k : ℕ, U k \ U (k + 1))) (⋂ k : ℕ, U k) :=
    disjoint_left.mpr fun _ hx hxi ↦ hx.elim (fun h ↦ h.2 (mem_iInter.mp hxi 0)) fun hxs ↦ by
      obtain ⟨k, _, hxnk⟩ := mem_iUnion.mp hxs; exact hxnk (mem_iInter.mp hxi (k + 1))
  have hlhs_eq : ∫⁻ x in I, w x ^ (1 + δ) ∂volume = ∫⁻ x in I, w x ^ δ ∂ν := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict _
      measurableSet_Ico (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae (ae_restrict_of_ae (hw.2.1.mono fun x ⟨hx0, hxtop⟩ ↦ ?_))
    dsimp; rw [ENNReal.rpow_add 1 δ hx0.ne' hxtop.ne, ENNReal.rpow_one]
  have hν_ae_le : ∀ k : ℕ, ∀ᵐ x ∂ν, x ∈ I \ U k → w x ≤ (4 : ℝ≥0∞) ^ k * A := fun _ ↦
    (withDensity_absolutelyContinuous volume w) <| ae_le_of_not_mem_calderonZygmundSet hab hw.1
      (by rw [← withDensity_apply w measurableSet_Ico]; exact hνI_top) _
  have hterm0 : ∫⁻ x in I \ U 0, w x ^ δ ∂ν ≤ A ^ δ * ν (I \ U 0) :=
    (lintegral_mono_ae <| by
      filter_upwards [ae_restrict_of_ae (hν_ae_le 0),
        ae_restrict_mem (measurableSet_Ico.diff (hU_meas 0))] with _ hx hxm
      simpa only [pow_zero, one_mul] using ENNReal.rpow_le_rpow (hx hxm) hδ.1.le).trans_eq
      (setLIntegral_const (I \ U 0) (A ^ δ))
  have htermk : ∀ k : ℕ, ∫⁻ x in U k \ U (k + 1), w x ^ δ ∂ν ≤
      A ^ δ * (ENNReal.ofReal ((4 ^ δ) ^ (k + 1)) * ν (U k \ U (k + 1))) := fun k ↦ by
    refine (lintegral_mono_ae (g := fun _ ↦ ((4 : ℝ≥0∞) ^ (k + 1) * A) ^ δ) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae (hν_ae_le (k + 1)),
        ae_restrict_mem ((hU_meas k).diff (hU_meas (k + 1)))] with _ hx ⟨hxk, hxnk⟩
      exact ENNReal.rpow_le_rpow (hx ⟨hU_sub_I k hxk, hxnk⟩) hδ.1.le
    · rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hδ.1.le, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_comm ((k + 1 : ℕ) : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast,
        show (4 : ℝ≥0∞) ^ δ = ENNReal.ofReal ((4 : ℝ) ^ δ) by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) δ)]; ring
  have hseries_le : ν (I \ U 0) +
      ∑' k : ℕ, ENNReal.ofReal ((4 ^ δ) ^ (k + 1)) * ν (U k \ U (k + 1)) ≤ 2 * ν I := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]; refine iSup_le fun N ↦ ?_
    let u : ℕ → ℝ := fun k ↦ (ν (U k)).toReal
    let M : ℝ := (ν I).toReal
    have ha_le : (4 : ℝ) ^ δ ≤ 1 + (1 - β) / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ.2).trans_eq <| by
        rw [four_rpow_reverseHolderExponent p hK_pos]; dsimp [β]
        rw [reverseHolderDecayFactor_def]; ring
    have hu_bound : ∀ k, u k ≤ β ^ k * M := fun k ↦ by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hβ0 k)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνI_top) (hU_decay k)
    have hdiff0 : ν (I \ U 0) = ENNReal.ofReal (M - u 0) := by
      rw [measure_sdiff (hU_sub_I 0) (hU_meas 0).nullMeasurableSet (hU_top 0),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top hνI_top),
        ENNReal.toReal_sub_of_le (measure_mono (hU_sub_I 0)) hνI_top]
    have hdiffk : ∀ k, ν (U k \ U (k + 1)) = ENNReal.ofReal (u k - u (k + 1)) := fun k ↦ by
      rw [measure_sdiff (hU_anti (Nat.le_succ k)) (hU_meas (k + 1)).nullMeasurableSet (hU_top _),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (hU_top k)),
        ENNReal.toReal_sub_of_le (measure_mono (hU_anti (Nat.le_succ k))) (hU_top k)]
    have hterm_nonneg : ∀ k, 0 ≤ ((4 : ℝ) ^ δ) ^ (k + 1) * (u k - u (k + 1)) := fun k ↦
      mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) δ) _)
        (sub_nonneg.mpr (ENNReal.toReal_mono (hU_top k) (measure_mono (hU_anti (Nat.le_succ k)))))
    rw [hdiff0, show ∑ k ∈ Finset.range N, ENNReal.ofReal ((4 ^ δ) ^ (k + 1)) *
        ν (U k \ U (k + 1)) = ENNReal.ofReal (∑ k ∈ Finset.range N,
          ((4 : ℝ) ^ δ) ^ (k + 1) * (u k - u (k + 1))) by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hterm_nonneg k]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hdiffk k, ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg (by norm_num) δ) _)],
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ENNReal.toReal_mono hνI_top
        (measure_mono (hU_sub_I 0)))) (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k),
      show 2 * ν I = ENNReal.ofReal (2 * M) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hνI_top]; norm_num]
    exact ENNReal.ofReal_le_ofReal (telescoping_sum_le_two_mul
      (Real.one_le_rpow (by norm_num) hδ.1.le) hβ0 hβ1 ha_le ENNReal.toReal_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) hu_bound N)
  rw [hlhs_eq]; conv_lhs => rw [hI_part]
  rw [lintegral_union (MeasurableSet.iInter hU_meas) hdisj_inter,
    setLIntegral_measure_zero _ _ hinter_zero, add_zero,
    lintegral_union (MeasurableSet.iUnion fun k ↦ (hU_meas k).diff (hU_meas _)) hdisj_0_shell,
    lintegral_iUnion (fun k ↦ (hU_meas k).diff (hU_meas _)) hdisj_shell]
  refine (add_le_add hterm0 (tsum_le_tsum htermk)).trans ?_
  rw [ENNReal.tsum_mul_left, ← mul_add]; exact (mul_le_mul_right hseries_le _).trans_eq (by ring)

/-- **Reverse Hölder inequality on half-open intervals `Ico a b`** (`a < b`). -/
theorem IsMuckenhouptWeight.rpow_setLAverage_Ico_le_four_mul {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    (⨍⁻ x in Ico a b, w x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
      4 * ⨍⁻ x in Ico a b, w x ∂volume := by
  have h1δ : 0 < 1 + δ := by linarith [hδ.1]
  obtain ⟨hA_pos, hA_top⟩ := setLAverage_Ico_pos_and_ne_top hw hp hab
  let A : ℝ≥0∞ := ⨍⁻ x in Ico a b, w x ∂volume
  have havg_le : ⨍⁻ x in Ico a b, w x ^ (1 + δ) ∂volume ≤ 2 * A ^ (1 + δ) := by
    rw [setLAverage_eq]
    refine (ENNReal.div_le_div_right (hw.setLIntegral_rpow_one_add_Ico_le hp hK hab hδ) _).trans_eq
      ?_
    rw [ENNReal.div_eq_inv_mul, withDensity_apply w measurableSet_Ico,
      show (volume (Ico a b))⁻¹ * (2 * A ^ δ * ∫⁻ x in Ico a b, w x ∂volume) =
        2 * A ^ δ * ((volume (Ico a b))⁻¹ * ∫⁻ x in Ico a b, w x ∂volume) by ring,
      ← ENNReal.div_eq_inv_mul, ← setLAverage_eq, mul_assoc, mul_comm (A ^ δ) A,
      ENNReal.rpow_add 1 δ hA_pos.ne' hA_top, ENNReal.rpow_one]
  refine (ENNReal.rpow_le_rpow havg_le (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel h1δ.ne', ENNReal.rpow_one]
  exact mul_le_mul_left ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    ((div_le_one h1δ).mpr (by linarith [hδ.1]))).trans (by rw [ENNReal.rpow_one]; norm_num)) A

/-- **Reverse Hölder inequality on open intervals `Ioo a b`** (`a < b`). -/
theorem IsMuckenhouptWeight.rpow_setLAverage_Ioo_le_four_mul {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    (⨍⁻ x in Ioo a b, w x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
      4 * ⨍⁻ x in Ioo a b, w x ∂volume := by
  rw [Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ioo_ae_eq_Ico]
  exact hw.rpow_setLAverage_Ico_le_four_mul hp hK hab hδ

/-- **Reverse Hölder inequality on closed intervals `Icc a b`** (`a < b`). -/
theorem IsMuckenhouptWeight.rpow_setLAverage_Icc_le_four_mul {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) {a b : ℝ} (hab : a < b)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    (⨍⁻ x in Icc a b, w x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
      4 * ⨍⁻ x in Icc a b, w x ∂volume := by
  rw [← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ico_ae_eq_Icc]
  exact hw.rpow_setLAverage_Ico_le_four_mul hp hK hab hδ

/-- **Reverse Hölder inequality on open balls `ball x r`** (`0 < r`) of `ℝ`. -/
theorem IsMuckenhouptWeight.rpow_setLAverage_ball_le_four_mul {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) {K : ℝ≥0}
    (hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K) (x : ℝ) {r : ℝ} (hr : 0 < r)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 (reverseHolderExponent p K)) :
    (⨍⁻ y in ball x r, w y ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
      4 * ⨍⁻ y in ball x r, w y ∂volume := by
  rw [Real.ball_eq_Ioo]; exact hw.rpow_setLAverage_Ioo_le_four_mul hp hK (by linarith) hδ

/-- Existential Reverse Hölder inequality on open intervals of `ℝ` with absolute constant `4`. -/
theorem IsMuckenhouptWeight.exists_reverseHolder_Ioo {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : ℝ}, a < b →
      (⨍⁻ x in Ioo a b, w x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
        4 * ⨍⁻ x in Ioo a b, w x ∂volume := by
  let K : ℝ≥0 := (muckenhouptConst (volume : Measure ℝ) p w).toNNReal
  have hK : muckenhouptConst (volume : Measure ℝ) p w ≤ K := (ENNReal.coe_toNNReal hw.2.2.ne).ge
  have hK_pos : 0 < K :=
    zero_lt_one.trans_le (ENNReal.coe_le_coe.mp ((hw.one_le_muckenhouptConst_real hp).trans hK))
  exact ⟨reverseHolderExponent p K, reverseHolderExponent_pos p hK_pos, fun hab ↦
    hw.rpow_setLAverage_Ioo_le_four_mul hp hK hab ⟨reverseHolderExponent_pos p hK_pos, le_rfl⟩⟩

/-- Existential Reverse Hölder inequality on open balls of `ℝ` with absolute constant `4`. -/
theorem IsMuckenhouptWeight.exists_reverseHolder_ball {p : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure ℝ) p w) (hp : 1 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : ℝ) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, w y ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
        4 * ⨍⁻ y in ball x r, w y ∂volume := by
  obtain ⟨δ, hδ, hIoo⟩ := hw.exists_reverseHolder_Ioo hp
  exact ⟨δ, hδ, fun x r hr ↦ by rw [Real.ball_eq_Ioo]; exact hIoo (by linarith)⟩

end ReverseHolder

/-! ### 4. Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: `realPowerWeight (-1 / 2)` belongs to `A_2(volume)` and satisfies Reverse
Hölder on all open intervals of `ℝ`. -/
theorem exists_reverseHolder_realPowerWeight_neg_half :
    IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight (-1 / 2)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : ℝ}, a < b →
        (⨍⁻ x in Ioo a b, realPowerWeight (-1 / 2) x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
          4 * ⨍⁻ x in Ioo a b, realPowerWeight (-1 / 2) x ∂volume := by
  have hw := isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num : (-1 : ℝ) < -1 / 2)
    (by norm_num)
  exact ⟨hw, hw.exists_reverseHolder_Ioo one_lt_two⟩

/-- Negative witness on `(-1, 1)`: `realPowerWeight (-1) x ^ (1 + δ)` has infinite integral on
`Ioo (-1) 1` for every `δ ≥ 0`. -/
theorem setLIntegral_Ioo_neg_one_one_realPowerWeight_neg_one_rpow_eq_top {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ x in Ioo (-1 : ℝ) 1, realPowerWeight (-1) x ^ (1 + δ) ∂volume = ∞ := by
  by_contra hlt
  have hfin : ∫⁻ x in Ioo (0 : ℝ) 1, ‖x‖ₑ ^ (-(1 + δ)) ∂volume < ∞ :=
    (lintegral_mono_set (Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) le_rfl)).trans_lt <| by
      simpa only [realPowerWeight_apply, ← ENNReal.rpow_mul, neg_one_mul] using
        lt_top_iff_ne_top.mpr hlt
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 + δ))) (Ioo 0 1) volume :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ (-(1 + δ))).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <| (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
          ← ENNReal.ofReal_rpow_of_pos hx.1, ← ofReal_norm, Real.norm_of_nonneg hx.1.le]).trans_lt
        hfin⟩
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint]

/-- Negative sharpness witness: `realPowerWeight (-1)` (`x ↦ |x|⁻¹`) fails the Reverse Hölder
inequality on subintervals of `Ioo (-1) 1` for every `δ > 0` and every finite constant `C : ℝ≥0`. -/
theorem not_reverseHolder_realPowerWeight_neg_one {δ : ℝ} (hδ : 0 < δ) (C : ℝ≥0) :
    ¬ ∀ {a b : ℝ}, -1 ≤ a → a < b → b ≤ 1 →
      (⨍⁻ x in Ioo a b, realPowerWeight (-1) x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) ≤
        (C : ℝ≥0∞) * ⨍⁻ x in Ioo a b, realPowerWeight (-1) x ∂volume := by
  intro hRH
  have h1δ : 0 < 1 + δ := by linarith
  let α : ℝ := δ / (2 * (1 + δ))
  have hα : 0 < α := div_pos hδ (by positivity)
  let M : ℝ := max 2 ((4 * (C : ℝ) / α + 1) ^ (1 / α))
  have hM_pos : 0 < M := by linarith [le_max_left 2 ((4 * (C : ℝ) / α + 1) ^ (1 / α))]
  let ε : ℝ := M⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hM_pos
  have hε_le : ε ≤ 1 / 2 := by dsimp [ε]; rw [one_div]; exact inv_anti₀ two_pos (le_max_left _ _)
  have hbound := hRH (a := ε) (b := 1) (by linarith) (by linarith) le_rfl
  have hlhs_ge : ENNReal.ofReal ((1 / 2 : ℝ) * M ^ (2 * α)) ≤
      (⨍⁻ x in Ioo ε 1, realPowerWeight (-1) x ^ (1 + δ) ∂volume) ^ (1 / (1 + δ)) := by
    have hint_ge : ENNReal.ofReal (ε * (2 * ε) ^ (-(1 + δ))) ≤
        ∫⁻ x in Ioo ε 1, realPowerWeight (-1) x ^ (1 + δ) ∂volume := by
      refine (le_of_eq ?_).trans ((setLIntegral_mono' measurableSet_Ioo (f := fun _ ↦
        ENNReal.ofReal ((2 * ε) ^ (-(1 + δ)))) fun x hx ↦ ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo le_rfl (by linarith : 2 * ε ≤ 1))))
      · rw [setLIntegral_const, Real.volume_Ioo, show 2 * ε - ε = ε by ring,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_comm]
      · have hx_pos : 0 < x := hε_pos.trans hx.1
        rw [realPowerWeight_apply, ← ENNReal.rpow_mul, neg_one_mul, Real.eNorm_eq_ofReal_abs,
          abs_of_pos hx_pos, ENNReal.ofReal_rpow_of_pos hx_pos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le (by linarith))
    have havg_ge : ENNReal.ofReal (ε * (2 * ε) ^ (-(1 + δ))) ≤
        ⨍⁻ x in Ioo ε 1, realPowerWeight (-1) x ^ (1 + δ) ∂volume := by
      rw [setLAverage_eq]
      exact (div_one _).symm.trans_le (ENNReal.div_le_div hint_ge (by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
    refine (le_of_eq ?_).trans (ENNReal.rpow_le_rpow havg_ge (by positivity))
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hε_pos (Real.rpow_pos_of_pos (by positivity) _)),
      Real.mul_rpow hε_pos.le (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
      show -(1 + δ) * (1 / (1 + δ)) = -1 by field_simp [h1δ.ne'], Real.rpow_neg_one, mul_inv,
      show (1 / (1 + δ) : ℝ) = 1 - 2 * α by dsimp [α]; field_simp [h1δ.ne']; ring,
      Real.rpow_sub hε_pos, Real.rpow_one,
      show ε / ε ^ (2 * α) * ((2 : ℝ)⁻¹ * ε⁻¹) = (1 / 2 : ℝ) * (ε⁻¹) ^ (2 * α) by
        rw [Real.inv_rpow hε_pos.le]; field_simp [hε_pos.ne'], show ε⁻¹ = M from inv_inv M]
  have hrhs_le : (C : ℝ≥0∞) * ⨍⁻ x in Ioo ε 1, realPowerWeight (-1) x ∂volume ≤
      ENNReal.ofReal (2 * (C : ℝ) / α * M ^ α) := by
    have hint_eq : ∫⁻ x in Ioo ε 1, realPowerWeight (-1) x ∂volume =
        ENNReal.ofReal (Real.log M) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc ε 1) :=
        continuousOn_inv₀.mono fun x hx h0 ↦ by simp only [mem_singleton_iff] at h0; linarith [hx.1]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        setLIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ ENNReal.ofReal x⁻¹) fun x hx ↦ by
          have hx_pos : 0 < x := hε_pos.trans hx.1
          rw [realPowerWeight_apply, ENNReal.rpow_neg_one, Real.eNorm_eq_ofReal_abs,
            abs_of_pos hx_pos, ← ENNReal.ofReal_inv_of_pos hx_pos],
        ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦
            inv_nonneg.mpr (hε_pos.trans hx.1).le),
        ← intervalIntegral.integral_of_le (by linarith : ε ≤ 1),
        integral_inv_of_pos hε_pos zero_lt_one, one_div, inv_inv]
    have hlog_le : Real.log M ≤ M ^ α / α := by
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos α)
      rw [Real.log_rpow hM_pos α] at h2; rw [le_div_iff₀ hα]; linarith
    rw [setLAverage_eq, hint_eq]
    have hvol_ge : ENNReal.ofReal (1 / 2) ≤ volume (Ioo ε 1) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (mul_le_mul_right (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hlog_le) hvol_ge)
      _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]; congr 1; ring
  have hreal_le : (1 / 2 : ℝ) * (M ^ α * M ^ α) ≤ 2 * (C : ℝ) / α * M ^ α := by
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hlhs_ge.trans (hbound.trans hrhs_le))
    rwa [two_mul, Real.rpow_add hM_pos] at h
  have hMα_ge : 4 * (C : ℝ) / α + 1 ≤ M ^ α :=
    (show 4 * (C : ℝ) / α + 1 = ((4 * (C : ℝ) / α + 1) ^ (1 / α)) ^ α by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα.le)
  have hcancel : (1 / 2 : ℝ) * M ^ α ≤ 2 * (C : ℝ) / α :=
    le_of_mul_le_mul_right
      (by linarith : ((1 / 2 : ℝ) * M ^ α) * M ^ α ≤ (2 * (C : ℝ) / α) * M ^ α)
      (Real.rpow_pos_of_pos hM_pos α)
  linarith [show 4 * (C : ℝ) / α = 2 * (2 * (C : ℝ) / α) by ring]

/-- Positive witness: for the step function `(Ico 0 (1 / 2)).indicator (fun _ ↦ 3)` on `Ico 0 1`
at threshold `t = 2`, the left dyadic child `⟨1, ⟨0, _⟩⟩` is maximal. -/
theorem isMaximalDyadic_indicator_Ico_half :
    IsMaximalDyadic 0 1 ((Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ (3 : ℝ≥0∞)) 2
      ⟨1, ⟨0, by norm_num⟩⟩ := by
  rw [isMaximalDyadic_iff]
  have hQ : dyadicSubinterval 0 1 1 ⟨0, by norm_num⟩ = Ico (0 : ℝ) (1 / 2) := by
    rw [dyadicSubinterval_def]; congr 1 <;> norm_num
  refine ⟨?_, fun m hm j _ ↦ ?_⟩
  · rw [hQ, setLAverage_eq, setLIntegral_congr_fun measurableSet_Ico
      (fun x hx ↦ indicator_of_mem hx _), setLIntegral_const, Real.volume_Ico,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top]
    norm_num
  · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    rw [dyadicSubinterval_zero, setLAverage_eq, lintegral_indicator measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_right (by norm_num)), setLIntegral_const,
      Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, ENNReal.ofReal_one, div_one]
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h3, h2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Negative witness: the constant weight `1` on `Ico 0 1` is not maximal at threshold `t = 2`
on the root dyadic interval `⟨0, ⟨0, _⟩⟩`. -/
theorem not_isMaximalDyadic_const :
    ¬ IsMaximalDyadic 0 1 (fun _ : ℝ ↦ (1 : ℝ≥0∞)) 2 ⟨0, ⟨0, by norm_num⟩⟩ := by
  rw [isMaximalDyadic_iff]
  rintro ⟨hlt, _⟩
  rw [dyadicSubinterval_zero, setLAverage_eq, setLIntegral_one, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, div_one] at hlt
  exact absurd hlt (by norm_num)

end Witnesses

end MeasureTheory

end
