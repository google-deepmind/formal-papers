module

public import PaperLib.Analysis.WalshFourier.Kernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Calderón–Zygmund Decomposition on `[0, 1)` and Shifted Dyadic Maximal Operators

This module bridges the Euclidean dyadic Calderón–Zygmund decomposition from
`TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition` to one-dimensional dyadic blocks
on `[0, 1)`, defines the one-parameter family of shifted dyadic maximal operators
`walshShiftedDyadicMaximal` and their weighted sum `weightedWalshShiftedDyadicMaximal`, and
proves their weak-type `(1, 1)` inequalities under standard Lean axioms.

## Main declarations

* `MeasureTheory.unitCZCubes`, `MeasureTheory.unitCZLevel`, `MeasureTheory.unitCZIndex`,
  `MeasureTheory.unitCZInterval`, `MeasureTheory.unitCZGood`, `MeasureTheory.unitCZBad`:
  one-dimensional dyadic Calderón–Zygmund decomposition on `[0, 1)` at height
  `t > ∫ x in [0, 1), |h x|`.
* `MeasureTheory.unitCZCube_props`, `MeasureTheory.pairwiseDisjoint_unitCZInterval`,
  `MeasureTheory.mul_volume_biUnion_unitCZInterval_le`,
  `MeasureTheory.integral_abs_dyadicBlock_le_of_notMem_biUnion`:
  cube localization, pairwise disjointness, exceptional-set measure bound, and off-exceptional
  dyadic block bound.
* `MeasureTheory.walshShiftedDyadicMaximal`,
  `MeasureTheory.weightedWalshShiftedDyadicMaximal`:
  shifted dyadic maximal operators along bitwise-XOR dyadic blocks on `[0, 1)`.
* `MeasureTheory.mul_volume_walshShiftedDyadicMaximal_gt_le`:
  individual weak-type `(1, 1)` bound with constant `p + 1`.
* `MeasureTheory.mul_volume_weightedWalshShiftedDyadicMaximal_gt_le`:
  uniform weak-type `(1, 1)` bound for `weightedWalshShiftedDyadicMaximal` with constant `24`.

## References

* Ushangi Goginava, *de la Vallée Poussin Means of Walsh-Fourier Expansions*, arXiv:2605.05135
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

section UnitIntervalCalderonZygmund

private abbrev unitLift (h : ℝ → ℝ) (y : Fin 1 → ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) 1).indicator h (y 0)

private lemma volume_preimage_eval_zero (S : Set ℝ) :
    volume {y : Fin 1 → ℝ | y 0 ∈ S} = volume S := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  exact hmp.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) S

private lemma setLIntegral_preimage_eval_zero (S : Set ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ y in {y : Fin 1 → ℝ | y 0 ∈ S}, F (y 0) = ∫⁻ x in S, F x := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) F S

private lemma dyadicCube_finOne_eq (k : ℤ) (m : Fin 1 → ℤ) :
    TauCeti.dyadicCube k m = {y : Fin 1 → ℝ | y 0 ∈ dyadicInterval1D (-k) (m 0)} := by
  rw [TauCeti.dyadicCube_eq_pi]
  ext y
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one,
    Set.mem_ofPred_eq, dyadicInterval1D_def, neg_neg]

private lemma dyadicCube_finOne_zero_zero :
    TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) = {y : Fin 1 → ℝ | y 0 ∈ Set.Ico (0 : ℝ) 1} := by
  rw [dyadicCube_finOne_eq]
  ext y
  simp [dyadicInterval1D_def]

/-- The set of one-dimensional dyadic Calderón–Zygmund cubes of `h · 1_{[0, 1)}` at height `t`. -/
def unitCZCubes (h : ℝ → ℝ) (t : ℝ) : Set (ℤ × (Fin 1 → ℤ)) :=
  TauCeti.calderonZygmundCubes
    (fun y : Fin 1 → ℝ ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h (y 0)‖ₑ) (ENNReal.ofReal t)

theorem unitCZCubes_def (h : ℝ → ℝ) (t : ℝ) :
    unitCZCubes h t =
      TauCeti.calderonZygmundCubes
        (fun y : Fin 1 → ℝ ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h (y 0)‖ₑ) (ENNReal.ofReal t) :=
  (rfl)

/-- Dyadic refinement level `s_q = (-q.1).toNat` of a Calderón–Zygmund cube `q`. -/
def unitCZLevel (q : ℤ × (Fin 1 → ℤ)) : ℕ := (-q.1).toNat

@[simp, grind =] theorem unitCZLevel_def (q : ℤ × (Fin 1 → ℤ)) :
    unitCZLevel q = (-q.1).toNat := (rfl)

/-- Dyadic subinterval index `k_q = (q.2 0).toNat` of a Calderón–Zygmund cube `q`. -/
def unitCZIndex (q : ℤ × (Fin 1 → ℤ)) : ℕ := (q.2 0).toNat

@[simp, grind =] theorem unitCZIndex_def (q : ℤ × (Fin 1 → ℤ)) :
    unitCZIndex q = (q.2 0).toNat := (rfl)

/-- One-dimensional dyadic interval `dyadicIco (unitCZLevel q) (unitCZIndex q)` attached to `q`. -/
def unitCZInterval (q : ℤ × (Fin 1 → ℤ)) : Set ℝ :=
  dyadicIco (unitCZLevel q) (unitCZIndex q)

@[simp, grind =] theorem unitCZInterval_def (q : ℤ × (Fin 1 → ℤ)) :
    unitCZInterval q = dyadicIco (unitCZLevel q) (unitCZIndex q) := (rfl)

/-- Good part of the Calderón–Zygmund decomposition of `h` on `[0, 1)` at height `t`. -/
def unitCZGood (h : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  TauCeti.calderonZygmundGood
    (fun y : Fin 1 → ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator h (y 0)) (ENNReal.ofReal t) (fun _ ↦ x)

theorem unitCZGood_def (h : ℝ → ℝ) (t : ℝ) (x : ℝ) :
    unitCZGood h t x =
      TauCeti.calderonZygmundGood
        (fun y : Fin 1 → ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator h (y 0))
        (ENNReal.ofReal t) (fun _ ↦ x) := (rfl)

/-- Bad piece attached to `q` in the Calderón–Zygmund decomposition of `h` on `[0, 1)`. -/
def unitCZBad (h : ℝ → ℝ) (q : ℤ × (Fin 1 → ℤ)) (x : ℝ) : ℝ :=
  TauCeti.calderonZygmundBad
    (fun y : Fin 1 → ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator h (y 0)) q (fun _ ↦ x)

theorem unitCZBad_def (h : ℝ → ℝ) (q : ℤ × (Fin 1 → ℤ)) (x : ℝ) :
    unitCZBad h q x =
      TauCeti.calderonZygmundBad
        (fun y : Fin 1 → ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator h (y 0)) q (fun _ ↦ x) := (rfl)

private lemma integrable_unitLift {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume) :
    Integrable (unitLift h) volume := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have h1 : Integrable ((Set.Ico (0 : ℝ) 1).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ico).2 hh
  exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1

private lemma setLAverage_zero_zero_le {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t) :
    ⨍⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ ∂volume ≤
      ENNReal.ofReal t := by
  rw [dyadicCube_finOne_zero_zero, setLAverage_eq,
    setLIntegral_preimage_eval_zero (Set.Ico (0 : ℝ) 1)
      (fun x ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h x‖ₑ),
    volume_preimage_eval_zero, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, div_one]
  have hcongr : ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖(Set.Ico (0 : ℝ) 1).indicator h x‖ₑ =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖h x‖ₑ :=
    setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by rw [Set.indicator_of_mem hx]
  rw [hcongr]
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hh.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ht.le

private lemma unitCZCube_subset_zero_zero {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes h t) :
    TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) := by
  have hind : (fun y : Fin 1 → ℝ ↦ ‖unitLift h y‖ₑ) =
      (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)).indicator
        (fun y : Fin 1 → ℝ ↦ ‖unitLift h y‖ₑ) := by
    ext y
    rw [dyadicCube_finOne_zero_zero]
    by_cases hy : y 0 ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem (show y ∈ {y : Fin 1 → ℝ | y 0 ∈ Set.Ico (0 : ℝ) 1} from hy)]
    · rw [Set.indicator_of_notMem (show y ∉ {y : Fin 1 → ℝ | y 0 ∈ Set.Ico (0 : ℝ) 1} from hy)]
      simp [unitLift, Set.indicator_of_notMem hy]
  have hq' : q ∈ TauCeti.calderonZygmundCubes
      ((TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)).indicator
        (fun y : Fin 1 → ℝ ↦ ‖unitLift h y‖ₑ)) (ENNReal.ofReal t) := by
    rw [unitCZCubes_def] at hq
    rw [hind] at hq
    exact hq
  exact TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
    (q₀ := ((0 : ℤ), (0 : Fin 1 → ℤ))) (setLAverage_zero_zero_le hh ht) hq'

private lemma unitCZCube_q1_le_neg_one {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes h t) :
    TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ∧ q.1 ≤ -1 := by
  have hsub := unitCZCube_subset_zero_zero hh ht hq
  have hlt_avg := TauCeti.lt_setLAverage_of_mem_calderonZygmundCubes hq
  refine ⟨hsub, ?_⟩
  by_contra! hq1_nonneg
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ q.1 := one_le_zpow₀ one_le_two (by omega)
  have hz_in_q : (fun _ : Fin 1 ↦ (q.2 0 : ℝ) * (2 : ℝ) ^ q.1) ∈ TauCeti.dyadicCube q.1 q.2 := by
    rw [dyadicCube_finOne_eq, Set.mem_ofPred_eq, dyadicInterval1D_def, neg_neg, Set.mem_Ico]
    exact ⟨le_rfl, by linarith⟩
  have hz_in_0 := hsub hz_in_q
  rw [dyadicCube_finOne_zero_zero, Set.mem_ofPred_eq, Set.mem_Ico] at hz_in_0
  have hm_ge0 : 0 ≤ q.2 0 := by
    have : (0 : ℝ) ≤ (q.2 0 : ℝ) := nonneg_of_mul_nonneg_left hz_in_0.1 hpow_pos
    exact_mod_cast this
  have hm_lt1 : q.2 0 < 1 := by
    have hmul_lt : (q.2 0 : ℝ) * (2 : ℝ) ^ q.1 < (1 : ℝ) * (2 : ℝ) ^ q.1 := by
      linarith [hz_in_0.2, h1_le_pow]
    have : (q.2 0 : ℝ) < 1 := lt_of_mul_lt_mul_right hmul_lt hpow_pos.le
    exact_mod_cast this
  have hm0 : q.2 0 = 0 := by omega
  have h0sub : TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ⊆ TauCeti.dyadicCube q.1 q.2 := by
    intro y hy
    rw [dyadicCube_finOne_zero_zero, Set.mem_ofPred_eq, Set.mem_Ico] at hy
    rw [dyadicCube_finOne_eq, Set.mem_ofPred_eq, dyadicInterval1D_def, hm0, Set.mem_Ico]
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul, neg_neg]
    exact ⟨hy.1, hy.2.trans_le h1_le_pow⟩
  have hvol0 : volume (TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)) = 1 := by
    rw [dyadicCube_finOne_zero_zero, volume_preimage_eval_zero, Real.volume_Ico]; norm_num
  have hvol_ge : 1 ≤ volume (TauCeti.dyadicCube q.1 q.2) :=
    hvol0.symm.trans_le (measure_mono h0sub)
  have hlint_eq : ∫⁻ y in TauCeti.dyadicCube q.1 q.2, ‖unitLift h y‖ₑ =
      ∫⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ := by
    refine (lintegral_mono_set h0sub).antisymm' ?_
    calc ∫⁻ y in TauCeti.dyadicCube q.1 q.2, ‖unitLift h y‖ₑ
        ≤ ∫⁻ y, ‖unitLift h y‖ₑ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y, {z : Fin 1 → ℝ | z 0 ∈ Set.Ico (0 : ℝ) 1}.indicator
            (fun z : Fin 1 → ℝ ↦ ‖unitLift h z‖ₑ) y := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y 0 ∈ Set.Ico (0 : ℝ) 1
          · rw [Set.indicator_of_mem (show y ∈ {z : Fin 1 → ℝ | z 0 ∈ Set.Ico (0 : ℝ) 1} from hy)]
          · rw [Set.indicator_of_notMem
              (show y ∉ {z : Fin 1 → ℝ | z 0 ∈ Set.Ico (0 : ℝ) 1} from hy)]
            simp [unitLift, Set.indicator_of_notMem hy]
      _ = ∫⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ := by
          rw [dyadicCube_finOne_zero_zero]
          exact lintegral_indicator
            (measurableSet_preimage (continuous_apply 0).measurable measurableSet_Ico) _
  have havg_le : ⨍⁻ y in TauCeti.dyadicCube q.1 q.2, ‖unitLift h y‖ₑ ∂volume ≤
      ENNReal.ofReal t := by
    rw [setLAverage_eq, hlint_eq]
    calc (∫⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ) /
          volume (TauCeti.dyadicCube q.1 q.2)
        ≤ (∫⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ) / 1 :=
          ENNReal.div_le_div_left hvol_ge _
      _ = ⨍⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ ∂volume := by
          rw [setLAverage_eq, hvol0]
      _ ≤ ENNReal.ofReal t := setLAverage_zero_zero_le hh ht
  exact not_lt_of_ge havg_le hlt_avg

/-- Every Calderón–Zygmund cube `q ∈ unitCZCubes h t` at height `t > ∫_{[0, 1)} |h|` satisfies
`TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube 0 0`, has `1 ≤ unitCZLevel q`,
`unitCZIndex q < 2 ^ unitCZLevel q`, and `unitCZInterval q ⊆ Set.Ico 0 1`. -/
theorem unitCZCube_props {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes h t) :
    TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ) ∧
      1 ≤ unitCZLevel q ∧
      q.1 = -(unitCZLevel q : ℤ) ∧
      0 ≤ q.2 0 ∧
      (unitCZIndex q : ℤ) = q.2 0 ∧
      unitCZIndex q < 2 ^ unitCZLevel q ∧
      unitCZInterval q = dyadicInterval1D (unitCZLevel q : ℤ) (q.2 0) ∧
      unitCZInterval q ⊆ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨hsub, hq1_neg⟩ := unitCZCube_q1_le_neg_one hh ht hq
  have hs_pos : 1 ≤ unitCZLevel q := by rw [unitCZLevel_def]; omega
  have hq1_eq : q.1 = -(unitCZLevel q : ℤ) := by rw [unitCZLevel_def]; omega
  have hsub1D : dyadicInterval1D (unitCZLevel q : ℤ) (q.2 0) ⊆ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    have hy : (fun _ : Fin 1 ↦ x) ∈ TauCeti.dyadicCube q.1 q.2 := by
      rw [dyadicCube_finOne_eq, hq1_eq, neg_neg]; exact hx
    have hy0 := hsub hy
    rw [dyadicCube_finOne_zero_zero] at hy0
    exact hy0
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(unitCZLevel q : ℤ)) := by positivity
  have hm0_nn : 0 ≤ q.2 0 := by
    have h0mem : (q.2 0 : ℝ) * (2 : ℝ) ^ (-(unitCZLevel q : ℤ)) ∈
        dyadicInterval1D (unitCZLevel q : ℤ) (q.2 0) := by
      rw [dyadicInterval1D_def, Set.mem_Ico]
      exact ⟨le_rfl, by linarith⟩
    have hge0 := (hsub1D h0mem).1
    have hnonneg : (0 : ℝ) ≤ (q.2 0 : ℝ) := nonneg_of_mul_nonneg_left hge0 hpow_pos
    exact_mod_cast hnonneg
  have hm0_lt : q.2 0 < (2 : ℤ) ^ unitCZLevel q := by
    have h0mem : (q.2 0 : ℝ) * (2 : ℝ) ^ (-(unitCZLevel q : ℤ)) ∈
        dyadicInterval1D (unitCZLevel q : ℤ) (q.2 0) := by
      rw [dyadicInterval1D_def, Set.mem_Ico]
      exact ⟨le_rfl, by linarith⟩
    have hlt1 := (hsub1D h0mem).2
    have hmul1 : (q.2 0 : ℝ) * (2 : ℝ) ^ (-(unitCZLevel q : ℤ)) <
        ((2 : ℤ) ^ unitCZLevel q : ℝ) * (2 : ℝ) ^ (-(unitCZLevel q : ℤ)) := by
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      exact hlt1
    have hlt_real : (q.2 0 : ℝ) < ((2 : ℤ) ^ unitCZLevel q : ℝ) :=
      lt_of_mul_lt_mul_right hmul1 hpow_pos.le
    exact_mod_cast hlt_real
  have hk_eq : (unitCZIndex q : ℤ) = q.2 0 := by
    rw [unitCZIndex_def]; exact Int.toNat_of_nonneg hm0_nn
  have hk_lt : unitCZIndex q < 2 ^ unitCZLevel q := by
    exact_mod_cast hk_eq ▸ hm0_lt
  have hint_eq : unitCZInterval q = dyadicInterval1D (unitCZLevel q : ℤ) (q.2 0) := by
    rw [unitCZInterval_def, dyadicIco_def, dyadicInterval1D_def, ← hk_eq]
    ext x
    simp only [Set.mem_Ico, zpow_neg, zpow_natCast, div_eq_mul_inv, Int.cast_natCast]
  have hint_sub : unitCZInterval q ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [hint_eq]; exact hsub1D
  exact ⟨hsub, hs_pos, hq1_eq, hm0_nn, hk_eq, hk_lt, hint_eq, hint_sub⟩

/-- Pairwise disjointness of `unitCZInterval q` across `q ∈ unitCZCubes h t`. -/
theorem pairwiseDisjoint_unitCZInterval {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t) :
    (unitCZCubes h t).PairwiseDisjoint unitCZInterval := by
  intro q₁ hq₁ q₂ hq₂ hne
  change Disjoint (unitCZInterval q₁) (unitCZInterval q₂)
  have hdisj : Disjoint (TauCeti.dyadicCube q₁.1 q₁.2) (TauCeti.dyadicCube q₂.1 q₂.2) :=
    TauCeti.pairwiseDisjoint_calderonZygmundCubes hq₁ hq₂ hne
  rw [Set.disjoint_left] at hdisj ⊢
  intro x hx₁ hx₂
  have h1 := (unitCZCube_props hh ht hq₁).2.2.2.2.2.2.1 ▸ hx₁
  have h2 := (unitCZCube_props hh ht hq₂).2.2.2.2.2.2.1 ▸ hx₂
  have hq1_eq := (unitCZCube_props hh ht hq₁).2.2.1
  have hq2_eq := (unitCZCube_props hh ht hq₂).2.2.1
  have hy₁ : (fun _ : Fin 1 ↦ x) ∈ TauCeti.dyadicCube q₁.1 q₁.2 := by
    rw [dyadicCube_finOne_eq, hq1_eq, neg_neg]; exact h1
  have hy₂ : (fun _ : Fin 1 ↦ x) ∈ TauCeti.dyadicCube q₂.1 q₂.2 := by
    rw [dyadicCube_finOne_eq, hq2_eq, neg_neg]; exact h2
  exact hdisj hy₁ hy₂

/-- Measure bound `t * |⋃ q ∈ unitCZCubes h t, unitCZInterval q| ≤ ∫_{[0, 1)} |h|` for `t > 0`. -/
theorem mul_volume_biUnion_unitCZInterval_le {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t) :
    ENNReal.ofReal t * volume (⋃ q ∈ unitCZCubes h t, unitCZInterval q) ≤
      ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |h x|) := by
  have h1 := TauCeti.mul_volume_biUnion_calderonZygmundCubes_le
    (g := fun y : Fin 1 → ℝ ↦ ‖unitLift h y‖ₑ) (t := ENNReal.ofReal t)
  rw [← unitCZCubes_def] at h1
  have hunion_eq : (⋃ q ∈ unitCZCubes h t, TauCeti.dyadicCube q.1 q.2) =
      {y : Fin 1 → ℝ | y 0 ∈ ⋃ q ∈ unitCZCubes h t, unitCZInterval q} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, ?_⟩⟩
    · have hp := unitCZCube_props hh ht hq
      rw [dyadicCube_finOne_eq, hp.2.2.1, neg_neg] at hy
      rwa [hp.2.2.2.2.2.2.1]
    · have hp := unitCZCube_props hh ht hq
      rw [hp.2.2.2.2.2.2.1] at hy
      rw [dyadicCube_finOne_eq, hp.2.2.1, neg_neg]; exact hy
  rw [hunion_eq, volume_preimage_eval_zero] at h1
  refine h1.trans ?_
  calc ∫⁻ y in {y : Fin 1 → ℝ | y 0 ∈ ⋃ q ∈ unitCZCubes h t, unitCZInterval q}, ‖unitLift h y‖ₑ
      ≤ ∫⁻ y in TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ), ‖unitLift h y‖ₑ := by
        refine lintegral_mono_set fun y hy ↦ ?_
        rw [dyadicCube_finOne_zero_zero, Set.mem_ofPred_eq]
        obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hy
        exact (unitCZCube_props hh ht hq).2.2.2.2.2.2.2 hyq
    _ = ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |h x|) := by
        rw [dyadicCube_finOne_zero_zero,
          setLIntegral_preimage_eval_zero (Set.Ico (0 : ℝ) 1)
            (fun x ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h x‖ₑ)]
        have hcongr : ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖(Set.Ico (0 : ℝ) 1).indicator h x‖ₑ =
            ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖h x‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by rw [Set.indicator_of_mem hx]
        rw [hcongr]
        simp_rw [← ofReal_norm]
        rw [← ofReal_integral_eq_lintegral_ofReal hh.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        simp [Real.norm_eq_abs]

/-- Off the exceptional union `⋃ q ∈ unitCZCubes h t, unitCZInterval q`, every dyadic block average
of `|h|` at `x ∈ [0, 1)` is bounded by `t`. -/
theorem integral_abs_dyadicBlock_le_of_notMem_biUnion {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    {t : ℝ} (ht : ∫ x in Set.Ico (0 : ℝ) 1, |h x| < t)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hx_not : x ∉ ⋃ q ∈ unitCZCubes h t, unitCZInterval q) (l : ℕ) :
    ∫ y in dyadicBlock l x, |h y| ≤ t * (2 : ℝ) ^ (-(l : ℤ)) := by
  have ht_pos : 0 < t := (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _).trans_lt ht
  have hblock_sub : dyadicBlock l x ⊆ Set.Ico (0 : ℝ) 1 := dyadicBlock_subset_Ico hx
  have hnot_gt : ¬ (ENNReal.ofReal t <
      ⨍⁻ z in TauCeti.dyadicCube (-(l : ℤ)) (fun _ : Fin 1 ↦ (⌊(2 : ℝ) ^ l * x⌋₊ : ℤ)),
        ‖unitLift h z‖ₑ ∂volume) := by
    intro hgt
    have hg_fin : ∫⁻ z : Fin 1 → ℝ, ‖unitLift h z‖ₑ ≠ ∞ := (integrable_unitLift hh).2.ne
    obtain ⟨q, hq, _, hsub_q⟩ := TauCeti.exists_mem_calderonZygmundCubes_of_lt_setLAverage
      le_rfl (by simpa only [ENNReal.rpow_one] using hg_fin)
      (ne_of_gt (ENNReal.ofReal_pos.2 ht_pos)) hgt
    apply hx_not
    refine Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩
    have hx_cube : (fun _ : Fin 1 ↦ x) ∈
        TauCeti.dyadicCube (-(l : ℤ)) (fun _ : Fin 1 ↦ (⌊(2 : ℝ) ^ l * x⌋₊ : ℤ)) := by
      have hx_mem : x ∈ dyadicBlock l x := mem_dyadicBlock_self hx
      rw [dyadicBlock_def, dyadicIco_def] at hx_mem
      rw [dyadicCube_finOne_eq, neg_neg, Set.mem_ofPred_eq, dyadicInterval1D_def]
      simpa [zpow_neg, zpow_natCast, div_eq_mul_inv] using hx_mem
    have hyq := hsub_q hx_cube
    have hp := unitCZCube_props hh ht hq
    rw [dyadicCube_finOne_eq, hp.2.2.1, neg_neg] at hyq
    rwa [hp.2.2.2.2.2.2.1]
  push Not at hnot_gt
  have hblock_eq : dyadicBlock l x = dyadicInterval1D (l : ℤ) (⌊(2 : ℝ) ^ l * x⌋₊ : ℤ) := by
    rw [dyadicBlock_def, dyadicIco_def, dyadicInterval1D_def]
    ext y; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [dyadicCube_finOne_eq, neg_neg, setLAverage_eq,
    setLIntegral_preimage_eval_zero (dyadicInterval1D (l : ℤ) (⌊(2 : ℝ) ^ l * x⌋₊ : ℤ))
      (fun z ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h z‖ₑ),
    volume_preimage_eval_zero, ← hblock_eq] at hnot_gt
  have hvol_block : volume (dyadicBlock l x) = ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℤ))) := by
    rw [volume_dyadicBlock]
    congr 1; simp [zpow_neg, zpow_natCast]
  rw [hvol_block] at hnot_gt
  have hcongr : ∫⁻ z in dyadicBlock l x, ‖(Set.Ico (0 : ℝ) 1).indicator h z‖ₑ =
      ∫⁻ z in dyadicBlock l x, ‖h z‖ₑ :=
    setLIntegral_congr_fun (measurableSet_dyadicBlock l x) fun z hz ↦ by
      rw [Set.indicator_of_mem (hblock_sub hz)]
  rw [hcongr] at hnot_gt
  simp_rw [← ofReal_norm] at hnot_gt
  rw [← ofReal_integral_eq_lintegral_ofReal (hh.mono_set hblock_sub).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
      ENNReal.ofReal_ne_top] at hnot_gt
  simp only [Real.norm_eq_abs] at hnot_gt
  rw [← ENNReal.ofReal_mul ht_pos.le] at hnot_gt
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht_pos.le (by positivity))).1 hnot_gt

end UnitIntervalCalderonZygmund

section ShiftedDyadicMaximal

/-- The `p`-th shifted dyadic maximal operator on `[0, 1)` (`p ≥ 1`):
`M_p h(x) = ⨆ ℓ ≥ p, ⨍⁻ y in τ_{ℓ, 2^{p-1}}^{-1}(I_ℓ(x)), ‖h y‖ₑ`. -/
def walshShiftedDyadicMaximal (p : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (ℓ : ℕ) (_ : p ≤ ℓ),
    ⨍⁻ y in dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicBlock ℓ x, ‖h y‖ₑ ∂volume

theorem walshShiftedDyadicMaximal_def (p : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    walshShiftedDyadicMaximal p h x =
      ⨆ (ℓ : ℕ) (_ : p ≤ ℓ),
        ⨍⁻ y in dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicBlock ℓ x, ‖h y‖ₑ ∂volume := (rfl)

@[simp] theorem walshShiftedDyadicMaximal_zero_fun (p : ℕ) (x : ℝ) :
    walshShiftedDyadicMaximal p (fun _ ↦ 0) x = 0 := by
  rw [walshShiftedDyadicMaximal_def]
  simp

/-- Weighted shifted dyadic maximal series `M h(x) = ∑' p : ℕ, 2^{-(p+1)} M_{p+1} h(x)`. -/
def weightedWalshShiftedDyadicMaximal (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' p : ℕ, ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ * walshShiftedDyadicMaximal (p + 1) h x

theorem weightedWalshShiftedDyadicMaximal_def (h : ℝ → ℝ) (x : ℝ) :
    weightedWalshShiftedDyadicMaximal h x =
      ∑' p : ℕ, ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ * walshShiftedDyadicMaximal (p + 1) h x := (rfl)

@[simp] theorem weightedWalshShiftedDyadicMaximal_zero_fun (x : ℝ) :
    weightedWalshShiftedDyadicMaximal (fun _ ↦ 0) x = 0 := by
  rw [weightedWalshShiftedDyadicMaximal_def]
  simp

/-- Measurability of `walshShiftedDyadicMaximal p h`. -/
theorem measurable_walshShiftedDyadicMaximal (p : ℕ) (h : ℝ → ℝ) :
    Measurable (walshShiftedDyadicMaximal p h) := by
  refine Measurable.iSup fun ℓ ↦ Measurable.iSup fun _ ↦ ?_
  let F : ℕ → ℝ≥0∞ := fun k ↦
    ⨍⁻ y in dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicIco ℓ k, ‖h y‖ₑ ∂volume
  have hcomp :
      (fun x ↦ ⨍⁻ y in dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicBlock ℓ x, ‖h y‖ₑ ∂volume) =
        F ∘ fun x : ℝ ↦ ⌊(2 : ℝ) ^ ℓ * x⌋₊ := by
    ext x
    simp only [Function.comp_apply, dyadicBlock_def, F]
  rw [hcomp]
  exact (Measurable.of_discrete (f := F)).comp (by fun_prop)

/-- Measurability of `weightedWalshShiftedDyadicMaximal h`. -/
theorem measurable_weightedWalshShiftedDyadicMaximal (h : ℝ → ℝ) :
    Measurable (weightedWalshShiftedDyadicMaximal h) :=
  Measurable.tsum fun p ↦ (measurable_walshShiftedDyadicMaximal (p + 1) h).const_mul _

private lemma preimage_dyadicXor1D_dyadicIco_two_pow {ℓ p k : ℕ} (hp : 1 ≤ p) (hpℓ : p ≤ ℓ)
    (hk : k < 2 ^ ℓ) :
    dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicIco ℓ k = dyadicIco ℓ (k ^^^ 2 ^ (p - 1)) := by
  have h1 : dyadicInterval1D (ℓ : ℤ) (k : ℤ) = dyadicIco ℓ k := by
    rw [dyadicInterval1D_def, dyadicIco_def]; ext z; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have h2 : dyadicInterval1D (ℓ : ℤ) ((k ^^^ 2 ^ (p - 1) : ℕ) : ℤ) =
      dyadicIco ℓ (k ^^^ 2 ^ (p - 1)) := by
    rw [dyadicInterval1D_def, dyadicIco_def]; ext z; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hpre := dyadicXor1D_preimage_dyadicInterval1D (ℓ := ℓ) (m := 2 ^ (p - 1)) (s := ℓ) le_rfl hk
  have hshift_lt : 2 ^ (p - 1) < 2 ^ ℓ :=
    Nat.pow_lt_pow_right one_lt_two (by omega)
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hshift_lt] at hpre
  rwa [h1, h2] at hpre

/-- Individual weak-type `(1, 1)` inequality for `walshShiftedDyadicMaximal p h` (`p ≥ 1`). -/
theorem mul_volume_walshShiftedDyadicMaximal_gt_le {p : ℕ} (hp : 1 ≤ p) {h : ℝ → ℝ}
    (hh_meas : AEMeasurable h (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x} ≤
      ((p + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by
  by_cases hfin : ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ = ∞
  · rw [hfin]
    have hp1 : ((p + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [ENNReal.mul_top hp1]
    exact le_top
  · have hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume :=
      ⟨hh_meas.aestronglyMeasurable, Ne.lt_top hfin⟩
    by_cases ht_le : t ≤ ∫ x in Set.Ico (0 : ℝ) 1, |h x|
    · have hvol_le :
          volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x} ≤
            1 := by
        calc volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x}
            ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono (fun _ hx ↦ hx.1)
          _ = 1 := by rw [Real.volume_Ico]; simp
      have hp1_ge : (1 : ℝ≥0∞) ≤ ((p + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ p + 1)
      calc ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x}
          ≤ ENNReal.ofReal t * 1 := mul_le_mul_of_nonneg_left hvol_le zero_le
        _ = ENNReal.ofReal t := mul_one _
        _ ≤ ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |h x|) := ENNReal.ofReal_le_ofReal ht_le
        _ = ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by
            simp_rw [← ofReal_norm]
            rw [← ofReal_integral_eq_lintegral_ofReal hh.norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)]
            simp [Real.norm_eq_abs]
        _ ≤ ((p + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ :=
            le_mul_of_one_le_left' hp1_ge
    · push Not at ht_le
      let C := unitCZCubes h t
      have hC_count : C.Countable := Set.to_countable C
      let badShell : ℤ × (Fin 1 → ℤ) → Set ℝ := fun q ↦
        unitCZInterval q ∪ ⋃ d ∈ Finset.range p,
          dyadicXor1D (unitCZLevel q + d) (2 ^ (p - 1)) ⁻¹' unitCZInterval q
      have hsub_union :
          {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x} ⊆
            ⋃ q ∈ C, badShell q := by
        rintro x ⟨hxIco, hx_gt⟩
        rw [walshShiftedDyadicMaximal_def] at hx_gt
        obtain ⟨ℓ, hℓ⟩ := lt_iSup_iff.1 hx_gt
        obtain ⟨hpℓ, havg_gt⟩ := lt_iSup_iff.1 hℓ
        let k : ℕ := ⌊(2 : ℝ) ^ ℓ * x⌋₊
        have hk_lt : k < 2 ^ ℓ := by
          have hmul : (2 : ℝ) ^ ℓ * x < (2 : ℝ) ^ ℓ := by
            nlinarith [hxIco.2, (by positivity : (0 : ℝ) < 2 ^ ℓ)]
          exact (Nat.floor_lt (mul_nonneg (by positivity) hxIco.1)).2 (by exact_mod_cast hmul)
        have hblock_eq : dyadicBlock ℓ x = dyadicIco ℓ k := dyadicBlock_def ℓ x
        rw [hblock_eq, preimage_dyadicXor1D_dyadicIco_two_pow hp hpℓ hk_lt] at havg_gt
        let k' : ℕ := k ^^^ 2 ^ (p - 1)
        have hk'_lt : k' < 2 ^ ℓ :=
          Nat.xor_lt_two_pow hk_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
        have hcube_gt : ENNReal.ofReal t <
            ⨍⁻ z in TauCeti.dyadicCube (-(ℓ : ℤ)) (fun _ : Fin 1 ↦ (k' : ℤ)),
              ‖unitLift h z‖ₑ ∂volume := by
          rw [dyadicCube_finOne_eq, neg_neg, setLAverage_eq,
            setLIntegral_preimage_eval_zero (dyadicInterval1D (ℓ : ℤ) (k' : ℤ))
              (fun z ↦ ‖(Set.Ico (0 : ℝ) 1).indicator h z‖ₑ),
            volume_preimage_eval_zero]
          have hint_eq' : dyadicInterval1D (ℓ : ℤ) (k' : ℤ) = dyadicIco ℓ k' := by
            rw [dyadicInterval1D_def, dyadicIco_def]
            ext z; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
          rw [hint_eq']
          have hsub_k' : dyadicIco ℓ k' ⊆ Set.Ico (0 : ℝ) 1 := by
            intro z hz
            rw [dyadicIco_def, Set.mem_Ico] at hz
            refine ⟨le_trans (by positivity) hz.1, hz.2.trans_le ?_⟩
            rw [div_le_one (by positivity)]; exact_mod_cast hk'_lt
          have hmeas_k' : MeasurableSet (dyadicIco ℓ k') := by
            rw [dyadicIco_def]; exact measurableSet_Ico
          have hcongr : ∫⁻ z in dyadicIco ℓ k', ‖(Set.Ico (0 : ℝ) 1).indicator h z‖ₑ =
              ∫⁻ z in dyadicIco ℓ k', ‖h z‖ₑ :=
            setLIntegral_congr_fun hmeas_k' fun z hz ↦ by
              rw [Set.indicator_of_mem (hsub_k' hz)]
          rw [hcongr, ← setLAverage_eq]
          exact havg_gt
        have hg_fin : ∫⁻ z : Fin 1 → ℝ, ‖unitLift h z‖ₑ ≠ ∞ := (integrable_unitLift hh).2.ne
        obtain ⟨q, hq, hℓ_le_q1, hsub_q⟩ :=
          TauCeti.exists_mem_calderonZygmundCubes_of_lt_setLAverage
            le_rfl (by simpa only [ENNReal.rpow_one] using hg_fin)
            (ne_of_gt (ENNReal.ofReal_pos.2 ht)) hcube_gt
        have hqp := unitCZCube_props hh ht_le hq
        have hs_le_ℓ : unitCZLevel q ≤ ℓ := by
          rw [hqp.2.2.1] at hℓ_le_q1; omega
        have hk'_sub_q : dyadicIco ℓ k' ⊆ unitCZInterval q := by
          intro z hz
          have hy : (fun _ : Fin 1 ↦ z) ∈
              TauCeti.dyadicCube (-(ℓ : ℤ)) (fun _ : Fin 1 ↦ (k' : ℤ)) := by
            rw [dyadicCube_finOne_eq, neg_neg, Set.mem_ofPred_eq, dyadicInterval1D_def]
            rw [dyadicIco_def] at hz
            simpa [zpow_neg, zpow_natCast, div_eq_mul_inv] using hz
          have hyq := hsub_q hy
          rw [dyadicCube_finOne_eq, hqp.2.2.1, neg_neg] at hyq
          rwa [hqp.2.2.2.2.2.2.1]
        refine Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩
        by_cases hfar : unitCZLevel q + p ≤ ℓ
        · left
          have hdiv_eq : k / 2 ^ (ℓ - unitCZLevel q) = k' / 2 ^ (ℓ - unitCZLevel q) := by
            dsimp only [k']
            have hlt_shift : 2 ^ (p - 1) < 2 ^ (ℓ - unitCZLevel q) :=
              Nat.pow_lt_pow_right one_lt_two (by omega)
            rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hlt_shift, Nat.xor_zero]
          have hsub_k : dyadicIco ℓ k ⊆ unitCZInterval q := by
            rw [unitCZInterval_def]
            have hpos_tot :
                (0 : ℝ) < (2 : ℝ) ^ unitCZLevel q * (2 : ℝ) ^ (ℓ - unitCZLevel q) := by
              positivity
            have hq_idx : unitCZIndex q = k' / 2 ^ (ℓ - unitCZLevel q) := by
              have hmid_mem : ((k' : ℝ) + 1 / 2) / (2 : ℝ) ^ ℓ ∈ dyadicIco ℓ k' := by
                rw [dyadicIco_def, Set.mem_Ico]
                refine ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
                  div_lt_div_of_pos_right (by linarith) (by positivity)⟩
              have hmem_q := hk'_sub_q hmid_mem
              rw [unitCZInterval_def, dyadicIco_def, Set.mem_Ico] at hmem_q
              have hpow_eq :
                  (2 : ℝ) ^ ℓ = (2 : ℝ) ^ unitCZLevel q * (2 : ℝ) ^ (ℓ - unitCZLevel q) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_eq, ← div_div] at hmem_q
              have h1' :
                  (unitCZIndex q : ℝ) * (2 : ℝ) ^ (ℓ - unitCZLevel q) ≤ (k' : ℝ) + 1 / 2 := by
                have h := mul_le_mul_of_nonneg_right hmem_q.1 hpos_tot.le
                field_simp at h
                linarith
              have h2' :
                  (k' : ℝ) + 1 / 2 <
                    ((unitCZIndex q : ℝ) + 1) * (2 : ℝ) ^ (ℓ - unitCZLevel q) := by
                have h := mul_lt_mul_of_pos_right hmem_q.2 hpos_tot
                field_simp at h
                linarith
              have hnat1 : unitCZIndex q * 2 ^ (ℓ - unitCZLevel q) ≤ k' := by
                have : ((unitCZIndex q * 2 ^ (ℓ - unitCZLevel q) : ℕ) : ℝ) < (k' : ℝ) + 1 := by
                  push_cast; linarith
                exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
              have hnat2 : k' ≤ unitCZIndex q * 2 ^ (ℓ - unitCZLevel q) +
                  2 ^ (ℓ - unitCZLevel q) - 1 := by
                have hlt : k' < (unitCZIndex q + 1) * 2 ^ (ℓ - unitCZLevel q) := by
                  have : (k' : ℝ) < (((unitCZIndex q + 1) * 2 ^ (ℓ - unitCZLevel q) : ℕ) : ℝ) := by
                    push_cast; linarith
                  exact_mod_cast this
                rw [Nat.add_mul, one_mul] at hlt
                have hpos_d : 1 ≤ 2 ^ (ℓ - unitCZLevel q) := Nat.one_le_two_pow
                omega
              exact ((Nat.div_eq_iff (Nat.two_pow_pos _)).2 ⟨hnat1, hnat2⟩).symm
            rw [hq_idx, ← hdiv_eq]
            intro z hz
            rw [dyadicIco_def, Set.mem_Ico] at hz ⊢
            have hpow_eq :
                (2 : ℝ) ^ ℓ = (2 : ℝ) ^ unitCZLevel q * (2 : ℝ) ^ (ℓ - unitCZLevel q) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow_eq] at hz
            have hdiv_le :
                ((k / 2 ^ (ℓ - unitCZLevel q) : ℕ) : ℝ) / (2 : ℝ) ^ unitCZLevel q ≤
                  (k : ℝ) / ((2 : ℝ) ^ unitCZLevel q * (2 : ℝ) ^ (ℓ - unitCZLevel q)) := by
              rw [div_le_div_iff₀ (by positivity) hpos_tot]
              have hnat : ((k / 2 ^ (ℓ - unitCZLevel q) : ℕ) : ℝ) *
                  (2 : ℝ) ^ (ℓ - unitCZLevel q) ≤ (k : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self k (2 ^ (ℓ - unitCZLevel q))
              nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ unitCZLevel q)]
            have hlt_div :
                ((k : ℝ) + 1) / ((2 : ℝ) ^ unitCZLevel q * (2 : ℝ) ^ (ℓ - unitCZLevel q)) ≤
                  (((k / 2 ^ (ℓ - unitCZLevel q) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ unitCZLevel q := by
              rw [div_le_div_iff₀ hpos_tot (by positivity)]
              have hnat : (k : ℝ) + 1 ≤
                  (((k / 2 ^ (ℓ - unitCZLevel q) + 1 : ℕ) : ℝ)) *
                    (2 : ℝ) ^ (ℓ - unitCZLevel q) := by
                have hle_nat :
                    k + 1 ≤ (k / 2 ^ (ℓ - unitCZLevel q) + 1) * 2 ^ (ℓ - unitCZLevel q) := by
                  rw [Nat.add_mul, one_mul]
                  exact Nat.lt_div_mul_add (Nat.two_pow_pos (ℓ - unitCZLevel q))
                exact_mod_cast hle_nat
              push_cast at hnat
              nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ unitCZLevel q)]
            exact ⟨hdiv_le.trans hz.1, hz.2.trans_le hlt_div⟩
          exact hsub_k (hblock_eq ▸ mem_dyadicBlock_self hxIco)
        · right
          let d : ℕ := ℓ - unitCZLevel q
          have hd_lt : d < p := by omega
          have hℓ_eq : unitCZLevel q + d = ℓ := by omega
          refine Set.mem_iUnion₂.2 ⟨d, Finset.mem_range.2 hd_lt, ?_⟩
          rw [Set.mem_preimage, hℓ_eq]
          apply hk'_sub_q
          have hx_in : x ∈ dyadicXor1D ℓ (2 ^ (p - 1)) ⁻¹' dyadicIco ℓ k' := by
            rw [preimage_dyadicXor1D_dyadicIco_two_pow hp hpℓ hk'_lt]
            have hk_inv : k' ^^^ 2 ^ (p - 1) = k := by
              dsimp only [k']
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            rw [hk_inv]
            exact hblock_eq ▸ mem_dyadicBlock_self hxIco
          exact hx_in
      have hmeas_cz : ∀ q : ℤ × (Fin 1 → ℤ), MeasurableSet (unitCZInterval q) := fun q ↦ by
        rw [unitCZInterval_def, dyadicIco_def]; exact measurableSet_Ico
      have hshell_vol :
          ∀ q ∈ C, volume (badShell q) ≤ ((p + 1 : ℕ) : ℝ≥0∞) * volume (unitCZInterval q) := by
        intro q _
        dsimp only [badShell]
        calc volume (unitCZInterval q ∪ ⋃ d ∈ Finset.range p,
              dyadicXor1D (unitCZLevel q + d) (2 ^ (p - 1)) ⁻¹' unitCZInterval q)
            ≤ volume (unitCZInterval q) +
                volume (⋃ d ∈ Finset.range p,
                  dyadicXor1D (unitCZLevel q + d) (2 ^ (p - 1)) ⁻¹' unitCZInterval q) :=
              measure_union_le _ _
          _ ≤ volume (unitCZInterval q) +
                ∑ d ∈ Finset.range p,
                  volume (dyadicXor1D (unitCZLevel q + d) (2 ^ (p - 1)) ⁻¹' unitCZInterval q) := by
              gcongr
              exact measure_biUnion_finset_le _ _
          _ = volume (unitCZInterval q) + ∑ _d ∈ Finset.range p, volume (unitCZInterval q) := by
              congr 1
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              exact (measurePreserving_dyadicXor1D (unitCZLevel q + d)
                (2 ^ (p - 1))).measure_preimage (hmeas_cz q).nullMeasurableSet
          _ = ((p + 1 : ℕ) : ℝ≥0∞) * volume (unitCZInterval q) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
              ring
      have hunion_vol : volume (⋃ q ∈ C, badShell q) ≤
          ((p + 1 : ℕ) : ℝ≥0∞) * volume (⋃ q ∈ C, unitCZInterval q) := by
        let : Countable C := hC_count.to_subtype
        have h1 : volume (⋃ q ∈ C, badShell q) ≤ ∑' q : C, volume (badShell q.val) := by
          rw [Set.biUnion_eq_iUnion]
          exact measure_iUnion_le fun q : C ↦ badShell q.val
        have h2 : ∑' q : C, volume (badShell q.val) ≤
            ∑' q : C, ((p + 1 : ℕ) : ℝ≥0∞) * volume (unitCZInterval q.val) :=
          tsum_le_tsum fun q ↦ hshell_vol q.val q.property
        have h3 : (∑' q : C, volume (unitCZInterval q.val)) = volume (⋃ q ∈ C, unitCZInterval q) :=
          (measure_biUnion hC_count (pairwiseDisjoint_unitCZInterval hh ht_le)
            (fun q _ ↦ hmeas_cz q)).symm
        rw [ENNReal.tsum_mul_left, h3] at h2
        exact h1.trans h2
      calc ENNReal.ofReal t *
              volume {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < walshShiftedDyadicMaximal p h x}
          ≤ ENNReal.ofReal t * volume (⋃ q ∈ C, badShell q) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_union) zero_le
        _ ≤ ENNReal.ofReal t * (((p + 1 : ℕ) : ℝ≥0∞) * volume (⋃ q ∈ C, unitCZInterval q)) :=
            mul_le_mul_of_nonneg_left hunion_vol zero_le
        _ = ((p + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal t * volume (⋃ q ∈ C, unitCZInterval q)) := by
            ring
        _ ≤ ((p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |h x|) :=
            mul_le_mul_of_nonneg_left (mul_volume_biUnion_unitCZInterval_le hh ht_le) zero_le
        _ = ((p + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by
            simp_rw [← ofReal_norm]
            rw [← ofReal_integral_eq_lintegral_ofReal hh.norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)]
            simp [Real.norm_eq_abs]

/-- Uniform weak-type `(1, 1)` inequality for `weightedWalshShiftedDyadicMaximal h` with explicit
constant `24`. -/
theorem mul_volume_weightedWalshShiftedDyadicMaximal_gt_le {h : ℝ → ℝ}
    (hh_meas : AEMeasurable h (volume.restrict (Set.Ico (0 : ℝ) 1)))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal t < weightedWalshShiftedDyadicMaximal h x} ≤
      ENNReal.ofReal 24 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by
  let w : ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (p + 1))
  have hw_sum : (∑' p : ℕ, w p) = 1 := by
    have hsum_real : HasSum (fun p : ℕ ↦ (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (p + 1)) 1 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_left ((1 / 3 : ℝ) * (3 / 4 : ℝ))
      convert hg using 1
      · ext p; rw [pow_succ']; ring
      · norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real.summable,
      hsum_real.tsum_eq, ENNReal.ofReal_one]
  let E : ℕ → Set ℝ := fun p ↦
    {x ∈ Set.Ico (0 : ℝ) 1 |
      ENNReal.ofReal ((1 / 3 : ℝ) * (3 / 2 : ℝ) ^ (p + 1) * t) <
        walshShiftedDyadicMaximal (p + 1) h x}
  have hsub :
      {x ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal t < weightedWalshShiftedDyadicMaximal h x} ⊆
        ⋃ p : ℕ, E p := by
    intro x hx
    rw [Set.mem_iUnion]
    by_contra! hall
    have hle_p : ∀ p : ℕ,
        ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ * walshShiftedDyadicMaximal (p + 1) h x ≤
          ENNReal.ofReal t * w p := fun p ↦ by
      have hp_not := hall p
      simp only [E, Set.mem_ofPred_eq, hx.1, true_and, not_lt] at hp_not
      have hw_eq : ENNReal.ofReal t * w p =
          ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ *
            ENNReal.ofReal ((1 / 3 : ℝ) * (3 / 2 : ℝ) ^ (p + 1) * t) := by
        dsimp only [w]
        rw [← ENNReal.ofReal_mul ht.le]
        have h2pow : ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ (p + 1))⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]
        rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h34 : (3 / 4 : ℝ) ^ (p + 1) = ((2 : ℝ) ^ (p + 1))⁻¹ * (3 / 2 : ℝ) ^ (p + 1) := by
          rw [← inv_pow, ← mul_pow]; norm_num
        rw [h34]; ring
      rw [hw_eq]
      exact mul_le_mul_of_nonneg_left hp_not zero_le
    have hsum_le : weightedWalshShiftedDyadicMaximal h x ≤ ENNReal.ofReal t := by
      rw [weightedWalshShiftedDyadicMaximal_def]
      calc ∑' p : ℕ, ((2 : ℝ≥0∞) ^ (p + 1))⁻¹ * walshShiftedDyadicMaximal (p + 1) h x
          ≤ ∑' p : ℕ, ENNReal.ofReal t * w p := tsum_le_tsum hle_p
        _ = ENNReal.ofReal t * ∑' p : ℕ, w p := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal t := by rw [hw_sum, mul_one]
    exact not_lt_of_ge hsum_le hx.2
  have hterm_vol : ∀ p : ℕ, ENNReal.ofReal t * volume (E p) ≤
      ENNReal.ofReal (3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1)) *
        ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := fun p ↦ by
    let tp : ℝ := (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ (p + 1) * t
    have htp_pos : 0 < tp := by positivity
    have hind := mul_volume_walshShiftedDyadicMaximal_gt_le (Nat.succ_le_succ (Nat.zero_le p))
      hh_meas htp_pos
    have ht_eq : ENNReal.ofReal t =
        ENNReal.ofReal (3 * (2 / 3 : ℝ) ^ (p + 1)) * ENNReal.ofReal tp := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [tp]
      have hmul : (2 / 3 : ℝ) ^ (p + 1) * (3 / 2 : ℝ) ^ (p + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc t = 1 * t := (one_mul t).symm
        _ = (3 * (1 / 3 : ℝ)) * ((2 / 3 : ℝ) ^ (p + 1) * (3 / 2 : ℝ) ^ (p + 1)) * t := by
            rw [hmul]; norm_num
        _ = 3 * (2 / 3 : ℝ) ^ (p + 1) * ((1 / 3 : ℝ) * (3 / 2 : ℝ) ^ (p + 1) * t) := by ring
    calc ENNReal.ofReal t * volume (E p)
        = ENNReal.ofReal (3 * (2 / 3 : ℝ) ^ (p + 1)) * (ENNReal.ofReal tp * volume (E p)) := by
            rw [ht_eq, mul_assoc]
      _ ≤ ENNReal.ofReal (3 * (2 / 3 : ℝ) ^ (p + 1)) *
            (((p + 1 + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ) :=
          mul_le_mul_of_nonneg_left hind zero_le
      _ = ENNReal.ofReal (3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1)) *
            ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by
          rw [← mul_assoc]
          congr 1
          have hcast : ((p + 1 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((p + 2 : ℕ) : ℝ) := by
            rw [ENNReal.ofReal_natCast]
          rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hconst_sum :
      (∑' p : ℕ, ENNReal.ofReal (3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1))) =
        ENNReal.ofReal 24 := by
    have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
    have hs0 := hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    have hcomb := (hs1.add (hs0.mul_left 2)).mul_left (3 * (2 / 3 : ℝ))
    have hsum24 : HasSum (fun p : ℕ ↦ 3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1)) 24 := by
      convert hcomb using 1
      · ext p; push_cast; rw [pow_succ']; ring
      · norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum24.summable, hsum24.tsum_eq]
  calc ENNReal.ofReal t *
          volume {x ∈ Set.Ico (0 : ℝ) 1 |
            ENNReal.ofReal t < weightedWalshShiftedDyadicMaximal h x}
      ≤ ENNReal.ofReal t * volume (⋃ p : ℕ, E p) :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ ≤ ENNReal.ofReal t * ∑' p : ℕ, volume (E p) :=
        mul_le_mul_of_nonneg_left (measure_iUnion_le E) zero_le
    _ = ∑' p : ℕ, ENNReal.ofReal t * volume (E p) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : ℕ, ENNReal.ofReal (3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1)) *
          ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := tsum_le_tsum hterm_vol
    _ = (∑' p : ℕ, ENNReal.ofReal (3 * ((p + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (p + 1))) *
          ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal 24 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖h y‖ₑ := by rw [hconst_sum]

end ShiftedDyadicMaximal

end MeasureTheory
