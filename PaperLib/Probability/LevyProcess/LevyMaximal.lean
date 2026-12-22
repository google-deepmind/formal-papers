/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.LevyProcess.TwoSidedExit
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Moments and Ottaviani's Maximal Inequality for Lévy Processes

Develops càdlàg path bounds, rational-time future-increment stationarity, exponential-moment
factorization, Ottaviani's maximal inequality on $[0, 1]$, and running-supremum integrability
for real càdlàg Lévy processes under standard Lean axioms.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal NNRat ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Càdlàg Path Bounds and Rational-Time Shift Stationarity -/

section CadlagAndShift

/-- Right-continuity on `[t, ∞)` at `t ≥ 0` for a real càdlàg path on `[0, ∞)`. -/
theorem continuousWithinAt_Ici_of_isCadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Set.Ici t) t := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s)
      (Set.Ici (Real.toNNReal t)) (Real.toNNReal t) :=
    (Set.Ioi_union_left (a := Real.toNNReal t)).symm ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

/-- Boundedness above and below on `[0, t]` (`t ≥ 0`) for a real càdlàg path on `[0, ∞)`. -/
theorem isCadlag_bdd_Icc {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : BddAbove (f '' Set.Icc 0 t) ∧ BddBelow (f '' Set.Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ f (s : ℝ)) '' Set.Icc 0 ⟨t, ht⟩ = f '' Set.Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private def dyadicRight (s : ℝ) (k : ℕ) : ℝ := ((⌊(2 : ℝ) ^ k * s⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k

private lemma dyadicRight_gt (s : ℝ) (k : ℕ) : s < dyadicRight s k := by
  rw [dyadicRight, lt_div_iff₀ (by positivity), mul_comm s]; exact Nat.lt_floor_add_one _

private lemma dyadicRight_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    dyadicRight s k ≤ 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dyadicRight, div_le_one h2k]
  exact_mod_cast (Nat.floor_lt (mul_nonneg h2k.le hs0)).mpr
    ((mul_lt_mul_of_pos_left hs1 h2k).trans_eq (by push_cast; ring))

private lemma tendsto_dyadicRight {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (dyadicRight s) atTop (𝓝[Set.Ici s] s) := by
  have hle (k : ℕ) : dyadicRight s k ≤ s + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc dyadicRight s k = (⌊(2 : ℝ) ^ k * s⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [dyadicRight, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * s) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = s + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add s)
    (fun k ↦ (dyadicRight_gt s k).le) hle, Eventually.of_forall fun k ↦ (dyadicRight_gt s k).le⟩

/-- Stationarity of the shifted càdlàg Lévy process restricted to `ℚ≥0` coordinates. -/
theorem identDistrib_future_nnrat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {T : ℝ} (hT : 0 ≤ T) :
    IdentDistrib (fun ω (q : ℚ≥0) ↦ ξ (T + (q : ℝ)) ω - ξ T ω)
      (fun ω (q : ℚ≥0) ↦ ξ (q : ℝ) ω) P P := by
  have hP := hξ.isProbabilityMeasure
  let X_T : Ω → (ℚ≥0 → ℝ) := fun ω q ↦ ξ (T + (q : ℝ)) ω - ξ T ω
  let X_0 : Ω → (ℚ≥0 → ℝ) := fun ω q ↦ ξ (q : ℝ) ω
  have hmT : Measurable X_T := Measurable.of_eval fun q ↦
    (hξ.measurable_eval (add_nonneg hT (NNRat.cast_nonneg q))).sub (hξ.measurable_eval hT)
  have hm0 : Measurable X_0 := Measurable.of_eval fun q ↦ hξ.measurable_eval (NNRat.cast_nonneg q)
  refine ⟨hmT.aemeasurable, hm0.aemeasurable, ext_of_generate_finite
    (squareCylinders fun _ : ℚ≥0 ↦ {s : Set ℝ | MeasurableSet s}) generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ mem_ofPred_eq.mpr
      ((mem_ofPred_eq.mp hs).inter (mem_ofPred_eq.mp ht))) (by simp)) ?_ (by simp)⟩
  rintro _ ⟨I, s, hs, rfl⟩
  let J : Finset ℝ≥0 := I.image (fun q : ℚ≥0 ↦ (q : ℝ≥0))
  let proj : (ℚ≥0 → ℝ) → (I → ℝ) := fun f i ↦ f i.val
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hidJ := (hξ.identDistrib_future_fin hT J).comp (Measurable.of_eval fun (i : I) ↦
    measurable_pi_apply (⟨(i.val : ℝ≥0), Finset.mem_image_of_mem _ i.property⟩ : J))
  have hrect : MeasurableSet (Set.pi (Set.univ : Set I) fun i : I ↦ s i.val) :=
    MeasurableSet.univ_pi fun i ↦ hs i.val (Set.mem_univ _)
  rw [show Set.pi (I : Set ℚ≥0) s = proj ⁻¹' (Set.pi (Set.univ : Set I) fun i : I ↦ s i.val) from
      by ext f; simp [proj],
    Measure.map_apply hmT (hproj hrect), Measure.map_apply hm0 (hproj hrect),
    ← Set.preimage_comp, ← Set.preimage_comp,
    ← Measure.map_apply (hproj.comp hmT) hrect, ← Measure.map_apply (hproj.comp hm0) hrect]
  exact congrArg (· (Set.pi Set.univ fun i : I ↦ s i.val)) hidJ.map_eq

end CadlagAndShift

/-! ### Section 2: Exponential Moments and Ottaviani's Maximal Inequality -/

section ExponentialMomentsAndOttaviani

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

private lemma integrable_left_of_integrable_add [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hadd : Integrable (fun ω ↦ X ω + Y ω) P) : Integrable X P := by
  have hex : ∃ M : ℕ, P {ω | |Y ω| ≤ (M : ℝ)} ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : P Set.univ = 0 :=
      (show (Set.univ : Set Ω) = ⋃ M : ℕ, {ω | |Y ω| ≤ (M : ℝ)} from by
        ext ω; simp [exists_nat_ge]).symm ▸ measure_iUnion_null hall
    simp at h0
  obtain ⟨M, hM0⟩ := hex
  let A : Set Ω := {ω | |Y ω| ≤ (M : ℝ)}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp hY) measurable_const
  have hindA : IndepFun (A.indicator (fun _ ↦ (1 : ℝ≥0∞))) (fun ω ↦ ‖X ω‖ₑ) P := by
    rw [show A.indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        (fun y : ℝ ↦ (Set.Iic (M : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) |y|) ∘ Y from by
      ext ω; by_cases hω : |Y ω| ≤ (M : ℝ) <;> simp [A, hω]]
    exact hind.symm.comp
      ((measurable_const.indicator measurableSet_Iic).comp continuous_abs.measurable)
      measurable_eNorm
  have hmul : P A * ∫⁻ ω, ‖X ω‖ₑ ∂P =
      ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ‖X ω‖ₑ ∂P := by
    symm
    refine (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (measurable_const.indicator hA) (measurable_eNorm.comp hX) hindA).trans ?_
    rw [lintegral_indicator hA, setLIntegral_one]; rfl
  have hle : ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ‖X ω‖ₑ ∂P ≤
      (∫⁻ ω, ‖X ω + Y ω‖ₑ ∂P) + ENNReal.ofReal (M : ℝ) := by
    calc ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ‖X ω‖ₑ ∂P
        ≤ ∫⁻ ω, (‖X ω + Y ω‖ₑ + ENNReal.ofReal (M : ℝ)) ∂P := lintegral_mono fun ω ↦ by
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, one_mul, Real.eNorm_eq_ofReal_abs,
              Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
            have htri := abs_add_le (X ω + Y ω) (-Y ω)
            rw [add_neg_cancel_right, abs_neg] at htri
            exact ENNReal.ofReal_le_ofReal (by linarith [htri, show |Y ω| ≤ (M : ℝ) from hω])
          · simp [Set.indicator_of_notMem hω]
      _ = (∫⁻ ω, ‖X ω + Y ω‖ₑ ∂P) + ENNReal.ofReal (M : ℝ) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ⟨hX.aestronglyMeasurable, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  rw [htop, ENNReal.mul_top hM0] at hmul
  exact lt_irrefl ⊤
    ((hmul ▸ hle).trans_lt (ENNReal.add_lt_top.mpr ⟨hadd.2, ENNReal.ofReal_lt_top⟩))

private lemma integrable_exp_mul_rat (hξ : IsLevyProcess P ξ) {q : ℝ}
    (hq : Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P) (m n : ℕ) (hn : 0 < n) :
    Integrable (fun ω ↦ Real.exp (q * ξ ((m : ℝ) / (n : ℝ)) ω)) P ∧
      ∫ ω, Real.exp (q * ξ ((m : ℝ) / (n : ℝ)) ω) ∂P =
        Real.exp (((m : ℝ) / (n : ℝ)) * cgf (ξ 1) P q) := by
  have hP := hξ.isProbabilityMeasure
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let Δ (j : ℕ) (ω : Ω) : ℝ := ξ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) ω - ξ ((j : ℝ) / (n : ℝ)) ω
  have hΔ_meas (j : ℕ) : Measurable (Δ j) :=
    (hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (by positivity))
  have ht_mono : Monotone (fun j : ℕ ↦ (⟨(j : ℝ) / (n : ℝ), by positivity⟩ : ℝ≥0)) :=
    fun _ _ hij ↦ Nonneg.mk_le_mk.mpr (by gcongr)
  have hΔ_ind : iIndepFun Δ P := by
    convert hξ.hasIndepIncrements.nat ht_mono using 2 with j
    ext ω; simp [Δ, Nat.cast_add, Nat.cast_one]; rfl
  have hΔ_id (j : ℕ) : IdentDistrib (Δ j) (ξ (1 / (n : ℝ))) P P := by
    have hsub := hξ.identDistrib_sub (s := (j : ℝ) / n) (t := ((j + 1 : ℕ) : ℝ) / n)
      (by positivity) (by gcongr; exact_mod_cast Nat.le_succ j)
    rwa [show ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n by push_cast; ring] at hsub
  have hsum (k : ℕ) (ω : Ω) : ∑ j ∈ Finset.range k, Δ j ω = ξ ((k : ℝ) / (n : ℝ)) ω := by
    simpa [Δ, hξ.zero_apply ω] using Finset.sum_range_sub (fun j : ℕ ↦ ξ ((j : ℝ) / (n : ℝ)) ω) k
  have hm_exp : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (q * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hn_int : Integrable (fun ω ↦ Real.exp (q * ξ (1 / (n : ℝ)) ω)) P := by
    have h1_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (q * ξ 1 ω))) =
        fun ω ↦ ∏ j ∈ Finset.range n, ENNReal.ofReal (Real.exp (q * Δ j ω)) := by
      ext ω
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.mul_sum, hsum n ω, div_self hn_ne]
    have hL : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ 1 ω)) ∂P < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hlint (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * Δ j ω)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ (1 / (n : ℝ)) ω)) ∂P :=
      ((hΔ_id j).comp hm_exp).lintegral_eq
    rw [h1_eq, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
      (fun j ω ↦ ENNReal.ofReal (Real.exp (q * Δ j ω)))
      (hΔ_ind.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (q * x))) (fun _ ↦ hm_exp))
      (fun j ↦ hm_exp.comp (hΔ_meas j))] at hL
    simp_rw [hlint, Finset.prod_const, Finset.card_range] at hL
    have hlt : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ (1 / (n : ℝ)) ω)) ∂P < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.top_pow hn.ne'] at hL; exact lt_irrefl ⊤ hL
    exact ⟨(Real.continuous_exp.measurable.comp
      (measurable_const.mul (hξ.measurable_eval (by positivity)))).aestronglyMeasurable,
      (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le).trans_lt hlt⟩
  have hΔ_int (j : ℕ) : Integrable (fun ω ↦ Real.exp (q * Δ j ω)) P :=
    ((hΔ_id j).comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).integrable_iff.mpr hn_int
  have hk_int (k : ℕ) : Integrable (fun ω ↦ Real.exp (q * ξ ((k : ℝ) / (n : ℝ)) ω)) P := by
    rw [show (fun ω ↦ Real.exp (q * ξ ((k : ℝ) / (n : ℝ)) ω)) =
        fun ω ↦ Real.exp (q * (∑ j ∈ Finset.range k, Δ j) ω) from by
      ext ω; simp only [Finset.sum_apply, hsum k ω]]
    exact hΔ_ind.integrable_exp_mul_sum hΔ_meas (fun j _ ↦ hΔ_int j)
  have hk_mgf (k : ℕ) :
      ∫ ω, Real.exp (q * ξ ((k : ℝ) / (n : ℝ)) ω) ∂P =
        (∫ ω, Real.exp (q * ξ (1 / (n : ℝ)) ω) ∂P) ^ k := by
    change mgf (ξ ((k : ℝ) / (n : ℝ))) P q = (mgf (ξ (1 / (n : ℝ))) P q) ^ k
    rw [show ξ ((k : ℝ) / (n : ℝ)) = ∑ j ∈ Finset.range k, Δ j from
      funext fun ω ↦ by simp only [Finset.sum_apply, hsum k ω]]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hm := mgf_sum_of_identDistrib hΔ_meas hΔ_ind
        (fun i _ j _ ↦ (hΔ_id i).trans (hΔ_id j).symm)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) q
      rwa [Finset.card_range, mgf_congr_of_identDistrib _ _ (hΔ_id 0)] at hm
  have h1n_pos : 0 < ∫ ω, Real.exp (q * ξ (1 / (n : ℝ)) ω) ∂P := mgf_pos hn_int
  have hn_mgf := hk_mgf n
  rw [div_self hn_ne] at hn_mgf
  have hlog : Real.log (∫ ω, Real.exp (q * ξ (1 / (n : ℝ)) ω) ∂P) =
      (1 / (n : ℝ)) * cgf (ξ 1) P q := by
    have h1 := congrArg (fun x ↦ (1 / (n : ℝ)) * Real.log x) hn_mgf
    rw [Real.log_pow, ← mul_assoc, one_div_mul_cancel hn_ne, one_mul] at h1
    exact h1.symm
  refine ⟨hk_int m, ?_⟩
  rw [hk_mgf m, show ∫ ω, Real.exp (q * ξ (1 / (n : ℝ)) ω) ∂P =
      Real.exp ((1 / (n : ℝ)) * cgf (ξ 1) P q) from by rw [← hlog, Real.exp_log h1n_pos],
    ← Real.exp_natCast_mul]
  congr 1; ring

private lemma integrable_exp_mul_of_one (hξ : IsLevyProcess P ξ) {q : ℝ}
    (hq : Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (q * ξ t ω)) P ∧
      ∫ ω, Real.exp (q * ξ t ω) ∂P = Real.exp (t * cgf (ξ 1) P q) := by
  have hP := hξ.isProbabilityMeasure
  have hle (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun ω ↦ Real.exp (q * ξ s ω)) P ∧
        ∫ ω, Real.exp (q * ξ s ω) ∂P ≤ Real.exp (s * cgf (ξ 1) P q) := by
    have hr_lim := tendsto_dyadicRight hs
    have hpt (ω : Ω) :
        Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (q * ξ (dyadicRight s k) ω))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (q * ξ s ω)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul ((continuousWithinAt_Ici_of_isCadlag (f := fun u ↦ ξ u ω)
          (hξ.isCadlag ω) hs).tendsto.comp hr_lim)))
    have hfatou : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ s ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (s * cgf (ξ 1) P q)) := by
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ s ω)) ∂P
          = ∫⁻ ω, liminf (fun k ↦
              ENNReal.ofReal (Real.exp (q * ξ (dyadicRight s k) ω))) atTop ∂P :=
            lintegral_congr fun ω ↦ (hpt ω).liminf_eq.symm
        _ ≤ liminf (fun k ↦
              ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ (dyadicRight s k) ω)) ∂P) atTop :=
            lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul (hξ.measurable_eval (hs.trans (dyadicRight_gt s k).le))))
        _ = ENNReal.ofReal (Real.exp (s * cgf (ξ 1) P q)) := by
            have heq_int (k : ℕ) :
                ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ (dyadicRight s k) ω)) ∂P =
                  ENNReal.ofReal (Real.exp (dyadicRight s k * cgf (ξ 1) P q)) := by
              have hhk :=
                integrable_exp_mul_rat hξ hq (⌊(2 : ℝ) ^ k * s⌋₊ + 1) (2 ^ k) (by positivity)
              simp only [dyadicRight]
              rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using hhk.1)
                  (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
              simpa using congrArg ENNReal.ofReal hhk.2
            simp_rw [heq_int]
            exact ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
              ((tendsto_nhdsWithin_iff.mp hr_lim).1.mul_const _))).liminf_eq
    have hints : Integrable (fun ω ↦ Real.exp (q * ξ s ω)) P :=
      ⟨(Real.continuous_exp.measurable.comp
          (measurable_const.mul (hξ.measurable_eval hs))).aestronglyMeasurable,
        (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le).trans_lt
          (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hints
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hfatou
    exact ⟨hints, (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hfatou⟩
  obtain ⟨ht_int, ht_le⟩ := hle t ht
  let N : ℕ := ⌈t⌉₊
  have hN : t ≤ (N : ℝ) := Nat.le_ceil t
  obtain ⟨hs_int, hs_le⟩ := hle ((N : ℝ) - t) (sub_nonneg.mpr hN)
  have hN_mgf := (integrable_exp_mul_rat hξ hq N 1 zero_lt_one).2
  simp only [Nat.cast_one, div_one] at hN_mgf
  have hind : ξ t ⟂ᵢ[P] (fun ω ↦ ξ (N : ℝ) ω - ξ t ω) :=
    hξ.hasIndepIncrements.indepFun_eval_sub (r := ⟨0, le_rfl⟩) (s := ⟨t, ht⟩)
      (t := ⟨N, ht.trans hN⟩) ht hN (ae_of_all _ hξ.zero_apply)
  have hid := hξ.identDistrib_sub ht hN
  have hs_sub_int : Integrable (fun ω ↦ Real.exp (q * (ξ (N : ℝ) ω - ξ t ω))) P :=
    (hid.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).integrable_iff.mpr hs_int
  have hsplit : mgf (ξ (N : ℝ)) P q = mgf (ξ t) P q * mgf (ξ ((N : ℝ) - t)) P q := by
    rw [show ξ (N : ℝ) = ξ t + (fun ω ↦ ξ (N : ℝ) ω - ξ t ω) from by ext ω; simp,
      hind.mgf_add ht_int.aestronglyMeasurable hs_sub_int.aestronglyMeasurable,
      mgf_congr_of_identDistrib _ _ hid]
  refine ⟨ht_int, le_antisymm ht_le ?_⟩
  by_contra hlt; push Not at hlt
  have hprod : mgf (ξ t) P q * mgf (ξ ((N : ℝ) - t)) P q <
      Real.exp (t * cgf (ξ 1) P q) * Real.exp (((N : ℝ) - t) * cgf (ξ 1) P q) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hs_le (mgf_pos ht_int).le (Real.exp_pos _)
  change mgf (ξ t) P q * mgf (ξ ((N : ℝ) - t)) P q < _ at hprod
  rw [← hsplit, ← Real.exp_add,
    show t * cgf (ξ 1) P q + ((N : ℝ) - t) * cgf (ξ 1) P q = (N : ℝ) * cgf (ξ 1) P q by ring]
    at hprod
  exact lt_irrefl _ (hN_mgf ▸ hprod)

/-- If `ξ 1` has finite exponential moments of all orders `q ≥ 0`, then `exp (q * ξ t)` is
integrable for all `t ≥ 0` and `q ≥ 0`. -/
theorem integrable_exp_mul_of_nonneg (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    Integrable (fun ω ↦ Real.exp (q * ξ t ω)) P :=
  (integrable_exp_mul_of_one hξ (hexp q hq) ht).1

/-- Exponential moment formula `𝔼[exp (q * ξ t)] = exp (t * cgf (ξ 1) P q)` for `t, q ≥ 0`. -/
theorem integral_exp_mul_eq_exp_mul_cgf (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    ∫ ω, Real.exp (q * ξ t ω) ∂P = Real.exp (t * cgf (ξ 1) P q) :=
  (integrable_exp_mul_of_one hξ (hexp q hq) ht).2

private lemma exists_bound_Icc_zero_one (hξ : IsLevyProcess P ξ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, P {ω | M₀ < |ξ s ω|} ≤ ENNReal.ofReal (1 / 2) := by
  have hP := hξ.isProbabilityMeasure
  have hloc (t : ℝ) : ∃ δ > 0, ∃ M : ℕ,
      (∀ _ : t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ici (0 : ℝ) ∩ Metric.ball t δ,
        P {ω | 1 < |ξ s ω - ξ t ω|} ≤ ENNReal.ofReal (1 / 4)) ∧
      (∀ _ : t ∈ Set.Icc (0 : ℝ) 1, P {ω | (M : ℝ) < |ξ t ω|} ≤ ENNReal.ofReal (1 / 4)) := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have h1 := (hξ.tendsto_measure_norm_sub_gt ht.1 zero_lt_one).eventually
        (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
      have hinter : ⋂ M : ℕ, {ω | (M : ℝ) < |ξ t ω|} = ∅ := by ext ω; simp [exists_nat_ge]
      have hlim : Tendsto (fun M : ℕ ↦ P {ω | (M : ℝ) < |ξ t ω|}) atTop (𝓝 0) := by
        simpa [Function.comp_def, hinter] using tendsto_measure_iInter_atTop (μ := P)
          (fun M ↦ (measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hξ.measurable_eval ht.1))).nullMeasurableSet)
          (fun _ _ hij ω (hω : _ < _) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hij) hω)
          ⟨0, measure_ne_top P _⟩
      obtain ⟨M, hM⟩ := (hlim.eventually
        (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)))).exists
      exact ⟨δ, hδ, M, fun _ s hs ↦ by simpa [Real.norm_eq_abs] using hball ⟨hs.2, hs.1⟩,
        fun _ ↦ hM⟩
    · exact ⟨1, zero_lt_one, 0, fun h ↦ absurd h ht, fun h ↦ absurd h ht⟩
  choose δ hδ M hball hM using hloc
  obtain ⟨F, hFI, hF⟩ := isCompact_Icc.elim_nhds_subcover (fun t ↦ Metric.ball t (δ t))
    (fun t _ ↦ Metric.ball_mem_nhds _ (hδ t))
  let M₀ : ℝ := 1 + ((F.sup M : ℕ) : ℝ)
  refine ⟨M₀, by positivity, fun s hs ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF hs) with ⟨t, htF, hst⟩
  have hsub : {ω | M₀ < |ξ s ω|} ⊆
      {ω | 1 < |ξ s ω - ξ t ω|} ∪ {ω | (M t : ℝ) < |ξ t ω|} := fun ω (hω : M₀ < |ξ s ω|) ↦ by
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    have hMle : (M t : ℝ) ≤ ((F.sup M : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup htF
    have htri := abs_add_le (ξ s ω - ξ t ω) (ξ t ω)
    rw [sub_add_cancel] at htri
    linarith [hω, hMle, htri, not_lt.mp (show ¬(1 < |ξ s ω - ξ t ω|) from hnot.1),
      not_lt.mp (show ¬((M t : ℝ) < |ξ t ω|) from hnot.2)]
  calc P {ω | M₀ < |ξ s ω|}
      ≤ P {ω | 1 < |ξ s ω - ξ t ω|} + P {ω | (M t : ℝ) < |ξ t ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
        add_le_add (hball t (hFI t htF) s ⟨hs.1, hst⟩) (hM t (hFI t htF))
    _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma lt_sSup_Icc_zero_one_iff_dyadic {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (c : ℝ) :
    c < sSup ((fun s ↦ f s) '' Set.Icc 0 1) ↔
      ∃ m : ℕ, c < Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (2 ^ m + 1) ↦ f ((k.val : ℝ) / (2 : ℝ) ^ m)) := by
  let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 : ℝ) ^ m
  have hg_mem (m : ℕ) (k : Fin (2 ^ m + 1)) : g m k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt) (by positivity)⟩
  have hbdd := (isCadlag_bdd_Icc hf zero_le_one).1
  constructor
  · intro hlt
    have hne : ((fun s ↦ f s) '' Set.Icc 0 1).Nonempty :=
      ⟨f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hls⟩ := exists_lt_of_lt_csSup hne hlt
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact ⟨0, (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
        ⟨(1 : Fin (2 ^ 0 + 1)), Finset.mem_univ _, by simpa [g] using hls⟩⟩
    · obtain ⟨δ, hδ, hrc⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_of_isCadlag hf hs.1) (f s - c) (sub_pos.mpr hls)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / min (1 - s) δ)
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hlt_m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have hm_pos : 0 < min (1 - s) δ := lt_min (sub_pos.mpr hs1) hδ
      have hstep : 1 / (2 : ℝ) ^ m < min (1 - s) δ :=
        (div_lt_iff₀ h2m).mpr <| by nlinarith [(div_lt_iff₀ hm_pos).mp hm, hm_pos]
      let k : ℕ := ⌊(2 : ℝ) ^ m * s⌋₊ + 1
      have hk_gt : s < (k : ℝ) / (2 : ℝ) ^ m := by
        simpa [k, dyadicRight, Nat.cast_add, Nat.cast_one] using dyadicRight_gt s m
      have hk_le_add : (k : ℝ) / (2 : ℝ) ^ m ≤ s + 1 / (2 : ℝ) ^ m := by
        have hfl : (⌊(2 : ℝ) ^ m * s⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * s :=
          Nat.floor_le (mul_nonneg h2m.le hs.1)
        calc (k : ℝ) / (2 : ℝ) ^ m = (⌊(2 : ℝ) ^ m * s⌋₊ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by
              simp only [k, Nat.cast_add, Nat.cast_one]; ring
          _ ≤ ((2 : ℝ) ^ m * s) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by gcongr
          _ = s + 1 / (2 : ℝ) ^ m := by field_simp
      have hk_le : k ≤ 2 ^ m := Nat.le_of_lt (by
        exact_mod_cast (div_lt_one h2m).mp
          (show (k : ℝ) / (2 : ℝ) ^ m < 1 by linarith [hk_le_add, hstep, min_le_left (1 - s) δ]))
      have hdist := hrc hk_gt.le (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk_gt)]
        linarith [hk_le_add, hstep, min_le_right (1 - s) δ])
      rw [Real.dist_eq] at hdist
      exact ⟨m, (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
        ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, Finset.mem_univ _, by linarith [(abs_lt.mp hdist).1]⟩⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, _, hk⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hm
    exact hk.trans_le (le_csSup hbdd (Set.mem_image_of_mem _ (hg_mem m k)))

/-- **Ottaviani's maximal inequality** on `[0, 1]` for a real càdlàg Lévy process. -/
theorem ottaviani_sSup_Icc_zero_one (hξ : IsLevyProcess P ξ) {M₀ : ℝ}
    (hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1, P {ω | M₀ < |ξ s ω|} ≤ ENNReal.ofReal (1 / 2))
    (lam : ℝ) :
    P {ω | lam + M₀ < sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)} ≤
      2 * P {ω | lam < ξ 1 ω} := by
  have hP := hξ.isProbabilityMeasure
  let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 : ℝ) ^ m
  have hg_mem (m : ℕ) (k : Fin (2 ^ m + 1)) : g m k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt) (by positivity)⟩
  have hdisc (m : ℕ) :
      P {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)} ≤
        2 * P {ω | lam < ξ 1 ω} := by
    let E (j : Fin (2 ^ m + 1)) : Set Ω :=
      {ω | lam + M₀ < ξ (g m j) ω ∧ ∀ i : Fin (2 ^ m + 1), i < j → ξ (g m i) ω ≤ lam + M₀}
    have hE_meas (j : Fin (2 ^ m + 1)) : MeasurableSet (E j) := by
      rw [show E j = {ω | lam + M₀ < ξ (g m j) ω} ∩
          ⋂ i : Fin (2 ^ m + 1), ⋂ (_ : i < j), {ω | ξ (g m i) ω ≤ lam + M₀} by
        ext ω; simp [E]]
      exact (measurableSet_lt measurable_const (hξ.measurable_eval (hg_mem m j).1)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (hξ.measurable_eval (hg_mem m i).1) measurable_const)
    have hE_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin (2 ^ m + 1))) E := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun _ hωi hωj ↦ by
        rcases lt_or_gt_of_ne hij with h | h
        · exact absurd hωi.1 (not_lt.mpr (hωj.2 i h))
        · exact absurd hωj.1 (not_lt.mpr (hωi.2 j h))
    have hE_union :
        {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)} =
          ⋃ j : Fin (2 ^ m + 1), E j := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff Finset.univ_nonempty,
        Finset.mem_univ, true_and, Set.mem_iUnion, E]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj, _⟩ ↦ ⟨j, hj⟩⟩
      classical
      let S := Finset.univ.filter fun k : Fin (2 ^ m + 1) ↦ lam + M₀ < ξ (g m k) ω
      have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun i hij ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) hij
    let tail (j : Fin (2 ^ m + 1)) : Set Ω := {ω | |ξ 1 ω - ξ (g m j) ω| ≤ M₀}
    have htail_meas (j : Fin (2 ^ m + 1)) : MeasurableSet (tail j) :=
      measurableSet_le (continuous_abs.measurable.comp ((hξ.measurable_eval zero_le_one).sub
        (hξ.measurable_eval (hg_mem m j).1))) measurable_const
    have hE_indep (j : Fin (2 ^ m + 1)) : P (E j ∩ tail j) = P (E j) * P (tail j) := by
      let S₁ : Set (Set.Icc (0 : ℝ) (g m j) → ℝ) :=
        {f | lam + M₀ < f ⟨g m j, (hg_mem m j).1, le_rfl⟩ ∧
          ∀ i : Fin (2 ^ m + 1), (hij : i < j) →
            f ⟨g m i, (hg_mem m i).1, by
              have : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij.le
              dsimp [g]; gcongr⟩ ≤ lam + M₀}
      have hS₁ : MeasurableSet S₁ := by
        rw [show S₁ = {f : Set.Icc (0 : ℝ) (g m j) → ℝ |
              lam + M₀ < f ⟨g m j, (hg_mem m j).1, le_rfl⟩} ∩
            ⋂ i : Fin (2 ^ m + 1), ⋂ (hij : i < j),
              {f | f ⟨g m i, (hg_mem m i).1, by
                have : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij.le
                dsimp [g]; gcongr⟩ ≤ lam + M₀} by ext f; simp [S₁]]
        exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
          (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
            measurableSet_le (measurable_pi_apply _) measurable_const)
      let t_rem : ℝ≥0 := ⟨1 - g m j, sub_nonneg.mpr (hg_mem m j).2⟩
      let S₂ : Set (ℝ≥0 → ℝ) := {f | |f t_rem| ≤ M₀}
      have hS₂ : MeasurableSet S₂ :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply t_rem))
          measurable_const
      rw [show E j = (fun ω (s : Set.Icc (0 : ℝ) (g m j)) ↦ ξ s.val ω) ⁻¹' S₁ from rfl,
        show tail j = (fun ω (s : ℝ≥0) ↦ ξ (g m j + s) ω - ξ (g m j) ω) ⁻¹' S₂ from by
          ext ω; simp only [tail, S₂, Set.mem_preimage, Set.mem_ofPred_eq]
          rw [show (t_rem : ℝ) = 1 - g m j from rfl, add_sub_cancel]]
      exact (hξ.indepFun_past_future (hg_mem m j).1).measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
    have htail_ge (j : Fin (2 ^ m + 1)) : ENNReal.ofReal (1 / 2) ≤ P (tail j) := by
      have hS : MeasurableSet {x : ℝ | |x| ≤ M₀} :=
        measurableSet_le continuous_abs.measurable measurable_const
      have hm_diff : Measurable (fun ω ↦ ξ 1 ω - ξ (g m j) ω) :=
        (hξ.measurable_eval zero_le_one).sub (hξ.measurable_eval (hg_mem m j).1)
      have hmap : P (tail j) = P {ω | |ξ (1 - g m j) ω| ≤ M₀} := by
        have hid := hξ.identDistrib_sub (hg_mem m j).1 (hg_mem m j).2
        rw [show tail j = (fun ω ↦ ξ 1 ω - ξ (g m j) ω) ⁻¹' {x : ℝ | |x| ≤ M₀} from rfl,
          show {ω | |ξ (1 - g m j) ω| ≤ M₀} = (ξ (1 - g m j)) ⁻¹' {x : ℝ | |x| ≤ M₀} from rfl,
          ← Measure.map_apply hm_diff hS,
          ← Measure.map_apply (hξ.measurable_eval (sub_nonneg.mpr (hg_mem m j).2)) hS, hid.map_eq]
      have hcompl : {ω | |ξ (1 - g m j) ω| ≤ M₀} = {ω | M₀ < |ξ (1 - g m j) ω|}ᶜ := by
        ext ω; simp [not_lt]
      have hmeas_gt : MeasurableSet {ω | M₀ < |ξ (1 - g m j) ω|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hξ.measurable_eval (sub_nonneg.mpr (hg_mem m j).2)))
      rw [hmap, hcompl, measure_compl hmeas_gt (measure_ne_top P _), measure_univ]
      have hhalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      exact hhalf ▸ tsub_le_tsub_left (hunif (1 - g m j) ⟨sub_nonneg.mpr (hg_mem m j).2,
        sub_le_self 1 (hg_mem m j).1⟩) 1
    have hsub : (⋃ j : Fin (2 ^ m + 1), E j ∩ tail j) ⊆ {ω | lam < ξ 1 ω} := by
      rintro ω hω; obtain ⟨j, hjE, hjT⟩ := Set.mem_iUnion.mp hω
      have hjE' : lam + M₀ < ξ (g m j) ω := hjE.1
      have hjT' : |ξ 1 ω - ξ (g m j) ω| ≤ M₀ := hjT
      change lam < ξ 1 ω; linarith [hjE', (abs_le.mp hjT').1]
    have hdisj2 : Set.PairwiseDisjoint (Set.univ : Set (Fin (2 ^ m + 1)))
        (fun j ↦ E j ∩ tail j) :=
      fun _ hi _ hj hij ↦ (hE_disj hi hj hij).mono inter_subset_left inter_subset_left
    have hU_E : P (⋃ j : Fin (2 ^ m + 1), E j) = ∑ j : Fin (2 ^ m + 1), P (E j) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using measure_biUnion_finset (μ := P)
        (s := Finset.univ) (by simpa using hE_disj) fun j _ ↦ hE_meas j
    have hU_ET : P (⋃ j : Fin (2 ^ m + 1), E j ∩ tail j) =
        ∑ j : Fin (2 ^ m + 1), P (E j ∩ tail j) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using measure_biUnion_finset (μ := P)
        (s := Finset.univ) (by simpa using hdisj2) fun j _ ↦ (hE_meas j).inter (htail_meas j)
    have h12 : ENNReal.ofReal (1 / 2) *
        P {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)} ≤
        P {ω | lam < ξ 1 ω} := calc
      ENNReal.ofReal (1 / 2) *
          P {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)}
        = ∑ j : Fin (2 ^ m + 1), P (E j) * ENNReal.ofReal (1 / 2) := by
          rw [hE_union, hU_E, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ j : Fin (2 ^ m + 1), P (E j) * P (tail j) :=
          Finset.sum_le_sum fun j _ ↦ by gcongr; exact htail_ge j
      _ = P (⋃ j : Fin (2 ^ m + 1), E j ∩ tail j) := by simp_rw [← hE_indep, hU_ET]
      _ ≤ P {ω | lam < ξ 1 ω} := measure_mono hsub
    calc P {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)}
        = 2 * (ENNReal.ofReal (1 / 2) *
            P {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)}) := by
          rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 from by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul]
      _ ≤ 2 * P {ω | lam < ξ 1 ω} := by gcongr
  have hUnion :
      {ω | lam + M₀ < sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)} =
        ⋃ m : ℕ, {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)} := by
    ext ω; exact (lt_sSup_Icc_zero_one_iff_dyadic (f := fun s ↦ ξ s ω) (hξ.isCadlag ω)
      (lam + M₀)).trans (by simp [g])
  have hmono : Monotone fun m : ℕ ↦
      {ω | lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω)} := by
    intro m n hmn ω (hω : lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g m k) ω))
    obtain ⟨k, _, hk⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hω
    let k' : Fin (2 ^ n + 1) := ⟨k.val * 2 ^ (n - m), by
      have : k.val ≤ 2 ^ m := Nat.lt_succ_iff.mp k.isLt
      calc k.val * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ this
        _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
        _ < 2 ^ n + 1 := Nat.lt_succ_self _⟩
    have heq : g n k' = g m k := by
      have h2eq : (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      simp only [g, k', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← h2eq]; field_simp
    change lam + M₀ < Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ξ (g n k) ω)
    refine (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨k', Finset.mem_univ _, ?_⟩
    rwa [heq]
  exact le_of_tendsto (hUnion ▸ tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall hdisc)

private lemma sSup_abs_Icc_eq_max (f : ℝ → ℝ) (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    sSup ((fun s ↦ |f s|) '' Set.Icc 0 t) =
      max (sSup ((fun s ↦ f s) '' Set.Icc 0 t)) (sSup ((fun s ↦ -f s) '' Set.Icc 0 t)) := by
  have hbdd1 := (isCadlag_bdd_Icc hf ht).1
  have hbdd2 := (isCadlag_bdd_Icc (f := fun s ↦ -f s) (hf.continuous_comp continuous_neg) ht).1
  have hbdda := (isCadlag_bdd_Icc (f := fun s ↦ |f s|) (hf.continuous_comp continuous_abs) ht).1
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) (max_le (csSup_le (hne.image _) ?_)
    (csSup_le (hne.image _) ?_))
  · rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [abs_eq_max_neg]
    exact max_le_max (le_csSup hbdd1 (Set.mem_image_of_mem _ hs))
      (le_csSup hbdd2 (Set.mem_image_of_mem _ hs))
  · rintro _ ⟨s, hs, rfl⟩; exact (le_abs_self _).trans (le_csSup hbdda (Set.mem_image_of_mem _ hs))
  · rintro _ ⟨s, hs, rfl⟩; exact (neg_le_abs _).trans (le_csSup hbdda (Set.mem_image_of_mem _ hs))

private lemma lintegral_shift_Ioi_add {g : ℝ → ℝ≥0∞} (M₀ : ℝ) :
    ∫⁻ t in Set.Ioi M₀, g t = ∫⁻ lam in Set.Ioi (0 : ℝ), g (lam + M₀) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ M₀]
  have hind : (fun lam : ℝ ↦ (Set.Ioi M₀).indicator g (M₀ + lam)) =
      (Set.Ioi (0 : ℝ)).indicator (fun lam ↦ g (lam + M₀)) := by
    ext lam; by_cases hl : 0 < lam
    · rw [Set.indicator_of_mem (show M₀ + lam ∈ Set.Ioi M₀ by simp [hl]),
        Set.indicator_of_mem (show lam ∈ Set.Ioi (0 : ℝ) from hl), add_comm]
    · rw [Set.indicator_of_notMem (show M₀ + lam ∉ Set.Ioi M₀ by simp [Set.mem_Ioi, hl]),
        Set.indicator_of_notMem (show lam ∉ Set.Ioi (0 : ℝ) from hl)]
  rw [hind, lintegral_indicator measurableSet_Ioi]

private lemma integrable_sSup_of_ottaviani (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P) :
    Integrable (fun ω ↦ sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)) P := by
  have hP := hξ.isProbabilityMeasure
  obtain ⟨M₀, hM0, hunif⟩ := exists_bound_Icc_zero_one hξ
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)
  have hS_nn (ω : Ω) : 0 ≤ S ω := by
    simpa [hξ.zero_apply ω] using
      le_csSup (isCadlag_bdd_Icc (f := fun s ↦ ξ s ω) (hξ.isCadlag ω) zero_le_one).1
        (Set.mem_image_of_mem (ξ · ω) ⟨le_rfl, zero_le_one⟩)
  have hS_meas : Measurable S := hξ.measurable_sSup_Icc zero_le_one
  have hmax : ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam < ξ 1 ω} =
      ∫⁻ ω, ENNReal.ofReal (max 0 (ξ 1 ω)) ∂P := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
        (g := fun lam ↦ P {ω | lam < max (0 : ℝ) (ξ 1 ω)})
        fun lam (hlam : 0 < lam) ↦ congrArg P (by ext ω; simp [hlam.not_gt]),
      ← lintegral_eq_lintegral_meas_lt P (f := fun ω ↦ max (0 : ℝ) (ξ 1 ω))
        (ae_of_all _ fun _ ↦ le_max_left _ _)
        (measurable_const.sup (hξ.measurable_eval zero_le_one)).aemeasurable]
  have hIoi : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < S ω} ≤
      ENNReal.ofReal M₀ + 2 * ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam < ξ 1 ω} := by
    nth_rw 1 [← Set.Ioc_union_Ioi_eq_Ioi hM0.le]
    rw [lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    refine add_le_add ?_ ?_
    · calc ∫⁻ _t in Set.Ioc (0 : ℝ) M₀, P {ω | _t < S ω}
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) M₀, (1 : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
        _ = ENNReal.ofReal M₀ := by simp [Real.volume_Ioc]
    · calc ∫⁻ t in Set.Ioi M₀, P {ω | t < S ω}
          = ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam + M₀ < S ω} :=
            lintegral_shift_Ioi_add (g := fun t ↦ P {ω | t < S ω}) M₀
        _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ), 2 * P {ω | lam < ξ 1 ω} :=
            setLIntegral_mono' measurableSet_Ioi fun lam _ ↦
              ottaviani_sSup_Icc_zero_one hξ hunif lam
        _ = 2 * ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam < ξ 1 ω} :=
            lintegral_const_mul' 2 _ (by simp)
  have hfin_max : ∫⁻ ω, ENNReal.ofReal (max 0 (ξ 1 ω)) ∂P < ⊤ :=
    (lintegral_mono fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (le_abs_self _))).trans_lt h1.2
  refine ⟨hS_meas.aestronglyMeasurable, ?_⟩
  calc ∫⁻ ω, ‖S ω‖ₑ ∂P
      = ∫⁻ ω, ENNReal.ofReal (S ω) ∂P := lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hS_nn ω)
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < S ω} :=
        lintegral_eq_lintegral_meas_lt P (ae_of_all _ hS_nn) hS_meas.aemeasurable
    _ ≤ ENNReal.ofReal M₀ + 2 * ∫⁻ ω, ENNReal.ofReal (max 0 (ξ 1 ω)) ∂P := hmax ▸ hIoi
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by simp) hfin_max⟩

/-- If `ξ 1` is integrable, then `sup_{s ∈ [0, 1]} |ξ s|` is integrable. -/
theorem integrable_sSup_abs_Icc_zero_one (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P) :
    Integrable (fun ω ↦ sSup ((fun s ↦ |ξ s ω|) '' Set.Icc 0 1)) P := by
  have heq : (fun ω ↦ sSup ((fun s ↦ |ξ s ω|) '' Set.Icc 0 1)) =
      fun ω ↦ max (sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1))
        (sSup ((fun s ↦ -ξ s ω) '' Set.Icc 0 1)) := by
    ext ω; exact sSup_abs_Icc_eq_max (ξ · ω) (hξ.isCadlag ω) zero_le_one
  have hm : Measurable fun ω ↦ sSup ((fun s ↦ |ξ s ω|) '' Set.Icc 0 1) := by
    rw [heq]
    exact (hξ.measurable_sSup_Icc zero_le_one).sup
      ((isLevyProcess_neg hξ).measurable_sSup_Icc zero_le_one)
  refine ((integrable_sSup_of_ottaviani hξ h1).add
      (integrable_sSup_of_ottaviani (isLevyProcess_neg hξ) h1.neg)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1nn : 0 ≤ sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1) := by
    simpa [hξ.zero_apply ω] using
      le_csSup (isCadlag_bdd_Icc (f := fun s ↦ ξ s ω) (hξ.isCadlag ω) zero_le_one).1
        (Set.mem_image_of_mem (ξ · ω) ⟨le_rfl, zero_le_one⟩)
  have h2nn : 0 ≤ sSup ((fun s ↦ -ξ s ω) '' Set.Icc 0 1) := by
    simpa [hξ.zero_apply ω] using
      le_csSup (isCadlag_bdd_Icc (f := fun s ↦ -ξ s ω)
        ((isLevyProcess_neg hξ).isCadlag ω) zero_le_one).1
        (Set.mem_image_of_mem (-ξ · ω) ⟨le_rfl, zero_le_one⟩)
  rw [congrFun heq ω, Real.norm_of_nonneg (le_max_of_le_left h1nn)]
  exact max_le (le_add_of_nonneg_right h2nn) (le_add_of_nonneg_left h1nn)

/-- If `ξ 1` is integrable, then `ξ t` is integrable with mean `t * 𝔼[ξ 1]` for all `t ≥ 0`. -/
theorem integrable_of_integrable_one_le (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (ξ t) P ∧ ∫ ω, ξ t ω ∂P = t * ∫ ω, ξ 1 ω ∂P := by
  have hP := hξ.isProbabilityMeasure
  have hnat (n : ℕ) :
      Integrable (ξ (n : ℝ)) P ∧ ∫ ω, ξ (n : ℝ) ω ∂P = (n : ℝ) * ∫ ω, ξ 1 ω ∂P := by
    induction n with
    | zero =>
      refine ⟨(integrable_zero _ _ _).congr (ae_of_all _ fun ω ↦ by simp [hξ.zero_apply ω]),
        by simp [hξ.zero_apply]⟩
    | succ n ih =>
      have hid := hξ.identDistrib_sub (s := (n : ℝ)) (t := (n : ℝ) + 1)
        (Nat.cast_nonneg n) (by linarith)
      rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring] at hid
      have hsub_int : Integrable (fun ω ↦ ξ ((n : ℝ) + 1) ω - ξ (n : ℝ) ω) P :=
        hid.integrable_iff.mpr h1
      have hadd : ξ ((n + 1 : ℕ) : ℝ) = ξ (n : ℝ) + (fun ω ↦ ξ ((n : ℝ) + 1) ω - ξ (n : ℝ) ω) := by
        ext ω; simp [Nat.cast_add]
      refine ⟨hadd ▸ ih.1.add hsub_int, ?_⟩
      rw [hadd]; simp only [Pi.add_apply]
      rw [integral_add ih.1 hsub_int, ih.2, hid.integral_eq]; push_cast; ring
  have hint_all (s : ℝ) (hs : 0 ≤ s) : Integrable (ξ s) P := by
    let N : ℕ := ⌈s⌉₊
    have hN : s ≤ (N : ℝ) := Nat.le_ceil s
    exact integrable_left_of_integrable_add (hξ.measurable_eval hs)
      ((hξ.measurable_eval (hs.trans hN)).sub (hξ.measurable_eval hs))
      (hξ.hasIndepIncrements.indepFun_eval_sub (r := ⟨0, le_rfl⟩) (s := ⟨s, hs⟩)
        (t := ⟨N, hs.trans hN⟩) hs hN (ae_of_all _ hξ.zero_apply))
      (by simpa using (hnat N).1)
  have hrat (m n : ℕ) (hn : 0 < n) :
      ∫ ω, ξ ((m : ℝ) / (n : ℝ)) ω ∂P = ((m : ℝ) / (n : ℝ)) * ∫ ω, ξ 1 ω ∂P := by
    let Δ (j : ℕ) (ω : Ω) : ℝ := ξ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) ω - ξ ((j : ℝ) / (n : ℝ)) ω
    have hΔ (j : ℕ) : Integrable (Δ j) P ∧ ∫ ω, Δ j ω ∂P = ∫ ω, ξ (1 / (n : ℝ)) ω ∂P := by
      have hid := hξ.identDistrib_sub (s := (j : ℝ) / n) (t := ((j + 1 : ℕ) : ℝ) / n)
        (by positivity) (by gcongr; exact_mod_cast Nat.le_succ j)
      rw [show ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n by push_cast; ring] at hid
      exact ⟨hid.integrable_iff.mpr (hint_all _ (by positivity)), hid.integral_eq⟩
    have hsum_id (k : ℕ) :
        ∫ ω, ξ ((k : ℝ) / (n : ℝ)) ω ∂P = (k : ℝ) * ∫ ω, ξ (1 / (n : ℝ)) ω ∂P := by
      rw [show ξ ((k : ℝ) / (n : ℝ)) = fun ω ↦ ∑ j ∈ Finset.range k, Δ j ω from
          funext fun ω ↦ by
            simpa [Δ, hξ.zero_apply ω] using
              (Finset.sum_range_sub (fun j : ℕ ↦ ξ ((j : ℝ) / (n : ℝ)) ω) k).symm,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ (hΔ j).1]
      simp [fun j ↦ (hΔ j).2]
    have h1n := hsum_id n
    rw [div_self (Nat.cast_ne_zero.mpr hn.ne')] at h1n
    rw [hsum_id m, show ∫ ω, ξ (1 / (n : ℝ)) ω ∂P = (∫ ω, ξ 1 ω ∂P) / (n : ℝ) from
      eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hn.ne') (by linarith)]
    ring
  have h01 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      ∫ ω, ξ s ω ∂P = s * ∫ ω, ξ 1 ω ∂P := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt1
    · simp
    have hr_lim := tendsto_dyadicRight hs0
    have hdom := tendsto_integral_of_dominated_convergence
      (fun ω ↦ sSup ((fun u ↦ |ξ u ω|) '' Set.Icc 0 1))
      (fun k ↦ (hξ.measurable_eval (hs0.trans (dyadicRight_gt s k).le)).aestronglyMeasurable)
      (integrable_sSup_abs_Icc_zero_one hξ h1)
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact le_csSup (isCadlag_bdd_Icc (f := fun u ↦ |ξ u ω|)
          ((hξ.isCadlag ω).continuous_comp continuous_abs) zero_le_one).1
          (Set.mem_image_of_mem _
            ⟨hs0.trans (dyadicRight_gt s k).le, dyadicRight_le_one hs0 hlt1 k⟩))
      (ae_of_all _ fun ω ↦ (continuousWithinAt_Ici_of_isCadlag (f := fun u ↦ ξ u ω)
        (hξ.isCadlag ω) hs0).tendsto.comp hr_lim)
    have hr_val (k : ℕ) : ∫ ω, ξ (dyadicRight s k) ω ∂P = dyadicRight s k * ∫ ω, ξ 1 ω ∂P := by
      simpa [dyadicRight] using hrat (⌊(2 : ℝ) ^ k * s⌋₊ + 1) (2 ^ k) (by positivity)
    simp_rw [hr_val] at hdom
    exact tendsto_nhds_unique hdom ((tendsto_nhdsWithin_iff.mp hr_lim).1.mul_const _)
  refine ⟨hint_all t ht, ?_⟩
  let k : ℕ := ⌊t⌋₊
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
  have hk_lt : t - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)
  have hid' : IdentDistrib (fun ω ↦ ξ t ω - ξ (k : ℝ) ω) (ξ (t - (k : ℝ))) P P :=
    hξ.identDistrib_sub (Nat.cast_nonneg k) hk_le
  rw [show ξ t = ξ (k : ℝ) + (fun ω ↦ ξ t ω - ξ (k : ℝ) ω) by ext ω; simp]
  simp only [Pi.add_apply]
  rw [integral_add (hnat k).1 (hid'.integrable_iff.mpr (hint_all _ (sub_nonneg.mpr hk_le))),
    (hnat k).2, hid'.integral_eq, h01 (sub_nonneg.mpr hk_le) hk_lt.le]
  ring

/-- If `ξ 1` has finite exponential moments of all orders `q ≥ 0`, then `exp (q * sup_{[0, 1]} ξ)`
is integrable for every `q ≥ 0`. -/
theorem integrable_exp_mul_sSup_Icc_zero_one (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ Real.exp (q * sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1))) P := by
  have hP := hξ.isProbabilityMeasure
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)
  have hS_nn (ω : Ω) : 0 ≤ S ω := by
    simpa [hξ.zero_apply ω] using
      le_csSup (isCadlag_bdd_Icc (f := fun s ↦ ξ s ω) (hξ.isCadlag ω) zero_le_one).1
        (Set.mem_image_of_mem (ξ · ω) ⟨le_rfl, zero_le_one⟩)
  have hS_meas : Measurable S := hξ.measurable_sSup_Icc zero_le_one
  rcases eq_or_lt_of_le hq with rfl | hqp
  · simp
  obtain ⟨M₀, hM0, hunif⟩ := exists_bound_Icc_zero_one hξ
  let g (t : ℝ) : ℝ := q * Real.exp (q * t)
  have hg_int (t : ℝ) (_ : t > 0) : IntervalIntegrable g volume 0 t :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hg_prim (x : ℝ) : ∫ t in (0 : ℝ)..x, g t = Real.exp (q * x) - 1 := by
    have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s ↦ Real.exp (q * s)) (g t) t := fun t _ ↦ by
      simpa [g, mul_comm] using ((hasDerivAt_id t).const_mul q).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.mul continuous_const (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 x)]
    simp
  have hlayer : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S ω) - 1) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < S ω} * ENNReal.ofReal (g t) := by
    simp_rw [← hg_prim]
    exact lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hS_nn) hS_meas.aemeasurable
      hg_int (ae_of_all _ fun t ↦ mul_nonneg hqp.le (Real.exp_pos _).le)
  have hmax_layer :
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < ξ 1 ω} * ENNReal.ofReal (g t) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (q * max (0 : ℝ) (ξ 1 ω)) - 1) ∂P := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
        (g := fun t ↦ P {ω | t < max (0 : ℝ) (ξ 1 ω)} * ENNReal.ofReal (g t))
        fun t (ht : 0 < t) ↦ by
          rw [show {ω | t < ξ 1 ω} = {ω | t < max (0 : ℝ) (ξ 1 ω)} from by
            ext ω; simp [ht.not_gt]]]
    simp_rw [← hg_prim]
    exact (lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω ↦ max (0 : ℝ) (ξ 1 ω))
      (ae_of_all _ fun _ ↦ le_max_left _ _)
      (measurable_const.sup (hξ.measurable_eval zero_le_one)).aemeasurable hg_int
      (ae_of_all _ fun t ↦ mul_nonneg hqp.le (Real.exp_pos _).le)).symm
  have hfin_max : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * max (0 : ℝ) (ξ 1 ω)) - 1) ∂P < ⊤ := by
    have hmono : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * max (0 : ℝ) (ξ 1 ω)) - 1) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ 1 ω)) ∂P := lintegral_mono fun ω ↦
      ENNReal.ofReal_le_ofReal (by
        rcases le_or_gt (ξ 1 ω) 0 with h | h
        · rw [max_eq_left h, mul_zero, Real.exp_zero, sub_self]; exact (Real.exp_pos _).le
        · rw [max_eq_right h.le]; linarith [Real.exp_pos (q * ξ 1 ω)])
    refine hmono.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hexp q hq)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hS_sub_fin : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S ω) - 1) ∂P < ⊤ := by
    rw [hlayer]
    nth_rw 1 [← Set.Ioc_union_Ioi_eq_Ioi hM0.le]
    rw [lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · calc ∫⁻ t in Set.Ioc (0 : ℝ) M₀, P {ω | t < S ω} * ENNReal.ofReal (g t)
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) M₀, ENNReal.ofReal (g M₀) :=
            setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by
              calc P {ω | t < S ω} * ENNReal.ofReal (g t)
                  ≤ 1 * ENNReal.ofReal (g t) := by gcongr; exact prob_le_one
                _ ≤ ENNReal.ofReal (g M₀) := by
                  rw [one_mul]; exact ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                      (mul_le_mul_of_nonneg_left ht.2 hqp.le)) hqp.le)
        _ < ⊤ := by simp [Real.volume_Ioc, ENNReal.mul_lt_top]
    · have hpt : ∀ lam ∈ Set.Ioi (0 : ℝ), P {ω | lam + M₀ < S ω} * ENNReal.ofReal (g (lam + M₀)) ≤
          (2 * ENNReal.ofReal (Real.exp (q * M₀))) *
            (P {ω | lam < ξ 1 ω} * ENNReal.ofReal (g lam)) := fun lam _ ↦ by
        rw [show g (lam + M₀) = Real.exp (q * M₀) * g lam by
          simp only [g]; rw [mul_add, Real.exp_add]; ring, ENNReal.ofReal_mul (Real.exp_pos _).le]
        calc P {ω | lam + M₀ < S ω} * (ENNReal.ofReal (Real.exp (q * M₀)) * ENNReal.ofReal (g lam))
            ≤ (2 * P {ω | lam < ξ 1 ω}) *
                (ENNReal.ofReal (Real.exp (q * M₀)) * ENNReal.ofReal (g lam)) := by
              gcongr; exact ottaviani_sSup_Icc_zero_one hξ hunif lam
          _ = (2 * ENNReal.ofReal (Real.exp (q * M₀))) *
                (P {ω | lam < ξ 1 ω} * ENNReal.ofReal (g lam)) := by ring
      calc ∫⁻ t in Set.Ioi M₀, P {ω | t < S ω} * ENNReal.ofReal (g t)
          = ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam + M₀ < S ω} * ENNReal.ofReal (g (lam + M₀)) :=
            lintegral_shift_Ioi_add (g := fun t ↦ P {ω | t < S ω} * ENNReal.ofReal (g t)) M₀
        _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ), (2 * ENNReal.ofReal (Real.exp (q * M₀))) *
              (P {ω | lam < ξ 1 ω} * ENNReal.ofReal (g lam)) :=
            setLIntegral_mono' measurableSet_Ioi hpt
        _ = (2 * ENNReal.ofReal (Real.exp (q * M₀))) *
              ∫⁻ lam in Set.Ioi (0 : ℝ), P {ω | lam < ξ 1 ω} * ENNReal.ofReal (g lam) :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
            (hmax_layer ▸ hfin_max)
  refine ⟨(Real.continuous_exp.measurable.comp
      (measurable_const.mul hS_meas)).aestronglyMeasurable, ?_⟩
  have hbound : ∫⁻ ω, ‖Real.exp (q * S ω)‖ₑ ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp (q * S ω) - 1) ∂P) + 1 := calc
    ∫⁻ ω, ‖Real.exp (q * S ω)‖ₑ ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S ω)) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (q * S ω) - 1) + 1) ∂P := lintegral_mono fun ω ↦ by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr
          (Real.one_le_exp (mul_nonneg hqp.le (hS_nn ω)))) zero_le_one, sub_add_cancel]
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (q * S ω) - 1) ∂P) + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨hS_sub_fin, ENNReal.one_lt_top⟩)

end ExponentialMomentsAndOttaviani

end ProbabilityTheory
