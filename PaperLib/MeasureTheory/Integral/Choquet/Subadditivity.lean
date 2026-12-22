/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.Choquet.DominatedConvergence

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Subadditivity and Superadditivity of the Choquet Integral

This module establishes Choquet's subadditivity and superadditivity theorems for the asymmetric
Choquet integral with respect to set capacities on measurable spaces, together with sharpness and
separation witnesses. All declarations are proved under standard Lean axioms.

We establish:
1. Choquet's subadditivity theorem for monotone submodular capacities (via step-by-step submodular
   telescoping for bounded `ℕ`-valued functions, dyadic uniform approximation, upper truncations
   on `Set.Ioo 0 N` with dominated convergence, and lower truncations for general signed
   integrands) and dual superadditivity for monotone supermodular capacities via
   `SetCapacity.conjugate`;
2. strict subadditivity on `SetCapacity.supWeightCapacity`, failure of subadditivity on
   `SetCapacity.unanimityBoolCapacity`, a monotone subadditive order-continuous three-point
   capacity `threePointSubaddCap` failing Choquet subadditivity, and a monotone submodular
   capacity `natFiniteZeroCap` on `ℕ` for which the sum of two Choquet-integrable unbounded-below
   functions fails Choquet integrability.

## Main declarations

- `MeasureTheory.integrableOn_choquetUpperProfile_add_of_isSubmodular`,
  `MeasureTheory.choquetIntegral_add_le_of_isSubmodular_of_nonneg`,
  `MeasureTheory.choquetIntegral_add_le_of_isSubmodular_of_bddBelow`,
  `MeasureTheory.isChoquetIntegrable_add_of_isSubmodular_of_abs`,
  `MeasureTheory.choquetIntegral_add_le_of_isSubmodular`: Choquet's subadditivity theorem.
- `MeasureTheory.integrableOn_choquetLowerProfile_add_of_isSupermodular`,
  `MeasureTheory.le_choquetIntegral_add_of_isSupermodular_of_nonpos`,
  `MeasureTheory.le_choquetIntegral_add_of_isSupermodular_of_bddAbove`,
  `MeasureTheory.isChoquetIntegrable_add_of_isSupermodular_of_abs_conjugate`,
  `MeasureTheory.le_choquetIntegral_add_of_isSupermodular`: dual Choquet superadditivity theorem.
- `MeasureTheory.choquetIntegral_supWeightCapacity_strict_subadditive`,
  `MeasureTheory.choquetIntegral_unanimityBoolCapacity_not_subadditive`,
  `MeasureTheory.threePointSubaddCap`, `MeasureTheory.isMonotone_threePointSubaddCap`,
  `MeasureTheory.isSubadditive_threePointSubaddCap`,
  `MeasureTheory.isContinuous_threePointSubaddCap`,
  `MeasureTheory.choquetIntegral_threePointSubaddCap_not_subadditive`,
  `MeasureTheory.natFiniteZeroCap`, `MeasureTheory.isMonotone_natFiniteZeroCap`,
  `MeasureTheory.isSubmodular_natFiniteZeroCap`,
  `MeasureTheory.exists_not_isChoquetIntegrable_add_natFiniteZeroCap`: sharpness and separation
  witnesses.

## References

* Youcef Askoura, *The Dunford-Choquet integral*, arXiv:2606.15170 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Private Real-Integral Reflection Helpers -/

section Helpers

private lemma indicator_Ioi_comp_neg (f : ℝ → ℝ) :
    (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-t)) =
      (Set.Iio (0 : ℝ)).indicator (fun t ↦ f (-t)) := by
  ext t; by_cases ht : t < 0 <;> simp [ht]

private lemma integrableOn_Iio_comp_neg_iff (f : ℝ → ℝ) :
    IntegrableOn (fun t ↦ f (-t)) (Set.Iio (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Iio, ← indicator_Ioi_comp_neg,
    ← integrable_indicator_iff measurableSet_Ioi]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.comp_neg, fun h ↦ h.comp_neg⟩

private lemma integrableOn_Ioi_comp_neg_iff (f : ℝ → ℝ) :
    IntegrableOn (fun t ↦ f (-t)) (Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Iio (0 : ℝ)) volume := by
  simpa only [neg_neg] using (integrableOn_Iio_comp_neg_iff fun t ↦ f (-t)).symm

end Helpers

/-! ### Choquet's Subadditivity and Superadditivity Theorems -/

section Subadditivity

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {g h : Ω → ℝ}

/-- If `ν` is monotone and submodular, and `g, h` are Choquet integrable, then the upper profile
of `g + h` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_choquetUpperProfile_add_of_isSubmodular (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) :
    IntegrableOn (choquetUpperProfile ν (g + h)) (Set.Ioi (0 : ℝ)) volume := by
  have hsub := hsm.isSubadditive hν.empty
  have hg2 : IntegrableOn (fun t : ℝ ↦ choquetUpperProfile ν g (2⁻¹ * t))
      (Set.Ioi (0 : ℝ)) volume := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ 0 (by norm_num : (0 : ℝ) < 2⁻¹), mul_zero]
    exact hg.integrableOn_upper
  have hh2 : IntegrableOn (fun t : ℝ ↦ choquetUpperProfile ν h (2⁻¹ * t))
      (Set.Ioi (0 : ℝ)) volume := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ 0 (by norm_num : (0 : ℝ) < 2⁻¹), mul_zero]
    exact hh.integrableOn_upper
  refine (hg2.add hh2).mono'
    (measurable_choquetUpperProfile hν (hg.measurable.add hh.measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν (hg.measurable.add hh.measurable) t)]
  have hinc : {ω | t < (g + h) ω} ⊆ {ω | 2⁻¹ * t < g ω} ∪ {ω | 2⁻¹ * t < h ω} := fun ω hω ↦ by
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hω
    linarith
  have hAg : MeasurableSet {ω | 2⁻¹ * t < g ω} := measurableSet_lt measurable_const hg.measurable
  have hAh : MeasurableSet {ω | 2⁻¹ * t < h ω} := measurableSet_lt measurable_const hh.measurable
  exact (hν.mono (measurableSet_lt measurable_const (hg.measurable.add hh.measurable))
    (hAg.union hAh) hinc).trans (hν.union_le_of_isSubadditive hsub hAg hAh)

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by have h := Finset.mem_Icc.mp hk; rw [Finset.mem_range]; omega)
    (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
      Nat.add_sub_cancel j 1⟩)
    (fun k hk ↦ by have h := Finset.mem_Icc.mp hk; congr 1; omega)

private lemma sum_range_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (j + 1) - f (j + 1 + 1)) = f 1 - f (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma choquetIntegral_nat_eq_sum (hν : SetCapacity.IsMonotone ν) {F : Ω → ℕ}
    (hF : Measurable F) {M : ℕ} (hFM : ∀ ω, F ω ≤ M) :
    choquetIntegral ν (fun ω ↦ (F ω : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M, ν {ω | k ≤ F ω} := by
  rw [choquetIntegral_of_nonneg (h := fun ω ↦ (F ω : ℝ)) hν
    (measurable_from_top.comp hF) fun ω ↦ Nat.cast_nonneg (F ω)]
  have h_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      choquetUpperProfile ν (fun ω ↦ (F ω : ℝ)) t =
        ∑ k ∈ Finset.Icc 1 M,
          (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator (fun _ ↦ ν {ω | k ≤ F ω}) t := by
    intro t ht
    rw [mem_Ioi] at ht
    by_cases htM : t < (M : ℝ)
    · let k₀ : ℕ := ⌊t⌋₊ + 1
      have hk₀_mem : k₀ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr
        ⟨Nat.succ_pos _, Nat.succ_le_of_lt ((Nat.floor_lt ht.le).mpr htM)⟩
      have hlt_r : t < (k₀ : ℝ) := by
        simp only [k₀, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one t
      have ht_in : t ∈ Set.Ico ((k₀ - 1 : ℕ) : ℝ) (k₀ : ℝ) := by
        rw [mem_Ico]
        refine ⟨?_, hlt_r⟩
        simp only [k₀, Nat.add_sub_cancel]
        exact Nat.floor_le ht.le
      have hset_eq : {ω | t < (F ω : ℝ)} = {ω | k₀ ≤ F ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hlt
          by_contra hnot
          have hle_fl : F ω ≤ ⌊t⌋₊ := Nat.le_of_lt_succ (not_le.mp hnot)
          have hle_r : (F ω : ℝ) ≤ t := (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le ht.le)
          linarith
        · intro hle
          have hle_r : (k₀ : ℝ) ≤ (F ω : ℝ) := Nat.cast_le.mpr hle
          exact hlt_r.trans_le hle_r
      rw [choquetUpperProfile_apply, hset_eq, Finset.sum_eq_single k₀]
      · rw [indicator_of_mem ht_in]
      · intro j _ hjne
        have hj_not : t ∉ Set.Ico ((j - 1 : ℕ) : ℝ) (j : ℝ) := fun hj ↦ by
          have hj1 : ⌊t⌋₊ < j := by
            by_contra hnot
            have hle_j : j ≤ ⌊t⌋₊ := not_lt.mp hnot
            have h1 : (j : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_le.mpr hle_j
            linarith [hj.2, Nat.floor_le ht.le]
          have hj2 : j - 1 ≤ ⌊t⌋₊ := Nat.le_floor hj.1
          omega
        rw [indicator_of_notMem hj_not]
      · intro hnot; exact absurd hk₀_mem hnot
    · have hempty : {ω | t < (F ω : ℝ)} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
        have hle : (F ω : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hFM ω)
        linarith [not_lt.mp htM, Set.mem_ofPred_eq.mp hω]
      rw [choquetUpperProfile_apply, hempty, hν.empty]
      symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      have hnot : t ∉ Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ) := fun hk_mem ↦ by
        linarith [not_lt.mp htM, hk_mem.2]
      rw [indicator_of_notMem hnot]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq]
  have hint : ∀ k ∈ Finset.Icc 1 M,
      IntegrableOn (fun t ↦ (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator
        (fun _ ↦ ν {ω | k ≤ F ω}) t) (Set.Ioi (0 : ℝ)) volume := fun k _ ↦ by
    have hconst : IntegrableOn (fun _ : ℝ ↦ ν {ω | k ≤ F ω})
        (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ico]
    exact (hconst.integrable_indicator measurableSet_Ico).integrableOn
  have hsum_int : ∀ s : Finset ℕ,
      (∀ k ∈ s, IntegrableOn (fun t ↦ (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator
        (fun _ ↦ ν {ω | k ≤ F ω}) t) (Set.Ioi (0 : ℝ)) volume) →
      IntegrableOn (fun t ↦ ∑ k ∈ s, (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator
        (fun _ ↦ ν {ω | k ≤ F ω}) t) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ s, (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator
        (fun _ ↦ ν {ω | k ≤ F ω}) t) =
        ∑ k ∈ s, ∫ t in Set.Ioi (0 : ℝ), (Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ)).indicator
          (fun _ ↦ ν {ω | k ≤ F ω}) t := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s has ih =>
      intro hs
      obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have ha_int := hs a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert has]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  rw [(hsum_int (Finset.Icc 1 M) hint).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hsub_ae : Set.Ico ((k - 1 : ℕ) : ℝ) (k : ℝ) ∩ Set.Ioi (0 : ℝ) =ᵐ[volume]
      Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
    refine (Ioo_ae_eq_Ico (a := ((k - 1 : ℕ) : ℝ)) (b := (k : ℝ))).mono fun x hx ↦ ?_
    exact ⟨fun ⟨hIco, _⟩ ↦ hx.mpr hIco,
      fun hIoo ↦ ⟨hx.mp hIoo, (Nat.cast_nonneg (k - 1)).trans_lt hIoo.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ico, inter_comm,
    setIntegral_congr_set hsub_ae, setIntegral_const, Measure.real, Real.volume_Ioo]
  have hcast : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; ring
  rw [hcast]; norm_num

private lemma choquetIntegral_nat_add_indicator_le (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) {F : Ω → ℕ} (hF : Measurable F) {M : ℕ}
    (hFM : ∀ ω, F ω ≤ M) {B : Set Ω} (hB : MeasurableSet B) :
    choquetIntegral ν (fun ω ↦ (F ω : ℝ) + B.indicator (1 : Ω → ℝ) ω) ≤
      choquetIntegral ν (fun ω ↦ (F ω : ℝ)) + ν B := by
  classical
  let F' : Ω → ℕ := fun ω ↦ F ω + if ω ∈ B then 1 else 0
  have hF'_meas : Measurable F' :=
    hF.add (Measurable.ite hB measurable_const measurable_const)
  have hF'M : ∀ ω, F' ω ≤ M + 1 := fun ω ↦ by
    dsimp only [F']; split_ifs <;> linarith [hFM ω]
  have hF'_real : (fun ω ↦ (F' ω : ℝ)) = fun ω ↦ (F ω : ℝ) + B.indicator (1 : Ω → ℝ) ω := by
    ext ω; simp only [F', Nat.cast_add]; by_cases hω : ω ∈ B <;> simp [hω]
  rw [← hF'_real, choquetIntegral_nat_eq_sum hν hF'_meas hF'M,
    choquetIntegral_nat_eq_sum hν hF hFM]
  let X : ℕ → Set Ω := fun k ↦ {ω | k ≤ F ω}
  let Y : ℕ → Set Ω := fun k ↦ {ω | k - 1 ≤ F ω} ∩ B
  have hX_meas : ∀ k, MeasurableSet (X k) := fun k ↦
    hF (measurableSet_Ici : MeasurableSet (Set.Ici k))
  have hY_meas : ∀ k, MeasurableSet (Y k) := fun k ↦
    (hF (measurableSet_Ici : MeasurableSet (Set.Ici (k - 1)))).inter hB
  have h_step : ∀ k : ℕ, 1 ≤ k →
      ν {ω | k ≤ F' ω} - ν (X k) ≤ ν (Y k) - ν (Y (k + 1)) := fun k _ ↦ by
    have hunion : X k ∪ Y k = {ω | k ≤ F' ω} := by
      ext ω; simp only [X, Y, F', mem_union, mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hω : ω ∈ B <;> simp [hω]; omega
    have hinter : X k ∩ Y k = Y (k + 1) := by
      ext ω; simp only [X, Y, mem_inter_iff, Set.mem_ofPred_eq, Nat.add_sub_cancel]
      by_cases hω : ω ∈ B <;> simp [hω]; omega
    have hsubm := hsm (hX_meas k) (hY_meas k)
    rw [hunion, hinter] at hsubm
    linarith
  have hsum_eq1 : (∑ k ∈ Finset.Icc 1 (M + 1), ν {ω | k ≤ F' ω}) =
      ∑ j ∈ Finset.range (M + 1), ν {ω | j + 1 ≤ F' ω} :=
    sum_Icc_one_eq_sum_range (fun k ↦ ν {ω | k ≤ F' ω}) (M + 1)
  have hsum_eq2 : (∑ k ∈ Finset.Icc 1 M, ν (X k)) =
      ∑ j ∈ Finset.range (M + 1), ν (X (j + 1)) := by
    rw [sum_Icc_one_eq_sum_range (fun k ↦ ν (X k)) M, Finset.sum_range_succ]
    have hXM : ν (X (M + 1)) = 0 := by
      have hempty : X (M + 1) = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
        have hFMω := hFM ω
        simp only [X, Set.mem_ofPred_eq] at hω; omega
      rw [hempty, hν.empty]
    rw [hXM, add_zero]
  rw [hsum_eq1, hsum_eq2]
  have htele : (∑ j ∈ Finset.range (M + 1), (ν {ω | j + 1 ≤ F' ω} - ν (X (j + 1)))) ≤
      ∑ j ∈ Finset.range (M + 1), (ν (Y (j + 1)) - ν (Y (j + 1 + 1))) :=
    Finset.sum_le_sum fun j _ ↦ h_step (j + 1) (Nat.succ_pos j)
  rw [Finset.sum_sub_distrib, sum_range_sub_succ (fun j ↦ ν (Y j)) (M + 1)] at htele
  have hY1 : Y 1 = B := by ext ω; simp [Y]
  have hYM : Y (M + 1 + 1) = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
    have hFMω := hFM ω
    simp only [Y, mem_inter_iff, Set.mem_ofPred_eq] at hω; omega
  rw [hY1, hYM, hν.empty, sub_zero] at htele
  linarith

private lemma choquetIntegral_nat_add_le (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) {G H : Ω → ℕ} (hG : Measurable G) (hH : Measurable H)
    {M N : ℕ} (hGM : ∀ ω, G ω ≤ M) (hHN : ∀ ω, H ω ≤ N) :
    choquetIntegral ν (fun ω ↦ (G ω : ℝ) + (H ω : ℝ)) ≤
      choquetIntegral ν (fun ω ↦ (G ω : ℝ)) + choquetIntegral ν (fun ω ↦ (H ω : ℝ)) := by
  classical
  have h_ind : ∀ n : ℕ,
      choquetIntegral ν (fun ω ↦ (G ω : ℝ) +
          ∑ j ∈ Finset.range n, ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω) ≤
        choquetIntegral ν (fun ω ↦ (G ω : ℝ)) +
          ∑ j ∈ Finset.range n, ν {ω' | j + 1 ≤ H ω'} := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      let S : Ω → ℕ := fun ω ↦ G ω + ∑ j ∈ Finset.range k, if j + 1 ≤ H ω then 1 else 0
      have hS_meas : Measurable S := hG.add (Finset.measurable_sum _ fun j _ ↦
        Measurable.ite (hH (measurableSet_Ici : MeasurableSet (Set.Ici (j + 1))))
          measurable_const measurable_const)
      have hS_bdd : ∀ ω, S ω ≤ M + k := fun ω ↦ by
        dsimp only [S]
        have hsum_le : (∑ j ∈ Finset.range k, if j + 1 ≤ H ω then 1 else 0) ≤ k := by
          calc (∑ j ∈ Finset.range k, if j + 1 ≤ H ω then 1 else 0)
              ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = k := by simp
        exact Nat.add_le_add (hGM ω) hsum_le
      have hS_apply : ∀ ω, (S ω : ℝ) = (G ω : ℝ) +
          ∑ j ∈ Finset.range k, ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
        simp only [S, Nat.cast_add, Nat.cast_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j + 1 ≤ H ω
        · have hmem : ω ∈ {ω' | j + 1 ≤ H ω'} := hj
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
            indicator_of_mem hmem, Nat.cast_one, Pi.one_apply]
        · have hnmem : ω ∉ {ω' | j + 1 ≤ H ω'} := hj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, indicator_of_notMem hnmem, Nat.cast_zero]
      have hBk : MeasurableSet {ω' | k + 1 ≤ H ω'} :=
        hH (measurableSet_Ici : MeasurableSet (Set.Ici (k + 1)))
      have hstep := choquetIntegral_nat_add_indicator_le hν hsm hS_meas hS_bdd hBk
      simp_rw [hS_apply] at hstep
      have hsucc : (fun ω ↦ (G ω : ℝ) +
            ∑ j ∈ Finset.range (k + 1), ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω) =
          fun ω ↦ ((G ω : ℝ) +
            ∑ j ∈ Finset.range k, ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω) +
              ({ω' | k + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω := by
        ext ω; rw [Finset.sum_range_succ]; ring
      rw [hsucc, Finset.sum_range_succ]
      linarith
  have hH_sum : ∀ ω, (H ω : ℝ) =
      ∑ j ∈ Finset.range N, ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    have hnat : H ω = ∑ j ∈ Finset.range N, if j + 1 ≤ H ω then 1 else 0 := by
      have hlt : ∀ j, (j + 1 ≤ H ω) ↔ j ∈ Finset.range (H ω) := fun j ↦ by
        simp only [Finset.mem_range]; omega
      calc H ω = ∑ _j ∈ Finset.range (H ω), 1 := by simp
        _ = ∑ j ∈ Finset.range N, if j ∈ Finset.range (H ω) then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.range_mono (hHN ω))]
        _ = ∑ j ∈ Finset.range N, if j + 1 ≤ H ω then 1 else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [hlt j]
    calc (H ω : ℝ) = ((∑ j ∈ Finset.range N, if j + 1 ≤ H ω then 1 else 0 : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = ∑ j ∈ Finset.range N, ({ω' | j + 1 ≤ H ω'}).indicator (1 : Ω → ℝ) ω := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j + 1 ≤ H ω
          · have hmem : ω ∈ {ω' | j + 1 ≤ H ω'} := hj
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
              indicator_of_mem hmem, Nat.cast_one, Pi.one_apply]
          · have hnmem : ω ∉ {ω' | j + 1 ≤ H ω'} := hj
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, indicator_of_notMem hnmem, Nat.cast_zero]
  have hH_int : choquetIntegral ν (fun ω ↦ (H ω : ℝ)) =
      ∑ j ∈ Finset.range N, ν {ω' | j + 1 ≤ H ω'} := by
    rw [choquetIntegral_nat_eq_sum hν hH hHN]
    exact sum_Icc_one_eq_sum_range (fun k ↦ ν {ω' | k ≤ H ω'}) N
  have h_spec := h_ind N
  simp_rw [← hH_sum, ← hH_int] at h_spec
  exact h_spec

private lemma choquetIntegral_add_le_of_isSubmodular_of_bdd_nonneg
    (hν : SetCapacity.IsMonotone ν) (hsm : SetCapacity.IsSubmodular ν)
    (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ ω, 0 ≤ g ω) (hh0 : ∀ ω, 0 ≤ h ω)
    {K : ℝ} (hgK : ∀ ω, g ω ≤ K) (hhK : ∀ ω, h ω ≤ K) :
    choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h := by
  have h_approx : ∀ n : ℕ, choquetIntegral ν (g + h) - 2 * ((2 : ℝ)⁻¹) ^ n * ν Set.univ ≤
      choquetIntegral ν g + choquetIntegral ν h := fun n ↦ by
    let Gn : Ω → ℕ := fun ω ↦ ⌊(2 : ℝ) ^ n * g ω⌋₊
    let Hn : Ω → ℕ := fun ω ↦ ⌊(2 : ℝ) ^ n * h ω⌋₊
    let gn : Ω → ℝ := fun ω ↦ ((2 : ℝ)⁻¹) ^ n * (Gn ω : ℝ)
    let hn : Ω → ℝ := fun ω ↦ ((2 : ℝ)⁻¹) ^ n * (Hn ω : ℝ)
    have hGn_m : Measurable Gn := (hg.const_mul _).nat_floor
    have hHn_m : Measurable Hn := (hh.const_mul _).nat_floor
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2inv : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    have hGn_bdd : ∀ ω, Gn ω ≤ ⌊(2 : ℝ) ^ n * K⌋₊ := fun ω ↦
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hgK ω) h2n.le)
    have hHn_bdd : ∀ ω, Hn ω ≤ ⌊(2 : ℝ) ^ n * K⌋₊ := fun ω ↦
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hhK ω) h2n.le)
    have hgn_le : ∀ ω, gn ω ≤ g ω := fun ω ↦ by
      dsimp only [gn, Gn]
      have hfl := Nat.floor_le (mul_nonneg h2n.le (hg0 ω))
      have hmul := mul_le_mul_of_nonneg_left hfl h2inv.le
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul] at hmul
    have hhn_le : ∀ ω, hn ω ≤ h ω := fun ω ↦ by
      dsimp only [hn, Hn]
      have hfl := Nat.floor_le (mul_nonneg h2n.le (hh0 ω))
      have hmul := mul_le_mul_of_nonneg_left hfl h2inv.le
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul] at hmul
    have hgh_low : ∀ ω, (g + h) ω - 2 * ((2 : ℝ)⁻¹) ^ n ≤ gn ω + hn ω := fun ω ↦ by
      have h1 : g ω - ((2 : ℝ)⁻¹) ^ n < gn ω := by
        dsimp only [gn, Gn]
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * g ω)
        have hmul := mul_lt_mul_of_pos_left hlt h2inv
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul, mul_add,
          mul_one] at hmul
        linarith
      have h2 : h ω - ((2 : ℝ)⁻¹) ^ n < hn ω := by
        dsimp only [hn, Hn]
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * h ω)
        have hmul := mul_lt_mul_of_pos_left hlt h2inv
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul, mul_add,
          mul_one] at hmul
        linarith
      simp only [Pi.add_apply]; linarith
    have hgn_m : Measurable gn := (measurable_from_top.comp hGn_m).const_mul _
    have hhn_m : Measurable hn := (measurable_from_top.comp hHn_m).const_mul _
    have hgn_int : IsChoquetIntegrable ν gn := isChoquetIntegrable_of_bdd hν hgn_m fun ω ↦ by
      rw [abs_of_nonneg (mul_nonneg h2inv.le (Nat.cast_nonneg _))]
      exact (hgn_le ω).trans (hgK ω)
    have hhn_int : IsChoquetIntegrable ν hn := isChoquetIntegrable_of_bdd hν hhn_m fun ω ↦ by
      rw [abs_of_nonneg (mul_nonneg h2inv.le (Nat.cast_nonneg _))]
      exact (hhn_le ω).trans (hhK ω)
    have hg_int : IsChoquetIntegrable ν g := isChoquetIntegrable_of_bdd hν hg fun ω ↦ by
      rw [abs_of_nonneg (hg0 ω)]; exact hgK ω
    have hh_int : IsChoquetIntegrable ν h := isChoquetIntegrable_of_bdd hν hh fun ω ↦ by
      rw [abs_of_nonneg (hh0 ω)]; exact hhK ω
    have hgh_int : IsChoquetIntegrable ν (g + h) :=
      isChoquetIntegrable_of_bdd hν (hg.add hh) fun ω ↦ by
        rw [Pi.add_apply, abs_of_nonneg (add_nonneg (hg0 ω) (hh0 ω))]
        exact add_le_add (hgK ω) (hhK ω)
    have hgnhn_int : IsChoquetIntegrable ν (gn + hn) :=
      isChoquetIntegrable_of_bdd hν (hgn_m.add hhn_m) fun ω ↦ by
        rw [Pi.add_apply, abs_of_nonneg (add_nonneg (mul_nonneg h2inv.le (Nat.cast_nonneg _))
          (mul_nonneg h2inv.le (Nat.cast_nonneg _)))]
        exact add_le_add ((hgn_le ω).trans (hgK ω)) ((hhn_le ω).trans (hhK ω))
    have hmono_low := (hgh_int.sub_const hν (2 * ((2 : ℝ)⁻¹) ^ n)).choquetIntegral_mono hν
      hgnhn_int hgh_low
    rw [choquetIntegral_sub_const hν hgh_int] at hmono_low
    have hnat := choquetIntegral_nat_add_le hν hsm hGn_m hHn_m hGn_bdd hHn_bdd
    have hsmul1 : choquetIntegral ν (gn + hn) =
        ((2 : ℝ)⁻¹) ^ n * choquetIntegral ν (fun ω ↦ (Gn ω : ℝ) + (Hn ω : ℝ)) := by
      have heq : gn + hn = ((2 : ℝ)⁻¹) ^ n • fun ω ↦ (Gn ω : ℝ) + (Hn ω : ℝ) := by
        ext ω; simp only [gn, hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, hν.isCapacity.choquetIntegral_smul_of_nonneg h2inv.le]
    have hsmul2 : choquetIntegral ν gn =
        ((2 : ℝ)⁻¹) ^ n * choquetIntegral ν (fun ω ↦ (Gn ω : ℝ)) := by
      have heq : gn = ((2 : ℝ)⁻¹) ^ n • fun ω ↦ (Gn ω : ℝ) := by
        ext ω; simp only [gn, Pi.smul_apply, smul_eq_mul]
      rw [heq, hν.isCapacity.choquetIntegral_smul_of_nonneg h2inv.le]
    have hsmul3 : choquetIntegral ν hn =
        ((2 : ℝ)⁻¹) ^ n * choquetIntegral ν (fun ω ↦ (Hn ω : ℝ)) := by
      have heq : hn = ((2 : ℝ)⁻¹) ^ n • fun ω ↦ (Hn ω : ℝ) := by
        ext ω; simp only [hn, Pi.smul_apply, smul_eq_mul]
      rw [heq, hν.isCapacity.choquetIntegral_smul_of_nonneg h2inv.le]
    have hsum_bdd : choquetIntegral ν (gn + hn) ≤ choquetIntegral ν gn + choquetIntegral ν hn := by
      rw [hsmul1, hsmul2, hsmul3, ← mul_add]
      exact mul_le_mul_of_nonneg_left hnat h2inv.le
    have hmono_g := hgn_int.choquetIntegral_mono hν hg_int hgn_le
    have hmono_h := hhn_int.choquetIntegral_mono hν hh_int hhn_le
    linarith
  have hten :
      Tendsto (fun n : ℕ ↦ choquetIntegral ν (g + h) - 2 * ((2 : ℝ)⁻¹) ^ n * ν Set.univ)
        atTop (𝓝 (choquetIntegral ν (g + h))) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa only [mul_zero, zero_mul, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
  exact le_of_tendsto hten (Filter.Eventually.of_forall h_approx)

/-- Choquet's subadditivity theorem for nonnegative integrands: for a monotone, submodular capacity
`ν` and nonnegative Choquet-integrable functions `g, h`, their sum `g + h` is Choquet integrable
and satisfies `choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h`. -/
theorem choquetIntegral_add_le_of_isSubmodular_of_nonneg (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hg0 : ∀ ω, 0 ≤ g ω) (hh0 : ∀ ω, 0 ≤ h ω) :
    IsChoquetIntegrable ν (g + h) ∧
      choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h := by
  have hgh0 : ∀ ω, 0 ≤ (g + h) ω := fun ω ↦ add_nonneg (hg0 ω) (hh0 ω)
  have hgh_int : IsChoquetIntegrable ν (g + h) := by
    rw [isChoquetIntegrable_iff_of_nonneg hgh0]
    exact ⟨hg.measurable.add hh.measurable,
      integrableOn_choquetUpperProfile_add_of_isSubmodular hν hsm hg hh⟩
  refine ⟨hgh_int, ?_⟩
  let F : ℕ → ℝ → ℝ := fun N t ↦
    (Set.Ioo (0 : ℝ) (N : ℝ)).indicator (choquetUpperProfile ν (g + h)) t
  have hF_lim : ∀ t ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun N : ℕ ↦ F N t) atTop (𝓝 (choquetUpperProfile ν (g + h) t)) := by
    intro t ht
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt t
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have htN : t < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
    dsimp only [F]
    rw [indicator_of_mem (Set.mem_Ioo.mpr ⟨mem_Ioi.mp ht, htN⟩)]
  have hF_meas : ∀ N : ℕ, Measurable (F N) := fun _ ↦
    (measurable_choquetUpperProfile hν hgh_int.measurable).indicator measurableSet_Ioo
  have hF_dom : ∀ N : ℕ, ∀ t : ℝ, ‖F N t‖ ≤ choquetUpperProfile ν (g + h) t := fun N t ↦ by
    dsimp only [F]
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) (N : ℝ)
    · rw [indicator_of_mem ht,
        Real.norm_of_nonneg (choquetUpperProfile_nonneg hν hgh_int.measurable t)]
    · rw [indicator_of_notMem ht, norm_zero]
      exact choquetUpperProfile_nonneg hν hgh_int.measurable t
  have hdct := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F) (f := choquetUpperProfile ν (g + h))
    (bound := choquetUpperProfile ν (g + h))
    (fun N ↦ (hF_meas N).aestronglyMeasurable) hgh_int.integrableOn_upper
    (fun N ↦ Filter.Eventually.of_forall (hF_dom N))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hF_lim t ht)
  have htrunc_le : ∀ N : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), F N t) ≤ choquetIntegral ν g + choquetIntegral ν h := fun N ↦ by
    let gN : Ω → ℝ := fun ω ↦ min (g ω) (N : ℝ)
    let hN : Ω → ℝ := fun ω ↦ min (h ω) (N : ℝ)
    have hgN_m : Measurable gN := hg.measurable.min measurable_const
    have hhN_m : Measurable hN := hh.measurable.min measurable_const
    have hgN0 : ∀ ω, 0 ≤ gN ω := fun ω ↦ le_min (hg0 ω) (Nat.cast_nonneg N)
    have hhN0 : ∀ ω, 0 ≤ hN ω := fun ω ↦ le_min (hh0 ω) (Nat.cast_nonneg N)
    have hgN_le : ∀ ω, gN ω ≤ N := fun _ ↦ min_le_right _ _
    have hhN_le : ∀ ω, hN ω ≤ N := fun _ ↦ min_le_right _ _
    have hgN_int : IsChoquetIntegrable ν gN := isChoquetIntegrable_of_bdd hν hgN_m fun ω ↦ by
      rw [abs_of_nonneg (hgN0 ω)]; exact hgN_le ω
    have hhN_int : IsChoquetIntegrable ν hN := isChoquetIntegrable_of_bdd hν hhN_m fun ω ↦ by
      rw [abs_of_nonneg (hhN0 ω)]; exact hhN_le ω
    have hbdd_le := choquetIntegral_add_le_of_isSubmodular_of_bdd_nonneg hν hsm hgN_m hhN_m
      hgN0 hhN0 hgN_le hhN_le
    have hmono_g := hgN_int.choquetIntegral_mono hν hg fun _ ↦ min_le_left _ _
    have hmono_h := hhN_int.choquetIntegral_mono hν hh fun _ ↦ min_le_left _ _
    have hFN_eq : (∫ t in Set.Ioi (0 : ℝ), F N t) =
        ∫ t in Set.Ioo (0 : ℝ) (N : ℝ), choquetUpperProfile ν (gN + hN) t := by
      dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp only [choquetUpperProfile_apply]; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Pi.add_apply, gN, hN]
      constructor
      · intro hlt
        rcases le_or_gt (g ω) (N : ℝ) with hg1 | hg1
        · rcases le_or_gt (h ω) (N : ℝ) with hh1 | hh1
          · rwa [min_eq_left hg1, min_eq_left hh1]
          · rw [min_eq_right hh1.le]; linarith [ht.2, le_min (hg0 ω) (Nat.cast_nonneg N)]
        · rw [min_eq_right hg1.le]; linarith [ht.2, le_min (hh0 ω) (Nat.cast_nonneg N)]
      · intro hlt; exact hlt.trans_le (add_le_add (min_le_left _ _) (min_le_left _ _))
    have hgNhN_int : IsChoquetIntegrable ν (gN + hN) :=
      isChoquetIntegrable_of_bdd hν (hgN_m.add hhN_m) fun ω ↦ by
        rw [Pi.add_apply, abs_of_nonneg (add_nonneg (hgN0 ω) (hhN0 ω))]
        exact add_le_add (hgN_le ω) (hhN_le ω)
    have hset_le :
        (∫ t in Set.Ioo (0 : ℝ) (N : ℝ), choquetUpperProfile ν (gN + hN) t) ≤
          choquetIntegral ν (gN + hN) := by
      rw [choquetIntegral_of_nonneg hν (hgN_m.add hhN_m) fun ω ↦ add_nonneg (hgN0 ω) (hhN0 ω)]
      exact setIntegral_mono_set hgNhN_int.integrableOn_upper
        (Filter.Eventually.of_forall fun t ↦ choquetUpperProfile_nonneg hν (hgN_m.add hhN_m) t)
        (Filter.Eventually.of_forall fun _ ht ↦ Ioo_subset_Ioi_self ht)
    linarith
  rw [choquetIntegral_of_nonneg hν hgh_int.measurable hgh0]
  exact le_of_tendsto hdct (Filter.Eventually.of_forall htrunc_le)

/-- Choquet's subadditivity theorem for bounded-below integrands: if `ν` is monotone and
submodular, and `g, h` are Choquet integrable and uniformly bounded below, then `g + h` is Choquet
integrable and `choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h`. -/
theorem choquetIntegral_add_le_of_isSubmodular_of_bddBelow (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hbdd : ∃ M : ℝ, ∀ ω, -M ≤ g ω ∧ -M ≤ h ω) :
    IsChoquetIntegrable ν (g + h) ∧
      choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h := by
  obtain ⟨M, hM⟩ := hbdd
  let g' : Ω → ℝ := fun ω ↦ g ω + M
  let h' : Ω → ℝ := fun ω ↦ h ω + M
  have hg'_int := hg.add_const hν M
  have hh'_int := hh.add_const hν M
  have hg'0 : ∀ ω, 0 ≤ g' ω := fun ω ↦ by dsimp only [g']; linarith [(hM ω).1]
  have hh'0 : ∀ ω, 0 ≤ h' ω := fun ω ↦ by dsimp only [h']; linarith [(hM ω).2]
  obtain ⟨hsum_int, hsum_le⟩ :=
    choquetIntegral_add_le_of_isSubmodular_of_nonneg hν hsm hg'_int hh'_int hg'0 hh'0
  have heq : (fun ω ↦ (g' + h') ω - 2 * M) = g + h := by
    ext ω; simp only [g', h', Pi.add_apply]; ring
  have hgh_int : IsChoquetIntegrable ν (g + h) := heq ▸ hsum_int.sub_const hν (2 * M)
  have hshift : (g' + h') = fun ω ↦ (g + h) ω + 2 * M := by
    ext ω; simp only [g', h', Pi.add_apply]; ring
  rw [hshift, hgh_int.choquetIntegral_add_const hν (2 * M),
    hg.choquetIntegral_add_const hν M, hh.choquetIntegral_add_const hν M] at hsum_le
  exact ⟨hgh_int, by linarith⟩

/-- If `ν` is monotone and submodular, `g, h` are measurable, and `|g|, |h|` are Choquet
integrable, then `g + h` is Choquet integrable. -/
theorem isChoquetIntegrable_add_of_isSubmodular_of_abs (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg : IsChoquetIntegrable ν (fun ω ↦ |g ω|))
    (hh : IsChoquetIntegrable ν (fun ω ↦ |h ω|)) : IsChoquetIntegrable ν (g + h) := by
  have hsum := (choquetIntegral_add_le_of_isSubmodular_of_nonneg hν hsm hg hh
    (fun ω ↦ abs_nonneg (g ω)) (fun ω ↦ abs_nonneg (h ω))).1
  exact IsChoquetIntegrable.of_abs_le hν (hsm.isSubadditive hν.empty)
    (hg_meas.add hh_meas) hsum fun ω ↦ abs_add_le (g ω) (h ω)

/-- Choquet's subadditivity theorem for general Choquet-integrable functions whose sum is Choquet
integrable, with respect to a monotone submodular capacity. -/
theorem choquetIntegral_add_le_of_isSubmodular (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hgh : IsChoquetIntegrable ν (g + h)) :
    choquetIntegral ν (g + h) ≤ choquetIntegral ν g + choquetIntegral ν h := by
  have h_trunc : ∀ {f : Ω → ℝ}, IsChoquetIntegrable ν f →
      (∀ M : ℕ, IsChoquetIntegrable ν (fun ω ↦ max (f ω) (-(M : ℝ)))) ∧
        Tendsto (fun M : ℕ ↦ choquetIntegral ν (fun ω ↦ max (f ω) (-(M : ℝ))))
          atTop (𝓝 (choquetIntegral ν f)) := fun {f} hf ↦ by
    let fM : ℕ → Ω → ℝ := fun M ω ↦ max (f ω) (-(M : ℝ))
    have hfM_meas : ∀ M, Measurable (fM M) := fun _ ↦ hf.measurable.max measurable_const
    have hup_eq : ∀ M, ∀ t ∈ Set.Ioi (0 : ℝ),
        choquetUpperProfile ν (fM M) t = choquetUpperProfile ν f t := fun M t ht ↦ by
      simp only [choquetUpperProfile_apply]; congr 1; ext ω
      simp only [fM, Set.mem_ofPred_eq, lt_max_iff]
      have hnot : ¬ t < -(M : ℝ) := by linarith [mem_Ioi.mp ht, Nat.cast_nonneg (α := ℝ) M]
      simp [hnot]
    have hlow_eq : ∀ M, ∀ t ∈ Set.Iio (0 : ℝ),
        choquetLowerProfile ν (fM M) t =
          (Set.Ici (-(M : ℝ))).indicator (choquetLowerProfile ν f) t := fun M t _ ↦ by
      by_cases htM : -(M : ℝ) ≤ t
      · rw [indicator_of_mem htM, choquetLowerProfile_apply, choquetLowerProfile_apply]
        congr 2; ext ω
        simp only [fM, Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr htM, or_false]
      · rw [indicator_of_notMem htM, choquetLowerProfile_apply]
        have huniv : {ω | t < fM M ω} = Set.univ := eq_univ_of_forall fun ω ↦ by
          simp only [fM, Set.mem_ofPred_eq, lt_max_iff]; right; exact not_le.mp htM
        rw [huniv, sub_self]
    have hfM_int : ∀ M, IsChoquetIntegrable ν (fM M) := fun M ↦ ⟨hfM_meas M,
      hf.integrableOn_upper.congr_fun (fun t ht ↦ (hup_eq M t ht).symm) measurableSet_Ioi,
      (hf.integrableOn_lower.indicator measurableSet_Ici).congr_fun
        (fun t ht ↦ (hlow_eq M t ht).symm) measurableSet_Iio⟩
    refine ⟨hfM_int, ?_⟩
    have hup_tend : Tendsto (fun M : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν (fM M) t)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν f t)) :=
      tendsto_const_nhds.congr fun M ↦
        (setIntegral_congr_fun measurableSet_Ioi (hup_eq M)).symm
    have hlow_tend : Tendsto (fun M : ℕ ↦ ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν (fM M) t)
        atTop (𝓝 (∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν f t)) := by
      refine tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Iio (0 : ℝ)))
        (F := fun M t ↦ choquetLowerProfile ν (fM M) t)
        (f := choquetLowerProfile ν f) (bound := fun t ↦ |choquetLowerProfile ν f t|)
        (fun M ↦ (measurable_choquetLowerProfile hν (hfM_meas M)).aestronglyMeasurable)
        hf.integrableOn_lower.norm
        (fun M ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
          rw [hlow_eq M t ht, Real.norm_eq_abs]
          by_cases htM : -(M : ℝ) ≤ t
          · rw [indicator_of_mem htM]
          · rw [indicator_of_notMem htM, abs_zero]; exact abs_nonneg _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-t)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
          have htM : -(M : ℝ) ≤ t := by
            have h1 : -t < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr hM)
            linarith
          dsimp only
          rw [hlow_eq M t ht, indicator_of_mem htM])
    have hsum := hup_tend.add hlow_tend
    simp_rw [← choquetIntegral_eq_add_profiles hν (hfM_meas _),
      ← choquetIntegral_eq_add_profiles hν hf.measurable] at hsum
    exact hsum
  obtain ⟨hgM_int, hgM_tend⟩ := h_trunc hg
  obtain ⟨hhM_int, hhM_tend⟩ := h_trunc hh
  have hle_M : ∀ M : ℕ, choquetIntegral ν (g + h) ≤
      choquetIntegral ν (fun ω ↦ max (g ω) (-(M : ℝ))) +
        choquetIntegral ν (fun ω ↦ max (h ω) (-(M : ℝ))) := fun M ↦ by
    obtain ⟨hsum_int, hsum_le⟩ := choquetIntegral_add_le_of_isSubmodular_of_bddBelow hν hsm
      (hgM_int M) (hhM_int M) ⟨(M : ℝ), fun _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩⟩
    have hmono := hgh.choquetIntegral_mono hν hsum_int fun _ ↦
      add_le_add (le_max_left _ _) (le_max_left _ _)
    exact hmono.trans hsum_le
  exact ge_of_tendsto (hgM_tend.add hhM_tend) (Filter.Eventually.of_forall hle_M)

/-- Dual profile integrability for supermodular capacities: if `ν` is monotone and supermodular and
`g, h` are Choquet integrable, then `choquetLowerProfile ν (g + h)` is Lebesgue integrable on
`(-∞, 0)`. -/
theorem integrableOn_choquetLowerProfile_add_of_isSupermodular (hν : SetCapacity.IsMonotone ν)
    (hsup : SetCapacity.IsSupermodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) :
    IntegrableOn (choquetLowerProfile ν (g + h)) (Set.Iio (0 : ℝ)) volume := by
  have hg_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-g) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hg
  have hh_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-h) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hh
  have hup := integrableOn_choquetUpperProfile_add_of_isSubmodular
    hν.conjugate hsup.conjugate hg_neg hh_neg
  have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg_add] at hup
  have hcomp_ae : choquetUpperProfile (SetCapacity.conjugate ν) (-(g + h)) =ᵐ[volume]
      fun t ↦ -choquetLowerProfile ν (g + h) (-t) := by
    refine (choquetUpperProfile_ae_eq_level_le hν.conjugate
      (hg.measurable.add hh.measurable).neg).trans (Filter.Eventually.of_forall fun t ↦ ?_)
    have hcompl : ({ω | t ≤ (-(g + h)) ω})ᶜ = {ω | -t < (g + h) ω} := by
      ext ω; simp only [mem_compl_iff, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, not_le]
      constructor <;> intro h1 <;> linarith
    dsimp only
    rw [SetCapacity.conjugate_apply, hcompl, choquetLowerProfile_apply]
    ring
  have h_int_neg : IntegrableOn (fun t ↦ choquetLowerProfile ν (g + h) (-t))
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := (hup.congr_fun_ae (ae_restrict_of_ae hcomp_ae)).neg
    have hneg_fn : (-fun t ↦ -choquetLowerProfile ν (g + h) (-t)) =
        fun t ↦ choquetLowerProfile ν (g + h) (-t) := by ext t; simp
    rwa [hneg_fn] at h1
  exact (integrableOn_Ioi_comp_neg_iff (choquetLowerProfile ν (g + h))).mp h_int_neg

/-- Dual Choquet superadditivity theorem for nonpositive integrands: for a monotone, supermodular
capacity `ν` and nonpositive Choquet-integrable functions `g, h`, their sum `g + h` is Choquet
integrable and satisfies `choquetIntegral ν g + choquetIntegral ν h ≤ choquetIntegral ν (g + h)`.
-/
theorem le_choquetIntegral_add_of_isSupermodular_of_nonpos (hν : SetCapacity.IsMonotone ν)
    (hsup : SetCapacity.IsSupermodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hg0 : ∀ ω, g ω ≤ 0) (hh0 : ∀ ω, h ω ≤ 0) :
    IsChoquetIntegrable ν (g + h) ∧
      choquetIntegral ν g + choquetIntegral ν h ≤ choquetIntegral ν (g + h) := by
  have hg_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-g) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hg
  have hh_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-h) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hh
  obtain ⟨hsum_int, hsum_le⟩ := choquetIntegral_add_le_of_isSubmodular_of_nonneg
    hν.conjugate hsup.conjugate hg_neg hh_neg
    (fun ω ↦ neg_nonneg.mpr (hg0 ω)) (fun ω ↦ neg_nonneg.mpr (hh0 ω))
  have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg_add] at hsum_int hsum_le
  have hgh_int : IsChoquetIntegrable ν (g + h) := by
    have heq : -(-(g + h)) = g + h := neg_neg (g + h)
    rw [← heq, isChoquetIntegrable_neg_iff hν]; exact hsum_int
  rw [choquetIntegral_neg hν.conjugate (hg.measurable.add hh.measurable),
    choquetIntegral_neg hν.conjugate hg.measurable,
    choquetIntegral_neg hν.conjugate hh.measurable,
    hν.isCapacity.conjugate_conjugate] at hsum_le
  exact ⟨hgh_int, by linarith⟩

/-- Dual Choquet superadditivity theorem for bounded-above integrands: if `ν` is monotone and
supermodular, and `g, h` are Choquet integrable and uniformly bounded above, then `g + h` is
Choquet integrable and `choquetIntegral ν g + choquetIntegral ν h ≤ choquetIntegral ν (g + h)`.
-/
theorem le_choquetIntegral_add_of_isSupermodular_of_bddAbove (hν : SetCapacity.IsMonotone ν)
    (hsup : SetCapacity.IsSupermodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hbdd : ∃ M : ℝ, ∀ ω, g ω ≤ M ∧ h ω ≤ M) :
    IsChoquetIntegrable ν (g + h) ∧
      choquetIntegral ν g + choquetIntegral ν h ≤ choquetIntegral ν (g + h) := by
  obtain ⟨M, hM⟩ := hbdd
  have hg_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-g) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hg
  have hh_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-h) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hh
  obtain ⟨hsum_int, hsum_le⟩ := choquetIntegral_add_le_of_isSubmodular_of_bddBelow
    hν.conjugate hsup.conjugate hg_neg hh_neg
    ⟨M, fun ω ↦ ⟨neg_le_neg (hM ω).1, neg_le_neg (hM ω).2⟩⟩
  have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg_add] at hsum_int hsum_le
  have hgh_int : IsChoquetIntegrable ν (g + h) := by
    have heq : -(-(g + h)) = g + h := neg_neg (g + h)
    rw [← heq, isChoquetIntegrable_neg_iff hν]; exact hsum_int
  rw [choquetIntegral_neg hν.conjugate (hg.measurable.add hh.measurable),
    choquetIntegral_neg hν.conjugate hg.measurable,
    choquetIntegral_neg hν.conjugate hh.measurable,
    hν.isCapacity.conjugate_conjugate] at hsum_le
  exact ⟨hgh_int, by linarith⟩

/-- If `ν` is monotone and supermodular, `g, h` are measurable, and `|g|, |h|` are Choquet
integrable with respect to `SetCapacity.conjugate ν`, then `g + h` is Choquet integrable with
respect to `ν`. -/
theorem isChoquetIntegrable_add_of_isSupermodular_of_abs_conjugate
    (hν : SetCapacity.IsMonotone ν) (hsup : SetCapacity.IsSupermodular ν)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg : IsChoquetIntegrable (SetCapacity.conjugate ν) (fun ω ↦ |g ω|))
    (hh : IsChoquetIntegrable (SetCapacity.conjugate ν) (fun ω ↦ |h ω|)) :
    IsChoquetIntegrable ν (g + h) := by
  have hg_abs_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (fun ω ↦ |(-g) ω|) := by
    simpa only [Pi.neg_apply, abs_neg] using hg
  have hh_abs_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (fun ω ↦ |(-h) ω|) := by
    simpa only [Pi.neg_apply, abs_neg] using hh
  have hsum := isChoquetIntegrable_add_of_isSubmodular_of_abs hν.conjugate hsup.conjugate
    hg_meas.neg hh_meas.neg hg_abs_neg hh_abs_neg
  have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg_add] at hsum
  have heq : -(-(g + h)) = g + h := neg_neg (g + h)
  rw [← heq, isChoquetIntegrable_neg_iff hν]
  exact hsum

/-- Dual Choquet superadditivity theorem for general Choquet-integrable functions whose sum is
Choquet integrable, with respect to a monotone supermodular capacity. -/
theorem le_choquetIntegral_add_of_isSupermodular (hν : SetCapacity.IsMonotone ν)
    (hsup : SetCapacity.IsSupermodular ν) (hg : IsChoquetIntegrable ν g)
    (hh : IsChoquetIntegrable ν h) (hgh : IsChoquetIntegrable ν (g + h)) :
    choquetIntegral ν g + choquetIntegral ν h ≤ choquetIntegral ν (g + h) := by
  have hg_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-g) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hg
  have hh_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-h) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hh
  have hgh_neg : IsChoquetIntegrable (SetCapacity.conjugate ν) (-(g + h)) := by
    rw [isChoquetIntegrable_neg_iff hν.conjugate, hν.isCapacity.conjugate_conjugate]; exact hgh
  have hsub := choquetIntegral_add_le_of_isSubmodular hν.conjugate hsup.conjugate
    hg_neg hh_neg (by
      have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
      rwa [hneg_add])
  have hneg_add : -g + -h = -(g + h) := by ext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg_add, choquetIntegral_neg hν.conjugate (hg.measurable.add hh.measurable),
    choquetIntegral_neg hν.conjugate hg.measurable,
    choquetIntegral_neg hν.conjugate hh.measurable,
    hν.isCapacity.conjugate_conjugate] at hsub
  linarith

end Subadditivity

/-! ### Sharpness and Separation Witnesses -/

section Witnesses

/-- Strict subadditivity witness on `ℕ` with `supWeightCapacity (fun n ↦ (2⁻¹ : ℝ) ^ n)`: the
indicators of `{0}` and `{1}` give `1 < 3 / 2`. -/
theorem choquetIntegral_supWeightCapacity_strict_subadditive :
    let ν := SetCapacity.supWeightCapacity (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n)
    let g : ℕ → ℝ := ({0} : Set ℕ).indicator 1
    let h : ℕ → ℝ := ({1} : Set ℕ).indicator 1
    choquetIntegral ν (g + h) = 1 ∧ choquetIntegral ν g + choquetIntegral ν h = 3 / 2 ∧
      choquetIntegral ν (g + h) < choquetIntegral ν g + choquetIntegral ν h := by
  let w : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ n
  let ν := SetCapacity.supWeightCapacity w
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  have hbdd : BddAbove (Set.range w) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hν := SetCapacity.isMonotone_supWeightCapacity hw0 hbdd
  have hg : choquetIntegral ν (({0} : Set ℕ).indicator 1) = 1 := by
    rw [choquetIntegral_indicator_one hν, SetCapacity.supWeightCapacity_singleton]; norm_num [w]
  have hh : choquetIntegral ν (({1} : Set ℕ).indicator 1) = 1 / 2 := by
    rw [choquetIntegral_indicator_one hν, SetCapacity.supWeightCapacity_singleton]; norm_num [w]
  have hsum_ind : ({0} : Set ℕ).indicator (1 : ℕ → ℝ) + ({1} : Set ℕ).indicator 1 =
      ({0, 1} : Set ℕ).indicator 1 := by
    ext n; by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]
  have hgh : choquetIntegral ν (({0} : Set ℕ).indicator 1 + ({1} : Set ℕ).indicator 1) = 1 := by
    rw [hsum_ind, choquetIntegral_indicator_one hν]
    have hunion : ({0, 1} : Set ℕ) = {0} ∪ {1} := Set.insert_eq 0 {1}
    rw [hunion, SetCapacity.supWeightCapacity_union hw0 hbdd,
      SetCapacity.supWeightCapacity_singleton, SetCapacity.supWeightCapacity_singleton]
    norm_num [w]
  exact ⟨hgh, by rw [hg, hh]; norm_num, by rw [hgh, hg, hh]; norm_num⟩

/-- Failure of Choquet subadditivity for the supermodular unanimity capacity
`SetCapacity.unanimityBoolCapacity` on `Bool`: the indicators of `{true}` and `{false}` give
`0 < 1`. -/
theorem choquetIntegral_unanimityBoolCapacity_not_subadditive :
    let ν := SetCapacity.unanimityBoolCapacity
    let g : Bool → ℝ := ({true} : Set Bool).indicator 1
    let h : Bool → ℝ := ({false} : Set Bool).indicator 1
    choquetIntegral ν (g + h) = 1 ∧ choquetIntegral ν g + choquetIntegral ν h = 0 ∧
      choquetIntegral ν g + choquetIntegral ν h < choquetIntegral ν (g + h) := by
  have hν := SetCapacity.isMonotone_unanimityBoolCapacity
  have ht_ne : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
    have hf : false ∈ ({true} : Set Bool) := h ▸ mem_univ false; simp at hf
  have hf_ne : ({false} : Set Bool) ≠ Set.univ := fun h ↦ by
    have ht : true ∈ ({false} : Set Bool) := h ▸ mem_univ true; simp at ht
  have hg :
      choquetIntegral SetCapacity.unanimityBoolCapacity (({true} : Set Bool).indicator 1) = 0 := by
    rw [choquetIntegral_indicator_one hν, SetCapacity.unanimityBoolCapacity_of_ne_univ ht_ne]
  have hh :
      choquetIntegral SetCapacity.unanimityBoolCapacity (({false} : Set Bool).indicator 1) = 0 := by
    rw [choquetIntegral_indicator_one hν, SetCapacity.unanimityBoolCapacity_of_ne_univ hf_ne]
  have hsum_ind :
      ({true} : Set Bool).indicator (1 : Bool → ℝ) + ({false} : Set Bool).indicator 1 =
        (Set.univ : Set Bool).indicator 1 := by
    ext b; cases b <;> simp
  have hgh : choquetIntegral SetCapacity.unanimityBoolCapacity
      (({true} : Set Bool).indicator 1 + ({false} : Set Bool).indicator 1) = 1 := by
    rw [hsum_ind, choquetIntegral_indicator_one hν, SetCapacity.unanimityBoolCapacity_univ]
  exact ⟨hgh, by linarith, by linarith⟩

/-- Three-point monotone, subadditive, order-continuous capacity on `Fin 3`: assigns `0` to `∅`,
`2` to `Set.univ`, and `1` to every nonempty proper subset. -/
noncomputable def threePointSubaddCap (A : Set (Fin 3)) : ℝ := by
  classical exact if A = ∅ then 0 else if A = Set.univ then 2 else 1

/-- Unapplied definitional equation for `threePointSubaddCap`. -/
theorem threePointSubaddCap_def :
    threePointSubaddCap = fun A : Set (Fin 3) ↦
      @ite ℝ (A = ∅) (Classical.propDecidable _) 0
        (@ite ℝ (A = Set.univ) (Classical.propDecidable _) 2 1) := by
  unfold threePointSubaddCap; rfl

/-- Pointwise evaluation equation for `threePointSubaddCap`. -/
@[simp, grind =] theorem threePointSubaddCap_apply (A : Set (Fin 3)) :
    threePointSubaddCap A =
      @ite ℝ (A = ∅) (Classical.propDecidable _) 0
        (@ite ℝ (A = Set.univ) (Classical.propDecidable _) 2 1) := by
  unfold threePointSubaddCap; rfl

/-- `threePointSubaddCap` vanishes on `∅`. -/
theorem threePointSubaddCap_empty : threePointSubaddCap ∅ = 0 := by
  classical simp [threePointSubaddCap_apply]

/-- `threePointSubaddCap` takes value `2` on `Set.univ`. -/
theorem threePointSubaddCap_univ : threePointSubaddCap Set.univ = 2 := by
  classical
  have hne : (Set.univ : Set (Fin 3)) ≠ ∅ := Set.univ_nonempty.ne_empty
  simp [threePointSubaddCap_apply, hne]

/-- `threePointSubaddCap` takes value `1` on any nonempty proper subset of `Fin 3`. -/
theorem threePointSubaddCap_of_ne_empty_of_ne_univ {A : Set (Fin 3)} (h0 : A ≠ ∅)
    (h1 : A ≠ Set.univ) : threePointSubaddCap A = 1 := by
  classical simp [threePointSubaddCap_apply, h0, h1]

/-- `threePointSubaddCap` is a monotone capacity on `Fin 3`. -/
theorem isMonotone_threePointSubaddCap : SetCapacity.IsMonotone threePointSubaddCap := by
  refine ⟨⟨fun A _ ↦ ?_, threePointSubaddCap_empty⟩, fun A B _ _ hAB ↦ ?_⟩
  · by_cases hA0 : A = ∅
    · rw [hA0, threePointSubaddCap_empty]
    · by_cases hA1 : A = Set.univ
      · rw [hA1, threePointSubaddCap_univ]; norm_num
      · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hA0 hA1]; norm_num
  · by_cases hA0 : A = ∅
    · rw [hA0, threePointSubaddCap_empty]
      by_cases hB0 : B = ∅
      · rw [hB0, threePointSubaddCap_empty]
      · by_cases hB1 : B = Set.univ
        · rw [hB1, threePointSubaddCap_univ]; norm_num
        · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hB0 hB1]; norm_num
    · have hB0 : B ≠ ∅ := fun h ↦ hA0 (subset_empty_iff.mp (h ▸ hAB))
      by_cases hA1 : A = Set.univ
      · have hB1 : B = Set.univ := univ_subset_iff.mp (hA1 ▸ hAB)
        rw [hA1, hB1]
      · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hA0 hA1]
        by_cases hB1 : B = Set.univ
        · rw [hB1, threePointSubaddCap_univ]; norm_num
        · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hB0 hB1]

/-- `threePointSubaddCap` is subadditive on `Fin 3`. -/
theorem isSubadditive_threePointSubaddCap : SetCapacity.IsSubadditive threePointSubaddCap := by
  intro A B _ _ _
  by_cases hA0 : A = ∅
  · rw [hA0, empty_union, threePointSubaddCap_empty, zero_add]
  · by_cases hB0 : B = ∅
    · rw [hB0, union_empty, threePointSubaddCap_empty, add_zero]
    · have hA1 : 1 ≤ threePointSubaddCap A := by
        by_cases hAu : A = Set.univ
        · rw [hAu, threePointSubaddCap_univ]; norm_num
        · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hA0 hAu]
      have hB1 : 1 ≤ threePointSubaddCap B := by
        by_cases hBu : B = Set.univ
        · rw [hBu, threePointSubaddCap_univ]; norm_num
        · rw [threePointSubaddCap_of_ne_empty_of_ne_univ hB0 hBu]
      have hAB2 : threePointSubaddCap (A ∪ B) ≤ 2 := by
        rw [← threePointSubaddCap_univ]
        exact isMonotone_threePointSubaddCap.mono trivial trivial (subset_univ _)
      linarith

/-- `threePointSubaddCap` is order-continuous on `Fin 3`. -/
theorem isContinuous_threePointSubaddCap : SetCapacity.IsContinuous threePointSubaddCap := by
  have habove : SetCapacity.IsContinuousFromAbove threePointSubaddCap := by
    rw [SetCapacity.isContinuousFromAbove_iff]
    intro A _ hanti
    let I : Set (Fin 3) := ⋂ n, A n
    have hex : ∀ x : Fin 3, x ∉ I → ∃ n, x ∉ A n := fun x hx ↦ by
      simpa only [I, mem_iInter, not_forall] using hx
    classical
    let stage : Fin 3 → ℕ := fun x ↦ if hx : x ∉ I then (hex x hx).choose else 0
    let N : ℕ := Finset.univ.sup stage
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only
    have hAn : A n = I := subset_antisymm (fun x hx ↦ by
      by_contra hxI
      have hle : stage x ≤ n := (Finset.le_sup (f := stage) (Finset.mem_univ x)).trans hn
      have hchoose : x ∉ A (stage x) := by
        simp only [stage, hxI]; exact (hex x hxI).choose_spec
      exact hchoose (hanti hle hx)) (iInter_subset A n)
    rw [hAn]
  exact isMonotone_threePointSubaddCap.isContinuous_of_isSubadditive_of_isContinuousFromAbove
    isSubadditive_threePointSubaddCap habove

/-- Failure of Choquet subadditivity without submodularity: for the monotone, subadditive,
order-continuous capacity `threePointSubaddCap`, `g = {0, 1}.indicator 1` and
`h = {1, 2}.indicator 1` satisfy `choquetIntegral threePointSubaddCap (g + h) = 3 > 2`. -/
theorem choquetIntegral_threePointSubaddCap_not_subadditive :
    let g : Fin 3 → ℝ := ({0, 1} : Set (Fin 3)).indicator 1
    let h : Fin 3 → ℝ := ({1, 2} : Set (Fin 3)).indicator 1
    choquetIntegral threePointSubaddCap (g + h) = 3 ∧
      choquetIntegral threePointSubaddCap g + choquetIntegral threePointSubaddCap h = 2 ∧
      choquetIntegral threePointSubaddCap g + choquetIntegral threePointSubaddCap h <
        choquetIntegral threePointSubaddCap (g + h) := by
  let g : Fin 3 → ℝ := ({0, 1} : Set (Fin 3)).indicator 1
  let h : Fin 3 → ℝ := ({1, 2} : Set (Fin 3)).indicator 1
  have hν := isMonotone_threePointSubaddCap
  have h01_0 : ({0, 1} : Set (Fin 3)) ≠ ∅ := (Set.insert_nonempty _ _).ne_empty
  have h01_u : ({0, 1} : Set (Fin 3)) ≠ Set.univ := fun heq ↦ by
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := heq ▸ mem_univ 2
    simp at h2
  have h12_0 : ({1, 2} : Set (Fin 3)) ≠ ∅ := (Set.insert_nonempty _ _).ne_empty
  have h12_u : ({1, 2} : Set (Fin 3)) ≠ Set.univ := fun heq ↦ by
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := heq ▸ mem_univ 0
    simp at h0
  have h1_0 : ({1} : Set (Fin 3)) ≠ ∅ := (Set.singleton_nonempty 1).ne_empty
  have h1_u : ({1} : Set (Fin 3)) ≠ Set.univ := fun heq ↦ by
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ mem_univ 0
    simp at h0
  have hg : choquetIntegral threePointSubaddCap g = 1 := by
    rw [choquetIntegral_indicator_one hν,
      threePointSubaddCap_of_ne_empty_of_ne_univ h01_0 h01_u]
  have hh : choquetIntegral threePointSubaddCap h = 1 := by
    rw [choquetIntegral_indicator_one hν,
      threePointSubaddCap_of_ne_empty_of_ne_univ h12_0 h12_u]
  have hgh0 : ∀ ω, 0 ≤ (g + h) ω := fun ω ↦ add_nonneg
    (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hval0 : (g + h) 0 = 1 := by simp [g, h]
  have hval1 : (g + h) 1 = 2 := by simp [g, h]; norm_num
  have hval2 : (g + h) 2 = 1 := by simp [g, h]
  have hcases : ∀ ω : Fin 3, ω = 0 ∨ ω = 1 ∨ ω = 2 := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | _ | k
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · omega
  have hprof : ∀ t ∈ Set.Ioi (0 : ℝ),
      choquetUpperProfile threePointSubaddCap (g + h) t =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) t +
          (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) t := fun t ht ↦ by
    rw [mem_Ioi] at ht
    by_cases ht1 : t < 1
    · have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
      have hnt12 : t ∉ Set.Ico (1 : ℝ) 2 := fun h12 ↦ ht1.not_ge h12.1
      have huniv : {ω | t < (g + h) ω} = Set.univ := eq_univ_of_forall fun ω ↦ by
        rcases hcases ω with rfl | rfl | rfl
        · rw [Set.mem_ofPred_eq, hval0]; exact ht1
        · rw [Set.mem_ofPred_eq, hval1]; linarith
        · rw [Set.mem_ofPred_eq, hval2]; exact ht1
      rw [indicator_of_mem ht01, indicator_of_notMem hnt12, add_zero,
        choquetUpperProfile_apply, huniv, threePointSubaddCap_univ]
    · by_cases ht2 : t < 2
      · have hnt01 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h01 ↦ ht1 h01.2
        have ht12 : t ∈ Set.Ico (1 : ℝ) 2 := ⟨not_lt.mp ht1, ht2⟩
        have hsing : {ω | t < (g + h) ω} = {1} := by
          ext ω; rw [Set.mem_ofPred_eq, mem_singleton_iff]
          rcases hcases ω with rfl | rfl | rfl
          · rw [hval0]
            exact ⟨fun hlt ↦ absurd hlt ht1, fun h0 ↦ absurd (Fin.ext_iff.mp h0) (by decide)⟩
          · rw [hval1]
            exact ⟨fun _ ↦ rfl, fun _ ↦ ht2⟩
          · rw [hval2]
            exact ⟨fun hlt ↦ absurd hlt ht1, fun h2 ↦ absurd (Fin.ext_iff.mp h2) (by decide)⟩
        rw [indicator_of_notMem hnt01, indicator_of_mem ht12, zero_add,
          choquetUpperProfile_apply, hsing,
          threePointSubaddCap_of_ne_empty_of_ne_univ h1_0 h1_u]
      · have hnt01 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h01 ↦ ht1 h01.2
        have hnt12 : t ∉ Set.Ico (1 : ℝ) 2 := fun h12 ↦ ht2 h12.2
        have hempty : {ω | t < (g + h) ω} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
          rcases hcases ω with rfl | rfl | rfl
          · rw [Set.mem_ofPred_eq, hval0] at hω; linarith [not_lt.mp ht1]
          · rw [Set.mem_ofPred_eq, hval1] at hω; linarith [not_lt.mp ht2]
          · rw [Set.mem_ofPred_eq, hval2] at hω; linarith [not_lt.mp ht1]
        rw [indicator_of_notMem hnt01, indicator_of_notMem hnt12, add_zero,
          choquetUpperProfile_apply, hempty, threePointSubaddCap_empty]
  have hint1 : IntegrableOn (fun t ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) t)
      (Set.Ioi (0 : ℝ)) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioo 0 1) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ioo]
    exact (hc.integrable_indicator measurableSet_Ioo).integrableOn
  have hint2 : IntegrableOn (fun t ↦ (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioi (0 : ℝ)) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico 1 2) volume := by
      rw [integrableOn_const_iff]; right; simp [Real.volume_Ico]
    exact (hc.integrable_indicator measurableSet_Ico).integrableOn
  have hIco_sub : Set.Ico (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦
    lt_of_lt_of_le zero_lt_one hx.1
  have hgh : choquetIntegral threePointSubaddCap (g + h) = 3 := by
    rw [choquetIntegral_of_nonneg hν (measurable_from_top.add measurable_from_top) hgh0,
      setIntegral_congr_fun measurableSet_Ioi hprof,
      integral_add hint1 hint2,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      setIntegral_const, Measure.real, Real.volume_Ioo,
      setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hIco_sub,
      setIntegral_const, Measure.real, Real.volume_Ico]
    norm_num
  dsimp only
  exact ⟨hgh, by linarith, by linarith⟩

/-- Capacity on `ℕ` assigning `0` to finite subsets and `1` to infinite subsets. -/
noncomputable def natFiniteZeroCap (A : Set ℕ) : ℝ := by
  classical exact if A.Finite then 0 else 1

/-- Unapplied definitional equation for `natFiniteZeroCap`. -/
theorem natFiniteZeroCap_def :
    natFiniteZeroCap = fun A : Set ℕ ↦ @ite ℝ A.Finite (Classical.propDecidable _) 0 1 := by
  unfold natFiniteZeroCap; rfl

/-- Pointwise evaluation equation for `natFiniteZeroCap`. -/
@[simp, grind =] theorem natFiniteZeroCap_apply (A : Set ℕ) :
    natFiniteZeroCap A = @ite ℝ A.Finite (Classical.propDecidable _) 0 1 := by
  unfold natFiniteZeroCap; rfl

/-- `natFiniteZeroCap` vanishes on finite subsets of `ℕ`. -/
theorem natFiniteZeroCap_of_finite {A : Set ℕ} (hA : A.Finite) : natFiniteZeroCap A = 0 := by
  classical simp [natFiniteZeroCap_apply, hA]

/-- `natFiniteZeroCap` equals `1` on infinite subsets of `ℕ`. -/
theorem natFiniteZeroCap_of_infinite {A : Set ℕ} (hA : A.Infinite) : natFiniteZeroCap A = 1 := by
  classical
  have hnf : ¬ A.Finite := hA
  simp [natFiniteZeroCap_apply, hnf]

/-- `natFiniteZeroCap` vanishes on `∅`. -/
theorem natFiniteZeroCap_empty : natFiniteZeroCap ∅ = 0 :=
  natFiniteZeroCap_of_finite finite_empty

/-- `natFiniteZeroCap` equals `1` on `Set.univ : Set ℕ`. -/
theorem natFiniteZeroCap_univ : natFiniteZeroCap Set.univ = 1 :=
  natFiniteZeroCap_of_infinite infinite_univ

/-- `natFiniteZeroCap` is a monotone capacity on `ℕ`. -/
theorem isMonotone_natFiniteZeroCap : SetCapacity.IsMonotone natFiniteZeroCap := by
  refine ⟨⟨fun A _ ↦ ?_, natFiniteZeroCap_empty⟩, fun A B _ _ hAB ↦ ?_⟩
  · by_cases hA : A.Finite
    · rw [natFiniteZeroCap_of_finite hA]
    · rw [natFiniteZeroCap_of_infinite hA]; norm_num
  · by_cases hA : A.Finite
    · rw [natFiniteZeroCap_of_finite hA]
      by_cases hB : B.Finite
      · rw [natFiniteZeroCap_of_finite hB]
      · rw [natFiniteZeroCap_of_infinite hB]; norm_num
    · have hB : B.Infinite := fun hBf ↦ hA (hBf.subset hAB)
      rw [natFiniteZeroCap_of_infinite hA, natFiniteZeroCap_of_infinite hB]

/-- `natFiniteZeroCap` is submodular on `ℕ`. -/
theorem isSubmodular_natFiniteZeroCap : SetCapacity.IsSubmodular natFiniteZeroCap := by
  intro A B _ _
  have hle1 : ∀ S : Set ℕ, natFiniteZeroCap S ≤ 1 := fun S ↦ by
    by_cases hS : S.Finite
    · rw [natFiniteZeroCap_of_finite hS]; norm_num
    · rw [natFiniteZeroCap_of_infinite hS]
  by_cases hA : A.Finite
  · have hAB_int : (A ∩ B).Finite := hA.subset inter_subset_left
    rw [natFiniteZeroCap_of_finite hA, natFiniteZeroCap_of_finite hAB_int, zero_add, add_zero]
    by_cases hB : B.Finite
    · rw [natFiniteZeroCap_of_finite (hA.union hB), natFiniteZeroCap_of_finite hB]
    · rw [natFiniteZeroCap_of_infinite (fun hU ↦ hB (hU.subset subset_union_right)),
        natFiniteZeroCap_of_infinite hB]
  · by_cases hB : B.Finite
    · have hAB_int : (A ∩ B).Finite := hB.subset inter_subset_right
      rw [natFiniteZeroCap_of_finite hB, natFiniteZeroCap_of_finite hAB_int, add_zero, add_zero,
        natFiniteZeroCap_of_infinite hA,
        natFiniteZeroCap_of_infinite (fun hU ↦ hA (hU.subset subset_union_left))]
    · rw [natFiniteZeroCap_of_infinite hA, natFiniteZeroCap_of_infinite hB]
      linarith [hle1 (A ∪ B), hle1 (A ∩ B)]

/-- Even for the monotone, submodular capacity `natFiniteZeroCap` on `ℕ`, Choquet integrability of
the sum `g + h` can fail when `g` and `h` are unbounded below. -/
theorem exists_not_isChoquetIntegrable_add_natFiniteZeroCap :
    ∃ g h : ℕ → ℝ,
      IsChoquetIntegrable natFiniteZeroCap g ∧ IsChoquetIntegrable natFiniteZeroCap h ∧
        choquetIntegral natFiniteZeroCap g = 0 ∧ choquetIntegral natFiniteZeroCap h = 0 ∧
        ¬ IsChoquetIntegrable natFiniteZeroCap (g + h) := by
  let g : ℕ → ℝ := fun n ↦ if Even n then -((n / 2 : ℕ) : ℝ) else 0
  let h : ℕ → ℝ := fun n ↦ if Even n then 0 else -((n / 2 : ℕ) : ℝ)
  have hg_nonpos : ∀ n, g n ≤ 0 := fun n ↦ by
    dsimp only [g]; split_ifs <;> [exact neg_nonpos.mpr (Nat.cast_nonneg _); exact le_rfl]
  have hh_nonpos : ∀ n, h n ≤ 0 := fun n ↦ by
    dsimp only [h]; split_ifs <;> [exact le_rfl; exact neg_nonpos.mpr (Nat.cast_nonneg _)]
  have hg_low : ∀ t < 0, choquetLowerProfile natFiniteZeroCap g t = 0 := fun t ht ↦ by
    have hinf : {n | t < g n}.Infinite := by
      have hsub : Set.range (fun k : ℕ ↦ 2 * k + 1) ⊆ {n | t < g n} := by
        rintro _ ⟨k, rfl⟩
        have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have hval : g (2 * k + 1) = 0 := ite_eq_right_iff.mpr fun hev ↦ absurd hev hodd
        rw [Set.mem_ofPred_eq, hval]
        exact ht
      exact Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b hab ↦ by omega)
    rw [choquetLowerProfile_apply, natFiniteZeroCap_of_infinite hinf, natFiniteZeroCap_univ,
      sub_self]
  have hh_low : ∀ t < 0, choquetLowerProfile natFiniteZeroCap h t = 0 := fun t ht ↦ by
    have hinf : {n | t < h n}.Infinite := by
      have hsub : Set.range (fun k : ℕ ↦ 2 * k) ⊆ {n | t < h n} := by
        rintro _ ⟨k, rfl⟩
        have heven : Even (2 * k) := even_two_mul k
        have hval : h (2 * k) = 0 := ite_eq_left_iff.mpr fun hne ↦ absurd heven hne
        rw [Set.mem_ofPred_eq, hval]
        exact ht
      exact Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b hab ↦ by omega)
    rw [choquetLowerProfile_apply, natFiniteZeroCap_of_infinite hinf, natFiniteZeroCap_univ,
      sub_self]
  have hg_int : IsChoquetIntegrable natFiniteZeroCap g := by
    rw [isChoquetIntegrable_iff_of_nonpos isMonotone_natFiniteZeroCap.isCapacity hg_nonpos]
    exact ⟨measurable_from_top, integrableOn_zero.congr_fun
      (fun t ht ↦ (hg_low t (mem_Iio.mp ht)).symm) measurableSet_Iio⟩
  have hh_int : IsChoquetIntegrable natFiniteZeroCap h := by
    rw [isChoquetIntegrable_iff_of_nonpos isMonotone_natFiniteZeroCap.isCapacity hh_nonpos]
    exact ⟨measurable_from_top, integrableOn_zero.congr_fun
      (fun t ht ↦ (hh_low t (mem_Iio.mp ht)).symm) measurableSet_Iio⟩
  have hg_val : choquetIntegral natFiniteZeroCap g = 0 := by
    rw [choquetIntegral_of_nonpos isMonotone_natFiniteZeroCap measurable_from_top hg_nonpos,
      setIntegral_congr_fun measurableSet_Iio fun t ht ↦ hg_low t ht]
    simp
  have hh_val : choquetIntegral natFiniteZeroCap h = 0 := by
    rw [choquetIntegral_of_nonpos isMonotone_natFiniteZeroCap measurable_from_top hh_nonpos,
      setIntegral_congr_fun measurableSet_Iio fun t ht ↦ hh_low t ht]
    simp
  have hsum_eq : ∀ n, (g + h) n = -((n / 2 : ℕ) : ℝ) := fun n ↦ by
    simp only [Pi.add_apply, g, h]; split_ifs <;> ring
  have hsum_low : ∀ t < 0, choquetLowerProfile natFiniteZeroCap (g + h) t = -1 := fun t ht ↦ by
    let K : ℕ := ⌊-t⌋₊ + 1
    have hfin : {n | t < (g + h) n}.Finite := by
      refine (Set.finite_Iio (2 * K)).subset fun n hn ↦ ?_
      rw [Set.mem_ofPred_eq, hsum_eq n] at hn
      have hlt_neg : ((n / 2 : ℕ) : ℝ) < -t := by linarith
      have hlt_K : ((n / 2 : ℕ) : ℝ) < (K : ℝ) :=
        hlt_neg.trans (by
          simp only [K, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (-t))
      have hnat : n / 2 < K := Nat.cast_lt.mp hlt_K
      rw [mem_Iio]; omega
    rw [choquetLowerProfile_apply, natFiniteZeroCap_of_finite hfin, natFiniteZeroCap_univ]
    norm_num
  have hnot_int : ¬ IsChoquetIntegrable natFiniteZeroCap (g + h) := by
    intro hC
    have h_const : IntegrableOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Iio (0 : ℝ)) volume :=
      hC.integrableOn_lower.congr_fun (fun t ht ↦ hsum_low t (mem_Iio.mp ht)) measurableSet_Iio
    rw [integrableOn_const_iff] at h_const
    rcases h_const with h0 | hvol
    · norm_num at h0
    · simp [Real.volume_Iio] at hvol
  exact ⟨g, h, hg_int, hh_int, hg_val, hh_val, hnot_int⟩

end Witnesses

end MeasureTheory
