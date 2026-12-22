/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebProductSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# Keisler Fubini Theorem and Relative Conditional Independence on Loeb Product Spaces

This file establishes Keisler's Fubini theorem for sets, `ℝ≥0∞`-valued measurable functions, and
bounded real-valued measurable functions on the Loeb product space from `LoebProductSpace`, proves
that coordinate projections are measure-preserving, and derives relative conditional independence
(`LoebProduct.loeb_integral_mul_eq_condExp_mul`) and hypergraph counting factorization
(`LoebProduct.loeb_counting_prod_eq_condExp` and quotient-transfer corollaries).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LoebProduct

section KeislerFubini

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]

private lemma ennreal_eq_of_approx_intervals {a b : ℝ≥0∞}
    (h : ∀ k : ℕ, ∃ lo : ℝ≥0∞, lo ≤ a ∧ a ≤ lo + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      lo ≤ b ∧ b ≤ lo + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    a = b := by
  have hLe : ∀ {x y : ℝ≥0∞},
      (∀ k : ℕ, x ≤ y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) → x ≤ y := by
    intro x y hxy
    have hLim : Tendsto (fun k : ℕ ↦ y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (y + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hLim
    exact ge_of_tendsto hLim (Filter.Eventually.of_forall hxy)
  refine le_antisymm (hLe fun k ↦ ?_) (hLe fun k ↦ ?_)
  · obtain ⟨lo, _, haHi, hbLo, _⟩ := h k
    exact haHi.trans (add_le_add_left hbLo _)
  · obtain ⟨lo, haLo, _, _, hbHi⟩ := h k
    exact hbHi.trans (add_le_add_left haLo _)

lemma keisler_fubini_intSet (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) (A : ∀ n, Set (Coord V R n)) :
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)) ∧
    loebMeasure V 𝒰 h𝒰 R (intSet V 𝒰 R A) =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  classical
  let E := intSet V 𝒰 R A
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  let p : ∀ n, Coord V (R \ S) n → ℝ := fun n v ↦
    finProb V S n {u | (splitCoord V hSR n).symm (u, v) ∈ A n}
  let F : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦ μS (sliceSet V 𝒰 hSR E y)
  have hSliceInt : ∀ y, sliceSet V 𝒰 hSR E y =
      intSet V 𝒰 S (fun n ↦ {u | (splitCoord V hSR n).symm (u, y.atStage n) ∈ A n}) := by
    intro y; ext x
    simp only [E, mem_sliceSet, mem_intSet, splitSpace_symm_atStage, Set.mem_ofPred_eq]
  have hF_eq : ∀ y, F y = ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n))) := fun y ↦ by
    dsimp only [F]
    rw [hSliceInt y]
    exact loebMeasure_intSet V 𝒰 h𝒰 S _
  have hSliceMeas : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y) := fun y ↦ by
    rw [hSliceInt y]
    exact measurableSet_of_isInternal V 𝒰 S (isInternal_intSet V 𝒰 S _)
  -- Partition `Coord V (R \ S) n` into `M + 1` density buckets for each `M = k + 1`.
  let bucket (M : ℕ) (n : ℕ) (j : ℕ) : Set (Coord V (R \ S) n) :=
    if j < M then
      {v | (j : ℝ) / (M : ℝ) ≤ p n v ∧ p n v < ((j : ℝ) + 1) / (M : ℝ)}
    else
      {v | p n v = 1}
  let C (M : ℕ) (j : ℕ) : Set (Space V 𝒰 (R \ S)) :=
    intSet V 𝒰 (R \ S) (fun n ↦ bucket M n j)
  let sLo (M : ℕ) : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦
    ∑ j ∈ Finset.range (M + 1), (C M j).indicator (fun _ ↦ ENNReal.ofReal ((j : ℝ) / (M : ℝ))) y
  let sHi (M : ℕ) : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦
    ∑ j ∈ Finset.range (M + 1),
      (C M j).indicator (fun _ ↦ ENNReal.ofReal (((j : ℝ) + 1) / (M : ℝ))) y
  have hPart : ∀ (k : ℕ) (n : ℕ) (v : Coord V (R \ S) n),
      ∃! j, j ∈ Finset.range (k + 2) ∧ v ∈ bucket (k + 1) n j := by
    intro k n v
    set M := k + 1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hp0 : 0 ≤ p n v := finProb_nonneg V S n _
    have hp1 : p n v ≤ 1 := finProb_le_one V S n _
    rcases hp1.eq_or_lt with hpEq | hpLt
    · refine ⟨M, ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), ?_⟩, ?_⟩
      · simp [bucket, hpEq]
      · rintro j ⟨hjR, hjB⟩
        by_cases hjM : j < M
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq, hpEq] at hjB
          have h1 : ((j : ℝ) + 1) / M ≤ 1 := by
            rw [div_le_one hMpos]
            exact_mod_cast Nat.succ_le_of_lt hjM
          linarith
        · have hjLe : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)
          omega
    · let j₀ := Nat.floor ((M : ℝ) * p n v)
      have hProdNonneg : 0 ≤ (M : ℝ) * p n v := mul_nonneg hMpos.le hp0
      have hProdLt : (M : ℝ) * p n v < M := by nlinarith
      have hj₀Lt : j₀ < M := (Nat.floor_lt hProdNonneg).mpr hProdLt
      have hj₀Le : (j₀ : ℝ) ≤ (M : ℝ) * p n v := Nat.floor_le hProdNonneg
      have hj₀Gt : (M : ℝ) * p n v < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨j₀, ⟨Finset.mem_range.mpr (hj₀Lt.trans (Nat.lt_succ_self M)), ?_⟩, ?_⟩
      · simp only [bucket, hj₀Lt, ↓reduceIte, mem_ofPred_eq]
        exact ⟨(div_le_iff₀ hMpos).mpr (by linarith), (lt_div_iff₀ hMpos).mpr (by linarith)⟩
      · rintro j ⟨hjR, hjB⟩
        by_cases hjM : j < M
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq] at hjB
          have h1 : (j : ℝ) ≤ (M : ℝ) * p n v := by
            have := (div_le_iff₀ hMpos).mp hjB.1; linarith
          have h2 : (M : ℝ) * p n v < (j : ℝ) + 1 := by
            have := (lt_div_iff₀ hMpos).mp hjB.2; linarith
          exact (Nat.floor_eq_iff hProdNonneg).mpr ⟨h1, h2⟩ |>.symm
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq] at hjB
          linarith
  have hStep : ∀ k : ℕ,
      (∀ y, sLo (k + 1) y ≤ F y ∧ F y ≤ sHi (k + 1) y ∧
        sHi (k + 1) y ≤ sLo (k + 1) y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
      ∫⁻ y, sLo (k + 1) y ∂μD ≤ μR E ∧
      μR E ≤ ∫⁻ y, sHi (k + 1) y ∂μD ∧
      ∫⁻ y, sHi (k + 1) y ∂μD ≤
        ∫⁻ y, sLo (k + 1) y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    set M := k + 1
    have hMcast : (M : ℝ) = (k : ℝ) + 1 := by simp [M]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hDisjN : ∀ n, PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (bucket M n) := by
      intro n i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨j₀, _, hUniq⟩ := hPart k n v
      exact hij ((hUniq i ⟨hi, hvi⟩).trans (hUniq j ⟨hj, hvj⟩).symm)
    have hCovN : ∀ n, (⋃ j ∈ Finset.range (M + 1), bucket M n j) = Set.univ := by
      intro n
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨j, ⟨hjR, hjB⟩, _⟩ := hPart k n v
      exact ⟨j, hjR, hjB⟩
    have hCovC : (⋃ j ∈ Finset.range (M + 1), C M j) = Set.univ := by
      rw [intSet_biUnion]
      simp_rw [hCovN]
      exact intSet_univ V 𝒰 (R \ S)
    have hDisjC : PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (C M) := by
      intro i hi j hj hij
      rw [Function.onFun, intSet_disjoint_iff]
      exact Filter.Eventually.of_forall fun n ↦ hDisjN n hi hj hij
    have hPointwise : ∀ y, sLo M y ≤ F y ∧ F y ≤ sHi M y ∧
        sHi M y ≤ sLo M y + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro y
      have hyU : y ∈ ⋃ j ∈ Finset.range (M + 1), C M j := by rw [hCovC]; trivial
      rcases Set.mem_iUnion₂.mp hyU with ⟨j₀, hj₀R, hyj₀⟩
      have hNotOther : ∀ j ∈ Finset.range (M + 1), j ≠ j₀ → y ∉ C M j := fun j hj hne hyj ↦
        Set.disjoint_left.mp (hDisjC hj hj₀R hne) hyj hyj₀
      have hLoVal : sLo M y = ENNReal.ofReal ((j₀ : ℝ) / (M : ℝ)) := by
        dsimp only [sLo]
        rw [Finset.sum_eq_single j₀]
        · simp [hyj₀]
        · intro j hj hne; simp [hNotOther j hj hne]
        · intro h; exact absurd hj₀R h
      have hHiVal : sHi M y = ENNReal.ofReal (((j₀ : ℝ) + 1) / (M : ℝ)) := by
        dsimp only [sHi]
        rw [Finset.sum_eq_single j₀]
        · simp [hyj₀]
        · intro j hj hne; simp [hNotOther j hj hne]
        · intro h; exact absurd hj₀R h
      have hBnd : ∀ n, y.atStage n ∈ bucket M n j₀ →
          (j₀ : ℝ) / M ≤ p n (y.atStage n) ∧ p n (y.atStage n) ≤ ((j₀ : ℝ) + 1) / M := by
        intro n hn
        by_cases hlt : j₀ < M
        · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hn
          exact ⟨hn.1, hn.2.le⟩
        · have hj₀Eq : j₀ = M := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀R); omega
          simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hn
          rw [hn, hj₀Eq]
          exact ⟨by rw [div_self hMpos.ne'], by rw [le_div_iff₀ hMpos]; linarith⟩
      have hT : Tendsto (fun n ↦ p n (y.atStage n)) (𝒰 : Filter ℕ)
          (𝓝 (ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)))) :=
        tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V S n _)
      have hEv : {n | (j₀ : ℝ) / M ≤ p n (y.atStage n) ∧
          p n (y.atStage n) ≤ ((j₀ : ℝ) + 1) / M} ∈ 𝒰 :=
        𝒰.sets_of_superset hyj₀ fun n hn ↦ hBnd n hn
      have hLimLo : (j₀ : ℝ) / M ≤ ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)) :=
        ge_of_tendsto hT (𝒰.sets_of_superset hEv fun _ h ↦ h.1)
      have hLimHi : ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)) ≤ ((j₀ : ℝ) + 1) / M :=
        le_of_tendsto hT (𝒰.sets_of_superset hEv fun _ h ↦ h.2)
      rw [hLoVal, hHiVal, hF_eq y]
      refine ⟨ENNReal.ofReal_le_ofReal hLimLo, ENNReal.ofReal_le_ofReal hLimHi, ?_⟩
      rw [add_div, ← hMcast, ENNReal.ofReal_add (by positivity) (by positivity)]
    have hIntLo : ∫⁻ y, sLo M y ∂μD =
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((j : ℝ) / (M : ℝ)) * μD (C M j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦
        measurable_const.indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
          (isInternal_intSet V 𝒰 (R \ S) _)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
        (isInternal_intSet V 𝒰 (R \ S) _)), lintegral_const, Measure.restrict_apply_univ]
    have hIntHi : ∫⁻ y, sHi M y ∂μD =
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) / (M : ℝ)) * μD (C M j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦
        measurable_const.indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
          (isInternal_intSet V 𝒰 (R \ S) _)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
        (isInternal_intSet V 𝒰 (R \ S) _)), lintegral_const, Measure.restrict_apply_univ]
    have hFinBnd : ∀ n,
        ∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j) ≤
          finProb V R n (A n) ∧
        finProb V R n (A n) ≤
          ∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j) := by
      intro n
      rw [finProb_fubini V hSR n (A n)]
      have hCardPos : (0 : ℝ) < Fintype.card (Coord V (R \ S) n) :=
        Nat.cast_pos.mpr (card_coord_pos V (R \ S) n)
      have hSumPart : ∑ v : Coord V (R \ S) n, p n v =
          ∑ j ∈ Finset.range (M + 1),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          obtain ⟨j, ⟨hjR, hjB⟩, _⟩ := hPart k n v
          exact ⟨j, hjR, hjB⟩
        · intro i hi j hj hij
          rw [Function.onFun, Finset.disjoint_left]
          intro v hvi hvj
          exact Set.disjoint_left.mp (hDisjN n hi hj hij)
            (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2
      have hCardB : ∀ j, ((Finset.univ.filter (fun v ↦ v ∈ bucket M n j)).card : ℝ) =
          (bucket M n j).ncard := fun j ↦ by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 2; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      rw [hSumPart, Finset.sum_div]
      constructor
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        have hEach : ∀ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j),
            (j : ℝ) / M ≤ p n v := by
          intro v hv
          have hvb := (Finset.mem_filter.mp hv).2
          by_cases hlt : j < M
          · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb; exact hvb.1
          · have hjEq : j = M := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
            simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb
            rw [hvb, hjEq, div_self hMpos.ne']
        calc ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j)
            = ((Finset.univ.filter (fun v ↦ v ∈ bucket M n j)).card • ((j : ℝ) / M)) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by
              rw [finProb_eq_div, ← hCardB j, nsmul_eq_mul]; ring
          _ = (∑ _v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), (j : ℝ) / M) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by rw [Finset.sum_const]
          _ ≤ (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by
              exact div_le_div_of_nonneg_right (Finset.sum_le_sum hEach) hCardPos.le
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        have hEach : ∀ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j),
            p n v ≤ ((j : ℝ) + 1) / M := by
          intro v hv
          have hvb := (Finset.mem_filter.mp hv).2
          by_cases hlt : j < M
          · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb; exact hvb.2.le
          · have hjEq : j = M := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
            simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb
            rw [hvb, hjEq, le_div_iff₀ hMpos]; linarith
        calc (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v) /
                (Fintype.card (Coord V (R \ S) n) : ℝ)
            ≤ (∑ _v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), ((j : ℝ) + 1) / M) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hEach) hCardPos.le
          _ = (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCardB j, finProb_eq_div]; ring
    have hTA := tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V R n (A n))
    have hTLo : Tendsto (fun n ↦ ∑ j ∈ Finset.range (M + 1),
        ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j)) (𝒰 : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
          ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)))) :=
      tendsto_finsetSum _ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V (R \ S) n _)
    have hTHi : Tendsto (fun n ↦ ∑ j ∈ Finset.range (M + 1),
        (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j)) (𝒰 : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
          ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)))) :=
      tendsto_finsetSum _ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V (R \ S) n _)
    have hLoLeR : ∫⁻ y, sLo M y ∂μD ≤ μR E := by
      rw [hIntLo, loebMeasure_intSet V 𝒰 h𝒰 R A]
      have hReal : ∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
            ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)) ≤
          ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)) :=
        le_of_tendsto_of_tendsto hTLo hTA (Filter.Eventually.of_forall fun n ↦ (hFinBnd n).1)
      calc ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((j : ℝ) / M) * μD (C M j)
          = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [loebMeasure_intSet V 𝒰 h𝒰 (R \ S), ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (by positivity)
              (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V (R \ S) n _)).1
        _ ≤ ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n))) :=
            ENNReal.ofReal_le_ofReal hReal
    have hRLeHi : μR E ≤ ∫⁻ y, sHi M y ∂μD := by
      rw [hIntHi, loebMeasure_intSet V 𝒰 h𝒰 R A]
      have hReal : ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)) ≤
          ∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
            ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)) :=
        le_of_tendsto_of_tendsto hTA hTHi (Filter.Eventually.of_forall fun n ↦ (hFinBnd n).2)
      calc ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) :=
            ENNReal.ofReal_le_ofReal hReal
        _ = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((((j : ℝ) + 1) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (by positivity)
              (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V (R \ S) n _)).1
        _ = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) / M) * μD (C M j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [loebMeasure_intSet V 𝒰 h𝒰 (R \ S), ENNReal.ofReal_mul (by positivity)]
    have hHiLeLo : ∫⁻ y, sHi M y ∂μD ≤
        ∫⁻ y, sLo M y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      calc ∫⁻ y, sHi M y ∂μD
          ≤ ∫⁻ y, (sLo M y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∂μD :=
            lintegral_mono fun y ↦ (hPointwise y).2.2
        _ = ∫⁻ y, sLo M y ∂μD + ∫⁻ _y, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∂μD := by
            refine lintegral_add_right _ measurable_const
        _ = ∫⁻ y, sLo M y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [lintegral_const, measure_univ, mul_one]
    exact ⟨hPointwise, hLoLeR, hRLeHi, hHiLeLo⟩
  have hF_iSup : F = fun y ↦ ⨆ k : ℕ, sLo (k + 1) y := by
    ext y
    refine le_antisymm ?_ (iSup_le fun k ↦ (hStep k).1 y |>.1)
    have hLe : ∀ k : ℕ, F y ≤ (⨆ j : ℕ, sLo (j + 1) y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro k
      calc F y ≤ sHi (k + 1) y := ((hStep k).1 y).2.1
        _ ≤ sLo (k + 1) y + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ((hStep k).1 y).2.2
        _ ≤ (⨆ j : ℕ, sLo (j + 1) y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
            add_le_add_left (le_iSup (fun j : ℕ ↦ sLo (j + 1) y) k) _
    have hLim : Tendsto (fun k : ℕ ↦ (⨆ j : ℕ, sLo (j + 1) y) +
        ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 ((⨆ j : ℕ, sLo (j + 1) y) + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hLim
    exact ge_of_tendsto hLim (Filter.Eventually.of_forall hLe)
  have hFMeas : Measurable F := by
    rw [hF_iSup]
    refine Measurable.iSup fun k ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact measurable_const.indicator
      (measurableSet_of_isInternal V 𝒰 (R \ S) (isInternal_intSet V 𝒰 (R \ S) _))
  refine ⟨hSliceMeas, hFMeas, ennreal_eq_of_approx_intervals fun k ↦ ?_⟩
  refine ⟨∫⁻ y, sLo (k + 1) y ∂μD, (hStep k).2.1, (hStep k).2.2.1.trans (hStep k).2.2.2, ?_, ?_⟩
  · exact lintegral_mono fun y ↦ ((hStep k).1 y).1
  · exact (lintegral_mono fun y ↦ ((hStep k).1 y).2.1).trans (hStep k).2.2.2

lemma keisler_fubini_generateFrom (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 R)}
    (hE : MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 R s}] E) :
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let P : Set (Space V 𝒰 R) → Prop := fun E ↦
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S))
  change P E
  refine MeasurableSpace.induction_on_inter (C := fun E _ ↦ P E)
    (s := {s : Set (Space V 𝒰 R) | IsInternal V 𝒰 R s})
    rfl (isPiSystem_isInternal V 𝒰 R) ?_ ?_ ?_ ?_ E hE
  · refine ⟨fun _ ↦ MeasurableSet.empty, ?_, ?_⟩
    · simp_rw [sliceSet_empty]
      exact measurable_const
    · simp only [sliceSet_empty, measure_empty, lintegral_const, zero_mul]
  · rintro _ ⟨A, rfl⟩
    exact keisler_fubini_intSet V 𝒰 h𝒰 hSR A
  · rintro E hEm ⟨hSl, hFM, hInt⟩
    have hE' : MeasurableSet E := generateFrom_isInternal_le V 𝒰 R E hEm
    have hSlC : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR Eᶜ y) := fun y ↦ (hSl y).compl
    have hVal : ∀ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR Eᶜ y) =
        1 - loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y) := fun y ↦ by
      rw [sliceSet_compl, measure_compl (hSl y) (measure_ne_top _ _), measure_univ]
    refine ⟨hSlC, ?_, ?_⟩
    · simp_rw [hVal]
      exact measurable_const.sub hFM
    · simp_rw [hVal]
      rw [lintegral_sub hFM (by rw [← hInt]; exact measure_ne_top _ _)
          (Filter.Eventually.of_forall fun y ↦ by
            simpa only [measure_univ] using
              measure_mono (μ := loebMeasure V 𝒰 h𝒰 S) (Set.subset_univ (sliceSet V 𝒰 hSR E y))),
        lintegral_const, measure_univ, mul_one, ← hInt,
        measure_compl hE' (measure_ne_top _ _), measure_univ]
  · intro f hDisj hf hIH
    have hf' : ∀ i, MeasurableSet (f i) := fun i ↦ generateFrom_isInternal_le V 𝒰 R (f i) (hf i)
    have hSlU : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR (⋃ i, f i) y) := fun y ↦ by
      rw [sliceSet_iUnion]
      exact MeasurableSet.iUnion fun i ↦ (hIH i).1 y
    have hVal : ∀ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (⋃ i, f i) y) =
        ∑' i, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (f i) y) := fun y ↦ by
      rw [sliceSet_iUnion, measure_iUnion]
      · intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        exact Set.disjoint_left.mp (hDisj hij) hxi hxj
      · exact fun i ↦ (hIH i).1 y
    refine ⟨hSlU, ?_, ?_⟩
    · simp_rw [hVal]
      exact Measurable.tsum fun i ↦ (hIH i).2.1
    · simp_rw [hVal]
      rw [lintegral_tsum (fun i ↦ (hIH i).2.1.aemeasurable), measure_iUnion hDisj hf']
      congr 1; ext i; exact (hIH i).2.2

/-- Keisler's Fubini theorem for Loeb-measurable sets. -/
theorem keisler_fubini_set (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 R)} (hE : MeasurableSet E) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)), MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  obtain ⟨A, B, hAm, hBm, hAE, hEB, hBA0⟩ := exists_generateFrom_sandwich V 𝒰 h𝒰 R hE
  obtain ⟨hSlA, hFMA, hIntA⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR hAm
  obtain ⟨_, hFMBA, hIntBA⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR (hBm.diff hAm)
  have hZeroAE : ∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (B \ A) y) = 0 := by
    change (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (B \ A) y)) =ᵐ[_] 0
    rw [← lintegral_eq_zero_iff hFMBA, ← hIntBA, hBA0]
  have hAeMeas : ∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      MeasurableSet (sliceSet V 𝒰 hSR E y) := by
    filter_upwards [hZeroAE] with y hy
    have hSub : sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR (B \ A) y := by
      intro x hx
      exact ⟨hEB hx.1, hx.2⟩
    have hDiffMeas : MeasurableSet (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 S (measure_mono_null hSub hy)
    have hSubAE : sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR E y := fun _ hx ↦ hAE hx
    have hEq : sliceSet V 𝒰 hSR E y =
        sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      (Set.union_sdiff_cancel hSubAE).symm
    rw [hEq]
    exact (hSlA y).union hDiffMeas
  have hAeEq : (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) =ᵐ[loebMeasure V 𝒰 h𝒰 (R \ S)]
      (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y)) := by
    filter_upwards [hZeroAE] with y hy
    have hSub : sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR (B \ A) y :=
      fun x hx ↦ ⟨hEB hx.1, hx.2⟩
    have hDiff0 : loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) = 0 :=
      measure_mono_null hSub hy
    have hSubAE : sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR E y := fun _ hx ↦ hAE hx
    have hEq : sliceSet V 𝒰 hSR E y =
        sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      (Set.union_sdiff_cancel hSubAE).symm
    refine le_antisymm ?_ (measure_mono hSubAE)
    calc loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        = loebMeasure V 𝒰 h𝒰 S
            (sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y)) :=
          congrArg _ hEq
      _ ≤ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y) +
            loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
          measure_union_le _ _
      _ = loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y) := by rw [hDiff0, add_zero]
  have hMeas : Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) :=
    measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) hFMA hAeEq
  have hEqAE : loebMeasure V 𝒰 h𝒰 R E = loebMeasure V 𝒰 h𝒰 R A := by
    refine le_antisymm ?_ (measure_mono hAE)
    calc loebMeasure V 𝒰 h𝒰 R E
        = loebMeasure V 𝒰 h𝒰 R (A ∪ (E \ A)) := congrArg _ (Set.union_sdiff_cancel hAE).symm
      _ ≤ loebMeasure V 𝒰 h𝒰 R A + loebMeasure V 𝒰 h𝒰 R (E \ A) := measure_union_le _ _
      _ = loebMeasure V 𝒰 h𝒰 R A := by
          rw [measure_mono_null (Set.sdiff_subset_sdiff_left hEB) hBA0, add_zero]
  refine ⟨hAeMeas, hMeas, ?_⟩
  rw [hEqAE, hIntA, lintegral_congr_ae hAeEq.symm]

/-- Keisler's Fubini theorem for `ℝ≥0∞`-valued Loeb-measurable functions. -/
theorem keisler_fubini_lintegral (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {f : Space V 𝒰 R → ℝ≥0∞} (hf : Measurable f) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
    Measurable (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y))
      ∂(loebMeasure V 𝒰 h𝒰 S)) ∧
    ∫⁻ z, f z ∂(loebMeasure V 𝒰 h𝒰 R) =
      ∫⁻ y, (∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂(loebMeasure V 𝒰 h𝒰 S))
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  have hSimple : ∀ g : SimpleFunc (Space V 𝒰 R) ℝ≥0∞,
      (∀ᵐ y ∂μD, Measurable (fun x ↦ g ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
      Measurable (fun y ↦ ∫⁻ x, g ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∧
      ∫⁻ z, g z ∂μR = ∫⁻ y, (∫⁻ x, g ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD := by
    intro g
    refine SimpleFunc.induction ?_ ?_ g
    · intro c E hE
      obtain ⟨hAe, hM, hInt⟩ := keisler_fubini_set V 𝒰 h𝒰 hSR hE
      let p : SimpleFunc (Space V 𝒰 R) ℝ≥0∞ :=
        (SimpleFunc.const (Space V 𝒰 R) c).piecewise E hE (SimpleFunc.const (Space V 𝒰 R) 0)
      have hInd : ∀ y, (fun x ↦ p ((splitSpace V 𝒰 hSR).symm (x, y))) =
          (sliceSet V 𝒰 hSR E y).indicator (fun _ ↦ c) := by
        intro y; ext x
        by_cases hx : (splitSpace V 𝒰 hSR).symm (x, y) ∈ E <;> simp [p, hx, mem_sliceSet]
      have hLint : (fun y ↦ ∫⁻ x, p ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
          (fun y ↦ c * μS (sliceSet V 𝒰 hSR E y)) := by
        filter_upwards [hAe] with y hy
        rw [hInd y, lintegral_indicator hy, lintegral_const, Measure.restrict_apply_univ]
      have hLHS : ∫⁻ z, p z ∂μR = c * μR E := by
        have hEq : (fun z ↦ p z) = E.indicator (fun _ ↦ c) := by
          ext z; by_cases hz : z ∈ E <;> simp [p, hz]
        rw [hEq, lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hAe] with y hy
        change Measurable (fun x ↦ p ((splitSpace V 𝒰 hSR).symm (x, y)))
        rw [hInd y]
        exact measurable_const.indicator hy
      · exact measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) (measurable_const.mul hM) hLint
      · change ∫⁻ z, p z ∂μR = ∫⁻ y, ∫⁻ x, p ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ∂μD
        rw [hLHS, hInt, ← lintegral_const_mul c hM, lintegral_congr_ae hLint.symm]
    · intro g₁ g₂ _ ih₁ ih₂
      obtain ⟨hAe₁, hM₁, hInt₁⟩ := ih₁
      obtain ⟨hAe₂, hM₂, hInt₂⟩ := ih₂
      have hAeSum : (fun y ↦ ∫⁻ x, (g₁ + g₂) ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
          (fun y ↦ (∫⁻ x, g₁ ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) +
            (∫⁻ x, g₂ ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS)) := by
        filter_upwards [hAe₁, hAe₂] with y hy₁ hy₂
        exact lintegral_add_left hy₁ _
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hAe₁, hAe₂] with y hy₁ hy₂
        exact hy₁.add hy₂
      · exact measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) (hM₁.add hM₂) hAeSum
      · simp_rw [FunLike.coe_add, Pi.add_apply]
        rw [lintegral_add_left g₁.measurable, hInt₁, hInt₂, ← lintegral_add_left hM₁]
        exact lintegral_congr_ae hAeSum.symm
  let g := SimpleFunc.eapprox f
  have hAeAll : ∀ᵐ y ∂μD, ∀ n, Measurable (fun x ↦ g n ((splitSpace V 𝒰 hSR).symm (x, y))) :=
    ae_all_iff.mpr fun n ↦ (hSimple (g n)).1
  have hAeMeas : ∀ᵐ y ∂μD, Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) := by
    filter_upwards [hAeAll] with y hy
    have hEq : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ ⨆ n, g n ((splitSpace V 𝒰 hSR).symm (x, y)) := by
      ext x; exact (SimpleFunc.iSup_eapprox_apply hf _).symm
    rw [hEq]
    exact Measurable.iSup hy
  have hAeSup : (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
      (fun y ↦ ⨆ n, ∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) := by
    filter_upwards [hAeAll] with y hy
    have hEq : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ ⨆ n, g n ((splitSpace V 𝒰 hSR).symm (x, y)) := by
      ext x; exact (SimpleFunc.iSup_eapprox_apply hf _).symm
    rw [hEq, lintegral_iSup hy (fun a b hab x ↦ SimpleFunc.monotone_eapprox f hab _)]
  have hMeas : Measurable (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) :=
    measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S)
      (Measurable.iSup fun n ↦ (hSimple (g n)).2.1) hAeSup
  refine ⟨hAeMeas, hMeas, ?_⟩
  calc ∫⁻ z, f z ∂μR
      = ∫⁻ z, ⨆ n, (g n : Space V 𝒰 R → ℝ≥0∞) z ∂μR := by
        congr 1; ext z; exact (SimpleFunc.iSup_eapprox_apply hf z).symm
    _ = ⨆ n, ∫⁻ z, g n z ∂μR :=
        lintegral_iSup (fun n ↦ (g n).measurable)
          (fun a b hab z ↦ SimpleFunc.monotone_eapprox f hab z)
    _ = ⨆ n, ∫⁻ y, (∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD := by
        congr 1; ext n; exact (hSimple (g n)).2.2
    _ = ∫⁻ y, (⨆ n, ∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD :=
        (lintegral_iSup (fun n ↦ (hSimple (g n)).2.1)
          (fun a b hab y ↦ lintegral_mono fun x ↦ SimpleFunc.monotone_eapprox f hab _)).symm
    _ = ∫⁻ y, (∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD :=
        lintegral_congr_ae hAeSup.symm

private lemma keisler_fubini_integral_aux (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) {S R : Finset (Fin m)} (hSR : S ⊆ R)
    {f : Space V 𝒰 R → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
    Measurable (fun y ↦ ∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y))
      ∂(loebMeasure V 𝒰 h𝒰 S)) ∧
    ∫ z, f z ∂(loebMeasure V 𝒰 h𝒰 R) =
      ∫ y, (∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂(loebMeasure V 𝒰 h𝒰 S))
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  let fp : Space V 𝒰 R → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
  let fn : Space V 𝒰 R → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (-f z)
  obtain ⟨hAeP, hMP, hIntP⟩ :=
    keisler_fubini_lintegral V 𝒰 h𝒰 hSR (ENNReal.measurable_ofReal.comp hf)
  obtain ⟨hAeN, hMN, hIntN⟩ :=
    keisler_fubini_lintegral V 𝒰 h𝒰 hSR (ENNReal.measurable_ofReal.comp hf.neg)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  have hfpBnd : ∀ z, fp z ≤ ENNReal.ofReal C := fun z ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self (f z)).trans (hC z))
  have hfnBnd : ∀ z, fn z ≤ ENNReal.ofReal C := fun z ↦
    ENNReal.ofReal_le_ofReal ((neg_le_abs (f z)).trans (hC z))
  have hSlicePFin : ∀ y, ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS < ⊤ := fun y ↦
    (lintegral_mono fun x ↦ hfpBnd _).trans_lt
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  have hSliceNFin : ∀ y, ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS < ⊤ := fun y ↦
    (lintegral_mono fun x ↦ hfnBnd _).trans_lt
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  have hAeMeas : ∀ᵐ y ∂μD, Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) := by
    filter_upwards [hAeP, hAeN] with y hyp hyn
    have hDecomp : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ (fp ((splitSpace V 𝒰 hSR).symm (x, y))).toReal -
          (fn ((splitSpace V 𝒰 hSR).symm (x, y))).toReal := by
      ext x; simp only [fp, fn]
      rcases le_total 0 (f ((splitSpace V 𝒰 hSR).symm (x, y))) with h | h
      · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),
          ENNReal.toReal_zero, sub_zero]
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [hDecomp]; exact hyp.ennreal_toReal.sub hyn.ennreal_toReal
  have hfInt : Integrable f μR := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hC z)
  have hSliceEq : ∀ᵐ y ∂μD,
      ∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS =
      (∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal -
        (∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal := by
    filter_upwards [hAeMeas] with y hy
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Integrable.of_bound hy.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC _))
  have hOuterM : Measurable (fun y ↦ ∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) :=
    measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) (hMP.ennreal_toReal.sub hMN.ennreal_toReal)
      hSliceEq
  have hIntP_toReal : Integrable
      (fun y ↦ (∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal) μD := by
    refine Integrable.of_bound hMP.ennreal_toReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hLe : ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ≤ ENNReal.ofReal C :=
      (lintegral_mono fun x ↦ hfpBnd _).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hC0)
  have hIntN_toReal : Integrable
      (fun y ↦ (∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal) μD := by
    refine Integrable.of_bound hMN.ennreal_toReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hLe : ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ≤ ENNReal.ofReal C :=
      (lintegral_mono fun x ↦ hfnBnd _).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hC0)
  refine ⟨hAeMeas, hOuterM, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfInt, integral_congr_ae hSliceEq,
    integral_sub hIntP_toReal hIntN_toReal]
  have h1 := integral_toReal (hMP.aemeasurable (μ := μD)) (Filter.Eventually.of_forall hSlicePFin)
  have h2 := integral_toReal (hMN.aemeasurable (μ := μD)) (Filter.Eventually.of_forall hSliceNFin)
  simp only [Function.comp_def, Pi.neg_apply] at h1 h2 hIntP hIntN
  dsimp only [fp, fn]
  rw [h1, h2, ← hIntP, ← hIntN]

/-- Keisler's Fubini theorem for bounded real-valued Loeb-measurable functions. -/
theorem keisler_fubini_integral (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {f : Space V 𝒰 R → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
    ∫ z, f z ∂(loebMeasure V 𝒰 h𝒰 R) =
      ∫ y, (∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂(loebMeasure V 𝒰 h𝒰 S))
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) :=
  let h := keisler_fubini_integral_aux V 𝒰 h𝒰 hSR hf hC
  ⟨h.1, h.2.2⟩

/-- Outer-integral measurability companion to `keisler_fubini_integral`. -/
lemma measurable_keisler_fubini_integral (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) {S R : Finset (Fin m)} (hSR : S ⊆ R)
    {f : Space V 𝒰 R → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Measurable (fun y ↦ ∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y))
      ∂(loebMeasure V 𝒰 h𝒰 S)) :=
  (keisler_fubini_integral_aux V 𝒰 h𝒰 hSR hf hC).2.1

end KeislerFubini

section ProjectionsAndIndependence

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]

lemma measurable_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    Measurable (projSub V 𝒰 hSR) := by
  have hGenMeas : ∀ {A : Set (Space V 𝒰 S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] A →
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 R s}]
        (projSub V 𝒰 hSR ⁻¹' A) := by
    intro A hA
    induction hA with
    | basic s hs =>
      rcases hs with ⟨B, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (isInternal_intSet V 𝒰 R (fun n ↦ projCoord V hSR n ⁻¹' B n))
    | empty => exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    | compl s _ ih => exact ih.compl
    | iUnion f _ ih =>
      rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion ih
  have hGenEq : ∀ {A : Set (Space V 𝒰 S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] A →
      loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' A) = loebMeasure V 𝒰 h𝒰 S A := by
    intro A hA
    obtain ⟨_, _, hFub⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR (hGenMeas hA)
    simp_rw [sliceSet_preimage_projSub] at hFub
    rw [hFub, lintegral_const, measure_univ, mul_one]
  intro E hE
  obtain ⟨A, B, hAm, hBm, hAE, hEB, hBA0⟩ := exists_generateFrom_sandwich V 𝒰 h𝒰 S hE
  have hDiff0 : loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' E \ projSub V 𝒰 hSR ⁻¹' A) = 0 := by
    refine measure_mono_null (Set.sdiff_subset_sdiff_left (Set.preimage_mono hEB)) ?_
    rw [← Set.preimage_sdiff, hGenEq (hBm.diff hAm), hBA0]
  have hEq : projSub V 𝒰 hSR ⁻¹' E =
      projSub V 𝒰 hSR ⁻¹' A ∪ (projSub V 𝒰 hSR ⁻¹' E \ projSub V 𝒰 hSR ⁻¹' A) :=
    (Set.union_sdiff_cancel (Set.preimage_mono hAE)).symm
  rw [hEq]
  exact (generateFrom_isInternal_le V 𝒰 R _ (hGenMeas hAm)).union
    (measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 R hDiff0)

lemma loebMeasure_preimage_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 S)} (hE : MeasurableSet E) :
    loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' E) = loebMeasure V 𝒰 h𝒰 S E := by
  obtain ⟨_, _, hFub⟩ := keisler_fubini_set V 𝒰 h𝒰 hSR (measurable_projSub V 𝒰 h𝒰 hSR hE)
  simp_rw [sliceSet_preimage_projSub] at hFub
  rw [hFub, lintegral_const, measure_univ, mul_one]

lemma measurePreserving_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    MeasurePreserving (projSub V 𝒰 hSR) (loebMeasure V 𝒰 h𝒰 R) (loebMeasure V 𝒰 h𝒰 S) := by
  refine ⟨measurable_projSub V 𝒰 h𝒰 hSR, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_projSub V 𝒰 h𝒰 hSR) hE,
    loebMeasure_preimage_projSub V 𝒰 h𝒰 hSR hE]

lemma measurable_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    Measurable (projFull V 𝒰 S) :=
  measurable_projSub V 𝒰 h𝒰 (Finset.subset_univ S)

lemma measurePreserving_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    MeasurePreserving (projFull V 𝒰 S) (loebFullMeasure V 𝒰 h𝒰) (loebMeasure V 𝒰 h𝒰 S) :=
  measurePreserving_projSub V 𝒰 h𝒰 (Finset.subset_univ S)

lemma loebMeasure_preimage_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (Space V 𝒰 S)} (hE : MeasurableSet E) :
    loebFullMeasure V 𝒰 h𝒰 (projFull V 𝒰 S ⁻¹' E) = loebMeasure V 𝒰 h𝒰 S E :=
  loebMeasure_preimage_projSub V 𝒰 h𝒰 (Finset.subset_univ S) hE

/-- The coordinate sub-σ-algebra on `FullSpace V 𝒰` induced by `projFull V 𝒰 S`. -/
@[expose, instance_reducible]
noncomputable def subSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  (instMeasurableSpaceSpace V 𝒰 S).comap (projFull V 𝒰 S)

/-- The sub-σ-algebra generated by all proper subsets of `S`. -/
@[expose, instance_reducible]
noncomputable def ssubSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  ⨆ T ∈ S.ssubsets, subSigma V 𝒰 T

lemma subSigma_le_full (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    subSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
  (measurable_projFull V 𝒰 h𝒰 S).comap_le

lemma subSigma_mono (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    subSigma V 𝒰 S ≤ subSigma V 𝒰 R := by
  have hComp : projFull V 𝒰 S = projSub V 𝒰 hSR ∘ projFull V 𝒰 R := rfl
  rw [subSigma, hComp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_projSub V 𝒰 h𝒰 hSR).comap_le

lemma ssubSigma_le_subSigma (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S ≤ subSigma V 𝒰 S :=
  iSup₂_le fun _ hT ↦ subSigma_mono V 𝒰 h𝒰 (Finset.mem_ssubsets.mp hT).1

lemma ssubSigma_le_full (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
  (ssubSigma_le_subSigma V 𝒰 h𝒰 S).trans (subSigma_le_full V 𝒰 h𝒰 S)

lemma subSigma_empty (𝒰 : Ultrafilter ℕ) : subSigma V 𝒰 ∅ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨s, _, rfl⟩
  have hSub : Subsingleton (Space V 𝒰 ∅) := ⟨fun x y ↦ by
    ext n t; exact (Finset.notMem_empty t.val t.property).elim⟩
  rcases Set.subsingleton_of_subsingleton.eq_empty_or_singleton (s := s) with rfl | ⟨a, rfl⟩
  · exact @MeasurableSet.empty _ ⊥
  · have hEq : projFull V 𝒰 ∅ ⁻¹' {a} = Set.univ := by
      ext ω
      exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
    rw [hEq]
    exact @MeasurableSet.univ _ ⊥

lemma subSigma_le_ssubSigma (𝒰 : Ultrafilter ℕ) {T S : Finset (Fin m)} (hTS : T ⊂ S) :
    subSigma V 𝒰 T ≤ ssubSigma V 𝒰 S :=
  le_iSup₂ (f := fun U (_ : U ∈ S.ssubsets) ↦ subSigma V 𝒰 U) T (Finset.mem_ssubsets.mpr hTS)

lemma ssubSigma_eq_iSup_strictSub (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S =
      ⨆ T : {T : Finset (Fin m) // 1 ≤ T.card ∧ T ⊂ S}, subSigma V 𝒰 T.val := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun T hT ↦ ?_
    have hTS : T ⊂ S := Finset.mem_ssubsets.mp hT
    by_cases hEmpty : T = ∅
    · subst hEmpty; rw [subSigma_empty]; exact bot_le
    · have hCard : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hEmpty)
      exact le_iSup (f := fun U : {U : Finset (Fin m) // 1 ≤ U.card ∧ U ⊂ S} ↦ subSigma V 𝒰 U.val)
        ⟨T, hCard, hTS⟩
  · exact iSup_le fun T ↦ subSigma_le_ssubSigma V 𝒰 T.property.2

lemma measurableSet_subSigma_of_isInternal (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    {E : Set (Space V 𝒰 S)} (hE : IsInternal V 𝒰 S E) :
    MeasurableSet[subSigma V 𝒰 S] (projFull V 𝒰 S ⁻¹' E) :=
  ⟨E, measurableSet_of_isInternal V 𝒰 S hE, rfl⟩

lemma exists_internal_cover_of_subSigma_null (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) (S : Finset (Fin m))
    {N : Set (FullSpace V 𝒰)} (hNm : MeasurableSet[subSigma V 𝒰 S] N)
    (hN0 : loebFullMeasure V 𝒰 h𝒰 N = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ I : ℕ → Set (Space V 𝒰 S),
      (∀ j, IsInternal V 𝒰 S (I j)) ∧
      N ⊆ ⋃ j, projFull V 𝒰 S ⁻¹' I j ∧
      ∑' j, loebMeasure V 𝒰 h𝒰 S (I j) < ε := by
  rcases hNm with ⟨M, hMm, rfl⟩
  have hM0 : loebMeasure V 𝒰 h𝒰 S M = 0 := by
    rwa [← loebMeasure_preimage_projFull V 𝒰 h𝒰 S hMm]
  obtain ⟨I, hInt, hCov, hSum⟩ := exists_internal_cover_of_null V 𝒰 h𝒰 S hM0 hε
  refine ⟨I, hInt, ?_, hSum⟩
  rw [← Set.preimage_iUnion]
  exact Set.preimage_mono hCov

/-- Any measurable function on a comapped σ-algebra along a map with a right inverse factors
measurably through the map. -/
lemma exists_factor_of_measurable_comap {Ω α β : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p : Ω → α} {sec : α → Ω} (hSec : ∀ a, p (sec a) = a)
    {f : Ω → β} (hf : @Measurable Ω β (mα.comap p) _ f) :
    @Measurable α β mα _ (f ∘ sec) ∧ ∀ ω, f ω = (f ∘ sec) (p ω) := by
  constructor
  · intro t ht
    rcases hf ht with ⟨s, hsm, hsEq⟩
    have hPre : (f ∘ sec) ⁻¹' t = s := by
      ext a
      change sec a ∈ f ⁻¹' t ↔ a ∈ s
      rw [← hsEq, Set.mem_preimage, hSec a]
    rwa [hPre]
  · intro ω
    rcases hf (measurableSet_singleton (f ω)) with ⟨s, _, hsEq⟩
    have h1 : p ω ∈ s := by
      have : ω ∈ f ⁻¹' {f ω} := rfl
      rwa [← hsEq] at this
    have h2 : sec (p ω) ∈ f ⁻¹' {f ω} := by
      rw [← hsEq, Set.mem_preimage, hSec (p ω)]
      exact h1
    exact h2.symm

/-- Relative conditional independence on the Loeb product space: integrating a bounded
`subSigma S`-measurable function against a product of bounded `subSigma (R i)`-measurable functions
with `¬ (S ⊆ R i)` is unchanged by replacing `f` with `μ[f | ssubSigma S]`. -/
theorem loeb_integral_mul_eq_condExp_mul
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {ι : Type*} (I : Finset ι) (R : ι → Finset (Fin m))
    (hnot : ∀ i ∈ I, ¬ (S ⊆ R i))
    {f : FullSpace V 𝒰 → ℝ}
    (hf_meas : @Measurable _ _ (subSigma V 𝒰 S) _ f)
    (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C)
    {h : ι → FullSpace V 𝒰 → ℝ}
    (hh_meas : ∀ i ∈ I, @Measurable _ _ (subSigma V 𝒰 (R i)) _ (h i))
    (hh_bdd : ∀ i ∈ I, ∃ C, ∀ ω, |h i ω| ≤ C) :
    ∫ ω, f ω * ∏ i ∈ I, h i ω ∂(loebFullMeasure V 𝒰 h𝒰) =
      ∫ ω, (loebFullMeasure V 𝒰 h𝒰)[f | ssubSigma V 𝒰 S] ω *
        ∏ i ∈ I, h i ω ∂(loebFullMeasure V 𝒰 h𝒰) := by
  classical
  let μ := loebFullMeasure V 𝒰 h𝒰
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (Finset.univ \ S)
  have hmSS_le : ssubSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
    ssubSigma_le_full V 𝒰 h𝒰 S
  obtain ⟨Cf, hCf⟩ := hf_bdd
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf (Classical.arbitrary _))
  -- Pick uniform bounds for `h i` on `I`.
  have hBoundAll : ∃ Ch : ι → ℝ, (∀ i ∈ I, 0 ≤ Ch i) ∧ ∀ i ∈ I, ∀ ω, |h i ω| ≤ Ch i := by
    refine ⟨fun i ↦ if hi : i ∈ I then max 0 (hh_bdd i hi).choose else 0, ?_, ?_⟩
    · intro i hi; simp [hi]
    · intro i hi ω
      simp only [hi, ↓reduceDIte]
      exact ((hh_bdd i hi).choose_spec ω).trans (le_max_right 0 _)
  obtain ⟨Ch, hCh0, hCh⟩ := hBoundAll
  let g : FullSpace V 𝒰 → ℝ := μ[f | ssubSigma V 𝒰 S]
  have hf_measFull : Measurable f := hf_meas.mono (subSigma_le_full V 𝒰 h𝒰 S) le_rfl
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_measFull.aestronglyMeasurable Cf
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hCf ω)
  -- Clamp `g` to `[-Cf, Cf]` so it is everywhere bounded while remaining `ssubSigma`-measurable.
  let g' : FullSpace V 𝒰 → ℝ := fun ω ↦ max (-Cf) (min Cf (g ω))
  have hg_ae_bdd : ∀ᵐ ω ∂μ, |g ω| ≤ Cf := by
    have hUpper : g ≤ᵐ[μ] fun _ ↦ Cf := by
      have hC_eq : μ[fun _ : FullSpace V 𝒰 ↦ Cf | ssubSigma V 𝒰 S] = fun _ ↦ Cf :=
        condExp_const hmSS_le Cf
      rw [← hC_eq]
      exact condExp_mono hf_int (integrable_const Cf)
        (Filter.Eventually.of_forall fun ω ↦ (le_abs_self (f ω)).trans (hCf ω))
    have hLower : (fun _ ↦ -Cf) ≤ᵐ[μ] g := by
      have hC_eq : μ[fun _ : FullSpace V 𝒰 ↦ -Cf | ssubSigma V 𝒰 S] = fun _ ↦ -Cf :=
        condExp_const hmSS_le (-Cf)
      rw [← hC_eq]
      exact condExp_mono (integrable_const (-Cf)) hf_int
        (Filter.Eventually.of_forall fun ω ↦ (abs_le.mp (hCf ω)).1)
    filter_upwards [hUpper, hLower] with ω hu hl
    exact abs_le.mpr ⟨hl, hu⟩
  have hg'_ae : g' =ᵐ[μ] g := by
    filter_upwards [hg_ae_bdd] with ω hω
    rcases abs_le.mp hω with ⟨hl, hu⟩
    simp [g', min_eq_right hu, max_eq_right hl]
  have hg'_bdd : ∀ ω, |g' ω| ≤ Cf := fun ω ↦ by
    rw [abs_le]
    refine ⟨le_max_left (-Cf) _, max_le (by linarith) (min_le_left Cf _)⟩
  have hg'_measSS : @Measurable _ _ (ssubSigma V 𝒰 S) _ g' := by
    have hgM : @Measurable _ _ (ssubSigma V 𝒰 S) _ g := stronglyMeasurable_condExp.measurable
    exact measurable_const.max (measurable_const.min hgM)
  have hg'_measS : @Measurable _ _ (subSigma V 𝒰 S) _ g' :=
    hg'_measSS.mono (ssubSigma_le_subSigma V 𝒰 h𝒰 S) le_rfl
  have hg'_measFull : Measurable g' := hg'_measSS.mono hmSS_le le_rfl
  -- Factor `f`, `g'`, and each `h i` through their coordinate projections.
  obtain ⟨fS_meas, hfS_eq⟩ := exists_factor_of_measurable_comap
    (projSub_secSub V 𝒰 (Finset.subset_univ S)) hf_meas
  obtain ⟨gS_meas, hgS_eq⟩ := exists_factor_of_measurable_comap
    (projSub_secSub V 𝒰 (Finset.subset_univ S)) hg'_measS
  let fS : Space V 𝒰 S → ℝ := f ∘ secSub V 𝒰 (Finset.subset_univ S)
  let gS : Space V 𝒰 S → ℝ := g' ∘ secSub V 𝒰 (Finset.subset_univ S)
  let hR : ∀ i, Space V 𝒰 (R i) → ℝ := fun i ↦ h i ∘ secSub V 𝒰 (Finset.subset_univ (R i))
  have hhR_meas : ∀ i ∈ I, Measurable (hR i) := fun i hi ↦
    (exists_factor_of_measurable_comap
      (projSub_secSub V 𝒰 (Finset.subset_univ (R i))) (hh_meas i hi)).1
  have hhR_eq : ∀ i ∈ I, ∀ ω, h i ω = hR i (projFull V 𝒰 (R i) ω) := fun i hi ↦
    (exists_factor_of_measurable_comap
      (projSub_secSub V 𝒰 (Finset.subset_univ (R i))) (hh_meas i hi)).2
  -- Product measurability and boundedness on `FullSpace V 𝒰`.
  have hProdMeas : Measurable (fun ω ↦ ∏ i ∈ I, h i ω) :=
    Finset.measurable_prod I fun i hi ↦ (hh_meas i hi).mono (subSigma_le_full V 𝒰 h𝒰 (R i)) le_rfl
  have hProdBnd : ∀ ω, |∏ i ∈ I, h i ω| ≤ ∏ i ∈ I, Ch i := fun ω ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ hCh i hi ω)
  have hEqRHS : ∫ ω, g ω * ∏ i ∈ I, h i ω ∂μ = ∫ ω, g' ω * ∏ i ∈ I, h i ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg'_ae] with ω hω
    rw [hω]
  rw [hEqRHS]
  -- Apply Keisler Fubini to both sides.
  have hFubL := (keisler_fubini_integral V 𝒰 h𝒰 (Finset.subset_univ S)
    (f := fun ω ↦ f ω * ∏ i ∈ I, h i ω) (hf_measFull.mul hProdMeas)
    (C := Cf * ∏ i ∈ I, Ch i) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCf ω) (hProdBnd ω) (abs_nonneg _) hCf0)).2
  have hFubR := (keisler_fubini_integral V 𝒰 h𝒰 (Finset.subset_univ S)
    (f := fun ω ↦ g' ω * ∏ i ∈ I, h i ω) (hg'_measFull.mul hProdMeas)
    (C := Cf * ∏ i ∈ I, Ch i) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hg'_bdd ω) (hProdBnd ω) (abs_nonneg _) hCf0)).2
  change ∫ ω, f ω * ∏ i ∈ I, h i ω ∂(loebMeasure V 𝒰 h𝒰 Finset.univ) =
    ∫ ω, g' ω * ∏ i ∈ I, h i ω ∂(loebMeasure V 𝒰 h𝒰 Finset.univ)
  rw [hFubL, hFubR]
  -- Show that for `μD`-a.e. `y`, the `y`-slice of `∏ i ∈ I, h i` pulls back to an
  -- `ssubSigma`-measurable function of `ω`, allowing `condExp_mul_of_stronglyMeasurable_right`.
  have hSliceGood : ∀ i ∈ I, ∀ᵐ y ∂μD,
      Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
    intro i hi
    have hFubI := (keisler_fubini_integral V 𝒰 h𝒰
      (Finset.inter_subset_left (s₁ := R i) (s₂ := S)) (hhR_meas i hi)
      (C := Ch i) (fun z ↦ hCh i hi _)).1
    exact (measurePreserving_projSub V 𝒰 h𝒰
      (sdiff_inter_subset_univ_sdiff S (R i))).quasiMeasurePreserving.ae hFubI
  have hAllGood : ∀ᵐ y ∂μD, ∀ i ∈ I,
      Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
    have hSet : ∀ᵐ y ∂μD, ∀ i ∈ (I : Set ι),
        Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
          hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
            (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) :=
      (ae_ball_iff I.countable_toSet).mpr hSliceGood
    filter_upwards [hSet] with y hy i hi
    exact hy i hi
  refine integral_congr_ae ?_
  filter_upwards [hAllGood] with y hy
  let ψS : Space V 𝒰 S → ℝ := fun x ↦
    ∏ i ∈ I, h i ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y))
  let Ψ : FullSpace V 𝒰 → ℝ := fun ω ↦ ψS (projFull V 𝒰 S ω)
  have hΨ_eq : ∀ ω, Ψ ω = ∏ i ∈ I,
      hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
        (projFull V 𝒰 (R i ∩ S) ω,
         projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := by
    intro ω
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hhR_eq i hi, projFull_splitSpace_symm_eq V 𝒰 S (R i), projSub_projFull]
  have hΨ_measSS : @Measurable _ _ (ssubSigma V 𝒰 S) _ Ψ := by
    have hEqFun : Ψ = fun ω ↦ ∏ i ∈ I,
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projFull V 𝒰 (R i ∩ S) ω,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := funext hΨ_eq
    rw [hEqFun]
    have hFactorM : ∀ i ∈ I, @Measurable _ _ (ssubSigma V 𝒰 S) _
        (fun ω ↦ hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projFull V 𝒰 (R i ∩ S) ω,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
      intro i hi
      have hSub : R i ∩ S ∈ S.ssubsets := by
        rw [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_right, fun hEq ↦ hnot i hi ?_⟩
        rw [← hEq]
        exact Finset.inter_subset_left
      have hCompM : @Measurable _ _ (subSigma V 𝒰 (R i ∩ S)) _
          (fun ω ↦ hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
            (projFull V 𝒰 (R i ∩ S) ω,
             projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) :=
        (hy i hi).comp (comap_measurable (projFull V 𝒰 (R i ∩ S)))
      exact hCompM.mono (le_iSup₂ (f := fun T _ ↦ subSigma V 𝒰 T) (R i ∩ S) hSub) le_rfl
    have hProdSS : ∀ (J : Finset ι) (F : ι → FullSpace V 𝒰 → ℝ),
        (∀ i ∈ J, @Measurable _ _ (ssubSigma V 𝒰 S) _ (F i)) →
        @Measurable _ _ (ssubSigma V 𝒰 S) _ (fun ω ↦ ∏ i ∈ J, F i ω) := by
      intro J F hF
      induction J using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact @measurable_const ℝ (FullSpace V 𝒰) _ (ssubSigma V 𝒰 S) 1
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hF a (Finset.mem_insert_self a s)).mul
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact hProdSS I _ hFactorM
  have hΨ_measFull : Measurable Ψ := hΨ_measSS.mono hmSS_le le_rfl
  have hΨ_bdd : ∀ ω, |Ψ ω| ≤ ∏ i ∈ I, Ch i := fun ω ↦ hProdBnd _
  have hfΨ_int : Integrable (f * Ψ) μ :=
    Integrable.of_bound (hf_measFull.mul hΨ_measFull).aestronglyMeasurable (Cf * ∏ i ∈ I, Ch i)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf ω) (hΨ_bdd ω) (abs_nonneg _) hCf0)
  have hψS_meas : Measurable ψS := by
    have hEqFun : ψS = fun x ↦ ∏ i ∈ I,
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projSub V 𝒰 Finset.inter_subset_right x,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := by
      ext x
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hhR_eq i hi, projFull_splitSpace_symm_eq V 𝒰 S (R i)]
    rw [hEqFun]
    exact Finset.measurable_prod I fun i hi ↦
      (hy i hi).comp (measurable_projSub V 𝒰 h𝒰 Finset.inter_subset_right)
  have hMapS : μ.map (projFull V 𝒰 S) = μS := (measurePreserving_projFull V 𝒰 h𝒰 S).map_eq
  have hPullL : ∫ x, f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
      ∫ ω, f ω * Ψ ω ∂μ := by
    have hEqX : (fun x ↦ f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x) =
        fun x ↦ fS x * ψS x := by
      ext x; rw [hfS_eq, projSub_splitSpace_symm]
    rw [hEqX, ← hMapS, integral_map (f := fun x ↦ fS x * ψS x)
      (measurable_projFull V 𝒰 h𝒰 S).aemeasurable
      (fS_meas.mul hψS_meas).aestronglyMeasurable]
    congr 1; ext ω; exact congrArg (· * Ψ ω) (hfS_eq ω).symm
  have hPullR : ∫ x, g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
      ∫ ω, g' ω * Ψ ω ∂μ := by
    have hEqX : (fun x ↦ g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x) =
        fun x ↦ gS x * ψS x := by
      ext x; rw [hgS_eq, projSub_splitSpace_symm]
    rw [hEqX, ← hMapS, integral_map (f := fun x ↦ gS x * ψS x)
      (measurable_projFull V 𝒰 h𝒰 S).aemeasurable
      (gS_meas.mul hψS_meas).aestronglyMeasurable]
    congr 1; ext ω; exact congrArg (· * Ψ ω) (hgS_eq ω).symm
  change ∫ x, f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
    ∫ x, g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS
  rw [hPullL, hPullR]
  calc ∫ ω, f ω * Ψ ω ∂μ
      = ∫ ω, μ[f * Ψ | ssubSigma V 𝒰 S] ω ∂μ := (integral_condExp hmSS_le).symm
    _ = ∫ ω, (g * Ψ) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
          hΨ_measSS.stronglyMeasurable hfΨ_int hf_int)
    _ = ∫ ω, g' ω * Ψ ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg'_ae] with ω hω
        simp [hω]

/-- **Simultaneous hypergraph counting factorization on `FullSpace V 𝒰`**:
given an antichain `F` of coordinate subsets (e.g., all of uniform cardinality `r`), bounded
`subSigma e`-measurable functions `f e`, bounded `ssubSigma e`-measurable conditional expectation
representatives `f' e =ᵐ μ[f e | ssubSigma e]`, and lower factors `h k` measurable wrt
`subSigma (T k)` with `¬ (e ⊆ T k)` for all `e ∈ F, k ∈ K`, replacing every `f e` by `f' e`
preserves the joint integral. -/
theorem loeb_counting_prod_eq_condExp
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {F : Finset (Finset (Fin m))}
    (hF : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ¬ (e₁ ⊆ e₂))
    {f f' : Finset (Fin m) → FullSpace V 𝒰 → ℝ}
    (hf_meas : ∀ e ∈ F, @Measurable _ _ (subSigma V 𝒰 e) _ (f e))
    (hf_bdd : ∀ e ∈ F, ∃ C, ∀ ω, |f e ω| ≤ C)
    (hf'_meas : ∀ e ∈ F, @Measurable _ _ (ssubSigma V 𝒰 e) _ (f' e))
    (hf'_bdd : ∀ e ∈ F, ∃ C, ∀ ω, |f' e ω| ≤ C)
    (hce : ∀ e ∈ F, f' e =ᵐ[loebFullMeasure V 𝒰 h𝒰]
      (loebFullMeasure V 𝒰 h𝒰)[f e | ssubSigma V 𝒰 e])
    {κ : Type*} (K : Finset κ) (T : κ → Finset (Fin m))
    (hT : ∀ e ∈ F, ∀ k ∈ K, ¬ (e ⊆ T k))
    {h : κ → FullSpace V 𝒰 → ℝ}
    (hh_meas : ∀ k ∈ K, @Measurable _ _ (subSigma V 𝒰 (T k)) _ (h k))
    (hh_bdd : ∀ k ∈ K, ∃ C, ∀ ω, |h k ω| ≤ C) :
    ∫ ω, (∏ e ∈ F, f e ω) * (∏ k ∈ K, h k ω) ∂(loebFullMeasure V 𝒰 h𝒰) =
      ∫ ω, (∏ e ∈ F, f' e ω) * (∏ k ∈ K, h k ω) ∂(loebFullMeasure V 𝒰 h𝒰) := by
  classical
  let μ := loebFullMeasure V 𝒰 h𝒰
  suffices hStep : ∀ J : Finset (Finset (Fin m)), J ⊆ F →
      ∫ ω, (∏ e ∈ F \ J, f e ω) * (∏ e ∈ J, f' e ω) * (∏ k ∈ K, h k ω) ∂μ =
        ∫ ω, (∏ e ∈ F, f e ω) * (∏ k ∈ K, h k ω) ∂μ by
    have hFull := hStep F Finset.Subset.rfl
    simpa [Finset.sdiff_self] using hFull.symm
  intro J
  induction J using Finset.induction_on with
  | empty => intro _; simp
  | insert e₀ J he₀ ih =>
    intro hJ'
    have he₀F : e₀ ∈ F := hJ' (Finset.mem_insert_self e₀ J)
    have hJF : J ⊆ F := (Finset.subset_insert e₀ J).trans hJ'
    let idx : Finset (Finset (Fin m) ⊕ κ) :=
      (F.erase e₀).map Function.Embedding.inl ∪ K.map Function.Embedding.inr
    let R : Finset (Fin m) ⊕ κ → Finset (Fin m) := Sum.elim id T
    let ψ : Finset (Fin m) ⊕ κ → FullSpace V 𝒰 → ℝ :=
      Sum.elim (fun e ω ↦ if e ∈ J then f' e ω else f e ω) h
    have hmem_inl : ∀ {e : Finset (Fin m)}, Sum.inl e ∈ idx ↔ e ∈ F.erase e₀ := fun {e} ↦ by
      simp [idx]
    have hmem_inr : ∀ {k : κ}, Sum.inr k ∈ idx ↔ k ∈ K := fun {k} ↦ by
      simp [idx]
    have hnot : ∀ i ∈ idx, ¬ (e₀ ⊆ R i) := by
      rintro (e | k) hi
      · rw [hmem_inl] at hi
        exact hF e₀ he₀F e (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm
      · rw [hmem_inr] at hi
        exact hT e₀ he₀F k hi
    have hψ_meas : ∀ i ∈ idx, @Measurable _ _ (subSigma V 𝒰 (R i)) _ (ψ i) := by
      rintro (e | k) hi
      · rw [hmem_inl] at hi
        have heF : e ∈ F := Finset.mem_of_mem_erase hi
        dsimp only [ψ, R, Sum.elim_inl, id_eq]
        split_ifs
        · exact (hf'_meas e heF).mono (ssubSigma_le_subSigma V 𝒰 h𝒰 e) le_rfl
        · exact hf_meas e heF
      · rw [hmem_inr] at hi
        exact hh_meas k hi
    have hψ_bdd : ∀ i ∈ idx, ∃ C, ∀ ω, |ψ i ω| ≤ C := by
      rintro (e | k) hi
      · rw [hmem_inl] at hi
        have heF : e ∈ F := Finset.mem_of_mem_erase hi
        dsimp only [ψ, Sum.elim_inl]
        split_ifs
        · exact hf'_bdd e heF
        · exact hf_bdd e heF
      · rw [hmem_inr] at hi
        exact hh_bdd k hi
    have hProdIdx : ∀ ω, ∏ i ∈ idx, ψ i ω =
        (∏ e ∈ F \ insert e₀ J, f e ω) * (∏ e ∈ J, f' e ω) * ∏ k ∈ K, h k ω := by
      intro ω
      have hDisjIK : Disjoint ((F.erase e₀).map Function.Embedding.inl)
          (K.map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
        cases hEq
      have hSplit : F.erase e₀ = (F \ insert e₀ J) ∪ J := by
        ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hne, heF⟩; by_cases heJ : e ∈ J
          · exact Or.inr heJ
          · exact Or.inl ⟨heF, by rintro (rfl | h) <;> contradiction⟩
        · rintro (⟨heF, hnot⟩ | heJ)
          · exact ⟨fun h ↦ hnot (Or.inl h), heF⟩
          · exact ⟨fun h ↦ he₀ (h ▸ heJ), hJF heJ⟩
      have hDisjSJ : Disjoint (F \ insert e₀ J) J := by
        rw [Finset.disjoint_left]
        intro e he1 he2; exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_insert_of_mem he2)
      rw [Finset.prod_union hDisjIK, Finset.prod_map, Finset.prod_map, hSplit,
        Finset.prod_union hDisjSJ]
      congr 1; congr 1
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hneJ : e ∉ J := fun h ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_of_mem h)
        simp [ψ, hneJ]
      · exact Finset.prod_congr rfl fun e he ↦ by simp [ψ, he]
    have hSdiffIns : F \ J = insert e₀ (F \ insert e₀ J) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases he : e = e₀ <;> simp [he, he₀F, he₀]
    have he₀NotSdiff : e₀ ∉ F \ insert e₀ J := by simp
    have hLHS_eq : ∀ ω, (∏ e ∈ F \ insert e₀ J, f e ω) * (∏ e ∈ insert e₀ J, f' e ω) *
        (∏ k ∈ K, h k ω) = f' e₀ ω * ∏ i ∈ idx, ψ i ω := fun ω ↦ by
      rw [hProdIdx ω, Finset.prod_insert he₀]; ring
    have hRHS_eq : ∀ ω, (∏ e ∈ F \ J, f e ω) * (∏ e ∈ J, f' e ω) * (∏ k ∈ K, h k ω) =
        f e₀ ω * ∏ i ∈ idx, ψ i ω := fun ω ↦ by
      rw [hProdIdx ω, hSdiffIns, Finset.prod_insert he₀NotSdiff]; ring
    have hStepCE := loeb_integral_mul_eq_condExp_mul V 𝒰 h𝒰 e₀ idx R hnot
      (hf_meas e₀ he₀F) (hf_bdd e₀ he₀F) hψ_meas hψ_bdd
    calc ∫ ω, (∏ e ∈ F \ insert e₀ J, f e ω) * (∏ e ∈ insert e₀ J, f' e ω) *
            (∏ k ∈ K, h k ω) ∂μ
        = ∫ ω, f' e₀ ω * ∏ i ∈ idx, ψ i ω ∂μ := by simp_rw [hLHS_eq]
      _ = ∫ ω, μ[f e₀ | ssubSigma V 𝒰 e₀] ω * ∏ i ∈ idx, ψ i ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hce e₀ he₀F] with ω hω; rw [hω]
      _ = ∫ ω, f e₀ ω * ∏ i ∈ idx, ψ i ω ∂μ := hStepCE.symm
      _ = ∫ ω, (∏ e ∈ F \ J, f e ω) * (∏ e ∈ J, f' e ω) * (∏ k ∈ K, h k ω) ∂μ := by
          simp_rw [hRHS_eq]
      _ = ∫ ω, (∏ e ∈ F, f e ω) * (∏ k ∈ K, h k ω) ∂μ := ih hJF

/-- The sub-σ-algebra on `FullSpace V 𝒰` generated directly by coordinate-`S` internal sets
(without Carathéodory null-set completion). -/
@[expose, instance_reducible]
noncomputable def rawSubSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  MeasurableSpace.generateFrom {E | ∃ A, E = projFull V 𝒰 S ⁻¹' intSet V 𝒰 S A}

/-- The sub-σ-algebra on `FullSpace V 𝒰` generated by `rawSubSigma V 𝒰 T` for strict subsets
`T ⊂ S`. -/
@[expose, instance_reducible]
noncomputable def rawSsubSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  ⨆ T ∈ S.ssubsets, rawSubSigma V 𝒰 T

lemma rawSubSigma_le_subSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    rawSubSigma V 𝒰 S ≤ subSigma V 𝒰 S := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨A, rfl⟩
  exact measurableSet_subSigma_of_isInternal V 𝒰 S (isInternal_intSet V 𝒰 S A)

lemma rawSsubSigma_le_ssubSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    rawSsubSigma V 𝒰 S ≤ ssubSigma V 𝒰 S :=
  iSup₂_le fun T hT ↦
    (rawSubSigma_le_subSigma V 𝒰 T).trans
      (le_iSup₂ (f := fun U (_ : U ∈ S.ssubsets) ↦ subSigma V 𝒰 U) T hT)

lemma exists_measurableSet_ae_eq_of_generateFrom {Ω : Type*} {m₀ m₁ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} {S : Set (Set Ω)}
    (hS : ∀ s ∈ S, ∃ t, MeasurableSet[m₁] t ∧ μ (symmDiff s t) = 0)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.generateFrom S] s) :
    ∃ t, MeasurableSet[m₁] t ∧ μ (symmDiff s t) = 0 := by
  induction hs with
  | basic u hu => exact hS u hu
  | empty => exact ⟨∅, @MeasurableSet.empty _ m₁, by simp⟩
  | compl u _ ih =>
    obtain ⟨t, ht, h0⟩ := ih
    refine ⟨tᶜ, MeasurableSet.compl ht, ?_⟩
    have hEq : symmDiff uᶜ tᶜ = symmDiff u t := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
    rwa [hEq]
  | iUnion f _ ih =>
    choose t ht h0 using ih
    refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null h0)
    simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨⟨i, hi⟩, hnt⟩ | ⟨⟨i, hi⟩, hnf⟩
    · exact ⟨i, Or.inl ⟨hi, fun hti ↦ hnt ⟨i, hti⟩⟩⟩
    · exact ⟨i, Or.inr ⟨hi, fun hfi ↦ hnf ⟨i, hfi⟩⟩⟩

lemma exists_rawSubSigma_ae_eq (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (FullSpace V 𝒰)} (hE : MeasurableSet[subSigma V 𝒰 S] E) :
    ∃ E₀, MeasurableSet[rawSubSigma V 𝒰 S] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0 := by
  rcases hE with ⟨E₁, hE₁, rfl⟩
  obtain ⟨A, B, hAm, hBm, hAE, hEB, hBA0⟩ := exists_generateFrom_sandwich V 𝒰 h𝒰 S hE₁
  have hRawA : MeasurableSet[rawSubSigma V 𝒰 S] (projFull V 𝒰 S ⁻¹' A) := by
    clear hAE hEB hBA0 hBm hE₁
    induction hAm with
    | basic s hs =>
      rcases hs with ⟨C, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨C, rfl⟩
    | empty => exact @MeasurableSet.empty _ (rawSubSigma V 𝒰 S)
    | compl s _ ih => exact ih.compl
    | iUnion f _ ih => rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion ih
  have hloeb : loebFullMeasure V 𝒰 h𝒰 (projFull V 𝒰 S ⁻¹' (B \ A)) = 0 := by
    rw [loebMeasure_preimage_projFull V 𝒰 h𝒰 S
      ((generateFrom_isInternal_le V 𝒰 S _ hBm).diff (generateFrom_isInternal_le V 𝒰 S _ hAm))]
    exact hBA0
  refine ⟨projFull V 𝒰 S ⁻¹' A, hRawA, measure_mono_null (fun ω hω ↦ ?_) hloeb⟩
  rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hEB h1, h2⟩
  · exact absurd (hAE h1) h2

lemma exists_rawSsubSigma_ae_eq (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (FullSpace V 𝒰)} (hE : MeasurableSet[ssubSigma V 𝒰 S] E) :
    ∃ E₀, MeasurableSet[rawSsubSigma V 𝒰 S] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0 := by
  let gen : Set (Set (FullSpace V 𝒰)) :=
    ⋃ T ∈ S.ssubsets, {s | MeasurableSet[subSigma V 𝒰 T] s}
  have hGenEq : ssubSigma V 𝒰 S = MeasurableSpace.generateFrom gen := by
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun T hT s hs ↦
        MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion₂.mpr ⟨T, hT, hs⟩)
    · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      rcases Set.mem_iUnion₂.mp hs with ⟨T, hT, hsT⟩
      exact le_iSup₂ (f := fun U (_ : U ∈ S.ssubsets) ↦ subSigma V 𝒰 U) T hT s hsT
  rw [hGenEq] at hE
  refine exists_measurableSet_ae_eq_of_generateFrom
    (m₁ := rawSsubSigma V 𝒰 S) (μ := loebFullMeasure V 𝒰 h𝒰) (fun s hs ↦ ?_) hE
  rcases Set.mem_iUnion₂.mp hs with ⟨T, hT, hsT⟩
  obtain ⟨t, ht, h0⟩ := exists_rawSubSigma_ae_eq V 𝒰 h𝒰 T hsT
  exact ⟨t, le_iSup₂ (f := fun U (_ : U ∈ S.ssubsets) ↦ rawSubSigma V 𝒰 U) T hT t ht, h0⟩

lemma exists_comap_ssubSigma_ae_eq_of_raw_le (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) {α : Type*} {p : FullSpace V 𝒰 → α}
    {S : Finset (Fin m)} {mL : MeasurableSpace α}
    (hraw : rawSsubSigma V 𝒰 S ≤ mL.comap p)
    {E : Set (FullSpace V 𝒰)} (hE : MeasurableSet[ssubSigma V 𝒰 S] E) :
    ∃ E₀, MeasurableSet[mL.comap p] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0 := by
  obtain ⟨E₀, hE₀, h0⟩ := exists_rawSsubSigma_ae_eq V 𝒰 h𝒰 S hE
  exact ⟨E₀, hraw E₀ hE₀, h0⟩

/-- Transfer conditional expectation along a measure-preserving map `p : FullSpace V 𝒰 → α`
whose pulled-back lower σ-algebra `mL.comap p` agrees with `ssubSigma V 𝒰 S` up to null sets. -/
lemma condExp_ssubSigma_comp_ae_eq (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) {α : Type*} {mL : MeasurableSpace α}
    [mα : MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {p : FullSpace V 𝒰 → α}
    (hp : MeasurePreserving p (loebFullMeasure V 𝒰 h𝒰) ν) {S : Finset (Fin m)}
    (hmL_le : mL ≤ mα) (hmL_comap : mL.comap p ≤ ssubSigma V 𝒰 S)
    (h_ae : ∀ E, MeasurableSet[ssubSigma V 𝒰 S] E →
      ∃ E₀, MeasurableSet[mL.comap p] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0)
    {f : α → ℝ} (hf : Integrable f ν) :
    (ν[f | mL]) ∘ p =ᵐ[loebFullMeasure V 𝒰 h𝒰]
      (loebFullMeasure V 𝒰 h𝒰)[f ∘ p | ssubSigma V 𝒰 S] := by
  have : IsFiniteMeasure (ν.trim hmL_le) := isFiniteMeasure_trim hmL_le
  exact (hp.condExp_comap hmL_le hf.aestronglyMeasurable).symm.trans
    (TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq hmL_comap
      (ssubSigma_le_full V 𝒰 h𝒰 S) fun E hE ↦
        let ⟨E₀, hE₀, h0⟩ := h_ae E hE
        ⟨E₀, hE₀, measure_symmDiff_eq_zero_iff.mp h0⟩).symm

/-- Simultaneous hypergraph counting factorization transferred along a measure-preserving map
`p : FullSpace V 𝒰 → α`. -/
theorem loeb_counting_prod_eq_condExp_of_measurePreserving
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {α : Type*} [mα : MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {p : FullSpace V 𝒰 → α} (hp : MeasurePreserving p (loebFullMeasure V 𝒰 h𝒰) ν)
    {F : Finset (Finset (Fin m))} (hF : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ¬ (e₁ ⊆ e₂))
    (mS mL : Finset (Fin m) → MeasurableSpace α)
    (hmS_le : ∀ e ∈ F, mS e ≤ mα) (hmL_le : ∀ e ∈ F, mL e ≤ mα)
    (hmS_comap : ∀ e ∈ F, (mS e).comap p ≤ subSigma V 𝒰 e)
    (hmL_comap : ∀ e ∈ F, (mL e).comap p ≤ ssubSigma V 𝒰 e)
    (h_ae : ∀ e ∈ F, ∀ E, MeasurableSet[ssubSigma V 𝒰 e] E →
      ∃ E₀, MeasurableSet[(mL e).comap p] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0)
    {f f' : Finset (Fin m) → α → ℝ}
    (hf_meas : ∀ e ∈ F, @Measurable _ _ (mS e) _ (f e))
    (hf_bdd : ∀ e ∈ F, ∃ C, ∀ x, |f e x| ≤ C)
    (hf'_meas : ∀ e ∈ F, @Measurable _ _ (mL e) _ (f' e))
    (hf'_bdd : ∀ e ∈ F, ∃ C, ∀ x, |f' e x| ≤ C)
    (hce : ∀ e ∈ F, f' e =ᵐ[ν] ν[f e | mL e])
    {κ : Type*} (K : Finset κ) (T : κ → Finset (Fin m))
    (hT : ∀ e ∈ F, ∀ k ∈ K, ¬ (e ⊆ T k))
    (mT : κ → MeasurableSpace α) (hmT_le : ∀ k ∈ K, mT k ≤ mα)
    (hmT_comap : ∀ k ∈ K, (mT k).comap p ≤ subSigma V 𝒰 (T k))
    {h : κ → α → ℝ} (hh_meas : ∀ k ∈ K, @Measurable _ _ (mT k) _ (h k))
    (hh_bdd : ∀ k ∈ K, ∃ C, ∀ x, |h k x| ≤ C) :
    ∫ x, (∏ e ∈ F, f e x) * (∏ k ∈ K, h k x) ∂ν =
      ∫ x, (∏ e ∈ F, f' e x) * (∏ k ∈ K, h k x) ∂ν := by
  let μ := loebFullMeasure V 𝒰 h𝒰
  have hce_full : ∀ e ∈ F,
      (fun ω ↦ f' e (p ω)) =ᵐ[μ] μ[fun ω ↦ f e (p ω) | ssubSigma V 𝒰 e] := by
    intro e he
    obtain ⟨C, hC⟩ := hf_bdd e he
    have hf_int : Integrable (f e) ν :=
      Integrable.of_bound ((hf_meas e he).mono (hmS_le e he) le_rfl).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    have hpull : (fun ω ↦ f' e (p ω)) =ᵐ[μ] ((ν[f e | mL e]) ∘ p) :=
      hp.quasiMeasurePreserving.ae (hce e he)
    exact hpull.trans
      (condExp_ssubSigma_comp_ae_eq V 𝒰 h𝒰 hp (hmL_le e he) (hmL_comap e he) (h_ae e he) hf_int)
  have hmProd : ∀ (g : Finset (Fin m) → α → ℝ), (∀ e ∈ F, Measurable (g e)) →
      Measurable (fun x ↦ (∏ e ∈ F, g e x) * (∏ k ∈ K, h k x)) := fun g hg ↦
    (Finset.measurable_prod F hg).mul
      (Finset.measurable_prod K fun k hk ↦ (hh_meas k hk).mono (hmT_le k hk) le_rfl)
  have hL : ∫ x, (∏ e ∈ F, f e x) * (∏ k ∈ K, h k x) ∂ν =
      ∫ ω, (∏ e ∈ F, f e (p ω)) * (∏ k ∈ K, h k (p ω)) ∂μ := by
    rw [← hp.map_eq, integral_map hp.aemeasurable
      (hmProd f fun e he ↦ (hf_meas e he).mono (hmS_le e he) le_rfl).aestronglyMeasurable]
  have hR : ∫ x, (∏ e ∈ F, f' e x) * (∏ k ∈ K, h k x) ∂ν =
      ∫ ω, (∏ e ∈ F, f' e (p ω)) * (∏ k ∈ K, h k (p ω)) ∂μ := by
    rw [← hp.map_eq, integral_map hp.aemeasurable
      (hmProd f' fun e he ↦ (hf'_meas e he).mono (hmL_le e he) le_rfl).aestronglyMeasurable]
  rw [hL, hR]
  exact loeb_counting_prod_eq_condExp V 𝒰 h𝒰 hF
    (fun e he ↦ ((hf_meas e he).comp (comap_measurable p)).mono (hmS_comap e he) le_rfl)
    (fun e he ↦ let ⟨C, hC⟩ := hf_bdd e he; ⟨C, fun ω ↦ hC (p ω)⟩)
    (fun e he ↦ ((hf'_meas e he).comp (comap_measurable p)).mono (hmL_comap e he) le_rfl)
    (fun e he ↦ let ⟨C, hC⟩ := hf'_bdd e he; ⟨C, fun ω ↦ hC (p ω)⟩)
    hce_full K T hT
    (fun k hk ↦ ((hh_meas k hk).comp (comap_measurable p)).mono (hmT_comap k hk) le_rfl)
    (fun k hk ↦ let ⟨C, hC⟩ := hh_bdd k hk; ⟨C, fun ω ↦ hC (p ω)⟩)

/-- Relative conditional independence transferred along a measure-preserving map
`p : FullSpace V 𝒰 → α`. -/
theorem loeb_integral_mul_eq_condExp_mul_of_measurePreserving
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {α : Type*} {mS mL : MeasurableSpace α} [mα : MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {p : FullSpace V 𝒰 → α} (hp : MeasurePreserving p (loebFullMeasure V 𝒰 h𝒰) ν)
    (S : Finset (Fin m)) (hmS_le : mS ≤ mα) (hmL_le : mL ≤ mα)
    (hmS_comap : mS.comap p ≤ subSigma V 𝒰 S) (hmL_comap : mL.comap p ≤ ssubSigma V 𝒰 S)
    (h_ae : ∀ E, MeasurableSet[ssubSigma V 𝒰 S] E →
      ∃ E₀, MeasurableSet[mL.comap p] E₀ ∧ loebFullMeasure V 𝒰 h𝒰 (symmDiff E E₀) = 0)
    {ι : Type*} (I : Finset ι) (R : ι → Finset (Fin m))
    (mR : ι → MeasurableSpace α) (hmR_le : ∀ i ∈ I, mR i ≤ mα)
    (hmR_comap : ∀ i ∈ I, (mR i).comap p ≤ subSigma V 𝒰 (R i))
    (hnot : ∀ i ∈ I, ¬ (S ⊆ R i))
    {f : α → ℝ} (hf_meas : @Measurable _ _ mS _ f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    {h : ι → α → ℝ} (hh_meas : ∀ i ∈ I, @Measurable _ _ (mR i) _ (h i))
    (hh_bdd : ∀ i ∈ I, ∃ C, ∀ x, |h i x| ≤ C) :
    ∫ x, f x * ∏ i ∈ I, h i x ∂ν = ∫ x, ν[f | mL] x * ∏ i ∈ I, h i x ∂ν := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bdd
  let g : α → ℝ := fun x ↦ max (-Cf) (min Cf ((ν[f | mL]) x))
  have hf_int : Integrable f ν :=
    Integrable.of_bound (hf_meas.mono hmS_le le_rfl).aestronglyMeasurable Cf
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCf x)
  have hg_meas : @Measurable _ _ mL _ g :=
    measurable_const.max (measurable_const.min
      (stronglyMeasurable_condExp (μ := ν) (m := mL) (f := f)).measurable)
  have hg_bdd : ∀ x, |g x| ≤ Cf := fun x ↦ by
    have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf (p (Classical.arbitrary _)))
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_ae : g =ᵐ[ν] ν[f | mL] := by
    have hU : ν[f | mL] ≤ᵐ[ν] fun _ ↦ Cf := by
      rw [← condExp_const (μ := ν) hmL_le Cf]
      exact condExp_mono hf_int (integrable_const Cf)
        (Filter.Eventually.of_forall fun x ↦ (le_abs_self (f x)).trans (hCf x))
    have hL : (fun _ ↦ -Cf) ≤ᵐ[ν] ν[f | mL] := by
      rw [← condExp_const (μ := ν) hmL_le (-Cf)]
      exact condExp_mono (integrable_const (-Cf)) hf_int
        (Filter.Eventually.of_forall fun x ↦ (abs_le.mp (hCf x)).1)
    filter_upwards [hU, hL] with x hu hl; simp only [g, min_eq_right hu, max_eq_right hl]
  have hEq := loeb_counting_prod_eq_condExp_of_measurePreserving V 𝒰 h𝒰 hp
    (F := {S}) (fun _ h1 _ h2 hne ↦ absurd (by simp_all) hne)
    (fun _ ↦ mS) (fun _ ↦ mL) (fun _ _ ↦ hmS_le) (fun _ _ ↦ hmL_le)
    (fun _ h ↦ by cases Finset.mem_singleton.mp h; exact hmS_comap)
    (fun _ h ↦ by cases Finset.mem_singleton.mp h; exact hmL_comap)
    (fun _ h ↦ by cases Finset.mem_singleton.mp h; exact h_ae)
    (f := fun _ ↦ f) (f' := fun _ ↦ g)
    (fun _ _ ↦ hf_meas) (fun _ _ ↦ ⟨Cf, hCf⟩) (fun _ _ ↦ hg_meas) (fun _ _ ↦ ⟨Cf, hg_bdd⟩)
    (fun _ _ ↦ hg_ae) I R (fun _ h i hi ↦ by cases Finset.mem_singleton.mp h; exact hnot i hi)
    mR hmR_le hmR_comap hh_meas hh_bdd
  simp only [Finset.prod_singleton] at hEq
  rw [hEq]
  exact integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])

end ProjectionsAndIndependence

end LoebProduct
