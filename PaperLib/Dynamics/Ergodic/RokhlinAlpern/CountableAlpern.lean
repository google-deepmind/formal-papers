/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap

import PaperLib.Dynamics.Ergodic.RokhlinAlpern.AlpernStep
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.SetwiseFrobenius

/-!
# Alpern's Countable Multitower Theorem

This module establishes Alpern's countable multitower partition theorem
(`PaperLib.MeasureTheory.exists_countable_alpern_tower`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): on a countably separated finite measure
space `(X, μ)`, every aperiodic measure-preserving measurable automorphism `T : X ≃ᵐ X` admits a
measurable mod-`0` partition `X = ⋃ j : ℕ, towerSet T (B j) (h j)` into `T`-towers of arbitrary
setwise-coprime positive heights `h : ℕ → ℕ` (`∀ d, (∀ j, d ∣ h j) → d = 1`) with arbitrary
prescribed positive measure shares `a : ℕ → ℝ` (`∑' j, a j = 1`).

## Main results

* `PaperLib.MeasureTheory.exists_countable_alpern_tower`: Alpern's countable multitower partition
  theorem.

## References

* S. Alpern, *Generic properties of measure preserving homeomorphisms*, in *Ergodic Theory*,
  Lecture Notes in Mathematics, vol. 729, Springer, 1979, `doi:10.1007/bfb0063279`.
* S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory and
  Dynamical Systems **1** (1981), 135–143, `doi:10.1017/s0143385700009172`.
* S. Alpern and V. S. Prasad, *Typical Dynamics of Volume Preserving Homeomorphisms*, Cambridge
  University Press, 2001, `doi:10.1017/cbo9780511543180`.
* D. J. Rudolph, *Fundamentals of Measurable Dynamics: Ergodic Theory on Lebesgue Spaces*,
  Clarendon Press, Oxford, 1990.
* Valery V. Ryzhikov, *Slow convergences of ergodic averages*, arXiv:2211.06599 (2022) (source
  licensed under CC BY 4.0).

## Tags

ergodic theory, Alpern theorem, Rokhlin tower, countable multitower, measure-preserving system
-/

public section

open _root_.MeasureTheory Filter Function Set Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory

section CountableAlpern

private lemma exists_prefix_sum_gt_and_gcd_eq_one
    (h : ℕ → ℕ) (hh : ∀ j, 1 ≤ h j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ h j) → d = 1)
    (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_sum : ∑' j, a j = 1) :
    Summable a ∧
      ∃ K : ℕ, 1 ≤ K ∧ (3 : ℝ) / 4 < ∑ i ∈ Finset.range K, a i ∧ (Finset.range K).gcd h = 1 := by
  classical
  have ha_summ : Summable a := by
    by_contra hnot
    have h0 := tsum_eq_zero_of_not_summable hnot
    linarith
  have htend_a : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop (𝓝 1) := by
    simpa only [← ha_sum] using ha_summ.hasSum.tendsto_sum_nat
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp ((tendsto_order.mp htend_a).1 ((3 : ℝ) / 4) (by norm_num))
  let K₁ : ℕ := max K₀ 1
  have hK₁_pos : 1 ≤ K₁ := le_max_right K₀ 1
  have hK₁_sum : (3 : ℝ) / 4 < ∑ i ∈ Finset.range K₁, a i := by
    have hle : ∑ i ∈ Finset.range K₀, a i ≤ ∑ i ∈ Finset.range K₁, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left K₀ 1))
        fun i _ _ ↦ (ha_pos i).le
    exact lt_of_lt_of_le (hK₀ K₀ le_rfl) hle
  let g₁ : ℕ := (Finset.range K₁).gcd h
  have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos
    (Finset.gcd_dvd (Finset.mem_range.mpr hK₁_pos)) (hh 0)
  have hbad : ∀ d ∈ Finset.Icc 2 g₁, ∃ j, ¬ (d ∣ h j) := fun d hd ↦ by
    by_contra hall
    push Not at hall
    have hd1 : d = 1 := hgcd d hall
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    omega
  let K : ℕ := max K₁ ((Finset.Icc 2 g₁).sup fun d ↦
    if hd : d ∈ Finset.Icc 2 g₁ then Classical.choose (hbad d hd) + 1 else 0)
  have hK₁_le_K : K₁ ≤ K := le_max_left K₁ _
  have hK_pos : 1 ≤ K := le_trans hK₁_pos hK₁_le_K
  have hK_sum : (3 : ℝ) / 4 < ∑ i ∈ Finset.range K, a i :=
    lt_of_lt_of_le hK₁_sum (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hK₁_le_K) fun i _ _ ↦ (ha_pos i).le)
  have hgcd_K : (Finset.range K).gcd h = 1 := by
    set g := (Finset.range K).gcd h
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos
      (Finset.gcd_dvd (Finset.mem_range.mpr hK_pos)) (hh 0)
    have hg_dvd : g ∣ g₁ := Finset.gcd_mono (Finset.range_mono hK₁_le_K)
    have hg_le : g ≤ g₁ := Nat.le_of_dvd hg₁_pos hg_dvd
    by_contra hgne
    have hg_mem : g ∈ Finset.Icc 2 g₁ := Finset.mem_Icc.mpr ⟨by omega, hg_le⟩
    have hj_lt : Classical.choose (hbad g hg_mem) + 1 ≤ K := le_trans (by
      have hsup := Finset.le_sup (f := fun d ↦
        if hd : d ∈ Finset.Icc 2 g₁ then Classical.choose (hbad d hd) + 1 else 0) hg_mem
      simpa [hg_mem] using hsup) (le_max_right K₁ _)
    have hj_dvd : g ∣ h (Classical.choose (hbad g hg_mem)) :=
      Finset.gcd_dvd (Finset.mem_range.mpr (by omega))
    exact Classical.choose_spec (hbad g hg_mem) hj_dvd
  exact ⟨ha_summ, K, hK_pos, hK_sum, hgcd_K⟩

private lemma liminf_symmDiff_subset_iUnion_succ {X : Type*} (S : ℕ → Set X) (M : ℕ) :
    ((⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), S n) \ S M) ∪
      (S M \ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), S n) ⊆
      ⋃ r : ℕ, (S (M + r + 1) \ S (M + r)) ∪ (S (M + r) \ S (M + r + 1)) := by
  classical
  intro x hx
  rcases hx with ⟨hxL, hxnM⟩ | ⟨hxM, hxnL⟩
  · rcases mem_iUnion.mp hxL with ⟨N, hN⟩
    simp only [mem_iInter] at hN
    set L := max M N
    have hxL' : x ∈ S L := hN L (le_max_right M N)
    have hML : M < L := lt_of_le_of_ne (le_max_left M N) fun hEq ↦ hxnM (hEq ▸ hxL')
    have hex : ∃ r : ℕ, x ∈ S (M + r + 1) := by
      refine ⟨L - M - 1, ?_⟩
      have hEq : M + (L - M - 1) + 1 = L := by omega
      rwa [hEq]
    let r := Nat.find hex
    have hr_spec : x ∈ S (M + r + 1) := Nat.find_spec hex
    have hxr_not : x ∉ S (M + r) := by
      cases hr : r with
      | zero => simpa using hxnM
      | succ r' => exact Nat.find_min hex (show r' < r by omega)
    exact mem_iUnion.mpr ⟨r, Or.inl ⟨hr_spec, hxr_not⟩⟩
  · have hnotM : x ∉ ⋂ (n : ℕ) (_ : M ≤ n), S n := fun hmem ↦ hxnL (mem_iUnion.mpr ⟨M, hmem⟩)
    simp only [mem_iInter, not_forall] at hnotM
    obtain ⟨L, hML, hxnL'⟩ := hnotM
    have hML' : M < L := lt_of_le_of_ne hML fun hEq ↦ hxnL' (hEq ▸ hxM)
    have hex : ∃ r : ℕ, x ∉ S (M + r + 1) := by
      refine ⟨L - M - 1, ?_⟩
      have hEq : M + (L - M - 1) + 1 = L := by omega
      rwa [hEq]
    let r := Nat.find hex
    have hr_spec : x ∉ S (M + r + 1) := Nat.find_spec hex
    have hxr : x ∈ S (M + r) := by
      cases hr : r with
      | zero => simpa using hxM
      | succ r' =>
        by_contra hnot
        exact Nat.find_min hex (show r' < r by omega) hnot
    exact mem_iUnion.mpr ⟨r, Or.inr ⟨hxr, hr_spec⟩⟩

private lemma abs_toReal_sub_le_of_symmDiff_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A C : Set X} {t : ℝ} (ht : 0 ≤ t)
    (hdiff : μ ((A \ C) ∪ (C \ A)) ≤ ENNReal.ofReal t * μ Set.univ) :
    |(μ A).toReal - (μ C).toReal| ≤ t * (μ Set.univ).toReal := by
  have h1 : μ A ≤ μ C + ENNReal.ofReal t * μ Set.univ := calc
    μ A ≤ μ (C ∪ ((A \ C) ∪ (C \ A))) := measure_mono fun x hx ↦ by
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr (Or.inl ⟨hx, hxC⟩)
    _ ≤ μ C + μ ((A \ C) ∪ (C \ A)) := measure_union_le _ _
    _ ≤ μ C + ENNReal.ofReal t * μ Set.univ := add_le_add le_rfl hdiff
  have h2 : μ C ≤ μ A + ENNReal.ofReal t * μ Set.univ := calc
    μ C ≤ μ (A ∪ ((A \ C) ∪ (C \ A))) := measure_mono fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Or.inr ⟨hx, hxA⟩)
    _ ≤ μ A + μ ((A \ C) ∪ (C \ A)) := measure_union_le _ _
    _ ≤ μ A + ENNReal.ofReal t * μ Set.univ := add_le_add le_rfl hdiff
  have htoReal_tail : (ENNReal.ofReal t * μ Set.univ).toReal = t * (μ Set.univ).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
  have h1r : (μ A).toReal ≤ (μ C).toReal + t * (μ Set.univ).toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top μ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)), htoReal_tail] at hle
  have h2r : (μ C).toReal ≤ (μ A).toReal + t * (μ Set.univ).toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩) h2
    rwa [ENNReal.toReal_add (measure_ne_top μ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)), htoReal_tail] at hle
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Alpern's countable multitower theorem**: on a countably separated finite measure space
`(X, μ)`, every aperiodic measure-preserving measurable automorphism `T : X ≃ᵐ X` admits a
measurable mod-`0` partition of `X` into `T`-towers of arbitrary setwise-coprime positive heights
`h : ℕ → ℕ` (`∀ d, (∀ j, d ∣ h j) → d = 1`) with prescribed positive measure shares `a : ℕ → ℝ`
(`∑' j, a j = 1`). -/
theorem exists_countable_alpern_tower {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    (h : ℕ → ℕ) (hh : ∀ j, 1 ≤ h j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ h j) → d = 1)
    (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_sum : ∑' j, a j = 1) :
    ∃ B : ℕ → Set X,
      (∀ j, IsTower T (B j) (h j)) ∧
      Pairwise (Disjoint on fun j ↦ towerSet T (B j) (h j)) ∧
      μ (Set.univ \ ⋃ j, towerSet T (B j) (h j)) = 0 ∧
      (∀ j, (h j : ℝ≥0∞) * μ (B j) = ENNReal.ofReal (a j) * μ Set.univ) := by
  classical
  -- Step 1: Handle the zero-measure case and choose a coprime prefix capturing `> 3/4` mass.
  by_cases hμ0 : μ Set.univ = 0
  · refine ⟨fun _ ↦ ∅, fun j ↦ ⟨hh j, MeasurableSet.empty, fun k₁ _ k₂ _ _ ↦ by simp⟩,
      fun j₁ j₂ _ ↦ by simp only [towerSet_def]; simp, ?_, fun j ↦ by simp [hμ0]⟩
    exact measure_mono_null (subset_univ _) hμ0
  have hμ_pos : 0 < μ Set.univ := pos_iff_ne_zero.mpr hμ0
  obtain ⟨ha_summ, K, hK_pos, hK_sum, hgcd_K⟩ :=
    exists_prefix_sum_gt_and_gcd_eq_one h hh hgcd a ha_pos ha_sum
  have htend_a : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop (𝓝 1) := by
    simpa only [← ha_sum] using ha_summ.hasSum.tendsto_sum_nat
  have hm_pos_all : ∀ n, 1 ≤ K + n := fun n ↦ by omega
  have hsm_low_all : ∀ n, (3 : ℝ) / 4 < ∑ i ∈ Finset.range (K + n), a i := fun n ↦
    lt_of_lt_of_le hK_sum (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_right K n)) fun i _ _ ↦ (ha_pos i).le)
  have hgcd_all : ∀ n, (Finset.range (K + n)).gcd h = 1 := fun n ↦
    Nat.dvd_one.mp (hgcd_K ▸ Finset.gcd_mono (Finset.range_mono (Nat.le_add_right K n)))
  -- Step 2: Construct the initial finite stage and iterate single-step extensions.
  let s₀ : ℝ := ∑ i ∈ Finset.range K, a i
  have hs₀_pos : 0 < s₀ := by linarith
  let b₀ : ℕ → ℝ := fun j ↦ a j / s₀
  have hb₀_pos : ∀ j ∈ Finset.range K, 0 < b₀ j := fun j _ ↦ div_pos (ha_pos j) hs₀_pos
  have hb₀_sum : ∑ j ∈ Finset.range K, b₀ j = 1 := by
    dsimp only [b₀]
    rw [← Finset.sum_div, div_self hs₀_pos.ne']
  obtain ⟨B₀, hB₀_m, hB₀_empty, hB₀_disj, hB₀_cov, hB₀_meas⟩ :=
    exists_finset_alpern_tower hT (Finset.range K) (Finset.nonempty_range_iff.mpr (by omega))
      h (fun j _ ↦ hh j) hgcd_K b₀ hb₀_pos hb₀_sum
  let stage₀ : AlpernStage T μ h a K :=
    { B := B₀
      meas := hB₀_m
      empty_ge := fun j hj ↦ hB₀_empty j (by simpa using hj)
      disj := fun j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ hne ↦
        hB₀_disj j₁ (Finset.mem_range.mpr hj₁) j₂ (Finset.mem_range.mpr hj₂) k₁ hk₁ k₂ hk₂ hne
      cov := hB₀_cov
      meas_eq := fun j hj ↦ hB₀_meas j (Finset.mem_range.mpr hj) }
  let stepEx : ∀ (n : ℕ) (cur : AlpernStage T μ h a (K + n)),
      ∃ next : AlpernStage T μ h a (K + (n + 1)),
        ∀ j < K + n, μ ((next.B j \ cur.B j) ∪ (cur.B j \ next.B j)) ≤
          ENNReal.ofReal (6 * a (K + n)) * μ Set.univ := fun n cur ↦
    exists_next_alpernStage hT h hh a ha_pos ha_sum ha_summ hμ_pos
      (hm_pos_all n) (hsm_low_all n) (hgcd_all n) cur
  let stage : ∀ n : ℕ, AlpernStage T μ h a (K + n) :=
    Nat.rec stage₀ fun n cur ↦ Classical.choose (stepEx n cur)
  have hstage_diff : ∀ (n j : ℕ), j < K + n →
      μ (((stage (n + 1)).B j \ (stage n).B j) ∪ ((stage n).B j \ (stage (n + 1)).B j)) ≤
        ENNReal.ofReal (6 * a (K + n)) * μ Set.univ :=
    fun n j hj ↦ Classical.choose_spec (stepEx n (stage n)) j hj
  -- Step 3: Pass to the `liminf` bases and verify tower disjointness.
  let B : ℕ → Set X := fun j ↦ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), (stage n).B j
  have hB_m : ∀ j, MeasurableSet (B j) := fun j ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (stage n).meas j
  have hB_disj : ∀ j₁ j₂ k₁ k₂, k₁ < h j₁ → k₂ < h j₂ → (j₁ ≠ j₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : X → X)^[k₁] '' B j₁) ((T : X → X)^[k₂] '' B j₂) := by
    intro j₁ j₂ k₁ k₂ hk₁ hk₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    rcases mem_iUnion.mp hx₁ with ⟨N₁, hN₁⟩
    rcases mem_iUnion.mp hx₂ with ⟨N₂, hN₂⟩
    simp only [mem_iInter] at hN₁ hN₂
    set n := max (max N₁ N₂) (max (j₁ + 1) (j₂ + 1))
    have hx₁n : x₁ ∈ (stage n).B j₁ := hN₁ n (le_trans (le_max_left N₁ N₂) (le_max_left _ _))
    have hx₂n : x₂ ∈ (stage n).B j₂ := hN₂ n (le_trans (le_max_right N₁ N₂) (le_max_left _ _))
    have hj₁n : j₁ < K + n := by omega
    have hj₂n : j₂ < K + n := by omega
    exact Set.disjoint_left.mp
      ((stage n).disj j₁ hj₁n j₂ hj₂n k₁ hk₁ k₂ hk₂ hne)
      ⟨x₁, hx₁n, rfl⟩ ⟨x₂, hx₂n, hx_eq⟩
  have hB_tower : ∀ j, IsTower T (B j) (h j) := fun j ↦
    ⟨hh j, hB_m j, fun k₁ hk₁ k₂ hk₂ hne ↦ hB_disj j j k₁ k₂ hk₁ hk₂ (Or.inr hne)⟩
  have hB_tower_disj : Pairwise (Disjoint on fun j ↦ towerSet T (B j) (h j)) := by
    intro j₁ j₂ hne
    simp only [towerSet_def]
    refine Set.disjoint_iUnion₂_left.mpr fun k₁ hk₁ ↦
      Set.disjoint_iUnion₂_right.mpr fun k₂ hk₂ ↦
      hB_disj j₁ j₂ k₁ k₂ (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂) (Or.inl hne)
  -- Step 4: Pass to the limit for base measures via telescoping symmetric differences.
  have hB_meas_eq : ∀ j, (h j : ℝ≥0∞) * μ (B j) = ENNReal.ofReal (a j) * μ Set.univ := by
    intro j
    have hdiff_tail : ∀ M : ℕ, j < K + M →
        μ ((B j \ (stage M).B j) ∪ ((stage M).B j \ B j)) ≤
          ENNReal.ofReal (6 * ∑' r : ℕ, a (K + M + r)) * μ Set.univ := by
      intro M hjM
      have hsub_union := liminf_symmDiff_subset_iUnion_succ (fun n ↦ (stage n).B j) M
      have hsum_6 : Summable (fun r : ℕ ↦ 6 * a (K + M + r)) := by
        simpa only [add_comm (K + M)] using
          ((summable_nat_add_iff (K + M)).mpr ha_summ).mul_left 6
      calc
        μ ((B j \ (stage M).B j) ∪ ((stage M).B j \ B j))
            ≤ μ (⋃ r : ℕ, ((stage (M + r + 1)).B j \ (stage (M + r)).B j) ∪
                           ((stage (M + r)).B j \ (stage (M + r + 1)).B j)) :=
              measure_mono hsub_union
        _ ≤ ∑' r : ℕ, μ (((stage (M + r + 1)).B j \ (stage (M + r)).B j) ∪
                           ((stage (M + r)).B j \ (stage (M + r + 1)).B j)) :=
              measure_iUnion_le _
        _ ≤ ∑' r : ℕ, ENNReal.ofReal (6 * a (K + (M + r))) * μ Set.univ :=
              tsum_le_tsum fun r ↦ hstage_diff (M + r) j (by omega)
        _ = (∑' r : ℕ, ENNReal.ofReal (6 * a (K + M + r))) * μ Set.univ := by
              simp_rw [ENNReal.tsum_mul_right, add_assoc]
        _ = ENNReal.ofReal (∑' r : ℕ, 6 * a (K + M + r)) * μ Set.univ := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun r ↦ mul_nonneg (by norm_num) (ha_pos (K + M + r)).le) hsum_6]
        _ = ENNReal.ofReal (6 * ∑' r : ℕ, a (K + M + r)) * μ Set.univ := by
              rw [tsum_mul_left]
    let tailReal : ℕ → ℝ := fun M ↦ 6 * (1 - ∑ i ∈ Finset.range (K + M), a i) * (μ Set.univ).toReal
    have htail_eq : ∀ M : ℕ, (6 * ∑' r : ℕ, a (K + M + r)) * (μ Set.univ).toReal = tailReal M :=
      fun M ↦ by
        have hsum_split : (∑ i ∈ Finset.range (K + M), a i) + (∑' r : ℕ, a (K + M + r)) = 1 := by
          simpa [add_comm] using (ha_summ.sum_add_tsum_nat_add (K + M)).trans ha_sum
        have hts : (∑' r : ℕ, a (K + M + r)) = 1 - ∑ i ∈ Finset.range (K + M), a i := by
          linarith
        rw [hts]
    have hdiff_real : ∀ M : ℕ, j < K + M →
        |(μ (B j)).toReal - (μ ((stage M).B j)).toReal| ≤ tailReal M := fun M hjM ↦ by
      have hts_nn : 0 ≤ 6 * ∑' r : ℕ, a (K + M + r) :=
        mul_nonneg (by norm_num) (tsum_nonneg fun r ↦ (ha_pos _).le)
      simpa only [htail_eq M] using abs_toReal_sub_le_of_symmDiff_le hts_nn (hdiff_tail M hjM)
    have htend_part : Tendsto (fun M ↦ ∑ i ∈ Finset.range (K + M), a i) atTop (𝓝 1) := by
      simpa only [add_comm K] using (tendsto_add_atTop_iff_nat K).mpr htend_a
    have htend_tail : Tendsto tailReal atTop (𝓝 0) := by
      have hsub : Tendsto (fun M ↦ 1 - ∑ i ∈ Finset.range (K + M), a i) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub htend_part
      have hmul := (tendsto_const_nhds (x := (6 : ℝ)).mul hsub).mul
        (tendsto_const_nhds (x := (μ Set.univ).toReal))
      simpa [tailReal] using hmul
    have htend_stageB : Tendsto (fun M ↦ (μ ((stage M).B j)).toReal) atTop
        (𝓝 ((μ (B j)).toReal)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_tail) ε hε
      refine ⟨max M₁ (j + 1), fun M hM ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hdiff := hdiff_real M (by omega)
      have ht_dist := hM₁ M (le_trans (le_max_left M₁ (j + 1)) hM)
      rw [Real.dist_eq, sub_zero] at ht_dist
      exact lt_of_le_of_lt (hdiff.trans (le_abs_self (tailReal M))) ht_dist
    have htend_lhs : Tendsto (fun M ↦ (h j : ℝ) * (μ ((stage M).B j)).toReal) atTop
        (𝓝 ((h j : ℝ) * (μ (B j)).toReal)) :=
      tendsto_const_nhds.mul htend_stageB
    have htend_rhs : Tendsto (fun M ↦ (h j : ℝ) * (μ ((stage M).B j)).toReal) atTop
        (𝓝 (a j * (μ Set.univ).toReal)) := by
      have hdiv : Tendsto (fun M ↦ (a j / ∑ i ∈ Finset.range (K + M), a i) * (μ Set.univ).toReal)
          atTop (𝓝 ((a j / 1) * (μ Set.univ).toReal)) :=
        (tendsto_const_nhds.div htend_part one_ne_zero).mul tendsto_const_nhds
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨j + 1, fun M hM ↦ ?_⟩
      have hmeq := (stage M).meas_eq j (by omega)
      have hpos_sum : 0 < ∑ i ∈ Finset.range (K + M), a i := by linarith [hsm_low_all M]
      have htoR := congrArg ENNReal.toReal hmeq
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (ha_pos j).le hpos_sum.le)] at htoR
      exact htoR.symm
    have hreal_eq : (h j : ℝ) * (μ (B j)).toReal = a j * (μ Set.univ).toReal :=
      tendsto_nhds_unique htend_lhs htend_rhs
    have hofR := congrArg ENNReal.ofReal hreal_eq
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_mul (ha_pos j).le,
      ENNReal.ofReal_toReal (measure_ne_top μ _)] at hofR
    exact hofR
  -- Step 5: Verify full mod-0 coverage by summing the limiting tower measures.
  have hB_cov : μ (Set.univ \ ⋃ j, towerSet T (B j) (h j)) = 0 := by
    let U : Set X := ⋃ j, towerSet T (B j) (h j)
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun j ↦ (hB_tower j).measurableSet
    have hμU : μ U = μ Set.univ := by
      rw [measure_iUnion hB_tower_disj fun j ↦ (hB_tower j).measurableSet]
      have hterm : ∀ j, μ (towerSet T (B j) (h j)) = ENNReal.ofReal (a j) * μ Set.univ := fun j ↦
        ((hB_tower j).measure_towerSet hT).trans (hB_meas_eq j)
      simp_rw [hterm, ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (ha_pos j).le) ha_summ,
        ha_sum, ENNReal.ofReal_one, one_mul]
    have hsp := measure_sdiff (subset_univ U) hUm.nullMeasurableSet (measure_ne_top μ U)
    rw [hμU, tsub_self] at hsp
    exact hsp
  exact ⟨B, hB_tower, hB_tower_disj, hB_cov, hB_meas_eq⟩

end CountableAlpern

end PaperLib.MeasureTheory
