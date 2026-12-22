/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Zero-Dimensional Metric Eilenberg Inequality, Compact Borel Sections, and Exhaustion

This module establishes three foundational measure-theoretic principles on metric and measurable
spaces together with positive and sharpness witnesses for Hausdorff measures:

1. **Zero-Dimensional Metric Eilenberg Inequality and Finite Fibers**:
   For a Borel subset `B` of a complete Borel metric space `X` with `μH[s] B < ⊤` (`s > 0`) and a
   map `f : X → Y` into a Borel metric space `Y` that is `K`-Lipschitz on `B` and continuous on
   `closure B`, the fiber cardinality function `y ↦ ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞)` is
   `μH[s]`-a.e. measurable and satisfies
   $$\int_Y \mathrm{card}(B \cap f^{-1}(y)) \, d\mathcal{H}^s(y) \le K^s \mathcal{H}^s(B).$$
   Consequently, for any subset `A ⊆ X` (not necessarily Borel) with `μH[s] A < ⊤` on which `f` is
   `K`-Lipschitz and continuous on `closure A`, `μH[s]`-almost every fiber `A ∩ f ⁻¹' {y}` is
   finite.

2. **Elementary Compact Borel Section Theorem**:
   For a continuous map `f : X → Y` on a compact subset `K` of a Borel metric space `X` into a
   Hausdorff space `Y`, there exists a Borel subset `S ⊆ K` such that `f` is injective on `S` and
   `f '' S = f '' K` (together with an induced right-inverse section `g : Y → X` on `f '' K`).

3. **Countable Borel Exhaustion Lemma**:
   For a finite-measure measurable set `V` and a hereditary-positivity Borel predicate `P`, `V`
   decomposes into a `μ`-null measurable set `N` and a pairwise disjoint sequence of measurable sets
   `X_ n` satisfying `P (X_ n)`.

## Main declarations

- `PaperLib.LipschitzOnWith.aemeasurable_encard_inter_preimage`,
  `PaperLib.LipschitzOnWith.lintegral_encard_inter_preimage_le`,
  `PaperLib.LipschitzWith.lintegral_encard_preimage_le`: zero-dimensional metric Eilenberg
  inequality and a.e. measurability of fiber cardinalities.
- `PaperLib.LipschitzOnWith.ae_finite_fiber_hausdorffMeasure_of_continuousOn`,
  `PaperLib.LipschitzOnWith.ae_finite_fiber_hausdorffMeasure_of_isOpen`,
  `PaperLib.LipschitzOnWith.ae_finite_fiber_hausdorffMeasure`,
  `PaperLib.LipschitzWith.ae_finite_fiber_hausdorffMeasure_inter`,
  `PaperLib.LipschitzWith.ae_finite_fiber_hausdorffMeasure`: almost-everywhere finiteness of fibers
  for Lipschitz maps on sets of finite Hausdorff measure.
- `PaperLib.IsCompact.exists_measurableSet_injOn_image_eq`,
  `PaperLib.IsCompact.exists_measurable_section`,
  `PaperLib.IsCompact.exists_measurable_section_of_nonempty`: elementary Borel section extraction on
  compact metric sets.
- `PaperLib.MeasureTheory.exists_countable_pairwiseDisjoint_measurableSet_exhaustion`,
  `PaperLib.MeasureTheory.exists_countable_pairwiseDisjoint_measurableSet_exhaustion_univ`: greedy
  countable Borel exhaustion for finite measures.
- `PaperLib.MeasureTheory.ae_finite_fiber_abs_Icc_neg_one_one`,
  `PaperLib.MeasureTheory.hausdorffMeasure_one_univ_prod_real`,
  `PaperLib.MeasureTheory.not_ae_finite_fiber_fst_prod_real`: positive and sharpness witnesses at
  `s = 1`.

## References

* David Bate, *Qualitative Lipschitz to bi-Lipschitz decomposition*, arXiv:2404.01310 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace PaperLib

/-! ### Zero-Dimensional Metric Eilenberg Inequality and Finite Fibers -/

section Eilenberg

private lemma lipschitzOnWith_closure {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} {A : Set X} (hf : LipschitzOnWith K f A)
    (hcont : ContinuousOn f (closure A)) : LipschitzOnWith K f (closure A) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hnx : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hny : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hfx : Tendsto (fun p : X × X ↦ f p.1) (𝓝[A] x ×ˢ 𝓝[A] y) (𝓝 (f x)) :=
    ((hcont x hx).mono_left (nhdsWithin_mono x subset_closure)).comp tendsto_fst
  have hfy : Tendsto (fun p : X × X ↦ f p.2) (𝓝[A] x ×ˢ 𝓝[A] y) (𝓝 (f y)) :=
    ((hcont y hy).mono_left (nhdsWithin_mono y subset_closure)).comp tendsto_snd
  have hlim1 : Tendsto (fun p : X × X ↦ dist (f p.1) (f p.2))
      (𝓝[A] x ×ˢ 𝓝[A] y) (𝓝 (dist (f x) (f y))) := hfx.dist hfy
  have hlim2 : Tendsto (fun p : X × X ↦ (K : ℝ) * dist p.1 p.2)
      (𝓝[A] x ×ˢ 𝓝[A] y) (𝓝 ((K : ℝ) * dist x y)) :=
    ((continuousWithinAt_id.mono_left (nhdsWithin_mono x subset_closure)).comp tendsto_fst |>.dist
      ((continuousWithinAt_id.mono_left (nhdsWithin_mono y subset_closure)).comp
        tendsto_snd)).const_mul _
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  change ∀ᶠ p : X × X in 𝓝[A] x ×ˢ 𝓝[A] y, dist (f p.1) (f p.2) ≤ (K : ℝ) * dist p.1 p.2
  rw [Filter.eventually_iff_exists_mem]
  exact ⟨A ×ˢ A, prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin,
    fun p hp ↦ hf.dist_le_mul p.1 hp.1 p.2 hp.2⟩

private lemma analyticSet_image_of_subset_closure
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] {B E : Set X} (hBsep : TopologicalSpace.IsSeparable B)
    (hE : MeasurableSet E) (hEB : E ⊆ closure B) {f : X → Y}
    (hcont : ContinuousOn f (closure B)) : AnalyticSet (f '' E) := by
  have : TopologicalSpace.SeparableSpace (closure B) := hBsep.closure.separableSpace
  have : CompleteSpace (closure B) := isClosed_closure.completeSpace_coe
  have hE' : MeasurableSet (Subtype.val ⁻¹' E : Set (closure B)) :=
    hE.preimage measurable_subtypeVal
  have hf' : Continuous (fun x : closure B ↦ f x.val) :=
    continuousOn_iff_continuous_domRestrict.1 hcont
  have him : (fun x : closure B ↦ f x.val) '' (Subtype.val ⁻¹' E) = f '' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨x, _, hxE, hxy⟩ ↦ ⟨x, hxE, hxy⟩,
      fun ⟨x, hxE, hxy⟩ ↦ ⟨x, hEB hxE, hxE, hxy⟩⟩
  rw [← him]
  exact hE'.analyticSet.image_of_continuous hf'

private lemma nullMeasurableSet_image_of_analyticSet_subset
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) {S T : Set Y} (hS : AnalyticSet S) (hST : S ⊆ T) (hTfin : μ T < ⊤) :
    NullMeasurableSet S μ := by
  obtain ⟨M, hTM, hMmeas, hMeq⟩ := exists_measurable_superset μ T
  have hMfin : μ M < ⊤ := hMeq.symm ▸ hTfin
  have : IsFiniteMeasure (μ.restrict M) := isFiniteMeasure_restrict.2 hMfin.ne
  have hS_res : NullMeasurableSet S (μ.restrict M) := hS.nullMeasurableSet (μ.restrict M)
  rw [nullMeasurableSet_restrict hMmeas.nullMeasurableSet,
    inter_eq_left.2 (hST.trans hTM)] at hS_res
  exact hS_res

private lemma eilenberg_partition_properties
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) (c : ℕ → X)
    (hc : ∀ x ∈ B, ∀ ε > 0, ∃ k, dist x (c k) < ε) :
    let E : ℕ → ℕ → Set X := fun m k ↦
      (B ∩ Metric.closedBall (c k) (1 / ((m : ℝ) + 1))) \
        ⋃ j < k, Metric.closedBall (c j) (1 / ((m : ℝ) + 1))
    (∀ m k, MeasurableSet (E m k)) ∧
    (∀ m k, E m k ⊆ B) ∧
    (∀ m, Pairwise (Disjoint on E m)) ∧
    (∀ m, ⋃ k, E m k = B) ∧
    (∀ m k, ∀ x ∈ E m k, ∀ y ∈ E m k, dist x y ≤ 2 / ((m : ℝ) + 1)) := by
  classical
  intro E
  have hmeas : ∀ m k, MeasurableSet (E m k) := fun m k ↦
    (hB.inter Metric.isClosed_closedBall.measurableSet).diff
      (.iUnion fun j ↦ .iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hsub : ∀ m k, E m k ⊆ B := fun _ _ ↦ sdiff_subset.trans inter_subset_left
  have hdisj : ∀ m, Pairwise (Disjoint on E m) := by
    intro m j k hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact Set.disjoint_left.2 fun x hxj hxk ↦ hxk.2 (mem_iUnion₂.2 ⟨j, hjk, hxj.1.2⟩)
    · exact Set.disjoint_left.2 fun x hxj hxk ↦ hxj.2 (mem_iUnion₂.2 ⟨k, hkj, hxk.1.2⟩)
  have hunion : ∀ m, ⋃ k, E m k = B := by
    intro m
    refine Subset.antisymm (iUnion_subset (hsub m)) fun x hxB ↦ ?_
    have hex : ∃ k, x ∈ Metric.closedBall (c k) (1 / ((m : ℝ) + 1)) := by
      obtain ⟨k, hk⟩ := hc x hxB (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
      exact ⟨k, hk.le⟩
    let k := Nat.find hex
    refine mem_iUnion.2 ⟨k, ⟨⟨hxB, Nat.find_spec hex⟩, ?_⟩⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    exact fun j hj ↦ Nat.find_min hex hj
  have hdiam : ∀ m k, ∀ x ∈ E m k, ∀ y ∈ E m k, dist x y ≤ 2 / ((m : ℝ) + 1) := by
    intro m k x hx y hy
    calc dist x y ≤ dist x (c k) + dist y (c k) := dist_triangle_right x y (c k)
      _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_le_add hx.1.2 hy.1.2
      _ = 2 / ((m : ℝ) + 1) := by ring
  exact ⟨hmeas, hsub, hdisj, hunion, hdiam⟩

private lemma eilenberg_liminf_eq_encard
    {X Y : Type*} [MetricSpace X] {B : Set X} (E : ℕ → ℕ → Set X)
    (hE_sub : ∀ m k, E m k ⊆ B) (hE_disj : ∀ m, Pairwise (Disjoint on E m))
    (hE_union : ∀ m, ⋃ k, E m k = B)
    (hE_diam : ∀ m k, ∀ x ∈ E m k, ∀ y ∈ E m k, dist x y ≤ 2 / ((m : ℝ) + 1))
    (f : X → Y) (y : Y) :
    liminf (fun m ↦ ∑' k, (f '' E m k).indicator (1 : Y → ℝ≥0∞) y) atTop =
      ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  classical
  let g : ℕ → ℝ≥0∞ := fun m ↦ ∑' k, (f '' E m k).indicator (1 : Y → ℝ≥0∞) y
  have hg_le : ∀ m, g m ≤ (B ∩ f ⁻¹' {y}).encard := by
    intro m
    dsimp [g]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s' := s.filter fun k ↦ y ∈ f '' E m k
    have hsum : ∑ k ∈ s, (f '' E m k).indicator (1 : Y → ℝ≥0∞) y = (s'.card : ℝ≥0∞) := by
      simp only [Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter]
      simp [s']
    rw [hsum]
    rcases s'.eq_empty_or_nonempty with hs' | ⟨k₀, hk₀⟩
    · simp [hs']
    choose φ hφ using fun k : s' ↦ (Finset.mem_filter.1 k.property).2
    have : Nonempty X := ⟨φ ⟨k₀, hk₀⟩⟩
    let ψ : ℕ → X := fun k ↦ if hk : k ∈ s' then φ ⟨k, hk⟩ else Classical.arbitrary X
    have hψ_mem : ∀ k ∈ s', ψ k ∈ E m k ∧ f (ψ k) = y := fun k hk ↦ by
      simpa [ψ, hk] using hφ ⟨k, hk⟩
    have hψ_inj : Set.InjOn ψ (s' : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have hdisj : Disjoint (E m k₁) (E m k₂) := hE_disj m hne
      exact Set.disjoint_left.1 hdisj (hψ_mem k₁ hk₁).1 (heq ▸ (hψ_mem k₂ hk₂).1)
    have him_sub : ψ '' (s' : Set ℕ) ⊆ B ∩ f ⁻¹' {y} := by
      rintro x ⟨k, hk, rfl⟩
      exact ⟨hE_sub m k (hψ_mem k hk).1, (hψ_mem k hk).2⟩
    have hcard : (s'.card : ℝ≥0∞) = ((ψ '' (s' : Set ℕ)).encard : ℝ≥0∞) := by
      have hcard_enat : (s' : Set ℕ).encard = (ψ '' (s' : Set ℕ)).encard :=
        hψ_inj.encard_image.symm
      rw [Set.encard_coe_eq_coe_finsetCard] at hcard_enat
      exact_mod_cast hcard_enat
    rw [hcard]
    exact ENat.toENNReal_mono (encard_mono him_sub)
  have hfin_le : ∀ F : Finset X, (F : Set X) ⊆ B ∩ f ⁻¹' {y} →
      (F.card : ℝ≥0∞) ≤ liminf g atTop := by
    intro F hFB
    have hex_m0 : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ →
        2 / ((m : ℝ) + 1) < dist x₁ x₂ := by
      let off := (F ×ˢ F).filter fun p : X × X ↦ p.1 ≠ p.2
      rcases off.eq_empty_or_nonempty with hoff | hoff
      · refine ⟨0, fun _ _ x₁ hx₁ x₂ hx₂ hne ↦ False.elim ?_⟩
        have hmem : (x₁, x₂) ∈ off :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx₁, hx₂⟩, hne⟩
        rw [hoff] at hmem
        exact Finset.notMem_empty _ hmem
      · let δ : ℝ := off.inf' hoff fun p : X × X ↦ dist p.1 p.2
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hoff).2 fun p hp ↦
          dist_pos.2 (Finset.mem_filter.1 hp).2
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / δ)
        refine ⟨m₀, fun m hm x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
        have hmem : (x₁, x₂) ∈ off :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx₁, hx₂⟩, hne⟩
        have hle : δ ≤ dist x₁ x₂ := Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) hmem
        have hm1 : 2 / δ < (m : ℝ) + 1 :=
          hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
        have hmpos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
        have hlt : 2 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ hmpos]
          rw [div_lt_iff₀ hδ_pos, mul_comm] at hm1
          exact hm1
        exact hlt.trans_le hle
    obtain ⟨m₀, hm₀⟩ := hex_m0
    refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨m₀, fun m hm ↦ ?_⟩)
    have hEx : ∀ x : F, ∃ k, x.val ∈ E m k := fun x ↦ by
      have hxB : x.val ∈ B := (hFB x.property).1
      rw [← hE_union m] at hxB
      exact mem_iUnion.1 hxB
    choose κ hκ using hEx
    let κ' : X → ℕ := fun x ↦ if hx : x ∈ F then κ ⟨x, hx⟩ else 0
    have hκ'_mem : ∀ x ∈ F, x ∈ E m (κ' x) := fun x hx ↦ by simpa [κ', hx] using hκ ⟨x, hx⟩
    have hκ'_inj : Set.InjOn κ' (F : Set X) := by
      intro x₁ hx₁ x₂ hx₂ heq
      by_contra hne
      have hlt := hm₀ m hm x₁ hx₁ x₂ hx₂ hne
      have hle := hE_diam m (κ' x₁) x₁ (hκ'_mem x₁ hx₁) x₂ (heq ▸ hκ'_mem x₂ hx₂)
      linarith
    calc (F.card : ℝ≥0∞)
        = ((F.image κ').card : ℝ≥0∞) := by rw [Finset.card_image_of_injOn hκ'_inj]
      _ = ∑ _ ∈ F.image κ', (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ F.image κ', (f '' E m k).indicator (1 : Y → ℝ≥0∞) y := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.1 hk
          have hy_im : y ∈ f '' E m (κ' x) := ⟨x, hκ'_mem x hxF, (hFB hxF).2⟩
          simp [hy_im]
      _ ≤ g m := sum_le_tsum _
  refine le_antisymm (liminf_le_of_frequently_le' (Eventually.of_forall hg_le).frequently) ?_
  rcases (B ∩ f ⁻¹' {y}).finite_or_infinite with hfin | hinf
  · simpa [hfin.encard_eq_coe_toFinset_card] using hfin_le hfin.toFinset (by simp)
  · have htop : liminf g atTop = ⊤ := top_unique <|
        le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n ↦ by
      obtain ⟨F, hFB, rfl⟩ := hinf.exists_subset_card_eq n
      exact hfin_le F hFB
    rw [htop]
    exact le_top

private lemma eilenberg_aemeasurable_and_lintegral_le
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {B : Set X} (hf : LipschitzOnWith K f B)
    (hcont : ContinuousOn f (closure B)) (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (hBfin : μH[s] B < ⊤) :
    AEMeasurable (fun y ↦ ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) (μH[s] : Measure Y) ∧
      ∫⁻ y, (B ∩ f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≤ (K : ℝ≥0∞) ^ s * μH[s] B := by
  rcases eq_empty_or_nonempty B with rfl | hBne
  · simp [aemeasurable_const]
  have hBsep : TopologicalSpace.IsSeparable B := isSeparable_of_hausdorffMeasure_ne_top hBfin.ne
  have : TopologicalSpace.SeparableSpace (closure B) := hBsep.closure.separableSpace
  have : Nonempty (closure B) := hBne.closure.to_subtype
  obtain ⟨c0, hc0⟩ := TopologicalSpace.exists_dense_seq (closure B)
  let c : ℕ → X := fun k ↦ (c0 k).val
  have hc : ∀ x ∈ B, ∀ ε > 0, ∃ k, dist x (c k) < ε := fun x hxB ε hε ↦ by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hc0 ⟨x, subset_closure hxB⟩ ε hε
    exact ⟨k, hk⟩
  let E : ℕ → ℕ → Set X := fun m k ↦
    (B ∩ Metric.closedBall (c k) (1 / ((m : ℝ) + 1))) \
      ⋃ j < k, Metric.closedBall (c j) (1 / ((m : ℝ) + 1))
  obtain ⟨hE_meas, hE_sub, hE_disj, hE_union, hE_diam⟩ :=
    eilenberg_partition_properties hB c hc
  have hfB_fin : μH[s] (f '' B) < ⊤ := by
    have hKtop : (K : ℝ≥0∞) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top
    exact (hf.hausdorffMeasure_image_le hs.le).trans_lt (ENNReal.mul_lt_top hKtop.lt_top hBfin)
  have hfE_null : ∀ m k, NullMeasurableSet (f '' E m k) (μH[s] : Measure Y) := fun m k ↦
    nullMeasurableSet_image_of_analyticSet_subset (μH[s] : Measure Y)
      (analyticSet_image_of_subset_closure hBsep (hE_meas m k)
        ((hE_sub m k).trans subset_closure) hcont)
      (image_mono (hE_sub m k)) hfB_fin
  let g : ℕ → Y → ℝ≥0∞ := fun m y ↦ ∑' k, (f '' E m k).indicator (1 : Y → ℝ≥0∞) y
  have hg_meas : ∀ m, AEMeasurable (g m) (μH[s] : Measure Y) := fun m ↦
    AEMeasurable.tsum fun k ↦ aemeasurable_const.indicator₀ (hfE_null m k)
  have hlim : ∀ y, liminf (fun m ↦ g m y) atTop = ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞) :=
    eilenberg_liminf_eq_encard E hE_sub hE_disj hE_union hE_diam f
  have hae : AEMeasurable (fun y ↦ ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) (μH[s] : Measure Y) := by
    simpa only [← hlim] using AEMeasurable.liminf hg_meas
  have hg_int : ∀ m, ∫⁻ y, g m y ∂(μH[s] : Measure Y) ≤ (K : ℝ≥0∞) ^ s * μH[s] B := by
    intro m
    calc ∫⁻ y, g m y ∂(μH[s] : Measure Y)
        = ∑' k, ∫⁻ y, (f '' E m k).indicator (1 : Y → ℝ≥0∞) y ∂(μH[s] : Measure Y) :=
          lintegral_tsum fun k ↦ aemeasurable_const.indicator₀ (hfE_null m k)
      _ = ∑' k, μH[s] (f '' E m k) := by
          refine tsum_congr fun k ↦ ?_
          rw [lintegral_indicator₀ (hfE_null m k)]
          simp
      _ ≤ ∑' k, (K : ℝ≥0∞) ^ s * μH[s] (E m k) :=
          tsum_le_tsum fun k ↦ (hf.mono (hE_sub m k)).hausdorffMeasure_image_le hs.le
      _ = (K : ℝ≥0∞) ^ s * ∑' k, μH[s] (E m k) := ENNReal.tsum_mul_left
      _ = (K : ℝ≥0∞) ^ s * μH[s] (⋃ k, E m k) := by
          rw [measure_iUnion (hE_disj m) (hE_meas m)]
      _ = (K : ℝ≥0∞) ^ s * μH[s] B := by rw [hE_union m]
  refine ⟨hae, ?_⟩
  calc ∫⁻ y, (B ∩ f ⁻¹' {y}).encard ∂(μH[s] : Measure Y)
      = ∫⁻ y, liminf (fun m ↦ g m y) atTop ∂(μH[s] : Measure Y) :=
        lintegral_congr fun y ↦ (hlim y).symm
    _ ≤ liminf (fun m ↦ ∫⁻ y, g m y ∂(μH[s] : Measure Y)) atTop := lintegral_liminf_le' hg_meas
    _ ≤ (K : ℝ≥0∞) ^ s * μH[s] B :=
        liminf_le_of_frequently_le' (Eventually.of_forall hg_int).frequently

/-- For a Borel subset `B` of a complete Borel metric space `X` with finite `s`-dimensional
Hausdorff measure (`s > 0`) and a map `f : X → Y` that is `K`-Lipschitz on `B` and continuous on
`closure B`, the fiber cardinality function `y ↦ ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞)` is
`μH[s]`-almost everywhere measurable on `Y`. -/
theorem LipschitzOnWith.aemeasurable_encard_inter_preimage
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {B : Set X} (hf : LipschitzOnWith K f B)
    (hcont : ContinuousOn f (closure B)) (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (hBfin : μH[s] B < ⊤) :
    AEMeasurable (fun y ↦ ((B ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) (μH[s] : Measure Y) :=
  (eilenberg_aemeasurable_and_lintegral_le hf hcont hB hs hBfin).1

/-- **Zero-Dimensional Metric Eilenberg Inequality.** For a Borel subset `B` of a complete Borel
metric space `X` with `μH[s] B < ⊤` (`s > 0`) and a map `f : X → Y` into a Borel metric space `Y`
that is `K`-Lipschitz on `B` and continuous on `closure B`,
`∫⁻ y, (B ∩ f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≤ (K : ℝ≥0∞) ^ s * μH[s] B`. -/
theorem LipschitzOnWith.lintegral_encard_inter_preimage_le
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {B : Set X} (hf : LipschitzOnWith K f B)
    (hcont : ContinuousOn f (closure B)) (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (hBfin : μH[s] B < ⊤) :
    ∫⁻ y, (B ∩ f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≤ (K : ℝ≥0∞) ^ s * μH[s] B :=
  (eilenberg_aemeasurable_and_lintegral_le hf hcont hB hs hBfin).2

/-- **Global Zero-Dimensional Metric Eilenberg Inequality.** For a globally `K`-Lipschitz map
`f : X → Y` from a complete Borel metric space `X` with `μH[s] Set.univ < ⊤` (`s > 0`) into a
Borel metric space `Y`,
`∫⁻ y, (f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≤ (K : ℝ≥0∞) ^ s * μH[s] Set.univ`. -/
theorem LipschitzWith.lintegral_encard_preimage_le
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    {s : ℝ} (hs : 0 < s) (hX : μH[s] (Set.univ : Set X) < ⊤) :
    ∫⁻ y, (f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≤
      (K : ℝ≥0∞) ^ s * μH[s] (Set.univ : Set X) := by
  simpa using PaperLib.LipschitzOnWith.lintegral_encard_inter_preimage_le
    hf.lipschitzOnWith hf.continuous.continuousOn MeasurableSet.univ hs hX

private lemma ae_finite_fiber_hausdorffMeasure_of_measurable_superset
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {A B : Set X} (hf : LipschitzOnWith K f A)
    (hcont : ContinuousOn f (closure A)) (hAB : A ⊆ B) (hB : MeasurableSet B)
    (hBc : B ⊆ closure A) {s : ℝ} (hs : 0 < s) (hBfin : μH[s] B < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (A ∩ f ⁻¹' {y}).Finite := by
  have hfB : LipschitzOnWith K f B := (lipschitzOnWith_closure hf hcont).mono hBc
  have hcontB : ContinuousOn f (closure B) :=
    hcont.mono (closure_minimal hBc isClosed_closure)
  obtain ⟨hae, hint⟩ := eilenberg_aemeasurable_and_lintegral_le hfB hcontB hB hs hBfin
  have hKtop : (K : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top
  have hint_top : ∫⁻ y, (B ∩ f ⁻¹' {y}).encard ∂(μH[s] : Measure Y) ≠ ∞ :=
    (hint.trans_lt (ENNReal.mul_lt_top hKtop.lt_top hBfin)).ne
  filter_upwards [ae_lt_top' hae hint_top] with y hy
  have hy' : (B ∩ f ⁻¹' {y}).encard < ⊤ := by simpa using hy
  exact (Set.encard_lt_top_iff.1 hy').subset (inter_subset_inter_left _ hAB)

/-- **Almost Everywhere Finite Fibers (Closure-Continuous Version).** For any subset `A` of a
complete Borel metric space `X` with `μH[s] A < ⊤` (`s > 0`) and any map `f : X → Y` into a Borel
metric space `Y` that is `K`-Lipschitz on `A` and continuous on `closure A`, the fiber
`A ∩ f ⁻¹' {y}` is finite for `μH[s]`-almost every `y ∈ Y`. -/
theorem LipschitzOnWith.ae_finite_fiber_hausdorffMeasure_of_continuousOn
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {A : Set X} (hf : LipschitzOnWith K f A)
    (hcont : ContinuousOn f (closure A)) {s : ℝ} (hs : 0 < s) (hAfin : μH[s] A < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (A ∩ f ⁻¹' {y}).Finite := by
  obtain ⟨B0, hAB0, hB0m, hB0eq⟩ := exists_measurable_superset (μH[s] : Measure X) A
  have hBfin : μH[s] (B0 ∩ closure A) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (hB0eq.symm ▸ hAfin)
  exact ae_finite_fiber_hausdorffMeasure_of_measurable_superset hf hcont
    (subset_inter hAB0 subset_closure) (hB0m.inter isClosed_closure.measurableSet)
    inter_subset_right hs hBfin

/-- **Almost Everywhere Finite Fibers (Open-Neighborhood Version).** For any subset `A` of a
complete Borel metric space `X` with `μH[s] A < ⊤` (`s > 0`), an open neighborhood `U` of
`closure A`, and a map `f : X → Y` into a Borel metric space `Y` that is `K`-Lipschitz on `A` and
continuous on `U`, the fiber `A ∩ f ⁻¹' {y}` is finite for `μH[s]`-almost every `y ∈ Y`. -/
theorem LipschitzOnWith.ae_finite_fiber_hausdorffMeasure_of_isOpen
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {A U : Set X} (hf : LipschitzOnWith K f A)
    (hU : IsOpen U) (hAU : closure A ⊆ U) (hcont : ContinuousOn f U)
    {s : ℝ} (hs : 0 < s) (hAfin : μH[s] A < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (A ∩ f ⁻¹' {y}).Finite := by
  obtain ⟨B0, hAB0, hB0m, hB0eq⟩ := exists_measurable_superset (μH[s] : Measure X) A
  have hBfin : μH[s] (B0 ∩ closure A ∩ U) < ⊤ :=
    (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt (hB0eq.symm ▸ hAfin)
  exact ae_finite_fiber_hausdorffMeasure_of_measurable_superset hf (hcont.mono hAU)
    (subset_inter (subset_inter hAB0 subset_closure) (subset_closure.trans hAU))
    ((hB0m.inter isClosed_closure.measurableSet).inter hU.measurableSet)
    (inter_subset_left.trans inter_subset_right) hs hBfin

/-- **Almost Everywhere Finite Fibers on Metric Spaces.** For any subset `A` of a complete Borel
metric space `X` with `μH[s] A < ⊤` (`s > 0`) and any continuous map `f : X → Y` into a Borel
metric space `Y` that is `K`-Lipschitz on `A`, the fiber `A ∩ f ⁻¹' {y}` is finite for
`μH[s]`-almost every `y ∈ Y`. -/
theorem LipschitzOnWith.ae_finite_fiber_hausdorffMeasure
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {A : Set X} (hf : LipschitzOnWith K f A)
    (hcont : Continuous f) {s : ℝ} (hs : 0 < s) (hAfin : μH[s] A < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (A ∩ f ⁻¹' {y}).Finite :=
  PaperLib.LipschitzOnWith.ae_finite_fiber_hausdorffMeasure_of_continuousOn
    hf hcont.continuousOn hs hAfin

/-- **Almost Everywhere Finite Fibers for Globally Lipschitz Maps on Subsets.** For any subset `A`
of a complete Borel metric space `X` with `μH[s] A < ⊤` (`s > 0`) and any `K`-Lipschitz map
`f : X → Y` into a Borel metric space `Y`, the fiber `A ∩ f ⁻¹' {y}` is finite for
`μH[s]`-almost every `y ∈ Y`. -/
theorem LipschitzWith.ae_finite_fiber_hausdorffMeasure_inter
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (A : Set X)
    {s : ℝ} (hs : 0 < s) (hAfin : μH[s] A < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (A ∩ f ⁻¹' {y}).Finite :=
  PaperLib.LipschitzOnWith.ae_finite_fiber_hausdorffMeasure
    hf.lipschitzOnWith hf.continuous hs hAfin

/-- **Global Almost Everywhere Finite Fibers.** For any `K`-Lipschitz map `f : X → Y` from a
complete Borel metric space `X` with `μH[s] Set.univ < ⊤` (`s > 0`) into a Borel metric space `Y`,
the fiber `f ⁻¹' {y}` is finite for `μH[s]`-almost every `y ∈ Y`. -/
theorem LipschitzWith.ae_finite_fiber_hausdorffMeasure
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    {s : ℝ} (hs : 0 < s) (hX : μH[s] (Set.univ : Set X) < ⊤) :
    ∀ᵐ y ∂(μH[s] : Measure Y), (f ⁻¹' {y}).Finite := by
  simpa using PaperLib.LipschitzWith.ae_finite_fiber_hausdorffMeasure_inter hf Set.univ hs hX

end Eilenberg

/-! ### Elementary Compact Borel Section Theorem -/

section CompactSection

private lemma dense_seq_separates_points {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ q : ℕ → X, (∀ n, q n ∈ K) ∧
      ∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ≠ x₂ → ∃ n, dist x₁ (q n) ≠ dist x₂ (q n) := by
  have : TopologicalSpace.SeparableSpace K := hK.isSeparable.separableSpace
  have : Nonempty K := hKne.to_subtype
  obtain ⟨q0, hq0⟩ := TopologicalSpace.exists_dense_seq K
  refine ⟨fun n ↦ (q0 n).val, fun n ↦ (q0 n).property, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hq0 ⟨x₁, hx₁⟩ (dist x₁ x₂ / 2)
    (half_pos (dist_pos.2 hne))
  refine ⟨n, fun heq ↦ ?_⟩
  have h1 : dist x₁ (q0 n).val < dist x₁ x₂ / 2 := by
    simpa [dist_comm, Subtype.dist_eq] using hn
  have h2 : dist (q0 n).val x₂ < dist x₁ x₂ / 2 := by simpa [dist_comm, heq] using h1
  have htri : dist x₁ x₂ ≤ dist x₁ (q0 n).val + dist (q0 n).val x₂ := dist_triangle x₁ (q0 n).val x₂
  linarith

/-- **Elementary Compact Borel Section Theorem.** Given a compact subset `K` of a Borel metric
space `X`, a Hausdorff space `Y`, and a map `f : X → Y` continuous on `K`, there exists a Borel
subset `S ⊆ K` such that `f` is injective on `S` and `f '' S = f '' K`. -/
theorem IsCompact.exists_measurableSet_injOn_image_eq
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ K ∧ S.InjOn f ∧ f '' S = f '' K := by
  classical
  rcases eq_empty_or_nonempty K with rfl | hKne
  · exact ⟨∅, MeasurableSet.empty, Subset.rfl, injOn_empty f, rfl⟩
  obtain ⟨q, _, hq_sep⟩ := dense_seq_separates_points hK hKne
  let S : Set X := {x ∈ K | ¬ ∃ n : ℕ, ∃ z ∈ K,
    f z = f x ∧ (∀ k < n, dist z (q k) = dist x (q k)) ∧ dist z (q n) < dist x (q n)}
  have hSK : S ⊆ K := sep_subset _ _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let fK : K → Y := K.domRestrict f
  have hfK : Continuous fK := continuousOn_iff_continuous_domRestrict.1 hf
  let E : ℕ → ℚ → Set (K × K) := fun n r ↦
    {p : K × K | fK p.2 = fK p.1 ∧
      (∀ k < n, dist p.2.val (q k) = dist p.1.val (q k)) ∧ dist p.2.val (q n) ≤ (r : ℝ)}
  have hE_closed : ∀ n r, IsClosed (E n r) := by
    intro n r
    have h1 : IsClosed {p : K × K | fK p.2 = fK p.1} :=
      isClosed_eq (hfK.comp continuous_snd) (hfK.comp continuous_fst)
    have h2 : IsClosed (⋂ k : Fin n, {p : K × K | dist p.2.val (q k) = dist p.1.val (q k)}) :=
      isClosed_iInter fun k ↦ isClosed_eq
        ((continuous_subtypeVal.comp continuous_snd).dist continuous_const)
        ((continuous_subtypeVal.comp continuous_fst).dist continuous_const)
    have h3 : IsClosed {p : K × K | dist p.2.val (q n) ≤ (r : ℝ)} :=
      isClosed_le ((continuous_subtypeVal.comp continuous_snd).dist continuous_const)
        continuous_const
    convert (h1.inter h2).inter h3
    ext p
    simp [E, Fin.forall_iff, and_assoc]
  let proj : K × K → X := fun p ↦ p.1.val
  have hproj_cont : Continuous proj := continuous_subtypeVal.comp continuous_fst
  have hKS_eq : K \ S = ⋃ (n : ℕ) (r : ℚ),
      (proj '' E n r) ∩ {x : X | (r : ℝ) < dist x (q n)} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, Prod.exists,
      Subtype.exists, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxK, hxS⟩
      have hex : ∃ n : ℕ, ∃ z ∈ K,
          f z = f x ∧ (∀ k < n, dist z (q k) = dist x (q k)) ∧ dist z (q n) < dist x (q n) := by
        by_contra hnot
        exact hxS ⟨hxK, hnot⟩
      obtain ⟨n, z, hzK, hfz, hdk, hdn⟩ := hex
      obtain ⟨r, hzr, hrx⟩ := exists_rat_btwn hdn
      exact ⟨n, r, ⟨x, hxK, z, hzK, ⟨hfz, hdk, hzr.le⟩, rfl⟩, hrx⟩
    · rintro ⟨n, r, ⟨x', hx', z, hzK, ⟨hfz, hdk, hzr⟩, rfl⟩, hrx⟩
      exact ⟨hx', fun hxS ↦ hxS.2 ⟨n, z, hzK, hfz, hdk, hzr.trans_lt hrx⟩⟩
  have hKS_meas : MeasurableSet (K \ S) := by
    rw [hKS_eq]
    refine .iUnion fun n ↦ .iUnion fun r ↦ ?_
    have hcl : IsClosed (proj '' E n r) := (hE_closed n r).isCompact.image hproj_cont |>.isClosed
    have hop : IsOpen {x : X | (r : ℝ) < dist x (q n)} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    exact (hcl.measurableSet).inter hop.measurableSet
  have hS_meas : MeasurableSet S := by
    rw [← Set.sdiff_sdiff_cancel_left hSK]
    exact hK.isClosed.measurableSet.diff hKS_meas
  have hS_inj : S.InjOn f := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    by_contra hne
    obtain ⟨m, hm⟩ := hq_sep x₁ hx₁.1 x₂ hx₂.1 hne
    let n := Nat.find (⟨m, hm⟩ : ∃ k, dist x₁ (q k) ≠ dist x₂ (q k))
    have hdk : ∀ k < n, dist x₁ (q k) = dist x₂ (q k) := fun k hk ↦
      not_ne_iff.1 (Nat.find_min (⟨m, hm⟩ : ∃ k, dist x₁ (q k) ≠ dist x₂ (q k)) hk)
    have hdn : dist x₁ (q n) ≠ dist x₂ (q n) :=
      Nat.find_spec (⟨m, hm⟩ : ∃ k, dist x₁ (q k) ≠ dist x₂ (q k))
    rcases lt_or_gt_of_ne hdn with hlt | hgt
    · exact hx₂.2 ⟨n, x₁, hx₁.1, hfeq, hdk, hlt⟩
    · exact hx₁.2 ⟨n, x₂, hx₂.1, hfeq.symm, fun k hk ↦ (hdk k hk).symm, hgt⟩
  have hS_im : f '' S = f '' K := by
    refine Subset.antisymm (image_mono hSK) ?_
    rintro y ⟨x₀, hx₀K, rfl⟩
    let C : ℕ → Set K := Nat.rec {z : K | fK z = fK ⟨x₀, hx₀K⟩}
      fun n Cn ↦ {z ∈ Cn | ∀ w ∈ Cn, dist z.val (q n) ≤ dist w.val (q n)}
    have hC_succ : ∀ n, C (n + 1) = {z ∈ C n | ∀ w ∈ C n, dist z.val (q n) ≤ dist w.val (q n)} :=
      fun _ ↦ rfl
    have hC_sub : ∀ n, C (n + 1) ⊆ C n := fun _ ↦ sep_subset _ _
    have hC_props : ∀ n, IsClosed (C n) ∧ (C n).Nonempty := by
      intro n
      induction n with
      | zero =>
        refine ⟨isClosed_eq hfK continuous_const, ⟨⟨x₀, hx₀K⟩, rfl⟩⟩
      | succ n ih =>
        obtain ⟨hCn_cl, hCn_ne⟩ := ih
        have hCn_comp : IsCompact (C n) := hCn_cl.isCompact
        obtain ⟨z, hzCn, hzmin⟩ := hCn_comp.exists_isMinOn hCn_ne
          (continuous_subtypeVal.dist continuous_const).continuousOn
        refine ⟨?_, ⟨z, hzCn, fun w hw ↦ hzmin hw⟩⟩
        have heq : C (n + 1) = C n ∩ ⋂ w ∈ C n, {u : K | dist u.val (q n) ≤ dist w.val (q n)} := by
          ext u
          simp [hC_succ]
        rw [heq]
        exact hCn_cl.inter (isClosed_biInter fun w _ ↦
          isClosed_le (continuous_subtypeVal.dist continuous_const) continuous_const)
    obtain ⟨x, hxC⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hC_sub (fun n ↦ (hC_props n).2) (hC_props 0).1.isCompact (fun n ↦ (hC_props n).1)
    rw [mem_iInter] at hxC
    have hfx : f x.val = f x₀ := hxC 0
    refine ⟨x.val, ⟨x.property, ?_⟩, hfx⟩
    rintro ⟨n, z, hzK, hfz, hdk, hdn⟩
    have hzCn : ∀ k ≤ n, (⟨z, hzK⟩ : K) ∈ C k := by
      intro k hk
      induction k with
      | zero => exact hfz.trans hfx
      | succ k ih =>
        have hkn : k < n := hk
        refine ⟨ih hkn.le, fun w hw ↦ ?_⟩
        rw [hdk k hkn]
        exact (hxC (k + 1)).2 w hw
    have hle : dist x.val (q n) ≤ dist z (q n) := (hxC (n + 1)).2 ⟨z, hzK⟩ (hzCn n le_rfl)
    linarith
  exact ⟨S, hS_meas, hSK, hS_inj, hS_im⟩

/-- **Elementary Compact Borel Section Theorem with Right Inverse.** Given a compact subset `K` of
a nonempty Borel metric space `X`, a Hausdorff space `Y`, and a map `f : X → Y` continuous on `K`,
there exist a Borel subset `S ⊆ K` and a section `g : Y → X` such that `f` is injective on `S`,
`f '' S = f '' K`, `g y ∈ S` and `f (g y) = y` for every `y ∈ f '' K`, and `g '' (f '' K) = S`. -/
theorem IsCompact.exists_measurable_section
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) :
    ∃ (S : Set X) (g : Y → X),
      MeasurableSet S ∧ S ⊆ K ∧ S.InjOn f ∧ f '' S = f '' K ∧
        (∀ y ∈ f '' K, g y ∈ S ∧ f (g y) = y) ∧ g '' (f '' K) = S := by
  obtain ⟨S, hSm, hSK, hSinj, hSim⟩ := PaperLib.IsCompact.exists_measurableSet_injOn_image_eq hK hf
  refine ⟨S, Function.invFunOn f S, hSm, hSK, hSinj, hSim, fun y hy ↦ ?_, ?_⟩
  · rw [← hSim] at hy
    exact Function.invFunOn_pos hy
  · rw [← hSim]
    exact hSinj.invFunOn_image Subset.rfl

/-- **Elementary Compact Borel Section Theorem on Nonempty Compact Sets.** Version of
`PaperLib.IsCompact.exists_measurable_section` assuming `K.Nonempty` instead of `[Nonempty X]`. -/
theorem IsCompact.exists_measurable_section_of_nonempty
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {f : X → Y}
    (hf : ContinuousOn f K) :
    ∃ (S : Set X) (g : Y → X),
      MeasurableSet S ∧ S ⊆ K ∧ S.InjOn f ∧ f '' S = f '' K ∧
        (∀ y ∈ f '' K, g y ∈ S ∧ f (g y) = y) ∧ g '' (f '' K) = S := by
  have : Nonempty X := ⟨hKne.some⟩
  exact PaperLib.IsCompact.exists_measurable_section hK hf

end CompactSection

/-! ### Countable Borel Exhaustion for Finite Measures -/

namespace MeasureTheory

/-- **Countable Borel Exhaustion Lemma.** Let `μ` be a measure on `X`, let `V` be a measurable set
with `μ V < ⊤`, and let `P` be a predicate on subsets of `X` such that `P ∅`, every set satisfying
`P` is measurable, and every measurable subset `B ⊆ V` of positive `μ`-measure contains a subset
`W ⊆ B` with `P W` and `0 < μ W`. Then there exist a `μ`-null measurable set `N ⊆ V` and a
pairwise disjoint sequence `X_ : ℕ → Set X` of measurable subsets of `V` disjoint from `N` such that
`V = N ∪ ⋃ n, X_ n` and `P (X_ n)` for all `n`. -/
theorem exists_countable_pairwiseDisjoint_measurableSet_exhaustion
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {V : Set X}
    (hV : MeasurableSet V) (hVfin : μ V < ⊤) (P : Set X → Prop)
    (hP_empty : P ∅) (hP_meas : ∀ W, P W → MeasurableSet W)
    (hP_step : ∀ B : Set X, MeasurableSet B → B ⊆ V → 0 < μ B →
      ∃ W ⊆ B, P W ∧ 0 < μ W) :
    ∃ (N : Set X) (X_ : ℕ → Set X),
      MeasurableSet N ∧ (∀ n, MeasurableSet (X_ n)) ∧ N ⊆ V ∧ (∀ n, X_ n ⊆ V) ∧
        (∀ n, Disjoint N (X_ n)) ∧ Pairwise (Disjoint on X_) ∧
        V = N ∪ ⋃ n, X_ n ∧ μ N = 0 ∧ ∀ n, P (X_ n) := by
  classical
  let M : Set X → ℝ≥0∞ := fun B ↦ ⨆ (W : Set X) (_ : W ⊆ B) (_ : P W), μ W
  have hM_le_V : ∀ {B : Set X}, B ⊆ V → M B ≤ μ V := fun hBV ↦
    iSup₂_le fun W hWB ↦ iSup_le fun _ ↦ measure_mono (hWB.trans hBV)
  have hstep_choose : ∀ B : Set X, B ⊆ V → ∃ W, W ⊆ B ∧ P W ∧ M B ≤ 2 * μ W := by
    intro B hBV
    rcases eq_or_ne (M B) 0 with hM0 | hMpos
    · exact ⟨∅, empty_subset B, hP_empty, by simp [hM0]⟩
    · have hMtop : M B ≠ ⊤ := ((hM_le_V hBV).trans_lt hVfin).ne
      have hhalf : M B / 2 < M B := ENNReal.half_lt_self hMpos hMtop
      obtain ⟨W, hlt⟩ := lt_iSup_iff.1 hhalf
      obtain ⟨hWB, hlt⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hPW, hlt⟩ := lt_iSup_iff.1 hlt
      refine ⟨W, hWB, hPW, ?_⟩
      rw [mul_comm]
      exact (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).1 hlt.le
  obtain ⟨nextSet, hnext⟩ :
      ∃ nextSet : Set X → Set X, ∀ B, B ⊆ V →
        nextSet B ⊆ B ∧ P (nextSet B) ∧ M B ≤ 2 * μ (nextSet B) :=
    ⟨fun B ↦ if h : B ⊆ V then Classical.choose (hstep_choose B h) else ∅,
      fun B h ↦ by simpa [h] using Classical.choose_spec (hstep_choose B h)⟩
  obtain ⟨rem, hrem0, hrem_succ⟩ :
      ∃ rem : ℕ → Set X, rem 0 = V ∧ ∀ n, rem (n + 1) = rem n \ nextSet (rem n) :=
    ⟨Nat.rec V fun _ Bn ↦ Bn \ nextSet Bn, rfl, fun _ ↦ rfl⟩
  let X_ : ℕ → Set X := fun n ↦ nextSet (rem n)
  have hrem_sub_V : ∀ n, rem n ⊆ V := by
    intro n
    induction n with
    | zero => rw [hrem0]
    | succ n ih =>
      rw [hrem_succ n]
      exact sdiff_subset.trans ih
  have hX_sub_rem : ∀ n, X_ n ⊆ rem n := fun n ↦ (hnext (rem n) (hrem_sub_V n)).1
  have hX_sub_V : ∀ n, X_ n ⊆ V := fun n ↦ (hX_sub_rem n).trans (hrem_sub_V n)
  have hP_X : ∀ n, P (X_ n) := fun n ↦ (hnext (rem n) (hrem_sub_V n)).2.1
  have hX_meas : ∀ n, MeasurableSet (X_ n) := fun n ↦ hP_meas (X_ n) (hP_X n)
  have hM_rem : ∀ n, M (rem n) ≤ 2 * μ (X_ n) := fun n ↦ (hnext (rem n) (hrem_sub_V n)).2.2
  have hrem_eq : ∀ n, rem n = V \ ⋃ k < n, X_ k := by
    intro n
    induction n with
    | zero => simp [hrem0]
    | succ n ih =>
      have hsub_eq : rem n \ X_ n = V \ ((⋃ k < n, X_ k) ∪ X_ n) := by
        rw [ih, Set.sdiff_sdiff]
      have hunion_eq : (⋃ k < n, X_ k) ∪ X_ n = ⋃ k < n + 1, X_ k := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Nat.lt_succ_iff, le_iff_lt_or_eq]
        exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inl hi, hx⟩) fun hx ↦ ⟨n, Or.inr rfl, hx⟩,
          fun ⟨i, hi, hx⟩ ↦ hi.elim (fun hlt ↦ Or.inl ⟨i, hlt, hx⟩) fun heq ↦ Or.inr (heq ▸ hx)⟩
      rw [hrem_succ n]
      change rem n \ X_ n = V \ ⋃ k < n + 1, X_ k
      rw [hsub_eq, hunion_eq]
  have hX_disj : Pairwise (Disjoint on X_) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
      have hxrem : x ∈ rem n := hX_sub_rem n hxn
      rw [hrem_eq n] at hxrem
      exact hxrem.2 (mem_iUnion₂.2 ⟨m, hmn, hxm⟩)
    · refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
      have hxrem : x ∈ rem m := hX_sub_rem m hxm
      rw [hrem_eq m] at hxrem
      exact hxrem.2 (mem_iUnion₂.2 ⟨n, hnm, hxn⟩)
  have htsum_ne_top : ∑' n, μ (X_ n) ≠ ⊤ := by
    rw [← measure_iUnion hX_disj hX_meas]
    exact ((measure_mono (iUnion_subset hX_sub_V)).trans_lt hVfin).ne
  have htendsto : Tendsto (fun n ↦ μ (X_ n)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum_ne_top
  let N : Set X := V \ ⋃ n, X_ n
  have hN_meas : MeasurableSet N := hV.diff (.iUnion hX_meas)
  have hN_sub : N ⊆ V := sdiff_subset
  have hN_disj : ∀ n, Disjoint N (X_ n) := fun n ↦
    disjoint_sdiff_self_left.mono_right (subset_iUnion X_ n)
  have hV_eq : V = N ∪ ⋃ n, X_ n := (Set.sdiff_union_of_subset (iUnion_subset hX_sub_V)).symm
  have hN_zero : μ N = 0 := by
    by_contra hne
    obtain ⟨W, hWN, hPW, hWpos⟩ := hP_step N hN_meas hN_sub (pos_iff_ne_zero.2 hne)
    have hW_le : ∀ n, μ W ≤ 2 * μ (X_ n) := fun n ↦ by
      have hWrem : W ⊆ rem n := by
        rw [hrem_eq n]
        exact hWN.trans (Set.sdiff_subset_sdiff_right (iUnion₂_subset fun k _ ↦ subset_iUnion X_ k))
      have hWM : μ W ≤ M (rem n) := le_iSup₂_of_le W hWrem (le_iSup_of_le hPW le_rfl)
      exact hWM.trans (hM_rem n)
    have htend2 : Tendsto (fun n ↦ 2 * μ (X_ n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htendsto (Or.inr ENNReal.ofNat_ne_top)
    have hW0 : μ W ≤ 0 := ge_of_tendsto' htend2 hW_le
    exact (hWpos.trans_le hW0).false
  exact ⟨N, X_, hN_meas, hX_meas, hN_sub, hX_sub_V, hN_disj, hX_disj, hV_eq, hN_zero, hP_X⟩

/-- **Global Countable Borel Exhaustion Lemma.** Specialization of
`PaperLib.MeasureTheory.exists_countable_pairwiseDisjoint_measurableSet_exhaustion` to
`V = Set.univ` when `μ Set.univ < ⊤`. -/
theorem exists_countable_pairwiseDisjoint_measurableSet_exhaustion_univ
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (hfin : μ Set.univ < ⊤)
    (P : Set X → Prop) (hP_empty : P ∅) (hP_meas : ∀ W, P W → MeasurableSet W)
    (hP_step : ∀ B : Set X, MeasurableSet B → 0 < μ B → ∃ W ⊆ B, P W ∧ 0 < μ W) :
    ∃ (N : Set X) (X_ : ℕ → Set X),
      MeasurableSet N ∧ (∀ n, MeasurableSet (X_ n)) ∧ (∀ n, Disjoint N (X_ n)) ∧
        Pairwise (Disjoint on X_) ∧ Set.univ = N ∪ ⋃ n, X_ n ∧ μ N = 0 ∧ ∀ n, P (X_ n) := by
  obtain ⟨N, X_, hNm, hXm, _, _, hdisj, hpair, huniv, hN0, hP⟩ :=
    exists_countable_pairwiseDisjoint_measurableSet_exhaustion μ MeasurableSet.univ hfin P
      hP_empty hP_meas (fun B hBm _ hBpos ↦ hP_step B hBm hBpos)
  exact ⟨N, X_, hNm, hXm, hdisj, hpair, huniv, hN0, hP⟩

end MeasureTheory

/-! ### Positive and Sharpness Witnesses -/

namespace MeasureTheory

/-- **Positive Witness.** The map `x ↦ |x.1|` on `Set.Icc (-1 : ℝ) 1` is `1`-Lipschitz on a
complete Borel metric space of finite `1`-dimensional Hausdorff measure (`μH[1] Set.univ = 2 < ⊤`),
so its fibers are `μH[1]`-almost everywhere finite. -/
theorem ae_finite_fiber_abs_Icc_neg_one_one :
    ∀ᵐ y ∂(μH[(1 : ℝ)] : Measure ℝ),
      ((fun x : Set.Icc (-1 : ℝ) 1 ↦ |x.val|) ⁻¹' {y}).Finite := by
  let f : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ |x.val|
  have hf : LipschitzWith 1 f := LipschitzWith.mk_one fun x y ↦ by
    simpa [f, Real.dist_eq, Subtype.dist_eq] using abs_abs_sub_abs_le_abs_sub x.val y.val
  have hX : μH[(1 : ℝ)] (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) < ⊤ := by
    have him : μH[(1 : ℝ)] (Subtype.val '' (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) =
        μH[(1 : ℝ)] (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) :=
      isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_one) Set.univ
    rw [← him, Subtype.coe_image_univ, hausdorffMeasure_real, Real.volume_Icc]
    simp
  exact PaperLib.LipschitzWith.ae_finite_fiber_hausdorffMeasure hf zero_lt_one hX

/-- The `1`-dimensional Hausdorff measure of `ℝ × ℝ` is infinite (`⊤`). -/
theorem hausdorffMeasure_one_univ_prod_real :
    μH[(1 : ℝ)] (Set.univ : Set (ℝ × ℝ)) = ⊤ := by
  have hiso : Isometry (fun x : ℝ ↦ (x, (0 : ℝ))) :=
    Isometry.of_dist_eq fun x y ↦ by simp [Prod.dist_eq]
  have him := hiso.hausdorffMeasure_image (Or.inl zero_le_one) Set.univ
  rw [hausdorffMeasure_real] at him
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = volume (Set.univ : Set ℝ) := by simp
    _ = μH[(1 : ℝ)] ((fun x : ℝ ↦ (x, (0 : ℝ))) '' Set.univ) := him.symm
    _ ≤ μH[(1 : ℝ)] (Set.univ : Set (ℝ × ℝ)) := measure_mono (subset_univ _)

/-- **Sharpness Witness.** The coordinate projection `Prod.fst : ℝ × ℝ → ℝ` is `1`-Lipschitz,
yet fails to have `μH[1]`-almost everywhere finite fibers because
`μH[1] (Set.univ : Set (ℝ × ℝ)) = ⊤`. -/
theorem not_ae_finite_fiber_fst_prod_real :
    ¬ ∀ᵐ y ∂(μH[(1 : ℝ)] : Measure ℝ), ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y}).Finite := by
  intro hae
  have huniv : {y : ℝ | ¬ ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y}).Finite} = Set.univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro hfin
    have hinj : Function.Injective (fun t : ℝ ↦ (y, t)) := fun t₁ t₂ h ↦ (Prod.ext_iff.1 h).2
    have hsub : Set.range (fun t : ℝ ↦ (y, t)) ⊆ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y} := by
      rintro _ ⟨t, rfl⟩
      rfl
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
  have hzero : (μH[(1 : ℝ)] : Measure ℝ) Set.univ = 0 := by
    rw [← huniv, ← ae_iff]
    exact hae
  rw [hausdorffMeasure_real] at hzero
  simp at hzero

end MeasureTheory

end PaperLib
