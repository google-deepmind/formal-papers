module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UrysohnsLemma

/-!
# Variational Principle for Topological Entropy on Compact Hausdorff Spaces

This module proves the Goodwyn–Goodman variational principle relating topological entropy and
Kolmogorov–Sinai measure-theoretic entropy for continuous self-maps of compact Hausdorff spaces
(including the infinite-entropy case $h_{\mathrm{top}}(f) = \infty$), together with Bowen's
compact-subset topological entropy on general uniform spaces, entirely under standard Lean axioms.

## Main declarations

- **Goodwyn upper variational bound**:
  `Dynamics.kolmogorovSinaiEntropy_le_akmEntropy`,
  `Dynamics.kolmogorovSinaiEntropy_le_coverEntropy`,
  `Dynamics.kolmogorovSinaiEntropy_le_coverEntropy_metric`.
- **Misiurewicz–Goodman lower variational bound** (including infinite topological entropy):
  `Dynamics.exists_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy_metric`,
  `Dynamics.exists_regular_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy`.
- **Variational principle**:
  `Dynamics.variationalPrinciple_coverEntropy`,
  `Dynamics.variationalPrinciple_akmEntropy`,
  `Dynamics.variationalPrinciple_coverEntropy_metric`.
- **Compact-subset topological entropy**:
  `Dynamics.compactSubsetEntropy`, `Dynamics.compactSubsetEntropy_def`,
  `Dynamics.coverEntropy_le_compactSubsetEntropy`,
  `Dynamics.compactSubsetEntropy_eq_coverEntropy_univ`,
  `Dynamics.coverEntropy_eq_image_of_mapsTo_of_isCompact`,
  `Dynamics.coverEntropy_eq_image_of_isUniformInducing`,
  `Dynamics.compactSubsetEntropy_le_of_isUniformInducing`.
-/

@[expose] public section

open ENNReal ExpGrowth Filter Finset Function MeasureTheory Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Dynamics

/-! ### Part 1: Goodwyn Upper Variational Bound on Compact Hausdorff Spaces -/

section GoodwynUpperBound

private abbrev metricEntourage {X : Type*} [PseudoMetricSpace X] (ε : ℝ) : SetRel X X :=
  {p : X × X | dist p.1 p.2 < ε}

private lemma mem_metricEntourage_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {x y : X} :
    (x, y) ∈ metricEntourage ε ↔ dist x y < ε := Iff.rfl

private lemma exists_subset_preimage_of_mem_dynamicalRefinement {X : Type*}
    {Q : Finpartition (Set.univ : Set X)} {f : X → X} {n k : ℕ} (hk : k < n)
    {D : Set X} (hD : D ∈ (Q.dynamicalRefinement f n).parts) :
    ∃ B ∈ Q.parts, D ⊆ (f^[k]) ⁻¹' B := by
  have hle1 : Q.dynamicalRefinement f n ≤ (Q.dynamicalRefinement f (n - k)).preimage (f^[k]) := by
    have hadd := Q.dynamicalRefinement_add f k (n - k); rw [Nat.add_sub_of_le hk.le] at hadd
    exact hadd ▸ inf_le_right
  have hle2 : Q.dynamicalRefinement f (n - k) ≤ Q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hk)
    rw [hm, Finpartition.dynamicalRefinement_succ]; exact inf_le_left
  obtain ⟨E, hE, hDE⟩ := (hle1.trans (Finpartition.preimage_mono hle2 (f^[k]))) hD
  exact let ⟨B, hB, hEB⟩ := (Finpartition.mem_parts_preimage_iff.mp hE).2; ⟨B, hB, hEB ▸ hDE⟩

private lemma partitionEntropy_dynamicalRefinement_le {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : ∀ (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (P.dynamicalRefinement f n) ≤ (n : ℝ) * Real.log P.parts.card
  | 0, _, _ => by simp
  | n + 1, μ, _ => by
      rw [Finpartition.dynamicalRefinement_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
      have hPn : ∀ B ∈ (P.dynamicalRefinement f n).parts, MeasurableSet B :=
        fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hf n
      have hprob_map : IsProbabilityMeasure (μ.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      calc partitionEntropy μ (P ⊓ (P.dynamicalRefinement f n).preimage f)
          ≤ partitionEntropy μ P + partitionEntropy μ ((P.dynamicalRefinement f n).preimage f) :=
            partitionEntropy_inf_le_add hP
              (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hPn hf)
        _ = partitionEntropy μ P + partitionEntropy (μ.map f) (P.dynamicalRefinement f n) := by
            rw [(MeasurePreserving.mk hf rfl).partitionEntropy_preimage hPn]
        _ ≤ Real.log P.parts.card + (n : ℝ) * Real.log P.parts.card := add_le_add
            (partitionEntropy_le_log_card hP)
            (@partitionEntropy_dynamicalRefinement_le X _ f hf P hP n (μ.map f) hprob_map)

private lemma condPartitionEntropy_le_of_subset_or_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {B₀ : Set X}
    (hcov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B = B₀) :
    condPartitionEntropy μ P Q ≤ μ.real B₀ * Real.log P.parts.card := by
  classical
  have hsum_inf : partitionEntropy μ (P ⊓ Q) =
      ∑ B ∈ Q.parts, ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) := by
    have himg : ((P.parts ×ˢ Q.parts).image fun p ↦ p.1 ∩ p.2).erase ∅ =
        ((P.parts ×ˢ Q.parts).filter fun p ↦ p.1 ∩ p.2 ≠ ∅).image fun p ↦ p.1 ∩ p.2 := by
      ext C; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨hC, p, hp, h⟩ ↦ ⟨p, ⟨hp, h ▸ hC⟩, h⟩,
        fun ⟨p, ⟨hp, h⟩, heq⟩ ↦ ⟨heq ▸ h, p, hp, heq⟩⟩
    have hinj : Set.InjOn (fun p : Set X × Set X ↦ p.1 ∩ p.2)
        ↑((P.parts ×ˢ Q.parts).filter fun p ↦ p.1 ∩ p.2 ≠ ∅) := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp h₁.2
      have hx' : x ∈ A₂ ∩ B₂ := heq ▸ ⟨hx₁, hx₂⟩
      exact Prod.ext
        (by_contra fun h ↦ Set.disjoint_left.mp (P.disjoint h₁.1.1 h₂.1.1 h) hx₁ hx'.1)
        (by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint h₁.1.2 h₂.1.2 h) hx₂ hx'.2)
    rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty, himg, Finset.sum_image hinj,
      Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot ↦ by
        have h0 : p.1 ∩ p.2 = ∅ := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
        simp [h0]),
      Finset.sum_product_right]
  rw [condPartitionEntropy_def, hsum_inf, partitionEntropy_def, ← Finset.sum_sub_distrib]
  have hzero : ∀ B ∈ Q.parts, B ≠ B₀ →
      (∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B))) - Real.negMulLog (μ.real B) = 0 := by
    intro B hB hne; obtain ⟨A₀, hA₀, hBA₀⟩ := (hcov B hB).resolve_right hne
    rw [Finset.sum_eq_single A₀ (fun A hA hAA₀ ↦ by
      have hdisj : A ∩ B = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp ((P.disjoint hA hA₀ hAA₀).mono_right hBA₀)
      rw [hdisj, measureReal_empty, Real.negMulLog_zero]) (fun h ↦ absurd hA₀ h),
      Set.inter_eq_right.mpr hBA₀, sub_self]
  by_cases hB₀ : B₀ ∈ Q.parts
  · rw [Finset.sum_eq_single B₀ hzero (fun h ↦ absurd hB₀ h)]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B₀)) with h0 | hpos
    · have hAB0 (A : Set X) : μ.real (A ∩ B₀) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq h0.symm) measureReal_nonneg
      simp [← h0, hAB0]
    · have hμ0 : μ B₀ ≠ 0 := fun h ↦ hpos.ne' (by simp [measureReal_def, h])
      let ν : Measure X := (μ B₀)⁻¹ • μ.restrict B₀
      have : IsProbabilityMeasure ν :=
        ⟨by simp [ν, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ B₀)]⟩
      have hνA (A : Set X) : μ.real (A ∩ B₀) = μ.real B₀ * ν.real A := by
        have hne : (μ B₀).toReal ≠ 0 := hpos.ne'
        simp [ν, measureReal_def, Measure.restrict_apply' (hQ B₀ hB₀), ENNReal.toReal_mul,
          ← mul_assoc, mul_inv_cancel₀ hne]
      have hν_sum : ∑ A ∈ P.parts, ν.real A = 1 := by
        have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
          simpa [sup_id_set_eq_sUnion] using P.sup_parts
        have hbi := measureReal_biUnion_finset (μ := ν) P.disjoint hP
        dsimp only [id_eq] at hbi; rw [← hbi, hsup, probReal_univ]
      have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B₀)) =
          ν.real A * Real.negMulLog (μ.real B₀) + μ.real B₀ * Real.negMulLog (ν.real A) := by
        rw [hνA A, Real.negMulLog_mul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hν_sum, one_mul,
        add_sub_cancel_left, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (partitionEntropy_le_log_card (μ := ν) hP) hpos.le
  · rw [Finset.sum_eq_zero fun B hB ↦ hzero B hB (fun h ↦ hB₀ (h ▸ hB))]
    exact mul_nonneg measureReal_nonneg (Real.log_natCast_nonneg P.parts.card)

private lemma coverEntropy_iterate_le {X : Type*} [UniformSpace X] (T : X → X) (F : Set X)
    {k : ℕ} (hk : 1 ≤ k) : coverEntropy (T^[k]) F ≤ (k : EReal) * coverEntropy T F := by
  refine iSup₂_le fun (U : SetRel X X) (hU : U ∈ 𝓤 X) ↦ ?_
  have hmono : Monotone fun n ↦ (coverMincard T F U n).toENNReal :=
    fun _ _ hmn ↦ ENat.toENNReal_mono (coverMincard_monotone_time T F U hmn)
  have h1 : coverEntropyEntourage (T^[k]) F U ≤
      expGrowthSup fun m ↦ (coverMincard T F U (k * m)).toENNReal :=
    expGrowthSup_monotone fun m ↦ ENat.toENNReal_mono <| le_iInf₂ fun s hs ↦
      IsDynCoverOf.coverMincard_le_card fun x hx ↦ by
        obtain ⟨y, hys, hxy⟩ := hs hx
        refine ⟨y, hys, mem_dynEntourage.mpr fun j hj ↦ ?_⟩
        rw [← Function.iterate_mul]
        exact mem_dynEntourage.mp hxy (k * j) (by nlinarith)
  exact (h1.trans_eq (hmono.expGrowthSup_comp_mul (Nat.one_le_iff_ne_zero.mp hk))).trans
    (mul_le_mul_of_nonneg_left (coverEntropyEntourage_le_coverEntropy T F hU) (Nat.cast_nonneg' k))

private lemma eq_of_forall_subset_preimage_dynRef {X : Type*}
    {Q : Finpartition (Set.univ : Set X)} {g : X → X} :
    ∀ (n : ℕ) {D₁ D₂ : Set X},
      D₁ ∈ (Q.dynamicalRefinement g n).parts → D₂ ∈ (Q.dynamicalRefinement g n).parts →
      (∀ k < n, ∃ B ∈ Q.parts, D₁ ⊆ g^[k] ⁻¹' B ∧ D₂ ⊆ g^[k] ⁻¹' B) → D₁ = D₂
  | 0, _, _, hD₁, hD₂, _ =>
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD₁)).trans
        (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD₂)).symm
  | n + 1, _, _, hD₁, hD₂, hall => by
      rw [Finpartition.dynamicalRefinement_succ] at hD₁ hD₂
      obtain ⟨h1ne, A₁, C₁, ⟨hA₁, _, hC₁⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD₁
      obtain ⟨h2ne, A₂, C₂, ⟨hA₂, _, hC₂⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD₂
      obtain ⟨x₁, hx₁A, hx₁C⟩ := h1ne
      obtain ⟨x₂, hx₂A, hx₂C⟩ := h2ne
      have hA_eq : A₁ = A₂ := by
        obtain ⟨B, hB, h1B, h2B⟩ := hall 0 (Nat.zero_lt_succ n)
        exact (by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hA₁ hB h) hx₁A
          (h1B ⟨hx₁A, hx₁C⟩)).trans (by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hA₂ hB h)
            hx₂A (h2B ⟨hx₂A, hx₂C⟩)).symm
      have hC_eq : C₁ = C₂ := eq_of_forall_subset_preimage_dynRef n hC₁ hC₂ fun k hk ↦ by
        obtain ⟨B, hB, h1B, h2B⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        obtain ⟨B₁, hB₁, h1⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hC₁
        obtain ⟨B₂, hB₂, h2⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hC₂
        have heq₁ : B₁ = B := by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hB₁ hB h)
          (h1 hx₁C) (by rw [← iterate_succ_apply g k x₁]; exact h1B ⟨hx₁A, hx₁C⟩)
        have heq₂ : B₂ = B := by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hB₂ hB h)
          (h2 hx₂C) (by rw [← iterate_succ_apply g k x₂]; exact h2B ⟨hx₂A, hx₂C⟩)
        exact ⟨B, hB, heq₁ ▸ h1, heq₂ ▸ h2⟩
      rw [hA_eq, hC_eq]

private lemma card_dynRef_le_subcover_mul_two_pow {X : Type*} {g : X → X}
    {S : Finset (Set X)} {K : Set X → Set X} {B₀ : Set X} (hB₀ : B₀ = (⋃ A ∈ S, K A)ᶜ)
    (hK_disj : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ → Disjoint (K A₁) (K A₂))
    {Q : Finpartition (Set.univ : Set X)} (hQ_sub : ∀ B ∈ Q.parts, B = B₀ ∨ ∃ A ∈ S, B = K A)
    {G : Finset (Set X)} {m : ℕ}
    (hG_sub : (G : Set (Set X)) ⊆ dynSetCover g ((fun A ↦ K A ∪ B₀) '' (S : Set (Set X))) (m + 1))
    (hG_cov : Set.univ ⊆ ⋃ E ∈ G, E) :
    (Q.dynamicalRefinement g (m + 1)).parts.card ≤ G.card * 2 ^ (m + 1) := by
  classical
  let Pparts := (Q.dynamicalRefinement g (m + 1)).parts
  have hE_le : ∀ E ∈ G, (Pparts.filter fun D ↦ (D ∩ E).Nonempty).card ≤ 2 ^ (m + 1) := by
    intro E hEG
    obtain ⟨U, hU_mem, rfl⟩ := mem_dynSetCover_succ_iff.mp (hG_sub hEG)
    choose A hAP hUA using fun k : Fin (m + 1) ↦ hU_mem k
    let filt := Pparts.filter fun D ↦ (D ∩ ⋂ k : Fin (m + 1), g^[(k : ℕ)] ⁻¹' U k).Nonempty
    let code : Set X → Fin (m + 1) → Bool := fun D k ↦ decide (D ⊆ g^[(k : ℕ)] ⁻¹' B₀)
    have hinj : Set.InjOn code (filt : Set (Set X)) := by
      intro D₁ hD₁ D₂ hD₂ hcode
      obtain ⟨hD₁p, x₁, hx₁D, hx₁E⟩ := Finset.mem_filter.mp hD₁
      obtain ⟨hD₂p, x₂, hx₂D, hx₂E⟩ := Finset.mem_filter.mp hD₂
      refine eq_of_forall_subset_preimage_dynRef (m + 1) hD₁p hD₂p fun k hk ↦ ?_
      let kf : Fin (m + 1) := ⟨k, hk⟩
      have hstep : ∀ (D : Set X) (x : X), D ∈ Pparts → x ∈ D →
          x ∈ ⋂ j : Fin (m + 1), g^[(j : ℕ)] ⁻¹' U j →
          (D ⊆ g^[k] ⁻¹' B₀ ∧ B₀ ∈ Q.parts) ∨
            (¬ D ⊆ g^[k] ⁻¹' B₀ ∧ D ⊆ g^[k] ⁻¹' K (A kf) ∧ K (A kf) ∈ Q.parts) := by
        intro D x hDp hxD hxE
        obtain ⟨B, hBQ, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hDp
        have hxB : g^[k] x ∈ B := hDB hxD
        have hxU : g^[k] x ∈ K (A kf) ∪ B₀ := by
          have := Set.mem_iInter.mp hxE kf; rwa [Set.mem_preimage, ← hUA kf] at this
        rcases hQ_sub B hBQ with rfl | ⟨A', hA', rfl⟩
        · exact Or.inl ⟨hDB, hBQ⟩
        · have hA'eq : A' = A kf := by
            rcases hxU with hxK | hxB₀
            · exact by_contra fun hne ↦ Set.disjoint_left.mp
                (hK_disj A' hA' (A kf) (hAP kf) hne) hxB hxK
            · rw [hB₀] at hxB₀; exact False.elim (hxB₀ (Set.mem_iUnion₂.mpr ⟨A', hA', hxB⟩))
          subst hA'eq
          refine Or.inr ⟨fun hsub ↦ ?_, hDB, hBQ⟩
          have hxB₀ := hsub hxD; rw [hB₀] at hxB₀
          exact hxB₀ (Set.mem_iUnion₂.mpr ⟨A kf, hAP kf, hxB⟩)
      have hbit : decide (D₁ ⊆ g^[k] ⁻¹' B₀) = decide (D₂ ⊆ g^[k] ⁻¹' B₀) := congrFun hcode kf
      rcases hstep D₁ x₁ hD₁p hx₁D hx₁E with ⟨h1B, hB₀Q⟩ | ⟨h1n, h1K, hKQ⟩
      · exact ⟨B₀, hB₀Q, h1B, by simpa [h1B] using hbit.symm⟩
      · rcases hstep D₂ x₂ hD₂p hx₂D hx₂E with ⟨h2B, _⟩ | ⟨_, h2K, _⟩
        · exact absurd h2B (by simpa [h1n] using hbit.symm)
        · exact ⟨K (A kf), hKQ, h1K, h2K⟩
    exact (Finset.card_le_card_of_injOn code (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      hinj).trans_eq (by simp)
  have hsub : Pparts ⊆ G.biUnion fun E ↦ Pparts.filter fun D ↦ (D ∩ E).Nonempty := by
    intro D hD
    obtain ⟨x, hxD⟩ := Set.ne_empty_iff_nonempty.mp ((Q.dynamicalRefinement g (m + 1)).ne_bot hD)
    obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hG_cov (Set.mem_univ x))
    exact Finset.mem_biUnion.mpr ⟨E, hEG, Finset.mem_filter.mpr ⟨hD, ⟨x, hxD, hxE⟩⟩⟩
  calc Pparts.card ≤ ∑ E ∈ G, (Pparts.filter fun D ↦ (D ∩ E).Nonempty).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _E ∈ G, 2 ^ (m + 1) := Finset.sum_le_sum hE_le
    _ = G.card * 2 ^ (m + 1) := by simp

private lemma exists_compact_inner_partition
    {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set X → Set X) (Q : Finpartition (Set.univ : Set X)),
      (∀ A₁ ∈ P.parts, ∀ A₂ ∈ P.parts, A₁ ≠ A₂ → Disjoint (K A₁) (K A₂)) ∧
      (∀ B ∈ Q.parts, B = (⋃ A ∈ P.parts, K A)ᶜ ∨ ∃ A ∈ P.parts, B = K A) ∧
      (∀ B ∈ Q.parts, MeasurableSet B) ∧
      IsOpenCover (Set.univ : Set X)
        ((fun A ↦ K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ) '' (P.parts : Set (Set X))) ∧
      condPartitionEntropy ν P Q ≤ ε := by
  classical
  let p : ℕ := P.parts.card
  let δ : ℝ := ε / ((p : ℝ) * (Real.log p + 1) + 1)
  have hδ_pos : 0 < δ := by have := Real.log_natCast_nonneg p; positivity
  have hK_ex : ∀ A ∈ P.parts,
      ∃ K ⊆ A, IsCompact K ∧ ν (A \ K) < ENNReal.ofReal δ := fun A hA ↦
    (hP A hA).exists_isCompact_sdiff_lt (measure_ne_top ν A) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  let K : Set X → Set X := fun A ↦ if hA : A ∈ P.parts then (hK_ex A hA).choose else ∅
  have hK_sub : ∀ A ∈ P.parts, K A ⊆ A := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.1
  have hK_closed : ∀ A ∈ P.parts, IsClosed (K A) := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.2.1.isClosed
  have hK_diff : ∀ A ∈ P.parts, ν (A \ K A) < ENNReal.ofReal δ := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.2.2
  have hK_disj : ∀ A₁ ∈ P.parts, ∀ A₂ ∈ P.parts, A₁ ≠ A₂ →
      Disjoint (K A₁) (K A₂) := fun A₁ h₁ A₂ h₂ hne ↦
    (P.disjoint h₁ h₂ hne).mono (hK_sub A₁ h₁) (hK_sub A₂ h₂)
  let B₀ : Set X := (⋃ A ∈ P.parts, K A)ᶜ
  have hB₀_open : IsOpen B₀ :=
    (isClosed_biUnion_finset fun A hA ↦ hK_closed A hA).isOpen_compl
  have hB₀_real : ν.real B₀ ≤ (p : ℝ) * δ := by
    have hsub : B₀ ⊆ ⋃ A ∈ P.parts, A \ K A := fun x hx ↦ by
      have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
        simpa [sup_id_set_eq_sUnion] using P.sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion₂.mpr ⟨A, hA, hxA, fun hxK ↦ hx (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)⟩
    calc ν.real B₀ ≤ ν.real (⋃ A ∈ P.parts, A \ K A) := measureReal_mono hsub (measure_ne_top ν _)
      _ ≤ ∑ A ∈ P.parts, ν.real (A \ K A) :=
          measureReal_biUnion_finset_le P.parts (fun A ↦ A \ K A)
      _ ≤ ∑ _A ∈ P.parts, δ := Finset.sum_le_sum fun A hA ↦ by
          rw [measureReal_def]
          simpa [ENNReal.toReal_ofReal hδ_pos.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_diff A hA).le
      _ = (p : ℝ) * δ := by simp [p]
  let SQ : Finset (Set X) := insert B₀ (P.parts.image K)
  have hSQ_indep : SQ.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      exact Set.disjoint_left.mpr fun _ hxB hxK ↦ hxB (Set.mem_iUnion₂.mpr ⟨A₂, hA₂, hxK⟩)
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      exact Set.disjoint_right.mpr fun _ hxB hxK ↦ hxB (Set.mem_iUnion₂.mpr ⟨A₁, hA₁, hxK⟩)
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      exact hK_disj A₁ hA₁ A₂ hA₂ fun h ↦ hne (congrArg K h)
  have hSQ_sup : SQ.sup id = Set.univ := by
    ext x; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, SQ,
      Finset.mem_insert, Finset.mem_image, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ A ∈ P.parts, K A
    · obtain ⟨A, hA, hxK⟩ := Set.mem_iUnion₂.mp hx; exact ⟨K A, Or.inr ⟨A, hA, rfl⟩, hxK⟩
    · exact ⟨B₀, Or.inl rfl, hx⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase SQ hSQ_indep hSQ_sup
  have hQ_sub : ∀ B ∈ Q.parts, B = B₀ ∨ ∃ A ∈ P.parts, B = K A := fun B hB ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hB) with rfl | hB'
    · exact Or.inl rfl
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'; exact Or.inr ⟨A, hA, rfl⟩
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := fun B hB ↦ by
    rcases hQ_sub B hB with rfl | ⟨A, hA, rfl⟩
    · exact hB₀_open.measurableSet
    · exact (hK_closed A hA).measurableSet
  refine ⟨K, Q, hK_disj, hQ_sub, hQ_meas, ⟨?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    have heq : K A ∪ B₀ = (⋃ A' ∈ P.parts.erase A, K A')ᶜ := by
      ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, B₀]
      constructor
      · rintro (hxK | hxB) ⟨A', ⟨hne, hA'⟩, hxK'⟩
        · exact Set.disjoint_left.mp (hK_disj A hA A' hA' hne.symm) hxK hxK'
        · exact hxB ⟨A', hA', hxK'⟩
      · intro h; by_cases hxK : x ∈ K A
        · exact Or.inl hxK
        · exact Or.inr fun ⟨A', hA', hxK'⟩ ↦
            if hne : A' = A then hxK (hne ▸ hxK') else h ⟨A', ⟨hne, hA'⟩, hxK'⟩
    dsimp only; rw [show K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ = K A ∪ B₀ from rfl, heq]
    exact (isClosed_biUnion_finset fun A' hA' ↦
      hK_closed A' (Finset.mem_of_mem_erase hA')).isOpen_compl
  · by_cases hx : x ∈ ⋃ A ∈ P.parts, K A
    · obtain ⟨A, hA, hxK⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_sUnion.mpr ⟨K A ∪ B₀, ⟨A, hA, rfl⟩, Or.inl hxK⟩
    · obtain ⟨A₀, hA₀⟩ := P.parts_nonempty Set.univ_nonempty.ne_empty
      exact Set.mem_sUnion.mpr ⟨K A₀ ∪ B₀, ⟨A₀, hA₀, rfl⟩, Or.inr hx⟩
  · have hcov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B = B₀ := fun B hB ↦
      (hQ_sub B hB).elim (fun h ↦ Or.inr h) fun ⟨A, hA, h⟩ ↦ Or.inl ⟨A, hA, h ▸ hK_sub A hA⟩
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hden_pos : 0 < (p : ℝ) * (Real.log p + 1) + 1 := by positivity
    calc condPartitionEntropy ν P Q ≤ ν.real B₀ * Real.log p :=
          condPartitionEntropy_le_of_subset_or_eq hP hQ_meas hcov
      _ ≤ ((p : ℝ) * δ) * Real.log p := mul_le_mul_of_nonneg_right hB₀_real hlog_nn
      _ = ε * ((p : ℝ) * Real.log p / ((p : ℝ) * (Real.log p + 1) + 1)) := by dsimp [δ]; ring
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one hden_pos).mpr (by nlinarith))

private lemma dynamicalPartitionEntropy_le_log_two_add_akmEntropy
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {g : X → X} (hg : Continuous g)
    {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular] (hgν : MeasurePreserving g ν ν)
    (hgent : akmEntropy g (Set.univ : Set X) < ⊤)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy g ν P ≤ Real.log 2 + (akmEntropy g (Set.univ : Set X)).toReal := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  have htop_nn : 0 ≤ akmEntropy g (Set.univ : Set X) := by
    rw [akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ g _)]
    exact coverEntropy_nonneg g Set.univ_nonempty
  have htop_coe : ((akmEntropy g (Set.univ : Set X)).toReal : EReal) =
      akmEntropy g (Set.univ : Set X) :=
    EReal.coe_toReal hgent.ne (lt_of_lt_of_le EReal.bot_lt_zero htop_nn).ne'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, Q, hK_disj, hQ_sub, hQ_meas, h𝒰_open, hcond_le⟩ :=
    exists_compact_inner_partition (ν := ν) hP hε
  let 𝒰 : Set (Set X) := (fun A ↦ K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ) '' (P.parts : Set (Set X))
  have h𝒰_fin : subcoverMincard (Set.univ : Set X) 𝒰 < ⊤ :=
    subcoverMincard_lt_top_of_isCompact isCompact_univ h𝒰_open
  let L : ℝ := sInf ((fun n : ℕ ↦ akmLogSubcoverSeq g Set.univ 𝒰 n / (n : ℝ)) '' Set.Ici 1)
  have hL_le : L ≤ (akmEntropy g (Set.univ : Set X)).toReal := EReal.coe_le_coe_iff.mp <| by
    rw [htop_coe, ← akmCoverEntropy_eq_sInf Set.univ_nonempty (mapsTo_univ g _) h𝒰_fin]
    exact le_iSup₂ (f := fun (U : Set (Set X)) (_ : IsOpenCover Set.univ U) ↦
      akmCoverEntropy g Set.univ U) 𝒰 h𝒰_open
  have hQ_le_L : dynamicalPartitionEntropy g ν Q ≤ Real.log 2 + L := by
    refine le_of_tendsto_of_tendsto (hgν.tendsto_partitionEntropy_div hQ_meas)
      ((tendsto_akmLogSubcoverSeq_div Set.univ_nonempty (mapsTo_univ g _) h𝒰_fin).const_add _)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmin_fin : subcoverMincard (Set.univ : Set X) (dynSetCover g 𝒰 (m + 1)) < ⊤ :=
      subcoverMincard_lt_top_of_isCompact isCompact_univ (h𝒰_open.dynSetCover_univ hg Set.univ _)
    obtain ⟨G, hG_sub, hG_cov, hG_card⟩ := (subcoverMincard_finite_iff _ _).mp hmin_fin
    have hG_toNat : (subcoverMincard Set.univ (dynSetCover g 𝒰 (m + 1))).toNat = G.card := by
      rw [← hG_card]; simp
    have hG_pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr <| by
      have : (1 : ℕ∞) ≤ G.card := hG_card.symm ▸ one_le_subcoverMincard_iff.mpr Set.univ_nonempty
      exact_mod_cast this
    have hQ_pos : 0 < ((Q.dynamicalRefinement g (m + 1)).parts.card : ℝ) :=
      Nat.cast_pos.mpr ((Q.dynamicalRefinement g (m + 1)).parts_nonempty
        Set.univ_nonempty.ne_empty).card_pos
    have hH_le : partitionEntropy ν (Q.dynamicalRefinement g (m + 1)) ≤
        ((m + 1 : ℕ) : ℝ) * Real.log 2 + akmLogSubcoverSeq g Set.univ 𝒰 (m + 1) := by
      calc partitionEntropy ν (Q.dynamicalRefinement g (m + 1))
          ≤ Real.log ((Q.dynamicalRefinement g (m + 1)).parts.card : ℝ) :=
            partitionEntropy_le_log_card (fun _ ↦
              Q.measurableSet_of_mem_dynamicalRefinement hQ_meas hg.measurable (m + 1))
        _ ≤ Real.log ((G.card * 2 ^ (m + 1) : ℕ) : ℝ) :=
            Real.log_le_log hQ_pos (by exact_mod_cast
              card_dynRef_le_subcover_mul_two_pow rfl hK_disj hQ_sub hG_sub hG_cov)
        _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 + akmLogSubcoverSeq g Set.univ 𝒰 (m + 1) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul hG_pos.ne' (by positivity), Real.log_pow, akmLogSubcoverSeq_apply,
              hG_toNat, add_comm]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hdiv := div_le_div_of_nonneg_right hH_le hm_pos.le
    rwa [add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  linarith [hgν.dynamicalPartitionEntropy_le_add hQ_meas hP]

/-- **Goodwyn Upper Variational Bound (open-cover entropy)**: on any compact Hausdorff Borel space
`X`, any continuous `f : X → X` and regular `f`-invariant Borel probability measure `ν` satisfy
`h_ν(f) ≤ h_AKM(f, X)` (including when `h_AKM(f, X) = ⊤`). -/
theorem kolmogorovSinaiEntropy_le_akmEntropy
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular] (hν : MeasurePreserving f ν ν) :
    (kolmogorovSinaiEntropy f ν : EReal) ≤ akmEntropy f (Set.univ : Set X) := by
  rcases eq_or_lt_of_le (le_top : akmEntropy f (Set.univ : Set X) ≤ ⊤) with htop | hlt
  · rw [htop]; exact le_top
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  have hakm_eq : ∀ {g : X → X}, akmEntropy g (Set.univ : Set X) = coverEntropy g Set.univ :=
    fun {g} ↦ akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ g _)
  have htop_coe : ((akmEntropy f (Set.univ : Set X)).toReal : EReal) =
      akmEntropy f (Set.univ : Set X) :=
    EReal.coe_toReal hlt.ne (lt_of_lt_of_le EReal.bot_lt_zero
      (hakm_eq ▸ coverEntropy_nonneg f Set.univ_nonempty)).ne'
  have hstep : ∀ {g : X → X} (hg : Continuous g) (hgν : MeasurePreserving g ν ν)
      (hgent : akmEntropy g (Set.univ : Set X) < ⊤),
      kolmogorovSinaiEntropy g ν < ⊤ ∧
        (kolmogorovSinaiEntropy g ν).toReal ≤
          Real.log 2 + (akmEntropy g (Set.univ : Set X)).toReal := by
    intro g hg hgν hgent
    let B : ℝ := Real.log 2 + (akmEntropy g (Set.univ : Set X)).toReal
    have hle_B : kolmogorovSinaiEntropy g ν ≤ ENNReal.ofReal B := by
      rw [kolmogorovSinaiEntropy_def]
      exact iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal
        (dynamicalPartitionEntropy_le_log_two_add_akmEntropy hg hgν hgent hP)
    have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg (by norm_num))
      (EReal.toReal_nonneg (hakm_eq ▸ coverEntropy_nonneg g Set.univ_nonempty))
    exact ⟨hle_B.trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_B).trans_eq (ENNReal.toReal_ofReal hB_nn)⟩
  have hbase := hstep hf hν hlt
  have hreal_le : (kolmogorovSinaiEntropy f ν).toReal ≤
      (akmEntropy f (Set.univ : Set X)).toReal := by
    refine ge_of_tendsto (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
      tendsto_natCast_atTop_atTop).add_const (akmEntropy f (Set.univ : Set X)).toReal)
      ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmle : akmEntropy (f^[m]) (Set.univ : Set X) ≤
        (m : EReal) * akmEntropy f (Set.univ : Set X) := by
      rw [hakm_eq, hakm_eq]; exact coverEntropy_iterate_le f Set.univ hm
    have hmlt : akmEntropy (f^[m]) (Set.univ : Set X) < ⊤ := hmle.trans_lt <| by
      rw [← htop_coe, ← EReal.coe_natCast, ← EReal.coe_mul]; exact EReal.coe_lt_top _
    have hbm := (hstep (hf.iterate m) (hν.iterate m) hmlt).2
    have hks : (kolmogorovSinaiEntropy (f^[m]) ν).toReal =
        (m : ℝ) * (kolmogorovSinaiEntropy f ν).toReal := by
      rw [hν.kolmogorovSinaiEntropy_iterate m, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
    have htopm : (akmEntropy (f^[m]) (Set.univ : Set X)).toReal ≤
        (m : ℝ) * (akmEntropy f (Set.univ : Set X)).toReal := by
      have hcoe : ((akmEntropy (f^[m]) (Set.univ : Set X)).toReal : EReal) =
          akmEntropy (f^[m]) (Set.univ : Set X) := EReal.coe_toReal hmlt.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (hakm_eq ▸ coverEntropy_nonneg _ Set.univ_nonempty)).ne'
      rw [← EReal.coe_le_coe_iff, hcoe, EReal.coe_mul, EReal.coe_natCast, htop_coe]; exact hmle
    have hdiv := div_le_div_of_nonneg_right (show (m : ℝ) * (kolmogorovSinaiEntropy f ν).toReal ≤
      Real.log 2 + (m : ℝ) * (akmEntropy f (Set.univ : Set X)).toReal by linarith) hm_pos.le
    rwa [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  rw [← htop_coe, ← ENNReal.ofReal_toReal hbase.1.ne, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  exact EReal.coe_le_coe_iff.mpr hreal_le

/-- **Goodwyn Upper Variational Bound (Bowen–Dinaburg uniform entropy)**: on any compact Hausdorff
uniform Borel space `X`, any continuous `f : X → X` and regular `f`-invariant Borel probability
measure `ν` satisfy `h_ν(f) ≤ h_top(f, X)`. -/
theorem kolmogorovSinaiEntropy_le_coverEntropy
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular] (hν : MeasurePreserving f ν ν) :
    (kolmogorovSinaiEntropy f ν : EReal) ≤ coverEntropy f (Set.univ : Set X) := by
  rw [← akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ f _)]
  exact kolmogorovSinaiEntropy_le_akmEntropy hf hν

/-- **Goodwyn Upper Variational Bound (compact metric spaces)**: on any compact nonempty Borel
metric space `X`, any continuous `f : X → X` and `f`-invariant Borel probability measure `ν`
satisfy `h_ν(f) ≤ h_top(f, X)` (without assuming `h_top(f, X) < ⊤`). -/
theorem kolmogorovSinaiEntropy_le_coverEntropy_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving f ν ν) :
    (kolmogorovSinaiEntropy f ν : EReal) ≤ coverEntropy f (Set.univ : Set X) :=
  kolmogorovSinaiEntropy_le_coverEntropy hf hν

end GoodwynUpperBound

/-! ### Part 2: Misiurewicz Metric Lower Bound (Allowing Infinite Topological Entropy) -/

section MetricLowerBound

private lemma exists_null_frontier_partition_metric {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ B ∈ P.parts, MeasurableSet B) ∧ (∀ B ∈ P.parts, ν (frontier B) = 0) ∧
      (∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) := by
  classical
  have hex_r : ∀ x : X,
      ∃ r ∈ Set.Ioo (0 : ℝ) (δ / 2), ν (frontier (Metric.ball x r)) = 0 := fun x ↦ by
    obtain ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x} (half_pos hδ)
    exact ⟨r, hr, by simpa [Metric.thickening_singleton] using hfr⟩
  let rad : X → ℝ := fun x ↦ (hex_r x).choose
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (rad x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hex_r x).choose_spec.1.1⟩)
  let m : ℕ := F.card
  let enum : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Fin m → Set X := fun i ↦ Metric.ball (enum i).val (rad (enum i).val)
  let A : Fin m → Set X := fun i ↦ V i \ ⋃ j ∈ Finset.univ.filter (· < i), V j
  have hA_disj : ∀ i j : Fin m, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩)
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩)
  have hSA_indep : (Finset.univ.image A).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    exact hA_disj i₁ i₂ fun h ↦ hne (congrArg A h)
  have hSA_sup : (Finset.univ.image A).sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    let s := Finset.univ.filter (fun i : Fin m ↦ x ∈ V i)
    have hs : s.Nonempty := by
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
      exact ⟨enum.symm ⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [V] using hxc⟩⟩
    let i₀ : Fin m := s.min' hs
    refine ⟨A i₀, ⟨i₀, rfl⟩, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2, fun hmem ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)).not_gt
      (Finset.mem_filter.mp hj).2
  refine ⟨Finpartition.ofErase _ hSA_indep hSA_sup, ?_, ?_, ?_⟩
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    have hV_fr : ∀ j : Fin m, ν (frontier (V j)) = 0 :=
      fun j ↦ (hex_r (enum j).val).choose_spec.2
    have hsub : frontier (A i) ⊆
        frontier (V i) ∪ ⋃ j ∈ Finset.univ.filter (· < i), frontier (V j) := by
      dsimp [A]; rw [Set.sdiff_eq]
      refine (frontier_inter_subset _ _).trans (Set.union_subset
        (Set.inter_subset_left.trans Set.subset_union_left) (Set.inter_subset_right.trans ?_))
      rw [frontier_compl]; exact (Finset.frontier_biUnion_subset _ V).trans Set.subset_union_right
    exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans <| by
      rw [hV_fr i, zero_add]; exact (measure_biUnion_finset_le _ _).trans_eq (by simp [hV_fr]))
      (by positivity)
  · intro B hB x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    have hxV : dist x (enum i).val < rad (enum i).val := Metric.mem_ball.mp hx.1
    have hyV : dist (enum i).val y < rad (enum i).val := dist_comm y _ ▸ Metric.mem_ball.mp hy.1
    linarith [dist_triangle x (enum i).val y, (hex_r (enum i).val).choose_spec.1.2]

private lemma null_frontier_dynRef {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → X} (hf : Continuous f) {ν : Measure X}
    (hν : MeasurePreserving f ν ν) {P : Finpartition (Set.univ : Set X)}
    (hfr : ∀ B ∈ P.parts, ν (frontier B) = 0) :
    ∀ (q : ℕ) (D : Set X), D ∈ (P.dynamicalRefinement f q).parts → ν (frontier D) = 0
  | 0, _, hD => by
      rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD), frontier_univ,
        measure_empty]
  | q + 1, _, hD => by
      rw [Finpartition.dynamicalRefinement_succ] at hD
      obtain ⟨_, B, C, ⟨hB, _, hC⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD
      have hfr_pre : ν (frontier (f ⁻¹' C)) = 0 := le_antisymm
        ((measure_mono (hf.frontier_preimage_subset C)).trans_eq <|
          (hν.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans
            (null_frontier_dynRef hf hν hfr q C hC)) (by positivity)
      exact le_antisymm ((((measure_mono (frontier_inter_subset _ _)).trans
        (measure_union_le _ _)).trans (add_le_add (measure_mono Set.inter_subset_left)
          (measure_mono Set.inter_subset_right))).trans_eq (by rw [hfr B hB, hfr_pre, add_zero]))
        (by positivity)

private lemma block_subadditivity_entropy {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ B ∈ P.parts, MeasurableSet B) (σ : Measure X) [IsProbabilityMeasure σ]
    {q n : ℕ} (hq : 1 ≤ q) (hn : q ≤ n) (j : ℕ) (hj : j < q) :
    partitionEntropy σ (P.dynamicalRefinement f n) ≤
      (∑ l ∈ Finset.range ((n - j) / q),
        partitionEntropy (σ.map (f^[j + l * q])) (P.dynamicalRefinement f q)) +
        2 * (q : ℝ) * Real.log P.parts.card := by
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (k : ℕ),
      IsProbabilityMeasure (μ.map (f^[k])) := fun {μ} _ k ↦
    ⟨by rw [Measure.map_apply (hf.iterate k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas_d : ∀ m, ∀ D ∈ (P.dynamicalRefinement f m).parts, MeasurableSet D := fun m _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hf m
  have hsplit_le : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (a b : ℕ),
      partitionEntropy μ (P.dynamicalRefinement f (a + b)) ≤
        partitionEntropy μ (P.dynamicalRefinement f a) +
          partitionEntropy (μ.map (f^[a])) (P.dynamicalRefinement f b) := fun {μ} _ a b ↦ by
    have hmp : MeasurePreserving (f^[a]) μ (μ.map (f^[a])) := ⟨hf.iterate a, rfl⟩
    rw [Finpartition.dynamicalRefinement_add, ← hmp.partitionEntropy_preimage (hmeas_d b)]
    exact partitionEntropy_inf_le_add (hmeas_d a)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_d b) (hf.iterate a))
  have hblocks : ∀ m : ℕ, ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (P.dynamicalRefinement f (m * q)) ≤
        ∑ l ∈ Finset.range m,
          partitionEntropy (μ.map (f^[l * q])) (P.dynamicalRefinement f q) := by
    intro m; induction m with
    | zero => intro μ _; simp
    | succ m ih =>
      intro μ _
      have hprobq := isProb_map (μ := μ) q
      rw [show (m + 1) * q = q + m * q by ring]
      refine (hsplit_le q (m * q)).trans ((add_le_add le_rfl (@ih _ hprobq)).trans_eq ?_)
      rw [Finset.sum_range_succ']
      simp only [zero_mul, Function.iterate_zero, Measure.map_id, add_comm]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate q), ← Function.iterate_add,
        show l * q + q = (l + 1) * q by ring]
  let a : ℕ := (n - j) / q
  let r : ℕ := n - (j + a * q)
  have hjaq_le : j + a * q ≤ n := by
    have : a * q ≤ n - j := by rw [mul_comm]; exact Nat.mul_div_le (n - j) q
    omega
  have hr_lt : r < q := by
    have h1 : n - j < (a + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ (n - j) hq
    have h2 : (a + 1) * q = a * q + q := by ring
    omega
  have hprobj := isProb_map (μ := σ) j
  have hprobr := @isProb_map _ hprobj (a * q)
  have h1 : partitionEntropy σ (P.dynamicalRefinement f n) ≤
      partitionEntropy σ (P.dynamicalRefinement f j) +
        partitionEntropy (σ.map (f^[j])) (P.dynamicalRefinement f (a * q + r)) := by
    rw [show n = j + (a * q + r) by omega]; exact hsplit_le j (a * q + r)
  have h2 := @hsplit_le (σ.map (f^[j])) hprobj (a * q) r
  have h3 : partitionEntropy (σ.map (f^[j])) (P.dynamicalRefinement f (a * q)) ≤
      ∑ l ∈ Finset.range a,
        partitionEntropy (σ.map (f^[j + l * q])) (P.dynamicalRefinement f q) :=
    (@hblocks a (σ.map (f^[j])) hprobj).trans_eq <| Finset.sum_congr rfl fun l _ ↦ by
      rw [Measure.map_map (hf.iterate (l * q)) (hf.iterate j), ← Function.iterate_add,
        add_comm (l * q) j]
  have hj_bd : partitionEntropy σ (P.dynamicalRefinement f j) ≤
      (q : ℝ) * Real.log P.parts.card :=
    (partitionEntropy_dynamicalRefinement_le hf hP j σ).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (Real.log_natCast_nonneg _))
  have hr_bd : partitionEntropy ((σ.map (f^[j])).map (f^[a * q])) (P.dynamicalRefinement f r) ≤
      (q : ℝ) * Real.log P.parts.card :=
    (@partitionEntropy_dynamicalRefinement_le X _ f hf P hP r _ hprobr).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) (Real.log_natCast_nonneg _))
  linarith

private lemma partitionEntropy_uniformNet_eq_log {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ) {E : Finset X} {n : ℕ}
    (hE_pos : 0 < (E.card : ℝ))
    (hE_net : IsDynNetIn f (Set.univ : Set X) (metricEntourage δ) n E)
    {P : Finpartition (Set.univ : Set X)} (hP_meas : ∀ B ∈ P.parts, MeasurableSet B)
    (hP_diam : ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) :
    partitionEntropy (ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x)
      (P.dynamicalRefinement f n) = Real.log (E.card : ℝ) := by
  classical
  let σ : Measure X := ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x
  have hat_most_one : ∀ D ∈ (P.dynamicalRefinement f n).parts,
      ∀ x ∈ E, ∀ y ∈ E, x ∈ D → y ∈ D → x = y := by
    intro D hD x hx y hy hxD hyD; by_contra hne
    have _ : (metricEntourage (X := X) δ).IsRefl := ⟨fun _ ↦ by simp [hδ]⟩
    have hxy : x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball y := by
      simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
      intro k hk
      obtain ⟨B, hB, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk hD
      exact hP_diam B hB _ (hDB hyD) _ (hDB hxD)
    have hxx : x ∈ (dynEntourage f (metricEntourage δ) n).inv.ball x :=
      SetRel.rfl (dynEntourage f (metricEntourage δ) n)
    exact Set.disjoint_left.mp (hE_net.2 hx hy hne) hxx hxy
  have hσ_real : ∀ D ∈ (P.dynamicalRefinement f n).parts,
      σ.real D = (E.card : ℝ)⁻¹ * ∑ x ∈ E, if x ∈ D then (1 : ℝ) else 0 := fun D hD ↦ by
    have hDm : MeasurableSet D := P.measurableSet_of_mem_dynamicalRefinement hP_meas hf n hD
    rw [Measure.real]
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply' _ hDm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hE_pos.le)]
    congr 1; rw [ENNReal.toReal_sum (fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx])]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx]
  have hsup_n : (⋃ D ∈ (P.dynamicalRefinement f n).parts, D) = Set.univ := by
    simpa [sup_id_set_eq_sUnion] using (P.dynamicalRefinement f n).sup_parts
  have hex_atom : ∀ x : X, ∃ D ∈ (P.dynamicalRefinement f n).parts, x ∈ D := fun x ↦ by
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (hsup_n.symm ▸ Set.mem_univ x)
    exact ⟨D, hD, hxD⟩
  let atom : X → Set X := fun x ↦ (hex_atom x).choose
  have hatom_mem : ∀ x, atom x ∈ (P.dynamicalRefinement f n).parts :=
    fun x ↦ (hex_atom x).choose_spec.1
  have hatom_in : ∀ x, x ∈ atom x := fun x ↦ (hex_atom x).choose_spec.2
  have hatom_inj : Set.InjOn atom (E : Set X) := fun x hx y hy hxy ↦
    hat_most_one (atom x) (hatom_mem x) x hx y hy (hatom_in x) (hxy ▸ hatom_in y)
  have hσ_atom : ∀ x ∈ E, σ.real (atom x) = (E.card : ℝ)⁻¹ := fun x hx ↦ by
    rw [hσ_real (atom x) (hatom_mem x), Finset.sum_eq_single x]
    · simp [hatom_in x]
    · intro y hy hne
      simp [show y ∉ atom x from fun hyin ↦
        hne (hat_most_one (atom x) (hatom_mem x) y hy x hx hyin (hatom_in x))]
    · exact fun hnot ↦ False.elim (hnot hx)
  rw [partitionEntropy_def,
    ← Finset.sum_subset (Finset.image_subset_iff.mpr fun x _ ↦ hatom_mem x)]
  · rw [Finset.sum_image (fun x hx y hy hxy ↦ hatom_inj hx hy hxy),
      Finset.sum_congr rfl fun x hx ↦ congrArg Real.negMulLog (hσ_atom x hx),
      Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp [hE_pos.ne']
  · intro D hD hnot
    have hzero : σ.real D = 0 := by
      rw [hσ_real D hD, mul_eq_zero]
      refine Or.inr (Finset.sum_eq_zero fun x hx ↦ ?_)
      have hxnot : x ∉ D := fun hxD ↦ hnot (Finset.mem_image.mpr ⟨x, hx, by_contra fun hne ↦
        Set.disjoint_left.mp ((P.dynamicalRefinement f n).disjoint (hatom_mem x) hD hne)
          (hatom_in x) hxD⟩)
      simp [hxnot]
    rw [hzero, Real.negMulLog_zero]

/-- Misiurewicz averaged block-subadditivity inequality for empirical averages of any probability
measure `σ`. -/
private lemma partitionEntropy_div_le_empAvg {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ B ∈ P.parts, MeasurableSet B) (σ : Measure X) [IsProbabilityMeasure σ]
    {q n : ℕ} (hq : 1 ≤ q) (hn : q ≤ n) :
    partitionEntropy σ (P.dynamicalRefinement f n) / (n : ℝ) ≤
      partitionEntropy (ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, σ.map (f^[k]))
        (P.dynamicalRefinement f q) / (q : ℝ) +
        2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ) := by
  have isProb_map : ∀ k : ℕ, IsProbabilityMeasure (σ.map (f^[k])) := fun k ↦
    ⟨by rw [Measure.map_apply (hf.iterate k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hq.trans hn)
  let νn : Measure X := ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, σ.map (f^[k])
  have hsum_j : (q : ℝ) * partitionEntropy σ (P.dynamicalRefinement f n) ≤
      (∑ k ∈ Finset.range n, partitionEntropy (σ.map (f^[k])) (P.dynamicalRefinement f q)) +
        (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card) := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range q) ↦
      block_subadditivity_entropy hf hP σ hq hn j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    let S : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range q).sigma fun j ↦ Finset.range ((n - j) / q)
    let φidx : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ p.1 + p.2 * q
    have hφ_inj : Set.InjOn φidx (S : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hj₁ : p₁.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
      have hj₂ : p₂.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
      have hmod : p₁.1 = p₂.1 := by
        simpa [φidx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁,
          Nat.mod_eq_of_lt hj₂] using congrArg (· % q) heq
      exact Sigma.ext hmod (heq_of_eq <|
        Nat.eq_of_mul_eq_mul_right hq (by dsimp [φidx] at heq; omega))
    have hφ_sub : S.image φidx ⊆ Finset.range n := by
      intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hj : p.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hl : p.2 < (n - p.1) / q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
      have hmul : (p.2 + 1) * q ≤ n - p.1 :=
        (Nat.mul_le_mul_right q hl).trans (by rw [mul_comm]; exact Nat.mul_div_le (n - p.1) q)
      have h2 : (p.2 + 1) * q = p.2 * q + q := by ring
      rw [Finset.mem_range]; dsimp [φidx]; omega
    rw [show ∑ j ∈ Finset.range q, ∑ l ∈ Finset.range ((n - j) / q),
        partitionEntropy (σ.map (f^[j + l * q])) (P.dynamicalRefinement f q) =
        ∑ p ∈ S, partitionEntropy (σ.map (f^[φidx p])) (P.dynamicalRefinement f q)
        from Finset.sum_sigma' ..,
      ← Finset.sum_image
        (f := fun k ↦ partitionEntropy (σ.map (f^[k])) (P.dynamicalRefinement f q))
        (fun p₁ h₁ p₂ h₂ heq ↦ hφ_inj h₁ h₂ heq)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun k _ _ ↦
      @partitionEntropy_nonneg X _ _ (isProb_map k) _
  have hconc : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      partitionEntropy (σ.map (f^[k])) (P.dynamicalRefinement f q) ≤
      partitionEntropy νn (P.dynamicalRefinement f q) := by
    simp_rw [partitionEntropy_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have havg : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (σ.map (f^[k])).real D = νn.real D := by
      rw [Measure.real]
      simp only [νn, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
      congr 1; refine (ENNReal.toReal_sum fun k _ ↦ ?_).symm
      have _ := isProb_map k; exact measure_ne_top _ D
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.range n)
      (w := fun _ ↦ (n : ℝ)⁻¹) (p := fun k ↦ (σ.map (f^[k])).real D)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen; rwa [havg] at hjensen
  have hmul1 : (n : ℝ)⁻¹ * ((q : ℝ) * partitionEntropy σ (P.dynamicalRefinement f n)) ≤
      partitionEntropy νn (P.dynamicalRefinement f q) +
        (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hn_pos.le)
    rw [mul_add] at h
    have hlast : (n : ℝ)⁻¹ * ((q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card)) =
        (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ)) := by ring
    linarith
  have hdivq := div_le_div_of_nonneg_right hmul1 hq_pos.le
  have hL : (n : ℝ)⁻¹ * ((q : ℝ) * partitionEntropy σ (P.dynamicalRefinement f n)) / (q : ℝ) =
      partitionEntropy σ (P.dynamicalRefinement f n) / (n : ℝ) := by
    field_simp [hn_pos.ne', hq_pos.ne']
  have hR : (partitionEntropy νn (P.dynamicalRefinement f q) +
      (q : ℝ) * (2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ))) / (q : ℝ) =
      partitionEntropy νn (P.dynamicalRefinement f q) / (q : ℝ) +
        2 * (q : ℝ) * Real.log P.parts.card / (n : ℝ) := by field_simp [hq_pos.ne']
  linarith

private lemma measurePreserving_of_empAvg_mapClusterPt
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {f : X → X} (hf : Continuous f) {σ : ℕ → Measure X}
    (hσ : ∀ n, IsProbabilityMeasure (σ n)) {ns : ℕ → ℕ} (hns_ge1 : ∀ i, 1 ≤ ns i)
    (hns_top : Tendsto ns atTop atTop) {νProb : ℕ → ProbabilityMeasure X}
    (hν_def : ∀ {n : ℕ}, 1 ≤ n →
      (νProb n : Measure X) = ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (σ n).map (f^[k]))
    {νP : ProbabilityMeasure X} (hcluster : MapClusterPt νP atTop (fun i ↦ νProb (ns i)))
    [(νP : Measure X).Regular] [((νP : Measure X).map f).Regular] :
    MeasurePreserving f (νP : Measure X) (νP : Measure X) := by
  let ν : Measure X := (νP : Measure X)
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (k : ℕ),
      IsProbabilityMeasure (μ.map (f^[k])) := fun {μ} _ k ↦
    ⟨by rw [Measure.map_apply (hf.iterate k).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hint_ν : ∀ {n : ℕ}, 1 ≤ n → ∀ (g : X → ℝ), Continuous g →
      ∫ x, g x ∂(νProb n : Measure X) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ x, g (f^[k] x) ∂(σ n) := by
    intro n hn g hg
    rw [hν_def hn, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),
      smul_eq_mul, integral_finsetSum_measure fun k _ ↦ by
        have _ := @isProb_map (σ n) (hσ n) k
        exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦
      integral_map (hf.iterate k).measurable.aemeasurable hg.aestronglyMeasurable
  refine ⟨hf.measurable, ?_⟩
  have _ : IsProbabilityMeasure (ν.map f) := isProb_map 1
  refine eq_of_regular_forall_integral_continuousMap_eq fun g ↦ ?_
  rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
  let gb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact g
  change ∫ y, (gb ∘ f) y ∂νP = ∫ y, gb y ∂νP
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hcluster (g := gb) ?_
  refine squeeze_zero_norm (a := fun i ↦ 2 * ‖gb‖ / (ns i : ℝ)) (fun i ↦ ?_)
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_top)
  rw [Real.norm_eq_abs]
  change |(∫ y, (gb ∘ f) y ∂(νProb (ns i) : Measure X)) - ∫ y, gb y ∂(νProb (ns i) : Measure X)| ≤
    2 * ‖gb‖ / (ns i : ℝ)
  rw [hint_ν (hns_ge1 i) (gb ∘ f) (gb.continuous.comp hf), hint_ν (hns_ge1 i) gb gb.continuous,
    ← mul_sub, ← Finset.sum_sub_distrib]
  dsimp only [Function.comp_apply]
  have hstep_s : ∀ k, (∫ x, gb (f (f^[k] x)) ∂(σ (ns i))) =
      ∫ x, gb (f^[k + 1] x) ∂(σ (ns i)) := fun k ↦ by
    congr 1; ext x; rw [Function.iterate_succ_apply']
  simp_rw [hstep_s]
  rw [Finset.sum_range_sub (fun k ↦ ∫ x, gb (f^[k] x) ∂(σ (ns i))) (ns i),
    abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hbd : ∀ k : ℕ, |∫ x, gb (f^[k] x) ∂(σ (ns i))| ≤ ‖gb‖ := fun k ↦ by
    have _ := hσ (ns i)
    have hcont : Continuous (fun x ↦ gb (f^[k] x)) := gb.continuous.comp (hf.iterate k)
    calc |∫ x, gb (f^[k] x) ∂(σ (ns i))|
        ≤ ∫ x, |gb (f^[k] x)| ∂(σ (ns i)) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖gb‖ ∂(σ (ns i)) := integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).abs
          (integrable_const _) fun x ↦ (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _
      _ = ‖gb‖ := by simp
  linarith [abs_sub (∫ x, gb (f^[ns i] x) ∂(σ (ns i))) (∫ x, gb (f^[0] x) ∂(σ (ns i))),
    hbd (ns i), hbd 0]

/-- **Misiurewicz Lower Variational Bound (compact metric spaces, allowing infinite entropy)**:
for any continuous map `f : X → X` on a compact nonempty Borel metric space `X` and any real
`α < h_top(f, X)` (even when `h_top(f, X) = ⊤`), there exists an `f`-invariant Borel probability
measure `ν` satisfying `ENNReal.ofReal α ≤ kolmogorovSinaiEntropy f ν`. -/
theorem exists_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {α : ℝ}
    (hα : (α : EReal) < coverEntropy f (Set.univ : Set X)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving f ν ν ∧
      ENNReal.ofReal α ≤ kolmogorovSinaiEntropy f ν := by
  classical
  rw [coverEntropy_eq_iSup_netEntropyEntourage] at hα
  obtain ⟨U, hU_lt⟩ := lt_iSup_iff.mp hα
  obtain ⟨hU, hU_lt'⟩ := lt_iSup_iff.mp hU_lt
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
  have hδ_mem : metricEntourage (X := X) δ ∈ 𝓤 X :=
    Metric.mem_uniformity_dist.mpr ⟨δ, hδ, fun {_ _} h ↦ h⟩
  have hnet_gt : (α : EReal) < netEntropyEntourage f (Set.univ : Set X) (metricEntourage δ) :=
    hU_lt'.trans_le (netEntropyEntourage_antitone f Set.univ fun _ hp ↦ hδU hp)
  have hnet_lt_top : netEntropyEntourage f (Set.univ : Set X) (metricEntourage δ) < ⊤ :=
    (netEntropyEntourage_le_coverEntropyEntourage f Set.univ).trans_lt
      (coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ f _) hδ_mem)
  set β : ℝ := (netEntropyEntourage f (Set.univ : Set X) (metricEntourage δ)).toReal
  have hβ_coe : (β : EReal) = netEntropyEntourage f (Set.univ : Set X) (metricEntourage δ) :=
    EReal.coe_toReal hnet_lt_top.ne ((EReal.bot_lt_coe α).trans hnet_gt).ne'
  have hα_lt_β : α < β := EReal.coe_lt_coe_iff.mp (hnet_gt.trans_eq hβ_coe.symm)
  have hex_E : ∀ n : ℕ, ∃ E : Finset X,
      IsDynNetIn f (Set.univ : Set X) (metricEntourage δ) n (E : Set X) ∧
      (E.card : ℕ∞) = netMaxcard f (Set.univ : Set X) (metricEntourage δ) n := fun n ↦
    (netMaxcard_finite_iff f Set.univ (metricEntourage δ) n).mp
      ((netMaxcard_le_coverMincard f Set.univ n).trans_lt
        (coverMincard_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ f _) hδ_mem n))
  let E : ℕ → Finset X := fun n ↦ (hex_E n).choose
  have hE_net : ∀ n, IsDynNetIn f Set.univ (metricEntourage δ) n (E n : Set X) :=
    fun n ↦ (hex_E n).choose_spec.1
  have hE_card : ∀ n, ((E n).card : ℕ∞) = netMaxcard f Set.univ (metricEntourage δ) n :=
    fun n ↦ (hex_E n).choose_spec.2
  have hE_pos : ∀ n, 0 < ((E n).card : ℝ) := fun n ↦ Nat.cast_pos.mpr <| by
    have h1 : (1 : ℕ∞) ≤ ((E n).card : ℕ∞) := (hE_card n).symm ▸
      (one_le_netMaxcard_iff f Set.univ (metricEntourage δ) n).mpr Set.univ_nonempty
    exact_mod_cast h1
  have hcard_expGrowth : expGrowthSup (fun n ↦ ((E n).card : ℝ≥0∞)) = (β : EReal) := by
    rw [hβ_coe, netEntropyEntourage]; congr 1; ext n; rw [← hE_card n]; simp
  let σ : ℕ → Measure X := fun n ↦
    ENNReal.ofReal (((E n).card : ℝ)⁻¹) • ∑ x ∈ E n, Measure.dirac x
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦ ⟨by
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hE_pos n).le),
      inv_mul_cancel₀ (hE_pos n).ne', ENNReal.ofReal_one]⟩
  let νSeq : ℕ → Measure X := fun n ↦
    if n = 0 then σ 0
    else ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (σ n).map (f^[k])
  have hνSeq_prob : ∀ n, IsProbabilityMeasure (νSeq n) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [νSeq, hn, ↓reduceIte]; exact hσ_prob 0
    · refine ⟨?_⟩
      simp only [νSeq, hn, ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      have hmap1 : ∀ k ∈ Finset.range n, ((σ n).map (f^[k])) Set.univ = 1 := fun k _ ↦ by
        have _ := hσ_prob n
        rw [Measure.map_apply (hf.iterate k).measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Finset.sum_congr rfl hmap1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  let νProb : ℕ → ProbabilityMeasure X := fun n ↦ ⟨νSeq n, hνSeq_prob n⟩
  have hfreq_step : ∀ (N i : ℕ), ∃ n ≥ N, 1 ≤ n ∧
      β - 1 / ((i : ℝ) + 1) ≤ Real.log ((E n).card : ℝ) / (n : ℝ) := fun N i ↦ by
    have hlt : ((β - 1 / ((i : ℝ) + 1) : ℝ) : EReal) <
        expGrowthSup (fun n ↦ ((E n).card : ℝ≥0∞)) := by
      rw [hcard_expGrowth, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    obtain ⟨n, hn_ge, hn_exp⟩ := Filter.frequently_atTop.mp (frequently_exp_le hlt) (max N 1)
    have hn1 : 1 ≤ n := le_of_max_le_right hn_ge
    refine ⟨n, le_of_max_le_left hn_ge, hn1, ?_⟩
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_natCast] at hn_exp
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn1),
      ← Real.log_exp ((β - 1 / ((i : ℝ) + 1)) * (n : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) ((ENNReal.ofReal_le_ofReal_iff (hE_pos n).le).mp hn_exp)
  let nsAux : ℕ → {n : ℕ // 1 ≤ n} := fun i ↦
    Nat.rec ⟨(hfreq_step 1 0).choose, (hfreq_step 1 0).choose_spec.2.1⟩
      (fun k prev ↦ ⟨(hfreq_step (prev.val + 1) (k + 1)).choose,
        (hfreq_step (prev.val + 1) (k + 1)).choose_spec.2.1⟩) i
  let ns : ℕ → ℕ := fun i ↦ (nsAux i).val
  have hns_ge1 : ∀ i : ℕ, 1 ≤ ns i := fun i ↦ (nsAux i).property
  have hns_tendsto : Tendsto ns atTop atTop := (strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.1).tendsto_atTop
  have hns_lb : ∀ i : ℕ,
      β - 1 / ((i : ℝ) + 1) ≤ Real.log ((E (ns i)).card : ℝ) / (ns i : ℝ) := by
    intro i; cases i with
    | zero => exact (hfreq_step 1 0).choose_spec.2.2
    | succ k => exact (hfreq_step ((nsAux k).val + 1) (k + 1)).choose_spec.2.2
  obtain ⟨νP, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun i ↦ νProb (ns i)) (f := atTop) (by simp)
  obtain ⟨𝒰, h𝒰_le, h𝒰_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let ν : Measure X := (νP : Measure X)
  have _ : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_inv : MeasurePreserving f ν ν :=
    measurePreserving_of_empAvg_mapClusterPt hf hσ_prob hns_ge1 hns_tendsto
      (fun {n} hn ↦ by
        have hn0 : n ≠ 0 := by omega
        change νSeq n = _; simp only [νSeq, hn0, ↓reduceIte]) hcluster
  obtain ⟨P, hP_meas, hP_fr, hP_diam⟩ := exists_null_frontier_partition_metric ν hδ
  have hq_bound : ∀ q : ℕ, 1 ≤ q →
      β ≤ partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ) := by
    intro q hq
    have hH_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) (P.dynamicalRefinement f q))
        𝒰 (𝓝 (partitionEntropy ν (P.dynamicalRefinement f q))) := by
      simp_rw [partitionEntropy_def]
      refine tendsto_finsetSum _ fun D hD ↦ ?_
      have hfrD : νP (frontier D) = 0 := NNReal.eq <| by
        change ((ν (frontier D)).toNNReal : ℝ) = 0
        rw [null_frontier_dynRef hf hν_inv hP_fr q D hD]; simp
      have hreal_lim' : Tendsto (fun i ↦ ((νProb (ns i) D : ℝ≥0) : ℝ))
          𝒰 (𝓝 ((νP D : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.tendsto _).comp
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h𝒰_lim hfrD)
      exact (Real.continuous_negMulLog.tendsto _).comp (by exact hreal_lim')
    have hrhs_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) (P.dynamicalRefinement f q) / (q : ℝ) +
          2 * (q : ℝ) * Real.log P.parts.card / (ns i : ℝ))
        𝒰 (𝓝 (partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ))) := by
      simpa using (hH_tendsto.div_const (q : ℝ)).add
        (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_tendsto).mono_left
          h𝒰_le)
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hev_lb : ∀ᶠ i in (𝒰 : Filter ℕ),
        β - γ ≤ Real.log ((E (ns i)).card : ℝ) / (ns i : ℝ) := h𝒰_le <| by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hγ)]
        with i hi; linarith [hns_lb i]
    have hle_lim : β - γ ≤ partitionEntropy ν (P.dynamicalRefinement f q) / (q : ℝ) :=
      ge_of_tendsto hrhs_tendsto <| by
        filter_upwards [hev_lb, h𝒰_le (hns_tendsto.eventually (eventually_ge_atTop q))]
          with i hlb hqi
        have hstep := @partitionEntropy_div_le_empAvg X _ f hf.measurable P hP_meas
          (σ (ns i)) (hσ_prob (ns i)) q (ns i) hq hqi
        have hn0 : ns i ≠ 0 := by omega
        rw [partitionEntropy_uniformNet_eq_log hf.measurable hδ (hE_pos (ns i)) (hE_net (ns i))
          hP_meas hP_diam] at hstep
        simpa only [νSeq, hn0, ↓reduceIte] using hlb.trans hstep
    linarith
  have hβ_le_dyn : β ≤ dynamicalPartitionEntropy f ν P := ge_of_tendsto
    (hν_inv.tendsto_partitionEntropy_div hP_meas) ((eventually_ge_atTop 1).mono hq_bound)
  refine ⟨ν, inferInstance, hν_inv, (ENNReal.ofReal_le_ofReal (hα_lt_β.le.trans hβ_le_dyn)).trans
    ?_⟩
  rw [kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
    ENNReal.ofReal (dynamicalPartitionEntropy f ν P₁)) P hP_meas

end MetricLowerBound

/-! ### Part 3: Goodman Lower Bound and Compact Hausdorff Variational Principle -/

section CompactHausdorffVariationalPrinciple

private lemma exists_continuous_fin_separating_entourage
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ (m : ℕ) (g : X → Fin m → Set.Icc (0 : ℝ) 1),
      Continuous g ∧ ∀ x y : X, dist (g x) (g y) < 1 / 2 → (x, y) ∈ U := by
  classical
  obtain ⟨V, hV, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets hU
  let VR : SetRel X X := V
  have hury : ∀ x : X, ∃ φ : C(X, ℝ), φ x = 0 ∧
      (∀ y ∈ (interior (VR.ball x))ᶜ, φ y = 1) ∧ ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hx_int : x ∈ interior (VR.ball x) :=
      mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds x hV)
    obtain ⟨φ, h0, h1, hIcc⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
      isOpen_interior.isClosed_compl
      (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hx_int))
    exact ⟨φ, h0 rfl, fun y hy ↦ h1 hy, hIcc⟩
  let φ : X → C(X, ℝ) := fun x ↦ (hury x).choose
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ {y : X | φ x y < 1 / 2})
    (fun x ↦ isOpen_lt (φ x).continuous continuous_const)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by
      change φ x x < 1 / 2; rw [show φ x x = 0 from (hury x).choose_spec.1]; norm_num⟩)
  let m : ℕ := F.card
  let enum : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let g : X → Fin m → Set.Icc (0 : ℝ) 1 :=
    fun y i ↦ ⟨φ (enum i).val y, (hury (enum i).val).choose_spec.2.2 y⟩
  refine ⟨m, g, continuous_pi fun i ↦ (φ (enum i).val).continuous.subtype_mk _, fun y z hyz ↦ ?_⟩
  obtain ⟨c, hcF, hyc⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ y))
  let i : Fin m := enum.symm ⟨c, hcF⟩
  have hdist_i : |φ c y - φ c z| < 1 / 2 := by
    have h1 : dist (g y i) (g z i) < 1 / 2 := (dist_pi_lt_iff (by norm_num)).mp hyz i
    simpa [g, i, Subtype.dist_eq, Real.dist_eq] using h1
  have hy_lt : φ c y < 1 / 2 := hyc
  have hz_lt : φ c z < 1 := by linarith [(abs_lt.mp hdist_i).1, hy_lt]
  have hball : ∀ w, φ c w < 1 → (c, w) ∈ VR := fun w hw ↦ by
    have h1 : w ∈ interior (VR.ball c) :=
      by_contra fun hnot ↦ by linarith [(hury c).choose_spec.2.1 w hnot]
    exact SetRel.symm VR (SetRel.mem_ball.mp (interior_subset h1))
  exact hVV ⟨c, SetRel.symm VR (hball y (by linarith)), hball z hz_lt⟩

private lemma exists_positive_norm_le_one_extension
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (qC : C(X, Y)) (hq_surj : Surjective qC) (νbar : Measure Y) [IsProbabilityMeasure νbar] :
    ∃ L₀ : StrongDual ℝ C(X, ℝ), ‖L₀‖ ≤ 1 ∧ L₀ 1 = 1 ∧
      (∀ φ : C(X, ℝ), 0 ≤ φ → 0 ≤ L₀ φ) ∧
      (∀ ψ : C(Y, ℝ), L₀ (ψ.comp qC) = ∫ y, ψ y ∂νbar) := by
  classical
  let pull : C(Y, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun ψ ↦ ψ.comp qC, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnorm_pull : ∀ ψ : C(Y, ℝ), ‖pull ψ‖ = ‖ψ‖ := fun ψ ↦ le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg ψ)).mpr fun x ↦ ψ.norm_coe_le_norm (qC x))
    ((ContinuousMap.norm_le _ (norm_nonneg (pull ψ))).mpr fun y ↦ by
      obtain ⟨x, rfl⟩ := hq_surj y; exact (pull ψ).norm_coe_le_norm x)
  have hpull_inj : Injective pull := fun _ _ h ↦ by
    ext y; obtain ⟨x, rfl⟩ := hq_surj y; exact DFunLike.congr_fun h x
  let E : Submodule ℝ C(X, ℝ) := LinearMap.range pull
  let pre : E → C(Y, ℝ) := fun φ ↦ φ.property.choose
  have hpre_eq : ∀ φ : E, pull (pre φ) = φ.val := fun φ ↦ φ.property.choose_spec
  have hpre_pull : ∀ ψ : C(Y, ℝ), pre ⟨pull ψ, ⟨ψ, rfl⟩⟩ = ψ := fun ψ ↦
    hpull_inj (hpre_eq ⟨pull ψ, ⟨ψ, rfl⟩⟩)
  let Λ₀_lin : E →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ y, pre φ y ∂νbar
      map_add' := fun φ₁ φ₂ ↦ by
        rw [show pre (φ₁ + φ₂) = pre φ₁ + pre φ₂ from hpull_inj (by
          rw [hpre_eq, map_add, hpre_eq, hpre_eq]; rfl)]
        exact integral_add (integrable_continuousMap _) (integrable_continuousMap _)
      map_smul' := fun c φ ↦ by
        rw [show pre (c • φ) = c • pre φ from hpull_inj (by
          rw [hpre_eq, map_smul, hpre_eq]; rfl), RingHom.id_apply]
        exact integral_smul c (pre φ) }
  have hΛ₀_bd : ∀ φ : E, ‖Λ₀_lin φ‖ ≤ 1 * ‖φ‖ := fun φ ↦ by
    rw [one_mul, Real.norm_eq_abs]; change |∫ y, pre φ y ∂νbar| ≤ ‖φ‖
    calc |∫ y, pre φ y ∂νbar| ≤ ∫ y, |pre φ y| ∂νbar := abs_integral_le_integral_abs
      _ ≤ ∫ _y, ‖pre φ‖ ∂νbar := integral_mono (integrable_continuousMap _).abs
          (integrable_const _) fun y ↦ (Real.norm_eq_abs _).symm ▸ (pre φ).norm_coe_le_norm y
      _ = ‖φ‖ := by simp [← hnorm_pull (pre φ), hpre_eq φ]
  obtain ⟨L₀, hL₀_ext, hL₀_norm⟩ := exists_extension_norm_eq E (Λ₀_lin.mkContinuous 1 hΛ₀_bd)
  have hL₀_norm_le : ‖L₀‖ ≤ 1 :=
    hL₀_norm.le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hL₀_pull : ∀ ψ : C(Y, ℝ), L₀ (ψ.comp qC) = ∫ y, ψ y ∂νbar := fun ψ ↦ by
    change L₀ (pull ψ) = ∫ y, ψ y ∂νbar
    simpa [Λ₀_lin, hpre_pull] using hL₀_ext ⟨pull ψ, ⟨ψ, rfl⟩⟩
  have hL₀_one : L₀ 1 = 1 := by simpa using hL₀_pull 1
  refine ⟨L₀, hL₀_norm_le, hL₀_one, fun φ hφ ↦ ?_, hL₀_pull⟩
  have hsub : ‖‖φ‖ • (1 : C(X, ℝ)) - φ‖ ≤ ‖φ‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun x ↦ by
      rw [Real.norm_eq_abs, sub_apply, smul_apply,
        one_apply, smul_eq_mul, mul_one, abs_le]
      have hx0 : 0 ≤ φ x := hφ x
      have hxM : φ x ≤ ‖φ‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ φ.norm_coe_le_norm x)
      constructor <;> linarith
  have hle : L₀ (‖φ‖ • (1 : C(X, ℝ)) - φ) ≤ ‖φ‖ :=
    (le_abs_self _).trans <| ((Real.norm_eq_abs _).symm.trans_le (L₀.le_opNorm _)).trans
      ((mul_le_mul hL₀_norm_le hsub (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [map_sub, map_smul, hL₀_one, smul_eq_mul, mul_one] at hle; linarith

/-- Lifting a regular invariant Borel probability measure along a continuous surjection between
compact Hausdorff spaces (`Hahn–Banach` + Cesàro averages + `Banach–Alaoglu` + `RMK`). -/
private lemma exists_regular_measurePreserving_map_eq
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X → X} (hf : Continuous f) {σ : Y → Y} (hσ : Continuous σ)
    {q : X → Y} (hq_cont : Continuous q) (hq_surj : Surjective q) (hconj : Semiconj q f σ)
    {νbar : Measure Y} [IsProbabilityMeasure νbar] [νbar.Regular]
    (hνbar : MeasurePreserving σ νbar νbar) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ MeasurePreserving f ν ν ∧
      ν.map q = νbar := by
  let qC : C(X, Y) := ⟨q, hq_cont⟩
  let fC : C(X, X) := ⟨f, hf⟩
  let pull : C(Y, ℝ) → C(X, ℝ) := fun ψ ↦ ψ.comp qC
  obtain ⟨L₀, hL₀_norm_le, hL₀_one, hL₀_pos, hL₀_pull⟩ :=
    exists_positive_norm_le_one_extension qC hq_surj νbar
  have hL₀_iter_bd : ∀ (k : ℕ) (φ : C(X, ℝ)),
      |L₀ (φ.comp ⟨f^[k], hf.iterate k⟩)| ≤ ‖φ‖ := fun k φ ↦
    ((Real.norm_eq_abs _).symm.trans_le (L₀.le_opNorm _)).trans
      ((mul_le_mul hL₀_norm_le ((ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun x ↦
        φ.norm_coe_le_norm (f^[k] x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let compIterLin : ℕ → C(X, ℝ) →ₗ[ℝ] C(X, ℝ) := fun k ↦
    { toFun := fun φ ↦ φ.comp ⟨f^[k], hf.iterate k⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let compIter : ℕ → C(X, ℝ) →L[ℝ] C(X, ℝ) := fun k ↦
    (compIterLin k).mkContinuous 1 fun φ ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun x ↦
        φ.norm_coe_le_norm (f^[k] x)
  let LStrong : ℕ → StrongDual ℝ C(X, ℝ) := fun n ↦
    (((n + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), L₀.comp (compIter k)
  have hLS_apply : ∀ n φ, LStrong n φ = (((n + 1 : ℕ) : ℝ)⁻¹) *
      ∑ k ∈ Finset.range (n + 1), L₀ (φ.comp ⟨f^[k], hf.iterate k⟩) := by
    intro n φ; simp [LStrong, compIter, compIterLin, smul_eq_mul]
  have hLS_norm : ∀ n, ‖LStrong n‖ ≤ 1 := fun n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [one_mul, hLS_apply, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
      calc (((n + 1 : ℕ) : ℝ)⁻¹) *
            |∑ k ∈ Finset.range (n + 1), L₀ (φ.comp ⟨f^[k], hf.iterate k⟩)|
          ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ _k ∈ Finset.range (n + 1), ‖φ‖ :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
              (Finset.sum_le_sum fun k _ ↦ hL₀_iter_bd k φ)) (inv_nonneg.mpr hn_pos.le)
        _ = ‖φ‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
  obtain ⟨L, _, hcluster⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).exists_mapClusterPt
      (u := fun n ↦ StrongDual.toWeakDual (LStrong n)) (f := atTop)
      (Filter.tendsto_principal.mpr <| Eventually.of_forall fun n ↦ by
        change LStrong n ∈ Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1
        rw [Metric.mem_closedBall, dist_zero_right]; exact hLS_norm n)
  obtain ⟨𝒰, h𝒰_le, h𝒰_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have heval_lim : ∀ φ : C(X, ℝ), Tendsto (fun n ↦ LStrong n φ) 𝒰 (𝓝 (L φ)) :=
    fun φ ↦ ((WeakDual.continuous_eval continuous_id φ).tendsto L).comp h𝒰_lim
  have hL_one : L 1 = 1 := tendsto_nhds_unique (heval_lim 1) <| by
    have hconst : ∀ n, LStrong n 1 = 1 := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [hLS_apply]
      have h1 : ∀ k ∈ Finset.range (n + 1),
          L₀ ((1 : C(X, ℝ)).comp ⟨f^[k], hf.iterate k⟩) = 1 := fun k _ ↦ by
        convert hL₀_one; ext x; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn_pos.ne']
    simp [hconst]
  have hL_pos : ∀ φ : C(X, ℝ), 0 ≤ φ → 0 ≤ L φ := fun φ hφ ↦
    ge_of_tendsto (heval_lim φ) (Eventually.of_forall fun n ↦ by
      rw [hLS_apply]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ hL₀_pos _ fun x ↦ hφ (f^[k] x)))
  have hL_pull : ∀ ψ : C(Y, ℝ), L (pull ψ) = ∫ y, ψ y ∂νbar := fun ψ ↦
    tendsto_nhds_unique (heval_lim (pull ψ)) <| by
      have hconst : ∀ n, LStrong n (pull ψ) = ∫ y, ψ y ∂νbar := fun n ↦ by
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        rw [hLS_apply]
        have hterm : ∀ k ∈ Finset.range (n + 1),
            L₀ ((pull ψ).comp ⟨f^[k], hf.iterate k⟩) = ∫ y, ψ y ∂νbar := fun k _ ↦ by
          have heq : (pull ψ).comp ⟨f^[k], hf.iterate k⟩ =
              pull (ψ.comp ⟨σ^[k], hσ.iterate k⟩) := by
            ext x; exact congrArg ψ (hconj.iterate_right k x)
          rw [heq, hL₀_pull]
          calc ∫ y, ψ (σ^[k] y) ∂νbar = ∫ y, ψ y ∂(νbar.map (σ^[k])) :=
                (integral_map (hσ.iterate k).measurable.aemeasurable
                  ψ.continuous.aestronglyMeasurable).symm
            _ = ∫ y, ψ y ∂νbar := by rw [(hνbar.iterate k).map_eq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']
      simp [hconst]
  have hL_inv : ∀ φ : C(X, ℝ), L (ContinuousMap.koopman fC φ) = L φ := fun φ ↦
    sub_eq_zero.mp <| tendsto_nhds_unique ((heval_lim _).sub (heval_lim φ)) <|
      (squeeze_zero_norm (a := fun n ↦ 2 * ‖φ‖ / ((n + 1 : ℕ) : ℝ)) (fun n ↦ by
        rw [Real.norm_eq_abs, hLS_apply, hLS_apply, ← mul_sub, ← Finset.sum_sub_distrib]
        have hstep_k : ∀ k, (ContinuousMap.koopman fC φ).comp ⟨f^[k], hf.iterate k⟩ =
            φ.comp ⟨f^[k + 1], hf.iterate (k + 1)⟩ := fun k ↦ by
          ext x
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.koopman_apply,
            fC, Function.iterate_succ_apply']
        simp_rw [hstep_k]
        rw [Finset.sum_range_sub (fun k ↦ L₀ (φ.comp ⟨f^[k], hf.iterate k⟩)) (n + 1),
          abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith [abs_sub (L₀ (φ.comp ⟨f^[n + 1], hf.iterate (n + 1)⟩))
            (L₀ (φ.comp ⟨f^[0], hf.iterate 0⟩)),
          hL₀_iter_bd (n + 1) φ, hL₀_iter_bd 0 φ])
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1))).mono_left h𝒰_le
  let Lpos : C(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (WeakDual.toStrongDual L).toLinearMap hL_pos
  have hLpos_inv : PositiveLinearMap.IsInvariantState (ContinuousMap.koopman fC) 1 Lpos := by
    rw [PositiveLinearMap.isInvariantState_iff]
    exact ⟨hL_one, by ext φ; exact hL_inv φ⟩
  obtain ⟨ν, ⟨hν_mp, hν_reg, hν_prob, hν_int⟩, _⟩ :=
    existsUnique_regular_measurePreserving_isProbabilityMeasure_of_isInvariantState fC hLpos_inv
  have _ : (ν.map q).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous hq_cont
  have _ : IsProbabilityMeasure (ν.map q) :=
    ⟨by rw [Measure.map_apply hq_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      @measure_univ _ _ ν hν_prob]⟩
  have hmap_eq : ν.map q = νbar := eq_of_regular_forall_integral_continuousMap_eq fun ψ ↦ by
    rw [integral_map hq_cont.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact (hν_int (pull ψ)).trans (hL_pull ψ)
  exact ⟨ν, hν_prob, hν_reg, hν_mp, hmap_eq⟩

/-- **Goodman Lower Variational Bound (compact Hausdorff spaces)**: for any continuous map
`f : X → X` on a compact Hausdorff nonempty uniform Borel space `X` and real `α < h_top(f, X)`
(including when `h_top(f, X) = ⊤`), there exists a regular `f`-invariant Borel probability measure
`ν` satisfying `ENNReal.ofReal α ≤ kolmogorovSinaiEntropy f ν`. -/
theorem exists_regular_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) {α : ℝ}
    (hα : (α : EReal) < coverEntropy f (Set.univ : Set X)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ MeasurePreserving f ν ν ∧
      ENNReal.ofReal α ≤ kolmogorovSinaiEntropy f ν := by
  classical
  obtain ⟨U, hU_lt⟩ := lt_iSup_iff.mp hα
  obtain ⟨hU, hU_lt'⟩ := lt_iSup_iff.mp hU_lt
  obtain ⟨m, g, hg_cont, hg_sep⟩ := exists_continuous_fin_separating_entourage hU
  let Z := ℕ → Fin m → Set.Icc (0 : ℝ) 1
  let q₀ : X → Z := fun x k ↦ g (f^[k] x)
  have hq₀_cont : Continuous q₀ := continuous_pi fun k ↦ hg_cont.comp (hf.iterate k)
  let Y := Set.range q₀
  have _ : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range hq₀_cont)
  have _ : Nonempty Y := ⟨⟨q₀ (Classical.arbitrary X), Set.mem_range_self _⟩⟩
  let q : X → Y := fun x ↦ ⟨q₀ x, Set.mem_range_self x⟩
  have hq_cont : Continuous q := hq₀_cont.subtype_mk _
  have hq_surj : Surjective q := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let shiftZ : Z → Z := fun z k ↦ z (k + 1)
  have hshiftZ_cont : Continuous shiftZ := continuous_pi fun k ↦ continuous_apply (k + 1)
  let σ : Y → Y := fun y ↦ ⟨shiftZ y.val, by
    obtain ⟨x, hx⟩ := y.property; refine ⟨f x, ?_⟩
    ext k i; simp [shiftZ, q₀, ← hx, Function.iterate_succ_apply]⟩
  have hσ_cont : Continuous σ := (hshiftZ_cont.comp continuous_subtypeVal).subtype_mk _
  have hconj : Semiconj q f σ := fun x ↦
    Subtype.ext (funext fun k ↦ by simp [q, σ, shiftZ, q₀, Function.iterate_succ_apply])
  let _ : MetricSpace Y := UniformSpace.metricSpace Y
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have hα_lt_σ : (α : EReal) < coverEntropy σ (Set.univ : Set Y) := by
    let proj0 : Y → Fin m → Set.Icc (0 : ℝ) 1 := fun y ↦ y.val 0
    have hproj0_uc : UniformContinuous proj0 := CompactSpace.uniformContinuous_of_continuous
      ((continuous_apply 0).comp continuous_subtypeVal)
    let VY : SetRel Y Y := Prod.map proj0 proj0 ⁻¹' metricEntourage (1 / 4)
    have _ : VY.IsSymm := ⟨fun _ _ h ↦ by simpa [VY, dist_comm] using h⟩
    have hVY_mem : VY ∈ 𝓤 Y :=
      hproj0_uc (Metric.mem_uniformity_dist.mpr ⟨1 / 4, by norm_num, fun {_ _} h ↦ h⟩)
    have hpre_sub : Prod.map q q ⁻¹' (VY ○ VY) ⊆ U := by
      rintro ⟨x₁, x₂⟩ ⟨y, h₁, h₂⟩
      exact hg_sep x₁ x₂ (by
        have htri := dist_triangle (proj0 (q x₁)) (proj0 y) (proj0 (q x₂))
        have h1 : dist (proj0 (q x₁)) (proj0 y) < 1 / 4 := h₁
        have h2 : dist (proj0 y) (proj0 (q x₂)) < 1 / 4 := h₂
        exact lt_of_le_of_lt htri (by linarith))
    calc (α : EReal)
        < coverEntropyEntourage f (Set.univ : Set X) U := hU_lt'
      _ ≤ coverEntropyEntourage f (Set.univ : Set X) (Prod.map q q ⁻¹' (VY ○ VY)) :=
          coverEntropyEntourage_antitone f Set.univ hpre_sub
      _ ≤ coverEntropyEntourage σ (q '' (Set.univ : Set X)) VY :=
          le_coverEntropyEntourage_image hconj Set.univ
      _ = coverEntropyEntourage σ (Set.univ : Set Y) VY := by
          rw [Set.image_univ, hq_surj.range_eq]
      _ ≤ coverEntropy σ (Set.univ : Set Y) :=
          coverEntropyEntourage_le_coverEntropy σ Set.univ hVY_mem
  obtain ⟨νbar, hνbar_prob, hνbar_mp, hνbar_ent⟩ :=
    exists_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy_metric hσ_cont hα_lt_σ
  obtain ⟨ν, hν_prob, hν_reg, hν_mp, hν_map⟩ :=
    exists_regular_measurePreserving_map_eq hf hσ_cont hq_cont hq_surj hconj hνbar_mp
  exact ⟨ν, hν_prob, hν_reg, hν_mp,
    hνbar_ent.trans (hνbar_mp.kolmogorovSinaiEntropy_le_of_semiconj
      ⟨hq_cont.measurable, hν_map⟩ hconj)⟩

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ α : ℝ, (α : EReal) < a → (α : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | top => exact le_rfl
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe s =>
      have h1 := h (s + 1) (EReal.coe_lt_top _); rw [EReal.coe_le_coe_iff] at h1; linarith
  | coe r =>
    cases b with
    | top => exact le_top
    | bot => exact False.elim ((not_le_of_gt (EReal.bot_lt_coe _))
        (h (r - 1) (EReal.coe_lt_coe_iff.mpr (by linarith))))
    | coe s =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (r - ε) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at h1; linarith

private lemma coe_le_coe_ennreal_ofReal (α : ℝ) :
    (α : EReal) ≤ ((ENNReal.ofReal α : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]; exact le_max_left α 0

/-- **Goodwyn–Goodman Variational Principle (Bowen–Dinaburg entropy)**: for any continuous
`f : X → X` on a compact Hausdorff nonempty uniform Borel space `X`,
`h_top(f, X) = ⨆ ν, h_ν(f)` over all regular `f`-invariant Borel probability measures `ν`. -/
theorem variationalPrinciple_coverEntropy
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) :
    coverEntropy f (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular)
        (_ : MeasurePreserving f ν ν), (kolmogorovSinaiEntropy f ν : EReal) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hmp ↦
    kolmogorovSinaiEntropy_le_coverEntropy hf hmp)
  refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
  obtain ⟨ν, hprob, hreg, hmp, hent⟩ :=
    exists_regular_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy hf hα
  exact (coe_le_coe_ennreal_ofReal α).trans <|
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hent).trans <|
      le_iSup_of_le ν (le_iSup_of_le hprob (le_iSup_of_le hreg (le_iSup_of_le hmp le_rfl)))

/-- **Goodwyn–Goodman Variational Principle (Adler–Konheim–McAndrew entropy)**: for any continuous
`f : X → X` on a compact Hausdorff nonempty Borel topological space `X`,
`h_AKM(f, X) = ⨆ ν, h_ν(f)` over all regular `f`-invariant Borel probability measures `ν`. -/
theorem variationalPrinciple_akmEntropy
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) :
    akmEntropy f (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular)
        (_ : MeasurePreserving f ν ν), (kolmogorovSinaiEntropy f ν : EReal) := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  rw [akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ f _)]
  exact variationalPrinciple_coverEntropy hf

/-- **Variational Principle on Compact Metric Spaces**: for any continuous self-map `f : X → X` on
a compact nonempty Borel metric space `X`, `h_top(f, X) = ⨆ ν, h_ν(f)` over all `f`-invariant
Borel probability measures `ν` on `X` (without assuming `h_top(f, X) < ⊤`). -/
theorem variationalPrinciple_coverEntropy_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) :
    coverEntropy f (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : MeasurePreserving f ν ν),
        (kolmogorovSinaiEntropy f ν : EReal) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hmp ↦
    kolmogorovSinaiEntropy_le_coverEntropy_metric hf hmp)
  refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
  obtain ⟨ν, hprob, hmp, hent⟩ :=
    exists_measurePreserving_kolmogorovSinaiEntropy_ge_of_lt_coverEntropy_metric hf hα
  exact (coe_le_coe_ennreal_ofReal α).trans <|
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hent).trans <|
      le_iSup_of_le ν (le_iSup_of_le hprob (le_iSup_of_le hmp le_rfl))

end CompactHausdorffVariationalPrinciple

/-! ### Part 4: Compact-Subset Topological Entropy on Uniform Spaces -/

section CompactSubsetEntropy

/-- Bowen's compact-subset topological entropy $h_{\mathrm{top}}^*(f) \coloneqq
\sup \{ h_{\mathrm{top}}(f, K) \mid K \subseteq X \text{ compact} \}$ of a self-map `f : X → X`
on a uniform space `X`. -/
noncomputable def compactSubsetEntropy {X : Type*} [UniformSpace X] (f : X → X) : EReal :=
  ⨆ (K : Set X) (_ : IsCompact K), coverEntropy f K

/-- Definitional unfolding of `Dynamics.compactSubsetEntropy`. -/
lemma compactSubsetEntropy_def {X : Type*} [UniformSpace X] (f : X → X) :
    compactSubsetEntropy f = ⨆ (K : Set X) (_ : IsCompact K), coverEntropy f K := rfl

/-- For every compact subset `K ⊆ X`, `coverEntropy f K ≤ compactSubsetEntropy f`. -/
theorem coverEntropy_le_compactSubsetEntropy {X : Type*} [UniformSpace X] (f : X → X)
    {K : Set X} (hK : IsCompact K) : coverEntropy f K ≤ compactSubsetEntropy f :=
  le_iSup₂ (f := fun (K : Set X) (_ : IsCompact K) ↦ coverEntropy f K) K hK

/-- On a compact uniform space, compact-subset topological entropy coincides with full-space
Bowen–Dinaburg topological entropy `coverEntropy f Set.univ`. -/
@[simp]
theorem compactSubsetEntropy_eq_coverEntropy_univ {X : Type*} [UniformSpace X] [CompactSpace X]
    (f : X → X) : compactSubsetEntropy f = coverEntropy f (Set.univ : Set X) :=
  le_antisymm (iSup₂_le fun K _ ↦ coverEntropy_monotone f (Set.subset_univ K))
    (coverEntropy_le_compactSubsetEntropy f isCompact_univ)

/-- On any compact `f`-invariant subset `K ⊆ X`, a semiconjugacy `ι : X → Y` into a Hausdorff
uniform space that is continuous and injective on `K` preserves Bowen–Dinaburg entropy:
`coverEntropy f K = coverEntropy g (ι '' K)`. -/
theorem coverEntropy_eq_image_of_mapsTo_of_isCompact
    {X Y : Type*} [UniformSpace X] [UniformSpace Y] [T2Space Y]
    {f : X → X} {g : Y → Y} {ι : X → Y} {K : Set X}
    (hK : IsCompact K) (hmaps : MapsTo f K K) (hconj : Semiconj ι f g)
    (hι_cont : ContinuousOn ι K) (hι_inj : Set.InjOn ι K) :
    coverEntropy f K = coverEntropy g (ι '' K) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ₜ (ι '' K) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn ι K hι_inj)
    ((continuousOn_iff_continuous_domRestrict.mp hι_cont).subtype_mk _)
  have himg_maps : MapsTo g (ι '' K) (ι '' K) := by
    rintro _ ⟨x, hx, rfl⟩; rw [← hconj.eq x]; exact Set.mem_image_of_mem ι (hmaps hx)
  have hconj_e : Semiconj e (hmaps.restrict f K K) (himg_maps.restrict g (ι '' K) (ι '' K)) :=
    fun ⟨x, _⟩ ↦ Subtype.ext (hconj.eq x)
  rw [← coverEntropy_restrict hmaps, ← coverEntropy_restrict himg_maps,
    coverEntropy_univ_homeomorph e hconj_e]

/-- A uniform-inducing semiconjugacy `ι : X → Y` preserves Bowen–Dinaburg topological entropy
on every subset `F ⊆ X`: `coverEntropy f F = coverEntropy g (ι '' F)`. -/
theorem coverEntropy_eq_image_of_isUniformInducing
    {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → X} {g : Y → Y} {ι : X → Y}
    (hι : IsUniformInducing ι) (hconj : Semiconj ι f g) (F : Set X) :
    coverEntropy f F = coverEntropy g (ι '' F) := by
  rw [coverEntropy_image_of_comap _ hconj F]
  congr 1; exact UniformSpace.ext hι.comap_uniformity.symm

/-- Monotonicity of compact-subset topological entropy under uniform-inducing semiconjugacies:
if `IsUniformInducing ι` and `Semiconj ι f g`, then
`compactSubsetEntropy f ≤ compactSubsetEntropy g`. -/
theorem compactSubsetEntropy_le_of_isUniformInducing
    {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → X} {g : Y → Y} {ι : X → Y}
    (hι : IsUniformInducing ι) (hconj : Semiconj ι f g) :
    compactSubsetEntropy f ≤ compactSubsetEntropy g := by
  refine iSup₂_le fun K hK ↦ ?_
  rw [coverEntropy_eq_image_of_isUniformInducing hι hconj K]
  exact coverEntropy_le_compactSubsetEntropy g (hK.image hι.uniformContinuous.continuous)

end CompactSubsetEntropy

end Dynamics
