module

public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.AddCircle

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Zero-Boundary Partitions, Pugh–Shub Ergodic Times, and Abramov Time-Scaling

This module develops three foundational results for continuous flows `ϕ : Flow ℝ M` preserving a
Borel probability measure `μ` on a compact metric space `M`:

1. **Zero-boundary finite partition approximation**: approximation of measurable sets and
   partitions by finite measurable partitions with `μ`-null boundaries (`frontier`), `L¹` continuity
   of conditional partition entropy `condPartitionEntropy`, convergence
   `condPartitionEntropy μ (P.preimage (ϕ (-s))) P → 0` as `s → 0`, and the zero-frontier
   supremum representation `kolmogorovSinaiEntropy_eq_iSup_zero_frontier` (together with the
   `≥ n`-part variant `kolmogorovSinaiEntropy_eq_iSup_zero_frontier_le_card` on infinite spaces).
2. **Pugh–Shub theorem (1971)**: strong continuity of the `L²(μ; ℂ)` Koopman flow representation,
   Fourier extraction of a nonzero Koopman eigenfrequency from a non-ergodic positive time-`τ` map
   of an ergodic continuous flow, countability of the set of non-ergodic times
   (`countable_not_ergodic_flow_time`), and existence of positive ergodic times
   (`exists_pos_ergodic_flow_time`).
3. **Abramov's time-scaling formula (1959)**: time-reversal invariance
   `kolmogorovSinaiEntropy_flow_neg` and full scaling
   `kolmogorovSinaiEntropy (ϕ t) μ = ENNReal.ofReal |t| * kolmogorovSinaiEntropy (ϕ 1) μ`
   (`kolmogorovSinaiEntropy_flow_apply`).
4. **Unit-circle witness**: `exists_pos_ergodic_circleTranslationFlow_time`, exhibiting an ergodic
   continuous translation flow on `AddCircle (1 : ℝ)` whose time-`1` map is not ergodic while
   positive ergodic times exist.

## Main declarations

- `MeasureTheory.exists_isOpen_null_frontier_symmDiff_lt`
- `MeasureTheory.exists_null_frontier_symmDiff_lt`
- `MeasureTheory.condPartitionEntropy_le_of_symmDiff`
- `MeasureTheory.kolmogorovSinaiEntropy_eq_iSup_zero_frontier`
- `MeasureTheory.kolmogorovSinaiEntropy_eq_iSup_zero_frontier_le_card`
- `MeasureTheory.kolmogorovSinaiEntropy_eq_iSup_zero_frontier_three_le`
- `MeasureTheory.ergodic_flow_neg_iff`
- `MeasureTheory.countable_not_ergodic_flow_time`
- `MeasureTheory.exists_pos_ergodic_flow_time`
- `MeasureTheory.kolmogorovSinaiEntropy_flow_neg`
- `MeasureTheory.kolmogorovSinaiEntropy_flow_apply`
- `MeasureTheory.exists_pos_ergodic_circleTranslationFlow_time`

## References

* Meijie Zhao, Xiao Wen, *Topological and Metric Pressure for Singular Flows*, arXiv:2510.27216
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped ComplexConjugate ENNReal InnerProductSpace MeasureTheory Topology symmDiff

namespace MeasureTheory

/-! ### 1. Zero-boundary finite partition approximation -/

section ZeroFrontierPartitions

private lemma sum_measureReal_inter_parts' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦
    Set.inter_subset_right) fun x hxB ↦
    let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private noncomputable def condPartTerm' {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (Q : Finpartition (Set.univ : Set X)) : ℝ :=
  ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B)

private lemma sum_erase_empty_image' {ι X M : Type*} [AddCommMonoid M]
    (s : Finset ι) (φ : ι → Set X) (hdisj : (s : Set ι).PairwiseDisjoint φ)
    (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (s.image φ).erase ∅, g C = ∑ i ∈ s, g (φ i) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun i ↦ φ i ≠ ∅).image φ := by
    ext C
    simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hC, i, hi, h⟩ ↦ ⟨i, ⟨hi, h ▸ hC⟩, h⟩,
      fun ⟨i, ⟨hi, hne⟩, h⟩ ↦ ⟨h ▸ hne, i, hi, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun i ↦ φ i ≠ ∅) := by
    intro i₁ h₁ i₂ h₂ h12
    simp only [mem_coe, mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ i₁) (φ i₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun i ↦ φ i ≠ ∅),
    sum_eq_zero (s := s.filter fun i ↦ ¬φ i ≠ ∅)
      (fun i hi ↦ by rw [Classical.not_not.mp (mem_filter.mp hi).2, hg]), add_zero]

private lemma sum_parts_inf' {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image' (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ by
      rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
      · exact (P.disjoint (mem_product.mp (mem_coe.mp h₁)).1
          (mem_product.mp (mem_coe.mp h₂)).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (mem_product.mp (mem_coe.mp h₁)).2
          (mem_product.mp (mem_coe.mp h₂)).2 fun h2 ↦ hne (Prod.ext h1 h2)).mono
          Set.inter_subset_right Set.inter_subset_right) g hg, Finset.sum_product]

private lemma sum_parts_preimage' {X Y M : Type*} [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set Y)) (f : X → Y) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) := by
  classical
  rw [Finpartition.parts_preimage]
  exact sum_erase_empty_image' P.parts (f ⁻¹' ·)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) g hg

private lemma condPartitionEntropy_eq_sum_condPartTerm' {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, condPartTerm' μ A Q := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf' P Q _ (by simp), sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0, Real.negMulLog_zero,
        zero_add, sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div,
        sum_measureReal_inter_parts' hP (hQ B hB), div_self hB0, one_mul]
  rw [sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left, sum_comm]; rfl

private lemma condPartTerm'_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Q R : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartTerm' μ A R ≤ condPartTerm' μ A Q := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
      mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hC, hCB⟩⟩) (biUnion_subset.mpr fun _ _ ↦
        filter_subset _ _)
  have hdisj : (Q.parts : Set (Set X)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun _ h₁ _ h₂ hne ↦ disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp ((Q.disjoint h₁ h₂ hne).mono
        (mem_filter.mp hC₁).2 (mem_filter.mp hC₂).2))
  dsimp only [condPartTerm']
  nth_rw 1 [hbi]; rw [sum_biUnion hdisj]; refine sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B); have hBM := Finpartition.measurableSet_of_mem_of_le hR hRQ hB
  have hsumD (D : Set X) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), μ.real (C ∩ (D ∩ B)) = 0 :=
      sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ (mem_filter.mp hC).1 hB with
          hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    rw [← sum_measureReal_inter_parts' (μ := μ) hR (hD.inter hBM),
      ← sum_filter_add_sum_filter_not R.parts (· ⊆ B), hrest, add_zero]
    exact sum_congr rfl fun C hC ↦ by
      rw [Set.inter_left_comm, Set.inter_eq_left.mpr (mem_filter.mp hC).2]
  by_cases hB0 : μ.real B = 0
  · rw [sum_eq_zero fun C hC ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
      (mem_filter.mp hC).2).trans_eq hB0) measureReal_nonneg, zero_mul], hB0, zero_mul]
  · have hw1 : ∑ C ∈ S, μ.real C / μ.real B = 1 := by
      rw [← sum_div, show ∑ C ∈ S, μ.real C = μ.real B by simpa using hsumD Set.univ .univ,
        div_self hB0]
    have hj := Real.concaveOn_negMulLog.le_map_sum (p := fun C ↦ μ.real (A ∩ C) / μ.real C)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hw1
      fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    have hpt (C : Set X) (_ : C ∈ S) : (μ.real C / μ.real B) • (μ.real (A ∩ C) / μ.real C) =
        μ.real (A ∩ C) / μ.real B := by
      simp only [smul_eq_mul]; by_cases hC0 : μ.real C = 0
      · simp [hC0, le_antisymm ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hC0)
          measureReal_nonneg]
      · exact div_mul_div_cancel₀' hC0 _ _
    rw [sum_congr rfl hpt, ← sum_div, hsumD A hA] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := B))
    rw [mul_sum] at hmul; exact (sum_congr rfl fun C _ ↦ by
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_div_cancel₀ _ hB0]).le.trans hmul

private lemma condPartTerm'_splitPartition_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [DecidableEq (Set X)] {B A : Set X} (hB : MeasurableSet B) :
    condPartTerm' μ B (Finpartition.splitPartition Set.univ A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  let f (E : Set X) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hf_nn (E : Set X) : 0 ≤ f E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : condPartTerm' μ B (Finpartition.splitPartition Set.univ A) ≤ f A + f Aᶜ := by
    dsimp only [condPartTerm']
    have hparts : (Finpartition.splitPartition (Set.univ : Set X) A).parts ⊆ {A, Aᶜ} := by
      rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff]
      exact erase_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hparts fun E _ _ ↦ hf_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hf_nn A]; rw [sum_pair hAA]]
  have hfA : f A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0; · simp [f, hA0]
    have hq_nn : 0 ≤ μ.real (B ∩ A) / μ.real A := div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
      (measureReal_nonneg (μ := μ) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0,
      show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
        rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A),
          Set.inter_comm, add_sub_cancel_left]] at h1
    exact h1.trans (measureReal_mono (μ := μ) (fun _ hx ↦ Or.inr hx : A \ B ⊆ B ∆ A))
  have hfAc : f Aᶜ ≤ Real.negMulLog (μ.real (B \ A)) := by
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hBA0 : μ.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) (s₁ := B \ A) (s₂ := Aᶜ) fun _ hx ↦ hx.2).trans_eq hAc0)
        measureReal_nonneg
      simp [f, hAc0, hBA0]
    · have hexp : Real.negMulLog (μ.real (B \ A)) =
          (μ.real (B \ A) / μ.real Aᶜ) * Real.negMulLog (μ.real Aᶜ) + f Aᶜ := by
        dsimp only [f]; rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs => rw [show μ.real (B \ A) = μ.real Aᶜ * (μ.real (B \ A) / μ.real Aᶜ) from
          (mul_div_cancel₀ _ hAc0).symm]
        exact Real.negMulLog_mul _ _
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := μ) (s := B \ A))
        (measureReal_nonneg (μ := μ) (s := Aᶜ))) (Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (μ := μ) (Set.subset_univ Aᶜ)).trans_eq (by simp [Measure.real])))]
  linarith

private lemma finpartition_of_pairwiseDisjoint_zero_frontier {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] (μ : Measure M) {k : ℕ} (V : Fin k → Set M)
    (hV_meas : ∀ i, MeasurableSet (V i)) (hV_front : ∀ i, μ (frontier (V i)) = 0)
    (hV_disj : Pairwise (Disjoint on V)) :
    ∃ Q : Finpartition (Set.univ : Set M),
      (∀ B ∈ Q.parts, MeasurableSet B) ∧ (∀ B ∈ Q.parts, μ (frontier B) = 0) ∧
      (∀ i, V i ≠ ∅ → V i ∈ Q.parts) ∧
      (∀ i, ∀ B ∈ Q.parts, B ⊆ V i ∨ Disjoint B (V i)) := by
  classical
  let partsFun : Option (Fin k) → Set M
    | some i => V i
    | none => (⋃ i : Fin k, V i)ᶜ
  have hparts_meas : ∀ o, MeasurableSet (partsFun o)
    | some i => hV_meas i
    | none => (MeasurableSet.iUnion hV_meas).compl
  have hparts_front : ∀ o, μ (frontier (partsFun o)) = 0
    | some i => hV_front i
    | none => by
      dsimp only [partsFun]
      rw [frontier_compl, show (⋃ i : Fin k, V i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), V i by
        ext x; simp]
      exact measure_mono_null (Finset.univ.frontier_biUnion_subset V)
        ((measure_biUnion_null_iff (Set.to_countable _)).mpr fun i _ ↦ hV_front i)
  have hparts_disj : Pairwise (Disjoint on partsFun) := by
    intro o₁ o₂ hne
    cases o₁ <;> cases o₂
    · exact absurd rfl hne
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁ (Set.mem_iUnion.mpr ⟨_, hx₂⟩)
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂ (Set.mem_iUnion.mpr ⟨_, hx₁⟩)
    · exact hV_disj fun h ↦ hne (congrArg some h)
  have hparts_union : (Finset.univ.image partsFun).sup id = (Set.univ : Set M) := by
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, exists_exists_eq_and]
    by_cases hx : ∃ i : Fin k, x ∈ V i
    · obtain ⟨i, hi⟩ := hx; exact ⟨some i, hi⟩
    · exact ⟨none, by simpa [partsFun] using hx⟩
  let Q : Finpartition (Set.univ : Set M) := Finpartition.ofErase (Finset.univ.image partsFun)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hparts_disj fun h ↦ hst (by rw [h])) hparts_union
  have hQ_parts : ∀ B ∈ Q.parts, ∃ o : Option (Fin k), partsFun o = B := fun B hB ↦ by
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB).2
    exact ⟨o, ho⟩
  refine ⟨Q, fun B hB ↦ ?_, fun B hB ↦ ?_, fun i hi ↦ ?_, fun i B hB ↦ ?_⟩
  · obtain ⟨o, rfl⟩ := hQ_parts B hB; exact hparts_meas o
  · obtain ⟨o, rfl⟩ := hQ_parts B hB; exact hparts_front o
  · rw [Finpartition.ofErase_parts, mem_erase, Finset.mem_image]
    exact ⟨hi, some i, Finset.mem_univ _, rfl⟩
  · obtain ⟨o, rfl⟩ := hQ_parts B hB
    rcases eq_or_ne o (some i) with rfl | hne
    · exact Or.inl Subset.rfl
    · exact Or.inr (hparts_disj hne)

/-- **Zero-boundary approximation of measurable sets**: on a metric space `M` equipped with a
finite Borel measure `μ`, every measurable set `A` can be approximated arbitrarily closely in
`μ`-symmetric-difference measure by a measurable set `B` with `μ (frontier B) = 0`. -/
theorem exists_null_frontier_symmDiff_lt {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] {A : Set M} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set M, MeasurableSet B ∧ μ (frontier B) = 0 ∧ μ (A ∆ B) < ε := by
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
  obtain ⟨F, hFA, hFc, hAF⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ A) hε2.ne'
  have htend := tendsto_measure_cthickening_of_isClosed (μ := μ) (s := F)
    ⟨1, zero_lt_one, measure_ne_top μ _⟩ hFc
  have hmem : Iio (μ F + ε / 2) ∈ 𝓝 (μ F) :=
    Iio_mem_nhds (ENNReal.lt_add_right (measure_ne_top μ F) hε2.ne')
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp (htend hmem)
  obtain ⟨r, ⟨hr0, hrδ⟩, hr_null⟩ := exists_null_frontier_thickening μ F hδ
  let B : Set M := Metric.thickening r F
  refine ⟨B, Metric.isOpen_thickening.measurableSet, hr_null, ?_⟩
  have hAF_symm : μ (A ∆ F) < ε / 2 := by rw [symmDiff_of_ge hFA]; exact hAF
  have hcth : μ (Metric.cthickening r F) < μ F + ε / 2 :=
    hδ_lt (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr0] using hrδ)
  have hFB_symm : μ (F ∆ B) < ε / 2 := by
    rw [symmDiff_of_le (Metric.self_subset_thickening hr0 F)]
    exact (measure_mono (Set.sdiff_subset_sdiff_left
      (Metric.thickening_subset_cthickening r F))).trans_lt
      (measure_sdiff_lt_of_lt_add hFc.measurableSet.nullMeasurableSet
        (Metric.self_subset_cthickening F) (measure_ne_top μ F) hcth)
  exact (measure_symmDiff_le A F B).trans_lt
    ((ENNReal.add_lt_add hAF_symm hFB_symm).trans_eq (ENNReal.add_halves ε))

/-- **$L^1(\mu)$ continuity of conditional partition entropy**: if `P` and `Q` are finite
measurable partitions of `Set.univ` on a probability space `(X, μ)` and `B A` is a union of parts
of `Q` for each `A ∈ P.parts`, then `condPartitionEntropy μ P Q` is bounded above by
`∑ A ∈ P.parts, (μ.real (A ∆ B A) + Real.negMulLog (μ.real (A \ B A)))`. -/
theorem condPartitionEntropy_le_of_symmDiff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    (B : Set X → Set X) (hB : ∀ A ∈ P.parts, ∀ C ∈ Q.parts, C ⊆ B A ∨ Disjoint C (B A)) :
    condPartitionEntropy μ P Q ≤
      ∑ A ∈ P.parts, (μ.real (A ∆ B A) + Real.negMulLog (μ.real (A \ B A))) := by
  classical
  rw [condPartitionEntropy_eq_sum_condPartTerm' hP hQ]
  refine sum_le_sum fun A hA ↦ ?_
  exact (condPartTerm'_mono (μ := μ) (hP A hA) hQ
    (Finpartition.le_splitPartition_iff.mpr (hB A hA))).trans
    (condPartTerm'_splitPartition_le (hP A hA))

private lemma tendsto_measure_preimage_flow_symmDiff {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (ϕ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ)
    {A : Set M} (hA : MeasurableSet A) (hfront : μ (frontier A) = 0) :
    Tendsto (fun s : ℝ ↦ μ (((ϕ (-s)) ⁻¹' A) ∆ A)) (𝓝 0) (𝓝 0) := by
  let f (s : ℝ) (x : M) : ℝ := Set.indicator (((ϕ (-s)) ⁻¹' A) ∆ A) (fun _ ↦ (1 : ℝ)) x
  have hcompl_ae : ∀ᵐ x ∂μ, x ∈ interior A ∪ interior Aᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact ae_iff.mpr (by simpa using hfront)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun s : ℝ ↦ f s x) (𝓝 0) (𝓝 0) := by
    filter_upwards [hcompl_ae] with x hx
    have hcont : ContinuousAt (fun s : ℝ ↦ ϕ (-s) x) 0 :=
      (ϕ.continuous continuous_neg continuous_const).continuousAt
    have h0 : ϕ (-0 : ℝ) x = x := by simp
    rcases hx with hxint | hxext
    · have hnhds : interior A ∈ 𝓝 (ϕ (-0 : ℝ) x) := by
        rw [h0]; exact isOpen_interior.mem_nhds hxint
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ϕ (-s) x ∈ interior A := hcont.preimage_mem_nhds hnhds
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun s hs ↦ by
        have hnot : x ∉ ((ϕ (-s)) ⁻¹' A) ∆ A := by
          simp [Set.mem_symmDiff, interior_subset hs, interior_subset hxint]
        simp [f, hnot])
    · have hnhds : interior Aᶜ ∈ 𝓝 (ϕ (-0 : ℝ) x) := by
        rw [h0]; exact isOpen_interior.mem_nhds hxext
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ϕ (-s) x ∈ interior Aᶜ := hcont.preimage_mem_nhds hnhds
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun s hs ↦ by
        have h1 : ϕ (-s) x ∉ A := interior_subset hs
        have h2 : x ∉ A := interior_subset hxext
        have hnot : x ∉ ((ϕ (-s)) ⁻¹' A) ∆ A := by simp [Set.mem_symmDiff, h1, h2]
        simp [f, hnot])
  have hmeas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (f s) μ :=
    Eventually.of_forall fun s ↦ ((measurable_const (a := (1 : ℝ))).indicator
      ((hA.preimage (hmp (-s)).measurable).symmDiff hA)).aestronglyMeasurable
  have hbound : ∃ C : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᵐ x ∂μ, ‖f s x‖ ≤ C :=
    ⟨1, Eventually.of_forall fun s ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ((ϕ (-s)) ⁻¹' A) ∆ A <;> simp [f, hx]⟩
  have hint_tend : Tendsto (fun s : ℝ ↦ ∫ x, f s x ∂μ) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_norm_le_const hmeas hbound hlim
  have hreal_tend : Tendsto (fun s : ℝ ↦ μ.real (((ϕ (-s)) ⁻¹' A) ∆ A)) (𝓝 0) (𝓝 0) :=
    hint_tend.congr fun s ↦ integral_indicator_one ((hA.preimage (hmp (-s)).measurable).symmDiff hA)
  have hof : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (μ.real (((ϕ (-s)) ⁻¹' A) ∆ A))) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal_tend
  exact hof.congr fun s ↦ by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma condPartitionEntropy_preimage_flow_tendsto_zero {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (ϕ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ)
    {P : Finpartition (Set.univ : Set M)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hfront : ∀ A ∈ P.parts, μ (frontier A) = 0) :
    Tendsto (fun s : ℝ ↦ condPartitionEntropy μ (P.preimage (ϕ (-s))) P) (𝓝 0) (𝓝 0) := by
  have hpart_bound (s : ℝ) : condPartitionEntropy μ (P.preimage (ϕ (-s))) P ≤
      ∑ A ∈ P.parts, (μ.real (((ϕ (-s)) ⁻¹' A) ∆ A) +
        Real.negMulLog (μ.real (((ϕ (-s)) ⁻¹' A) \ A))) := by
    classical
    have hPs : ∀ B ∈ (P.preimage (ϕ (-s))).parts, MeasurableSet B := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage hP (hmp (-s)).measurable
    rw [condPartitionEntropy_eq_sum_condPartTerm' hPs hP,
      sum_parts_preimage' P (ϕ (-s)) _ (by
        dsimp only [condPartTerm']; exact sum_eq_zero fun _ _ ↦ by simp)]
    refine sum_le_sum fun A hA ↦ ?_
    have hle : P ≤ Finpartition.splitPartition Set.univ A :=
      Finpartition.le_splitPartition_iff.mpr fun C hC ↦ by
        by_cases hCA : C = A
        · exact Or.inl hCA.le
        · exact Or.inr (P.disjoint hC hA hCA)
    exact (condPartTerm'_mono (μ := μ) ((hP A hA).preimage (hmp (-s)).measurable) hP hle).trans
      (condPartTerm'_splitPartition_le (μ := μ) (A := A)
        ((hP A hA).preimage (hmp (-s)).measurable))
  have hsum_tend : Tendsto (fun s : ℝ ↦ ∑ A ∈ P.parts, (μ.real (((ϕ (-s)) ⁻¹' A) ∆ A) +
      Real.negMulLog (μ.real (((ϕ (-s)) ⁻¹' A) \ A)))) (𝓝 0) (𝓝 0) := by
    nth_rw 2 [show (0 : ℝ) = ∑ _A ∈ P.parts, (0 + 0 : ℝ) by simp]
    refine tendsto_finsetSum P.parts fun A hA ↦ ?_
    have hμ_real : Tendsto (fun s : ℝ ↦ μ.real (((ϕ (-s)) ⁻¹' A) ∆ A)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (tendsto_measure_preimage_flow_symmDiff μ ϕ hmp (hP A hA) (hfront A hA))
    have hsdiff : Tendsto (fun s : ℝ ↦ μ.real (((ϕ (-s)) ⁻¹' A) \ A)) (𝓝 0) (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun s ↦ measureReal_mono (μ := μ)
        (show ((ϕ (-s)) ⁻¹' A) \ A ⊆ ((ϕ (-s)) ⁻¹' A) ∆ A from fun _ hx ↦ Or.inl hx)) hμ_real
    have hlog : Tendsto (fun s : ℝ ↦ Real.negMulLog (μ.real (((ϕ (-s)) ⁻¹' A) \ A)))
        (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.negMulLog_zero] using
        (Real.continuous_negMulLog.continuousAt (x := 0)).tendsto.comp hsdiff
    exact hμ_real.add hlog
  refine squeeze_zero (fun s ↦ condPartitionEntropy_nonneg (μ := μ)
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (hmp (-s)).measurable) hP)
    hpart_bound hsum_tend

private lemma finpartition_of_zero_frontier_approx {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set M)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finpartition (Set.univ : Set M),
      (∀ B ∈ Q.parts, MeasurableSet B) ∧ (∀ B ∈ Q.parts, μ (frontier B) = 0) ∧
        condPartitionEntropy μ P Q < ε := by
  classical
  have huniv_ne : (Set.univ : Set M) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : (0 : ℝ) < P.parts.card :=
    Nat.cast_pos.mpr (P.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (P.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ : ℝ := min (ε' / 2) δ₁
  have hδ : 0 < δ := lt_min (half_pos hε') hδ₁
  let k : ℕ := P.parts.card
  let η : ℝ := δ / (k + 1 : ℝ)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  let e : Fin k ≃ P.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)).symm
  have hex : ∀ i : Fin k, ∃ U : Set M, MeasurableSet U ∧ μ (frontier U) = 0 ∧
      μ ((e i).val ∆ U) < ENNReal.ofReal η :=
    fun i ↦ exists_null_frontier_symmDiff_lt μ (hP _ (e i).property) (ENNReal.ofReal_pos.mpr hη_pos)
  choose U hU_meas hU_front hU_lt using hex
  let V : Fin k → Set M := fun i ↦ U i \ (⋃ j < i, U j)
  have hV_meas (i : Fin k) : MeasurableSet (V i) :=
    (hU_meas i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hU_meas j)
  have hV_front (i : Fin k) : μ (frontier (V i)) = 0 := by
    refine measure_mono_null ((frontier_inter_subset (U i) (⋃ j < i, U j)ᶜ).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)) ?_
    refine measure_union_null (hU_front i) ?_
    rw [frontier_compl, show (⋃ j < i, U j) = ⋃ j ∈ Finset.univ.filter (· < i), U j by
      ext x; simp]
    exact measure_mono_null ((Finset.univ.filter (· < i)).frontier_biUnion_subset U)
      ((measure_biUnion_null_iff (Set.to_countable _)).mpr fun j _ ↦ hU_front j)
  have hV_disj : Pairwise (Disjoint on V) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  obtain ⟨Q, hQ_meas, hQ_front, -, hQ_split⟩ :=
    finpartition_of_pairwiseDisjoint_zero_frontier μ V hV_meas hV_front hV_disj
  let Bmap : Set M → Set M := fun A ↦
    if hA : A ∈ P.parts then V (e.symm ⟨A, hA⟩) else ∅
  have hBmap_union (A : Set M) (hA : A ∈ P.parts) (C : Set M) (hC : C ∈ Q.parts) :
      C ⊆ Bmap A ∨ Disjoint C (Bmap A) := by
    simp only [Bmap, hA, ↓reduceDIte]
    exact hQ_split (e.symm ⟨A, hA⟩) C hC
  have hsymm_lt (A : Set M) (hA : A ∈ P.parts) : μ.real (A ∆ Bmap A) < δ := by
    let i : Fin k := e.symm ⟨A, hA⟩
    have hAi : (e i).val = A := congrArg Subtype.val (e.apply_symm_apply ⟨A, hA⟩)
    rw [show Bmap A = V i by simp [Bmap, hA, i], ← hAi]
    have hsub : (e i).val ∆ V i ⊆ ((e i).val ∆ U i) ∪ ⋃ j : Fin k, (U j \ (e j).val) := by
      intro x hx
      rcases hx with ⟨hxA, hxnV⟩ | ⟨hxV, hxnA⟩
      · by_cases hxUi : x ∈ U i
        · simp only [V, Set.mem_sdiff, hxUi, true_and, not_not, Set.mem_iUnion, exists_prop]
            at hxnV
          obtain ⟨j, hji, hxj⟩ := hxnV
          have hdisj : Disjoint (e i).val (e j).val := P.disjoint (e i).property (e j).property
            (fun heq ↦ (ne_of_gt hji) (e.injective (Subtype.ext heq)))
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, hxj, Set.disjoint_left.mp hdisj hxA⟩)
        · exact Or.inl (Or.inl ⟨hxA, hxUi⟩)
      · exact Or.inl (Or.inr ⟨hxV.1, hxnA⟩)
    have hmeas_union : μ ((e i).val ∆ V i) ≤
        μ ((e i).val ∆ U i) + ∑ j : Fin k, μ (U j \ (e j).val) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add_right ((measure_iUnion_le (μ := μ) (s := fun j : Fin k ↦ U j \ (e j).val)).trans
          (le_of_eq (tsum_fintype _))) _))
    have hterm_lt (j : Fin k) : μ (U j \ (e j).val) < ENNReal.ofReal η :=
      (measure_mono (show U j \ (e j).val ⊆ (e j).val ∆ U j from fun _ hx ↦ Or.inr hx)).trans_lt
        (hU_lt j)
    have hsum_lt : μ ((e i).val ∆ V i) < ENNReal.ofReal δ := by
      have hk_sum : ∑ j : Fin k, μ (U j \ (e j).val) ≤ k • ENNReal.ofReal η :=
        (Finset.sum_le_sum fun j _ ↦ (hterm_lt j).le).trans_eq (by simp)
      have hsum_ne_top : ∑ j : Fin k, μ (U j \ (e j).val) ≠ ⊤ :=
        ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top μ _)
      have htot : μ ((e i).val ∆ V i) < ENNReal.ofReal η + k • ENNReal.ofReal η :=
        hmeas_union.trans_lt (ENNReal.add_lt_add_of_lt_of_le hsum_ne_top (hU_lt i) hk_sum)
      have hcalc : ENNReal.ofReal η + k • ENNReal.ofReal η = ENNReal.ofReal δ := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_add hη_pos.le (mul_nonneg (Nat.cast_nonneg k) hη_pos.le)]
        congr 1; dsimp only [η]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      exact htot.trans_eq hcalc
    exact ENNReal.toReal_lt_of_lt_ofReal hsum_lt
  have hcond_lt : condPartitionEntropy μ P Q < ε := by
    refine (condPartitionEntropy_le_of_symmDiff μ hP hQ_meas Bmap hBmap_union).trans_lt ?_
    rw [← sum_coe_sort P.parts]
    let _ : Nonempty P.parts := Finset.Nonempty.coe_sort (P.parts_nonempty huniv_ne)
    refine (sum_lt_sum_of_nonempty (g := fun _ ↦ ε') univ_nonempty fun A _ ↦ ?_).trans_eq ?_
    · have h1 := hsymm_lt A.val A.property
      have h2 : dist (μ.real (A.val \ Bmap A.val)) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono (μ := μ) fun _ hx ↦ Or.inl hx).trans_lt h1).trans_le
          (min_le_right _ _)
      have hd := hη h2
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
      linarith [(le_abs_self _).trans_lt hd, h1.trans_le (min_le_left (ε' / 2) δ₁)]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  exact ⟨Q, hQ_meas, hQ_front, hcond_lt⟩

/-- **Zero-boundary approximation of Kolmogorov–Sinai entropy**: for any measure-preserving map
`T : M → M` on a Borel probability space over a pseudometric space `M`,
`kolmogorovSinaiEntropy T μ` equals the supremum of
`ENNReal.ofReal (dynamicalPartitionEntropy T μ P)` over finite measurable partitions `P` whose
parts all have `μ`-null boundaries (`μ (frontier A) = 0`). -/
theorem kolmogorovSinaiEntropy_eq_iSup_zero_frontier {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (T : M → M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    kolmogorovSinaiEntropy T μ =
      ⨆ (P : Finpartition (Set.univ : Set M))
        (_ : (∀ A ∈ P.parts, MeasurableSet A) ∧ (∀ A ∈ P.parts, μ (frontier A) = 0)),
        ENNReal.ofReal (dynamicalPartitionEntropy T μ P) := by
  refine le_antisymm ?_ (iSup₂_le fun P hP ↦ kolmogorovSinaiEntropy_def T μ ▸
    le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set M)) (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy T μ Q)) P hP.1)
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun P hP ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Q, hQ_meas, hQ_front, hcond_lt⟩ :=
    finpartition_of_zero_frontier_approx μ hP (ε := (ε : ℝ)) (NNReal.coe_pos.mpr hε)
  have hdyn := hT.dynamicalPartitionEntropy_le_add hQ_meas hP
  have hle_sup := le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set M))
    (_ : (∀ A ∈ R.parts, MeasurableSet A) ∧ (∀ A ∈ R.parts, μ (frontier A) = 0)) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy T μ R)) Q ⟨hQ_meas, hQ_front⟩
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_add_le.trans
    (add_le_add hle_sup ENNReal.ofReal_coe_nnreal.le))

private lemma exists_three_le_zero_frontier_finpartition {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Infinite M] (μ : Measure M) [IsProbabilityMeasure μ] :
    ∃ R : Finpartition (Set.univ : Set M),
      (∀ A ∈ R.parts, MeasurableSet A) ∧ (∀ A ∈ R.parts, μ (frontier A) = 0) ∧
        3 ≤ R.parts.card := by
  classical
  let f : ℕ ↪ M := Infinite.natEmbedding M
  let pts : Fin 3 → M := ![f 0, f 1, f 2]
  have h01 : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  let d : ℝ := min (dist (f 0) (f 1)) (min (dist (f 0) (f 2)) (dist (f 1) (f 2)))
  have hd_pos : 0 < d := lt_min (dist_pos.mpr h01) (lt_min (dist_pos.mpr h02) (dist_pos.mpr h12))
  have hr : ∀ i : Fin 3, ∃ r ∈ Set.Ioo (0 : ℝ) (d / 3),
      μ (frontier (Metric.thickening r ({pts i} : Set M))) = 0 :=
    fun i ↦ exists_null_frontier_thickening μ {pts i} (by linarith)
  choose r hr_mem hr_null using hr
  let B : Fin 3 → Set M := fun i ↦ Metric.ball (pts i) (r i)
  have hB_meas (i : Fin 3) : MeasurableSet (B i) := Metric.isOpen_ball.measurableSet
  have hB_front (i : Fin 3) : μ (frontier (B i)) = 0 := by
    rw [show B i = Metric.thickening (r i) {pts i} from (Metric.thickening_singleton _ _).symm]
    exact hr_null i
  have hB_nonempty (i : Fin 3) : (B i).Nonempty := ⟨pts i, Metric.mem_ball_self (hr_mem i).1⟩
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have h01_d : d ≤ dist (f 0) (f 1) := min_le_left _ _
    have h02_d : d ≤ dist (f 0) (f 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h12_d : d ≤ dist (f 1) (f 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : d ≤ dist (pts i) (pts j) := by
      fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;>
        linarith [h01_d, h02_d, h12_d, dist_comm (f 0) (f 1), dist_comm (f 0) (f 2),
          dist_comm (f 1) (f 2)]
    linarith [(hr_mem i).2, (hr_mem j).2]
  obtain ⟨R, hR_meas, hR_front, hR_mem, -⟩ :=
    finpartition_of_pairwiseDisjoint_zero_frontier μ B hB_meas hB_front hB_disj
  have hinj : Function.Injective B := fun i j hij ↦ by
    by_contra hne
    have hdisj : Disjoint (B i) (B j) := hB_disj hne
    exact (hB_nonempty j).ne_empty (Set.bot_eq_empty ▸ disjoint_self.mp (hij ▸ hdisj))
  have hcard : 3 ≤ R.parts.card := by
    calc
      3 = (Finset.univ : Finset (Fin 3)).card := by simp
      _ = ((Finset.univ : Finset (Fin 3)).image B).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ R.parts.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦
          hR_mem i (hB_nonempty i).ne_empty)
  exact ⟨R, hR_meas, hR_front, hcard⟩

/-- **Zero-boundary approximation of Kolmogorov–Sinai entropy with `≥ 3` parts**: on an infinite
metric space `M` with a Borel probability measure `μ`, the supremum over finite measurable
zero-frontier partitions may be restricted to partitions with at least `3` parts. -/
theorem kolmogorovSinaiEntropy_eq_iSup_zero_frontier_three_le {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Infinite M] (T : M → M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    kolmogorovSinaiEntropy T μ =
      ⨆ (P : Finpartition (Set.univ : Set M))
        (_ : (∀ A ∈ P.parts, MeasurableSet A) ∧ (∀ A ∈ P.parts, μ (frontier A) = 0) ∧
          3 ≤ P.parts.card),
        ENNReal.ofReal (dynamicalPartitionEntropy T μ P) := by
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSinaiEntropy_eq_iSup_zero_frontier T μ hT]
    refine iSup₂_le fun P hP ↦ ?_
    obtain ⟨R, hR_meas, hR_front, hR_card⟩ := exists_three_le_zero_frontier_finpartition μ
    let Q : Finpartition (Set.univ : Set M) := P ⊓ R
    have hQ_meas : ∀ C ∈ Q.parts, MeasurableSet C :=
      fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hP.1 hR_meas hC
    have hQ_front : ∀ C ∈ Q.parts, μ (frontier C) = 0 := fun C hC ↦ by
      rw [Finpartition.parts_inf, mem_erase, Finset.mem_image] at hC
      obtain ⟨ab, hAB, rfl⟩ := hC.2
      rcases ab with ⟨A, B⟩
      rw [Finset.mem_product] at hAB
      exact null_frontier_inter (hP.2 A hAB.1) (hR_front B hAB.2)
    have hQ_card : 3 ≤ Q.parts.card := hR_card.trans (Finpartition.card_mono inf_le_right)
    have hdyn_le : dynamicalPartitionEntropy T μ P ≤ dynamicalPartitionEntropy T μ Q := by
      have h := hT.dynamicalPartitionEntropy_le_add hQ_meas hP.1
      rwa [condPartitionEntropy_eq_zero_of_le μ inf_le_left, add_zero] at h
    exact (ENNReal.ofReal_le_ofReal hdyn_le).trans
      (le_iSup₂ (f := fun (S : Finpartition (Set.univ : Set M))
        (_ : (∀ A ∈ S.parts, MeasurableSet A) ∧ (∀ A ∈ S.parts, μ (frontier A) = 0) ∧
          3 ≤ S.parts.card) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ S))
        Q ⟨hQ_meas, hQ_front, hQ_card⟩)
  · refine iSup₂_le fun P hP ↦ ?_
    rw [kolmogorovSinaiEntropy_def]
    exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set M))
      (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ Q))
      P hP.1

end ZeroFrontierPartitions

/-! ### 2. Pugh–Shub theorem on ergodic times of continuous flows -/

section PughShub

/-- Time reversal preserves ergodicity for any continuous flow `ϕ` on a Borel measure space:
`Ergodic (ϕ (-τ)) μ ↔ Ergodic (ϕ τ) μ`. -/
theorem ergodic_flow_neg_iff {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) (τ : ℝ) :
    Ergodic (ϕ (-τ)) μ ↔ Ergodic (ϕ τ) μ := by
  let e : M ≃ᵐ M := (ϕ.toHomeomorph τ).toMeasurableEquiv
  have he : (e : M → M) = ϕ τ := rfl
  have hsymm : (e.symm : M → M) = ϕ (-τ) := rfl
  rw [← he, ← hsymm]
  exact Ergodic.symm_iff

private lemma continuous_flowKoopman {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (ϕ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ) (f : Lp ℂ 2 μ) :
    Continuous fun t : ℝ ↦ Lp.compMeasurePreservingₗᵢ ℂ (ϕ t) (hmp t) f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdense : DenseRange (ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] Lp ℂ 2 μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp)
  obtain ⟨gLp, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_eq ▸ Set.mem_univ f) (ε / 3) (by positivity)
  have hnorm_fg : ‖f - ContinuousMap.toLp 2 μ ℂ g‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hg_dist
  let K : Set (ℝ × M) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hcont_eval : Continuous fun p : ℝ × M ↦ g (ϕ p.1 p.2) :=
    g.continuous.comp (ϕ.continuous continuous_fst continuous_snd)
  have hunif := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont_eval.continuousOn)
  let C : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ)⁻¹) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := hunif (ε / (3 * C)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {t} ht ↦ ?_⟩
  let U : ℝ → Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun s ↦ Lp.compMeasurePreservingₗᵢ ℂ (ϕ s) (hmp s)
  let gLp : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ g
  have htri : dist (U t f) (U t₀ f) ≤
      dist (U t f) (U t gLp) + dist (U t gLp) (U t₀ gLp) + dist (U t₀ gLp) (U t₀ f) :=
    dist_triangle4 _ _ _ _
  have h1 : dist (U t f) (U t gLp) = ‖f - gLp‖ := by
    rw [dist_eq_norm, ← map_sub, (U t).norm_map]
  have h3 : dist (U t₀ gLp) (U t₀ f) = ‖f - gLp‖ := by
    rw [dist_eq_norm, ← map_sub, (U t₀).norm_map, norm_sub_rev]
  let φt : C(M, M) := ⟨ϕ t, ϕ.continuous_toFun t⟩
  let φt₀ : C(M, M) := ⟨ϕ t₀, ϕ.continuous_toFun t₀⟩
  have hUg_sub : U t gLp - U t₀ gLp = ContinuousMap.toLp 2 μ ℂ (g.comp φt - g.comp φt₀) := by
    rw [map_sub]
    have ht1 : U t gLp = ContinuousMap.toLp 2 μ ℂ (g.comp φt) :=
      Lp.compMeasurePreserving_toLp ℂ g φt (hmp t)
    have ht2 : U t₀ gLp = ContinuousMap.toLp 2 μ ℂ (g.comp φt₀) :=
      Lp.compMeasurePreserving_toLp ℂ g φt₀ (hmp t₀)
    rw [ht1, ht2]
  have hsup_le : ‖g.comp φt - g.comp φt₀‖ ≤ ε / (3 * C) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have habs : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht.trans_le (min_le_right _ _)
    have ht_mem : (t, x) ∈ K :=
      ⟨⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩, Set.mem_univ x⟩
    have ht₀_mem : (t₀, x) ∈ K := ⟨⟨by linarith, by linarith⟩, Set.mem_univ x⟩
    have hdist_tx : dist (t, x) (t₀, x) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact ht.trans_le (min_le_left _ _)
    rw [sub_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← dist_eq_norm]
    exact (hδ_unif (t, x) ht_mem (t₀, x) ht₀_mem hdist_tx).le
  have h2 : dist (U t gLp) (U t₀ gLp) ≤ ε / 3 := by
    rw [dist_eq_norm, hUg_sub]
    have hop := (ContinuousMap.toLp (E := ℂ) (p := 2) μ ℂ).le_opNorm (g.comp φt - g.comp φt₀)
    have hnorm_le : ‖(ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] Lp ℂ 2 μ)‖ ≤
        (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ)⁻¹) := by
      simpa using ContinuousMap.toLp_norm_le (E := ℂ) (p := 2) (𝕜 := ℂ) μ
    calc
      ‖ContinuousMap.toLp 2 μ ℂ (g.comp φt - g.comp φt₀)‖
        ≤ ‖(ContinuousMap.toLp 2 μ ℂ : C(M, ℂ) →L[ℂ] Lp ℂ 2 μ)‖ *
            ‖g.comp φt - g.comp φt₀‖ := hop
      _ ≤ C * (ε / (3 * C)) := mul_le_mul (hnorm_le.trans (by dsimp only [C]; linarith)) hsup_le
          (norm_nonneg _) hC_pos.le
      _ = ε / 3 := by field_simp [hC_pos.ne']
  linarith

private lemma flowKoopman_add_apply {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) (ϕ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ)
    (s t : ℝ) (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ (ϕ (s + t)) (hmp (s + t)) f =
      Lp.compMeasurePreservingₗᵢ ℂ (ϕ t) (hmp t)
        (Lp.compMeasurePreservingₗᵢ ℂ (ϕ s) (hmp s) f) := by
  refine Lp.ext ?_
  have h2 := (hmp t).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f (hmp s))
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp (s + t)),
    Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (ϕ s) (hmp s) f) (hmp t), h2]
    with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving (ϕ (s + t)) (hmp (s + t)) f : M → ℂ) x =
    (Lp.compMeasurePreserving (ϕ t) (hmp t) (Lp.compMeasurePreserving (ϕ s) (hmp s) f) : M → ℂ) x
  rw [hx1, hx2, Function.comp_apply, hx3, Function.comp_apply, Function.comp_apply, ϕ.map_add]

private lemma exists_nonzero_freq_koopman_eigenfunction_of_not_ergodic {M : Type*}
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] (ϕ : Flow ℝ M)
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) {τ : ℝ} (hτ : 0 < τ)
    (hnot : ¬ Ergodic (ϕ τ) μ) :
    ∃ (k : ℤ) (v : Lp ℂ 2 μ), k ≠ 0 ∧ v ≠ 0 ∧
      ∀ t : ℝ, Lp.compMeasurePreservingₗᵢ ℂ (ϕ t) (hErg.measurePreserving t) v =
        Complex.exp (2 * Real.pi * Complex.I * k / τ * t) • v := by
  have hmp : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ := hErg.measurePreserving
  have hmpτ : MeasurePreserving (ϕ τ) μ μ := hmp τ
  have hpre_ne : ∃ A : Set M, MeasurableSet A ∧ ϕ τ ⁻¹' A = A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
    by_contra! h_all
    refine hnot (Ergodic.of_preimage_eq hmpτ fun A hA hinv ↦ ?_)
    rw [eventuallyEmptyOrUniv_iff']
    rcases eq_or_ne (μ A) 0 with h0 | hne0
    · exact Or.inl (ae_eq_empty.mpr h0)
    · exact Or.inr (ae_eq_univ.mpr (h_all A hA hinv hne0))
  obtain ⟨A, hA_meas, hA_inv, hA_pos, hAc_pos⟩ := hpre_ne
  let uA : Lp ℂ 2 μ := indicatorConstLp 2 hA_meas (measure_ne_top μ A) (1 : ℂ)
  let u1 : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  let g : Lp ℂ 2 μ := uA - (μ.real A : ℂ) • u1
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hae : (⇑uA : M → ℂ) =ᵐ[μ] ⇑((μ.real A : ℂ) • u1) := Lp.ext_iff.mp (sub_eq_zero.mp hg0)
    have heq_ae : A.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[μ] fun _ ↦ (μ.real A : ℂ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA_meas)
        (hμs := measure_ne_top μ A) (c := (1 : ℂ)), hae, Lp.coeFn_smul (μ.real A : ℂ) u1,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top μ Set.univ) (c := (1 : ℂ))] with x hx1 hx2 hx3 hx4
      have hx : uA x = ((μ.real A : ℂ) • u1) x := hx2
      rw [hx1, hx3, Pi.smul_apply, hx4, Set.indicator_univ, smul_eq_mul, mul_one] at hx
      exact hx
    have hμA1 : μ.real A = 1 := by
      have hae_A : ∀ᵐ x ∂μ.restrict A, (1 : ℂ) = (μ.real A : ℂ) := by
        filter_upwards [ae_restrict_of_ae heq_ae, ae_restrict_mem hA_meas] with x hx hmem
        simpa [hmem] using hx
      have : NeZero (μ.restrict A) := ⟨fun h0 ↦ hA_pos <| by
        simpa using Measure.restrict_apply_self (μ := μ) A ▸ congrFun (congrArg DFunLike.coe h0) A⟩
      obtain ⟨_, hx⟩ := hae_A.exists
      exact_mod_cast hx.symm
    have hadd := measure_add_measure_compl (μ := μ) hA_meas
    rw [show μ A = 1 by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← measureReal_def, hμA1,
        ENNReal.ofReal_one], measure_univ] at hadd
    exact hAc_pos (by simpa using hadd)
  have hg_orth : ⟪u1, g⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, L2.inner_indicatorConstLp_one_indicatorConstLp_one
      MeasurableSet.univ hA_meas, L2.inner_indicatorConstLp_one_indicatorConstLp_one
      MeasurableSet.univ MeasurableSet.univ]
    simp [Measure.real]
  let U : ℝ → Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    fun s ↦ Lp.compMeasurePreservingₗᵢ ℂ (ϕ s) (hmp s)
  have hUg_τ : U τ g = g := by
    simp only [U, g, uA, u1, map_sub, map_smul, Lp.compMeasurePreservingₗᵢ_apply,
      Lp.indicatorConstLp_compMeasurePreserving, hA_inv, Set.preimage_univ]
  have hU0g : U 0 g = g := Lp.ext <| by simp [U, Lp.compMeasurePreservingₗᵢ_apply]
  have hU_per (s : ℝ) : U (s + τ) g = U s g := by
    dsimp only [U]; rw [add_comm, flowKoopman_add_apply]; exact congrArg (U s) hUg_τ
  have hcont_g : Continuous fun s : ℝ ↦ U s g := continuous_flowKoopman μ ϕ hmp g
  let mode : ℤ → Lp ℂ 2 μ := fun k ↦
    (τ⁻¹ : ℂ) • ∫ s in (0 : ℝ)..τ,
      Complex.exp (-2 * Real.pi * Complex.I * k / τ * s) • U s g
  have hmode_cont (k : ℤ) : Continuous fun s : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * k / τ * s) • U s g :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul hcont_g
  have hmode_int (k : ℤ) (a b : ℝ) : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * k / τ * s) • U s g) volume a b :=
    (hmode_cont k).intervalIntegrable a b
  have hmode_per (k : ℤ) : Function.Periodic
      (fun s : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * k / τ * s) • U s g) τ := fun s ↦ by
    dsimp only; rw [hU_per s, Complex.ofReal_add]
    have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have harg : -2 * Real.pi * Complex.I * k / τ * ((s : ℂ) + τ) =
        (-2 * Real.pi * Complex.I * k / τ * s) + ((-k : ℤ) * (2 * Real.pi * Complex.I)) := by
      push_cast; field_simp [hτ0]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmode_eig (k : ℤ) (t : ℝ) :
      U t (mode k) = Complex.exp (2 * Real.pi * Complex.I * k / τ * t) • mode k := by
    dsimp only [mode]
    rw [map_smul, ← (U t).intervalIntegral_comp_comm]
    have hshift : ∫ s in (0 : ℝ)..τ, (U t)
        (Complex.exp (-2 * Real.pi * Complex.I * k / τ * s) • U s g) =
        ∫ s in (0 : ℝ)..τ, Complex.exp (2 * Real.pi * Complex.I * k / τ * t) •
          (Complex.exp (-2 * Real.pi * Complex.I * k / τ * ((s + t : ℝ) : ℂ)) • U (s + t) g) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(U t).map_smul, ← flowKoopman_add_apply μ ϕ hmp s t g, smul_smul, ← Complex.exp_add]
      congr 2; have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      push_cast; field_simp [hτ0]; ring
    rw [hshift, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_add_right
        (fun u ↦ Complex.exp (-2 * Real.pi * Complex.I * k / τ * u) • U u g) t,
      zero_add, add_comm τ t, (hmode_per k).intervalIntegral_add_eq t 0, zero_add, smul_comm]
  have hmode_zero : mode 0 = 0 := by
    have hinv_ae : ∀ t : ℝ, (⇑(mode 0) : M → ℂ) ∘ ϕ t =ᵐ[μ] ⇑(mode 0) := fun t ↦
      (Lp.coeFn_compMeasurePreserving (mode 0) (hmp t)).symm.trans
        (Lp.ext_iff.mp (show Lp.compMeasurePreserving (ϕ t) (hmp t) (mode 0) = mode 0 by
          simpa [U, Lp.compMeasurePreservingₗᵢ_apply] using hmode_eig 0 t))
    obtain ⟨c, hc⟩ := hErg.ae_const_of_invariant_aestronglyMeasurable
      (Lp.aestronglyMeasurable (mode 0)) hinv_ae
    have hmode_eq_const : mode 0 = c • u1 := Lp.ext <| by
      filter_upwards [hc, Lp.coeFn_smul c u1, indicatorConstLp_coeFn (p := 2) (μ := μ)
        (s := Set.univ) (hs := MeasurableSet.univ) (hμs := measure_ne_top μ Set.univ)
        (c := (1 : ℂ))] with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply]
      change c = c • (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ) :
        M → ℂ) x
      rw [hx3, Set.indicator_univ, smul_eq_mul, mul_one]
    have horth0 : ⟪u1, mode 0⟫_ℂ = 0 := by
      dsimp only [mode]
      rw [inner_smul_right, ← innerSL_apply_apply (𝕜 := ℂ) u1,
        ← (innerSL ℂ u1).intervalIntegral_comp_comm (hmode_int 0 0 τ)]
      have hzero_fn (s : ℝ) : innerSL ℂ u1
          (Complex.exp (-2 * Real.pi * Complex.I * (0 : ℤ) / τ * s) • U s g) = 0 := by
        simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.exp_zero, one_smul,
          innerSL_apply_apply]
        have hiso := (U (-s)).inner_map_map (U s g) u1
        have h1s : U (-s) u1 = u1 := rfl
        have hUU : U (-s) (U s g) = g := by
          rw [← flowKoopman_add_apply μ ϕ hmp s (-s) g, add_neg_cancel, hU0g]
        rw [hUU, h1s] at hiso
        exact (by simpa [inner_conj_symm, hg_orth] using congrArg star hiso :
          (0 : ℂ) = ⟪u1, U s g⟫_ℂ).symm
      simp_rw [hzero_fn]; simp
    rw [hmode_eq_const, inner_smul_right, L2.inner_indicatorConstLp_one_indicatorConstLp_one
      MeasurableSet.univ MeasurableSet.univ] at horth0
    have hc0 : c = 0 := by simpa [Measure.real] using horth0
    rw [hmode_eq_const, hc0, zero_smul]
  by_contra h_all_zero
  push Not at h_all_zero
  have hmode_zero_all (k : ℤ) : mode k = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hmode_zero
    · by_contra hne
      obtain ⟨t, ht⟩ := h_all_zero k (mode k) hk hne
      exact ht (hmode_eig k t)
  let φ : ℝ → ℂ := fun t ↦ ⟪g, U t g⟫_ℂ
  have hφ_cont : Continuous φ := continuous_const.inner hcont_g
  have hfc (k : ℤ) : AddCircle.fourierCoeffOn hτ φ k = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have harg_eq : (fun t : ℝ ↦ AddCircle.fourier (-k) (t : AddCircle (τ - 0)) • φ t) =
        fun t : ℝ ↦ innerSL ℂ g
          (Complex.exp (-2 * Real.pi * Complex.I * k / τ * t) • U t g) := by
      ext t
      rw [smul_eq_mul, AddCircle.fourier_coe_apply, innerSL_apply_apply, inner_smul_right]
      congr 1; simp only [sub_zero]
      have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      push_cast; field_simp [hτ0]
    have hcomm := (innerSL ℂ g).intervalIntegral_comp_comm (hmode_int k 0 τ)
    simp only [sub_zero, one_div] at harg_eq ⊢
    rw [harg_eq, hcomm]
    have hτc : (τ⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne')
    have hint_zero : ∫ t in (0 : ℝ)..τ,
        Complex.exp (-2 * Real.pi * Complex.I * k / τ * t) • U t g = 0 :=
      (smul_eq_zero.mp (hmode_zero_all k)).resolve_left hτc
    rw [hint_zero, map_zero, smul_zero]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
  have hL2 : MemLp φ 2 (volume.restrict (Set.Ioc 0 τ)) :=
    MemLp.of_bound hφ_cont.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht))
  have htsum := AddCircle.tsum_sq_fourierCoeffOn hτ hL2
  simp only [hfc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero,
    smul_eq_mul] at htsum
  have hint_set : ∫ t in Set.Ioc (0 : ℝ) τ, ‖φ t‖ ^ 2 = 0 := by
    rw [← intervalIntegral.integral_of_le hτ.le]
    exact (mul_eq_zero.mp htsum.symm).resolve_left (inv_ne_zero (sub_pos.mpr hτ).ne')
  have hae0 : (fun t : ℝ ↦ ‖φ t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioc 0 τ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hφ_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)).mp hint_set
  have hφ0 : φ 0 = 0 := by
    by_contra hne
    have hopen : IsOpen {u : ℝ | 0 < ‖φ u‖ ^ 2} :=
      isOpen_lt continuous_const (hφ_cont.norm.pow 2)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hIoo_sub : Set.Ioo 0 (min τ δ) ⊆ Set.Ioc 0 τ ∩ {u : ℝ | 0 < ‖φ u‖ ^ 2} :=
      fun u hu ↦ ⟨⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩,
        hδ_sub (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
          exact hu.2.trans_le (min_le_right _ _)))⟩
    have hae_pos : volume (Set.Ioc 0 τ ∩ {u : ℝ | ‖φ u‖ ^ 2 ≠ 0}) = 0 := by
      simpa [ae_restrict_eq, Measure.restrict_apply measurableSet_Ioc, Set.inter_comm] using
        ae_iff.mp hae0
    have hnull_Ioo : volume (Set.Ioo 0 (min τ δ)) = 0 :=
      measure_mono_null hIoo_sub (measure_mono_null
        (Set.inter_subset_inter_right _ fun _ hu ↦ ne_of_gt hu) hae_pos)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hnull_Ioo
    linarith [lt_min hτ hδ]
  have h00 : ⟪g, g⟫_ℂ = 0 := by simpa [φ, hU0g] using hφ0
  exact hg_ne (inner_self_eq_zero.mp h00)

/-- **Pugh–Shub theorem (1971), countability of non-ergodic times**: for an ergodic continuous
flow `ϕ : Flow ℝ M` preserving a Borel probability measure `μ` on a compact metric space `M`,
the set `{t : ℝ | ¬ Ergodic (ϕ t) μ}` of non-ergodic times is countable. -/
theorem countable_not_ergodic_flow_time {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (ϕ : Flow ℝ M) (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) :
    {t : ℝ | ¬ Ergodic (ϕ t) μ}.Countable := by
  let S_pos : Set ℝ := {t : ℝ | 0 < t ∧ ¬ Ergodic (ϕ t) μ}
  have hS_pos_sub : {t : ℝ | ¬ Ergodic (ϕ t) μ} ⊆ {0} ∪ S_pos ∪ Neg.neg '' S_pos := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · refine Or.inr ⟨-t, ⟨neg_pos.mpr hlt, ?_⟩, neg_neg t⟩
      rwa [← ergodic_flow_neg_iff ϕ μ (-t), neg_neg]
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨hgt, ht⟩)
  let bad : S_pos → ℤ × Lp ℂ 2 μ := fun τ ↦
    let h := exists_nonzero_freq_koopman_eigenfunction_of_not_ergodic μ ϕ hErg τ.property.1
        τ.property.2
    (h.choose, h.choose_spec.choose)
  let freq : S_pos → ℝ := fun τ ↦ ((bad τ).1 : ℝ) / τ.val
  have hfreq_spec (τ : S_pos) : (bad τ).1 ≠ 0 ∧ (bad τ).2 ≠ 0 ∧
      ∀ t : ℝ, Lp.compMeasurePreservingₗᵢ ℂ (ϕ t) (hErg.measurePreserving t) (bad τ).2 =
        Complex.exp (2 * Real.pi * Complex.I * (freq τ : ℂ) * t) • (bad τ).2 := by
    have h := exists_nonzero_freq_koopman_eigenfunction_of_not_ergodic μ ϕ hErg τ.property.1
        τ.property.2
    refine ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1, fun t ↦ ?_⟩
    simpa [bad, freq, mul_div_assoc] using h.choose_spec.choose_spec.2.2 t
  let unitVec : S_pos → Lp ℂ 2 μ := fun τ ↦ (‖(bad τ).2‖⁻¹ : ℂ) • (bad τ).2
  have hunit_norm (τ : S_pos) : ‖unitVec τ‖ = 1 := by
    have hne : ‖(bad τ).2‖ ≠ 0 := norm_ne_zero_iff.mpr (hfreq_spec τ).2.1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hne]
  have hunit_eig (τ : S_pos) (t : ℝ) :
      Lp.compMeasurePreservingₗᵢ ℂ (ϕ t) (hErg.measurePreserving t) (unitVec τ) =
        Complex.exp (2 * Real.pi * Complex.I * (freq τ : ℂ) * t) • unitVec τ := by
    dsimp only [unitVec]; rw [map_smul, (hfreq_spec τ).2.2 t, smul_comm]
  let Λ : Set ℝ := Set.range freq
  have hΛ_count : Λ.Countable := by
    let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    let rep : Λ → S_pos := fun lam ↦ lam.property.choose
    have hrep_eq (lam : Λ) : freq (rep lam) = lam.val := lam.property.choose_spec
    let ballOf : Λ → Set (Lp ℂ 2 μ) := fun lam ↦ Metric.ball (unitVec (rep lam)) (1 / 2)
    have hdisj : (Set.univ : Set Λ).PairwiseDisjoint ballOf := by
      intro lam₁ _ lam₂ _ hne
      have hdiff_ne : lam₁.val - lam₂.val ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)
      let t₀ : ℝ := (2 * (lam₁.val - lam₂.val))⁻¹
      let c₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (lam₁.val : ℂ) * t₀)
      let c₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (lam₂.val : ℂ) * t₀)
      have hc₁_norm : ‖c₁‖ = 1 := by
        rw [show c₁ = Complex.exp (((2 * Real.pi * lam₁.val * t₀ : ℝ) : ℂ) * Complex.I) by
          dsimp only [c₁]; congr 1; push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hc_ne : c₁ ≠ c₂ := by
        intro hceq
        have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((lam₁.val - lam₂.val : ℝ) : ℂ) * t₀) =
            1 := by
          have h1 : Complex.exp (2 * Real.pi * Complex.I * ((lam₁.val - lam₂.val : ℝ) : ℂ) * t₀) =
              c₁ * c₂⁻¹ := by
            rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1, hceq, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
        have hpi : 2 * Real.pi * Complex.I * ((lam₁.val - lam₂.val : ℝ) : ℂ) * t₀ =
            Real.pi * Complex.I := by
          have hdiff_c : (lam₁.val : ℂ) - (lam₂.val : ℂ) ≠ 0 := by exact_mod_cast hdiff_ne
          dsimp only [t₀]; push_cast; field_simp [hdiff_c]
        rw [hpi, Complex.exp_pi_mul_I] at hdiv
        norm_num at hdiv
      have horth : ⟪unitVec (rep lam₁), unitVec (rep lam₂)⟫_ℂ = 0 :=
        (hErg.measurePreserving t₀).inner_eq_zero_of_koopman_smul_of_norm_eq_one
          (by rw [hunit_eig (rep lam₁) t₀, hrep_eq lam₁])
          (by rw [hunit_eig (rep lam₂) t₀, hrep_eq lam₂]) hc₁_norm hc_ne
      have hdist_sq : ‖unitVec (rep lam₁) - unitVec (rep lam₂)‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), horth, hunit_norm, hunit_norm]; simp; norm_num
      have hdist_ge : 1 ≤ dist (unitVec (rep lam₁)) (unitVec (rep lam₂)) := by
        rw [dist_eq_norm]; nlinarith [norm_nonneg (unitVec (rep lam₁) - unitVec (rep lam₂))]
      exact Metric.ball_disjoint_ball (by linarith)
    have hcount_univ := hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      fun lam _ ↦ ⟨unitVec (rep lam), Metric.mem_ball_self (by norm_num)⟩
    simpa using hcount_univ.image Subtype.val
  have hS_pos_count : S_pos.Countable := by
    have hfib (lam : ℝ) : (freq ⁻¹' {lam}).Countable := by
      have hinj : Set.InjOn (fun τ : S_pos ↦ (bad τ).1) (freq ⁻¹' {lam}) := by
        intro τ₁ h₁ τ₂ h₂ heq
        dsimp only at heq; simp only [Set.mem_preimage, Set.mem_singleton_iff] at h₁ h₂
        have hlam_ne : lam ≠ 0 := by
          rw [← h₁]; exact div_ne_zero (Int.cast_ne_zero.mpr (hfreq_spec τ₁).1) τ₁.property.1.ne'
        have h1' : (τ₁.val : ℝ) = ((bad τ₁).1 : ℝ) / lam := by
          have : ((bad τ₁).1 : ℝ) / τ₁.val = lam := h₁
          field_simp [τ₁.property.1.ne', hlam_ne] at this ⊢; linarith
        have h2' : (τ₂.val : ℝ) = ((bad τ₂).1 : ℝ) / lam := by
          have : ((bad τ₂).1 : ℝ) / τ₂.val = lam := h₂
          field_simp [τ₂.property.1.ne', hlam_ne] at this ⊢; linarith
        exact Subtype.ext (by rw [h1', h2', heq])
      exact (Set.mapsTo_univ _ _).countable_of_injOn hinj Set.countable_univ
    let _ : Countable Λ := hΛ_count.to_subtype
    have hcount_S : (Set.univ : Set S_pos).Countable := by
      rw [show (Set.univ : Set S_pos) = ⋃ lam : Λ, freq ⁻¹' {lam.val} by
        ext τ; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
          true_iff]; exact ⟨⟨freq τ, Set.mem_range_self τ⟩, rfl⟩]
      exact Set.countable_iUnion fun lam ↦ hfib lam.val
    simpa using hcount_S.image Subtype.val
  exact Set.Countable.mono hS_pos_sub
    (((Set.countable_singleton 0).union hS_pos_count).union (hS_pos_count.image Neg.neg))

/-- **Pugh–Shub theorem (1971), existence of positive ergodic times**: every ergodic continuous
flow `ϕ : Flow ℝ M` preserving a Borel probability measure `μ` on a compact metric space `M` admits
a positive time `τ > 0` whose time-`τ` map `ϕ τ` is ergodic with respect to `μ`. -/
theorem exists_pos_ergodic_flow_time {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (ϕ : Flow ℝ M) (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) :
    ∃ τ : ℝ, 0 < τ ∧ Ergodic (ϕ τ) μ := by
  by_contra! h_none
  have hcount : (Set.Ioi (0 : ℝ)).Countable :=
    (countable_not_ergodic_flow_time μ ϕ hErg).mono fun τ hτ ↦ h_none τ hτ
  have hcard : Cardinal.mk (Set.Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcount
  rw [Cardinal.mk_Ioi_real] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

end PughShub

/-! ### 3. Abramov's time-scaling formula -/

section AbramovScaling

private lemma flow_iterate_eq {M : Type*} [TopologicalSpace M] (ϕ : Flow ℝ M) (t : ℝ) (k : ℕ) :
    (ϕ t)^[k] = ϕ ((k : ℝ) * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((k : ℝ) * t) t, ϕ.map_add]

/-- Time-reversal invariance of Kolmogorov–Sinai entropy along a continuous flow preserving a
probability measure: `kolmogorovSinaiEntropy (ϕ (-t)) μ = kolmogorovSinaiEntropy (ϕ t) μ`. -/
theorem kolmogorovSinaiEntropy_flow_neg {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ) (t : ℝ) :
    kolmogorovSinaiEntropy (ϕ (-t)) μ = kolmogorovSinaiEntropy (ϕ t) μ := by
  have hdyn_eq (P : Finpartition (Set.univ : Set M)) (hP : ∀ A ∈ P.parts, MeasurableSet A) :
      dynamicalPartitionEntropy (ϕ (-t)) μ P = dynamicalPartitionEntropy (ϕ t) μ P := by
    have hcomp (s₁ s₂ : ℝ) : ϕ s₁ ∘ ϕ s₂ = ϕ (s₁ + s₂) := by
      ext x; exact (ϕ.map_add s₁ s₂ x).symm
    have hpre_ref (n : ℕ) : (P.dynamicalRefinement (ϕ (-t)) (n + 1)).preimage (ϕ ((n : ℝ) * t)) =
        P.dynamicalRefinement (ϕ t) (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep2 : P.dynamicalRefinement (ϕ (-t)) (n + 2) =
            P ⊓ (P.dynamicalRefinement (ϕ (-t)) (n + 1)).preimage (ϕ (-t)) := rfl
        have hpre_shift :
            ((P.dynamicalRefinement (ϕ (-t)) (n + 1)).preimage (ϕ (-t))).preimage
              (ϕ (((n + 1 : ℕ) : ℝ) * t)) =
            (P.dynamicalRefinement (ϕ (-t)) (n + 1)).preimage (ϕ ((n : ℝ) * t)) := by
          rw [← Finpartition.preimage_comp, hcomp]; congr 2; push_cast; ring
        have htail : P.dynamicalRefinement (ϕ t) (n + 1) ⊓ P.preimage ((ϕ t)^[n + 1]) =
            P.dynamicalRefinement (ϕ t) (n + 2) :=
          (by rw [show n + 2 = (n + 1) + 1 from rfl, Finpartition.dynamicalRefinement_add,
            Finpartition.dynamicalRefinement_one] :
              P.dynamicalRefinement (ϕ t) (n + 2) = _).symm
        rw [hstep2, Finpartition.preimage_inf, hpre_shift, ih, ← flow_iterate_eq ϕ t (n + 1),
          inf_comm, htail]
    have hpent_eq (n : ℕ) :
        partitionEntropy μ (P.dynamicalRefinement (ϕ (-t)) n) =
          partitionEntropy μ (P.dynamicalRefinement (ϕ t) n) := by
      cases n with
      | zero => simp
      | succ n =>
        have hmeas_n : ∀ A ∈ (P.dynamicalRefinement (ϕ (-t)) (n + 1)).parts, MeasurableSet A :=
          fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP (hmp (-t)).measurable (n + 1)
        rw [← (hmp ((n : ℝ) * t)).partitionEntropy_preimage hmeas_n, hpre_ref n]
    rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
    congr 1; ext x; simp only [Set.mem_image]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ by rw [hpent_eq n]
  rw [kolmogorovSinaiEntropy_def, kolmogorovSinaiEntropy_def]
  congr 1; ext P; congr 1; ext hP; rw [hdyn_eq P hP]

private lemma kolmogorovSinaiEntropy_flow_one_le_inv_mul {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ)
    {α : ℝ} (hα : 0 < α) :
    kolmogorovSinaiEntropy (ϕ 1) μ ≤ ENNReal.ofReal α⁻¹ * kolmogorovSinaiEntropy (ϕ α) μ := by
  rw [kolmogorovSinaiEntropy_eq_iSup_zero_frontier (ϕ 1) μ (hmp 1)]
  refine iSup₂_le fun ξ hξ ↦ ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ ↦ ?_
  let ε : ℝ := (ε₀ : ℝ)
  have hε : 0 < ε := NNReal.coe_pos.mpr hε₀
  have htend := condPartitionEntropy_preimage_flow_tendsto_zero μ ϕ hmp.measurePreserving hξ.1 hξ.2
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp (htend (Metric.ball_mem_nhds 0 hε))
  obtain ⟨m, hm⟩ := exists_nat_gt (α / δ)
  have hm_pos : 0 < m := by exact_mod_cast (div_pos hα hδ).trans hm
  let h : ℝ := α / (m : ℝ)
  have hh_pos : 0 < h := div_pos hα (Nat.cast_pos.mpr hm_pos)
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    rw [div_lt_iff₀ hδ] at hm
    linarith
  let η : Finpartition (Set.univ : Set M) :=
    (Finset.univ : Finset (Fin (m + 1))).inf fun l ↦ ξ.preimage (ϕ ((l : ℝ) * h))
  have hη_meas : ∀ B ∈ η.parts, MeasurableSet B := by
    have hstep (s : Finset (Fin (m + 1))) :
        ∀ B ∈ (s.inf fun l ↦ ξ.preimage (ϕ ((l : ℝ) * h))).parts, MeasurableSet B := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro B hB; simp only [Finset.inf_empty] at hB
        have huniv_ne : (Set.univ : Set M) ≠ ⊥ := fun h0 ↦ one_ne_zero
          ((measure_univ (μ := μ)).symm.trans (by rw [h0, Set.bot_eq_empty, measure_empty]))
        rw [Finpartition.parts_top huniv_ne, Finset.mem_singleton] at hB
        exact hB ▸ MeasurableSet.univ
      | insert a s _ ih =>
        intro B hB; rw [Finset.inf_insert] at hB
        exact Finpartition.measurableSet_of_mem_inf
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 (hmp _).measurable) ih hB
    exact hstep Finset.univ
  have hstep_cond (j : ℕ) :
      ∃ k : ℕ, (k : ℝ) * α ≤ j ∧ (j : ℝ) < (k + 1 : ℕ) * α ∧
        condPartitionEntropy μ (ξ.preimage (ϕ j)) (η.preimage (ϕ ((k : ℝ) * α))) < ε := by
    let k : ℕ := ⌊(j : ℝ) / α⌋₊
    have hk_le : (k : ℝ) * α ≤ j :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (Nat.cast_nonneg j) hα.le))
        hα.le).trans_eq (div_mul_cancel₀ _ hα.ne')
    have hk_lt : (j : ℝ) < (k + 1 : ℕ) * α := by
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((j : ℝ) / α)) hα
      rw [div_mul_cancel₀ _ hα.ne'] at hmul
      exact_mod_cast hmul
    let r : ℝ := (j : ℝ) - (k : ℝ) * α
    have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
    have hka : ((k + 1 : ℕ) : ℝ) * α = (k : ℝ) * α + α := by push_cast; ring
    have hr_lt : r < α := sub_lt_iff_lt_add'.mpr (by linarith)
    let lNat : ℕ := ⌊r / h⌋₊
    have hl_lt : lNat < m := by
      rw [Nat.floor_lt (div_nonneg hr0 hh_pos.le)]
      calc
        r / h < α / h := div_lt_div_of_pos_right hr_lt hh_pos
        _ = m := by dsimp only [h]; field_simp [hh_pos.ne', hα.ne']
    let l : Fin (m + 1) := ⟨lNat, Nat.lt_succ_of_lt hl_lt⟩
    let s : ℝ := r - (l : ℝ) * h
    have hs0 : 0 ≤ s := by
      have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hr0 hh_pos.le)) hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
      exact sub_nonneg.mpr hmul
    have hs_lt : s < h := by
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (r / h)) hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne', add_mul, one_mul] at hmul
      dsimp only [s, l]; linarith
    have hs_cond : condPartitionEntropy μ (ξ.preimage (ϕ s)) ξ < ε := by
      have hball : -s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs0]
        exact hs_lt.trans hh_lt
      have hres : dist (condPartitionEntropy μ (ξ.preimage (ϕ (- -s))) ξ) 0 < ε :=
        Metric.mem_ball.mp (hδ_lt hball)
      rw [neg_neg, Real.dist_eq, sub_zero, abs_of_nonneg (condPartitionEntropy_nonneg (μ := μ)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 (hmp s).measurable) hξ.1)] at hres
      exact hres
    have hcomp_j : ξ.preimage (ϕ j) =
        (ξ.preimage (ϕ s)).preimage (ϕ ((l : ℝ) * h + (k : ℝ) * α)) := by
      rw [← Finpartition.preimage_comp]; congr 1; ext x
      rw [Function.comp_apply, ← ϕ.map_add]; congr 1; dsimp only [s, r]; ring
    have hcomp_η : η.preimage (ϕ ((k : ℝ) * α)) ≤ ξ.preimage (ϕ ((l : ℝ) * h + (k : ℝ) * α)) := by
      refine (Finpartition.preimage_mono (Finset.inf_le (Finset.mem_univ l)) _).trans_eq ?_
      rw [← Finpartition.preimage_comp]; congr 1; ext x; exact (ϕ.map_add _ _ x).symm
    have hpre_cond :
        condPartitionEntropy μ ((ξ.preimage (ϕ s)).preimage (ϕ ((l : ℝ) * h + (k : ℝ) * α)))
          (ξ.preimage (ϕ ((l : ℝ) * h + (k : ℝ) * α))) =
        condPartitionEntropy μ (ξ.preimage (ϕ s)) ξ := by
      rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
        (hmp _).partitionEntropy_preimage (fun _ ↦ Finpartition.measurableSet_of_mem_inf
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 (hmp s).measurable) hξ.1),
        (hmp _).partitionEntropy_preimage hξ.1]
    refine ⟨k, hk_le, hk_lt, ?_⟩
    calc
      condPartitionEntropy μ (ξ.preimage (ϕ j)) (η.preimage (ϕ ((k : ℝ) * α)))
        ≤ condPartitionEntropy μ (ξ.preimage (ϕ j))
            (ξ.preimage (ϕ ((l : ℝ) * h + (k : ℝ) * α))) :=
          condPartitionEntropy_mono_right (μ := μ)
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 (hmp j).measurable)
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hη_meas (hmp _).measurable) hcomp_η
      _ = condPartitionEntropy μ (ξ.preimage (ϕ s)) ξ := by rw [hcomp_j, hpre_cond]
      _ < ε := hs_cond
  have hmain_n (N : ℕ) :
      partitionEntropy μ (ξ.dynamicalRefinement (ϕ 1) N) ≤
        partitionEntropy μ (η.dynamicalRefinement (ϕ α) (⌊(N : ℝ) / α⌋₊ + 1)) + (N : ℝ) * ε := by
    let M : ℕ := ⌊(N : ℝ) / α⌋₊ + 1
    have hη_meas_M : ∀ B ∈ (η.dynamicalRefinement (ϕ α) M).parts, MeasurableSet B :=
      fun _ ↦ η.measurableSet_of_mem_dynamicalRefinement hη_meas (hmp α).measurable M
    have hξ_meas_N : ∀ A ∈ (ξ.dynamicalRefinement (ϕ 1) N).parts, MeasurableSet A :=
      fun _ ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ.1 (hmp 1).measurable N
    have hanti : partitionEntropy μ (ξ.dynamicalRefinement (ϕ 1) N) ≤
        partitionEntropy μ (η.dynamicalRefinement (ϕ α) M) +
          condPartitionEntropy μ (ξ.dynamicalRefinement (ϕ 1) N)
            (η.dynamicalRefinement (ϕ α) M) := by
      have := partitionEntropy_anti (μ := μ)
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hξ_meas_N hη_meas_M hC)
        (inf_le_left : _ ≤ ξ.dynamicalRefinement (ϕ 1) N)
      rwa [partitionEntropy_inf_eq_add_condPartitionEntropy] at this
    have hcond_sum (n : ℕ) : n ≤ N →
        condPartitionEntropy μ (ξ.dynamicalRefinement (ϕ 1) n) (η.dynamicalRefinement (ϕ α) M) ≤
          (n : ℝ) * ε := by
      induction n with
      | zero => intro _; simp [condPartitionEntropy_eq_zero_of_le μ le_top]
      | succ n ih =>
        intro hnN
        have hdyn_succ : ξ.dynamicalRefinement (ϕ 1) (n + 1) =
            ξ.dynamicalRefinement (ϕ 1) n ⊓ ξ.preimage ((ϕ 1)^[n]) := by
          rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
        have hsubadd := condPartitionEntropy_inf_le_add (μ := μ)
          (fun _ ↦ ξ.measurableSet_of_mem_dynamicalRefinement hξ.1 (hmp 1).measurable n)
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 ((hmp 1).iterate n).measurable)
          hη_meas_M
        rw [← hdyn_succ] at hsubadd
        obtain ⟨k, hk_le, _, hk_cond⟩ := hstep_cond n
        have hkM : k < M := Nat.lt_succ_of_le (Nat.le_floor (((le_div_iff₀ hα).mpr hk_le).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hnN)) hα.le)))
        have hle_M : η.dynamicalRefinement (ϕ α) M ≤ η.preimage (ϕ ((k : ℝ) * α)) := by
          rw [← flow_iterate_eq ϕ α k]
          have hrec (a b : ℕ) :
              η.dynamicalRefinement (ϕ α) (a + b) ≤ η.dynamicalRefinement (ϕ α) a := by
            induction b with
            | zero => simp
            | succ b ihb =>
              rw [← add_assoc, Finpartition.dynamicalRefinement_add,
                Finpartition.dynamicalRefinement_one]
              exact inf_le_left.trans ihb
          have h1 := hrec (k + 1) (M - (k + 1))
          rw [show (k + 1) + (M - (k + 1)) = M by omega] at h1
          refine h1.trans ?_
          rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
          exact inf_le_right
        have hcond_n : condPartitionEntropy μ (ξ.preimage ((ϕ 1)^[n]))
            (η.dynamicalRefinement (ϕ α) M) < ε := by
          rw [flow_iterate_eq ϕ 1 n, mul_one]
          exact (condPartitionEntropy_mono_right (μ := μ)
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hξ.1 (hmp n).measurable)
            hη_meas_M hle_M).trans_lt hk_cond
        have hadd_le : condPartitionEntropy μ (ξ.dynamicalRefinement (ϕ 1) n)
              (η.dynamicalRefinement (ϕ α) M) +
            condPartitionEntropy μ (ξ.preimage ((ϕ 1)^[n])) (η.dynamicalRefinement (ϕ α) M) ≤
            ((n + 1 : ℕ) : ℝ) * ε := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact add_le_add (ih (Nat.le_of_succ_le hnN)) hcond_n.le
        exact hsubadd.trans hadd_le
    exact hanti.trans (add_le_add_right (hcond_sum N le_rfl) _)
  have hM_tend : Tendsto (fun N : ℕ ↦ ⌊(N : ℝ) / α⌋₊ + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (b * α)
    exact ⟨N₀, fun N hN ↦ (Nat.le_floor ((le_div_iff₀ hα).mpr
      (hN₀.trans (Nat.cast_le.mpr hN)))).trans (Nat.le_succ _)⟩
  have hratio_tend : Tendsto (fun N : ℕ ↦ ((⌊(N : ℝ) / α⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 α⁻¹) := by
    have hlow : ∀ᶠ N : ℕ in atTop, α⁻¹ ≤ ((⌊(N : ℝ) / α⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ) :=
      (eventually_ge_atTop 1).mono fun N hN ↦ by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
        simpa [div_eq_mul_inv, mul_comm α⁻¹ (N : ℝ)] using (Nat.lt_floor_add_one ((N : ℝ) / α)).le
    have hhigh : ∀ᶠ N : ℕ in atTop,
        ((⌊(N : ℝ) / α⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ α⁻¹ + 1 / (N : ℝ) :=
      (eventually_ge_atTop 1).mono fun N hN ↦ by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hα.le)
        rw [Nat.cast_add, Nat.cast_one, add_div]
        exact add_le_add_left ((div_le_iff₀ hN_pos).mpr
          (hle.trans_eq (by rw [div_eq_mul_inv, mul_comm]))) _
    have hlim_hi : Tendsto (fun N : ℕ ↦ α⁻¹ + 1 / (N : ℝ)) atTop (𝓝 (α⁻¹ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim_hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlow hhigh
  have hle_real : dynamicalPartitionEntropy (ϕ 1) μ ξ ≤
      α⁻¹ * dynamicalPartitionEntropy (ϕ α) μ η + ε := by
    refine le_of_tendsto_of_tendsto ((hmp 1).tendsto_partitionEntropy_div hξ.1)
      ((hratio_tend.mul (((hmp α).tendsto_partitionEntropy_div hη_meas).comp hM_tend)).add_const ε)
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hM_pos : (0 : ℝ) < (⌊(N : ℝ) / α⌋₊ + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    refine (div_le_div_of_nonneg_right (hmain_n N) hN_pos.le).trans_eq ?_
    rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']; congr 1
    dsimp only [Function.comp_apply]
    field_simp [hN_pos.ne', hM_pos.ne']
  have hks_η : ENNReal.ofReal (dynamicalPartitionEntropy (ϕ α) μ η) ≤
      kolmogorovSinaiEntropy (ϕ α) μ :=
    kolmogorovSinaiEntropy_def (ϕ α) μ ▸ le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set M))
      (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy (ϕ α) μ P))
      η hη_meas
  exact (ENNReal.ofReal_le_ofReal hle_real).trans (ENNReal.ofReal_add_le.trans <| by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)]
    exact add_le_add (mul_le_mul_right hks_η _) ENNReal.ofReal_coe_nnreal.le)

/-- **Abramov's time-scaling formula (1959)**: for any continuous flow `ϕ : Flow ℝ M` preserving
a Borel probability measure `μ` on a pseudometric space `M` (in particular, any compact metric
space) and every `t : ℝ`,
`kolmogorovSinaiEntropy (ϕ t) μ = ENNReal.ofReal |t| * kolmogorovSinaiEntropy (ϕ 1) μ`. -/
theorem kolmogorovSinaiEntropy_flow_apply {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ) (t : ℝ) :
    kolmogorovSinaiEntropy (ϕ t) μ = ENNReal.ofReal |t| * kolmogorovSinaiEntropy (ϕ 1) μ := by
  have hpos {α : ℝ} (hα : 0 < α) :
      kolmogorovSinaiEntropy (ϕ α) μ = ENNReal.ofReal α * kolmogorovSinaiEntropy (ϕ 1) μ := by
    let ψ : Flow ℝ M :=
      { toFun := fun s ↦ ϕ (α * s)
        cont' := ϕ.continuous (continuous_const.mul continuous_fst) continuous_snd
        map_add' := fun s₁ s₂ x ↦ by rw [mul_add, ϕ.map_add]
        map_zero' := fun x ↦ by simp }
    have hle₁ := kolmogorovSinaiEntropy_flow_one_le_inv_mul ϕ μ hmp hα
    have hle₂ := kolmogorovSinaiEntropy_flow_one_le_inv_mul ψ μ (fun s ↦ hmp (α * s))
      (inv_pos.mpr hα)
    rw [show ψ 1 = ϕ α by simp [ψ], show ψ α⁻¹ = ϕ 1 by simp [ψ, mul_inv_cancel₀ hα.ne'],
      inv_inv] at hle₂
    refine le_antisymm hle₂ ((mul_le_mul_right hle₁ _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα.le, mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one,
      one_mul]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, ← kolmogorovSinaiEntropy_flow_neg ϕ μ hmp t]; exact hpos (neg_pos.mpr hlt)
  · simp [kolmogorovSinaiEntropy_id]
  · rw [abs_of_pos hgt]; exact hpos hgt

end AbramovScaling

/-! ### 4. Concrete witness on `AddCircle (1 : ℝ)` -/

section CircleWitness

/-- **Concrete Pugh–Shub witness on `AddCircle (1 : ℝ)`**: for the unit-speed circle translation
flow on `AddCircle (1 : ℝ)` with normalized Haar measure `volume`, the family is ergodic and the
time-`1` map is not ergodic, yet positive ergodic times exist. -/
theorem exists_pos_ergodic_circleTranslationFlow_time :
    ∃ (ϕ : Flow ℝ (AddCircle (1 : ℝ))),
      (∀ t x, ϕ t x = x + (t : AddCircle (1 : ℝ))) ∧
      IsFamilyErgodic (fun t : ℝ ↦ ϕ t) (volume : Measure (AddCircle (1 : ℝ))) ∧
      ¬ Ergodic (ϕ 1) (volume : Measure (AddCircle (1 : ℝ))) ∧
      ∃ τ : ℝ, 0 < τ ∧ Ergodic (ϕ τ) (volume : Measure (AddCircle (1 : ℝ))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩
  let ϕ : Flow ℝ (AddCircle (1 : ℝ)) :=
    { toFun := circleTranslationFlow
      cont' := continuous_snd.add (continuous_quotient_mk'.comp continuous_fst)
      map_add' := fun s t x ↦ by rw [add_comm s t]; exact circleTranslationFlow_add t s x
      map_zero' := circleTranslationFlow_zero }
  have hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) (volume : Measure (AddCircle (1 : ℝ))) :=
    fun t ↦ measurePreserving_add_right volume (t : AddCircle (1 : ℝ))
  have hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) (volume : Measure (AddCircle (1 : ℝ))) := by
    refine ⟨hmp, fun s hs hinv ↦ ?_⟩
    have hτ_erg : Ergodic (ϕ √2) (volume : Measure (AddCircle (1 : ℝ))) := by
      change Ergodic (· + ((√2 : ℝ) : AddCircle (1 : ℝ))) volume
      rw [AddCircle.ergodic_add_right]
      by_contra hord
      have hzero : addOrderOf ((√2 : ℝ) : AddCircle (1 : ℝ)) •
          ((√2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        addOrderOf_nsmul_eq_zero ((√2 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hzero
      obtain ⟨k, hk⟩ := hzero
      have hrat : √2 = (k : ℝ) / (addOrderOf ((√2 : ℝ) : AddCircle (1 : ℝ)) : ℝ) := by
        have hne : (addOrderOf ((√2 : ℝ) : AddCircle (1 : ℝ)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hord
        rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
        field_simp [hne]; linarith
      exact irrational_sqrt_two.ne_rational k (addOrderOf ((√2 : ℝ) : AddCircle (1 : ℝ))) hrat
    exact hτ_erg.measure_self_or_compl_eq_zero hs.nullMeasurableSet (hinv √2)
  exact ⟨ϕ, fun _ _ ↦ rfl, hErg, not_ergodic_circleTranslationFlow_one,
    exists_pos_ergodic_flow_time volume ϕ hErg⟩

end CircleWitness

end MeasureTheory
