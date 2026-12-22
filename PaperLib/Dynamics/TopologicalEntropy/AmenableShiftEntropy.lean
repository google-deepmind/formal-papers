/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import PaperLib.Dynamics.TopologicalEntropy.GroupAction
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Topology.Metrizable.Urysohn
import PaperLib.Dynamics.TopologicalEntropy.AmenableVariational
import TauCeti.MeasureTheory.Constructions.Cylinder.Approximation
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Full-Shift Topological Entropy, Generator Theorem, and Maximal-Entropy Uniqueness

This module equips generalized Bernoulli shifts `MulAction.BernoulliShift G K` (`K^G`) with their
product topology, Hausdorff, compact, second-countable, Borel, continuous-action, and metrizability
instances, and establishes the exact topological and Kolmogorov–Sinai entropy theory over countable
amenable groups with finite discrete alphabets:

1. `Dynamics.actionCoverEntropy_bernoulliShift_eq_log_card`: exact open-cover topological entropy
   `h_top(G ↷ Ω_G(K)) = log |K|` along any Følner sequence of a countable group `G` over a finite
   nonempty discrete alphabet `K`.
2. `MulAction.BernoulliShift.amenableKSEntropy_eq_coordPartition`: finite-partition generator
   theorem showing `h_μ(G ↷ Ω_G(K)) = h_μ(G, coordPartition G P₀)` for every `G`-invariant Borel
   probability measure `μ` on `Ω_G(K)`.
3. `MulAction.BernoulliShift.amenableKSEntropy_le_log_card` and
   `MulAction.BernoulliShift.eq_uniformOn_of_amenableKSEntropy_eq_log_card`: sharp entropy upper
   bound `h_μ(G ↷ Ω_G(K)) ≤ log |K|` and uniqueness of the uniform Bernoulli product measure
   `measure G (uniformOn Set.univ)` among `G`-invariant probability measures of maximal entropy
   `log |K|`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MulAction.BernoulliShift.instTopologicalSpace`, `MulAction.BernoulliShift.instT2Space`,
  `MulAction.BernoulliShift.instCompactSpace`,
  `MulAction.BernoulliShift.instSecondCountableTopology`, `MulAction.BernoulliShift.instBorelSpace`,
  `MulAction.BernoulliShift.instContinuousConstSMul`: product topological, Borel, and continuous
  shift-action instances on `MulAction.BernoulliShift G K`.

## Main results

- `MulAction.BernoulliShift.metrizableSpace`: metrizability of `BernoulliShift G K` for
  countable `G` and finite discrete `K`.
- `Dynamics.actionCoverEntropy_bernoulliShift_eq_log_card`: exact open-cover topological entropy
  of generalized Bernoulli shifts over finite alphabets.
- `MulAction.BernoulliShift.amenableKSEntropy_eq_coordPartition`: coordinate-partition generator
  formula for arbitrary invariant probability measures on `BernoulliShift G K`.
- `MulAction.BernoulliShift.amenableKSEntropy_le_log_card`,
  `MulAction.BernoulliShift.eq_uniformOn_of_amenableKSEntropy_eq_log_card`: maximal-entropy
  bound and uniqueness of the uniform Bernoulli measure.

## References

* D. Kerr and H. Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, Springer, 2016, Theorem 9.8 and Example 9.41, `doi:10.1007/978-3-319-49847-8`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer, 2010, `doi:10.1007/978-3-642-14034-1`.
* Junhao Chen, Jie Zou, *The Borel Distinguishing Number of Schreier Graphs*, arXiv:2609.15003
  (2026) (source licensed under CC BY 4.0).

## Tags

Bernoulli shift, topological entropy, Kolmogorov–Sinai entropy, generator theorem, measure of
maximal entropy, amenable group
-/

public section

open ENNReal EReal Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped Pointwise symmDiff Topology

private lemma log_nat_eq_ereal_shift {k : ℕ} (hk : 0 < k) :
    ENNReal.log (k : ℝ≥0∞) = (Real.log k : EReal) := by
  rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
    ENNReal.toReal_natCast]

private lemma sum_erase_empty_image_shift {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private lemma abs_measureReal_sub_le_symmDiff_shift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) :=
  abs_sub_le_iff.mpr
    ⟨(by linarith [measureReal_inter_add_sdiff (μ := μ) hB (s := A),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := A) (t := B))] :
        μ.real A - μ.real B ≤ μ.real (A \ B)).trans (measureReal_mono fun _ ↦ Or.inl),
     (by linarith [measureReal_inter_add_sdiff (μ := μ) hA (s := B),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := B) (t := A))] :
        μ.real B - μ.real A ≤ μ.real (B \ A)).trans (measureReal_mono fun _ ↦ Or.inr)⟩

open Classical in
private lemma sum_parts_splitPartition_univ_shift {X M : Type*} [AddCommMonoid M]
    {E : Set X} (hne : E ≠ Eᶜ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (Finpartition.splitPartition (Set.univ : Set X) E).parts, g C = g E + g Eᶜ := by
  rw [Finpartition.parts_splitPartition, Set.bot_eq_empty, Set.univ_inter,
    ← Set.compl_eq_univ_sdiff]
  by_cases h0 : (∅ : Set X) ∈ ({E, Eᶜ} : Finset (Set X))
  · have hadd := Finset.add_sum_erase ({E, Eᶜ} : Finset (Set X)) g h0
    rw [hg, zero_add, Finset.sum_pair hne] at hadd; exact hadd
  · rw [Finset.erase_eq_of_notMem h0, Finset.sum_pair hne]

open Classical in
private lemma condPartitionEntropy_splitPartition_univ_lt_of_forall_dist_shift {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {B A : Set X}, MeasurableSet B → MeasurableSet A → μ.real (B ∆ A) < δ →
      condPartitionEntropy μ (Finpartition.splitPartition (Set.univ : Set X) B)
        (Finpartition.splitPartition (Set.univ : Set X) A) < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn :
      UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1)) (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun {B A} hB hA hsd ↦ ?_⟩
  let P := Finpartition.splitPartition (Set.univ : Set X) B
  let Q := Finpartition.splitPartition (Set.univ : Set X) A
  have hne (E : Set X) : E ≠ Eᶜ := fun h ↦ by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ; simpa using Set.ext_iff.mp h x
  have hmemIcc (E : Set X) : μ.real E ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq (by simp)⟩
  have hPA : partitionEntropy μ Q = Real.negMulLog (μ.real A) + Real.negMulLog (μ.real Aᶜ) := by
    rw [partitionEntropy_def]; exact sum_parts_splitPartition_univ_shift (hne A) _ (by simp)
  have hPBA : partitionEntropy μ (P ⊓ Q) =
      Real.negMulLog (μ.real (B ∩ A)) + Real.negMulLog (μ.real (B ∩ Aᶜ)) +
        Real.negMulLog (μ.real (Bᶜ ∩ A)) + Real.negMulLog (μ.real (Bᶜ ∩ Aᶜ)) := by
    have hdisj : ((P.parts ×ˢ Q.parts : Finset (Set X × Set X)) :
        Set (Set X × Set X)).PairwiseDisjoint (fun pq ↦ pq.1 ∩ pq.2) := fun pq₁ h₁ pq₂ h₂ h12 ↦ by
      rcases ne_or_eq pq₁.1 pq₂.1 with h1 | h1
      · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
          fun h2 ↦ h12 (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
    have hinner (E : Set X) : ∑ F ∈ Q.parts, Real.negMulLog (μ.real (E ∩ F)) =
        Real.negMulLog (μ.real (E ∩ A)) + Real.negMulLog (μ.real (E ∩ Aᶜ)) :=
      sum_parts_splitPartition_univ_shift (hne A) (fun F ↦ Real.negMulLog (μ.real (E ∩ F)))
        (by simp)
    rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty,
      sum_erase_empty_image_shift (P.parts ×ˢ Q.parts) _ hdisj _ (by simp), Finset.sum_product]
    simp_rw [hinner]; rw [sum_parts_splitPartition_univ_shift (hne B)
      (fun E ↦ Real.negMulLog (μ.real (E ∩ A)) + Real.negMulLog (μ.real (E ∩ Aᶜ))) (by simp)]; ring
  have hsub_l : B \ A ⊆ B ∆ A := fun _ hx ↦ Or.inl hx
  have hsub_r : A \ B ⊆ B ∆ A := fun _ hx ↦ Or.inr hx
  have hd₁ : dist (μ.real (B ∩ A)) (μ.real A) < δ := Real.dist_eq _ _ ▸
    (abs_measureReal_sub_le_symmDiff_shift (hB.inter hA) hA).trans_lt
      ((measureReal_mono (by intro x; simp [Set.mem_symmDiff]; tauto)).trans_lt hsd)
  have hd₂ : dist (μ.real (Bᶜ ∩ Aᶜ)) (μ.real Aᶜ) < δ := Real.dist_eq _ _ ▸
    (abs_measureReal_sub_le_symmDiff_shift (hB.compl.inter hA.compl) hA.compl).trans_lt
      ((measureReal_mono (by intro x; simp [Set.mem_symmDiff]; tauto)).trans_lt hsd)
  have hd₃ : dist (μ.real (B ∩ Aᶜ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub_l).trans_lt hsd
  have hd₄ : dist (μ.real (Bᶜ ∩ A)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Set.inter_comm]
    exact (measureReal_mono hsub_r).trans_lt hsd
  have hm₁ := hmod _ (hmemIcc _) _ (hmemIcc _) hd₁; have hm₂ := hmod _ (hmemIcc _) _ (hmemIcc _) hd₂
  have hm₃ := hmod _ (hmemIcc _) 0 ⟨le_rfl, zero_le_one⟩ hd₃
  have hm₄ := hmod _ (hmemIcc _) 0 ⟨le_rfl, zero_le_one⟩ hd₄
  rw [Real.dist_eq] at hm₁ hm₂ hm₃ hm₄; rw [Real.negMulLog_zero, sub_zero] at hm₃ hm₄
  change condPartitionEntropy μ P Q < ε; rw [condPartitionEntropy_def, hPBA, hPA]
  linarith [le_abs_self (Real.negMulLog (μ.real (B ∩ A)) - Real.negMulLog (μ.real A)),
    le_abs_self (Real.negMulLog (μ.real (Bᶜ ∩ Aᶜ)) - Real.negMulLog (μ.real Aᶜ)),
    le_abs_self (Real.negMulLog (μ.real (B ∩ Aᶜ))),
    le_abs_self (Real.negMulLog (μ.real (Bᶜ ∩ A)))]

private lemma measurableSet_of_mem_finset_inf_shift {α X : Type*} [MeasurableSpace X] (s : Finset α)
    (f : α → Finpartition (Set.univ : Set X))
    (hf : ∀ a ∈ s, ∀ B ∈ (f a).parts, MeasurableSet B) :
    ∀ E ∈ (s.inf f).parts, MeasurableSet E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ hE ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hE)) ▸ .univ
  | insert a s _ ih =>
    intro E hE; rw [Finset.inf_insert] at hE
    exact Finpartition.measurableSet_of_mem_inf (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) hE

private lemma condPartitionEntropy_inf_finset_le_shift {α X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Finset α)
    (f : α → Finpartition (Set.univ : Set X)) (hf : ∀ a ∈ s, ∀ B ∈ (f a).parts, MeasurableSet B)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ C ∈ P.parts, MeasurableSet C) :
    condPartitionEntropy μ (s.inf f) P ≤ ∑ a ∈ s, condPartitionEntropy μ (f a) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condPartitionEntropy_eq_zero_of_le μ le_top]
  | insert a s has ih =>
    have hsM : ∀ b ∈ s, ∀ B ∈ (f b).parts, MeasurableSet B :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.inf_insert, Finset.sum_insert has]
    exact (condPartitionEntropy_inf_le_add (hf a (Finset.mem_insert_self a s))
      (measurableSet_of_mem_finset_inf_shift s f hsM) hP).trans (add_le_add le_rfl (ih hsM))

private lemma sum_negMulLog_le_and_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) :
    (∑ i : ι, Real.negMulLog (w i) ≤ Real.log (Fintype.card ι)) ∧
      (∑ i : ι, Real.negMulLog (w i) = Real.log (Fintype.card ι) →
        ∀ i : ι, w i = (Fintype.card ι : ℝ)⁻¹) := by
  let N : ℝ := Fintype.card ι
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmul (i : ι) :
      Real.negMulLog (N * w i) = w i * Real.negMulLog N + N * Real.negMulLog (w i) := by
    rw [mul_comm N (w i), Real.negMulLog_mul, add_comm]
  have hle_i (i : ι) : Real.negMulLog (N * w i) ≤ 1 - N * w i :=
    Real.negMulLog_le_one_sub_self (mul_nonneg hN_pos.le (hw0 i))
  have hsum_eq : ∑ i : ι, Real.negMulLog (N * w i) =
      N * (∑ i : ι, Real.negMulLog (w i) - Real.log N) := by
    calc ∑ i : ι, Real.negMulLog (N * w i)
        = ∑ i : ι, (w i * Real.negMulLog N + N * Real.negMulLog (w i)) :=
            Finset.sum_congr rfl fun i _ ↦ hmul i
      _ = (∑ i : ι, w i) * Real.negMulLog N + N * ∑ i : ι, Real.negMulLog (w i) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = N * (∑ i : ι, Real.negMulLog (w i) - Real.log N) := by
            rw [hw1, one_mul, Real.negMulLog]; ring
  have hrhs : ∑ i : ι, (1 - N * w i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, _root_.nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hw1, mul_one, _root_.sub_self]
  have hsum_le : ∑ i : ι, Real.negMulLog (N * w i) ≤ 0 :=
    (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq hrhs
  have hent_le : ∑ i : ι, Real.negMulLog (w i) ≤ Real.log N := by
    have hsub_le : ∑ i : ι, Real.negMulLog (w i) - Real.log N ≤ 0 :=
      nonpos_of_mul_nonpos_right (hsum_eq ▸ hsum_le) hN_pos
    linarith
  refine ⟨hent_le, fun heq i₀ ↦ ?_⟩
  by_contra hne
  have hne1 : N * w i₀ ≠ 1 := fun h1 ↦ hne <| by
    calc w i₀ = (N * w i₀) / N := by field_simp [hN_pos.ne']
      _ = 1 / N := by rw [h1]
      _ = N⁻¹ := one_div N
  have hlt_i₀ : Real.negMulLog (N * w i₀) < 1 - N * w i₀ :=
    Real.negMulLog_lt_one_sub_self (mul_nonneg hN_pos.le (hw0 i₀)) hne1
  have hsum_lt : ∑ i : ι, Real.negMulLog (N * w i) < 0 :=
    (Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩).trans_eq hrhs
  have hzero : ∑ i : ι, Real.negMulLog (N * w i) = 0 := by
    rw [hsum_eq, heq, _root_.sub_self, mul_zero]
  linarith

namespace MulAction

namespace BernoulliShift

/-- Product topology on `MulAction.BernoulliShift G K`. -/
instance instTopologicalSpace {G K : Type*} [TopologicalSpace K] :
    TopologicalSpace (BernoulliShift G K) :=
  inferInstanceAs (TopologicalSpace (G → K))

/-- `BernoulliShift G K` is Hausdorff when `K` is Hausdorff. -/
instance instT2Space {G K : Type*} [TopologicalSpace K] [T2Space K] :
    T2Space (BernoulliShift G K) :=
  inferInstanceAs (T2Space (G → K))

/-- `BernoulliShift G K` is compact when `K` is compact. -/
instance instCompactSpace {G K : Type*} [TopologicalSpace K] [CompactSpace K] :
    CompactSpace (BernoulliShift G K) :=
  inferInstanceAs (CompactSpace (G → K))

/-- `BernoulliShift G K` is second-countable when `G` is countable and `K` is second-countable. -/
instance instSecondCountableTopology {G K : Type*} [Countable G] [TopologicalSpace K]
    [SecondCountableTopology K] :
    SecondCountableTopology (BernoulliShift G K) :=
  inferInstanceAs (SecondCountableTopology (G → K))

/-- Product Borel σ-algebra coincides with the Borel σ-algebra of the product topology on
`BernoulliShift G K` when `G` is countable and `K` is second-countable Borel. -/
instance instBorelSpace {G K : Type*} [Countable G] [TopologicalSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] :
    BorelSpace (BernoulliShift G K) :=
  inferInstanceAs (BorelSpace (G → K))

/-- Left shift by each `g : G` is continuous on `BernoulliShift G K`. -/
instance instContinuousConstSMul {G K : Type*} [Group G] [TopologicalSpace K] :
    ContinuousConstSMul G (BernoulliShift G K) where
  continuous_const_smul g := continuous_pi fun h ↦ continuous_apply (g⁻¹ * h)

/-- For countable `G` and finite discrete `K`, `BernoulliShift G K` is metrizable. -/
theorem metrizableSpace {G K : Type*} [Countable G] [Finite K] [TopologicalSpace K]
    [DiscreteTopology K] : TopologicalSpace.MetrizableSpace (BernoulliShift G K) := by
  let _ : SecondCountableTopology K := inferInstance
  let _ : T3Space K := inferInstance
  let _ : T2Space (BernoulliShift G K) := inferInstance
  let _ : RegularSpace (BernoulliShift G K) :=
    inferInstanceAs (RegularSpace (G → K))
  infer_instance

end BernoulliShift

end MulAction

namespace Dynamics

section BernoulliShiftEntropy

private lemma card_inv_finset_mul_le {G : Type*} [Group G] [DecidableEq G]
    (E H : Finset G) :
    (E.image Inv.inv * H).card ≤ E.card + ∑ h ∈ H, ((h⁻¹ • E) ∆ E).card := by
  have hsub : E.image Inv.inv * H ⊆
      E.image Inv.inv ∪ H.biUnion (fun h ↦ ((h⁻¹ • E) ∆ E).image Inv.inv) := by
    intro x hx
    obtain ⟨u, hu, h, hh, rfl⟩ := Finset.mem_mul.mp hx
    by_cases hmem : u * h ∈ E.image Inv.inv
    · exact Finset.mem_union_left _ hmem
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
      have hne : h⁻¹ * e ∉ E := fun hE ↦
        hmem (Finset.mem_image.mpr ⟨h⁻¹ * e, hE, by rw [mul_inv_rev, _root_.inv_inv]⟩)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr
        ⟨h⁻¹ * e, Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hne⟩),
          by rw [mul_inv_rev, _root_.inv_inv]⟩⟩)
  calc (E.image Inv.inv * H).card
      ≤ (E.image Inv.inv ∪ H.biUnion (fun h ↦ ((h⁻¹ • E) ∆ E).image Inv.inv)).card :=
          Finset.card_le_card hsub
    _ ≤ (E.image Inv.inv).card +
          (H.biUnion (fun h ↦ ((h⁻¹ • E) ∆ E).image Inv.inv)).card := Finset.card_union_le _ _
    _ ≤ E.card + ∑ h ∈ H, (((h⁻¹ • E) ∆ E).image Inv.inv).card := by
          rw [Finset.card_image_of_injective E inv_injective]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = E.card + ∑ h ∈ H, ((h⁻¹ • E) ∆ E).card := by
          simp_rw [Finset.card_image_of_injective _ inv_injective]

/-- **Exact open-cover topological entropy of a generalized Bernoulli shift
(Kerr–Li 2016, Example 9.41)**: for any countable group `G`, Følner sequence `F : ℕ → Finset G`, and
finite nonempty discrete alphabet `K`, `h_top(G ↷ K^G) = log |K|`. -/
theorem actionCoverEntropy_bernoulliShift_eq_log_card
    {G K : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [Fintype K] [Nonempty K] [TopologicalSpace K] [DiscreteTopology K] :
    actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
        (Set.univ : Set (MulAction.BernoulliShift G K)) =
      ENNReal.log (Fintype.card K : ℝ≥0∞) := by
  classical
  let instMeasK : MeasurableSpace K := ⊤
  let instMetric : MetricSpace (MulAction.BernoulliShift G K) :=
    @TopologicalSpace.metrizableSpaceMetric (MulAction.BernoulliShift G K) _
      MulAction.BernoulliShift.metrizableSpace
  refine le_antisymm ?_ ?_
  · -- Step 1: Upper bound: refine an arbitrary open cover by cylinders over a finite set `H`.
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    have hcyl_cov : ∀ ω : MulAction.BernoulliShift G K,
        ∃ (H : Finset G) (U : Set (MulAction.BernoulliShift G K)),
          U ∈ 𝒰 ∧ {ω' : MulAction.BernoulliShift G K | ∀ h ∈ H, ω' h = ω h} ⊆ U := fun ω ↦ by
      obtain ⟨U, hU𝒰, hωU⟩ := Set.mem_sUnion.mp (h𝒰.2 (Set.mem_univ ω))
      have hopen : IsOpen (U : Set (G → K)) := h𝒰.1 U hU𝒰
      obtain ⟨I, V, hIV, hmem⟩ := isOpen_pi_iff.mp hopen ω hωU
      refine ⟨I, U, hU𝒰, fun ω' hω' ↦ hmem fun i hi ↦ ?_⟩
      change ω' i ∈ V i
      rw [hω' i hi]
      exact (hIV i hi).2
    choose Hω Uω hUω_mem hcyl_sub using hcyl_cov
    let cyl (ω : MulAction.BernoulliShift G K) : Set (MulAction.BernoulliShift G K) :=
      {ω' | ∀ h ∈ Hω ω, ω' h = ω h}
    have hcyl_open (ω : MulAction.BernoulliShift G K) : IsOpen (cyl ω) := by
      have heq : cyl ω =
          ⋂ h : Hω ω, (fun ω' : MulAction.BernoulliShift G K ↦ ω' h.val) ⁻¹' {ω h.val} := by
        ext ω'; simp [cyl]
      rw [heq]
      exact isOpen_iInter_of_finite fun _ ↦ isOpen_discrete _ |>.preimage (continuous_apply _)
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover cyl hcyl_open
      (fun ω _ ↦ Set.mem_iUnion.mpr ⟨ω, fun _ _ ↦ rfl⟩)
    let H : Finset G := insert 1 (t.biUnion Hω)
    have hH_sub (ω : MulAction.BernoulliShift G K) :
        ∃ U ∈ 𝒰, {ω' : MulAction.BernoulliShift G K | ∀ h ∈ H, ω' h = ω h} ⊆ U := by
      obtain ⟨ω₀, hω₀t, hmem₀⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ ω))
      refine ⟨Uω ω₀, hUω_mem ω₀, fun ω' hω' ↦ hcyl_sub ω₀ fun h hh ↦ ?_⟩
      have hhH : h ∈ H := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ω₀, hω₀t, hh⟩)
      exact (hω' h hhH).trans (hmem₀ h hh)
    -- Step 2: Bound the dynamical subcover cardinality along `F n` via `|(F n)⁻¹ * H|` and Følner
    -- invariance, then pass to `limsup`.
    obtain ⟨k₀⟩ := ‹Nonempty K›
    have hsub_le (n : ℕ) :
        subcoverMincard (Set.univ : Set (MulAction.BernoulliShift G K))
            (actionDynSetCover (F n : Set G) 𝒰) ≤
          ((Fintype.card K ^ ((F n).image Inv.inv * H).card : ℕ) : ℕ∞) := by
      let S_n : Finset G := (F n).image Inv.inv * H
      let extFn (u : S_n → K) : MulAction.BernoulliShift G K :=
        MulAction.BernoulliShift.ofFn fun g : G ↦ if hg : g ∈ S_n then u ⟨g, hg⟩ else k₀
      choose U_ug hU_ug_mem hU_ug_sub using fun (u : S_n → K) (g : (F n : Set G)) ↦
        hH_sub ((g : G) • extFn u)
      let cell (u : S_n → K) : Set (MulAction.BernoulliShift G K) :=
        ⋂ g : (F n : Set G), (fun ω ↦ (g : G) • ω) ⁻¹' U_ug u g
      have hcell_mem (u : S_n → K) : cell u ∈ actionDynSetCover (F n : Set G) 𝒰 :=
        (mem_actionDynSetCover_of_nonempty (show ((F n : Set G)).Nonempty from hFne n)).mpr
          ⟨U_ug u, hU_ug_mem u, rfl⟩
      have hcell_cov : Set.univ ⊆ ⋃ E ∈ (Finset.univ.image cell), E := fun ω _ ↦ by
        let u : S_n → K := fun g ↦ ω g.val
        refine Set.mem_iUnion₂.mpr ⟨cell u, Finset.mem_image_of_mem cell (Finset.mem_univ u),
          Set.mem_iInter.mpr fun g ↦ Set.mem_preimage.mpr (hU_ug_sub u g fun h hh ↦ ?_)⟩
        have hmemS : (g : G)⁻¹ * h ∈ S_n := Finset.mem_mul.mpr
          ⟨(g : G)⁻¹, Finset.mem_image_of_mem Inv.inv g.property, h, hh, rfl⟩
        simp [MulAction.BernoulliShift.smul_apply, extFn, hmemS, u]
      have hsub_cov : ∀ E ∈ (Finset.univ.image cell),
          E ∈ actionDynSetCover (F n : Set G) 𝒰 := by
        intro E hE
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hE
        exact hcell_mem u
      exact (subcoverMincard_le_card hsub_cov hcell_cov).trans
        (WithTop.coe_le_coe.mpr (Finset.card_image_le.trans_eq (by simp [S_n])))
    rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
    have hlog_card : ENNReal.log (Fintype.card K : ℝ≥0∞) =
        (Real.log (Fintype.card K) : EReal) := log_nat_eq_ereal_shift Fintype.card_pos
    have hlog_nn : 0 ≤ Real.log (Fintype.card K) := Real.log_natCast_nonneg _
    let upperSeq : ℕ → ℝ := fun n ↦
      (1 + ∑ h ∈ H, (((h⁻¹ • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) *
        Real.log (Fintype.card K)
    have hlim_upper : Tendsto (fun n ↦ (upperSeq n : EReal)) atTop
        (𝓝 ((Real.log (Fintype.card K) : ℝ) : EReal)) := by
      have hsum_tendsto :
          Tendsto (fun n ↦ ∑ h ∈ H, (((h⁻¹ • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ))
            atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _h ∈ H, (0 : ℝ) := by simp
        rw [h0]
        refine Finset.induction_on H (by simp) fun a s has ih ↦ ?_
        simp_rw [Finset.sum_insert has]
        exact (hFoel.tendsto_card_smul_symmDiff_div_card a⁻¹).add ih
      have hreal_tendsto : Tendsto upperSeq atTop (𝓝 (Real.log (Fintype.card K))) := by
        simpa [upperSeq] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add hsum_tendsto).mul_const
            (Real.log (Fintype.card K))
      exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal_tendsto
    have hpt_le (n : ℕ) :
        (if (Measure.count : Measure G) (F n : Set G) = 0 ∨
            (Measure.count : Measure G) (F n : Set G) = ⊤
          then (⊥ : EReal)
          else ENNReal.log (subcoverMincard (Set.univ : Set (MulAction.BernoulliShift G K))
            (actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
            (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)) ≤
          (upperSeq n : EReal) := by
      split_ifs with h0
      · exact bot_le
      · have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
        have hpow_le : ENNReal.log (subcoverMincard (Set.univ : Set (MulAction.BernoulliShift G K))
            (actionDynSetCover (F n : Set G) 𝒰)).toENNReal ≤
            ((((((F n).image Inv.inv * H).card : ℝ) * Real.log (Fintype.card K) : ℝ)) : EReal) := by
          have h1 : ENNReal.log (subcoverMincard (Set.univ : Set (MulAction.BernoulliShift G K))
              (actionDynSetCover (F n : Set G) 𝒰)).toENNReal ≤
              ENNReal.log ((Fintype.card K : ℝ≥0∞) ^ ((F n).image Inv.inv * H).card) := by
            refine ENNReal.log_monotone ?_
            simpa using ENat.toENNReal_mono (hsub_le n)
          rw [ENNReal.log_pow, hlog_card] at h1
          exact h1.trans_eq (by rw [← EReal.coe_natCast, ← EReal.coe_mul])
        rw [Measure.count_apply_finset, ENNReal.toReal_natCast]
        have hpow_le' : ENNReal.log (subcoverMincard (Set.univ : Set (MulAction.BernoulliShift G K))
            (actionDynSetCover (F n : Set G) 𝒰)).toENNReal / (((F n).card : ℝ) : EReal) ≤
            ((((((F n).image Inv.inv * H).card : ℝ) * Real.log (Fintype.card K) : ℝ) /
              ((F n).card : ℝ) : ℝ) : EReal) := by
          rw [EReal.coe_div]
          exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hFn_pos.le) hpow_le
        refine hpow_le'.trans (EReal.coe_le_coe_iff.mpr ?_)
        have hcard_bound : ((((F n).image Inv.inv * H).card : ℝ)) ≤
            ((F n).card : ℝ) + ∑ h ∈ H, (((h⁻¹ • F n) ∆ F n).card : ℝ) := by
          exact_mod_cast card_inv_finset_mul_le (F n) H
        have h1 := mul_le_mul_of_nonneg_right hcard_bound hlog_nn
        have h2 := div_le_div_of_nonneg_right h1 hFn_pos.le
        refine h2.trans_eq ?_
        dsimp only [upperSeq]
        rw [add_mul, add_div, mul_div_cancel_left₀ _ hFn_pos.ne', Finset.sum_mul, Finset.sum_div]
        have hsum_eq : ∑ h ∈ H, (((h⁻¹ • F n) ∆ F n).card : ℝ) * Real.log (Fintype.card K) /
              ((F n).card : ℝ) =
            (∑ h ∈ H, (((h⁻¹ • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) *
              Real.log (Fintype.card K) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun h _ ↦ by ring
        rw [hsum_eq]; rw [add_mul, one_mul]
    rw [hlog_card]
    exact (limsup_le_limsup (Eventually.of_forall hpt_le)).trans_eq hlim_upper.limsup_eq
  · -- Step 3: Lower bound via the Goodwyn variational inequality at the uniform Bernoulli measure.
    have hG : TauCeti.HasFoelnerSets G :=
      TauCeti.HasFoelnerSets.of_tendsto_card_smul_symmDiff_div_card
        (Eventually.of_forall hFne)
        (fun g ↦ hFoel.tendsto_card_smul_symmDiff_div_card g)
    let ν : Measure (MulAction.BernoulliShift G K) :=
      MulAction.BernoulliShift.measure G (uniformOn (Set.univ : Set K))
    have hvar := amenableKSEntropy_le_actionCoverEntropy (G := G)
      (X := MulAction.BernoulliShift G K) hFne hFoel (ν := ν)
    rw [MulAction.BernoulliShift.amenableKSEntropy_uniformOn_eq_log_card hG,
      EReal.coe_ennreal_ofReal, max_eq_left (Real.log_natCast_nonneg _),
      ← log_nat_eq_ereal_shift Fintype.card_pos] at hvar
    exact hvar

end BernoulliShiftEntropy

end Dynamics

namespace MulAction

namespace BernoulliShift

/-- **Finite-partition generator theorem (Kerr–Li 2016, Theorem 9.8)**: for any group `G`
admitting Følner sets, finite discrete alphabet `K`, and `G`-invariant Borel probability measure `μ`
on `BernoulliShift G K`, the amenable Kolmogorov–Sinai entropy of `μ` is realized by the
zero-coordinate partition `coordPartition G (Finpartition.ofFibers id)`. -/
theorem amenableKSEntropy_eq_coordPartition {G K : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (μ : Measure (BernoulliShift G K))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (BernoulliShift G K) μ] :
    amenableKSEntropy G μ =
      ENNReal.ofReal
        (amenablePartitionEntropy G μ (coordPartition G (Finpartition.ofFibers id))) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let bip : Set (BernoulliShift G K) → Finpartition (Set.univ : Set (BernoulliShift G K)) :=
    Finpartition.splitPartition Set.univ
  let Q₀ : Finpartition (Set.univ : Set K) := Finpartition.ofFibers (id : K → K)
  have hQ₀_meas : ∀ A ∈ Q₀.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_id
  let Q : Finpartition (Set.univ : Set (BernoulliShift G K)) := coordPartition G Q₀
  have hQ_meas : ∀ C ∈ Q.parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ₀_meas (measurable_eval 1)
  refine le_antisymm ?_ (ofReal_amenablePartitionEntropy_le_amenableKSEntropy hQ_meas)
  -- Step 1: Approximate every part `B` of a finite measurable partition `R` by a finite cylinder.
  rw [amenableKSEntropy_def]
  refine iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have huniv_ne : (Set.univ : Set (BernoulliShift G K)) ≠ ⊥ := fun h ↦
    let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ; Set.eq_empty_iff_forall_notMem.mp h ω₀ trivial
  have hRcard_pos : (0 : ℝ) < R.parts.card := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  obtain ⟨δ, hδ, hcond_bip⟩ :=
    condPartitionEntropy_splitPartition_univ_lt_of_forall_dist_shift (μ := μ)
      (div_pos hε hRcard_pos)
  let μPi : Measure (G → K) := μ
  have hμPi_fin : IsFiniteMeasure μPi := inferInstanceAs (IsFiniteMeasure μ)
  have happrox (B : R.parts) :
      ∃ (FB : Finset G) (SB : Set (FB → K)),
        MeasurableSet SB ∧ μPi (cylinder FB SB ∆ B.val) < ENNReal.ofReal δ :=
    @TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt G (fun _ ↦ K) _ μPi hμPi_fin
      B.val (hR B.val B.property).nullMeasurableSet (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  choose FB SB hSB_meas hSB_lt using happrox
  let cylB (B : R.parts) : Set (BernoulliShift G K) := cylinder (FB B) (SB B)
  -- Step 2: Refine `Q` over a finite set `S` covering all cylinder bases so `Q^S ≤ bip (cylB B)`.
  let T : Finset G := insert 1 (Finset.univ.biUnion FB)
  let S : Finset G := T.map ⟨Inv.inv, inv_injective⟩
  have h1S : (1 : G) ∈ S := Finset.mem_map.mpr ⟨1, Finset.mem_insert_self 1 _, inv_one⟩
  have hQS_meas : ∀ C ∈ (Q.groupRefinement S).parts, MeasurableSet C :=
    fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ_meas S
  have hQS_le_cyl (B : R.parts) : Q.groupRefinement S ≤ bip (cylB B) :=
    Finpartition.le_splitPartition_iff.mpr fun C hC ↦ by
      obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.mp ((Q.groupRefinement S).ne_bot hC)
      have hrest_eq : ∀ ω ∈ C, (FB B).restrict ω = (FB B).restrict ω₀ :=
          fun ω hω ↦ funext fun i ↦ by
        have hhT : i.val ∈ T :=
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨B, mem_univ B, i.property⟩)
        obtain ⟨D, hD, hCD⟩ := Q.groupRefinement_le_preimage
          (Finset.mem_map.mpr ⟨i.val, hhT, rfl⟩ : i.val⁻¹ ∈ S) hC
        obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
        obtain ⟨_, F₀, hF₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hE
        obtain ⟨k, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hF₀
        exact (by simpa [_root_.inv_inv] using hCD hω : ω i.val = k).trans
          (by simpa [_root_.inv_inv] using hCD hω₀ : ω₀ i.val = k).symm
      by_cases hmem : ω₀ ∈ cylB B
      · exact Or.inl fun ω hω ↦ by change (FB B).restrict ω ∈ SB B; rwa [hrest_eq ω hω]
      · exact Or.inr <| Set.disjoint_left.mpr fun ω hω hω' ↦ hmem (by
          change (FB B).restrict ω₀ ∈ SB B; rwa [← hrest_eq ω hω])
  -- Step 3: Bound `H_μ(R | Q^S) ≤ ε` and apply Rokhlin–Sinai subadditivity with invariance.
  have hcond_lt : condPartitionEntropy μ R (Q.groupRefinement S) ≤ ε := by
    have hR_le : R.parts.inf bip ≤ R := fun C hC ↦ by
      obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.mp ((R.parts.inf bip).ne_bot hC)
      obtain ⟨B₀, hB₀, hxB₀⟩ := Set.mem_sUnion.mp (by
        rw [← Finset.sup_id_set_eq_sUnion, R.sup_parts]; exact Set.mem_univ ω₀)
      obtain ⟨D, hD, hCD⟩ := (Finset.inf_le hB₀ : R.parts.inf bip ≤ bip B₀) hC
      rw [Finpartition.parts_splitPartition, Set.univ_inter,
        ← Set.compl_eq_univ_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hD
      exact hD.2.elim (fun hDB ↦ ⟨B₀, hB₀, hDB ▸ hCD⟩) fun hDB ↦ ((hDB ▸ hCD) hω₀ hxB₀).elim
    have hbipM : ∀ B ∈ R.parts, ∀ D ∈ (bip B).parts, MeasurableSet D :=
      fun B hB _ ↦ Finpartition.measurableSet_of_mem_splitPartition .univ (hR B hB)
    have hle₁ : condPartitionEntropy μ R (Q.groupRefinement S) ≤
        condPartitionEntropy μ (R.parts.inf bip) (Q.groupRefinement S) :=
      sub_le_sub_right (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf
        (measurableSet_of_mem_finset_inf_shift R.parts bip hbipM) hQS_meas)
        (inf_le_inf_right _ hR_le)) _
    have hle₂ := condPartitionEntropy_inf_finset_le_shift (μ := μ) R.parts bip hbipM hQS_meas
    have hle₃ : ∑ B ∈ R.parts, condPartitionEntropy μ (bip B) (Q.groupRefinement S) ≤ ε := by
      rw [← Finset.sum_coe_sort R.parts]
      refine (Finset.sum_le_sum fun B _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, card_univ, Fintype.card_coe, _root_.nsmul_eq_mul,
          mul_div_cancel₀ _ hRcard_pos.ne'])
      exact (condPartitionEntropy_mono_right (hbipM B.val B.property) hQS_meas (hQS_le_cyl B)).trans
        (hcond_bip (hR B.val B.property) (hSB_meas B).cylinder
          (symmDiff_comm (cylB B) B.val ▸ ENNReal.toReal_lt_of_lt_ofReal (hSB_lt B))).le
    linarith
  have hadd := MeasureTheory.amenablePartitionEntropy_le_add (G := G) (μ := μ) hQS_meas hR
  rw [MeasureTheory.amenablePartitionEntropy_groupRefinement hG hQ_meas S h1S] at hadd
  linarith

private def coordCylinder {G K : Type*} (F : Finset G) (u : F → K) :
    Set (BernoulliShift G K) :=
  {ω : BernoulliShift G K | ∀ g : F, ω g.val = u g}

private lemma measurableSet_coordCylinder {G K : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] (F : Finset G) (u : F → K) :
    MeasurableSet (coordCylinder F u) := by
  have heq : coordCylinder F u =
      ⋂ g : F, (fun ω : BernoulliShift G K ↦ ω g.val) ⁻¹' {u g} := by
    ext ω; simp [coordCylinder]
  rw [heq]
  exact MeasurableSet.iInter fun g ↦ (measurable_eval g.val) (measurableSet_singleton (u g))

private lemma pairwiseDisjoint_coordCylinder {G K : Type*} (F : Finset G)
    (S : Set (F → K)) : S.PairwiseDisjoint (coordCylinder F) :=
  fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (funext fun g ↦ (h₁ g).symm.trans (h₂ g))

private lemma sum_measureReal_coordCylinder_eq_one {G K : Type*}
    [MeasurableSpace K] [MeasurableSingletonClass K] (μ : Measure (BernoulliShift G K))
    [IsProbabilityMeasure μ] (F : Finset G) [Fintype (F → K)] :
    ∑ u : F → K, μ.real (coordCylinder F u) = 1 := by
  have hC_univ : (⋃ u ∈ (Finset.univ : Finset (F → K)), coordCylinder F u) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true, coordCylinder]
    exact ⟨fun g ↦ ω g.val, trivial, fun _ ↦ rfl⟩
  have hdisj : ((Finset.univ : Finset (F → K)) : Set (F → K)).PairwiseDisjoint
      (coordCylinder F) := pairwiseDisjoint_coordCylinder F _
  rw [← measureReal_biUnion_finset hdisj (fun u _ ↦ measurableSet_coordCylinder F u),
    hC_univ, Measure.real, measure_univ, ENNReal.toReal_one]

private lemma partitionEntropy_groupRefinement_coordPartition_inv
    {G K : Type*} [Group G] [DecidableEq G] [Fintype K] [MeasurableSpace K]
    (μ : Measure (BernoulliShift G K)) (F : Finset G) :
    partitionEntropy μ
        ((coordPartition G (Finpartition.ofFibers (id : K → K))).groupRefinement
          (F.image Inv.inv)) =
      ∑ u : F → K, Real.negMulLog (μ.real (coordCylinder F u)) := by
  classical
  let Q₀ : Finpartition (Set.univ : Set K) := Finpartition.ofFibers (id : K → K)
  let Q : Finpartition (Set.univ : Set (BernoulliShift G K)) := coordPartition G Q₀
  have hpre_ne (a : K) : ((fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' {a}) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨ofFn fun _ ↦ a, rfl⟩
  have hpre_inj : Set.InjOn (fun a : K ↦ (fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' {a})
      (Set.univ : Set K) := fun a₁ _ a₂ _ h12 ↦ by
    have hmem : ofFn (fun _ : G ↦ a₁) ∈ (fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' {a₂} := by
      change ofFn (fun _ : G ↦ a₁) ∈ (fun a : K ↦ (fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' {a}) a₂
      rw [← h12]; rfl
    simpa using hmem
  let eK : K ≃ Q.parts := Equiv.ofBijective
    (fun a ↦ ⟨(fun ω ↦ ω 1) ⁻¹' {a}, Finpartition.mem_parts_preimage_iff.mpr
      ⟨hpre_ne a, {a}, Finpartition.mem_ofFibers_parts.mpr ⟨a, rfl⟩, rfl⟩⟩)
    ⟨fun a₁ a₂ h ↦ hpre_inj (Set.mem_univ a₁) (Set.mem_univ a₂) (congrArg Subtype.val h), fun C ↦ by
      obtain ⟨_, A, hA, hCA⟩ := Finpartition.mem_parts_preimage_iff.mp C.property
      obtain ⟨a, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
      exact ⟨a, Subtype.ext hCA⟩⟩
  let F' : Finset G := F.image Inv.inv
  let eF : F ≃ F' :=
    { toFun := fun g ↦ ⟨g.val⁻¹, Finset.mem_image_of_mem Inv.inv g.property⟩
      invFun := fun h ↦ ⟨h.val⁻¹, by
        obtain ⟨g, hg, he⟩ := Finset.mem_image.mp h.property; simpa [← he] using hg⟩
      left_inv := fun g ↦ Subtype.ext (_root_.inv_inv g.val)
      right_inv := fun h ↦ Subtype.ext (_root_.inv_inv h.val) }
  let eMap : (F → K) ≃ (F' → Q.parts) := Equiv.arrowCongr eF eK
  rw [partitionEntropy_def, sum_parts_groupRefinement Q F' _ (by simp), tsum_fintype,
    ← Fintype.sum_equiv eMap
      (fun u : F → K ↦ Real.negMulLog (μ.real (coordCylinder F u)))
      (fun p : F' → Q.parts ↦
        Real.negMulLog (μ.real (⋂ h : F', (fun x : BernoulliShift G K ↦ h.val • x) ⁻¹' (p h).val)))]
  intro u
  congr 2
  ext ω
  simp only [coordCylinder, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun hω h ↦ ?_, fun hω g ↦ ?_⟩
  · have hval : (eMap u h).val = (fun ω' : BernoulliShift G K ↦ ω' 1) ⁻¹' {u (eF.symm h)} := rfl
    rw [hval, Set.mem_preimage, Set.mem_singleton_iff, smul_apply]
    have hg : ω (h.val⁻¹) = u (eF.symm h) := hω (eF.symm h)
    simpa [eF] using hg
  · have hmem := hω (eF g)
    have hval : (eMap u (eF g)).val = (fun ω' : BernoulliShift G K ↦ ω' 1) ⁻¹' {u g} := by
      change (eK (u (eF.symm (eF g)))).val = (fun ω' : BernoulliShift G K ↦ ω' 1) ⁻¹' {u g}
      rw [eF.symm_apply_apply]; rfl
    rw [hval] at hmem
    simpa [eF, smul_apply] using hmem

/-- **Entropy bound for invariant measures on finite-alphabet Bernoulli shifts**: every
`G`-invariant Borel probability measure `μ` on `BernoulliShift G K` satisfies
`h_μ(G ↷ Ω_G(K)) ≤ log |K|`. -/
theorem amenableKSEntropy_le_log_card {G K : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) [Fintype K] [Nonempty K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (μ : Measure (BernoulliShift G K))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (BernoulliShift G K) μ] :
    amenableKSEntropy G μ ≤ ENNReal.ofReal (Real.log (Fintype.card K)) := by
  classical
  let Q₀ : Finpartition (Set.univ : Set K) := Finpartition.ofFibers (id : K → K)
  let Q : Finpartition (Set.univ : Set (BernoulliShift G K)) := coordPartition G Q₀
  rw [amenableKSEntropy_eq_coordPartition hG μ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ({(1 : G)} : Finset G).Nonempty := Finset.singleton_nonempty 1
  have hdiv := amenablePartitionEntropy_le_div (G := G) (μ := μ) Q h1
  have himg1 : ({(1 : G)} : Finset G).image Inv.inv = {1} := by simp
  have hcard1 : (({(1 : G)} : Finset G).card : ℝ) = 1 := by simp
  rw [hcard1, div_one, ← himg1, partitionEntropy_groupRefinement_coordPartition_inv] at hdiv
  have hw0 : ∀ u : ({(1 : G)} : Finset G) → K,
      0 ≤ μ.real (coordCylinder ({(1 : G)} : Finset G) u) := fun _ ↦ measureReal_nonneg
  have hle := (sum_negMulLog_le_and_eq_iff hw0
    (sum_measureReal_coordCylinder_eq_one μ ({(1 : G)} : Finset G))).1
  have hcard_eq : Fintype.card (({(1 : G)} : Finset G) → K) = Fintype.card K := by simp
  rw [hcard_eq] at hle
  exact hdiv.trans hle

/-- **Uniqueness of the maximal-entropy invariant measure on finite-alphabet Bernoulli shifts**:
if `μ` is a `G`-invariant Borel probability measure on `BernoulliShift G K` attaining
`h_μ(G ↷ Ω_G(K)) = log |K|`, then `μ` equals the uniform product Bernoulli measure
`measure G (uniformOn Set.univ)`. -/
theorem eq_uniformOn_of_amenableKSEntropy_eq_log_card {G K : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) [Fintype K] [Nonempty K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (μ : Measure (BernoulliShift G K))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (BernoulliShift G K) μ]
    (hmax : amenableKSEntropy G μ = ENNReal.ofReal (Real.log (Fintype.card K))) :
    μ = measure G (uniformOn (Set.univ : Set K)) := by
  classical
  let μ' : Measure (G → K) := μ
  have : IsProbabilityMeasure μ' := ‹IsProbabilityMeasure μ›
  change μ' = Measure.infinitePi fun _ : G ↦ uniformOn (Set.univ : Set K)
  refine @Measure.eq_infinitePi G (fun _ ↦ K) _ (fun _ ↦ uniformOn (Set.univ : Set K))
    (fun _ ↦ inferInstance) μ' fun s t _ht ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.coe_empty, Set.empty_pi, Finset.prod_empty]
    exact measure_univ (μ := μ')
  -- Step 1: Identify `amenablePartitionEntropy G μ Q = log |K|` on the nonempty finite set `s`.
  let Q₀ : Finpartition (Set.univ : Set K) := Finpartition.ofFibers (id : K → K)
  let Q : Finpartition (Set.univ : Set (BernoulliShift G K)) := coordPartition G Q₀
  have hent_eq : amenablePartitionEntropy G μ Q = Real.log (Fintype.card K) := by
    have hcoe := (amenableKSEntropy_eq_coordPartition hG μ).symm.trans hmax
    exact (ENNReal.ofReal_eq_ofReal_iff (amenablePartitionEntropy_nonneg Q)
      (Real.log_natCast_nonneg _)).mp hcoe
  let s' : Finset G := s.image Inv.inv
  have hs' : s'.Nonempty := hs.image Inv.inv
  have hs'_card : s'.card = s.card := Finset.card_image_of_injective s inv_injective
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hdiv : Real.log (Fintype.card K) ≤
      partitionEntropy μ (Q.groupRefinement s') / (s.card : ℝ) := by
    rw [← hent_eq, ← hs'_card]
    exact amenablePartitionEntropy_le_div (G := G) (μ := μ) Q hs'
  have hmul_le : (s.card : ℝ) * Real.log (Fintype.card K) ≤
      partitionEntropy μ (Q.groupRefinement s') :=
    (le_div_iff₀' hs_pos).mp hdiv
  -- Step 2: Strict concavity of `Real.negMulLog` forces every cylinder `coordCylinder s u` to have
  -- uniform probability `|K|⁻¹ ^ s.card`.
  let w : (s → K) → ℝ := fun u ↦ μ.real (coordCylinder s u)
  have hw0 : ∀ u, 0 ≤ w u := fun _ ↦ measureReal_nonneg
  have ⟨hsum_le, hsum_eq⟩ :=
    sum_negMulLog_le_and_eq_iff hw0 (sum_measureReal_coordCylinder_eq_one μ s)
  have hcard_prod : Real.log (Fintype.card (s → K)) = (s.card : ℝ) * Real.log (Fintype.card K) := by
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow]
  have hpe_eq : partitionEntropy μ (Q.groupRefinement s') = ∑ u : s → K, Real.negMulLog (w u) :=
    partitionEntropy_groupRefinement_coordPartition_inv μ s
  have hsum_exact : ∑ u : s → K, Real.negMulLog (w u) = Real.log (Fintype.card (s → K)) :=
    le_antisymm hsum_le (by linarith)
  have hwu : ∀ u : s → K, w u = ((Fintype.card K : ℝ)⁻¹) ^ s.card := fun u ↦ by
    have hu := hsum_eq hsum_exact u
    rwa [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ← inv_pow] at hu
  have hμC (u : s → K) : μ (coordCylinder s u) = ((Fintype.card K : ℝ≥0∞)⁻¹) ^ s.card := by
    have hreal : μ.real (coordCylinder s u) = ((Fintype.card K : ℝ)⁻¹) ^ s.card := hwu u
    have hofReal : μ (coordCylinder s u) = ENNReal.ofReal (((Fintype.card K : ℝ)⁻¹) ^ s.card) := by
      rw [← hreal, ofReal_measureReal]
    rw [hofReal, ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
  -- Step 3: Decompose the measurable rectangle `Set.pi s t` into disjoint point cylinders and
  -- conclude by `Measure.eq_infinitePi`.
  let subK : s → Finset K := fun g ↦ Finset.univ.filter (fun k : K ↦ k ∈ t g.val)
  let U : Finset (s → K) := Fintype.piFinset subK
  let C' (u : s → K) : Set (G → K) := coordCylinder s u
  have hC'_meas (u : s → K) : MeasurableSet (C' u) := measurableSet_coordCylinder s u
  have hC'_disj : (U : Set (s → K)).PairwiseDisjoint C' :=
    pairwiseDisjoint_coordCylinder s (U : Set (s → K))
  have hpi_eq : Set.pi (s : Set G) t = ⋃ u ∈ U, C' u := by
    ext f
    rw [Set.mem_pi, Set.mem_iUnion₂]
    refine ⟨fun hf ↦ ⟨fun g ↦ f g.val, ?_, fun _ ↦ rfl⟩, ?_⟩
    · simp only [U, Fintype.mem_piFinset, subK, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun g ↦ hf g.val g.property
    · rintro ⟨u, hu, hf⟩ g hg
      have hu' := Fintype.mem_piFinset.mp hu ⟨g, hg⟩
      simp only [subK, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      rwa [show f g = u ⟨g, hg⟩ from hf ⟨g, hg⟩]
  have hU_card : U.card = ∏ g : s, (subK g).card := Fintype.card_piFinset subK
  have hμ_pi : μ' (Set.pi (s : Set G) t) =
      (∏ g : s, ((subK g).card : ℝ≥0∞)) * ((Fintype.card K : ℝ≥0∞)⁻¹) ^ s.card := by
    rw [hpi_eq, measure_biUnion_finset hC'_disj (fun u _ ↦ hC'_meas u)]
    have hμC' (u : s → K) : μ' (C' u) = μ (coordCylinder s u) := rfl
    simp_rw [hμC', hμC, Finset.sum_const, _root_.nsmul_eq_mul, hU_card, Nat.cast_prod]
  have hunif_prod : ∏ g ∈ s, uniformOn (Set.univ : Set K) (t g) =
      (∏ g : s, ((subK g).card : ℝ≥0∞)) * ((Fintype.card K : ℝ≥0∞)⁻¹) ^ s.card := by
    have hunif_g (g : s) : uniformOn (Set.univ : Set K) (t g.val) =
        ((subK g).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      have hsub_set : (subK g : Set K) = t g.val := by ext k; simp [subK]
      rw [uniformOn_univ, ← hsub_set, Measure.count_apply_finset, div_eq_mul_inv]
    rw [← Finset.prod_coe_sort s (fun g ↦ uniformOn (Set.univ : Set K) (t g))]
    simp_rw [hunif_g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  exact hμ_pi.trans hunif_prod.symm

end BernoulliShift

end MulAction
