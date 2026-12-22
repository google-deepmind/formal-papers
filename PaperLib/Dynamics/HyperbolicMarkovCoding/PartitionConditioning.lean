module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ExactMixing

public import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Conditional Partition Entropy Bounds and Uniform-Mixing Inequalities

This module develops structural conditional Shannon partition entropy inequalities and
$L^1$/symmetric-difference continuity tools for finite measurable partitions:

1. **Finpartition refinement and sub-$\sigma$-algebra monotonicity**: left-step dynamical refinement
   identities, bipartition pullback identities, and inclusion of generated $\sigma$-algebras under
   partition refinement.
2. **Symmetric-difference continuity of conditional bipartition entropy**: the Fannes–Pinsker bound
   `condPartitionEntropy_bipartition_le_symmDiff` and finite-supremum approximation
   `condPartitionEntropy_bipartition_lt_of_measurableSet_iSup`.
3. **Uniform-mixing lower bounds and independence rigidity**: explicit conditional entropy lower
   bounds under uniform decorrelation (`condPartitionEntropy_ge_sub_of_uniform_mixing`) and equality
   rigidity via KL divergence (`measureReal_inter_eq_mul_of_condPartitionEntropy_eq`).
4. **Left monotonicity and conditioning triangle inequality**: `condPartitionEntropy_mono_left` and
   `condPartitionEntropy_le_add_of_le`.

## Main declarations
- `Finpartition.dynamicalRefinement_succ_left`, `Finpartition.dynamicalRefinement_antitone`,
  `Finpartition.dynamicalRefinement_le_preimage_iterate`, `Finpartition.preimage_bipartition`,
  `MeasureTheory.generateFrom_parts_le_of_le`: refinement and pullback structural identities.
- `MeasureTheory.le_bipartition_of_measurableSet_generateFrom_parts`,
  `MeasureTheory.sum_bipartition_parts`, `MeasureTheory.partitionEntropy_inf_eq_sum`,
  `MeasureTheory.condPartitionEntropy_eq_sum_cond`: summation and refinement formulas.
- `MeasureTheory.condPartitionEntropy_bipartition_le_symmDiff`,
  `MeasureTheory.condPartitionEntropy_bipartition_lt_of_measurableSet_iSup`,
  `MeasureTheory.condPartitionEntropy_ge_sub_of_uniform_mixing`,
  `MeasureTheory.measureReal_inter_eq_mul_of_condPartitionEntropy_eq`: continuity, uniform-mixing,
  and independence-equality lemmas for conditional partition entropy.
- `MeasureTheory.condPartitionEntropy_inf_left`,
  `MeasureTheory.MeasurePreserving.condPartitionEntropy_preimage`,
  `MeasureTheory.condPartitionEntropy_mono_left`,
  `MeasureTheory.condPartitionEntropy_le_add_of_le`: chain rules and left-monotonicity bounds.

## References

* Demi Allen, Simon Baker, Balázs Bárány, *Recurrence rates for shifts of finite type*,
  arXiv:2209.01919 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function Set
open scoped ENNReal symmDiff

/-! ### 1. Finpartition Dynamical Refinement and Bipartition Helpers -/

namespace Finpartition

section Structural

variable {X : Type*}

/-- Left-step recursive identity `P.dynamicalRefinement T (n + 1) =
P ⊓ (P.dynamicalRefinement T n).preimage T`. -/
theorem dynamicalRefinement_succ_left (P : Finpartition (Set.univ : Set X))
    (T : X → X) (n : ℕ) :
    P.dynamicalRefinement T (n + 1) = P ⊓ (P.dynamicalRefinement T n).preimage T := by
  rw [show n + 1 = 1 + n by omega, Finpartition.dynamicalRefinement_add,
    Finpartition.dynamicalRefinement_one]; simp only [Function.iterate_one]

/-- Dynamical refinements become finer monotonically in the time horizon. -/
theorem dynamicalRefinement_antitone (P : Finpartition (Set.univ : Set X)) (T : X → X) :
    Antitone (P.dynamicalRefinement T) := fun m n hmn ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finpartition.dynamicalRefinement_add]; exact inf_le_left

/-- For `j < n`, the `n`-th dynamical refinement refines the `j`-step preimage partition. -/
theorem dynamicalRefinement_le_preimage_iterate (P : Finpartition (Set.univ : Set X))
    (T : X → X) {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) := by
  rw [show n = j + (1 + (n - 1 - j)) by omega, Finpartition.dynamicalRefinement_add,
    Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
  exact inf_le_right.trans (Finpartition.preimage_mono inf_le_left _)

/-- Pullback of a bipartition along `f` equals the bipartition of the preimage `f ⁻¹' A`. -/
theorem preimage_bipartition (A : Set X) (f : X → X) :
    (Finpartition.splitPartition Set.univ A).preimage f =
      Finpartition.splitPartition Set.univ (f ⁻¹' A) := by
  ext C
  simp only [Finpartition.parts_preimage, Finpartition.parts_splitPartition, Set.univ_inter,
    ← Set.compl_eq_univ_sdiff, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, _, ⟨_, rfl | rfl⟩, rfl⟩ <;> [exact ⟨hC, Or.inl rfl⟩; exact ⟨hC, Or.inr rfl⟩]
  · rintro ⟨hC, rfl | rfl⟩
    · exact ⟨hC, A, ⟨fun h0 ↦ hC (by simp [h0]), Or.inl rfl⟩, rfl⟩
    · exact ⟨hC, Aᶜ, ⟨fun h0 ↦ hC (by rw [← Set.preimage_compl, h0, Set.preimage_empty]),
        Or.inr rfl⟩, rfl⟩

end Structural

end Finpartition

namespace MeasureTheory

section PurePartition

variable {X : Type*}

/-- If `Q ≤ P` as finite partitions of `Set.univ`, then the $\sigma$-algebra generated by the
parts of `P` is contained in that generated by the parts of `Q`. -/
theorem generateFrom_parts_le_of_le {P Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun C hC ↦ ?_
  let parts : Finset (Set X) := Q.parts.filter (· ⊆ C)
  have hC_eq : C = ⋃ D ∈ parts, D := by
    ext x; constructor
    · intro hx
      have hx_u : x ∈ ⋃₀ (Q.parts : Set (Set X)) := by
        rw [← Finset.sup_id_set_eq_sUnion, Q.sup_parts]
        exact P.le hC hx
      obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.mp hx_u
      obtain ⟨C', hC', hDC'⟩ := hQP hD
      have hCC' : C' = C := P.disjoint.elim hC' hC <|
        Set.not_disjoint_iff.mpr ⟨x, hDC' hxD, hx⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hD, hCC' ▸ hDC'⟩) hxD
    · intro hx
      obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hD).2 hxD
  rw [hC_eq]
  exact MeasurableSet.biUnion parts.countable_toSet fun D hD ↦
    @MeasurableSpace.measurableSet_generateFrom _ _ _ (Finset.mem_filter.mp hD).1

/-- Any `generateFrom R.parts`-measurable set `A` yields a bipartition coarsened by `R`. -/
theorem le_bipartition_of_measurableSet_generateFrom_parts
    {R : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (R.parts : Set (Set X))] A) :
    R ≤ Finpartition.splitPartition Set.univ A := by
  have hmem : ∀ B ∈ R.parts, B ⊆ A ∨ B ⊆ Aᶜ := by
    let P : Set X → Prop := fun S ↦ ∀ B ∈ R.parts, B ⊆ S ∨ B ⊆ Sᶜ
    have hP : P A := by
      refine MeasurableSpace.generateFrom_induction _ (fun S _ ↦ P S)
        (fun t ht _ B hB ↦ ?_) (fun B _ ↦ Or.inr (by simp))
        (fun t _ hPt B hB ↦ by simpa only [compl_compl] using (hPt B hB).symm)
        (fun f _ hf B hB ↦ ?_) A hA
      · by_cases hBt : B = t
        · exact Or.inl hBt.subset
        · exact Or.inr (R.disjoint hB ht hBt).subset_compl_right
      · by_cases hex : ∃ n : ℕ, B ⊆ f n
        · obtain ⟨n, hn⟩ := hex
          exact Or.inl (hn.trans (Set.subset_iUnion f n))
        · refine Or.inr (Set.subset_compl_iff_disjoint_right.mpr ?_)
          rw [Set.disjoint_iUnion_right]
          intro n
          rcases hf n B hB with hsub | hsub
          · exact absurd ⟨n, hsub⟩ hex
          · exact Set.subset_compl_iff_disjoint_right.mp hsub
    exact hP
  rw [Finpartition.le_splitPartition_iff]
  intro B hB
  rcases hmem B hB with hsub | hsub
  · exact Or.inl hsub
  · exact Or.inr (Set.subset_compl_iff_disjoint_right.mp hsub)

/-- Sum of a function vanishing on `∅` over the parts of
`Finpartition.splitPartition Set.univ B`. -/
theorem sum_bipartition_parts (B : Set X) (f : Set X → ℝ) (hf0 : f ∅ = 0) :
    ∑ C ∈ (Finpartition.splitPartition Set.univ B).parts, f C = f B + f Bᶜ := by
  rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
    Set.bot_eq_empty]
  have h_erase : ∑ C ∈ ({B, Bᶜ} : Finset (Set X)).erase ∅, f C =
      ∑ C ∈ ({B, Bᶜ} : Finset (Set X)), f C := by
    by_cases hmem : ∅ ∈ ({B, Bᶜ} : Finset (Set X))
    · rw [← Finset.add_sum_erase ({B, Bᶜ} : Finset (Set X)) f hmem, hf0, zero_add]
    · rw [Finset.erase_eq_of_notMem hmem]
  rw [h_erase]
  by_cases hne : B = Bᶜ
  · have hB0 : B = ∅ := by
      have : (B : Set X) ∩ Bᶜ = ∅ := Set.inter_compl_self B
      rwa [← hne, Set.inter_self] at this
    rw [← hne, Finset.pair_eq_singleton, Finset.sum_singleton, hB0, hf0, add_zero]
  · exact Finset.sum_pair hne

end PurePartition

/-! ### 2. Conditional Partition Entropy Continuity and Uniform-Mixing Bounds -/

section ConditionalEntropy

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- Double-sum expansion of the Shannon entropy of a common refinement `P ⊓ Q`. -/
theorem partitionEntropy_inf_eq_sum
    (P Q : Finpartition (Set.univ : Set X)) :
    partitionEntropy μ (P ⊓ Q) =
      ∑ D ∈ Q.parts, ∑ C ∈ P.parts, Real.negMulLog (μ.real (C ∩ D)) := by
  classical
  rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty]
  have h_erase : ((P.parts ×ˢ Q.parts).image fun cd : Set X × Set X ↦ cd.1 ∩ cd.2).erase ∅ =
      ((P.parts ×ˢ Q.parts).filter fun cd ↦ cd.1 ∩ cd.2 ≠ ∅).image
        fun cd : Set X × Set X ↦ cd.1 ∩ cd.2 := by
    ext E; simp only [mem_erase, Finset.mem_image, mem_product, mem_filter]
    exact ⟨fun ⟨hE, cd, hcd, heq⟩ ↦ ⟨cd, ⟨hcd, heq ▸ hE⟩, heq⟩,
      fun ⟨cd, ⟨hcd, hne⟩, heq⟩ ↦ ⟨heq ▸ hne, cd, hcd, heq⟩⟩
  have hinj : Set.InjOn (fun cd : Set X × Set X ↦ cd.1 ∩ cd.2)
      ↑((P.parts ×ˢ Q.parts).filter fun cd ↦ cd.1 ∩ cd.2 ≠ ∅) := by
    rintro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ heq
    simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
    have heq' : c₁ ∩ d₁ = c₂ ∩ d₂ := heq
    have hc : c₁ = c₂ := by
      by_contra hne
      have hdisj := P.disjoint h₁.1.1 h₂.1.1 hne
      have hsub : c₁ ∩ d₁ ⊆ c₁ ∩ c₂ := fun x hx ↦ ⟨hx.1, (heq' ▸ hx).1⟩
      exact h₁.2 (Set.eq_empty_of_subset hsub (Set.disjoint_iff_inter_eq_empty.mp hdisj))
    have hd : d₁ = d₂ := by
      by_contra hne
      have hdisj := Q.disjoint h₁.1.2 h₂.1.2 hne
      have hsub : c₁ ∩ d₁ ⊆ d₁ ∩ d₂ := fun x hx ↦ ⟨hx.2, (heq' ▸ hx).2⟩
      exact h₁.2 (Set.eq_empty_of_subset hsub (Set.disjoint_iff_inter_eq_empty.mp hdisj))
    exact Prod.ext hc hd
  rw [h_erase, Finset.sum_image hinj, Finset.sum_filter]
  have hzero : ∀ cd ∈ P.parts ×ˢ Q.parts,
      (if cd.1 ∩ cd.2 ≠ ∅ then Real.negMulLog (μ.real (cd.1 ∩ cd.2)) else 0) =
        Real.negMulLog (μ.real (cd.1 ∩ cd.2)) := fun cd _ ↦ by
    split_ifs with hne
    · rfl
    · rw [not_not.mp hne, measureReal_empty, Real.negMulLog_zero]
  rw [Finset.sum_congr rfl hzero, Finset.sum_product_right]

/-- Conditional entropy of `splitPartition Set.univ B` given `splitPartition Set.univ A` is
controlled by `μ(B ∆ A)`. -/
theorem condPartitionEntropy_bipartition_le_symmDiff [IsProbabilityMeasure μ]
    {B A : Set X} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    condPartitionEntropy μ (Finpartition.splitPartition Set.univ B)
        (Finpartition.splitPartition Set.univ A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) + Real.negMulLog (μ.real (A \ B)) := by
  have h1pair (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ ≤ 1) :
      Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂) ≤
        p₂ + Real.negMulLog p₂ := by
    rcases eq_or_lt_of_le hp₁ with rfl | hp₁_pos
    · simp only [Real.negMulLog_zero, zero_add, sub_self]
      linarith [Real.negMulLog_nonneg hp₂ (by linarith : p₂ ≤ 1)]
    rcases eq_or_lt_of_le hp₂ with rfl | hp₂_pos
    · simp only [Real.negMulLog_zero, add_zero, sub_self, le_refl]
    have hlog1 : p₁ * Real.log ((p₁ + p₂) / p₁) ≤ p₂ := by
      have h := Real.log_le_sub_one_of_pos (div_pos (add_pos hp₁_pos hp₂_pos) hp₁_pos)
      calc p₁ * Real.log ((p₁ + p₂) / p₁)
          ≤ p₁ * ((p₁ + p₂) / p₁ - 1) := mul_le_mul_of_nonneg_left h hp₁_pos.le
        _ = p₂ := by field_simp [hp₁_pos.ne']; ring
    have hlog2 : p₂ * Real.log (p₁ + p₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp₂_pos.le (Real.log_nonpos (add_pos hp₁_pos hp₂_pos).le hsum)
    rw [Real.negMulLog_def]
    simp only
    rw [Real.log_div (add_pos hp₁_pos hp₂_pos).ne' hp₁_pos.ne'] at hlog1
    have hexp : -p₁ * Real.log p₁ + (-p₂ * Real.log p₂) - -(p₁ + p₂) * Real.log (p₁ + p₂) =
        p₁ * (Real.log (p₁ + p₂) - Real.log p₁) + p₂ * Real.log (p₁ + p₂) +
          (-p₂ * Real.log p₂) := by ring
    linarith
  have hsum_part (S : Set X) :
      ∑ C ∈ (Finpartition.splitPartition Set.univ B).parts, Real.negMulLog (μ.real (C ∩ S)) =
        Real.negMulLog (μ.real (B ∩ S)) + Real.negMulLog (μ.real (Bᶜ ∩ S)) :=
    sum_bipartition_parts B (fun C ↦ Real.negMulLog (μ.real (C ∩ S))) (by simp)
  have hsumD_eq (D : Set X) (hDm : MeasurableSet D) :
      μ.real (B ∩ D) + μ.real (Bᶜ ∩ D) = μ.real D := by
    have hdisj : Disjoint (B ∩ D) (Bᶜ ∩ D) :=
      disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
    have hunion : B ∩ D ∪ Bᶜ ∩ D = D := by ext x; simp; tauto
    conv_rhs => rw [← hunion]
    exact (measureReal_union hdisj (hB.compl.inter hDm)).symm
  have hterm_pos :
      (∑ C ∈ (Finpartition.splitPartition Set.univ B).parts, Real.negMulLog (μ.real (C ∩ A))) -
          Real.negMulLog (μ.real A) ≤
        μ.real (A \ B) + Real.negMulLog (μ.real (A \ B)) := by
    rw [hsum_part A]
    have hsumD := hsumD_eq A hA
    have hD_le : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    rw [← hsumD]
    have h1 := h1pair (μ.real (B ∩ A)) (μ.real (Bᶜ ∩ A)) measureReal_nonneg measureReal_nonneg
      (hsumD ▸ hD_le)
    have hBcA : Bᶜ ∩ A = A \ B := by ext x; simp [and_comm]
    rw [hBcA] at h1 ⊢
    exact h1
  have hterm_compl :
      (∑ C ∈ (Finpartition.splitPartition Set.univ B).parts, Real.negMulLog (μ.real (C ∩ Aᶜ))) -
          Real.negMulLog (μ.real Aᶜ) ≤
        μ.real (B \ A) + Real.negMulLog (μ.real (B \ A)) := by
    rw [hsum_part Aᶜ]
    have hsumD := hsumD_eq Aᶜ hA.compl
    have hD_le : μ.real Aᶜ ≤ 1 := (measureReal_mono (Set.subset_univ Aᶜ)).trans_eq probReal_univ
    rw [← hsumD]
    have h1 := h1pair (μ.real (Bᶜ ∩ Aᶜ)) (μ.real (B ∩ Aᶜ)) measureReal_nonneg measureReal_nonneg
      (by rw [add_comm]; exact hsumD ▸ hD_le)
    have hBAc : B ∩ Aᶜ = B \ A := rfl
    rw [hBAc] at h1 ⊢
    rw [add_comm (Real.negMulLog (μ.real (Bᶜ ∩ Aᶜ))) (Real.negMulLog (μ.real (B \ A)))] at h1
    rw [add_comm (μ.real (Bᶜ ∩ Aᶜ)) (μ.real (B \ A))] at h1
    exact h1
  have hsymm_eq : μ.real (B \ A) + μ.real (A \ B) = μ.real (B ∆ A) := by
    rw [Set.symmDiff_def]
    exact (measureReal_union disjoint_sdiff_sdiff (hA.diff hB)).symm
  rw [condPartitionEntropy_def, partitionEntropy_inf_eq_sum, partitionEntropy_def,
    ← Finset.sum_sub_distrib, sum_bipartition_parts A
      (fun D ↦ (∑ C ∈ (Finpartition.splitPartition Set.univ B).parts,
          Real.negMulLog (μ.real (C ∩ D))) - Real.negMulLog (μ.real D))
      (by simp)]
  linarith

/-- Conditional entropy expressed directly as the `μ.real E`-weighted average of conditional
Shannon entropies `Real.negMulLog (μ.real (C ∩ E) / μ.real E)`. -/
theorem condPartitionEntropy_eq_sum_cond [IsFiniteMeasure μ]
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ C ∈ P.parts, MeasurableSet C)
    (hQ : ∀ E ∈ Q.parts, MeasurableSet E) :
    condPartitionEntropy μ P Q =
      ∑ C ∈ P.parts, ∑ E ∈ Q.parts, μ.real E * Real.negMulLog (μ.real (C ∩ E) / μ.real E) := by
  rw [condPartitionEntropy_def, partitionEntropy_inf_eq_sum, partitionEntropy_def,
    ← Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hEm := hQ E hE
  have hsum_parts : ∑ C ∈ P.parts, μ.real (C ∩ E) = μ.real E := by
    have hdisj : (P.parts : Set (Set X)).PairwiseDisjoint (fun C ↦ C ∩ E) :=
      fun C₁ h₁ C₂ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have hU : (⋃ C ∈ P.parts, C) = Set.univ :=
      Set.sUnion_eq_biUnion.symm.trans (by rw [← Finset.sup_id_set_eq_sUnion, P.sup_parts])
    have hunion : (⋃ C ∈ P.parts, C ∩ E) = E := by
      rw [← Set.iUnion₂_inter, hU, Set.univ_inter]
    rw [← measureReal_biUnion_finset hdisj fun C hC ↦ (hP C hC).inter hEm, hunion]
  by_cases hE0 : μ.real E = 0
  · have hCE0 : ∀ C ∈ P.parts, μ.real (C ∩ E) = 0 := fun C _ ↦
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hE0) measureReal_nonneg
    simp only [hE0, zero_mul, Real.negMulLog_zero, sub_zero]
    exact (Finset.sum_congr rfl fun C hC ↦ by rw [hCE0 C hC, Real.negMulLog_zero]).symm
  · have hsplit : Real.negMulLog (μ.real E) =
        ∑ C ∈ P.parts, (μ.real (C ∩ E) / μ.real E) * Real.negMulLog (μ.real E) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, hsum_parts, div_self hE0, one_mul]
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hmul : μ.real (C ∩ E) = μ.real E * (μ.real (C ∩ E) / μ.real E) :=
      (mul_div_cancel₀ _ hE0).symm
    conv_lhs => rw [hmul, Real.negMulLog_mul]
    field_simp [hE0]; ring

end ConditionalEntropy

section UniformMixing

variable {X : Type*}

/-- Lower bound for conditional entropy `condPartitionEntropy μ α R` under uniform decorrelation
between atoms of `α` and `m₀`-measurable sets covering the atoms of `R`. -/
theorem condPartitionEntropy_ge_sub_of_uniform_mixing {m₀ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {α R : Finpartition (Set.univ : Set X)}
    (hα : ∀ C ∈ α.parts, MeasurableSet C) (hR : ∀ E ∈ R.parts, MeasurableSet[m₀] E)
    (hm₀ : m₀ ≤ mX) {δ : ℝ}
    (hmix : ∀ C ∈ α.parts, ∀ ⦃E : Set X⦄, MeasurableSet[m₀] E →
      |μ.real (C ∩ E) - μ.real C * μ.real E| ≤ δ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (huc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| < η →
      |Real.negMulLog x - Real.negMulLog y| < ε) :
    partitionEntropy μ α - (α.parts.card : ℝ) * (ε + 2 * δ / η) ≤
      condPartitionEntropy μ α R := by
  have hRm : ∀ E ∈ R.parts, MeasurableSet E := fun E hE ↦ hm₀ E (hR E hE)
  rw [condPartitionEntropy_eq_sum_cond hα hRm, partitionEntropy_def]
  have hU : (⋃ E ∈ R.parts, E) = Set.univ :=
    Set.sUnion_eq_biUnion.symm.trans (by rw [← Finset.sup_id_set_eq_sUnion, R.sup_parts])
  have hsum_R : ∑ E ∈ R.parts, μ.real E = 1 := by
    have h := measureReal_biUnion_finset (μ := μ) R.disjoint fun E hE ↦ hRm E hE
    simp only [id_eq] at h; rw [hU, probReal_univ] at h; exact h.symm
  have hterm (C : Set X) (hC : C ∈ α.parts) :
      Real.negMulLog (μ.real C) -
          ∑ E ∈ R.parts, μ.real E * Real.negMulLog (μ.real (C ∩ E) / μ.real E) ≤
        ε + 2 * δ / η := by
    let q (E : Set X) : ℝ := if μ.real E = 0 then μ.real C else μ.real (C ∩ E) / μ.real E
    have hq_Icc (E : Set X) : q E ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [q]; split_ifs with hE0
      · exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      · exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
          div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right) measureReal_nonneg⟩
    have hC_Icc : μ.real C ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hrew : ∑ E ∈ R.parts, μ.real E * Real.negMulLog (μ.real (C ∩ E) / μ.real E) =
        ∑ E ∈ R.parts, μ.real E * Real.negMulLog (q E) :=
      Finset.sum_congr rfl fun E _ ↦ by dsimp only [q]; split_ifs with hE0 <;> simp [hE0]
    have hleft : Real.negMulLog (μ.real C) =
        ∑ E ∈ R.parts, μ.real E * Real.negMulLog (μ.real C) := by
      rw [← Finset.sum_mul, hsum_R, one_mul]
    rw [hrew, hleft, ← Finset.sum_sub_distrib]
    have h_each (E : Set X) :
        μ.real E * Real.negMulLog (μ.real C) - μ.real E * Real.negMulLog (q E) ≤
          μ.real E * ε + |μ.real (C ∩ E) - μ.real C * μ.real E| / η := by
      by_cases hE0 : μ.real E = 0
      · simp only [hE0, zero_mul, sub_self, zero_add]; exact div_nonneg (abs_nonneg _) hη.le
      have hdiff_eq : μ.real E * |q E - μ.real C| = |μ.real (C ∩ E) - μ.real C * μ.real E| := by
        dsimp only [q]
        rw [ite_eq_right hE0, ← abs_of_nonneg (measureReal_nonneg (μ := μ) (s := E)), ← abs_mul,
          abs_of_nonneg (measureReal_nonneg (μ := μ) (s := E)), mul_sub, mul_div_cancel₀ _ hE0,
          mul_comm (μ.real E)]
      by_cases hlt : |q E - μ.real C| < η
      · have h1 := huc (q E) (hq_Icc E) (μ.real C) hC_Icc hlt
        have hsub : Real.negMulLog (μ.real C) - Real.negMulLog (q E) ≤ ε := by
          rw [abs_sub_comm] at h1; exact (le_abs_self _).trans h1.le
        calc μ.real E * Real.negMulLog (μ.real C) - μ.real E * Real.negMulLog (q E)
            = μ.real E * (Real.negMulLog (μ.real C) - Real.negMulLog (q E)) := by ring
          _ ≤ μ.real E * ε := mul_le_mul_of_nonneg_left hsub measureReal_nonneg
          _ ≤ μ.real E * ε + |μ.real (C ∩ E) - μ.real C * μ.real E| / η :=
              le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hη.le)
      · have hge : η ≤ |q E - μ.real C| := not_lt.mp hlt
        have h1_a : Real.negMulLog (q E) ≤ 1 :=
          (Real.negMulLog_le_one_sub_self (hq_Icc E).1).trans (by linarith [(hq_Icc E).1])
        have h1_b : Real.negMulLog (μ.real C) ≤ 1 :=
          (Real.negMulLog_le_one_sub_self hC_Icc.1).trans (by linarith [hC_Icc.1])
        have hle1 : Real.negMulLog (μ.real C) - Real.negMulLog (q E) ≤ 1 := by
          linarith [Real.negMulLog_nonneg (hq_Icc E).1 (hq_Icc E).2,
            Real.negMulLog_nonneg hC_Icc.1 hC_Icc.2]
        calc μ.real E * Real.negMulLog (μ.real C) - μ.real E * Real.negMulLog (q E)
            = μ.real E * (Real.negMulLog (μ.real C) - Real.negMulLog (q E)) := by ring
          _ ≤ μ.real E * (|q E - μ.real C| / η) :=
              mul_le_mul_of_nonneg_left (hle1.trans ((one_le_div hη).mpr hge)) measureReal_nonneg
          _ = |μ.real (C ∩ E) - μ.real C * μ.real E| / η := by rw [← hdiff_eq]; ring
          _ ≤ μ.real E * ε + |μ.real (C ∩ E) - μ.real C * μ.real E| / η :=
              le_add_of_nonneg_left (mul_nonneg measureReal_nonneg hε.le)
    have hsub_bd (S : Finset (Set X)) (hS : S ⊆ R.parts) :
        |∑ E ∈ S, (μ.real (C ∩ E) - μ.real C * μ.real E)| ≤ δ := by
      have hmS : MeasurableSet[m₀] (⋃ E ∈ S, E) :=
        MeasurableSet.biUnion S.countable_toSet fun E hE ↦ hR E (hS hE)
      have hdisj1 : (S : Set (Set X)).PairwiseDisjoint (fun E ↦ C ∩ E) :=
        fun E₁ h₁ E₂ h₂ hne ↦ (R.disjoint (hS h₁) (hS h₂) hne).mono
          Set.inter_subset_right Set.inter_subset_right
      have hdisj2 : (S : Set (Set X)).PairwiseDisjoint id :=
        fun E₁ h₁ E₂ h₂ hne ↦ R.disjoint (hS h₁) (hS h₂) hne
      have h1 : ∑ E ∈ S, μ.real (C ∩ E) = μ.real (C ∩ ⋃ E ∈ S, E) := by
        rw [← measureReal_biUnion_finset hdisj1 fun E hE ↦ (hα C hC).inter (hRm E (hS hE)),
          Set.inter_iUnion₂]
      have h2 : ∑ E ∈ S, μ.real E = μ.real (⋃ E ∈ S, E) :=
        (measureReal_biUnion_finset hdisj2 fun E hE ↦ hRm E (hS hE)).symm
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
      exact hmix C hC hmS
    have hsum_abs : ∑ E ∈ R.parts, |μ.real (C ∩ E) - μ.real C * μ.real E| ≤ 2 * δ := by
      classical
      let Rpos := R.parts.filter fun E ↦ μ.real C * μ.real E ≤ μ.real (C ∩ E)
      let Rneg := R.parts.filter fun E ↦ ¬(μ.real C * μ.real E ≤ μ.real (C ∩ E))
      have hsplit := (Finset.sum_filter_add_sum_filter_not R.parts
        (fun E ↦ μ.real C * μ.real E ≤ μ.real (C ∩ E))
        (fun E ↦ |μ.real (C ∩ E) - μ.real C * μ.real E|)).symm
      have hpos_le : ∑ E ∈ Rpos, |μ.real (C ∩ E) - μ.real C * μ.real E| ≤ δ := by
        rw [Finset.sum_congr rfl fun E hE ↦ abs_of_nonneg (sub_nonneg.mpr
          (Finset.mem_filter.mp hE).2)]
        exact (le_abs_self _).trans (hsub_bd Rpos (Finset.filter_subset _ _))
      have hneg_le : ∑ E ∈ Rneg, |μ.real (C ∩ E) - μ.real C * μ.real E| ≤ δ := by
        have hneg_eq : ∑ E ∈ Rneg, |μ.real (C ∩ E) - μ.real C * μ.real E| =
            -∑ E ∈ Rneg, (μ.real (C ∩ E) - μ.real C * μ.real E) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun E hE ↦
            abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hE).2))
        rw [hneg_eq]
        exact (neg_le_abs _).trans (hsub_bd Rneg (Finset.filter_subset _ _))
      linarith
    calc ∑ E ∈ R.parts, (μ.real E * Real.negMulLog (μ.real C) - μ.real E * Real.negMulLog (q E))
        ≤ ∑ E ∈ R.parts, (μ.real E * ε + |μ.real (C ∩ E) - μ.real C * μ.real E| / η) :=
          Finset.sum_le_sum fun E _ ↦ h_each E
      _ = (∑ E ∈ R.parts, μ.real E) * ε +
            (∑ E ∈ R.parts, |μ.real (C ∩ E) - μ.real C * μ.real E|) / η := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ 1 * ε + (2 * δ) / η := by rw [hsum_R]; gcongr
      _ = ε + 2 * δ / η := by ring
  have hsum_neg : ∑ C ∈ α.parts, (Real.negMulLog (μ.real C) -
        ∑ E ∈ R.parts, μ.real E * Real.negMulLog (μ.real (C ∩ E) / μ.real E)) ≤
      (α.parts.card : ℝ) * (ε + 2 * δ / η) := by
    refine (Finset.sum_le_sum fun C hC ↦ hterm C hC).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib] at hsum_neg
  linarith

end UniformMixing

section ConditionalEntropy

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- Equality `condPartitionEntropy μ (splitPartition Set.univ A) (splitPartition Set.univ B) =
partitionEntropy μ (splitPartition Set.univ A)` forces independence
`μ.real (A ∩ B) = μ.real A * μ.real B`. -/
theorem measureReal_inter_eq_mul_of_condPartitionEntropy_eq [IsProbabilityMeasure μ]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (heq : condPartitionEntropy μ (Finpartition.splitPartition Set.univ A)
        (Finpartition.splitPartition Set.univ B) =
      partitionEntropy μ (Finpartition.splitPartition Set.univ A)) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  let α := Finpartition.splitPartition (Set.univ : Set X) A
  let β := Finpartition.splitPartition (Set.univ : Set X) B
  have hα : ∀ C ∈ α.parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hA
  have hβ : ∀ D ∈ β.parts, MeasurableSet D :=
    fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hB
  let kl (C D : Set X) : ℝ :=
    if μ.real C = 0 ∨ μ.real D = 0 then 0
    else μ.real C * μ.real D *
      ((μ.real (C ∩ D) / (μ.real C * μ.real D)) *
          Real.log (μ.real (C ∩ D) / (μ.real C * μ.real D)) -
        (μ.real (C ∩ D) / (μ.real C * μ.real D)) + 1)
  have hkl_nn (C D : Set X) : 0 ≤ kl C D := by
    dsimp only [kl]; split_ifs with h0
    · exact le_rfl
    · push Not at h0
      refine mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) ?_
      have hlog := Real.self_sub_one_le_mul_log
        (div_nonneg (measureReal_nonneg (μ := μ) (s := C ∩ D))
          (mul_nonneg (measureReal_nonneg (μ := μ) (s := C))
            (measureReal_nonneg (μ := μ) (s := D))))
      linarith
  have hkl_id (C : Set X) (D : Set X) :
      kl C D = -μ.real D * Real.negMulLog (μ.real (C ∩ D) / μ.real D) -
        μ.real (C ∩ D) * Real.log (μ.real C) - μ.real (C ∩ D) + μ.real C * μ.real D := by
    dsimp only [kl]; split_ifs with h0
    · have hCD0 : μ.real (C ∩ D) = 0 := by
        rcases h0 with hC0 | hD0
        · exact le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hC0)
            measureReal_nonneg
        · exact le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hD0)
            measureReal_nonneg
      rcases h0 with hC0 | hD0 <;> [simp [hC0, hCD0]; simp [hD0, hCD0]]
    · push Not at h0
      rcases h0 with ⟨hC0, hD0⟩
      have hCD_mul : μ.real C * μ.real D ≠ 0 := mul_ne_zero hC0 hD0
      by_cases hCD0 : μ.real (C ∩ D) = 0
      · simp [hCD0]
      · have hCD_pos : 0 < μ.real (C ∩ D) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hCD0)
        have hC_pos : 0 < μ.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0)
        have hD_pos : 0 < μ.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hD0)
        rw [Real.negMulLog_def]; simp only
        rw [Real.log_div hCD0 hD0, Real.log_div hCD0 hCD_mul, Real.log_mul hC0 hD0]
        field_simp [hC_pos.ne', hD_pos.ne', hCD_pos.ne']; ring
  have hU_α : (⋃ C ∈ α.parts, C) = Set.univ := by
    have h := α.sup_parts; rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
    exact h.trans rfl
  have hU_β : (⋃ D ∈ β.parts, D) = Set.univ := by
    have h := β.sup_parts; rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion] at h
    exact h.trans rfl
  have hsum_α : ∑ C ∈ α.parts, μ.real C = 1 := by
    have h := measureReal_biUnion_finset (μ := μ) α.disjoint hα
    simp only [id_eq] at h; rw [hU_α, probReal_univ] at h; exact h.symm
  have hsum_β : ∑ D ∈ β.parts, μ.real D = 1 := by
    have h := measureReal_biUnion_finset (μ := μ) β.disjoint hβ
    simp only [id_eq] at h; rw [hU_β, probReal_univ] at h; exact h.symm
  have hsum_D (C : Set X) (hC : C ∈ α.parts) : ∑ D ∈ β.parts, μ.real (C ∩ D) = μ.real C := by
    have hdisj : (β.parts : Set (Set X)).PairwiseDisjoint (fun D ↦ C ∩ D) := fun D₁ h₁ D₂ h₂ hne ↦
      (β.disjoint h₁ h₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [← measureReal_biUnion_finset hdisj fun D hD ↦ (hα C hC).inter (hβ D hD),
      ← Set.inter_iUnion₂, hU_β, Set.inter_univ]
  have hsum_kl : ∑ C ∈ α.parts, ∑ D ∈ β.parts, kl C D = 0 := by
    have hrew : ∑ C ∈ α.parts, ∑ D ∈ β.parts, kl C D =
        ∑ C ∈ α.parts, ∑ D ∈ β.parts,
          (-μ.real D * Real.negMulLog (μ.real (C ∩ D) / μ.real D) -
            μ.real (C ∩ D) * Real.log (μ.real C) - μ.real (C ∩ D) + μ.real C * μ.real D) :=
      Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ hkl_id C D
    rw [hrew]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hterm1 : ∑ C ∈ α.parts, ∑ D ∈ β.parts,
        μ.real D * Real.negMulLog (μ.real (C ∩ D) / μ.real D) = condPartitionEntropy μ α β :=
      (condPartitionEntropy_eq_sum_cond hα hβ).symm
    have hterm2 : ∑ C ∈ α.parts, (∑ D ∈ β.parts, μ.real (C ∩ D)) * Real.log (μ.real C) =
        -partitionEntropy μ α := by
      rw [partitionEntropy_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rw [hsum_D C hC, Real.negMulLog_def]; simp only; ring
    have hterm3 : ∑ C ∈ α.parts, ∑ D ∈ β.parts, μ.real (C ∩ D) = 1 := by
      rw [Finset.sum_congr rfl fun C hC ↦ hsum_D C hC, hsum_α]
    rw [hterm1, hterm2, hterm3, hsum_α, hsum_β, mul_one, heq]; ring
  have hkl_zero : ∀ C ∈ α.parts, ∀ D ∈ β.parts, kl C D = 0 := fun C hC D hD ↦ by
    have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun C _ ↦ Finset.sum_nonneg fun D _ ↦ hkl_nn C D)
      |>.mp hsum_kl C hC
    exact Finset.sum_eq_zero_iff_of_nonneg (fun D _ ↦ hkl_nn C D) |>.mp h1 D hD
  by_cases hA0 : μ.real A = 0
  · exact (le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hA0)
      measureReal_nonneg).trans (by rw [hA0, zero_mul])
  by_cases hB0 : μ.real B = 0
  · exact (le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hB0)
      measureReal_nonneg).trans (by rw [hB0, mul_zero])
  have hAne : A ≠ ∅ := fun h ↦ hA0 (by rw [h, measureReal_empty])
  have hBne : B ≠ ∅ := fun h ↦ hB0 (by rw [h, measureReal_empty])
  have hA_mem : A ∈ α.parts :=
    Finpartition.mem_parts_splitPartition_of_ne_bot (Set.subset_univ A) hAne
  have hB_mem : B ∈ β.parts :=
    Finpartition.mem_parts_splitPartition_of_ne_bot (Set.subset_univ B) hBne
  have hkl_AB := hkl_zero A hA_mem B hB_mem
  dsimp only [kl] at hkl_AB
  rw [ite_eq_right (by push Not; exact ⟨hA0, hB0⟩), mul_eq_zero] at hkl_AB
  rcases hkl_AB with h0 | hlog
  · exact absurd h0 (mul_ne_zero hA0 hB0)
  · have hq_nn : 0 ≤ μ.real (A ∩ B) / (μ.real A * μ.real B) :=
      div_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    by_contra hne
    have hq_ne : μ.real (A ∩ B) / (μ.real A * μ.real B) ≠ 1 := fun hq1 ↦
      hne ((div_eq_one_iff_eq (mul_ne_zero hA0 hB0)).mp hq1)
    have hstrict := Real.self_sub_one_lt_mul_log hq_nn hq_ne
    linarith

/-- Chain rule `H(P ⊓ Q | R) = H(Q | R) + H(P | Q ⊓ R)` for conditional partition entropy. -/
theorem condPartitionEntropy_inf_left
    (P Q R : Finpartition (Set.univ : Set X)) :
    condPartitionEntropy μ (P ⊓ Q) R =
      condPartitionEntropy μ Q R + condPartitionEntropy μ P (Q ⊓ R) := by
  rw [condPartitionEntropy_def, condPartitionEntropy_def, condPartitionEntropy_def,
    inf_assoc, partitionEntropy_inf_eq_add_condPartitionEntropy μ Q R,
    partitionEntropy_inf_eq_add_condPartitionEntropy μ P (Q ⊓ R)]
  ring

/-- Every event measurable in a countable supremum `⨆ n, F n` generated by partitions `P n` has
arbitrarily small conditional bipartition entropy
`condPartitionEntropy μ (splitPartition Set.univ E) (P n)`. -/
theorem condPartitionEntropy_bipartition_lt_of_measurableSet_iSup [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace X} (hF_mono : Monotone F) (hFm : ∀ n, F n ≤ mX)
    {P : ℕ → Finpartition (Set.univ : Set X)}
    (hPm : ∀ n, ∀ C ∈ (P n).parts, MeasurableSet C)
    (hP_gen : ∀ n, F n ≤ MeasurableSpace.generateFrom ((P n).parts : Set (Set X)))
    {E : Set X} (hE : MeasurableSet[⨆ n : ℕ, F n] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, condPartitionEntropy μ (Finpartition.splitPartition Set.univ E) (P n) < ε := by
  have hmInf : (⨆ n : ℕ, F n) ≤ mX := iSup_le hFm
  let Cset : Set (Set X) := ⋃ n : ℕ, {A : Set X | MeasurableSet[F n] A}
  have hC_alg : IsSetRing Cset := by
    refine ⟨Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty _ (F 0)⟩, fun s t hs ht ↦ ?_,
      fun s t hs ht ↦ ?_⟩
    · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hs
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
        (hF_mono (le_max_left n₁ n₂) s hn₁).union (hF_mono (le_max_right n₁ n₂) t hn₂)⟩
    · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hs
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
        (hF_mono (le_max_left n₁ n₂) s hn₁).diff (hF_mono (le_max_right n₁ n₂) t hn₂)⟩
  have hmInf_eq : (⨆ n : ℕ, F n) = MeasurableSpace.generateFrom Cset := by
    refine le_antisymm (iSup_le fun n s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · exact @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨n, hs⟩)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
      exact le_iSup F n s hn
  have hμ_inf_eq : (μ.trim hmInf) Set.univ = 1 := by
    rw [trim_measurableSet_eq hmInf (@MeasurableSet.univ _ (⨆ n : ℕ, F n)), measure_univ]
  have hprob_trim : IsProbabilityMeasure (μ.trim hmInf) := ⟨hμ_inf_eq⟩
  have hcont : ContinuousAt (fun x : ℝ ↦ x + Real.negMulLog x) 0 :=
    continuous_id.continuousAt.add Real.continuous_negMulLog.continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ := min (δ₁ / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (by norm_num)
  have hC_cov' : ∃ D : Set (Set X), D.Countable ∧ D ⊆ Cset ∧ (μ.trim hmInf) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (F 0)⟩), by simp⟩
  obtain ⟨A, hAC, hlt⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    X (⨆ n : ℕ, F n) (μ.trim hmInf) _ Cset hC_alg.isSetSemiring hC_cov' hmInf_eq E hE
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  rw [hC_alg.isSetSemiring.mem_supClosure_iff] at hAC
  obtain ⟨Q, hQC⟩ := hAC
  have hsub : ∀ s ∈ Q.parts, ∃ k, MeasurableSet[F k] s := fun s hs ↦ Set.mem_iUnion.mp (hQC hs)
  let n : ℕ := Q.parts.attach.sup fun s ↦ (hsub s.val s.property).choose
  have hA_Fn : MeasurableSet[F n] A := by
    have hQ_eq : A = ⋃ s ∈ Q.parts, s := by
      have := Q.sup_parts; rw [Finset.sup_id_set_eq_sUnion] at this
      exact this.symm.trans Set.sUnion_eq_biUnion
    rw [hQ_eq]
    refine MeasurableSet.biUnion Q.parts.countable_toSet fun s hs ↦ ?_
    exact hF_mono (Finset.le_sup (Finset.mem_attach Q.parts ⟨s, hs⟩)) s (hsub s hs).choose_spec
  have hsym_m2 : MeasurableSet[⨆ n : ℕ, F n] (A ∆ E) := (le_iSup F n A hA_Fn).symmDiff hE
  rw [trim_measurableSet_eq hmInf hsym_m2, symmDiff_comm] at hlt
  have hsym_lt : μ.real (E ∆ A) < δ := by
    have := ENNReal.toReal_lt_of_lt_ofReal hlt
    simpa [Measure.real, ENNReal.toReal_ofReal hδ.le] using this
  have hEm : MeasurableSet E := hmInf E hE
  have hAm : MeasurableSet A := hFm n A hA_Fn
  have hbound_x (x : ℝ) (hx0 : 0 ≤ x) (hxd : x ≤ δ) : x + Real.negMulLog x < ε / 2 := by
    have hd : dist x 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      exact hxd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    have hbd := hδ₁_bd hd
    rw [Real.dist_eq, zero_add, Real.negMulLog_zero, sub_zero] at hbd
    exact (le_abs_self _).trans_lt hbd
  have hEA_le : μ.real (E \ A) ≤ δ :=
    (measureReal_mono (show E \ A ⊆ E ∆ A from fun _ hx ↦ Or.inl hx)).trans hsym_lt.le
  have hAE_le : μ.real (A \ E) ≤ δ :=
    (measureReal_mono (show A \ E ⊆ E ∆ A from fun _ hx ↦ Or.inr hx)).trans hsym_lt.le
  have hEA_lt : μ.real (E \ A) + Real.negMulLog (μ.real (E \ A)) < ε / 2 :=
    hbound_x _ measureReal_nonneg hEA_le
  have hAE_lt : μ.real (A \ E) + Real.negMulLog (μ.real (A \ E)) < ε / 2 :=
    hbound_x _ measureReal_nonneg hAE_le
  have hsymm_eq : μ.real (E \ A) + μ.real (A \ E) = μ.real (E ∆ A) := by
    rw [Set.symmDiff_def]
    exact (measureReal_union disjoint_sdiff_sdiff (hAm.diff hEm)).symm
  have hle_bi : condPartitionEntropy μ (Finpartition.splitPartition Set.univ E)
      (Finpartition.splitPartition Set.univ A) < ε := by
    have hle := condPartitionEntropy_bipartition_le_symmDiff (μ := μ) hEm hAm
    linarith
  have hle_part : P n ≤ Finpartition.splitPartition Set.univ A :=
    le_bipartition_of_measurableSet_generateFrom_parts (hP_gen n A hA_Fn)
  refine ⟨n, (condPartitionEntropy_mono_right
    (fun _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hEm)
    (hPm n) hle_part).trans_lt hle_bi⟩

/-- Invariance of conditional partition entropy under simultaneous preimage pullback along a
measure-preserving map. -/
theorem MeasurePreserving.condPartitionEntropy_preimage
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ (P.preimage T) (Q.preimage T) = condPartitionEntropy μ P Q := by
  rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
    hT.partitionEntropy_preimage (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQ),
    hT.partitionEntropy_preimage hQ]

/-- Left antitone monotonicity of conditional partition entropy: if `P₁ ≤ P₂`, then
`H(P₂ | Q) ≤ H(P₁ | Q)`. -/
theorem condPartitionEntropy_mono_left [IsFiniteMeasure μ]
    {P₁ P₂ Q : Finpartition (Set.univ : Set X)}
    (h1 : ∀ A ∈ (P₁ ⊓ Q).parts, MeasurableSet A) (hP : P₁ ≤ P₂) :
    condPartitionEntropy μ P₂ Q ≤ condPartitionEntropy μ P₁ Q := by
  rw [condPartitionEntropy_def, condPartitionEntropy_def]
  exact sub_le_sub_right (partitionEntropy_anti (μ := μ) h1 (inf_le_inf_right Q hP)) _

/-- Conditioning triangle inequality: when `PL ≤ Sm`,
`H(P | PL) ≤ H(R | PL) + H(P | R ⊓ Sm)`. -/
theorem condPartitionEntropy_le_add_of_le [IsFiniteMeasure μ]
    {P R Sm PL : Finpartition (Set.univ : Set X)}
    (hP : ∀ C ∈ P.parts, MeasurableSet C) (hR : ∀ C ∈ R.parts, MeasurableSet C)
    (hSm : ∀ C ∈ Sm.parts, MeasurableSet C) (hPL : ∀ C ∈ PL.parts, MeasurableSet C)
    (hSmPL : PL ≤ Sm) :
    condPartitionEntropy μ P PL ≤
      condPartitionEntropy μ R PL + condPartitionEntropy μ P (R ⊓ Sm) := by
  have hRSm : ∀ C ∈ (R ⊓ Sm).parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_inf hR hSm
  have h1 : condPartitionEntropy μ P PL ≤ condPartitionEntropy μ (P ⊓ (R ⊓ Sm)) PL :=
    condPartitionEntropy_mono_left (fun _ ↦ Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hRSm) hPL) inf_le_left
  have h2 := condPartitionEntropy_inf_left (μ := μ) P (R ⊓ Sm) PL
  have h3 : condPartitionEntropy μ (R ⊓ Sm) PL ≤ condPartitionEntropy μ R PL := by
    have h0 : condPartitionEntropy μ Sm PL = 0 := condPartitionEntropy_eq_zero_of_le μ hSmPL
    have h12 := condPartitionEntropy_inf_le_add (μ := μ) hR hSm hPL
    exact h12.trans_eq (by rw [h0, add_zero])
  have h4 : condPartitionEntropy μ P ((R ⊓ Sm) ⊓ PL) ≤ condPartitionEntropy μ P (R ⊓ Sm) :=
    condPartitionEntropy_mono_right hP (fun _ ↦ Finpartition.measurableSet_of_mem_inf hRSm hPL)
      inf_le_left
  exact (h1.trans_eq h2).trans (add_le_add h3 h4)

end ConditionalEntropy

end MeasureTheory
