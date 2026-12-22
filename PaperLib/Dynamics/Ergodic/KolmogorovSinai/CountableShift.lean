module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ConditionalShift
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Affinity
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Kolmogorov–Sinai Entropy on Countable-Alphabet One-Sided Shifts

Extends the finite-alphabet Kolmogorov–Sinai machinery of one-sided shifts to arbitrary countable
alphabets `A` via finite-support cutoff partitions `A → Option s` (`s : Finset A`), conditional
entropy rate bounds, infinite product entropy, and conditional-entropy rigidity.

## Main declarations

- `MeasureTheory.kolmogorovSinaiEntropy_shift_le_condShiftEntropy`: for any shift-invariant
  probability measure `ν` on `ℕ → A` with `shannonEntropy (ν.map (· 0)) < ⊤`,
  `kolmogorovSinaiEntropy (shift A) ν ≤ condShiftEntropy ν n` for every `n : ℕ`.
- `MeasureTheory.kolmogorovSinaiEntropy_shift_le_shannonEntropy`: unconditional one-coordinate
  upper bound `kolmogorovSinaiEntropy (shift A) ν ≤ shannonEntropy (ν.map (· 0))`.
- `MeasureTheory.kolmogorovSinaiEntropy_shift_infinitePi_of_countable`: exact formula
  `kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ ↦ p) = shannonEntropy p`.
- `MeasureTheory.infinitePi_eq_of_kolmogorovSinaiEntropy_eq_shannonEntropy`: rigidity on
  countable alphabets: if `H(ν_0) < ⊤` and `h_ν(shift A) = H(ν_0)`, then `ν` is the i.i.d.
  product measure with marginal `ν_0`.
- `MeasureTheory.kolmogorovSinaiEntropy_shift_nat_geom`,
  `MeasureTheory.exists_nontrivial_countable_shift_strict_lt_shannonEntropy`: explicit infinite-`ℕ`
  shift entropy computation and strict gap witness.

## References

* Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, Khudoyor Mamayusupov, *Effective
  Intrinsic Ergodicity for renewal-type potentials on S-gap shifts*, arXiv:2606.17031 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function InformationTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal Topology symmDiff

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    rw [h12, disjoint_self, Set.bot_eq_empty] at hd
    exact h₁.2 (h12.trans hd)
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

namespace Finpartition

private lemma preimage_ofFibers {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (ofFibers g).preimage f = ofFibers (g ∘ f) := by
  ext B; simp only [mem_parts_preimage_iff, mem_ofFibers_parts, Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (g₁ : X → κ₁) (g₂ : X → κ₂) :
    ofFibers g₁ ⊓ ofFibers g₂ = ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C; simp only [parts_inf, mem_erase, Set.bot_eq_empty, Finset.mem_image, mem_product,
    Prod.exists, mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hC
  exact ⟨x, by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; ext; simp [hx₁, hx₂]⟩

private lemma ofFibers_comp_injective {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {e : κ₁ → κ₂} (he : Function.Injective e) (g : X → κ₁) :
    ofFibers (e ∘ g) = ofFibers g := by
  ext s; simp only [mem_ofFibers_parts, Function.comp_apply]
  exact exists_congr fun x ↦ by
    rw [show (e ∘ g) ⁻¹' {e (g x)} = g ⁻¹' {g x} by ext; simp [he.eq_iff]]

private lemma dynamicalRefinement_antitone {X : Type*} (P : Finpartition (Set.univ : Set X))
    (T : X → X) : Antitone (P.dynamicalRefinement T) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [P.dynamicalRefinement_add T n 1, P.dynamicalRefinement_one T]; exact inf_le_left

private lemma dynamicalRefinement_le_preimage_iterate {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) :=
  (dynamicalRefinement_antitone P T (Nat.succ_le_of_lt hjn)).trans
    (by rw [P.dynamicalRefinement_add T j 1, P.dynamicalRefinement_one T]; exact inf_le_right)

private lemma generateFrom_parts_mono_of_le {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) :=
  MeasurableSpace.generateFrom_le fun A hA ↦
    @measurableSet_of_mem_of_le X (MeasurableSpace.generateFrom (Q.parts : Set (Set X)))
      Set.univ P Q (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) hQP A hA

private lemma le_splitPartition_of_measurableSet_generateFrom {X : Type*}
    {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ splitPartition Set.univ A := by
  classical rw [← comap_indexedPartition_index_top] at hA; obtain ⟨S, -, rfl⟩ := hA
  rw [le_splitPartition_iff]; intro C hC
  have hidx (x : X) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · exact Or.inl fun x hx ↦ by simpa [hidx x hx] using hmem
  · exact Or.inr (Set.disjoint_left.mpr fun x hx hS ↦ hmem (by simpa [hidx x hx] using hS))

end Finpartition

namespace MeasureTheory

section CommonHelpers

private lemma measureReal_le_one_of_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set X) : μ.real A ≤ 1 :=
  (measureReal_mono (μ := μ) (Set.subset_univ A)).trans_eq probReal_univ

private lemma univ_ne_bot_of_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : (Set.univ : Set X) ≠ ⊥ := fun h ↦
  one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))

private lemma sum_measureReal_inter_parts {X : Type*} [MeasurableSpace X] (μ : Measure X)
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

private lemma condPartTerm_mono_of_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {Q R : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    ∑ C ∈ R.parts, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) ≤
      ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
      mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hC, hCB⟩⟩) (biUnion_subset.mpr fun _ _ ↦
        filter_subset _ _)
  have hdisj : (Q.parts : Set (Set X)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp ((Q.disjoint h₁ h₂ hne).mono
        (mem_filter.mp hC₁).2 (mem_filter.mp hC₂).2))
  nth_rw 1 [hbi]; rw [sum_biUnion hdisj]; refine sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B); have hBM := Finpartition.measurableSet_of_mem_of_le hR hRQ hB
  have hsumD (D : Set X) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), μ.real (C ∩ (D ∩ B)) = 0 :=
      sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ (mem_filter.mp hC).1 hB with
          hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    rw [← sum_measureReal_inter_parts μ hR (hD.inter hBM),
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
    rw [mul_sum] at hmul
    exact (sum_congr rfl fun C _ ↦ by
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_div_cancel₀ _ hB0]).le.trans hmul

private lemma condPartTerm_splitPartition_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B A : Set X} (hB : MeasurableSet B) :
    ∑ E ∈ (Finpartition.splitPartition Set.univ A).parts,
        μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let f (E : Set X) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hf_nn (E : Set X) : 0 ≤ f E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : ∑ E ∈ (Finpartition.splitPartition Set.univ A).parts, f E ≤ f A + f Aᶜ := by
    have hsub : (Finpartition.splitPartition (Set.univ : Set X) A).parts ⊆ {A, Aᶜ} := by
      rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff]
      exact erase_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hsub fun E _ _ ↦ hf_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hf_nn A]; rw [sum_pair hAA]]
  have hfA : f A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0
    · simp [f, hA0]
    · have hq_nn : 0 ≤ μ.real (B ∩ A) / μ.real A := div_nonneg measureReal_nonneg measureReal_nonneg
      have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
        (measureReal_nonneg (μ := μ) (s := A))
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0,
        show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
          rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A), Set.inter_comm,
            add_sub_cancel_left]] at h1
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
          (measureReal_le_one_of_prob μ Aᶜ))]
  linarith

private lemma condPartitionEntropy_eq_sum_condPartTerm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
      μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  classical
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ by
      rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
      · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
    (fun A ↦ Real.negMulLog (μ.real A)) (by simp), sum_product, sum_comm]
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
        sum_measureReal_inter_parts μ hP (hQ B hB), div_self hB0, one_mul]
  rw [sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left, sum_comm]

private lemma partitionEntropy_ofFibers {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) : partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts = (univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ := by
    ext B; simp only [Finpartition.mem_ofFibers_parts, mem_erase, Finset.mem_image,
      mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
    exact ⟨x, by simpa using hx ▸ rfl⟩
  rw [partitionEntropy_def, hparts]
  exact sum_erase_empty_image univ (fun w : κ ↦ g ⁻¹' {w})
    (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g) _ (by simp)

end CommonHelpers

section CutoffApproximation

private noncomputable def cutoff {A : Type*} (s : Finset A) (a : A) : Option s :=
  by classical exact if h : a ∈ s then some ⟨a, h⟩ else none

private lemma cutoff_eq_some_iff {A : Type*} (s : Finset A) (a : A) (b : s) :
    cutoff s a = some b ↔ a = b.val := by
  classical
  dsimp only [cutoff]
  split_ifs with ha
  · simp [Subtype.ext_iff]
  · exact ⟨fun h ↦ by simp at h, fun hab ↦ False.elim (ha (hab ▸ b.property))⟩

private lemma cutoff_eq_none_iff {A : Type*} (s : Finset A) (a : A) :
    cutoff s a = none ↔ a ∉ s := by
  classical
  dsimp only [cutoff]
  split_ifs with ha <;> simp [ha]

private noncomputable def cutoffSeq {A : Type*} (s : Finset A) (m : ℕ) (y : ℕ → A) :
    Fin m → Option s :=
  fun i ↦ cutoff s (y i.val)

private noncomputable def cutoffPartition {A : Type*} (s : Finset A) :
    Finpartition (Set.univ : Set (ℕ → A)) :=
  Finpartition.ofFibers fun y : ℕ → A ↦ cutoff s (y 0)

private lemma measurable_cutoff {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s : Finset A) :
    let _ : MeasurableSpace (Option s) := ⊤
    Measurable (cutoff s) :=
  fun _ _ ↦ MeasurableSet.of_discrete

private lemma measurableSet_cutoffPartition {A : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (s : Finset A) :
    ∀ B ∈ (cutoffPartition s).parts, MeasurableSet B := fun _ hB ↦ by
  let _ : MeasurableSpace (Option s) := ⊤
  exact Finpartition.measurableSet_of_mem_ofFibers
    ((measurable_cutoff s).comp (measurable_pi_apply 0)) hB

private lemma dynamicalRefinement_cutoffPartition {A : Type*} [Nonempty A]
    (s : Finset A) (m : ℕ) :
    (cutoffPartition s).dynamicalRefinement (shift A) m =
      Finpartition.ofFibers (cutoffSeq s m) := by
  induction m with
  | zero =>
    have huniv : (Set.univ : Set (ℕ → A)) ≠ ⊥ :=
      Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ Classical.arbitrary A, Set.mem_univ _⟩
    ext B
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
      Finset.mem_singleton, Finpartition.mem_ofFibers_parts]
    have h0 (y₁ y₂ : ℕ → A) : cutoffSeq s 0 y₁ = cutoffSeq s 0 y₂ := funext fun i ↦ i.elim0
    exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ Classical.arbitrary A,
        Set.eq_univ_of_forall fun y ↦ h0 y (fun _ ↦ Classical.arbitrary A)⟩,
      fun ⟨y₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun y ↦ h0 y y₀)⟩
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, cutoffPartition,
      Finpartition.preimage_ofFibers, Finpartition.ofFibers_inf]
    have hcomp : cutoffSeq s (m + 1) =
        (Fin.consEquiv fun _ : Fin (m + 1) ↦ Option s) ∘
          fun y : ℕ → A ↦ (cutoff s (y 0), cutoffSeq s m (shift A y)) :=
      funext fun y ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]
    exact (Finpartition.ofFibers_comp_injective
      (Fin.consEquiv fun _ : Fin (m + 1) ↦ Option s).injective _).symm

private lemma cutoffPartition_anti {A : Type*} {s₁ s₂ : Finset A} (hs : s₁ ⊆ s₂) :
    cutoffPartition s₂ ≤ cutoffPartition s₁ := by
  intro C hC
  obtain ⟨y₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  refine ⟨(fun y : ℕ → A ↦ cutoff s₁ (y 0)) ⁻¹' {cutoff s₁ (y₀ 0)},
    Finpartition.mem_ofFibers_parts.mpr ⟨y₀, rfl⟩, fun y hy ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  classical
  by_cases hy₀1 : y₀ 0 ∈ s₁
  · have hy₀2 : y₀ 0 ∈ s₂ := hs hy₀1
    have hval : cutoff s₂ (y₀ 0) = some ⟨y₀ 0, hy₀2⟩ :=
      (cutoff_eq_some_iff s₂ (y₀ 0) ⟨y₀ 0, hy₀2⟩).mpr rfl
    rw [hval, cutoff_eq_some_iff] at hy
    rw [hy]
  · have hnone1 : cutoff s₁ (y₀ 0) = none := (cutoff_eq_none_iff s₁ (y₀ 0)).mpr hy₀1
    rw [hnone1]
    by_cases hy₀2 : y₀ 0 ∈ s₂
    · have hval : cutoff s₂ (y₀ 0) = some ⟨y₀ 0, hy₀2⟩ :=
        (cutoff_eq_some_iff s₂ (y₀ 0) ⟨y₀ 0, hy₀2⟩).mpr rfl
      rw [hval, cutoff_eq_some_iff] at hy
      rwa [hy]
    · have hnone2 : cutoff s₂ (y₀ 0) = none := (cutoff_eq_none_iff s₂ (y₀ 0)).mpr hy₀2
      rw [hnone2, cutoff_eq_none_iff] at hy
      exact (cutoff_eq_none_iff s₁ (y 0)).mpr fun hy1 ↦ hy (hs hy1)

private lemma le_of_forall_pos_le_add_ofReal {x y : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y + ENNReal.ofReal δ) : x ≤ y := by
  rcases eq_or_lt_of_le (le_top : y ≤ ⊤) with rfl | hy
  · exact le_top
  · have hx : x ≠ ⊤ := fun hxtop ↦
      not_lt_of_ge (hxtop ▸ h 1 zero_lt_one) (ENNReal.add_lt_top.mpr ⟨hy, ENNReal.ofReal_lt_top⟩)
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy.ne]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    have h1 := (ENNReal.toReal_le_toReal hx
      (ENNReal.add_ne_top.mpr ⟨hy.ne, ENNReal.ofReal_ne_top⟩)).mpr (h (δ / 2) (half_pos hδ))
    rw [ENNReal.toReal_add hy.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (half_pos hδ).le]
      at h1
    linarith

private lemma kolmogorovSinaiEntropy_shift_le_iSup_cutoff
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν)
    (s₀ : Finset A) :
    kolmogorovSinaiEntropy (shift A) ν ≤ ⨆ (s : Finset A) (_ : s₀ ⊆ s),
      ENNReal.ofReal (dynamicalPartitionEntropy (shift A) ν (cutoffPartition s)) := by
  classical
  let mGen (s : Finset A) (m : ℕ) : MeasurableSpace (ℕ → A) :=
    MeasurableSpace.generateFrom
      (((cutoffPartition s).dynamicalRefinement (shift A) m).parts : Set (Set (ℕ → A)))
  have hm_mono {s₁ s₂ : Finset A} (hs : s₁ ⊆ s₂) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
      mGen s₁ m₁ ≤ mGen s₂ m₂ :=
    Finpartition.generateFrom_parts_mono_of_le
      (((cutoffPartition s₂).dynamicalRefinement_antitone (shift A) hm).trans
        (Finpartition.dynamicalRefinement_mono (cutoffPartition_anti hs) (shift A) m₁))
  let C : Set (Set (ℕ → A)) :=
    ⋃ p : {p : Finset A × ℕ // 1 ≤ p.2}, {B | MeasurableSet[mGen p.val.1 p.val.2] B}
  have hop {op : Set (ℕ → A) → Set (ℕ → A) → Set (ℕ → A)}
      (h : ∀ s m B₁ B₂, MeasurableSet[mGen s m] B₁ → MeasurableSet[mGen s m] B₂ →
        MeasurableSet[mGen s m] (op B₁ B₂))
      ⦃B₁ B₂ : Set (ℕ → A)⦄ (h₁ : B₁ ∈ C) (h₂ : B₂ ∈ C) : op B₁ B₂ ∈ C := by
    obtain ⟨⟨⟨s₁, m₁⟩, hm₁⟩, hB₁⟩ := Set.mem_iUnion.mp h₁
    obtain ⟨⟨⟨s₂, m₂⟩, hm₂⟩, hB₂⟩ := Set.mem_iUnion.mp h₂
    refine Set.mem_iUnion.mpr ⟨⟨(s₁ ∪ s₂, max m₁ m₂), hm₁.trans (le_max_left _ _)⟩, ?_⟩
    exact h _ _ _ _ (hm_mono Finset.subset_union_left (le_max_left _ _) _ hB₁)
      (hm_mono Finset.subset_union_right (le_max_right _ _) _ hB₂)
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion.mpr ⟨⟨(∅, 1), le_rfl⟩, @MeasurableSet.empty _ (mGen ∅ 1)⟩
      union_mem := hop fun s m B₁ B₂ h₁ h₂ ↦ @MeasurableSet.union _ (mGen s m) B₁ B₂ h₁ h₂
      sdiff_mem := hop fun s m B₁ B₂ h₁ h₂ ↦ @MeasurableSet.diff _ (mGen s m) B₁ B₂ h₁ h₂ }
  have hC_cov : ∃ D : Set (Set (ℕ → A)), D.Countable ∧ D ⊆ C ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion.mpr ⟨⟨(∅, 1), le_rfl⟩, @MeasurableSet.univ _ (mGen ∅ 1)⟩), by simp⟩
  have hdyn_meas (s : Finset A) (m : ℕ) :
      ∀ B ∈ ((cutoffPartition s).dynamicalRefinement (shift A) m).parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
      (measurableSet_cutoffPartition s) hν.measurable m
  have hm_eq : (MeasurableSpace.pi : MeasurableSpace (ℕ → A)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
    · refine iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_
      rw [← hS, show (fun y : ℕ → A ↦ y j) ⁻¹' S = ⋃ a ∈ S, (fun y : ℕ → A ↦ y j) ⁻¹' {a} by
        ext; simp]
      refine MeasurableSet.biUnion (Set.to_countable S) fun a _ ↦ ?_
      have hatom : (fun y : ℕ → A ↦ y j) ⁻¹' {a} ∈
          ((cutoffPartition {a}).preimage ((shift A)^[j])).parts := by
        rw [cutoffPartition, Finpartition.preimage_ofFibers, Finpartition.mem_ofFibers_parts]
        refine ⟨fun _ ↦ a, ?_⟩
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
          TauCeti.Probability.shift_iterate_apply, zero_add]
        rw [show cutoff {a} a = some ⟨a, Finset.mem_singleton_self a⟩ from
          (cutoff_eq_some_iff {a} a _).mpr rfl, cutoff_eq_some_iff]
      have href := (cutoffPartition {a}).dynamicalRefinement_le_preimage_iterate (shift A)
        (Nat.lt_succ_self j)
      have hm_sub : MeasurableSet[mGen {a} (j + 1)] ((fun y : ℕ → A ↦ y j) ⁻¹' {a}) :=
        Finpartition.generateFrom_parts_mono_of_le href _
          (MeasurableSpace.measurableSet_generateFrom hatom)
      exact MeasurableSpace.measurableSet_generateFrom
        (Set.mem_iUnion.mpr ⟨⟨({a}, j + 1), Nat.le_add_left 1 j⟩, hm_sub⟩)
    · obtain ⟨⟨⟨s, m⟩, _⟩, hBm⟩ := Set.mem_iUnion.mp hB
      exact (MeasurableSpace.generateFrom_le (hdyn_meas s m)) B hBm
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun R hR ↦ le_of_forall_pos_le_add_ofReal fun ε hε ↦ ?_
  have huniv_ne := univ_ne_bot_of_prob ν
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ); have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  choose AB hAB_C hAB_lt using fun B : R.parts ↦
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hm_eq (hR B.val B.property)
      (ENNReal.ofReal_pos.mpr (lt_min (half_pos hε') hδ₁))
  choose pB hAB_meas using fun B : R.parts ↦ Set.mem_iUnion.mp (hAB_C B)
  let s : Finset A := s₀ ∪ Finset.univ.sup fun B : R.parts ↦ (pB B).val.1
  let m : ℕ := (Finset.univ.sup fun B : R.parts ↦ (pB B).val.2) ⊔ 1
  let Q := (cutoffPartition s).dynamicalRefinement (shift A) m
  have hQm : ∀ C ∈ Q.parts, MeasurableSet C := fun _ ↦ hdyn_meas s m _
  have hlt_each (B : R.parts) : ∑ C ∈ Q.parts,
      ν.real C * Real.negMulLog (ν.real (B.val ∩ C) / ν.real C) < ε' := by
    have hAB_m : MeasurableSet[mGen s m] (AB B) :=
      hm_mono ((Finset.le_sup (Finset.mem_univ B)).trans Finset.subset_union_right)
        ((Finset.le_sup (Finset.mem_univ B)).trans (le_sup_left : _ ≤ m)) _ (hAB_meas B)
    have hterm_le := (condPartTerm_mono_of_le ν (hR B.val B.property) hQm
      (Finpartition.le_splitPartition_of_measurableSet_generateFrom hAB_m)).trans
      (condPartTerm_splitPartition_le (hR B.val B.property))
    have hreal_lt : ν.real (B.val ∆ AB B) < min (ε' / 2) δ₁ :=
      ENNReal.toReal_lt_of_lt_ofReal (symmDiff_comm (B.val : Set (ℕ → A)) (AB B) ▸ hAB_lt B)
    have hd := hη (x := ν.real (B.val \ AB B)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact ((measureReal_mono (μ := ν) (s₁ := B.val \ AB B) (s₂ := B.val ∆ AB B)
        fun _ hx ↦ Or.inl hx).trans_lt hreal_lt).trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
    linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
  have hcond_lt : condPartitionEntropy ν R Q < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm ν hR hQm, ← Finset.sum_coe_sort R.parts]
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne']
  have hdyn_le : dynamicalPartitionEntropy (shift A) ν R ≤
      dynamicalPartitionEntropy (shift A) ν (cutoffPartition s) + ε := by
    have h1 := hν.dynamicalPartitionEntropy_le_add hQm hR
    have h2 := hν.dynamicalPartitionEntropy_dynamicalRefinement (measurableSet_cutoffPartition s)
      (le_sup_right : 1 ≤ m)
    linarith
  refine (ENNReal.ofReal_le_ofReal hdyn_le).trans ?_
  rw [ENNReal.ofReal_add (dynamicalPartitionEntropy_nonneg _ _) hε.le]
  exact add_le_add
    (le_iSup₂ (f := fun (t : Finset A) (_ : s₀ ⊆ t) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy (shift A) ν (cutoffPartition t)))
      s Finset.subset_union_left) le_rfl

end CutoffApproximation

section FinitePrefixEntropy

private lemma dynamicalPartitionEntropy_le_condPartitionEntropy_dynamicalRefinement
    {X : Type*} [MeasurableSpace X] {T : X → X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T ν ν) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (n : ℕ) :
    dynamicalPartitionEntropy T ν P ≤
      condPartitionEntropy ν (P.preimage (T^[n])) (P.dynamicalRefinement T n) := by
  have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n
  have hTpn : ∀ A ∈ (P.preimage (T^[n])).parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hP (hT.iterate n).measurable
  have hstep (m : ℕ) : partitionEntropy ν (P.dynamicalRefinement T (m + n)) ≤
      partitionEntropy ν (P.dynamicalRefinement T n) +
        (m : ℝ) * condPartitionEntropy ν (P.preimage (T^[n])) (P.dynamicalRefinement T n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_right_comm, P.dynamicalRefinement_add T (m + n) 1, P.dynamicalRefinement_one T,
        inf_comm, partitionEntropy_inf_eq_add_condPartitionEntropy]
      have hpre : P.preimage (T^[m + n]) = (P.preimage (T^[n])).preimage (T^[m]) := by
        rw [← Finpartition.preimage_comp, ← Function.iterate_add, Nat.add_comm]
      have href : P.dynamicalRefinement T (m + n) ≤ (P.dynamicalRefinement T n).preimage (T^[m]) :=
        (P.dynamicalRefinement_add T m n) ▸ inf_le_right
      have hcond_le : condPartitionEntropy ν (P.preimage (T^[m + n]))
            (P.dynamicalRefinement T (m + n)) ≤
          condPartitionEntropy ν (P.preimage (T^[n])) (P.dynamicalRefinement T n) := by
        rw [hpre]
        refine (condPartitionEntropy_mono_right (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          hTpn (hT.iterate m).measurable)
          (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (m + n))
          href).trans_eq ?_
        rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
          (hT.iterate m).partitionEntropy_preimage
            (fun _ ↦ Finpartition.measurableSet_of_mem_inf hTpn hPn),
          (hT.iterate m).partitionEntropy_preimage hPn]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hdiv : ∀ m ≥ 1,
      partitionEntropy ν (P.dynamicalRefinement T (m + n)) / ((m + n : ℕ) : ℝ) ≤
        partitionEntropy ν (P.dynamicalRefinement T n) / ((m + n : ℕ) : ℝ) +
          ((m : ℝ) / ((m + n : ℕ) : ℝ)) *
            condPartitionEntropy ν (P.preimage (T^[n])) (P.dynamicalRefinement T n) :=
    fun m hm ↦ by
      have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine (div_le_div_of_nonneg_right (hstep m) hpos.le).trans_eq ?_
      rw [add_div, mul_div_right_comm]
  have ht_lhs : Tendsto (fun m : ℕ ↦
      partitionEntropy ν (P.dynamicalRefinement T (m + n)) / ((m + n : ℕ) : ℝ))
      atTop (𝓝 (dynamicalPartitionEntropy T ν P)) :=
    (hT.tendsto_partitionEntropy_div hP).comp (tendsto_add_atTop_nat n)
  have ht_den : Tendsto (fun m : ℕ ↦ ((m + n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
  have ht_c1 : Tendsto (fun m : ℕ ↦
      partitionEntropy ν (P.dynamicalRefinement T n) / ((m + n : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht_den
  have ht_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 - (n : ℝ) / ((m + n : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht_den)
    rw [sub_zero] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hne : ((m + n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [Nat.cast_add]; field_simp; ring
  have ht_rhs := ht_c1.add (ht_ratio.mul_const
    (condPartitionEntropy ν (P.preimage (T^[n])) (P.dynamicalRefinement T n)))
  simpa using le_of_tendsto_of_tendsto ht_lhs ht_rhs ((eventually_ge_atTop 1).mono hdiv)

private lemma condPartitionEntropy_ofFibers_eq_sum {X β γ : Type*} [MeasurableSpace X]
    [Fintype β] [Fintype γ] (ν : Measure X) [IsFiniteMeasure ν] {f : X → β} {g : X → γ}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) (hg : ∀ c : γ, MeasurableSet (g ⁻¹' {c})) :
    condPartitionEntropy ν (Finpartition.ofFibers f) (Finpartition.ofFibers g) =
      ∑ c : γ, ν.real (g ⁻¹' {c}) *
        ∑ b : β, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) := by
  rw [condPartitionEntropy_def, Finpartition.ofFibers_inf, partitionEntropy_ofFibers,
    partitionEntropy_ofFibers]
  have hprod : ∑ p : β × γ, Real.negMulLog (ν.real ((fun x ↦ (f x, g x)) ⁻¹' {p})) =
      ∑ c : γ, ∑ b : β, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c})) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 2; ext x; simp [Prod.ext_iff]
  rw [hprod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc0 : ν.real (g ⁻¹' {c}) = 0
  · have hbc0 (b : β) : ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) = 0 := le_antisymm
      ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hc0) measureReal_nonneg
    simp [hc0, hbc0]
  · have hsum_c : ∑ b : β, ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) = ν.real (g ⁻¹' {c}) := by
      have hunion : (⋃ b ∈ (Finset.univ : Finset β), f ⁻¹' {b} ∩ g ⁻¹' {c}) = g ⁻¹' {c} := by
        ext x; simp
      rw [← measureReal_biUnion_finset (μ := ν) (f := fun b ↦ f ⁻¹' {b} ∩ g ⁻¹' {c})
        (fun b₁ _ b₂ _ hne ↦ ((Set.disjoint_singleton.mpr hne).preimage f).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun b _ ↦ (hf b).inter (hg c)), hunion]
    have hexp (b : β) (_ : b ∈ (Finset.univ : Finset β)) :
        Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c})) =
          (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) *
              Real.negMulLog (ν.real (g ⁻¹' {c})) +
            ν.real (g ⁻¹' {c}) *
              Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) := by
      conv_lhs => rw [show ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) =
        ν.real (g ⁻¹' {c}) * (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) from
          (mul_div_cancel₀ _ hc0).symm]
      exact Real.negMulLog_mul _ _
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hsum_c, div_self hc0, one_mul, ← Finset.mul_sum, add_sub_cancel_left]

private lemma monotoneOn_negMulLog :
    MonotoneOn Real.negMulLog (Set.Icc (0 : ℝ) (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) Real.continuous_negMulLog.continuousOn
    (Real.differentiableOn_negMulLog.mono fun x hx ↦ ?_) fun x hx ↦ ?_
  · simp only [interior_Icc, Set.mem_Ioo] at hx; exact hx.1.ne'
  · simp only [interior_Icc, Set.mem_Ioo] at hx
    rw [Real.deriv_negMulLog hx.1.ne']
    linarith [(Real.log_lt_iff_lt_exp hx.1).mpr hx.2]

private lemma mul_negMulLog_le_negMulLog_mul {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) :
    p * Real.negMulLog u ≤ Real.negMulLog (p * u) := by
  linarith [Real.negMulLog_mul p u, mul_nonneg hu0 (Real.negMulLog_nonneg hp0 hp1)]

private lemma cutoff_good_sum_le
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (s : Finset A) (n : ℕ) :
    let f : (ℕ → A) → Option s := fun y ↦ cutoff s (y n)
    let g : (ℕ → A) → Fin n → Option s := fun y i ↦ cutoff s (y i.val)
    ENNReal.ofReal (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome),
        ν.real (g ⁻¹' {c}) *
          ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) ≤
      condShiftEntropy ν n := by
  classical
  dsimp only
  let f : (ℕ → A) → Option s := fun y ↦ cutoff s (y n)
  let g : (ℕ → A) → Fin n → Option s := fun y i ↦ cutoff s (y i.val)
  let embed : (Fin n → s) → (Fin n → Option s) := fun a i ↦ some (a i)
  have hinj_emb : Function.Injective embed := fun a₁ a₂ h ↦
    funext fun i ↦ Option.some.inj (congrFun h i)
  have himg_emb : (Finset.univ : Finset (Fin n → s)).image embed =
      Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome) := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun hc ↦ ⟨fun i ↦ Option.get (c i) (hc i), funext fun i ↦ Option.some_get _⟩⟩
    rintro ⟨a, rfl⟩ i; simp [embed]
  rw [← himg_emb, Finset.sum_image (fun a₁ _ a₂ _ h ↦ hinj_emb h)]
  have hterm_nn (a : Fin n → s) : 0 ≤ ν.real (g ⁻¹' {embed a}) * ∑ b : Option s,
      Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {embed a}) / ν.real (g ⁻¹' {embed a})) :=
    mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun b _ ↦
      Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
        (div_le_one_of_le₀ (measureReal_mono (μ := ν) Set.inter_subset_right) measureReal_nonneg))
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hterm_nn a]
  let lift : (Fin n → s) → (Fin n → A) := fun a i ↦ (a i).val
  have hinj_lift : Function.Injective lift := fun a₁ a₂ h ↦
    funext fun i ↦ Subtype.ext (congrFun h i)
  let _ : MeasurableSpace (Option s) := ⊤
  have hpt (a : Fin n → s) :
      ENNReal.ofReal (ν.real (g ⁻¹' {embed a}) * ∑ b : Option s,
          Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {embed a}) / ν.real (g ⁻¹' {embed a}))) ≤
        ν.map (prefixProj A n) {lift a} * shannonEntropy (condCoordLaw ν n (lift a)) := by
    have hg_pre : g ⁻¹' {embed a} = prefixProj A n ⁻¹' {lift a} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, embed, g, lift,
        prefixProj_apply]
      exact forall_congr' fun i ↦ cutoff_eq_some_iff s (y i.val) (a i)
    have hpref_meas : ν.map (prefixProj A n) {lift a} = ν (g ⁻¹' {embed a}) := by
      rw [Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton _), hg_pre]
    by_cases ha0 : ν.real (g ⁻¹' {embed a}) = 0
    · have ha_enn : ν.map (prefixProj A n) {lift a} = 0 := by
        rw [hpref_meas, ← ofReal_measureReal (measure_ne_top ν _), ha0, ENNReal.ofReal_zero]
      simp [ha0, ha_enn]
    · have hf_pre (b : Option s) : f ⁻¹' {b} = (fun y : ℕ → A ↦ y n) ⁻¹' (cutoff s ⁻¹' {b}) := rfl
      have hcond_eq (b : Option s) :
          ν.real (f ⁻¹' {b} ∩ g ⁻¹' {embed a}) / ν.real (g ⁻¹' {embed a}) =
            ((condCoordLaw ν n (lift a)).map (cutoff s)).real {b} := by
        have hdis := measure_prefixProj_inter_eq_mul_condCoordLaw (ν := ν) n (lift a)
          (cutoff s ⁻¹' {b})
        rw [Measure.real, hg_pre, hf_pre, Set.inter_comm, hdis, ENNReal.toReal_mul, hpref_meas,
          ← Measure.real, hg_pre, mul_div_cancel_left₀ _ (hg_pre ▸ ha0), Measure.real,
          Measure.map_apply (measurable_cutoff s) MeasurableSet.of_discrete]
      simp_rw [hcond_eq]
      have hsh_nn : ∀ b : Option s, 0 ≤ Real.negMulLog
          (((condCoordLaw ν n (lift a)).map (cutoff s)).real {b}) := fun b ↦
        Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob _ _)
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _),
        ← hpref_meas, ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hsh_nn b,
        ← tsum_fintype (L := .unconditional _), ← shannonEntropy_def]
      exact mul_le_mul_right (shannonEntropy_map_le (condCoordLaw ν n (lift a)) (cutoff s)) _
  refine (Finset.sum_le_sum fun a _ ↦ hpt a).trans ?_
  calc ∑ a : Fin n → s, ν.map (prefixProj A n) {lift a} * shannonEntropy (condCoordLaw ν n (lift a))
      = ∑' a : Fin n → s,
          ν.map (prefixProj A n) {lift a} * shannonEntropy (condCoordLaw ν n (lift a)) :=
          (tsum_fintype (L := .unconditional _) _).symm
    _ ≤ ∑' x : Fin n → A,
          ν.map (prefixProj A n) {x} * shannonEntropy (condCoordLaw ν n x) :=
          tsum_comp_le_tsum_of_injective hinj_lift
            (fun x : Fin n → A ↦ ν.map (prefixProj A n) {x} * shannonEntropy (condCoordLaw ν n x))
    _ = condShiftEntropy ν n := by
          rw [condShiftEntropy_def, lintegral_countable']
          exact tsum_congr fun x ↦ mul_comm _ _

private lemma cutoff_bad_sum_lt
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν)
    (hfin : shannonEntropy (ν.map (· 0)) < ⊤) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Finset A, ∀ s : Finset A, s₀ ⊆ s →
      let f : (ℕ → A) → Option s := fun y ↦ cutoff s (y n)
      let g : (ℕ → A) → Fin n → Option s := fun y i ↦ cutoff s (y i.val)
      ∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome),
        ν.real (g ⁻¹' {c}) * ∑ b : Option s,
          Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) < δ := by
  classical
  let q : Measure A := ν.map (· 0)
  have hq_nn (a : A) : 0 ≤ q.real {a} := measureReal_nonneg
  have hq_le1 (a : A) : q.real {a} ≤ 1 := measureReal_le_one_of_prob q _
  let t : A → ℝ := fun a ↦ Real.negMulLog (q.real {a})
  have ht_nn (a : A) : 0 ≤ t a := Real.negMulLog_nonneg (hq_nn a) (hq_le1 a)
  have ht_enn : ∑' a : A, ENNReal.ofReal (t a) < ⊤ := by simpa [t, q, shannonEntropy_def] using hfin
  have ht_nn_sum : Summable fun a : A ↦ (t a).toNNReal := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.mp (ne_top_of_le_ne_top ht_enn.ne ?_)
    refine le_of_eq (tsum_congr fun a ↦ ?_)
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (ht_nn a)]
  have ht_sum : Summable t := by
    convert NNReal.summable_coe.mpr ht_nn_sum with a
    exact (Real.coe_toNNReal _ (ht_nn a)).symm
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Finset A, (∑' a : A, t a) - ∑ a ∈ K₁, t a < δ / 3 := by
    have hlt : (∑' a : A, t a) - δ / 3 < ∑' a : A, t a := sub_lt_self _ (by positivity)
    obtain ⟨K₁, hK₁⟩ := ((ht_sum.hasSum.eventually (Ioi_mem_nhds hlt)).exists)
    exact ⟨K₁, by linarith⟩
  have hq_sum : Summable fun a : A ↦ q.real {a} := by
    let qnn (a : A) : ℝ≥0 := (q.real {a}).toNNReal
    have hq_enn : ∑' a : A, (qnn a : ℝ≥0∞) = 1 := by
      have hconv : (fun a : A ↦ (qnn a : ℝ≥0∞)) = fun a : A ↦ ENNReal.ofReal (q.real {a}) :=
        funext fun a ↦ by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (hq_nn a)]
      rw [hconv]
      simp_rw [ofReal_measureReal (measure_ne_top q _)]
      have h1 := lintegral_countable' (μ := q) (fun _ ↦ (1 : ℝ≥0∞))
      simpa using h1.symm
    have hqnn_sum : Summable qnn :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (hq_enn ▸ ENNReal.one_ne_top)
    convert NNReal.summable_coe.mpr hqnn_sum with a
    exact (Real.coe_toNNReal _ (hq_nn a)).symm
  have hbig_fin : {a : A | ¬ q.real {a} < Real.exp (-1)}.Finite :=
    Filter.eventually_cofinite.mp (hq_sum.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos (-1))))
  let K : Finset A := K₁ ∪ hbig_fin.toFinset
  have hq_has1 : HasSum (fun a : A ↦ q.real {a}) 1 := by
    have h1 : ∑' a : A, ENNReal.ofReal (q.real {a}) = 1 := by
      simp_rw [ofReal_measureReal (measure_ne_top q _)]
      have h := lintegral_countable' (μ := q) (fun _ ↦ (1 : ℝ≥0∞))
      simpa using h.symm
    have heq : ENNReal.ofReal (∑' a : A, q.real {a}) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg hq_nn hq_sum, h1]
    exact (ENNReal.ofReal_eq_one.mp heq) ▸ hq_sum.hasSum
  let M : ℝ := (1 + (K.card : ℝ)) * ((n : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Finset A, 1 - ∑ a ∈ s₁, q.real {a} < δ / (3 * M) := by
    have hlt : 1 - δ / (3 * M) < 1 := sub_lt_self _ (by positivity)
    obtain ⟨s₁, hs₁⟩ := (hq_has1.eventually (Ioi_mem_nhds hlt)).exists
    exact ⟨s₁, by linarith⟩
  refine ⟨K ∪ s₁, fun s hs ↦ ?_⟩
  have hKs : K ⊆ s := Finset.subset_union_left.trans hs
  have hs₁s : s₁ ⊆ s := Finset.subset_union_right.trans hs
  dsimp only
  let f : (ℕ → A) → Option s := fun y ↦ cutoff s (y n)
  let g : (ℕ → A) → Fin n → Option s := fun y i ↦ cutoff s (y i.val)
  let badC : Finset (Fin n → Option s) :=
    Finset.univ.filter fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome
  let E_bad : Set (ℕ → A) := ⋃ c ∈ badC, g ⁻¹' {c}
  let _ : MeasurableSpace (Option s) := ⊤
  have hf_meas (b : Option s) : MeasurableSet (f ⁻¹' {b}) :=
    (measurable_cutoff s).comp (measurable_pi_apply n) MeasurableSet.of_discrete
  have hg_meas (c : Fin n → Option s) : MeasurableSet (g ⁻¹' {c}) :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_cutoff s).comp (measurable_pi_apply i.val))
      MeasurableSet.of_discrete
  have hE_meas : MeasurableSet E_bad :=
    Finset.measurableSet_biUnion badC fun c _ ↦ hg_meas c
  have hdisj : (badC : Set (Fin n → Option s)).PairwiseDisjoint (fun c ↦ g ⁻¹' {c}) :=
    fun c₁ _ c₂ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g
  have hp_bad_eq : ∑ c ∈ badC, ν.real (g ⁻¹' {c}) = ν.real E_bad :=
    (measureReal_biUnion_finset hdisj fun c _ ↦ hg_meas c).symm
  by_cases hp0 : ν.real E_bad = 0
  · have hc0 (c : Fin n → Option s) (hc : c ∈ badC) : ν.real (g ⁻¹' {c}) = 0 :=
      le_antisymm
        ((measureReal_mono (Set.subset_biUnion_of_mem hc) (measure_ne_top ν E_bad)).trans_eq hp0)
        measureReal_nonneg
    rw [Finset.sum_eq_zero fun c hc ↦ by rw [hc0 c hc, zero_mul]]
    exact hδ
  have hp_pos : 0 < ν.real E_bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
  have hp_le1 : ν.real E_bad ≤ 1 := measureReal_le_one_of_prob ν E_bad
  let u : Option s → ℝ := fun b ↦ ν.real (f ⁻¹' {b} ∩ E_bad) / ν.real E_bad
  have hstep1 : ∑ c ∈ badC, ν.real (g ⁻¹' {c}) *
        ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) ≤
      ∑ b : Option s, ν.real E_bad * Real.negMulLog (u b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hw1 : ∑ c ∈ badC, ν.real (g ⁻¹' {c}) / ν.real E_bad = 1 := by
      rw [← Finset.sum_div, hp_bad_eq, div_self hp0]
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (p := fun c ↦ ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hw1
      fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    have hpt (c : Fin n → Option s) (_ : c ∈ badC) :
        (ν.real (g ⁻¹' {c}) / ν.real E_bad) •
          (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) =
          ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real E_bad := by
      simp only [smul_eq_mul]
      by_cases hc0 : ν.real (g ⁻¹' {c}) = 0
      · simp [hc0, le_antisymm ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hc0)
          measureReal_nonneg]
      · exact div_mul_div_cancel₀' hc0 _ _
    have hsum_inter : ∑ c ∈ badC, ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) =
        ν.real (f ⁻¹' {b} ∩ E_bad) := by
      have hunion : (⋃ c ∈ badC, f ⁻¹' {b} ∩ g ⁻¹' {c}) = f ⁻¹' {b} ∩ E_bad := by
        ext x; simp [E_bad]
      rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ hne ↦
        (hdisj ‹_› ‹_› hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun c _ ↦ (hf_meas b).inter (hg_meas c)), hunion]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, hsum_inter] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hp_pos.le
    rw [Finset.mul_sum] at hmul
    exact (Finset.sum_congr rfl fun c _ ↦ by
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_div_cancel₀ _ hp0]).le.trans hmul
  have hu_nn (b : Option s) : 0 ≤ u b := div_nonneg measureReal_nonneg hp_pos.le
  have hu_le1 (b : Option s) : u b ≤ 1 :=
    div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right (measure_ne_top ν E_bad)) hp_pos.le
  have hnone_le : ν.real E_bad * Real.negMulLog (u none) ≤ ν.real E_bad :=
    mul_le_of_le_one_right hp_pos.le
      ((Real.negMulLog_le_one_sub_self (hu_nn none)).trans (by linarith [hu_nn none]))
  have hsome_mul_le (a : s) : ν.real E_bad * u (some a) ≤ q.real {a.val} := by
    have hmul : ν.real E_bad * u (some a) = ν.real (f ⁻¹' {some a} ∩ E_bad) :=
      mul_div_cancel₀ _ hp0
    have hpre : f ⁻¹' {some a} = (fun y : ℕ → A ↦ y n) ⁻¹' {a.val} := by
      ext y; simp [f, cutoff_eq_some_iff]
    have hmar : ν.map (fun y : ℕ → A ↦ y n) = q := by
      have hcomp : (fun y : ℕ → A ↦ y n) = (fun y : ℕ → A ↦ y 0) ∘ (shift A)^[n] := by
        funext y; simp [TauCeti.Probability.shift_iterate_apply]
      rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (hν.iterate n).measurable,
        (hν.iterate n).map_eq]
    rw [hmul]
    calc ν.real (f ⁻¹' {some a} ∩ E_bad)
        ≤ ν.real (f ⁻¹' {some a}) := measureReal_mono Set.inter_subset_left
      _ = (ν.map fun y : ℕ → A ↦ y n).real {a.val} := by
            rw [hpre, Measure.real, Measure.real,
              Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)]
      _ = q.real {a.val} := by rw [hmar]
  have hsome_split : ∑ a : s, ν.real E_bad * Real.negMulLog (u (some a)) ≤
      (K.card : ℝ) * ν.real E_bad + (∑' a : A, t a) - ∑ a ∈ K, t a := by
    have hsum_filter := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset s)
      (fun a : s ↦ a.val ∈ K) (fun a : s ↦ ν.real E_bad * Real.negMulLog (u (some a)))).symm
    have hK_le : ∑ a ∈ Finset.univ.filter (fun a : s ↦ a.val ∈ K),
        ν.real E_bad * Real.negMulLog (u (some a)) ≤ (K.card : ℝ) * ν.real E_bad := by
      have hpt : ∀ a : s, ν.real E_bad * Real.negMulLog (u (some a)) ≤ ν.real E_bad := fun a ↦
        mul_le_of_le_one_right hp_pos.le
          ((Real.negMulLog_le_one_sub_self (hu_nn _)).trans (by linarith [hu_nn (some a)]))
      refine (Finset.sum_le_sum fun a _ ↦ hpt a).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp_pos.le
      norm_cast
      have hinj : Function.Injective (fun a : {a : s // a.val ∈ K} ↦
          (⟨a.val.val, a.property⟩ : K)) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : K ↦ x.val) h))
      rw [← Fintype.card_coe K, ← Fintype.card_subtype (fun a : s ↦ a.val ∈ K)]
      exact Fintype.card_le_of_injective _ hinj
    have htail_le : ∑ a ∈ Finset.univ.filter (fun a : s ↦ ¬ a.val ∈ K),
        ν.real E_bad * Real.negMulLog (u (some a)) ≤ (∑' a : A, t a) - ∑ a ∈ K, t a := by
      have hpt (a : s) (ha : ¬ a.val ∈ K) :
          ν.real E_bad * Real.negMulLog (u (some a)) ≤ t a.val := by
        have hq_exp : q.real {a.val} ≤ Real.exp (-1) := by
          by_contra hlt
          push Not at hlt
          exact ha (Finset.mem_union_right _ (hbig_fin.mem_toFinset.mpr (not_lt.mpr hlt.le)))
        have hmul_nn : 0 ≤ ν.real E_bad * u (some a) := mul_nonneg hp_pos.le (hu_nn _)
        exact (mul_negMulLog_le_negMulLog_mul hp_pos.le hp_le1 (hu_nn _)).trans
          (monotoneOn_negMulLog ⟨hmul_nn, (hsome_mul_le a).trans hq_exp⟩
            ⟨hq_nn a.val, hq_exp⟩ (hsome_mul_le a))
      refine (Finset.sum_le_sum fun a ha ↦ hpt a (Finset.mem_filter.mp ha).2).trans ?_
      have hmap : ∑ a ∈ Finset.univ.filter (fun a : s ↦ a.val ∉ K), t a.val =
          ∑ x ∈ s \ K, t x := by
        have hinj : ∀ a₁ ∈ Finset.univ.filter (fun a : s ↦ a.val ∉ K),
            ∀ a₂ ∈ Finset.univ.filter (fun a : s ↦ a.val ∉ K), a₁.val = a₂.val → a₁ = a₂ :=
          fun _ _ _ _ h ↦ Subtype.ext h
        rw [← Finset.sum_image (f := t) (g := Subtype.val) hinj]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Subtype.exists]
        exact ⟨fun ⟨a, ha, hmem, hax⟩ ↦ hax ▸ ⟨ha, hmem⟩, fun ⟨hxs, hxK⟩ ↦ ⟨x, hxs, hxK, rfl⟩⟩
      rw [hmap]
      have hsplit : ∑ x ∈ s, t x = ∑ x ∈ s \ K, t x + ∑ x ∈ K, t x :=
        (Finset.sum_sdiff hKs).symm
      have hle_tsum : ∑ x ∈ s, t x ≤ ∑' x : A, t x := ht_sum.sum_le_tsum s fun _ _ ↦ ht_nn _
      linarith
    linarith
  have hK_mono : ∑ a ∈ K₁, t a ≤ ∑ a ∈ K, t a :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ ht_nn _
  have hp_bad_bound : ν.real E_bad ≤ (n : ℝ) * (1 - ∑ a ∈ s₁, q.real {a}) := by
    have hsub : E_bad ⊆ ⋃ i : Fin n, (fun y : ℕ → A ↦ y i.val) ⁻¹' (s : Set A)ᶜ := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
      rw [Finset.mem_filter] at hc
      push Not at hc
      obtain ⟨i, hi⟩ := hc.2
      have hnone : cutoff s (y i.val) = none := by
        have hyi : g y i = c i := congrFun hyc i
        cases hci : c i with
        | none => rwa [hci] at hyi
        | some b => exact False.elim (hi (by simp [hci]))
      exact Set.mem_iUnion.mpr ⟨i, (cutoff_eq_none_iff s (y i.val)).mp hnone⟩
    have hmar_i (i : Fin n) : ν.real ((fun y : ℕ → A ↦ y i.val) ⁻¹' (s : Set A)ᶜ) =
        q.real (s : Set A)ᶜ := by
      have hcomp : (fun y : ℕ → A ↦ y i.val) = (fun y : ℕ → A ↦ y 0) ∘ (shift A)^[i.val] := by
        funext y; simp [TauCeti.Probability.shift_iterate_apply]
      rw [Measure.real, ← Measure.map_apply (measurable_pi_apply i.val) MeasurableSet.of_discrete,
        hcomp, ← Measure.map_map (measurable_pi_apply 0) (hν.iterate i.val).measurable,
        (hν.iterate i.val).map_eq]
      rfl
    have hsum_s : q.real (s : Set A)ᶜ = 1 - ∑ a ∈ s, q.real {a} := by
      have huniv_diff : (s : Set A)ᶜ = Set.univ \ (s : Set A) := by ext; simp
      have hs_eq : q.real (s : Set A) = ∑ a ∈ s, q.real {a} := by
        have hbi : (⋃ a ∈ s, ({a} : Set A)) = (s : Set A) := by ext; simp
        rw [← hbi]
        exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          fun _ _ ↦ MeasurableSet.of_discrete
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, hs_eq]
    have hmono_s : ∑ a ∈ s₁, q.real {a} ≤ ∑ a ∈ s, q.real {a} :=
      Finset.sum_le_sum_of_subset_of_nonneg hs₁s fun _ _ _ ↦ hq_nn _
    calc ν.real E_bad
        ≤ ν.real (⋃ i : Fin n, (fun y : ℕ → A ↦ y i.val) ⁻¹' (s : Set A)ᶜ) :=
            measureReal_mono hsub
      _ ≤ ∑ i : Fin n, ν.real ((fun y : ℕ → A ↦ y i.val) ⁻¹' (s : Set A)ᶜ) :=
            measureReal_iUnion_fintype_le _
      _ = (n : ℝ) * q.real (s : Set A)ᶜ := by
            rw [Finset.sum_congr rfl fun i _ ↦ hmar_i i]; simp
      _ ≤ (n : ℝ) * (1 - ∑ a ∈ s₁, q.real {a}) := by
            rw [hsum_s]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hM_bound : (1 + (K.card : ℝ)) * ν.real E_bad < δ / 3 := by
    have h1 : (1 + (K.card : ℝ)) * ν.real E_bad ≤ M * (1 - ∑ a ∈ s₁, q.real {a}) := by
      dsimp only [M]
      calc (1 + (K.card : ℝ)) * ν.real E_bad
          ≤ (1 + (K.card : ℝ)) * ((n : ℝ) * (1 - ∑ a ∈ s₁, q.real {a})) :=
              mul_le_mul_of_nonneg_left hp_bad_bound (by positivity)
        _ ≤ (1 + (K.card : ℝ)) * (((n : ℝ) + 1) * (1 - ∑ a ∈ s₁, q.real {a})) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) ?_)
                (by positivity)
              have hle1 : ∑ a ∈ s₁, q.real {a} ≤ 1 := by
                have hs1_sum : ∑ a ∈ s₁, q.real {a} ≤ ∑' a : A, q.real {a} :=
                  hq_sum.sum_le_tsum s₁ fun _ _ ↦ hq_nn _
                linarith [hq_has1.tsum_eq]
              linarith
        _ = ((1 + (K.card : ℝ)) * ((n : ℝ) + 1)) * (1 - ∑ a ∈ s₁, q.real {a}) := by ring
    have h2 : M * (1 - ∑ a ∈ s₁, q.real {a}) < M * (δ / (3 * M)) :=
      mul_lt_mul_of_pos_left hs₁ hM_pos
    have h3 : M * (δ / (3 * M)) = δ / 3 := by field_simp [hM_pos.ne']
    linarith
  calc ∑ c ∈ badC, ν.real (g ⁻¹' {c}) *
        ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))
      ≤ ∑ b : Option s, ν.real E_bad * Real.negMulLog (u b) := hstep1
    _ = ν.real E_bad * Real.negMulLog (u none) +
          ∑ a : s, ν.real E_bad * Real.negMulLog (u (some a)) := Fintype.sum_option _
    _ ≤ (1 + (K.card : ℝ)) * ν.real E_bad + ((∑' a : A, t a) - ∑ a ∈ K, t a) := by
          linarith [hnone_le, hsome_split]
    _ < δ / 3 + δ / 3 := by linarith [hM_bound, hK₁, hK_mono]
    _ < δ := by linarith

private lemma dynamicalPartitionEntropy_cutoff_le
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν)
    (hfin : shannonEntropy (ν.map (· 0)) < ⊤) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Finset A, ∀ s : Finset A, s₀ ⊆ s →
      ENNReal.ofReal (dynamicalPartitionEntropy (shift A) ν (cutoffPartition s)) ≤
        condShiftEntropy ν n + ENNReal.ofReal δ := by
  classical
  obtain ⟨s₀, hs₀⟩ := cutoff_bad_sum_lt hν hfin n hδ
  refine ⟨s₀, fun s hs ↦ ?_⟩
  let _ : MeasurableSpace (Option s) := ⊤
  let f : (ℕ → A) → Option s := fun y ↦ cutoff s (y n)
  let g : (ℕ → A) → Fin n → Option s := fun y i ↦ cutoff s (y i.val)
  have hf_meas (b : Option s) : MeasurableSet (f ⁻¹' {b}) :=
    (measurable_cutoff s).comp (measurable_pi_apply n) MeasurableSet.of_discrete
  have hg_meas (c : Fin n → Option s) : MeasurableSet (g ⁻¹' {c}) :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_cutoff s).comp (measurable_pi_apply i.val))
      MeasurableSet.of_discrete
  have hpre_eq : (cutoffPartition s).preimage ((shift A)^[n]) = Finpartition.ofFibers f := by
    rw [cutoffPartition, Finpartition.preimage_ofFibers]
    congr 1; funext y; simp [f, TauCeti.Probability.shift_iterate_apply]
  have hdyn_eq : (cutoffPartition s).dynamicalRefinement (shift A) n = Finpartition.ofFibers g :=
    dynamicalRefinement_cutoffPartition s n
  have hle_cond := dynamicalPartitionEntropy_le_condPartitionEntropy_dynamicalRefinement
    hν (measurableSet_cutoffPartition s) n
  rw [hpre_eq, hdyn_eq, condPartitionEntropy_ofFibers_eq_sum ν hf_meas hg_meas] at hle_cond
  have hsplit : ∑ c : Fin n → Option s, ν.real (g ⁻¹' {c}) *
        ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) =
      (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome),
          ν.real (g ⁻¹' {c}) *
            ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome),
          ν.real (g ⁻¹' {c}) *
            ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hgood_nn : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome),
      ν.real (g ⁻¹' {c}) *
        ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun b _ ↦
      Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
        (div_le_one_of_le₀ (measureReal_mono (μ := ν) Set.inter_subset_right) measureReal_nonneg))
  have hbad_nn : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome),
      ν.real (g ⁻¹' {c}) *
        ∑ b : Option s, Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun b _ ↦
      Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
        (div_le_one_of_le₀ (measureReal_mono (μ := ν) Set.inter_subset_right) measureReal_nonneg))
  calc ENNReal.ofReal (dynamicalPartitionEntropy (shift A) ν (cutoffPartition s))
      ≤ ENNReal.ofReal (
          (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome),
              ν.real (g ⁻¹' {c}) * ∑ b : Option s,
                Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) +
            (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome),
              ν.real (g ⁻¹' {c}) * ∑ b : Option s,
                Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c})))) :=
          ENNReal.ofReal_le_ofReal (hsplit ▸ hle_cond)
    _ = ENNReal.ofReal (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ∀ i, (c i).isSome),
            ν.real (g ⁻¹' {c}) * ∑ b : Option s,
              Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) +
          ENNReal.ofReal (∑ c ∈ Finset.univ.filter (fun c : Fin n → Option s ↦ ¬ ∀ i, (c i).isSome),
            ν.real (g ⁻¹' {c}) * ∑ b : Option s,
              Real.negMulLog (ν.real (f ⁻¹' {b} ∩ g ⁻¹' {c}) / ν.real (g ⁻¹' {c}))) :=
          ENNReal.ofReal_add hgood_nn hbad_nn
    _ ≤ condShiftEntropy ν n + ENNReal.ofReal δ :=
          add_le_add (cutoff_good_sum_le s n) (ENNReal.ofReal_le_ofReal (hs₀ s hs).le)

/-- For any shift-invariant probability measure `ν` on `ℕ → A` over a countable alphabet `A` with
finite one-coordinate Shannon entropy `shannonEntropy (ν.map (· 0)) < ⊤`, the Kolmogorov–Sinai
entropy is bounded above by the `n`-step conditional coordinate entropy `condShiftEntropy ν n`. -/
theorem kolmogorovSinaiEntropy_shift_le_condShiftEntropy
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν)
    (hfin : shannonEntropy (ν.map (· 0)) < ⊤) (n : ℕ) :
    kolmogorovSinaiEntropy (shift A) ν ≤ condShiftEntropy ν n := by
  refine le_of_forall_pos_le_add_ofReal fun δ hδ ↦ ?_
  obtain ⟨s₀, hs₀⟩ := dynamicalPartitionEntropy_cutoff_le hν hfin n hδ
  exact (kolmogorovSinaiEntropy_shift_le_iSup_cutoff hν s₀).trans (iSup₂_le hs₀)

/-- Unconditional countable-alphabet entropy bound: for any shift-invariant probability measure `ν`
on `ℕ → A`, `kolmogorovSinaiEntropy (shift A) ν ≤ shannonEntropy (ν.map (· 0))`. -/
theorem kolmogorovSinaiEntropy_shift_le_shannonEntropy
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν) :
    kolmogorovSinaiEntropy (shift A) ν ≤ shannonEntropy (ν.map (· 0)) := by
  rcases eq_or_lt_of_le (le_top : shannonEntropy (ν.map (· 0)) ≤ ⊤) with htop | hfin
  · rw [htop]; exact le_top
  · exact (kolmogorovSinaiEntropy_shift_le_condShiftEntropy hν hfin 0).trans_eq
      (condShiftEntropy_zero ν)

end FinitePrefixEntropy

section InfinitePiAndRigidity

/-- Exact Kolmogorov–Sinai entropy of the countable-alphabet one-sided Bernoulli shift:
`kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ : ℕ ↦ p) = shannonEntropy p`. -/
theorem kolmogorovSinaiEntropy_shift_infinitePi_of_countable
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    (p : Measure A) [IsProbabilityMeasure p] :
    kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ : ℕ ↦ p) = shannonEntropy p := by
  refine le_antisymm ?_ ?_
  · calc kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ : ℕ ↦ p)
        ≤ shannonEntropy ((Measure.infinitePi fun _ : ℕ ↦ p).map (· 0)) :=
            kolmogorovSinaiEntropy_shift_le_shannonEntropy _ (measurePreserving_shift_infinitePi p)
      _ = shannonEntropy p := by rw [Measure.infinitePi_map_eval]
  · rw [shannonEntropy_def, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let _ : MeasurableSpace (Option s) := ⊤
    let π : (ℕ → A) → (ℕ → Option s) := fun y n ↦ cutoff s (y n)
    have hπ_meas : Measurable π := measurable_pi_iff.mpr fun n ↦
      (measurable_cutoff s).comp (measurable_pi_apply n)
    let p_s : Measure (Option s) := p.map (cutoff s)
    have hπ_map :
        (Measure.infinitePi fun _ : ℕ ↦ p).map π = Measure.infinitePi fun _ : ℕ ↦ p_s :=
      Measure.infinitePi_map_pi (fun _ ↦ p) (fun _ ↦ measurable_cutoff s)
    have hπ_mp : MeasurePreserving π (Measure.infinitePi fun _ : ℕ ↦ p)
        (Measure.infinitePi fun _ : ℕ ↦ p_s) := ⟨hπ_meas, hπ_map⟩
    have hconj : Function.Semiconj π (shift A) (shift (Option s)) := fun _ ↦ rfl
    have hle := (measurePreserving_shift_infinitePi p_s).kolmogorovSinaiEntropy_le_of_semiconj
      hπ_mp hconj
    rw [kolmogorovSinaiEntropy_shift_infinitePi p_s] at hle
    have hsum_le : ∑ a ∈ s, ENNReal.ofReal (Real.negMulLog (p.real {a})) ≤
        ENNReal.ofReal (∑ b : Option s, Real.negMulLog (p_s.real {b})) := by
      have hnn (b : Option s) : 0 ≤ Real.negMulLog (p_s.real {b}) :=
        Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob p_s {b})
      rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hnn b, Fintype.sum_option]
      refine le_trans ?_ le_add_self
      rw [← Finset.sum_attach s]
      refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
      have hpre : cutoff s ⁻¹' {some a} = {a.val} := by
        ext x; simp [cutoff_eq_some_iff]
      rw [Measure.real, Measure.real,
        Measure.map_apply (measurable_cutoff s) (measurableSet_singleton _), hpre]
    exact hsum_le.trans hle

/-- **Countable-alphabet shift entropy rigidity**: if `ν` is a shift-invariant probability measure
on `ℕ → A` with `shannonEntropy (ν.map (· 0)) < ⊤` and `kolmogorovSinaiEntropy (shift A) ν =
shannonEntropy (ν.map (· 0))`, then `ν` is the i.i.d. product measure with marginal `ν.map (· 0)`.
-/
theorem infinitePi_eq_of_kolmogorovSinaiEntropy_eq_shannonEntropy
    {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] (hν : MeasurePreserving (shift A) ν ν)
    (hfin : shannonEntropy (ν.map (· 0)) < ⊤)
    (heq : kolmogorovSinaiEntropy (shift A) ν = shannonEntropy (ν.map (· 0))) :
    ν = Measure.infinitePi fun _ : ℕ ↦ ν.map (· 0) := by
  let p : Measure A := ν.map (· 0)
  have hcond_eq (n : ℕ) : condShiftEntropy ν n = shannonEntropy p :=
    le_antisymm (condShiftEntropy_le_shannonEntropy hν n)
      (heq ▸ kolmogorovSinaiEntropy_shift_le_condShiftEntropy hν hfin n)
  have hkl_zero (n : ℕ) (a : Fin n → A) (ha : ν.map (prefixProj A n) {a} ≠ 0) :
      condCoordLaw ν n a = p := by
    have hid := lintegral_klDiv_condCoordLaw_add_condShiftEntropy hν n p
    rw [pmfCrossEntropy_self, ← shannonEntropy_toMeasure, Measure.toPMF_toMeasure, hcond_eq n]
      at hid
    have hlint : ∫⁻ a' : Fin n → A, klDiv (condCoordLaw ν n a') p ∂(ν.map (prefixProj A n)) =
        0 := by
      conv_rhs at hid => rw [← add_zero (shannonEntropy p)]
      exact (ENNReal.add_right_inj hfin.ne).mp hid
    rw [lintegral_countable', tsum_eq_zero_iff] at hlint
    have hmul0 := hlint a
    rw [mul_comm, mul_eq_zero] at hmul0
    exact (klDiv_eq_zero_iff).mp (hmul0.resolve_left ha)
  have hcyl (n : ℕ) : ∀ a : Fin n → A, ν (prefixProj A n ⁻¹' {a}) = ∏ i : Fin n, p {a i} := by
    induction n with
    | zero =>
      intro a
      have hpre : prefixProj A 0 ⁻¹' {a} = Set.univ := by
        ext y; simp [funext_iff]
      simp [hpre]
    | succ n ih =>
      intro a'
      let a : Fin n → A := fun i ↦ a' i.castSucc
      let x : A := a' (Fin.last n)
      have hpre : prefixProj A (n + 1) ⁻¹' {a'} =
          prefixProj A n ⁻¹' {a} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' {x} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff,
          Fin.forall_fin_succ', prefixProj_apply, Fin.val_castSucc, Fin.val_last]
        rfl
      rw [hpre, measure_prefixProj_inter_eq_mul_condCoordLaw n a {x}]
      have hmap : ν.map (prefixProj A n) {a} = ∏ i : Fin n, p {a i} := by
        rw [Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton a), ih a]
      rw [Fin.prod_univ_castSucc]
      change _ = (∏ i : Fin n, p {a i}) * p {x}
      by_cases ha0 : ν.map (prefixProj A n) {a} = 0
      · have hprod0 : ∏ i : Fin n, p {a i} = 0 := hmap ▸ ha0
        rw [ha0, hprod0, zero_mul, zero_mul]
      · rw [hmap, hkl_zero n a ha0]
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  let n : ℕ := s.sup id + 1
  let valid (a : Fin n → A) : Prop := ∀ j : Fin n, j.val ∈ s → a j ∈ t j.val
  have hsub (i : ℕ) (hi : i ∈ s) : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hunion : (s : Set ℕ).pi t =
      ⋃ a : {a : Fin n → A // valid a}, prefixProj A n ⁻¹' {a.val} := by
    ext y
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.exists]
    refine ⟨fun hy ↦ ⟨prefixProj A n y, fun j hj ↦ hy j.val hj, rfl⟩, ?_⟩
    rintro ⟨a, ha, hya⟩ i hi
    have hcoe : (⟨i, hsub i hi⟩ : Fin n).val ∈ s := hi
    have hval := ha ⟨i, hsub i hi⟩ hcoe
    rwa [← hya, prefixProj_apply] at hval
  have hdisj : Pairwise (Disjoint on fun a : {a : Fin n → A // valid a} ↦
      prefixProj A n ⁻¹' {a.val}) := fun a₁ a₂ hne ↦
    (Set.disjoint_singleton.mpr (fun h ↦ hne (Subtype.ext h))).preimage (prefixProj A n)
  have hmeas (a : {a : Fin n → A // valid a}) : MeasurableSet (prefixProj A n ⁻¹' {a.val}) :=
    (measurable_prefixProj n) (measurableSet_singleton a.val)
  have hpi_cyl (a : Fin n → A) :
      (Measure.infinitePi fun _ : ℕ ↦ p) (prefixProj A n ⁻¹' {a}) = ∏ i : Fin n, p {a i} := by
    have hpre : prefixProj A n ⁻¹' {a} =
        (Finset.range n : Set ℕ).pi fun j ↦ if h : j < n then {a ⟨j, h⟩} else Set.univ := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range]
      refine ⟨fun hy j hj ↦ by
          rw [dite_eq_left hj, Set.mem_singleton_iff]; exact congrFun hy ⟨j, hj⟩,
        fun hy ↦ funext fun j ↦ by
          have hj := hy j.val j.isLt
          rwa [dite_eq_left j.isLt, Set.mem_singleton_iff] at hj⟩
    rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt]
  calc ν ((s : Set ℕ).pi t)
      = ∑' a : {a : Fin n → A // valid a}, ν (prefixProj A n ⁻¹' {a.val}) := by
          rw [hunion, measure_iUnion hdisj hmeas]
    _ = ∑' a : {a : Fin n → A // valid a}, ∏ i : Fin n, p {a.val i} :=
          tsum_congr fun a ↦ hcyl n a.val
    _ = ∑' a : {a : Fin n → A // valid a},
          (Measure.infinitePi fun _ : ℕ ↦ p) (prefixProj A n ⁻¹' {a.val}) :=
          tsum_congr fun a ↦ (hpi_cyl a.val).symm
    _ = (Measure.infinitePi fun _ : ℕ ↦ p) ((s : Set ℕ).pi t) := by
          rw [hunion, measure_iUnion hdisj hmeas]
    _ = ∏ i ∈ s, p (t i) := Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete

end InfinitePiAndRigidity

section Witnesses

private noncomputable def geomPMF : PMF ℕ :=
  ⟨fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1), CompleteLattice.summable.hasSum_iff.mpr (by
    have hs : HasSum (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) 1 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2⁻¹ : ℝ)
      convert hg using 1
      · ext n; rw [pow_succ']
      · norm_num
    rw [← ENNReal.ofReal_one, ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat (n := 2),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])⟩

private lemma geomPMF_apply (n : ℕ) : geomPMF n = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := rfl

private lemma geomPMF_toReal (n : ℕ) : geomPMF.toMeasure.real {n} = (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton geomPMF n (measurableSet_singleton n),
    geomPMF_apply]
  norm_num

private lemma geomPMF_sing (n : ℕ) : geomPMF.toMeasure {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [PMF.toMeasure_apply_singleton geomPMF n (measurableSet_singleton n), geomPMF_apply]

private lemma shannonEntropy_of_geom (p : Measure ℕ)
    (hp : ∀ n : ℕ, p {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :
    shannonEntropy p = ENNReal.ofReal (2 * Real.log 2) := by
  have hp_real (n : ℕ) : p.real {n} = (2⁻¹ : ℝ) ^ (n + 1) := by
    rw [Measure.real, hp n]; norm_num
  have hnorm : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hsum1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n := by
    simpa [Nat.choose_one_right] using summable_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have htsum1 : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n = 4 := by
    have ht := tsum_choose_mul_geometric_of_norm_lt_one 1 hnorm
    simpa [Nat.choose_one_right] using ht.trans (by norm_num)
  have hterm (n : ℕ) : Real.negMulLog (p.real {n}) =
      ((2⁻¹ : ℝ) * Real.log 2) * (((n + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n) := by
    rw [hp_real, Real.negMulLog, Real.log_pow, Real.log_inv]
    push_cast; rw [pow_succ']; ring
  have htsum : HasSum (fun n : ℕ ↦ Real.negMulLog (p.real {n})) (2 * Real.log 2) := by
    have hs := (hsum1.hasSum.mul_left ((2⁻¹ : ℝ) * Real.log 2))
    rw [htsum1] at hs
    convert hs using 1
    · ext n; exact hterm n
    · ring
  have hnn (n : ℕ) : 0 ≤ Real.negMulLog (p.real {n}) := by
    rw [hp_real]
    exact Real.negMulLog_nonneg (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn htsum.summable, htsum.tsum_eq]

/-- Explicit countable-alphabet Bernoulli shift entropy on `ℕ → ℕ` with geometric symbol law
`p {n} = 2^{-(n + 1)}`:
`kolmogorovSinaiEntropy (shift ℕ) (Measure.infinitePi fun _ ↦ p) =
ENNReal.ofReal (2 * Real.log 2)`. -/
theorem kolmogorovSinaiEntropy_shift_nat_geom (p : Measure ℕ) [IsProbabilityMeasure p]
    (hp : ∀ n : ℕ, p {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :
    kolmogorovSinaiEntropy (shift ℕ) (Measure.infinitePi fun _ : ℕ ↦ p) =
      ENNReal.ofReal (2 * Real.log 2) :=
  (kolmogorovSinaiEntropy_shift_infinitePi_of_countable p).trans (shannonEntropy_of_geom p hp)

private noncomputable def witnessNu : Measure (ℕ → ℕ) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac (fun _ : ℕ ↦ 0) +
    (2⁻¹ : ℝ≥0) • Measure.infinitePi fun _ : ℕ ↦ geomPMF.toMeasure

private instance isProbabilityMeasure_witnessNu : IsProbabilityMeasure witnessNu :=
  isProbabilityMeasure_smul_add_smul _ _ (by ext; norm_num)

private lemma measurePreserving_witnessNu : MeasurePreserving (shift ℕ) witnessNu witnessNu :=
  (measurePreserving_dirac_of_eq measurable_shift (funext fun _ ↦ rfl)).smul_add_smul
    (measurePreserving_shift_infinitePi _) _ _

private lemma witnessNu_ksEntropy :
    kolmogorovSinaiEntropy (shift ℕ) witnessNu = ENNReal.ofReal (Real.log 2) := by
  have h₁ : MeasurePreserving (shift ℕ) (Measure.dirac (fun _ : ℕ ↦ 0))
      (Measure.dirac (fun _ : ℕ ↦ 0)) :=
    measurePreserving_dirac_of_eq measurable_shift (funext fun _ ↦ rfl)
  have h₂ : MeasurePreserving (shift ℕ) (Measure.infinitePi fun _ : ℕ ↦ geomPMF.toMeasure)
      (Measure.infinitePi fun _ : ℕ ↦ geomPMF.toMeasure) := measurePreserving_shift_infinitePi _
  have hab : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by ext; norm_num
  rw [witnessNu, h₁.kolmogorovSinaiEntropy_mix_eq h₂ hab, kolmogorovSinaiEntropy_dirac (shift ℕ),
    kolmogorovSinaiEntropy_shift_nat_geom geomPMF.toMeasure geomPMF_sing, mul_zero, zero_add,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_inv,
    NNReal.coe_ofNat]
  congr 1; ring

private lemma witnessNu_marginal_real (k : ℕ) : (witnessNu.map (· 0)).real {k} =
    (2⁻¹ : ℝ) * (Measure.dirac (0 : ℕ)).real {k} + (2⁻¹ : ℝ) * geomPMF.toMeasure.real {k} := by
  have hmar : witnessNu.map (· 0) =
      (2⁻¹ : ℝ≥0) • Measure.dirac (0 : ℕ) + (2⁻¹ : ℝ≥0) • geomPMF.toMeasure := by
    rw [witnessNu, Measure.map_add _ _ (measurable_pi_apply 0),
      Measure.map_smul _ (measurable_pi_apply 0).aemeasurable,
      Measure.map_smul _ (measurable_pi_apply 0).aemeasurable,
      Measure.map_dirac' (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  rw [hmar, Measure.real, add_apply, smul_apply, smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  norm_num [Measure.real]

private lemma witnessNu_ksEntropy_lt_shannonEntropy :
    ENNReal.ofReal (Real.log 2) < shannonEntropy (witnessNu.map (· 0)) := by
  have hgeom_ent : shannonEntropy geomPMF.toMeasure = ENNReal.ofReal (2 * Real.log 2) :=
    shannonEntropy_of_geom geomPMF.toMeasure geomPMF_sing
  have ha_enn : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_inv_of_pos (by norm_num)]
  have hterm_le (k : ℕ) :
      (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {k})) ≤
        ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {k})) := by
    have hc := Real.concaveOn_negMulLog.2
      (show (Measure.dirac (0 : ℕ)).real {k} ∈ Set.Ici (0 : ℝ) from measureReal_nonneg)
      (show geomPMF.toMeasure.real {k} ∈ Set.Ici (0 : ℝ) from measureReal_nonneg)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    have hd0 : Real.negMulLog ((Measure.dirac (0 : ℕ)).real {k}) = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [Measure.real, Measure.dirac_apply']
      · simp [Measure.real, Measure.dirac_apply', hk0]
    simp only [smul_eq_mul, hd0, mul_zero, zero_add] at hc
    rw [← witnessNu_marginal_real k] at hc
    rw [ha_enn, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hc
  have h0_lt :
      (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {0})) <
        ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {0})) := by
    have hne : (Measure.dirac (0 : ℕ)).real {0} ≠ geomPMF.toMeasure.real {0} := by
      rw [geomPMF_toReal]; norm_num [Measure.real, Measure.dirac_apply']
    have hsc := Real.strictConcaveOn_negMulLog.2
      (show (Measure.dirac (0 : ℕ)).real {0} ∈ Set.Ici (0 : ℝ) from measureReal_nonneg)
      (show geomPMF.toMeasure.real {0} ∈ Set.Ici (0 : ℝ) from measureReal_nonneg) hne
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    have h1 : Real.negMulLog ((Measure.dirac (0 : ℕ)).real {0}) = 0 := by
      simp [Measure.real, Measure.dirac_apply']
    simp only [smul_eq_mul, h1, mul_zero, zero_add] at hsc
    rw [← witnessNu_marginal_real 0] at hsc
    have hpos : 0 < Real.negMulLog ((witnessNu.map (· 0)).real {0}) := lt_of_le_of_lt
      (mul_nonneg (by norm_num) (Real.negMulLog_nonneg measureReal_nonneg
        (measureReal_le_one_of_prob _ _))) hsc
    rw [ha_enn, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hsc
  have h2 : ENNReal.ofReal (Real.log 2) = (2⁻¹ : ℝ≥0∞) * shannonEntropy geomPMF.toMeasure := by
    rw [hgeom_ent, ha_enn, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have htail_ne : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) *
      ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m + 1})) ≠ ⊤ := by
    have hsplit := tsum_eq_zero_add' (f := fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) *
      ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m}))) CompleteLattice.summable
    refine ne_top_of_le_ne_top ?_ (le_add_self.trans_eq hsplit.symm)
    rw [ENNReal.tsum_mul_left, ← shannonEntropy_def, hgeom_ent]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  rw [h2, shannonEntropy_def, shannonEntropy_def, ← ENNReal.tsum_mul_left,
    tsum_eq_zero_add' (f := fun k : ℕ ↦
      (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {k})))
      CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k : ℕ ↦
      ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {k})))
      CompleteLattice.summable]
  exact ENNReal.add_lt_add_of_lt_of_le htail_ne h0_lt (tsum_le_tsum fun m ↦ hterm_le (m + 1))

private lemma witnessNu_shannonEntropy_lt_top :
    shannonEntropy (witnessNu.map (· 0)) < ⊤ := by
  have hgeom_ent : shannonEntropy geomPMF.toMeasure = ENNReal.ofReal (2 * Real.log 2) :=
    shannonEntropy_of_geom geomPMF.toMeasure geomPMF_sing
  rw [shannonEntropy_def, tsum_eq_zero_add' (f := fun k : ℕ ↦
    ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {k}))) CompleteLattice.summable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
  have hsub (m : ℕ) : ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {m + 1})) ≤
      ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m + 1})) +
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2) := by
    have hvm : (witnessNu.map (· 0)).real {m + 1} = (2⁻¹ : ℝ) ^ (m + 3) := by
      rw [witnessNu_marginal_real, show (Measure.dirac (0 : ℕ)).real {m + 1} = 0 by
        simp [Measure.real, Measure.dirac_apply'], geomPMF_toReal]
      ring
    have hg : geomPMF.toMeasure.real {m + 1} = (2⁻¹ : ℝ) ^ (m + 2) := geomPMF_toReal (m + 1)
    have hcalc : Real.negMulLog ((2⁻¹ : ℝ) ^ (m + 3)) ≤
        Real.negMulLog ((2⁻¹ : ℝ) ^ (m + 2)) + (2⁻¹ : ℝ) ^ (m + 2) * Real.log 2 := by
      rw [Real.negMulLog, Real.negMulLog, Real.log_pow, Real.log_pow, Real.log_inv]
      push_cast
      have hp : (2⁻¹ : ℝ) ^ (m + 3) = 2⁻¹ * (2⁻¹ : ℝ) ^ (m + 2) := by ring
      rw [hp, show -(2⁻¹ * (2⁻¹ : ℝ) ^ (m + 2)) * ((↑m + 3) * -Real.log 2) =
          ((↑m + 3) / 2) * ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2) by ring,
        show -(2⁻¹ : ℝ) ^ (m + 2) * ((↑m + 2) * -Real.log 2) +
            (2⁻¹ : ℝ) ^ (m + 2) * Real.log 2 =
          (↑m + 3) * ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2) by ring]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (m + 2))
          (Real.log_pos one_lt_two).le)
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    rw [hvm, hg]
    exact (ENNReal.ofReal_le_ofReal hcalc).trans ENNReal.ofReal_add_le
  have htail1 :
      ∑' m : ℕ, ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m + 1})) < ⊤ := by
    have hsplit := tsum_eq_zero_add' (f := fun m : ℕ ↦
      ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m}))) CompleteLattice.summable
    rw [← shannonEntropy_def, hgeom_ent] at hsplit
    exact lt_of_le_of_lt (le_add_self.trans_eq hsplit.symm) ENNReal.ofReal_lt_top
  have htail2 : ∑' m : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2) < ⊤ := by
    have hsum : Summable fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 2) * Real.log 2 :=
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).summable.mul_left
        ((2⁻¹ : ℝ) ^ 2)).mul_right (Real.log 2) |>.congr fun m ↦ by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (pow_nonneg (by norm_num) _)
      (Real.log_pos one_lt_two).le) hsum]
    exact ENNReal.ofReal_lt_top
  calc ∑' m : ℕ, ENNReal.ofReal (Real.negMulLog ((witnessNu.map (· 0)).real {m + 1}))
      ≤ ∑' m : ℕ, (ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m + 1})) +
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2)) := tsum_le_tsum hsub
    _ = (∑' m : ℕ, ENNReal.ofReal (Real.negMulLog (geomPMF.toMeasure.real {m + 1}))) +
          ∑' m : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 2) * Real.log 2) := tsum_add
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨htail1, htail2⟩

/-- Non-vacuity and separation witness on the countably infinite alphabet `ℕ`: there exists a
shift-invariant probability measure `ν` on `ℕ → ℕ` satisfying
`0 < kolmogorovSinaiEntropy (shift ℕ) ν < shannonEntropy (ν.map (· 0)) < ⊤`. -/
theorem exists_nontrivial_countable_shift_strict_lt_shannonEntropy :
    ∃ (ν : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure ν),
      MeasurePreserving (shift ℕ) ν ν ∧
      0 < kolmogorovSinaiEntropy (shift ℕ) ν ∧
      kolmogorovSinaiEntropy (shift ℕ) ν < shannonEntropy (ν.map (· 0)) ∧
      shannonEntropy (ν.map (· 0)) < ⊤ :=
  ⟨witnessNu, isProbabilityMeasure_witnessNu, measurePreserving_witnessNu,
    witnessNu_ksEntropy ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two),
    witnessNu_ksEntropy ▸ witnessNu_ksEntropy_lt_shannonEntropy,
    witnessNu_shannonEntropy_lt_top⟩

end Witnesses

end MeasureTheory
