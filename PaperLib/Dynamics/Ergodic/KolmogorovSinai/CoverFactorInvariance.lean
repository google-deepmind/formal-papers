module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.Regular
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Cover Coarsening, Factor Invariance, and Continuity of Open-Cover Measure Entropies

This module establishes four structural results for partition-infimum open-cover measure entropy
$h_\mu^-(T, \mathcal{U})$ (`MeasureTheory.openCoverMeasureEntropy`), static cover entropy
$H_\mu(\mathcal{V})$ (`MeasureTheory.openCoverStaticEntropy`), and Romagnoli's subadditive cover
entropy $h_\mu^+(T, \mathcal{U})$ (`MeasureTheory.romagnoliOpenCoverEntropy`):

1. **Indexed refinement coarsening and monotone infimum** (`MeasureTheory.indexedFinpartition`,
   `MeasureTheory.exists_indexed_coarsening_finpartition`,
   `MeasureTheory.sInf_monotone_finpartition_refining_eq`).
2. **Clopen partition approximation on compact zero-dimensional spaces**
   (`MeasureTheory.exists_clopen_indexed_partition_symmDiff_lt`,
   `MeasureTheory.openCoverMeasureEntropy_eq_iInf_clopen`).
3. **Romagnoli factor invariance and invertible coincidence**
   (`MeasureTheory.openCoverStaticEntropy_coverPreimage`,
   `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_coverPreimage`,
   `MeasureTheory.romagnoliOpenCoverEntropy_eq_openCoverMeasureEntropy_of_measurableEquiv`).
4. **Uniform symmetric-difference continuity and separation witness**
   (`MeasureTheory.exists_delta_condPartitionEntropy_lt_of_symmDiff`,
   `MeasureTheory.exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff`,
   `MeasureTheory.exists_nontrivial_coverPreimage_romagnoliOpenCoverEntropy_zero_and_pos`).

## Main declarations

- `MeasureTheory.indexedFinpartition`
- `MeasureTheory.exists_indexed_coarsening_finpartition`
- `MeasureTheory.sInf_monotone_finpartition_refining_eq`
- `MeasureTheory.exists_clopen_indexed_partition_symmDiff_lt`
- `MeasureTheory.openCoverMeasureEntropy_eq_iInf_clopen`
- `MeasureTheory.openCoverStaticEntropy_coverPreimage`
- `MeasureTheory.MeasurePreserving.romagnoliOpenCoverEntropy_coverPreimage`
- `MeasureTheory.romagnoliOpenCoverEntropy_eq_openCoverMeasureEntropy_of_measurableEquiv`
- `MeasureTheory.exists_delta_condPartitionEntropy_lt_of_symmDiff`
- `MeasureTheory.exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff`
- `MeasureTheory.exists_nontrivial_coverPreimage_romagnoliOpenCoverEntropy_zero_and_pos`

## References

* Fangzhou Cai, *Local weighted topological pressure*, arXiv:2307.08021 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Dynamics Filter Finset Function ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology symmDiff

namespace MeasureTheory

/-! ### Section 1: Indexed Partitions, Coarsening, and Monotone Infimum -/

section IndexedRefinement

/-- Finite partition of `Set.univ` induced by a finite pairwise-disjoint cover `A : ι → Set Ω`
by discarding empty cells via `Finpartition.ofErase`. -/
noncomputable def indexedFinpartition {Ω ι : Type*} [Fintype ι] (A : ι → Set Ω)
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i : ι, A i) = Set.univ) :
    Finpartition (Set.univ : Set Ω) := by
  classical
  exact Finpartition.ofErase (Finset.univ.image A)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hdisj fun h ↦ hst (congrArg A h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, huniv])

theorem mem_parts_indexedFinpartition_iff {Ω ι : Type*} [Fintype ι] {A : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on A)} {huniv : (⋃ i : ι, A i) = Set.univ} {E : Set Ω} :
    E ∈ (indexedFinpartition A hdisj huniv).parts ↔ E ≠ ∅ ∧ ∃ i : ι, A i = E := by
  classical
  change E ∈ (Finset.univ.image A).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]

@[simp]
theorem parts_indexedFinpartition {Ω ι : Type*} [Fintype ι] [DecidableEq (Set Ω)]
    (A : ι → Set Ω) (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i : ι, A i) = Set.univ) :
    (indexedFinpartition A hdisj huniv).parts = (Finset.univ.image A).erase ∅ := by
  ext E; simp [mem_parts_indexedFinpartition_iff]

theorem ofErase_image_univ_eq_indexedFinpartition {Ω ι : Type*} [Fintype ι] [DecidableEq (Set Ω)]
    (A : ι → Set Ω) (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i : ι, A i) = Set.univ)
    (hsup : (Finset.univ.image A).SupIndep id)
    (hparts : (Finset.univ.image A).sup id = Set.univ) :
    Finpartition.ofErase (Finset.univ.image A) hsup hparts =
      indexedFinpartition A hdisj huniv := by
  ext E; rw [parts_indexedFinpartition]; rfl

/-- Every part of `indexedFinpartition A hdisj huniv` is measurable when each `A i` is
measurable. -/
theorem measurableSet_of_mem_indexedFinpartition {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {hdisj : Pairwise (Disjoint on A)}
    {huniv : (⋃ i : ι, A i) = Set.univ} {E : Set Ω}
    (hE : E ∈ (indexedFinpartition A hdisj huniv).parts) : MeasurableSet E := by
  obtain ⟨-, i, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hE; exact hA i

/-- If `A i ⊆ U i` for all `i`, then `indexedFinpartition A hdisj huniv` refines `Set.range U`. -/
theorem isCoverRefinement_indexedFinpartition {Ω ι : Type*} [Fintype ι] {A U : ι → Set Ω}
    (hsub : ∀ i, A i ⊆ U i) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i : ι, A i) = Set.univ) :
    IsCoverRefinement ((indexedFinpartition A hdisj huniv).parts : Set (Set Ω))
      (Set.range U) := fun _ hE ↦ by
  obtain ⟨-, i, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hE
  exact ⟨U i, Set.mem_range_self i, hsub i⟩

private lemma sum_parts_indexedFinpartition {Ω ι : Type*} [Fintype ι] {A : ι → Set Ω}
    {hdisj : Pairwise (Disjoint on A)} {huniv : (⋃ i : ι, A i) = Set.univ}
    (g : Set Ω → ℝ) (hg : g ∅ = 0) :
    ∑ E ∈ (indexedFinpartition A hdisj huniv).parts, g E = ∑ i : ι, g (A i) := by
  classical
  have heq : (indexedFinpartition A hdisj huniv).parts =
      (Finset.univ.filter fun i ↦ A i ≠ ∅).image A := by
    ext E; simp only [mem_parts_indexedFinpartition_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hE, i, h⟩ ↦ ⟨i, h ▸ hE, h⟩, fun ⟨i, hne, h⟩ ↦ ⟨h ▸ hne, i, h⟩⟩
  have hinj : Set.InjOn A ↑(Finset.univ.filter fun i ↦ A i ≠ ∅) := fun i h₁ j h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (A i) (A j) := hdisj hne; rw [h12] at hd
    exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, Finset.sum_image hinj]; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ A i ≠ ∅),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬A i ≠ ∅) fun i hi ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hi).2, hg], add_zero]

private def disjointifyIndexed {Ω : Type*} {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) : Set Ω :=
  f r \ ⋃ (s : Fin m) (_ : s < r), f s

private lemma disjointifyIndexed_subset {Ω : Type*} {m : ℕ} (f : Fin m → Set Ω) (r : Fin m) :
    disjointifyIndexed f r ⊆ f r := Set.sdiff_subset

private lemma disjointifyIndexed_pairwiseDisjoint {Ω : Type*} {m : ℕ} (f : Fin m → Set Ω) :
    Pairwise (Disjoint on disjointifyIndexed f) := fun r₁ r₂ hne ↦ by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)

private lemma iUnion_disjointifyIndexed {Ω : Type*} {m : ℕ} (f : Fin m → Set Ω) :
    (⋃ r : Fin m, disjointifyIndexed f r) = ⋃ r : Fin m, f r := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_mono (disjointifyIndexed_subset f)) fun x hx ↦ ?_
  have hex : ∃ n : ℕ, ∃ hn : n < m, x ∈ f ⟨n, hn⟩ :=
    let ⟨r, hr⟩ := Set.mem_iUnion.mp hx; ⟨r.val, r.isLt, hr⟩
  refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  exact fun s hs hxs ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨s.isLt, hxs⟩) hs

private lemma measurableSet_disjointifyIndexed {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Fin m → Set Ω} (hf : ∀ r, MeasurableSet (f r)) (r : Fin m) :
    MeasurableSet (disjointifyIndexed f r) :=
  (hf r).diff (MeasurableSet.biUnion (Set.to_countable _) fun s _ ↦ hf s)

/-- **Indexed refinement coarsening**: every finite measurable partition `α` of `Set.univ`
refining `Set.range U` coarsens to an `m`-indexed measurable partition `A : Fin m → Set Ω` with
`A r ⊆ U r` (`α ≤ indexedFinpartition A hdisj huniv`). -/
theorem exists_indexed_coarsening_finpartition {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (U : Fin m → Set Ω) {α : Finpartition (Set.univ : Set Ω)}
    (hα : ∀ C ∈ α.parts, MeasurableSet C)
    (href : IsCoverRefinement (α.parts : Set (Set Ω)) (Set.range U)) :
    ∃ (A : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ r, A r) = Set.univ),
      (∀ r, MeasurableSet (A r)) ∧ (∀ r, A r ⊆ U r) ∧
        α ≤ indexedFinpartition A hdisj huniv := by
  classical
  choose idx hidx using fun C : α.parts ↦
    let ⟨_, ⟨r, hr⟩, hsub⟩ := href C.val C.property; (⟨r, hr ▸ hsub⟩ : ∃ r : Fin m, C.val ⊆ U r)
  let A : Fin m → Set Ω := fun r ↦ ⋃ C ∈ Finset.univ.filter (fun C : α.parts ↦ idx C = r), C.val
  have hdisj : Pairwise (Disjoint on A) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨C₁, hC₁, hxC₁⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨C₂, hC₂, hxC₂⟩ := Set.mem_iUnion₂.mp hx₂
      exact Set.disjoint_left.mp (α.disjoint C₁.property C₂.property fun heq ↦ hne <|
        (Finset.mem_filter.mp hC₁).2.symm.trans
          ((congrArg idx (Subtype.ext heq)).trans (Finset.mem_filter.mp hC₂).2)) hxC₁ hxC₂
  have huniv : (⋃ r : Fin m, A r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hsup : (⋃ C ∈ α.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using α.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨idx ⟨C, hC⟩, Set.mem_iUnion₂.mpr
      ⟨⟨C, hC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hxC⟩⟩
  refine ⟨A, hdisj, huniv, fun r ↦ Finset.measurableSet_biUnion _ fun C _ ↦ hα C.val C.property,
    fun r ↦ Set.iUnion₂_subset fun C hC ↦ (Finset.mem_filter.mp hC).2 ▸ hidx C, fun C hC ↦ ?_⟩
  have hsub : C ⊆ A (idx ⟨C, hC⟩) := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨⟨C, hC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩
  exact ⟨A (idx ⟨C, hC⟩), mem_parts_indexedFinpartition_iff.mpr
    ⟨Set.ne_empty_iff_nonempty.mpr ((Set.ne_empty_iff_nonempty.mp (α.ne_bot hC)).mono hsub),
      idx ⟨C, hC⟩, rfl⟩, hsub⟩

/-- **Monotone-functional infimum over refining vs. indexed partitions**: if `U : Fin m → Set Ω`
is a measurable cover of `Set.univ` and `G : Finpartition (Set.univ : Set Ω) → ℝ` satisfies
`G Q ≤ G P` whenever `P` is measurable and refines `Q` (`P ≤ Q`), then the infimum of `G α` over
measurable partitions `α` refining `Set.range U` equals the infimum of
`G (indexedFinpartition A hdisj huniv)` over `m`-indexed measurable partitions `A r ⊆ U r`. -/
theorem sInf_monotone_finpartition_refining_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {U : Fin m → Set Ω} (hU_meas : ∀ r, MeasurableSet (U r))
    (hU_cov : IsSetCover Set.univ (Set.range U)) {G : Finpartition (Set.univ : Set Ω) → ℝ}
    (hG : ∀ ⦃P Q : Finpartition (Set.univ : Set Ω)⦄,
      (∀ C ∈ P.parts, MeasurableSet C) → P ≤ Q → G Q ≤ G P) :
    sInf {v : ℝ | ∃ α : Finpartition (Set.univ : Set Ω),
      (∀ C ∈ α.parts, MeasurableSet C) ∧
        IsCoverRefinement (α.parts : Set (Set Ω)) (Set.range U) ∧ v = G α} =
    sInf {v : ℝ | ∃ (A : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on A))
      (huniv : (⋃ r, A r) = Set.univ),
      (∀ r, MeasurableSet (A r)) ∧ (∀ r, A r ⊆ U r) ∧
        v = G (indexedFinpartition A hdisj huniv)} := by
  let A₀ : Fin m → Set Ω := disjointifyIndexed U
  have hA₀_disj : Pairwise (Disjoint on A₀) := disjointifyIndexed_pairwiseDisjoint U
  have hA₀_univ : (⋃ r, A₀ r) = Set.univ := (iUnion_disjointifyIndexed U).trans <|
    Set.eq_univ_of_forall fun x ↦ let ⟨_, ⟨r, hr⟩, hx⟩ := Set.mem_sUnion.mp (hU_cov (mem_univ x))
      Set.mem_iUnion.mpr ⟨r, hr ▸ hx⟩
  have hA₀_meas : ∀ r, MeasurableSet (A₀ r) := measurableSet_disjointifyIndexed hU_meas
  have hA₀_sub : ∀ r, A₀ r ⊆ U r := disjointifyIndexed_subset U
  let P₀ := indexedFinpartition A₀ hA₀_disj hA₀_univ
  have hbdd₁ : BddBelow {v : ℝ | ∃ α : Finpartition (Set.univ : Set Ω),
      (∀ C ∈ α.parts, MeasurableSet C) ∧
        IsCoverRefinement (α.parts : Set (Set Ω)) (Set.range U) ∧ v = G α} :=
    ⟨G ⊤, fun _ ⟨_, hα, _, hEq⟩ ↦ hEq ▸ hG hα le_top⟩
  have hbdd₂ : BddBelow {v : ℝ | ∃ (A : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on A))
      (huniv : (⋃ r, A r) = Set.univ), (∀ r, MeasurableSet (A r)) ∧ (∀ r, A r ⊆ U r) ∧
        v = G (indexedFinpartition A hdisj huniv)} :=
    ⟨G ⊤, fun _ ⟨_, _, _, hm, _, hEq⟩ ↦
      hEq ▸ hG (fun _ ↦ measurableSet_of_mem_indexedFinpartition hm) le_top⟩
  refine le_antisymm
    (le_csInf ⟨G P₀, A₀, hA₀_disj, hA₀_univ, hA₀_meas, hA₀_sub, rfl⟩
      fun _ ⟨A, hd, hu, hm, hs, h⟩ ↦ h ▸ csInf_le hbdd₁ ⟨indexedFinpartition A hd hu,
        fun _ ↦ measurableSet_of_mem_indexedFinpartition hm,
        isCoverRefinement_indexedFinpartition hs hd hu, rfl⟩)
    (le_csInf ⟨G P₀, P₀, fun _ ↦ measurableSet_of_mem_indexedFinpartition hA₀_meas,
      isCoverRefinement_indexedFinpartition hA₀_sub hA₀_disj hA₀_univ, rfl⟩
      fun _ ⟨_, hα, hr, h⟩ ↦ h ▸
        let ⟨A, hd, hu, hm, hs, hle⟩ := exists_indexed_coarsening_finpartition U hα hr
        (csInf_le hbdd₂ ⟨A, hd, hu, hm, hs, rfl⟩).trans (hG hα hle))

end IndexedRefinement

/-! ### Section 2: Symmetric-Difference Helpers & Zero-Dimensional Clopen Infimum -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_measureReal_parts {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {B : Set Ω} (hB : MeasurableSet B) : ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma sum_measureReal_indexed {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    {A : ι → Set Ω} (hA_meas : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i : ι, A i) = Set.univ) {B : Set Ω} (hB : MeasurableSet B) :
    ∑ i : ι, μ.real (A i ∩ B) = μ.real B := by
  rw [← sum_parts_indexedFinpartition (hdisj := hdisj) (huniv := huniv)
    (fun E ↦ μ.real (E ∩ B)) (by simp)]
  exact sum_measureReal_parts (fun _ ↦ measurableSet_of_mem_indexedFinpartition hA_meas) hB

private lemma condPartitionEntropy_eq_double_sum_parts {μ : Measure Ω} [IsFiniteMeasure μ]
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ C ∈ Q.parts, MeasurableSet C) :
    condPartitionEntropy μ P Q =
      ∑ A ∈ P.parts, ∑ C ∈ Q.parts, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) := by
  classical
  have hinf : ∑ D ∈ (P ⊓ Q).parts, Real.negMulLog (μ.real D) =
      ∑ A ∈ P.parts, ∑ C ∈ Q.parts, Real.negMulLog (μ.real (A ∩ C)) := by
    have heq : (P ⊓ Q).parts = ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image
        (fun bc ↦ bc.1 ∩ bc.2) := by
      ext D; simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty,
        Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨hD, bc, hbc, h⟩ ↦ ⟨bc, ⟨hbc, h ▸ hD⟩, h⟩,
        fun ⟨bc, ⟨hbc, hne⟩, h⟩ ↦ ⟨h ▸ hne, bc, hbc, h⟩⟩
    have hinj : Set.InjOn (fun bc : Set Ω × Set Ω ↦ bc.1 ∩ bc.2)
        ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := fun bc₁ h₁ bc₂ h₂ h12 ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; by_contra hne
      have hd : Disjoint (bc₁.1 ∩ bc₁.2) (bc₂.1 ∩ bc₂.2) :=
        if h1 : bc₁.1 = bc₂.1 then
          (Q.disjoint (Finset.mem_product.mp h₁.1).2 (Finset.mem_product.mp h₂.1).2
            fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
        else (P.disjoint (Finset.mem_product.mp h₁.1).1 (Finset.mem_product.mp h₂.1).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      dsimp only at h12; rw [h12] at hd; exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
    rw [heq, Finset.sum_image hinj, ← Finset.sum_product']; symm
    rw [← Finset.sum_filter_add_sum_filter_not (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅),
      Finset.sum_eq_zero (s := (P.parts ×ˢ Q.parts).filter fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅)
        fun bc hbc ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2]; simp, add_zero]
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def, hinf, Finset.sum_comm]
  have hterm (C : Set Ω) (hC : C ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ C)) = Real.negMulLog (μ.real C) +
        ∑ A ∈ P.parts, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) := by
    by_cases hC0 : μ.real C = 0
    · simp [hC0, fun A : Set Ω ↦ le_antisymm
        ((measureReal_mono (s₁ := A ∩ C) Set.inter_subset_right).trans_eq hC0) measureReal_nonneg]
    · have hexp (A : Set Ω) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ C)) =
          (μ.real (A ∩ C) / μ.real C) * Real.negMulLog (μ.real C) +
            μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) := by
        conv_lhs => rw [show μ.real (A ∩ C) = μ.real C * (μ.real (A ∩ C) / μ.real C) from
          (mul_div_cancel₀ _ hC0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_parts hP (hQ C hC), div_self hC0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]

private lemma sum_cond_le_symmDiff_add_sdiff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    {E B : Set Ω} (hE : MeasurableSet E) (hB_mem : B = ∅ ∨ B ∈ Q.parts) :
    ∑ C ∈ Q.parts, μ.real C * Real.negMulLog (μ.real (E ∩ C) / μ.real C) ≤
      μ.real (E ∆ B) + Real.negMulLog (μ.real (E \ B)) := by
  classical
  have hconc {S : Set Ω} (hS : MeasurableSet S) :
      ∑ C ∈ Q.parts, μ.real C * Real.negMulLog (μ.real (S ∩ C) / μ.real C) ≤
        Real.negMulLog (μ.real S) := by
    have hw1 : ∑ C ∈ Q.parts, μ.real C = 1 := by
      simpa [Measure.real] using sum_measureReal_parts (μ := μ) hQ MeasurableSet.univ
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (p := fun C ↦ μ.real (S ∩ C) / μ.real C) (fun _ _ ↦ measureReal_nonneg) hw1
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [smul_eq_mul] at hj
    have hsum_SC : ∑ C ∈ Q.parts, μ.real C * (μ.real (S ∩ C) / μ.real C) = μ.real S := by
      rw [Finset.sum_congr rfl fun C _ ↦ (by
        by_cases hC0 : μ.real C = 0
        · rw [hC0, zero_mul]
          exact (le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hC0)
            measureReal_nonneg).symm
        · exact mul_div_cancel₀ _ hC0 : μ.real C * (μ.real (S ∩ C) / μ.real C) = μ.real (S ∩ C))]
      simpa only [Set.inter_comm] using sum_measureReal_parts (μ := μ) hQ hS
    rwa [hsum_SC] at hj
  rcases hB_mem with rfl | hB
  · simpa using (hconc hE).trans (le_add_of_nonneg_left measureReal_nonneg)
  · have hsplit : ∑ C ∈ Q.parts, μ.real C * Real.negMulLog (μ.real (E ∩ C) / μ.real C) =
        μ.real B * Real.negMulLog (μ.real (E ∩ B) / μ.real B) +
          ∑ C ∈ Q.parts, μ.real C * Real.negMulLog (μ.real ((E \ B) ∩ C) / μ.real C) := by
      rw [← Finset.add_sum_erase _ _ hB, ← Finset.add_sum_erase _ _ hB, Set.sdiff_inter_self,
        measureReal_empty, zero_div, Real.negMulLog_zero, mul_zero, zero_add]
      congr 1; refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hdisj := Q.disjoint (Finset.mem_erase.mp hC).2 hB (Finset.mem_erase.mp hC).1
      rw [show (E \ B) ∩ C = E ∩ C by ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; exact
        ⟨fun ⟨⟨h, _⟩, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨h, Set.disjoint_left.mp hdisj hc⟩, hc⟩⟩]
    have hfirst : μ.real B * Real.negMulLog (μ.real (E ∩ B) / μ.real B) ≤ μ.real (E ∆ B) := by
      by_cases hC0 : μ.real B = 0
      · rw [hC0, zero_mul]; exact measureReal_nonneg
      · have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self
          (div_nonneg (measureReal_nonneg (μ := μ) (s := E ∩ B))
            (measureReal_nonneg (μ := μ) (s := B)))) (measureReal_nonneg (μ := μ) (s := B))
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hC0,
          show μ.real B - μ.real (E ∩ B) = μ.real (B \ E) by
            rw [← measureReal_inter_add_sdiff (μ := μ) (s := B) hE, Set.inter_comm,
              add_sub_cancel_left]] at h1
        exact h1.trans (measureReal_mono fun _ hx ↦ Or.inr hx)
    rw [hsplit]; exact add_le_add hfirst (hconc (hE.diff (hQ B hB)))

private lemma exists_delta_cond_indexed_core {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω') [IsProbabilityMeasure μ]
      {A B : Fin M → Set Ω'}, (∀ r, MeasurableSet (A r)) → (∀ r, MeasurableSet (B r)) →
      ∀ (hA_disj : Pairwise (Disjoint on A)) (hB_disj : Pairwise (Disjoint on B))
        (hA_cov : (⋃ r, A r) = Set.univ) (hB_cov : (⋃ r, B r) = Set.univ),
      ∑ r : Fin M, μ.real (A r ∆ B r) < δ →
        condPartitionEntropy μ (indexedFinpartition A hA_disj hA_cov)
          (indexedFinpartition B hB_disj hB_cov) < ε := by
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by have : (0 : ℝ) < M := Nat.cast_pos.mpr hM; positivity
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε / (2 * (M : ℝ))) (div_pos hε h2M_pos)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, ?_⟩
  intro Ω' _ μ _ A B hA_meas hB_meas hA_disj hB_disj hA_cov hB_cov hsum
  let α := indexedFinpartition A hA_disj hA_cov
  let β := indexedFinpartition B hB_disj hB_cov
  have hα : ∀ C ∈ α.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hA_meas
  have hβ : ∀ C ∈ β.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hB_meas
  rw [condPartitionEntropy_eq_double_sum_parts hα hβ,
    sum_parts_indexedFinpartition (hdisj := hA_disj) (huniv := hA_cov) _ (by simp)]
  have hle : ∑ r : Fin M, ∑ C ∈ β.parts, μ.real C * Real.negMulLog (μ.real (A r ∩ C) / μ.real C) ≤
      ∑ r : Fin M, μ.real (A r ∆ B r) + ∑ r : Fin M, Real.negMulLog (μ.real (A r \ B r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ sum_cond_le_symmDiff_add_sdiff hβ (hA_meas r) ?_
    rcases eq_or_ne (B r) ∅ with h0 | hne
    · exact Or.inl h0
    · exact Or.inr (mem_parts_indexedFinpartition_iff.mpr ⟨hne, r, rfl⟩)
  have hnml (r : Fin M) : Real.negMulLog (μ.real (A r \ B r)) < ε / (2 * (M : ℝ)) := by
    have hlt_sum : μ.real (A r \ B r) < min (ε / 2) δ₁ :=
      ((measureReal_mono fun _ hx ↦ Or.inl hx).trans
        (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ r))).trans_lt hsum
    have hd := hcont (x := μ.real (A r \ B r)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact hlt_sum.trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  have hsum_nml : ∑ r : Fin M, Real.negMulLog (μ.real (A r \ B r)) < ε / 2 := by
    refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      fun r _ ↦ hnml r).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  exact hle.trans_lt ((add_lt_add (hsum.trans_le (min_le_left _ _)) hsum_nml).trans_eq
    (add_halves ε))

private lemma dynamicalPartitionEntropy_anti_of_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ C ∈ P.parts, MeasurableSet C) (hPQ : P ≤ Q) :
    dynamicalPartitionEntropy T μ Q ≤ dynamicalPartitionEntropy T μ P := by
  have hdyn_le (n : ℕ) : P.dynamicalRefinement T n ≤ Q.dynamicalRefinement T n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
      exact inf_le_inf hPQ (Finpartition.preimage_mono ih T)
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  have hbdd : BddBelow ((fun n : ℕ ↦
      partitionEntropy μ (Q.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, hn, hEq⟩ ↦ hEq ▸
    (csInf_le hbdd ⟨n, hn, rfl⟩).trans (div_le_div_of_nonneg_right
      (partitionEntropy_anti (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT n)
        (hdyn_le n)) (Nat.cast_nonneg n))

end Helpers

section ZeroDimClopen

private lemma one_le_of_iUnion_eq_univ_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {U : Fin m → Set Ω} (hU : (⋃ r, U r) = Set.univ) :
    1 ≤ m := by
  have huniv : (Set.univ : Set Ω).Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, measure_empty]))
  obtain ⟨x₀, -⟩ := huniv; obtain ⟨r₀, -⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ x₀)
  exact Nat.one_le_of_lt r₀.isLt

/-- **Clopen partition approximation on compact zero-dimensional spaces**: on a compact Hausdorff
totally disconnected Borel space `Ω` with a probability measure `μ` satisfying
`[μ.InnerRegularCompactLTTop]`, any `m`-indexed measurable partition `A r ⊆ U r` refining an open
cover `U` of `Set.univ` can be approximated within `δ > 0` in symmetric-difference sum by an
`m`-indexed clopen partition `C r ⊆ U r`. -/
theorem exists_clopen_indexed_partition_symmDiff_lt {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [TotallyDisconnectedSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] {m : ℕ}
    {U : Fin m → Set Ω} (hU_open : ∀ r, IsOpen (U r)) (hU_cov : (⋃ r, U r) = Set.univ)
    {A : Fin m → Set Ω} (hA_meas : ∀ r, MeasurableSet (A r))
    (hA_disj : Pairwise (Disjoint on A)) (hA_cov : (⋃ r, A r) = Set.univ)
    (hA_sub : ∀ r, A r ⊆ U r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Fin m → Set Ω, (∀ r, IsClopen (C r)) ∧ Pairwise (Disjoint on C) ∧
      (⋃ r, C r) = Set.univ ∧ (∀ r, C r ⊆ U r) ∧
      ∑ r : Fin m, μ.real (A r ∆ C r) < δ := by
  classical
  have hm_pos : 1 ≤ m := one_le_of_iUnion_eq_univ_prob μ hU_cov
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos; positivity
  have hε_ne : ENNReal.ofReal (δ / (2 * (m : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hδ h2m_pos)).ne'
  choose Z hZ_sub _ hZ_cl hZ_lt using fun r : Fin m ↦
    (hA_meas r).exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ (A r)) hε_ne
  have hZ_disj : (Set.univ : Set (Fin m)).PairwiseDisjoint Z := fun r₁ _ r₂ _ hne ↦
    (hA_disj hne).mono (hZ_sub r₁) (hZ_sub r₂)
  choose rx hrx using fun x : Ω ↦ Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
  choose Vx hVx_cl hVx_mem hVx_sub using fun x : Ω ↦
    exists_isClopen_mem_of_isOpen (hU_open (rx x)) (hrx x)
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover Vx (fun x ↦ (hVx_cl x).isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hVx_mem x⟩
  let W : Fin m → Set Ω := fun r ↦ ⋃ x ∈ F.filter (fun x ↦ rx x = r), Vx x
  have hW_cl (r : Fin m) : IsClopen (W r) :=
    (F.filter _).finite_toSet.isClopen_biUnion fun x _ ↦ hVx_cl x
  have hW_sub (r : Fin m) : W r ⊆ U r :=
    Set.iUnion₂_subset fun x hx ↦ (Finset.mem_filter.mp hx).2 ▸ hVx_sub x
  have hW_cov : (⋃ r : Fin m, W r) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨x, hxF, hyV⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y))
    exact Set.mem_iUnion.mpr ⟨rx x, Set.mem_iUnion₂.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxF, rfl⟩, hyV⟩⟩
  choose V' hV'_cl hZV' hV'U using fun r : Fin m ↦
    exists_clopen_of_closed_subset_open (hZ_cl r) (hU_open r) ((hZ_sub r).trans (hA_sub r))
  obtain ⟨C, hC_cl, hZC, hCD, hDC, hC_disj'⟩ := exists_clopen_partition_of_clopen_cover hZ_cl
    (fun r ↦ (hW_cl r).union (hV'_cl r)) (fun r ↦ (hZV' r).trans Set.subset_union_right) hZ_disj
  have hC_disj : Pairwise (Disjoint on C) := fun r₁ r₂ hne ↦ hC_disj' trivial trivial hne
  have hC_cov : (⋃ r : Fin m, C r) = Set.univ := Set.Subset.antisymm (Set.subset_univ _) <|
    hW_cov.symm.subset.trans ((Set.iUnion_mono fun _ ↦ Set.subset_union_left).trans hDC)
  have hC_meas (r : Fin m) : MeasurableSet (C r) := (hC_cl r).isOpen.measurableSet
  have hsumA : ∑ r : Fin m, μ.real (A r) = 1 := by
    simpa [Measure.real] using sum_measureReal_indexed (μ := μ) hA_meas hA_disj hA_cov .univ
  have hsumC : ∑ r : Fin m, μ.real (C r) = 1 := by
    simpa [Measure.real] using sum_measureReal_indexed (μ := μ) hC_meas hC_disj hC_cov .univ
  have hterm_le (r : Fin m) :
      μ.real (A r ∆ C r) ≤ (μ.real (A r) - μ.real (Z r)) + (μ.real (C r) - μ.real (Z r)) := by
    have hunion_sd : A r ∆ C r = (A r \ C r) ∪ (C r \ A r) := rfl
    rw [hunion_sd, measureReal_union disjoint_sdiff_sdiff ((hC_meas r).diff (hA_meas r))]
    have h1 : μ.real (A r \ C r) ≤ μ.real (A r \ Z r) :=
      measureReal_mono fun _ hx ↦ ⟨hx.1, fun hz ↦ hx.2 (hZC r hz)⟩
    have h2 : μ.real (C r \ A r) ≤ μ.real (C r \ Z r) :=
      measureReal_mono fun _ hx ↦ ⟨hx.1, fun hz ↦ hx.2 (hZ_sub r hz)⟩
    rw [measureReal_sdiff (hZ_sub r) (hZ_cl r).measurableSet] at h1
    rw [measureReal_sdiff (hZC r) (hZ_cl r).measurableSet] at h2
    linarith
  have hdiff_lt (r : Fin m) : μ.real (A r) - μ.real (Z r) < δ / (2 * (m : ℝ)) := by
    rw [← measureReal_sdiff (hZ_sub r) (hZ_cl r).measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal (hZ_lt r)
  refine ⟨C, hC_cl, hC_disj, hC_cov, fun r ↦ (hCD r).trans (Set.union_subset (hW_sub r) (hV'U r)),
    ?_⟩
  have hsum_le : ∑ r : Fin m, μ.real (A r ∆ C r) ≤
      2 * ∑ r : Fin m, (μ.real (A r) - μ.real (Z r)) := by
    refine (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumA, hsumC]
    linarith
  have hsum_lt : ∑ r : Fin m, (μ.real (A r) - μ.real (Z r)) < δ / 2 := by
    refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      fun r _ ↦ hdiff_lt r).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  linarith

/-- **Clopen-partition infimum formula for open-cover measure entropy**: on a compact Hausdorff
totally disconnected Borel space `Ω` with a probability measure `μ` satisfying
`[μ.InnerRegularCompactLTTop]` and a `μ`-preserving transformation `T`, the open-cover measure
entropy of an indexed open cover `U : Fin m → Set Ω` equals the infimum of `h_μ(T, π(C))` over
`m`-indexed clopen partitions `C r ⊆ U r`. -/
theorem openCoverMeasureEntropy_eq_iInf_clopen {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] [TotallyDisconnectedSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {m : ℕ} {U : Fin m → Set Ω} (hU_open : ∀ r, IsOpen (U r))
    (hU_cov : (⋃ r, U r) = Set.univ) :
    openCoverMeasureEntropy T μ (Set.range U) =
      sInf {v : ℝ | ∃ (C : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on C))
        (huniv : (⋃ r, C r) = Set.univ),
        (∀ r, IsClopen (C r)) ∧ (∀ r, C r ⊆ U r) ∧
          v = dynamicalPartitionEntropy T μ (indexedFinpartition C hdisj huniv)} := by
  have hU_meas (r : Fin m) : MeasurableSet (U r) := (hU_open r).measurableSet
  have hU_scov : IsSetCover Set.univ (Set.range U) := fun x _ ↦
    let ⟨r, hr⟩ := Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
    Set.mem_sUnion.mpr ⟨U r, Set.mem_range_self r, hr⟩
  rw [openCoverMeasureEntropy_def,
    sInf_monotone_finpartition_refining_eq hU_meas hU_scov
      (fun _ _ hP hPQ ↦ dynamicalPartitionEntropy_anti_of_le hT.measurable hP hPQ)]
  let A₀ : Fin m → Set Ω := disjointifyIndexed U
  have hA₀_univ : (⋃ r, A₀ r) = Set.univ := (iUnion_disjointifyIndexed U).trans hU_cov
  obtain ⟨C₀, hC₀_cl, hC₀_disj, hC₀_cov, hC₀_sub, -⟩ :=
    exists_clopen_indexed_partition_symmDiff_lt (μ := μ) hU_open hU_cov
      (measurableSet_disjointifyIndexed hU_meas) (disjointifyIndexed_pairwiseDisjoint U)
      hA₀_univ (disjointifyIndexed_subset U) one_pos
  have hbdd_meas : BddBelow {v : ℝ | ∃ (A : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on A))
      (huniv : (⋃ r, A r) = Set.univ), (∀ r, MeasurableSet (A r)) ∧ (∀ r, A r ⊆ U r) ∧
        v = dynamicalPartitionEntropy T μ (indexedFinpartition A hdisj huniv)} :=
    ⟨0, fun _ ⟨_, _, _, _, _, hEq⟩ ↦ hEq ▸ dynamicalPartitionEntropy_nonneg T _⟩
  have hbdd_cl : BddBelow {v : ℝ | ∃ (C : Fin m → Set Ω) (hdisj : Pairwise (Disjoint on C))
      (huniv : (⋃ r, C r) = Set.univ), (∀ r, IsClopen (C r)) ∧ (∀ r, C r ⊆ U r) ∧
        v = dynamicalPartitionEntropy T μ (indexedFinpartition C hdisj huniv)} :=
    ⟨0, fun _ ⟨_, _, _, _, _, hEq⟩ ↦ hEq ▸ dynamicalPartitionEntropy_nonneg T _⟩
  refine le_antisymm
    (le_csInf ⟨_, C₀, hC₀_disj, hC₀_cov, hC₀_cl, hC₀_sub, rfl⟩ fun _ ⟨C, hd, hu, hcl, hs, h⟩ ↦
      h ▸ csInf_le hbdd_meas ⟨C, hd, hu, fun r ↦ (hcl r).isOpen.measurableSet, hs, rfl⟩) ?_
  refine le_csInf ⟨_, A₀, disjointifyIndexed_pairwiseDisjoint U, hA₀_univ,
    measurableSet_disjointifyIndexed hU_meas, disjointifyIndexed_subset U, rfl⟩ ?_
  rintro _ ⟨A, hd, hu, hm, hsub, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hcond_lt⟩ := exists_delta_cond_indexed_core
    (one_le_of_iUnion_eq_univ_prob μ hU_cov) hε
  obtain ⟨C, hC_cl, hC_disj, hC_cov, hC_sub, hCA_lt⟩ :=
    exists_clopen_indexed_partition_symmDiff_lt (μ := μ) hU_open hU_cov hm hd hu hsub hδ
  have hcond := hcond_lt μ (fun r ↦ (hC_cl r).isOpen.measurableSet) hm hC_disj hd hC_cov hu
    (by simpa only [symmDiff_comm] using hCA_lt)
  have hrokh := hT.dynamicalPartitionEntropy_le_add (P := indexedFinpartition A hd hu)
    (Q := indexedFinpartition C hC_disj hC_cov)
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hm)
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition fun r ↦ (hC_cl r).isOpen.measurableSet)
  exact (csInf_le hbdd_cl ⟨C, hC_disj, hC_cov, hC_cl, hC_sub, rfl⟩).trans (by linarith)

end ZeroDimClopen

/-! ### Section 3: Romagnoli Factor Invariance and Invertible Coincidence -/

section FactorAndInvertible

private lemma exists_rnDeriv_cover_weights {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → Y} (hπ : MeasurePreserving π μ ν) {𝒱 : Set (Set Y)}
    (h𝒱_meas : ∀ V ∈ 𝒱, MeasurableSet V) {d : ℕ} (eξ : Fin d → Set X)
    (hξ_meas : ∀ r, MeasurableSet (eξ r)) (hξ_disj : Pairwise (Disjoint on eξ))
    (hξ_univ : (⋃ r, eξ r) = Set.univ) {V : Fin d → Set Y} (hV_mem : ∀ r, V r ∈ 𝒱)
    (hV_sub : ∀ r, eξ r ⊆ π ⁻¹' V r) :
    ∃ g₀ : Fin d → Y → ℝ, (∀ r, Measurable (g₀ r)) ∧ (∀ r y, 0 ≤ g₀ r y) ∧
      (∀ r y, y ∉ V r → g₀ r y = 0) ∧ (∀ r, ∫⁻ y, ENNReal.ofReal (g₀ r y) ∂ν = μ (eξ r)) ∧
      ((fun y ↦ ∑ r : Fin d, g₀ r y) =ᵐ[ν] fun _ ↦ (1 : ℝ)) := by
  let νr (r : Fin d) : Measure Y := (μ.restrict (eξ r)).map π
  have hνr_apply (r : Fin d) {B : Set Y} (hB : MeasurableSet B) :
      νr r B = μ (π ⁻¹' B ∩ eξ r) := by
    rw [Measure.map_apply hπ.measurable hB, Measure.restrict_apply (hπ.measurable hB)]
  have hνr_le (r : Fin d) : νr r ≤ ν := Measure.le_iff.mpr fun B hB ↦ by
    rw [hνr_apply r hB, ← hπ.measure_preimage hB.nullMeasurableSet]
    exact measure_mono Set.inter_subset_left
  have hνr_fin (r : Fin d) : IsFiniteMeasure (νr r) :=
    ⟨(hνr_le r Set.univ).trans_lt (measure_lt_top ν Set.univ)⟩
  have hνr_ac (r : Fin d) : νr r ≪ ν := (hνr_le r).absolutelyContinuous
  let g₀ (r : Fin d) (y : Y) : ℝ := (V r).indicator (fun y ↦ ((νr r).rnDeriv ν y).toReal) y
  have hg₀_meas (r : Fin d) : Measurable (g₀ r) :=
    (Measure.measurable_rnDeriv (νr r) ν).ennreal_toReal.indicator (h𝒱_meas _ (hV_mem r))
  have hg₀_nn (r : Fin d) (y : Y) : 0 ≤ g₀ r y :=
    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y
  have hg₀_ae (r : Fin d) : (fun y ↦ ENNReal.ofReal (g₀ r y)) =ᵐ[ν] (νr r).rnDeriv ν := by
    have hnull_compl : ∫⁻ y in (V r)ᶜ, (νr r).rnDeriv ν y ∂ν = 0 := by
      rw [Measure.setLIntegral_rnDeriv (hνr_ac r), hνr_apply r (h𝒱_meas _ (hV_mem r)).compl,
        show π ⁻¹' (V r)ᶜ ∩ eξ r = ∅ from Set.eq_empty_iff_forall_notMem.mpr
          fun _ ⟨hx1, hx2⟩ ↦ hx1 (hV_sub r hx2), measure_empty]
    have hae_compl : ∀ᵐ y ∂ν, y ∈ (V r)ᶜ → (νr r).rnDeriv ν y = 0 :=
      (ae_restrict_iff' (h𝒱_meas _ (hV_mem r)).compl).mp
        ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hnull_compl)
    filter_upwards [Measure.rnDeriv_le_one_of_le (hνr_le r), hae_compl] with y hle1 h0
    by_cases hy : y ∈ V r
    · simp only [g₀, Set.indicator_of_mem hy]
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
    · simp only [g₀, Set.indicator_of_notMem hy, ENNReal.ofReal_zero, h0 hy]
  refine ⟨g₀, hg₀_meas, hg₀_nn, fun r _ hy ↦ Set.indicator_of_notMem hy _, fun r ↦ by
    rw [lintegral_congr_ae (hg₀_ae r), Measure.lintegral_rnDeriv (hνr_ac r),
      hνr_apply r .univ, Set.preimage_univ, Set.univ_inter], ?_⟩
  have hsum_rn : (fun y ↦ ∑ r : Fin d, (νr r).rnDeriv ν y) =ᵐ[ν] fun _ ↦ (1 : ℝ≥0∞) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Finset.measurable_sum Finset.univ fun _ _ ↦ Measure.measurable_rnDeriv _ _)
      measurable_const fun B hB _ ↦ ?_
    rw [lintegral_finsetSum Finset.univ fun _ _ ↦ Measure.measurable_rnDeriv _ _,
      setLIntegral_const, one_mul]
    simp_rw [Measure.setLIntegral_rnDeriv (hνr_ac _), hνr_apply _ hB]
    have hpart : (⋃ r ∈ (Finset.univ : Finset (Fin d)), π ⁻¹' B ∩ eξ r) = π ⁻¹' B := by
      ext x; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
        let ⟨r, hr⟩ := Set.mem_iUnion.mp (hξ_univ.symm ▸ Set.mem_univ x); ⟨r, hx, hr⟩⟩
    rw [← measure_biUnion_finset (fun r₁ _ r₂ _ hne ↦ (hξ_disj hne).mono Set.inter_subset_right
      Set.inter_subset_right) fun r _ ↦ (hπ.measurable hB).inter (hξ_meas r),
      hpart, hπ.measure_preimage hB.nullMeasurableSet]
  filter_upwards [ae_all_iff.mpr hg₀_ae, hsum_rn] with y hy h1
  have hof : ENNReal.ofReal (∑ r : Fin d, g₀ r y) = 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hg₀_nn r y]; simpa only [hy] using h1
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun r _ ↦ hg₀_nn r y)] using
    congrArg ENNReal.toReal hof

private lemma openCoverStaticEntropy_le_of_cover_weights {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure ν] {𝒱 : Set (Set Y)} (h𝒱_fin : 𝒱.Finite)
    (h𝒱_meas : ∀ V ∈ 𝒱, MeasurableSet V) (h𝒱_cov : IsSetCover Set.univ 𝒱) {d : ℕ}
    (eξ : Fin d → Set X) {V : Fin d → Set Y} (hV_mem : ∀ r, V r ∈ 𝒱) {g₀ : Fin d → Y → ℝ}
    (hg₀_meas : ∀ r, Measurable (g₀ r)) (hg₀_nn : ∀ r y, 0 ≤ g₀ r y)
    (hg₀_out : ∀ r y, y ∉ V r → g₀ r y = 0)
    (hg₀_lint : ∀ r, ∫⁻ y, ENNReal.ofReal (g₀ r y) ∂ν = μ (eξ r))
    (hsum_ae : (fun y ↦ ∑ r : Fin d, g₀ r y) =ᵐ[ν] fun _ ↦ (1 : ℝ)) :
    openCoverStaticEntropy ν 𝒱 ≤ ∑ r : Fin d, Real.negMulLog (μ.real (eξ r)) := by
  classical
  let Ggood : Set Y := {y : Y | ∑ r : Fin d, g₀ r y = 1}
  have hG_meas : MeasurableSet Ggood :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun r _ ↦ hg₀_meas r) measurable_const
  have hGc_null : ν Ggoodᶜ = 0 := mem_ae_iff.mp hsum_ae
  let s𝒱 := h𝒱_fin.toFinset
  let m := s𝒱.card
  let e𝒱 : Fin m ≃ s𝒱 := (Fintype.equivFinOfCardEq (Fintype.card_coe s𝒱)).symm
  let D : Fin m → Set Y := disjointifyIndexed fun j ↦ (e𝒱 j).val
  have hD_meas (j : Fin m) : MeasurableSet (D j) :=
    measurableSet_disjointifyIndexed (fun s ↦ h𝒱_meas _ (h𝒱_fin.mem_toFinset.mp (e𝒱 s).property)) j
  have hD_cov : (⋃ j : Fin m, D j) = Set.univ := (iUnion_disjointifyIndexed _).trans <|
    Set.eq_univ_of_forall fun y ↦
      let ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp (h𝒱_cov (Set.mem_univ y))
      Set.mem_iUnion.mpr ⟨e𝒱.symm ⟨U, h𝒱_fin.mem_toFinset.mpr hU⟩, by simpa using hyU⟩
  let cum (k : ℕ) (y : Y) : ℝ := ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k), g₀ r y
  have hcum_meas (k : ℕ) : Measurable (cum k) := Finset.measurable_sum _ fun r _ ↦ hg₀_meas r
  have hcum_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (y : Y) : cum k₁ y ≤ cum k₂ y :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hk⟩) fun r _ _ ↦ hg₀_nn r y
  have hcum_top (y : Y) : cum d y = ∑ r : Fin d, g₀ r y := by
    have hall : Finset.univ.filter (fun r : Fin d ↦ r.val < d) = Finset.univ := by ext r; simp
    dsimp only [cum]; rw [hall]
  have hcum_succ (r : Fin d) (y : Y) : cum (r.val + 1) y - cum r.val y = g₀ r y := by
    have hf : Finset.univ.filter (fun s : Fin d ↦ s.val < r.val + 1) =
        insert r (Finset.univ.filter (fun s : Fin d ↦ s.val < r.val)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    dsimp only [cum]; rw [hf, Finset.sum_insert (by simp)]; ring
  let F (t : ℝ) : Fin d ⊕ Fin m → Set Y := Sum.elim
    (fun r ↦ {y : Y | y ∈ Ggood ∧ cum r.val y ≤ t ∧ t < cum (r.val + 1) y}) (fun j ↦ Ggoodᶜ ∩ D j)
  have hF_meas (t : ℝ) (z : Fin d ⊕ Fin m) : MeasurableSet (F t z) :=
    Sum.casesOn z (fun r ↦ hG_meas.inter <|
      (measurableSet_le (hcum_meas r.val) measurable_const).inter
        (measurableSet_lt measurable_const (hcum_meas (r.val + 1))))
      fun j ↦ hG_meas.compl.inter (hD_meas j)
  have hF_disj (t : ℝ) : Pairwise (Disjoint on F t) := by
    rintro (r₁ | j₁) (r₂ | j₂) hne
    · rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Sum.inl h)) with hlt | hgt
      · exact Set.disjoint_left.mpr fun y ⟨_, _, h1⟩ ⟨_, h2, _⟩ ↦
          by linarith [hcum_mono (Nat.succ_le_of_lt hlt) y]
      · exact Set.disjoint_left.mpr fun y ⟨_, h1, _⟩ ⟨_, _, h2⟩ ↦
          by linarith [hcum_mono (Nat.succ_le_of_lt hgt) y]
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1 hx₁.1
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.1 hx₂.1
    · exact (disjointifyIndexed_pairwiseDisjoint _ fun h ↦ hne (congrArg Sum.inr h)).mono
        Set.inter_subset_right Set.inter_subset_right
  have hF_univ {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      (⋃ z : Fin d ⊕ Fin m, F t z) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    by_cases hyG : y ∈ Ggood
    · have hexk : ∃ k : ℕ, k ≤ d ∧ t < cum k y := ⟨d, le_rfl, (hcum_top y).trans hyG ▸ ht.2⟩
      let k₀ := Nat.find hexk; have hk₀_spec := Nat.find_spec hexk
      have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by
        have hc0 : cum 0 y = 0 := by simp [cum]
        have hk0_lt : t < cum k₀ y := hk₀_spec.2
        rw [h0, hc0] at hk0_lt; linarith [ht.1]
      let r₀ : Fin d := ⟨k₀ - 1, by omega⟩
      have hle_t : cum r₀.val y ≤ t := by
        by_contra hgt; push Not at hgt
        exact Nat.find_min hexk (by omega : k₀ - 1 < k₀) ⟨by omega, hgt⟩
      exact Set.mem_iUnion.mpr ⟨Sum.inl r₀, hyG, hle_t, by
        simpa [r₀, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk₀_ne0)] using hk₀_spec.2⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hD_cov.symm ▸ Set.mem_univ y)
      exact Set.mem_iUnion.mpr ⟨Sum.inr j, hyG, hj⟩
  have hF_ref {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      IsCoverRefinement ((indexedFinpartition (F t) (hF_disj t) (hF_univ ht)).parts : Set (Set Y))
        𝒱 := fun _ hE ↦ by
    obtain ⟨-, z, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hE
    cases z with
    | inl r =>
      refine ⟨V r, hV_mem r, fun y ⟨_, h1, h2⟩ ↦ ?_⟩
      by_contra hyV; have hpos : 0 < g₀ r y := by linarith [hcum_succ r y]
      rw [hg₀_out r y hyV] at hpos; exact lt_irrefl 0 hpos
    | inr j => exact ⟨(e𝒱 j).val, h𝒱_fin.mem_toFinset.mp (e𝒱 j).property,
        Set.inter_subset_right.trans (disjointifyIndexed_subset _ j)⟩
  let lam : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hlam_prob : IsProbabilityMeasure lam := ⟨by simp [lam, Real.volume_Ico]⟩
  let Mset (r : Fin d) : Set (ℝ × Y) :=
    {p : ℝ × Y | p.2 ∈ Ggood ∧ cum r.val p.2 ≤ p.1 ∧ p.1 < cum (r.val + 1) p.2}
  have hM_meas (r : Fin d) : MeasurableSet (Mset r) :=
    (hG_meas.preimage measurable_snd).inter
      ((measurableSet_le ((hcum_meas r.val).comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst ((hcum_meas (r.val + 1)).comp measurable_snd)))
  let fr (r : Fin d) (t : ℝ) : ℝ := ν.real (Prod.mk t ⁻¹' Mset r)
  have hfr_meas (r : Fin d) : Measurable (fr r) :=
    (measurable_measure_prodMk_left (hM_meas r)).ennreal_toReal
  have hfr_int (r : Fin d) : Integrable (fr r) lam :=
    Integrable.of_bound (hfr_meas r).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hfr_integral (r : Fin d) : ∫ t, fr r t ∂lam = μ.real (eξ r) := by
    have hlint : ∫⁻ t, ν (Prod.mk t ⁻¹' Mset r) ∂lam = μ (eξ r) := by
      rw [← Measure.prod_apply (hM_meas r), Measure.prod_apply_symm (hM_meas r)]
      have hsec : (fun y : Y ↦ lam ((fun t : ℝ ↦ (t, y)) ⁻¹' Mset r)) =ᵐ[ν]
          fun y : Y ↦ ENNReal.ofReal (g₀ r y) := by
        filter_upwards [mem_ae_iff.mpr hGc_null] with y hyG
        have hpre : (fun t : ℝ ↦ (t, y)) ⁻¹' Mset r =
            Set.Ico (cum r.val y) (cum (r.val + 1) y) := by
          ext t; simp [Mset, hyG]
        have hsub_Ico : Set.Ico (cum r.val y) (cum (r.val + 1) y) ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦
          ⟨(by simpa [cum] using hcum_mono (Nat.zero_le r.val) y : (0 : ℝ) ≤
              cum r.val y).trans ht.1,
            lt_of_lt_of_le ht.2 ((hcum_mono r.isLt y).trans_eq ((hcum_top y).trans hyG))⟩
        rw [hpre, Measure.restrict_apply measurableSet_Ico,
          Set.inter_eq_self_of_subset_left hsub_Ico, Real.volume_Ico, hcum_succ r y]
      rw [lintegral_congr_ae hsec, hg₀_lint r]
    dsimp only [fr, Measure.real]
    rw [integral_toReal (measurable_measure_prodMk_left (hM_meas r)).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top ν _), hlint]
  have hnml_int (r : Fin d) : Integrable (fun t ↦ Real.negMulLog (fr r t)) lam :=
    Integrable.of_bound
      (Real.continuous_negMulLog.measurable.comp (hfr_meas r)).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by
        have h0 : 0 ≤ fr r t := measureReal_nonneg
        have h1 : fr r t ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
        exact (Real.negMulLog_le_one_sub_self h0).trans (by linarith))
  have hjensen (r : Fin d) :
      ∫ t, Real.negMulLog (fr r t) ∂lam ≤ Real.negMulLog (μ.real (eξ r)) := by
    have hj := Real.concaveOn_negMulLog.le_map_integral
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (Eventually.of_forall fun t ↦ (measureReal_nonneg : fr r t ∈ Set.Ici (0 : ℝ)))
      (hfr_int r) (hnml_int r)
    rwa [hfr_integral r] at hj
  have hpt_le : ∀ᵐ t ∂lam, openCoverStaticEntropy ν 𝒱 ≤ ∑ r : Fin d, Real.negMulLog (fr r t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hst := openCoverStaticEntropy_le_partitionEntropy ν
      (fun _ ↦ measurableSet_of_mem_indexedFinpartition (hF_meas t)) (hF_ref ht)
    rw [partitionEntropy_def,
      sum_parts_indexedFinpartition (hdisj := hF_disj t) (huniv := hF_univ ht) _ (by simp),
      Fintype.sum_sum_type] at hst
    have hinr0 : ∑ j : Fin m, Real.negMulLog (ν.real (F t (Sum.inr j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have h0 : ν.real (Ggoodᶜ ∩ D j) = 0 := by
          rw [Measure.real, measure_mono_null Set.inter_subset_left hGc_null, ENNReal.toReal_zero]
        dsimp only [F, Sum.elim_inr]; rw [h0, Real.negMulLog_zero]
    rwa [hinr0, add_zero] at hst
  calc openCoverStaticEntropy ν 𝒱
      = ∫ _t, openCoverStaticEntropy ν 𝒱 ∂lam := by simp
    _ ≤ ∫ t, (∑ r : Fin d, Real.negMulLog (fr r t)) ∂lam :=
        integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun r _ ↦ hnml_int r) hpt_le
    _ = ∑ r : Fin d, ∫ t, Real.negMulLog (fr r t) ∂lam :=
        integral_finsetSum _ fun r _ ↦ hnml_int r
    _ ≤ ∑ r : Fin d, Real.negMulLog (μ.real (eξ r)) := Finset.sum_le_sum fun r _ ↦ hjensen r

/-- **Factor invariance of static cover entropy**: for any measure-preserving map `π : X → Y`
from a probability space `(X, μ)` to `(Y, ν)` and any finite measurable cover `𝒱` of `Set.univ`,
`openCoverStaticEntropy μ (Dynamics.coverPreimage π 𝒱) = openCoverStaticEntropy ν 𝒱`. -/
theorem openCoverStaticEntropy_coverPreimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] {π : X → Y}
    (hπ : MeasurePreserving π μ ν) {𝒱 : Set (Set Y)} (h𝒱_fin : 𝒱.Finite)
    (h𝒱_meas : ∀ V ∈ 𝒱, MeasurableSet V) (h𝒱_cov : IsSetCover Set.univ 𝒱) :
    openCoverStaticEntropy μ (coverPreimage π 𝒱) = openCoverStaticEntropy ν 𝒱 := by
  classical
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [← hπ.map_eq, Measure.map_apply hπ.measurable .univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨η₀, hη₀_meas, hη₀_ref, -⟩ :=
    exists_finpartition_refining_cover_card h𝒱_fin h𝒱_meas h𝒱_cov
  obtain ⟨ξ₀, hξ₀_meas, hξ₀_ref, -⟩ := exists_finpartition_refining_cover_card (h𝒱_fin.image _)
    (by rintro _ ⟨V, hV, rfl⟩; exact hπ.measurable (h𝒱_meas V hV))
    ((h𝒱_cov.mono_left (Set.subset_univ _)).coverPreimage)
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, η₀, hη₀_meas, hη₀_ref, rfl⟩ fun _ ⟨η, hη, href, hEq⟩ ↦ hEq ▸ ?_
    have href' : IsCoverRefinement ((η.preimage π).parts : Set (Set X)) (coverPreimage π 𝒱) :=
      fun _ hC ↦ by
        obtain ⟨-, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
        obtain ⟨V, hV, hAV⟩ := href A hA; exact ⟨π ⁻¹' V, ⟨V, hV, rfl⟩, Set.preimage_mono hAV⟩
    exact (openCoverStaticEntropy_le_partitionEntropy μ
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hη hπ.measurable) href').trans_eq
      (hπ.partitionEntropy_preimage hη)
  · conv_rhs => rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₀, hξ₀_meas, hξ₀_ref, rfl⟩ ?_
    rintro _ ⟨ξ, hξ, href, rfl⟩
    let d := ξ.parts.card
    let eξ : Fin d ≃ ξ.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe ξ.parts)).symm
    choose V hV_mem hV_sub using fun r : Fin d ↦
      (by obtain ⟨_, ⟨V, hV, rfl⟩, hsub⟩ := href (eξ r).val (eξ r).property; exact ⟨V, hV, hsub⟩ :
        ∃ V ∈ 𝒱, (eξ r).val ⊆ π ⁻¹' V)
    have hξ_univ : (⋃ r : Fin d, (eξ r).val) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using ξ.sup_parts
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨eξ.symm ⟨C, hC⟩, by simpa using hxC⟩
    have hξ_disj : Pairwise (Disjoint on fun r ↦ (eξ r).val) := fun r₁ r₂ hne ↦
      ξ.disjoint (eξ r₁).property (eξ r₂).property fun h ↦ hne (eξ.injective (Subtype.ext h))
    obtain ⟨g₀, hg₀_meas, hg₀_nn, hg₀_out, hg₀_lint, hsum_ae⟩ :=
      exists_rnDeriv_cover_weights hπ h𝒱_meas (fun r ↦ (eξ r).val) (fun r ↦ hξ _ (eξ r).property)
        hξ_disj hξ_univ hV_mem hV_sub
    refine (openCoverStaticEntropy_le_of_cover_weights h𝒱_fin h𝒱_meas h𝒱_cov
      (fun r ↦ (eξ r).val) hV_mem hg₀_meas hg₀_nn hg₀_out hg₀_lint hsum_ae).trans_eq ?_
    rw [partitionEntropy_def, ← Finset.sum_coe_sort ξ.parts]
    exact eξ.sum_comp fun C : ξ.parts ↦ Real.negMulLog (μ.real C.val)

private lemma dynSetCover_coverPreimage_of_semiconj {X Y : Type*} {π : X → Y} {T : X → X}
    {S : Y → Y} (hconj : Function.Semiconj π T S) (𝒰 : Set (Set Y)) (n : ℕ) :
    dynSetCover T (coverPreimage π 𝒰) n = coverPreimage π (dynSetCover S 𝒰 n) := by
  cases n with
  | zero => ext E; simp [dynSetCover_zero, mem_coverPreimage_iff, eq_comm]
  | succ n =>
    ext E; simp only [mem_dynSetCover_succ_iff, mem_coverPreimage_iff]; constructor
    · rintro ⟨A, hA, rfl⟩; choose B hB hBA using fun k ↦ hA k
      refine ⟨⋂ k : Fin (n + 1), S^[k.val] ⁻¹' B k, ⟨B, hB, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_preimage, Set.mem_iInter]
      exact forall_congr' fun k ↦ by
        rw [← hBA k, Set.mem_preimage, (hconj.iterate_right k.val).eq x]
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨fun k ↦ π ⁻¹' B k, fun k ↦ ⟨B k, hB k, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_preimage, Set.mem_iInter]
      exact forall_congr' fun k ↦ by rw [(hconj.iterate_right k.val).eq x]

/-- **Factor invariance of Romagnoli's open-cover measure entropy**: if `π : X → Y` is a
measure-preserving factor map intertwining `T : X → X` on `(X, μ)` with `S : Y → Y` on `(Y, ν)`
(`Semiconj π T S`), then for every finite measurable cover `𝒰` of `Set.univ`,
`romagnoliOpenCoverEntropy T μ (Dynamics.coverPreimage π 𝒰) = romagnoliOpenCoverEntropy S ν 𝒰`. -/
theorem MeasurePreserving.romagnoliOpenCoverEntropy_coverPreimage {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] {T : X → X} {S : Y → Y} {π : X → Y}
    (_hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T S) {𝒰 : Set (Set Y)}
    (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy T μ (coverPreimage π 𝒰) = romagnoliOpenCoverEntropy S ν 𝒰 := by
  rw [romagnoliOpenCoverEntropy_def, romagnoliOpenCoverEntropy_def]
  congr 1; ext v; simp only [Set.mem_image]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [dynSetCover_coverPreimage_of_semiconj hconj 𝒰 n,
    openCoverStaticEntropy_coverPreimage hπ (dynSetCover_finite h𝒰_fin n)
      (dynSetCover_measurable hS.measurable h𝒰_meas n) (h𝒰_cov.dynSetCover_univ Set.univ n)]

/-- **Invertible coincidence of Romagnoli and partition-infimum open-cover entropies**: on a
standard Borel probability space `(X, μ)`, for any measure-preserving measurable equivalence
`e : X ≃ᵐ X` and any finite measurable cover `𝒰` of `Set.univ`,
`romagnoliOpenCoverEntropy e μ 𝒰 = openCoverMeasureEntropy e μ 𝒰`. -/
theorem romagnoliOpenCoverEntropy_eq_openCoverMeasureEntropy_of_measurableEquiv {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite)
    (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U) (h𝒰_cov : IsSetCover Set.univ 𝒰) :
    romagnoliOpenCoverEntropy e μ 𝒰 = openCoverMeasureEntropy e μ 𝒰 := by
  rw [he.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_cov,
    he.openCoverMeasureEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_cov]
  refine integral_congr_ae ?_
  have hδ0 : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  filter_upwards [ae_ergodic_ergodicComponentKernel he] with ω hErg
  let κ := ergodicComponentKernel μ e ω
  have hof : ENNReal.ofReal (romagnoliOpenCoverEntropy e κ 𝒰) =
      ENNReal.ofReal (openCoverMeasureEntropy e κ 𝒰) :=
    (katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy (μ := κ) hErg
      h𝒰_fin h𝒰_meas h𝒰_cov hδ0 hδ1).symm.trans
      (katokOpenCoverLowerEntropy_eq_openCoverMeasureEntropy (μ := κ) (e := e) hErg
        h𝒰_fin h𝒰_meas h𝒰_cov hδ0 hδ1)
  have hr := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (romagnoliOpenCoverEntropy_nonneg e κ 𝒰),
    ENNReal.toReal_ofReal (openCoverMeasureEntropy_nonneg e κ 𝒰)] at hr

end FactorAndInvertible

/-! ### Section 4: Uniform Symmetric-Difference Continuity and Separation Witness -/

section ContinuityAndWitness

universe u

/-- **Uniform symmetric-difference continuity of conditional, static, and dynamical partition
entropies (Walters)**: for every `M ≥ 1` and `ε > 0`, there exists `δ > 0` depending only on `M`
and `ε` such that for any probability space `(Ω, μ)` and any two `M`-indexed measurable partitions
`A, B : Fin M → Set Ω` with `∑ r, μ.real (A r ∆ B r) < δ`, writing `α = indexedFinpartition A` and
`β = indexedFinpartition B`, one has `condPartitionEntropy μ α β < ε`,
`|partitionEntropy μ α - partitionEntropy μ β| < ε`, and, for any `μ`-preserving `T : Ω → Ω`,
`|dynamicalPartitionEntropy T μ α - dynamicalPartitionEntropy T μ β| < ε`. -/
theorem exists_delta_condPartitionEntropy_lt_of_symmDiff {M : ℕ} (hM : 1 ≤ M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {A B : Fin M → Set Ω}, (∀ r, MeasurableSet (A r)) → (∀ r, MeasurableSet (B r)) →
      ∀ (hA_disj : Pairwise (Disjoint on A)) (hB_disj : Pairwise (Disjoint on B))
        (hA_cov : (⋃ r, A r) = Set.univ) (hB_cov : (⋃ r, B r) = Set.univ),
      ∑ r : Fin M, μ.real (A r ∆ B r) < δ →
        condPartitionEntropy μ (indexedFinpartition A hA_disj hA_cov)
          (indexedFinpartition B hB_disj hB_cov) < ε ∧
        |partitionEntropy μ (indexedFinpartition A hA_disj hA_cov) -
          partitionEntropy μ (indexedFinpartition B hB_disj hB_cov)| < ε ∧
        ∀ {T : Ω → Ω}, MeasurePreserving T μ μ →
          |dynamicalPartitionEntropy T μ (indexedFinpartition A hA_disj hA_cov) -
            dynamicalPartitionEntropy T μ (indexedFinpartition B hB_disj hB_cov)| < ε := by
  obtain ⟨δ, hδ, hcore⟩ := exists_delta_cond_indexed_core hM hε
  refine ⟨δ, hδ, ?_⟩
  intro Ω _ μ _ A B hA_meas hB_meas hA_disj hB_disj hA_cov hB_cov hsum
  let α := indexedFinpartition A hA_disj hA_cov
  let β := indexedFinpartition B hB_disj hB_cov
  have hα : ∀ C ∈ α.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hA_meas
  have hβ : ∀ C ∈ β.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hB_meas
  have hcAB := hcore μ hA_meas hB_meas hA_disj hB_disj hA_cov hB_cov hsum
  have hcBA := hcore μ hB_meas hA_meas hB_disj hA_disj hB_cov hA_cov
    (by simpa only [symmDiff_comm] using hsum)
  have hpAB : partitionEntropy μ α ≤ partitionEntropy μ β + condPartitionEntropy μ α β :=
    (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hα hβ)
      inf_le_left).trans_eq (partitionEntropy_inf_eq_add_condPartitionEntropy μ α β)
  have hpBA : partitionEntropy μ β ≤ partitionEntropy μ α + condPartitionEntropy μ β α :=
    (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hβ hα)
      inf_le_left).trans_eq (partitionEntropy_inf_eq_add_condPartitionEntropy μ β α)
  refine ⟨hcAB, abs_lt.mpr ⟨by linarith, by linarith⟩, fun hT ↦ ?_⟩
  have hdAB := hT.dynamicalPartitionEntropy_le_add hβ hα
  have hdBA := hT.dynamicalPartitionEntropy_le_add hα hβ
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma openCoverMeasureEntropy_lt_add_of_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {M : ℕ} {ε δ₀ : ℝ} (hε : 0 < ε)
    (hcond : ∀ {A B : Fin M → Set Ω}, (∀ r, MeasurableSet (A r)) → (∀ r, MeasurableSet (B r)) →
      ∀ (hA_disj : Pairwise (Disjoint on A)) (hB_disj : Pairwise (Disjoint on B))
        (hA_cov : (⋃ r, A r) = Set.univ) (hB_cov : (⋃ r, B r) = Set.univ),
      ∑ r : Fin M, μ.real (A r ∆ B r) < δ₀ →
        condPartitionEntropy μ (indexedFinpartition A hA_disj hA_cov)
          (indexedFinpartition B hB_disj hB_cov) < ε / 2)
    {U V : Fin M → Set Ω} (hU_meas : ∀ r, MeasurableSet (U r))
    (hV_meas : ∀ r, MeasurableSet (V r)) (hU_cov : (⋃ r, U r) = Set.univ)
    (hV_cov : (⋃ r, V r) = Set.univ) (hUV : ∑ r : Fin M, μ.real (U r ∆ V r) < δ₀ / 2) :
    openCoverMeasureEntropy T μ (Set.range V) <
      openCoverMeasureEntropy T μ (Set.range U) + ε := by
  let A₀ : Fin M → Set Ω := disjointifyIndexed U
  have hA₀_univ : (⋃ r, A₀ r) = Set.univ := (iUnion_disjointifyIndexed U).trans hU_cov
  have hneU : {h : ℝ | ∃ ξ : Finpartition (Set.univ : Set Ω),
      (∀ C ∈ ξ.parts, MeasurableSet C) ∧
        IsCoverRefinement (ξ.parts : Set (Set Ω)) (Set.range U) ∧
        h = dynamicalPartitionEntropy T μ ξ}.Nonempty :=
    ⟨_, indexedFinpartition A₀ (disjointifyIndexed_pairwiseDisjoint U) hA₀_univ,
      fun _ ↦ measurableSet_of_mem_indexedFinpartition (measurableSet_disjointifyIndexed hU_meas),
      isCoverRefinement_indexedFinpartition (disjointifyIndexed_subset U) _ _, rfl⟩
  obtain ⟨_, ⟨α, hα, href, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt hneU
    (lt_add_of_pos_right (openCoverMeasureEntropy T μ (Set.range U)) (half_pos hε))
  obtain ⟨A, hA_disj, hA_cov, hA_meas, hA_sub, hle_α⟩ :=
    exists_indexed_coarsening_finpartition U hα href
  have hPA_lt : dynamicalPartitionEntropy T μ (indexedFinpartition A hA_disj hA_cov) <
      openCoverMeasureEntropy T μ (Set.range U) + ε / 2 :=
    (dynamicalPartitionEntropy_anti_of_le hT.measurable hα hle_α).trans_lt hα_lt
  let R : Set Ω := (⋃ r : Fin M, A r ∩ V r)ᶜ
  have hR_meas : MeasurableSet R :=
    (MeasurableSet.iUnion fun r ↦ (hA_meas r).inter (hV_meas r)).compl
  have hR_eq : R = ⋃ r : Fin M, A r \ V r := by
    ext x; simp only [R, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff,
      not_exists]
    exact ⟨fun hx ↦ let ⟨r, hr⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ Set.mem_univ x)
      ⟨r, hr, fun hxV ↦ hx r ⟨hr, hxV⟩⟩, fun ⟨r, hxA, hxnotV⟩ s ⟨hxAs, hxVs⟩ ↦
      if h : r = s then hxnotV (h ▸ hxVs) else Set.disjoint_left.mp (hA_disj h) hxA hxAs⟩
  let D : Fin M → Set Ω := disjointifyIndexed V
  have hD_meas : ∀ r, MeasurableSet (D r) := measurableSet_disjointifyIndexed hV_meas
  have hD_disj : Pairwise (Disjoint on D) := disjointifyIndexed_pairwiseDisjoint V
  have hD_cov : (⋃ r, D r) = Set.univ := (iUnion_disjointifyIndexed V).trans hV_cov
  let B : Fin M → Set Ω := fun r ↦ (A r ∩ V r) ∪ (R ∩ D r)
  have hB_meas (r : Fin M) : MeasurableSet (B r) :=
    ((hA_meas r).inter (hV_meas r)).union (hR_meas.inter (hD_meas r))
  have hB_sub (r : Fin M) : B r ⊆ V r :=
    Set.union_subset Set.inter_subset_right
      (Set.inter_subset_right.trans (disjointifyIndexed_subset V r))
  have hB_disj : Pairwise (Disjoint on B) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases hx₁ with hx1 | hx1 <;> rcases hx₂ with hx2 | hx2
      · exact Set.disjoint_left.mp (hA_disj hne) hx1.1 hx2.1
      · exact hx2.1 (Set.mem_iUnion.mpr ⟨r₁, hx1⟩)
      · exact hx1.1 (Set.mem_iUnion.mpr ⟨r₂, hx2⟩)
      · exact Set.disjoint_left.mp (hD_disj hne) hx1.2 hx2.2
  have hB_cov : (⋃ r : Fin M, B r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ ⋃ r : Fin M, A r ∩ V r
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨r, Or.inl hr⟩
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hD_cov.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨r, Or.inr ⟨hx, hr⟩⟩
  have hBA_sub (r : Fin M) : B r ∆ A r ⊆ (R ∩ D r) ∪ (A r \ V r) := fun _ hx ↦ by
    rcases hx with ⟨⟨hxA, _⟩ | hxRD, hxnotA⟩ | ⟨hxA, hxnotB⟩
    · exact False.elim (hxnotA hxA)
    · exact Or.inl hxRD
    · exact Or.inr ⟨hxA, fun hxV ↦ hxnotB (Or.inl ⟨hxA, hxV⟩)⟩
  have hR_sum : μ.real R = ∑ r : Fin M, μ.real (A r \ V r) := by
    rw [hR_eq, show (⋃ r : Fin M, A r \ V r) = ⋃ r ∈ (Finset.univ : Finset (Fin M)), A r \ V r by
      ext x; simp]
    exact measureReal_biUnion_finset
      (fun r₁ _ r₂ _ hne ↦ (hA_disj hne).mono Set.sdiff_subset Set.sdiff_subset)
      fun r _ ↦ (hA_meas r).diff (hV_meas r)
  have hRD_sum : ∑ r : Fin M, μ.real (R ∩ D r) = μ.real R := by
    simpa only [Set.inter_comm] using
      sum_measureReal_indexed (μ := μ) hD_meas hD_disj hD_cov hR_meas
  have hBA_lt : ∑ r : Fin M, μ.real (B r ∆ A r) < δ₀ := by
    have h1 : ∑ r : Fin M, μ.real (B r ∆ A r) ≤
        ∑ r : Fin M, μ.real (R ∩ D r) + ∑ r : Fin M, μ.real (A r \ V r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ ↦
        (measureReal_mono (hBA_sub r)).trans (measureReal_union_le _ _)
    have h2 : ∑ r : Fin M, μ.real (A r \ V r) ≤ ∑ r : Fin M, μ.real (U r ∆ V r) :=
      Finset.sum_le_sum fun r _ ↦ measureReal_mono fun _ ⟨hxA, hxnotV⟩ ↦
        Or.inl ⟨hA_sub r hxA, hxnotV⟩
    linarith
  have hcond_BA := hcond hB_meas hA_meas hB_disj hA_disj hB_cov hA_cov hBA_lt
  have hPB_le := hT.dynamicalPartitionEntropy_le_add (P := indexedFinpartition A hA_disj hA_cov)
    (Q := indexedFinpartition B hB_disj hB_cov)
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hA_meas)
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hB_meas)
  have hcov_le := openCoverMeasureEntropy_le_dynamicalPartitionEntropy T μ
    (fun _ ↦ measurableSet_of_mem_indexedFinpartition hB_meas)
    (isCoverRefinement_indexedFinpartition hB_sub hB_disj hB_cov)
  linarith

/-- **Uniform symmetric-difference continuity of open-cover measure entropy (HMRY Lemma 9)**: for
every `M ≥ 1` and `ε > 0`, there exists `δ > 0` depending only on `M` and `ε` such that for any
probability-preserving dynamical system `(Ω, μ, T)` and any two `M`-indexed measurable covers
`U, V : Fin M → Set Ω` of `Set.univ` with `∑ r, μ.real (U r ∆ V r) < δ`,
`|openCoverMeasureEntropy T μ (Set.range U) - openCoverMeasureEntropy T μ (Set.range V)| < ε`. -/
theorem exists_delta_openCoverMeasureEntropy_sub_lt_of_symmDiff {M : ℕ} (hM : 1 ≤ M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Ω → Ω}, MeasurePreserving T μ μ → ∀ {U V : Fin M → Set Ω},
      (∀ r, MeasurableSet (U r)) → (∀ r, MeasurableSet (V r)) →
      (⋃ r, U r) = Set.univ → (⋃ r, V r) = Set.univ →
      ∑ r : Fin M, μ.real (U r ∆ V r) < δ →
        |openCoverMeasureEntropy T μ (Set.range U) -
          openCoverMeasureEntropy T μ (Set.range V)| < ε := by
  obtain ⟨δ₀, hδ₀, hcore⟩ := exists_delta_cond_indexed_core hM (half_pos hε)
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
  intro Ω _ μ _ T hT U V hU_meas hV_meas hU_cov hV_cov hUV
  have h1 := openCoverMeasureEntropy_lt_add_of_symmDiff hT hε (hcore μ)
    hU_meas hV_meas hU_cov hV_cov hUV
  have h2 := openCoverMeasureEntropy_lt_add_of_symmDiff hT hε (hcore μ)
    hV_meas hU_meas hV_cov hU_cov (by simpa only [symmDiff_comm] using hUV)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Nontrivial factor-cover separation witness**: there exist nontrivial compact Hausdorff
totally disconnected Borel probability systems `(X, μ, T)` and `(Y, ν, S)` connected by a
non-injective measure-preserving semiconjugacy `π : X → Y`, together with two `2`-indexed clopen
covers `U` and `V` of `Y`, such that `romagnoliOpenCoverEntropy T μ (coverPreimage π (range V)) =
0`, `openCoverMeasureEntropy S ν (range V) = 0`, `0 < romagnoliOpenCoverEntropy T μ
(coverPreimage π (range U))`, and `0 < openCoverMeasureEntropy S ν (range U)`. -/
theorem exists_nontrivial_coverPreimage_romagnoliOpenCoverEntropy_zero_and_pos :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TotallyDisconnectedSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : Nontrivial X) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : TotallyDisconnectedSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : Nontrivial Y) (μ : Measure X) (_ : IsProbabilityMeasure μ) (ν : Measure Y)
      (_ : IsProbabilityMeasure ν) (T : X → X) (S : Y → Y) (π : X → Y) (U V : Fin 2 → Set Y),
      ¬ Function.Injective π ∧ MeasurePreserving T μ μ ∧ MeasurePreserving S ν ν ∧
        MeasurePreserving π μ ν ∧ Function.Semiconj π T S ∧
        (∀ r, IsClopen (U r)) ∧ (∀ r, IsClopen (V r)) ∧
        (⋃ r, U r) = Set.univ ∧ (⋃ r, V r) = Set.univ ∧
        romagnoliOpenCoverEntropy T μ (coverPreimage π (Set.range V)) = 0 ∧
        openCoverMeasureEntropy S ν (Set.range V) = 0 ∧
        0 < romagnoliOpenCoverEntropy T μ (coverPreimage π (Set.range U)) ∧
        0 < openCoverMeasureEntropy S ν (Set.range U) := by
  let p : Measure Bool := uniformOn Set.univ
  have hp : IsProbabilityMeasure p :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Y := ℕ → Bool; let X := Y × Bool
  let ν : Measure Y := Measure.infinitePi fun _ : ℕ ↦ p; let μ : Measure X := ν.prod p
  let S : Y → Y := TauCeti.Probability.shift Bool; let T : X → X := Prod.map S id
  let π : X → Y := Prod.fst
  have hS : MeasurePreserving S ν ν := measurePreserving_shift_infinitePi p
  have hT : MeasurePreserving T μ μ := hS.prod (MeasurePreserving.id p)
  have hπ : MeasurePreserving π μ ν := measurePreserving_fst
  have hconj : Function.Semiconj π T S := fun _ ↦ rfl
  have hnot_inj : ¬ Function.Injective π := fun hinj ↦
    Bool.false_ne_true (congrArg Prod.snd (hinj (a₁ := (fun _ ↦ false, false))
      (a₂ := (fun _ ↦ false, true)) rfl))
  let U : Fin 2 → Set Y := fun r ↦ {ω : Y | ω 0 = (r == 1)}
  let V : Fin 2 → Set Y := fun _ ↦ Set.univ
  have hU_cl (r : Fin 2) : IsClopen (U r) :=
    (isClopen_discrete {r == 1}).preimage (continuous_apply 0)
  have hV_cl (r : Fin 2) : IsClopen (V r) := isClopen_univ
  have hU_rmeas : ∀ E ∈ Set.range U, MeasurableSet E := by
    rintro _ ⟨r, rfl⟩; exact (hU_cl r).isOpen.measurableSet
  have hV_rmeas : ∀ E ∈ Set.range V, MeasurableSet E := by
    rintro _ ⟨r, rfl⟩; exact (hV_cl r).isOpen.measurableSet
  have hU_cov : (⋃ r : Fin 2, U r) = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
    cases h : ω 0 <;> [exact Set.mem_iUnion.mpr ⟨0, by simp [U, h]⟩;
      exact Set.mem_iUnion.mpr ⟨1, by simp [U, h]⟩]
  have hV_cov : (⋃ r : Fin 2, V r) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩
  have hV_eq : Set.range V = {Set.univ} := by ext E; simp [V]
  have hromV : romagnoliOpenCoverEntropy T μ (coverPreimage π (Set.range V)) = 0 := by
    rw [hT.romagnoliOpenCoverEntropy_coverPreimage hS hπ hconj (Set.finite_range V) hV_rmeas
      (by rw [hV_eq]; exact isSetCover_singleton_univ _), hV_eq]
    refine le_antisymm ?_ (romagnoliOpenCoverEntropy_nonneg S ν _)
    exact (romagnoliOpenCoverEntropy_le_log_card S (μ := ν) (Set.finite_singleton Set.univ)
      (fun _ hW ↦ Set.mem_singleton_iff.mp hW ▸ .univ)
      (isSetCover_singleton_univ _)).trans_eq (by simp)
  have hocV : openCoverMeasureEntropy S ν (Set.range V) = 0 := by
    rw [hV_eq]; refine le_antisymm ?_ (openCoverMeasureEntropy_nonneg S ν _)
    exact (openCoverMeasureEntropy_le_log_card hS (Set.finite_singleton Set.univ)
      (fun _ hW ↦ Set.mem_singleton_iff.mp hW ▸ .univ)
      (isSetCover_singleton_univ _)).trans_eq (by simp)
  let Q : Finpartition (Set.univ : Set Y) := Finpartition.ofFibers fun ω : Y ↦ ω 0
  have hQ_meas : ∀ A ∈ Q.parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0)
  have hQU_eq : (Q.parts : Set (Set Y)) = Set.range U := by
    ext E; dsimp only [Q]
    simp only [Finset.mem_coe, Finpartition.mem_ofFibers_parts, Set.mem_range, U]
    refine ⟨fun ⟨ω, hω⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · cases h : ω 0 <;> [exact ⟨0, by rw [← hω]; ext η; simp [h]⟩;
        exact ⟨1, by rw [← hω]; ext η; simp [h]⟩]
    · fin_cases r <;> [exact ⟨fun _ ↦ false, by rw [← hr]; ext η; simp⟩;
        exact ⟨fun _ ↦ true, by rw [← hr]; ext η; simp⟩]
  have hQ_cov : IsSetCover Set.univ (Set.range U) := by
    rw [← hQU_eq, isSetCover_iff, ← Finset.sup_id_set_eq_sUnion, Q.sup_parts]
  have hge_dyn (n : ℕ) : partitionEntropy ν (Q.dynamicalRefinement S n) ≤
      openCoverStaticEntropy ν (dynSetCover S (Set.range U) n) := by
    obtain ⟨ξ₀, hξ₀, href₀, _⟩ := exists_finpartition_refining_cover_card
      (dynSetCover_finite (Set.finite_range U) n)
      (dynSetCover_measurable hS.measurable hU_rmeas n) (hQ_cov.dynSetCover_univ Set.univ n)
    rw [openCoverStaticEntropy_def]
    refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ, href, hEq⟩ ↦ hEq ▸
      partitionEntropy_anti hξ ?_
    have hle_step (j : ℕ) (hj : j < n) : ξ ≤ Q.preimage (S^[j]) := fun D hD ↦ by
      obtain ⟨E, hE, hDE⟩ := href D hD
      cases n with
      | zero => omega
      | succ n' =>
        obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
        have hsub : D ⊆ S^[j] ⁻¹' A ⟨j, hj⟩ :=
          hDE.trans (Set.iInter_subset (fun k : Fin (n' + 1) ↦ S^[k.val] ⁻¹' A k) ⟨j, hj⟩)
        exact ⟨S^[j] ⁻¹' A ⟨j, hj⟩, Finpartition.mem_parts_preimage_iff.mpr
          ⟨Set.ne_empty_iff_nonempty.mpr ((Set.ne_empty_iff_nonempty.mp (ξ.ne_bot hD)).mono hsub),
            A ⟨j, hj⟩, Finset.mem_coe.mp (hQU_eq.symm ▸ hA ⟨j, hj⟩), rfl⟩, hsub⟩
    have hle_n : ∀ m ≤ n, ξ ≤ Q.dynamicalRefinement S m := fun m hm ↦ by
      induction m with
      | zero => exact le_top
      | succ m ih =>
        rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
        exact le_inf (ih (Nat.le_of_succ_le hm)) (hle_step m hm)
    exact hle_n n le_rfl
  have hromU_ge : dynamicalPartitionEntropy S ν Q ≤ romagnoliOpenCoverEntropy S ν (Set.range U) :=
    le_of_tendsto_of_tendsto (hS.tendsto_partitionEntropy_div hQ_meas)
      (hS.tendsto_openCoverStaticEntropy_div (Set.finite_range U) hU_rmeas hQ_cov)
      ((eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right (hge_dyn n)
        (Nat.cast_nonneg n))
  have hdyn_pos : 0 < dynamicalPartitionEntropy S ν Q := by
    have hgen : MeasurableSpace.pi =
        MeasurableSpace.generateFrom (⋃ j : ℕ, ((Q.preimage (S^[j])).parts : Set (Set Y))) := by
      refine le_antisymm (iSup_le fun j E ⟨S₀, _, hS₀⟩ ↦ ?_)
        (MeasurableSpace.generateFrom_le fun A hA ↦
          let ⟨j, hj⟩ := Set.mem_iUnion.mp hA
          Finpartition.measurableSet_of_mem_preimage hQ_meas (hS.measurable.iterate j) hj)
      rw [← hS₀, show (fun ω : Y ↦ ω j) ⁻¹' S₀ = ⋃ b ∈ S₀, (fun ω : Y ↦ ω j) ⁻¹' {b} by
        ext; simp]
      refine (Set.toFinite S₀).measurableSet_biUnion fun b _ ↦
        MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j,
          Finpartition.mem_parts_preimage_iff.mpr
            ⟨Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ b, rfl⟩, (fun ω : Y ↦ ω 0) ⁻¹' {b},
              Finpartition.mem_ofFibers_parts.mpr ⟨fun _ ↦ b, rfl⟩,
              by ext ω; change (TauCeti.Probability.shift Bool)^[j] ω 0 = b ↔ ω j = b; simp⟩⟩)
    have hpos := kolmogorovSinaiEntropy_shift_bool_uniform_pos
    rwa [hS.kolmogorovSinaiEntropy_eq_of_generateFrom_eq hgen, ENNReal.ofReal_pos] at hpos
  have hromU_pos : 0 < romagnoliOpenCoverEntropy T μ (coverPreimage π (Set.range U)) := by
    rw [hT.romagnoliOpenCoverEntropy_coverPreimage hS hπ hconj (Set.finite_range U) hU_rmeas
      hQ_cov]
    exact hdyn_pos.trans_le hromU_ge
  have hocU_pos : 0 < openCoverMeasureEntropy S ν (Set.range U) :=
    (hdyn_pos.trans_le hromU_ge).trans_le
      (hS.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy (Set.finite_range U) hU_rmeas
        hQ_cov)
  have hntY : Nontrivial Y := ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩
  have hntX : Nontrivial X := ⟨(fun _ ↦ false, false), (fun _ ↦ false, true), fun h ↦
    Bool.false_ne_true (congrArg Prod.snd h)⟩
  exact ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hntX, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hntY, μ, inferInstance, ν, inferInstance, T, S, π, U, V,
    hnot_inj, hT, hS, hπ, hconj, hU_cl, hV_cl, hU_cov, hV_cov, hromV, hocV, hromU_pos, hocU_pos⟩

end ContinuityAndWitness

end MeasureTheory
