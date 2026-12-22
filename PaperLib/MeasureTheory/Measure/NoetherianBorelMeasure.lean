/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.NoetherianSpace

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Borel Measures on Noetherian Topological Spaces

Decomposition of finite Borel measures on a Noetherian space `X` into `{0, 1}`-valued generic
measures on non-countably-exhaustible irreducible closed subsets, and total variation convergence
from uniform convergence on closed sets. Standard Lean axioms only.

## Main declarations

- `TopologicalSpace.NoetherianSpace.IrredClosed`, `genericMass`, `summable_genericMass`,
  `tsum_genericMass_le`
- `TopologicalSpace.NoetherianSpace.IsCountablyExhaustible`,
  `genericMass_eq_zero_of_isCountablyExhaustible`, `genericMeasure`, `genericMeasure_apply_isClosed`
- `TopologicalSpace.NoetherianSpace.reconstructMeasure`, `reconstructMeasure_eq_self`,
  `tsum_genericMass_eq_univ`
- `TopologicalSpace.NoetherianSpace.tendsto_tvDist_of_tendsto_sSup_isClosed`

## References

* Liangang Ma, *Sequential convergence on the space of Borel measures*, arXiv:2102.05840 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TopologicalSpace.NoetherianSpace

/-! ### 1. Irreducible Closed Subsets and Generic Mass -/

/-- The subtype of irreducible closed subsets of a topological space `X`. -/
abbrev IrredClosed (X : Type*) [TopologicalSpace X] : Type _ :=
  {Z : Set X // IsClosed Z ∧ IsIrreducible Z}

private lemma isIrreducible_subset_biUnion_of_isClosed {X ι : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : IsIrreducible Z) {s : Finset ι} {F : ι → Set X}
    (hFc : ∀ i ∈ s, IsClosed (F i)) (hsub : Z ⊆ ⋃ i ∈ s, F i) : ∃ i ∈ s, Z ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hsub
    exact absurd hsub hZ.nonempty.ne_empty
  | insert a t _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hsub
    have hUc := t.finite_toSet.isClosed_biUnion fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hZ.isPreirreducible
        (F a) (⋃ i ∈ t, F i) (hFc a (Finset.mem_insert_self a t)) hUc hsub with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨i, hi, his⟩ := ih (fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi)) h2
      exact ⟨i, Finset.mem_insert_of_mem hi, his⟩

/-- The generic mass of an irreducible closed set `Z` under a measure `ρ`. -/
@[expose] def genericMass {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ρ : Measure X) (Z : IrredClosed X) : ℝ :=
  sInf {r : ℝ | ∃ F : Set X, IsClosed F ∧ F ⊂ Z.val ∧ r = ρ.real (Z.val \ F)}

/-- Definitional equation for `genericMass`. -/
theorem genericMass_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ρ : Measure X) (Z : IrredClosed X) :
    genericMass ρ Z = sInf {r : ℝ | ∃ F : Set X, IsClosed F ∧ F ⊂ Z.val ∧ r = ρ.real (Z.val \ F)} :=
  rfl

/-- `genericMass ρ Z` is nonnegative. -/
@[simp]
theorem genericMass_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ρ : Measure X) (Z : IrredClosed X) : 0 ≤ genericMass ρ Z :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ measureReal_nonneg

/-- `genericMass ρ Z` is at most `ρ.real (Z \ F)` for every proper closed subset `F ⊂ Z`. -/
theorem genericMass_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ρ : Measure X) (Z : IrredClosed X) {F : Set X} (hFc : IsClosed F) (hFZ : F ⊂ Z.val) :
    genericMass ρ Z ≤ ρ.real (Z.val \ F) :=
  csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact measureReal_nonneg⟩ ⟨F, hFc, hFZ, rfl⟩

/-- `genericMass ρ Z` is at most `ρ.real Z`. -/
theorem genericMass_le_self {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ρ : Measure X) (Z : IrredClosed X) : genericMass ρ Z ≤ ρ.real Z.val := by
  simpa using genericMass_le ρ Z isClosed_empty (empty_ssubset.mpr Z.property.2.nonempty)

private lemma sum_genericMass_le_univ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] (s : Finset (IrredClosed X)) :
    ∑ Z ∈ s, genericMass ρ Z ≤ ρ.real Set.univ := by
  classical
  let F₀ : IrredClosed X → Set X := fun Z ↦
    ⋃ W ∈ s.filter (fun W ↦ W ≠ Z ∧ ¬ (Z.val ⊆ W.val)), (Z.val ∩ W.val)
  have hF₀c : ∀ Z, IsClosed (F₀ Z) := fun Z ↦
    (s.filter _).finite_toSet.isClosed_biUnion fun W _ ↦ Z.property.1.inter W.property.1
  have hF₀ss : ∀ Z, F₀ Z ⊂ Z.val := fun Z ↦
    ssubset_iff_subset_ne.mpr ⟨iUnion₂_subset fun W _ ↦ inter_subset_left, fun heq ↦ by
      obtain ⟨W, hW, hZW⟩ := isIrreducible_subset_biUnion_of_isClosed Z.property.2
        (fun W _ ↦ Z.property.1.inter W.property.1) heq.symm.subset
      exact (Finset.mem_filter.mp hW).2.2 (hZW.trans inter_subset_right)⟩
  have hdisj : PairwiseDisjoint (↑s : Set (IrredClosed X)) (fun Z ↦ Z.val \ F₀ Z) := by
    intro Z hZs W hWs hZW
    rw [Function.onFun, disjoint_left]
    rintro x ⟨hxZ, hxFZ⟩ ⟨hxW, hxFW⟩
    have h1 : Z.val ⊆ W.val := by
      by_contra hnot
      exact hxFZ (mem_biUnion (Finset.mem_filter.mpr ⟨hWs, hZW.symm, hnot⟩) ⟨hxZ, hxW⟩)
    have h2 : W.val ⊆ Z.val := by
      by_contra hnot
      exact hxFW (mem_biUnion (Finset.mem_filter.mpr ⟨hZs, hZW, hnot⟩) ⟨hxW, hxZ⟩)
    exact hZW (Subtype.ext (Subset.antisymm h1 h2))
  have hsum : ∑ Z ∈ s, genericMass ρ Z ≤ ∑ Z ∈ s, ρ.real (Z.val \ F₀ Z) :=
    Finset.sum_le_sum fun Z _ ↦ genericMass_le ρ Z (hF₀c Z) (hF₀ss Z)
  rw [← measureReal_biUnion_finset hdisj fun Z _ ↦
    Z.property.1.measurableSet.diff (hF₀c Z).measurableSet] at hsum
  exact hsum.trans (measureReal_mono (subset_univ _))

/-- For any finite measure `ρ`, `genericMass ρ` is summable over `IrredClosed X`. -/
theorem summable_genericMass {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] : Summable (genericMass ρ) :=
  summable_of_sum_le (fun Z ↦ genericMass_nonneg ρ Z) (sum_genericMass_le_univ ρ)

/-- For any finite measure `ρ`, `∑' Z, genericMass ρ Z ≤ ρ.real Set.univ`. -/
theorem tsum_genericMass_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] :
    ∑' Z : IrredClosed X, genericMass ρ Z ≤ ρ.real Set.univ :=
  Real.tsum_le_of_sum_le (fun Z ↦ genericMass_nonneg ρ Z) (sum_genericMass_le_univ ρ)

/-! ### 2. Countably Exhaustible Sets and Generic `{0, 1}`-Measures -/

/-- An irreducible closed set `Z` is countably exhaustible if it is covered by countably many
proper closed subsets. -/
@[expose] def IsCountablyExhaustible {X : Type*} [TopologicalSpace X] (Z : IrredClosed X) : Prop :=
  ∃ F : ℕ → Set X, (∀ k, IsClosed (F k) ∧ F k ⊂ Z.val) ∧ Z.val ⊆ ⋃ k, F k

/-- Characterization of `IsCountablyExhaustible`. -/
theorem isCountablyExhaustible_def {X : Type*} [TopologicalSpace X] (Z : IrredClosed X) :
    IsCountablyExhaustible Z ↔
      ∃ F : ℕ → Set X, (∀ k, IsClosed (F k) ∧ F k ⊂ Z.val) ∧ Z.val ⊆ ⋃ k, F k :=
  Iff.rfl

/-- If `Z` is countably exhaustible, then `genericMass ρ Z = 0` for every finite measure `ρ`. -/
theorem genericMass_eq_zero_of_isCountablyExhaustible {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {Z : IrredClosed X} (hZ : IsCountablyExhaustible Z) : genericMass ρ Z = 0 := by
  obtain ⟨F, hF, hcov⟩ := hZ
  let G : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range n, F k
  have hGc : ∀ n, IsClosed (G n) := fun n ↦
    (Finset.range n).finite_toSet.isClosed_biUnion fun k _ ↦ (hF k).1
  have hGsub : ∀ n, G n ⊆ Z.val := fun n ↦ iUnion₂_subset fun k _ ↦ (hF k).2.subset
  have hGss : ∀ n, G n ⊂ Z.val := fun n ↦ ssubset_iff_subset_ne.mpr ⟨hGsub n, fun heq ↦ by
    obtain ⟨k, _, hk⟩ := isIrreducible_subset_biUnion_of_isClosed Z.property.2
      (fun k _ ↦ (hF k).1) heq.symm.subset
    exact (hF k).2.ne (Subset.antisymm (hF k).2.subset hk)⟩
  have hGu : (⋃ n, G n) = Z.val := Subset.antisymm (iUnion_subset hGsub)
    (hcov.trans (iUnion_subset fun k ↦ subset_iUnion_of_subset (k + 1)
      (subset_biUnion_of_mem (u := F) (Finset.mem_range.mpr (Nat.lt_succ_self k)))))
  have htend_meas : Tendsto (fun n ↦ ρ (G n)) atTop (𝓝 (ρ Z.val)) := by
    have h := tendsto_measure_iUnion_atTop (μ := ρ) (s := G)
      (fun m n hmn ↦ biUnion_subset_biUnion_left (Finset.range_mono hmn))
    rwa [hGu] at h
  have htend_real : Tendsto (fun n ↦ ρ.real (Z.val \ G n)) atTop (𝓝 0) := by
    simp_rw [fun n ↦ measureReal_sdiff (μ := ρ) (hGsub n) (hGc n).measurableSet]
    have hsub := (tendsto_const_nhds (x := ρ.real Z.val)).sub
      ((ENNReal.tendsto_toReal (measure_ne_top ρ Z.val)).comp htend_meas)
    rwa [← measureReal_def ρ Z.val, sub_self] at hsub
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_real
    fun n ↦ genericMass_le ρ Z (hGc n) (hGss n)) (genericMass_nonneg ρ Z)

private def genericP {X : Type*} [TopologicalSpace X] (Z : IrredClosed X) (E : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ k, IsClosed (F k) ∧ F k ⊂ Z.val) ∧ Z.val \ E ⊆ ⋃ k, F k

private lemma genericP_univ {X : Type*} [TopologicalSpace X] (Z : IrredClosed X) :
    genericP Z Set.univ :=
  ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, empty_ssubset.mpr Z.property.2.nonempty⟩, by simp⟩

private lemma genericP_mono {X : Type*} [TopologicalSpace X] {Z : IrredClosed X}
    {E₁ E₂ : Set X} (h : E₁ ⊆ E₂) (h₁ : genericP Z E₁) : genericP Z E₂ :=
  let ⟨F, hF, hcov⟩ := h₁; ⟨F, hF, (sdiff_subset_sdiff_right h).trans hcov⟩

private lemma genericP_iInter {X : Type*} [TopologicalSpace X] {Z : IrredClosed X}
    {A : ℕ → Set X} (hA : ∀ i, genericP Z (A i)) : genericP Z (⋂ i, A i) := by
  choose F hF hcov using hA
  refine ⟨fun n ↦ F (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ hF (Nat.unpair n).1 (Nat.unpair n).2, ?_⟩
  rw [sdiff_iInter]
  exact iUnion_subset fun i ↦ (hcov i).trans
    (iUnion_subset fun k ↦ subset_iUnion_of_subset (Nat.pair i k) (by rw [Nat.unpair_pair]))

private lemma genericP_isClosed_or_compl {X : Type*} [TopologicalSpace X]
    (Z : IrredClosed X) {C : Set X} (hC : IsClosed C) : genericP Z C ∨ genericP Z Cᶜ := by
  by_cases hsub : Z.val ⊆ C
  · exact Or.inl ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, empty_ssubset.mpr Z.property.2.nonempty⟩,
      by rw [Set.sdiff_eq_empty.mpr hsub]; exact empty_subset _⟩
  · refine Or.inr ⟨fun _ ↦ Z.val ∩ C, fun _ ↦ ⟨Z.property.1.inter hC, ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left, fun heq ↦ hsub (heq ▸ inter_subset_right)⟩⟩, ?_⟩
    rw [Set.sdiff_compl]; exact subset_iUnion (fun _ : ℕ ↦ Z.val ∩ C) 0

@[instance_reducible]
private def genericMeasurableSpace {X : Type*} [TopologicalSpace X]
    (Z : IrredClosed X) : MeasurableSpace X where
  MeasurableSet' E := genericP Z E ∨ genericP Z Eᶜ
  measurableSet_empty := Or.inr (by simpa using genericP_univ Z)
  measurableSet_compl s hs := by simpa [or_comm] using hs
  measurableSet_iUnion f hf := by
    by_cases h : ∃ i, genericP Z (f i)
    · obtain ⟨i, hi⟩ := h; exact Or.inl (genericP_mono (subset_iUnion f i) hi)
    · push Not at h
      exact Or.inr (by rw [compl_iUnion]; exact genericP_iInter fun i ↦ (hf i).resolve_left (h i))

private lemma genericP_or_compl_of_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (Z : IrredClosed X) {E : Set X} (hE : MeasurableSet E) :
    genericP Z E ∨ genericP Z Eᶜ := by
  have hle : borel X ≤ genericMeasurableSpace Z := by
    rw [borel_eq_generateFrom_isClosed (α := X)]
    exact MeasurableSpace.generateFrom_le fun C hC ↦ genericP_isClosed_or_compl Z hC
  exact hle E (BorelSpace.measurable_eq (α := X) ▸ hE)

private lemma genericP_not_and_compl {X : Type*} [TopologicalSpace X] {Z : IrredClosed X}
    (hZ : ¬ IsCountablyExhaustible Z) (E : Set X) : ¬ (genericP Z E ∧ genericP Z Eᶜ) := by
  rintro ⟨⟨F₁, hF₁, hcov₁⟩, ⟨F₂, hF₂, hcov₂⟩⟩
  refine hZ ⟨fun k ↦ F₁ k ∪ F₂ k, fun k ↦ ⟨(hF₁ k).1.union (hF₂ k).1,
    ssubset_iff_subset_ne.mpr ⟨union_subset (hF₁ k).2.subset (hF₂ k).2.subset, fun heq ↦ by
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp Z.property.2.isPreirreducible
          (F₁ k) (F₂ k) (hF₁ k).1 (hF₂ k).1 heq.symm.subset with h1 | h2
      · exact (hF₁ k).2.ne (Subset.antisymm (hF₁ k).2.subset h1)
      · exact (hF₂ k).2.ne (Subset.antisymm (hF₂ k).2.subset h2)⟩⟩, fun x hx ↦ ?_⟩
  by_cases hxE : x ∈ E
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov₂ ⟨hx, fun h ↦ h hxE⟩)
    exact mem_iUnion.mpr ⟨k, Or.inr hk⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov₁ ⟨hx, hxE⟩)
    exact mem_iUnion.mpr ⟨k, Or.inl hk⟩

private lemma genericMeasure_sigmaAdditive {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {Z : IrredClosed X} (hZ : ¬ IsCountablyExhaustible Z)
    ⦃f : ℕ → Set X⦄ (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (by classical exact if genericP Z (⋃ i, f i) then (1 : ℝ≥0∞) else 0) =
      ∑' i, (by classical exact if genericP Z (f i) then (1 : ℝ≥0∞) else 0) := by
  classical
  by_cases h : ∃ i₀, genericP Z (f i₀)
  · obtain ⟨i₀, hi₀⟩ := h
    have hunion : genericP Z (⋃ i, f i) := genericP_mono (subset_iUnion f i₀) hi₀
    have h1 : (if genericP Z (⋃ i, f i) then (1 : ℝ≥0∞) else 0) = 1 := by split_ifs; rfl
    have huniq : ∀ i, (if genericP Z (f i) then (1 : ℝ≥0∞) else 0) =
        if i = i₀ then 1 else 0 := fun i ↦ by
      split_ifs with hp heq heq
      · rfl
      · exact absurd ⟨hi₀, genericP_mono (hdisj heq).subset_compl_right hp⟩
          (genericP_not_and_compl hZ (f i₀))
      · exact absurd (heq ▸ hi₀) hp
      · rfl
    rw [h1]; simp_rw [huniq]; exact (tsum_ite_eq i₀ (fun _ ↦ (1 : ℝ≥0∞))).symm
  · push Not at h
    have hnot_union : ¬ genericP Z (⋃ i, f i) := fun hunion ↦
      genericP_not_and_compl hZ (⋃ i, f i) ⟨hunion, by
        rw [compl_iUnion]
        exact genericP_iInter fun i ↦
          (genericP_or_compl_of_measurableSet Z (hf i)).resolve_left (h i)⟩
    have h1 : (if genericP Z (⋃ i, f i) then (1 : ℝ≥0∞) else 0) = 0 := by split_ifs; rfl
    have h2 : ∀ i, (if genericP Z (f i) then (1 : ℝ≥0∞) else 0) = 0 := fun i ↦ by
      split_ifs with hi <;> [exact absurd hi (h i); rfl]
    rw [h1]; simp [h2]

private def genericMeasureAux {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (Z : IrredClosed X) (hZ : ¬ IsCountablyExhaustible Z) : Measure X := by
  classical
  exact Measure.ofMeasurable (fun E _ ↦ if genericP Z E then 1 else 0)
    (by split_ifs with hp <;> [exact absurd hp (fun ⟨F, hF, hcov⟩ ↦ hZ ⟨F, hF,
      by simpa using hcov⟩);
      rfl])
    (genericMeasure_sigmaAdditive hZ)

/-- The `{0, 1}`-valued generic Borel probability measure attached to a non-countably-exhaustible
irreducible closed set `Z` (and `0` if `Z` is countably exhaustible). -/
def genericMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (Z : IrredClosed X) : Measure X := by
  classical
  exact if h : IsCountablyExhaustible Z then 0 else genericMeasureAux Z h

/-- When `Z` is countably exhaustible, `genericMeasure Z = 0`. -/
theorem genericMeasure_of_isCountablyExhaustible {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {Z : IrredClosed X} (hZ : IsCountablyExhaustible Z) :
    genericMeasure Z = 0 := by
  classical
  have hdef : genericMeasure Z =
      if h : IsCountablyExhaustible Z then 0 else genericMeasureAux Z h := rfl
  rw [hdef, dite_eq_left_of_eq_true (eq_true hZ)]

/-- Evaluation of `genericMeasure Z` on a measurable set when `Z` is not countably exhaustible.
-/
theorem genericMeasure_apply_of_not_isCountablyExhaustible {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {Z : IrredClosed X} (hZ : ¬ IsCountablyExhaustible Z)
    {E : Set X} (hE : MeasurableSet E) :
    genericMeasure Z E =
      by classical exact if ∃ F : ℕ → Set X,
          (∀ k, IsClosed (F k) ∧ F k ⊂ Z.val) ∧ Z.val \ E ⊆ ⋃ k, F k
        then 1 else 0 := by
  classical
  have hdef : genericMeasure Z =
      if h : IsCountablyExhaustible Z then 0 else genericMeasureAux Z h := rfl
  rw [hdef, dite_eq_right_of_eq_false (eq_false hZ), genericMeasureAux,
    Measure.ofMeasurable_apply E hE]
  rfl

/-- On any closed set `F`, when `Z` is not countably exhaustible, `(genericMeasure Z).real F` equals
`1` if `Z ⊆ F` and `0` otherwise. -/
theorem genericMeasure_apply_isClosed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Z : IrredClosed X} (hZ : ¬ IsCountablyExhaustible Z)
    {F : Set X} (hF : IsClosed F) :
    (genericMeasure Z).real F = by classical exact if Z.val ⊆ F then 1 else 0 := by
  classical
  rw [measureReal_def, genericMeasure_apply_of_not_isCountablyExhaustible hZ hF.measurableSet]
  by_cases hsub : Z.val ⊆ F
  · have hp : ∃ F_1 : ℕ → Set X, (∀ k, IsClosed (F_1 k) ∧ F_1 k ⊂ Z.val) ∧ Z.val \ F ⊆ ⋃ k, F_1 k :=
      ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, empty_ssubset.mpr Z.property.2.nonempty⟩,
        by rw [Set.sdiff_eq_empty.mpr hsub]; exact empty_subset _⟩
    split_ifs; exact ENNReal.toReal_one
  · have hpc : genericP Z Fᶜ := ⟨fun _ ↦ Z.val ∩ F, fun _ ↦ ⟨Z.property.1.inter hF,
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦ hsub (heq ▸ inter_subset_right)⟩⟩,
      by rw [Set.sdiff_compl]; exact subset_iUnion (fun _ : ℕ ↦ Z.val ∩ F) 0⟩
    split_ifs with hp <;> [exact absurd ⟨hp, hpc⟩ (genericP_not_and_compl hZ F);
      exact ENNReal.toReal_zero]

/-- For every subset `E ⊆ X`, `genericMeasure Z E ≤ 1`. -/
theorem genericMeasure_apply_le_one {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (Z : IrredClosed X) (E : Set X) : genericMeasure Z E ≤ 1 := by
  classical
  refine (measure_mono (subset_univ E)).trans ?_
  by_cases hZ : IsCountablyExhaustible Z
  · rw [genericMeasure_of_isCountablyExhaustible hZ]; simp
  · rw [genericMeasure_apply_of_not_isCountablyExhaustible hZ MeasurableSet.univ]
    split_ifs with hp <;> [exact le_rfl; exact absurd (genericP_univ Z) hp]

/-- For every subset `E ⊆ X`, `(genericMeasure Z).real E ≤ 1`. -/
theorem genericMeasure_real_le_one {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (Z : IrredClosed X) (E : Set X) : (genericMeasure Z).real E ≤ 1 := by
  simpa [measureReal_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (genericMeasure_apply_le_one Z E)

/-- For every subset `E ⊆ X`, `0 ≤ (genericMeasure Z).real E`. -/
theorem genericMeasure_real_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (Z : IrredClosed X) (E : Set X) : 0 ≤ (genericMeasure Z).real E :=
  measureReal_nonneg

/-! ### 3. Measure Reconstruction on Noetherian Borel Spaces -/

/-- Canonical decomposition of a Borel measure `ρ` into generic measures on irreducible closed
subsets of `X`. -/
@[expose] def reconstructMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) : Measure X :=
  Measure.sum (fun Z : IrredClosed X ↦ ENNReal.ofReal (genericMass ρ Z) • genericMeasure Z)

/-- Definitional equation for `reconstructMeasure`. -/
theorem reconstructMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) :
    reconstructMeasure ρ =
      Measure.sum (fun Z : IrredClosed X ↦ ENNReal.ofReal (genericMass ρ Z) • genericMeasure Z) :=
  rfl

private lemma summable_genericMass_mul_genericMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] (E : Set X) :
    Summable (fun Z : IrredClosed X ↦ genericMass ρ Z * (genericMeasure Z).real E) :=
  Summable.of_nonneg_of_le (fun Z ↦ mul_nonneg (genericMass_nonneg ρ Z) measureReal_nonneg)
    (fun Z ↦ mul_le_of_le_one_right (genericMass_nonneg ρ Z) (genericMeasure_real_le_one Z E))
    (summable_genericMass ρ)

/-- Evaluation of `(reconstructMeasure ρ).real` on any measurable set `E`. -/
theorem reconstructMeasure_real_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {E : Set X} (hE : MeasurableSet E) :
    (reconstructMeasure ρ).real E =
      ∑' Z : IrredClosed X, genericMass ρ Z * (genericMeasure Z).real E := by
  rw [measureReal_def, reconstructMeasure_def, Measure.sum_apply _ hE]
  have hterm : ∀ Z : IrredClosed X,
      (ENNReal.ofReal (genericMass ρ Z) • genericMeasure Z) E =
        ENNReal.ofReal (genericMass ρ Z * (genericMeasure Z).real E) := fun Z ↦ by
    rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (genericMass_nonneg ρ Z),
      measureReal_def, ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (genericMeasure_apply_le_one Z E))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun Z ↦ mul_nonneg (genericMass_nonneg ρ Z) measureReal_nonneg)
    (summable_genericMass_mul_genericMeasure ρ E)]
  exact ENNReal.toReal_ofReal
    (tsum_nonneg fun Z ↦ mul_nonneg (genericMass_nonneg ρ Z) measureReal_nonneg)

private lemma isFiniteMeasure_reconstructMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (reconstructMeasure ρ) := by
  refine ⟨?_⟩
  rw [reconstructMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hle : ∀ Z : IrredClosed X,
      (ENNReal.ofReal (genericMass ρ Z) • genericMeasure Z) Set.univ ≤
        ENNReal.ofReal (genericMass ρ Z) := fun Z ↦ by
    rw [smul_apply, smul_eq_mul]
    simpa using mul_le_mul' (le_rfl : ENNReal.ofReal (genericMass ρ Z) ≤ _)
      (genericMeasure_apply_le_one Z Set.univ)
  exact (tsum_le_tsum hle).trans_lt (summable_genericMass ρ).tsum_ofReal_lt_top

/-- Evaluation of `(reconstructMeasure ρ).real` on any closed set `F`. -/
theorem reconstructMeasure_real_isClosed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {F : Set X} (hF : IsClosed F) :
    (reconstructMeasure ρ).real F =
      by classical exact ∑' Z : IrredClosed X, if Z.val ⊆ F then genericMass ρ Z else 0 := by
  classical
  rw [reconstructMeasure_real_apply ρ hF.measurableSet]
  congr 1; ext Z
  by_cases hZ : IsCountablyExhaustible Z
  · rw [genericMass_eq_zero_of_isCountablyExhaustible ρ hZ, zero_mul]; split_ifs <;> rfl
  · rw [genericMeasure_apply_isClosed hZ hF]; split_ifs <;> simp

private lemma summable_genericMass_ite {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    (P : IrredClosed X → Prop) [DecidablePred P] :
    Summable (fun Z : IrredClosed X ↦ if P Z then genericMass ρ Z else 0) :=
  Summable.of_nonneg_of_le (fun Z ↦ by split_ifs <;> [exact genericMass_nonneg ρ Z; exact le_rfl])
    (fun Z ↦ by split_ifs <;> [exact le_rfl; exact genericMass_nonneg ρ Z])
    (summable_genericMass ρ)

private lemma reconstructMeasure_real_closeds {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (F : Closeds X) :
    (reconstructMeasure ρ).real F.carrier = ρ.real F.carrier := by
  classical
  have : IsFiniteMeasure (reconstructMeasure ρ) := isFiniteMeasure_reconstructMeasure ρ
  induction F using WellFoundedLT.induction with
  | ind F ih =>
    by_cases hne : F.carrier = ∅
    · rw [hne, measureReal_empty, measureReal_empty]
    · have hne' : F.carrier.Nonempty := ne_empty_iff_nonempty.mp hne
      by_cases hirr : IsIrreducible F.carrier
      · let Z₀ : IrredClosed X := ⟨F.carrier, F.isClosed', hirr⟩
        have hsplit : (reconstructMeasure ρ).real F.carrier =
            genericMass ρ Z₀ +
              ∑' Z : IrredClosed X, if Z.val ⊂ F.carrier then genericMass ρ Z else 0 := by
          rw [reconstructMeasure_real_isClosed ρ F.isClosed']
          have hdecomp : ∀ Z : IrredClosed X,
              (if Z.val ⊆ F.carrier then genericMass ρ Z else 0) =
                (if Z = Z₀ then genericMass ρ Z else 0) +
                  (if Z.val ⊂ F.carrier then genericMass ρ Z else 0) := fun Z ↦ by
            by_cases hZ : Z = Z₀
            · subst hZ; simp [Z₀]
            · by_cases hsub : Z.val ⊆ F.carrier
              · have hss : Z.val ⊂ F.carrier :=
                ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hZ (Subtype.ext h)⟩
                simp only [hsub, ↓reduceIte, hZ, hss, zero_add]
              · have hnss : ¬ (Z.val ⊂ F.carrier) := fun h ↦ hsub h.subset
                simp only [hsub, ↓reduceIte, hZ, hnss, add_zero]
          simp_rw [hdecomp]
          rw [Summable.tsum_add (summable_genericMass_ite ρ (fun Z ↦ Z = Z₀))
            (summable_genericMass_ite ρ (fun Z ↦ Z.val ⊂ F.carrier)),
              tsum_ite_eq Z₀ (genericMass ρ)]
        let T : Set ℝ := {r : ℝ | ∃ G : Set X, IsClosed G ∧ G ⊂ F.carrier ∧ r = ρ.real G}
        have hT_ne : T.Nonempty := ⟨ρ.real ∅, ∅, isClosed_empty, empty_ssubset.mpr hne', rfl⟩
        have hT_bdd : BddAbove T :=
          ⟨ρ.real F.carrier, by rintro r ⟨G, _, hGF, rfl⟩; exact measureReal_mono hGF.subset⟩
        have hmass_eq : genericMass ρ Z₀ = ρ.real F.carrier - sSup T := by
          rw [genericMass_def]
          have hset : {r : ℝ | ∃ G : Set X, IsClosed G ∧ G ⊂ Z₀.val ∧ r = ρ.real (Z₀.val \ G)} =
              (fun r ↦ ρ.real F.carrier - r) '' T := by
            ext r; simp only [T, Z₀, mem_ofPred_eq, mem_image]
            exact ⟨fun ⟨G, hGc, hGF, hr⟩ ↦ ⟨ρ.real G, ⟨G, hGc, hGF, rfl⟩,
              (measureReal_sdiff (μ := ρ) hGF.subset hGc.measurableSet).symm.trans hr.symm⟩,
              fun ⟨_, ⟨G, hGc, hGF, rfl⟩, hr⟩ ↦
              ⟨G, hGc, hGF, hr.symm.trans (measureReal_sdiff (μ :=
                ρ) hGF.subset hGc.measurableSet).symm⟩⟩
          rw [hset]
          refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hT_ne.image _)
            (by rintro _ ⟨r, hr,
              rfl⟩; exact sub_le_sub_left (le_csSup hT_bdd hr) (ρ.real F.carrier))
            (fun w hw ↦ by
              obtain ⟨r, hrT, hr_gt⟩ := exists_lt_of_lt_csSup hT_ne (sub_lt_comm.mp hw)
              exact ⟨ρ.real F.carrier - r, mem_image_of_mem _ hrT, sub_lt_comm.mp hr_gt⟩)
        have hsum_eq : (∑' Z : IrredClosed X, if Z.val ⊂ F.carrier then genericMass ρ Z else 0) =
            sSup T := by
          refine le_antisymm ?_ ?_
          · refine Real.tsum_le_of_sum_le
              (fun Z ↦ by split_ifs <;> [exact genericMass_nonneg ρ Z; exact le_rfl]) fun s ↦ ?_
            let s₀ := s.filter (fun Z ↦ Z.val ⊂ F.carrier)
            rw [← Finset.sum_filter]
            let U : Set X := ⋃ Z ∈ s₀, Z.val
            have hUc : IsClosed U := s₀.finite_toSet.isClosed_biUnion fun Z _ ↦ Z.property.1
            have hUss : U ⊂ F.carrier := ssubset_iff_subset_ne.mpr
              ⟨iUnion₂_subset fun Z hZ ↦ (Finset.mem_filter.mp hZ).2.subset, fun heq ↦ by
                obtain ⟨Z, hZs₀, hFZ⟩ := isIrreducible_subset_biUnion_of_isClosed hirr
                  (fun Z _ ↦ Z.property.1) heq.symm.subset
                exact (Finset.mem_filter.mp hZs₀).2.ne
                  (Subset.antisymm (Finset.mem_filter.mp hZs₀).2.subset hFZ)⟩
            have hih := ih ⟨U, hUc⟩ (SetLike.coe_ssubset_coe.mp hUss)
            rw [reconstructMeasure_real_isClosed ρ hUc] at hih
            have hsub_U : ∀ Z ∈ s₀, Z.val ⊆ U := fun Z hZ ↦
              subset_biUnion_of_mem (u := fun W : IrredClosed X ↦ W.val) hZ
            have hsum_U : ∑ Z ∈ s₀, genericMass ρ Z ≤ ρ.real U := by
              rw [← hih]
              simpa [Finset.sum_ite_of_true hsub_U] using
                (summable_genericMass_ite ρ (fun Z ↦ Z.val ⊆ U)).sum_le_tsum s₀
                  (fun Z _ ↦ by split_ifs <;> [exact genericMass_nonneg ρ Z; exact le_rfl])
            exact hsum_U.trans (le_csSup hT_bdd ⟨U, hUc, hUss, rfl⟩)
          · refine csSup_le hT_ne ?_
            rintro _ ⟨G, hGc, hGF, rfl⟩
            have hih := ih ⟨G, hGc⟩ (SetLike.coe_ssubset_coe.mp hGF)
            rw [reconstructMeasure_real_isClosed ρ hGc] at hih
            rw [← hih]
            refine Summable.tsum_le_tsum (fun Z ↦ ?_)
              (summable_genericMass_ite ρ (fun Z ↦ Z.val ⊆ G))
              (summable_genericMass_ite ρ (fun Z ↦ Z.val ⊂ F.carrier))
            by_cases hZG : Z.val ⊆ G
            · simp only [hZG, ↓reduceIte, hZG.trans_ssubset hGF, le_rfl]
            · simp only [hZG, ↓reduceIte]
              split_ifs <;> [exact genericMass_nonneg ρ Z; exact le_rfl]
        linarith
      · have hnot_pre : ¬ IsPreirreducible F.carrier := fun hpre ↦ hirr ⟨hne', hpre⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed] at hnot_pre
        push Not at hnot_pre
        obtain ⟨G₁, G₂, hG₁c, hG₂c, hFsub, hn1, hn2⟩ := hnot_pre
        let K₁ : Closeds X := ⟨F.carrier ∩ G₁, F.isClosed'.inter hG₁c⟩
        let K₂ : Closeds X := ⟨F.carrier ∩ G₂, F.isClosed'.inter hG₂c⟩
        let K₁₂ : Closeds X := ⟨K₁.carrier ∩ K₂.carrier, K₁.isClosed'.inter K₂.isClosed'⟩
        have hK₁_lt : K₁ < F := SetLike.coe_ssubset_coe.mp (ssubset_iff_subset_ne.mpr
          ⟨inter_subset_left, fun h ↦ hn1 fun x hx ↦ (Set.ext_iff.mp h x |>.mpr hx).2⟩)
        have hK₂_lt : K₂ < F := SetLike.coe_ssubset_coe.mp (ssubset_iff_subset_ne.mpr
          ⟨inter_subset_left, fun h ↦ hn2 fun x hx ↦ (Set.ext_iff.mp h x |>.mpr hx).2⟩)
        have hK₁₂_lt : K₁₂ < F :=
          lt_of_le_of_lt (SetLike.coe_subset_coe.mp inter_subset_left) hK₁_lt
        have hunion : K₁.carrier ∪ K₂.carrier = F.carrier := by
          rw [← inter_union_distrib_left]; exact inter_eq_left.mpr hFsub
        have hm1 := measureReal_union_add_inter (μ := reconstructMeasure ρ) (s := K₁.carrier)
          K₂.isClosed'.measurableSet
        have hm2 := measureReal_union_add_inter (μ := ρ) (s :=
          K₁.carrier) K₂.isClosed'.measurableSet
        rw [hunion] at hm1 hm2
        linarith [ih K₁ hK₁_lt, ih K₂ hK₂_lt, ih K₁₂ hK₁₂_lt]

/-- Every finite Borel measure `ρ` on a Noetherian space equals `reconstructMeasure ρ`. -/
theorem reconstructMeasure_eq_self {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] : reconstructMeasure ρ = ρ := by
  have : IsFiniteMeasure (reconstructMeasure ρ) := isFiniteMeasure_reconstructMeasure ρ
  have hcl : ∀ F : Set X, IsClosed F → reconstructMeasure ρ F = ρ F := fun F hF ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (reconstructMeasure ρ) F),
      ← ENNReal.ofReal_toReal (measure_ne_top ρ F), ← measureReal_def, ← measureReal_def,
      reconstructMeasure_real_closeds ρ ⟨F, hF⟩]
  exact ext_of_generate_finite {F : Set X | IsClosed F}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed hcl (hcl Set.univ isClosed_univ)

/-- For every finite Borel measure `ρ` on a Noetherian space,
`∑' Z : IrredClosed X, genericMass ρ Z = ρ.real Set.univ`. -/
theorem tsum_genericMass_eq_univ {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] :
    ∑' Z : IrredClosed X, genericMass ρ Z = ρ.real Set.univ := by
  have h := congrArg (fun m : Measure X ↦ m.real Set.univ) (reconstructMeasure_eq_self ρ)
  rw [reconstructMeasure_real_isClosed ρ isClosed_univ] at h
  simpa using h

/-! ### 4. Total Variation Convergence from Closed-Set Convergence -/

private lemma abs_measureReal_sub_le_sSup {X : Type*} [MeasurableSpace X]
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {P : Set X → Prop} {F : Set X} (hF : P F) :
    |ν.real F - μ.real F| ≤ sSup {r : ℝ | ∃ G : Set X, P G ∧ r = |ν.real G - μ.real G|} := by
  refine le_csSup ⟨ν.real Set.univ + μ.real Set.univ, ?_⟩ ⟨F, hF, rfl⟩
  rintro r ⟨G, _, rfl⟩
  have h1 := measureReal_mono (μ := ν) (subset_univ G)
  have h2 := measureReal_mono (μ := μ) (subset_univ G)
  have hnn1 : 0 ≤ ν.real G := measureReal_nonneg
  have hnn2 : 0 ≤ μ.real G := measureReal_nonneg
  have habs := (abs_sub_le (ν.real G) 0 (μ.real G)).trans_eq
    (by rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn1, abs_of_nonneg hnn2])
  linarith

private lemma abs_genericMass_sub_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (Z : IrredClosed X) :
    |genericMass ν Z - genericMass μ Z| ≤
      2 * sSup {r : ℝ | ∃ F : Set X, IsClosed F ∧ r = |ν.real F - μ.real F|} := by
  set ε := sSup {r : ℝ | ∃ F : Set X, IsClosed F ∧ r = |ν.real F - μ.real F|}
  have hle_dir : ∀ (ρ₁ ρ₂ : Measure X) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      (∀ F : Set X, IsClosed F → |ρ₁.real F - ρ₂.real F| ≤ ε) →
      genericMass ρ₁ Z ≤ genericMass ρ₂ Z + 2 * ε := by
    intro ρ₁ ρ₂ _ _ hbound
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨ρ₂.real (Z.val \ ∅), ∅, isClosed_empty,
      empty_ssubset.mpr Z.property.2.nonempty,
      rfl⟩ ?_
    rintro r ⟨F, hFc, hFZ, rfl⟩
    have hZ₁ := abs_le.mp (hbound Z.val Z.property.1)
    have hF₁ := abs_le.mp (hbound F hFc)
    have hdiff₁ := measureReal_sdiff (μ := ρ₁) hFZ.subset hFc.measurableSet
    have hdiff₂ := measureReal_sdiff (μ := ρ₂) hFZ.subset hFc.measurableSet
    have hm₁ := genericMass_le ρ₁ Z hFc hFZ
    linarith
  have h1 := hle_dir ν μ fun F hF ↦ abs_measureReal_sub_le_sSup ν μ hF
  have h2 := hle_dir μ ν fun F hF ↦ by rw [abs_sub_comm]; exact abs_measureReal_sub_le_sSup ν μ hF
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma scheffe_tsum_abs_sub {ι : Type*} {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (hf_nn : ∀ n i, 0 ≤ f n i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf_sum : ∀ n, Summable (f n)) (hg_sum : Summable g)
    (hpt : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)))
    (htot : Tendsto (fun n ↦ ∑' i, f n i) atTop (𝓝 (∑' i, g i))) :
    Tendsto (fun n ↦ ∑' i, |f n i - g i|) atTop (𝓝 0) := by
  let h : ℕ → ι → ℝ := fun n i ↦ max (g i - f n i) 0
  have hh_bound : ∀ n i, ‖h n i‖ ≤ g i := fun n i ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self (g i) (hf_nn n i)) (hg_nn i)
  have hh_sum_tend : Tendsto (fun n ↦ ∑' i, h n i) atTop (𝓝 0) :=
    (le_antisymm (Real.tsum_le_of_sum_le (fun _ ↦ le_rfl) (fun _ ↦ by simp))
      (tsum_nonneg fun _ ↦ le_rfl) : ∑' _ : ι, (0 : ℝ) = 0) ▸
      tendsto_tsum_of_dominated_convergence hg_sum (fun i ↦ by
        simpa [h] using Tendsto.max ((tendsto_const_nhds (x := g i)).sub (hpt i))
          (tendsto_const_nhds (x := (0 : ℝ)))) (Eventually.of_forall hh_bound)
  have hsum_eq : ∀ n, (∑' i, |f n i - g i|) =
      ((∑' i, f n i) - ∑' i, g i) + 2 * ∑' i, h n i := fun n ↦ by
    have hid : ∀ i, |f n i - g i| = (f n i - g i) + 2 * h n i := fun i ↦ by
      dsimp only [h]
      rcases le_total (f n i) (g i) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    have hh_summable : Summable (fun i ↦ (2 : ℝ) * h n i) :=
      Summable.mul_left 2 (Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        (fun i ↦ max_le (sub_le_self (g i) (hf_nn n i)) (hg_nn i)) hg_sum)
    simp_rw [hid]
    rw [Summable.tsum_add ((hf_sum n).sub hg_sum) hh_summable,
      Summable.tsum_sub (hf_sum n) hg_sum, tsum_mul_left]
  simp_rw [hsum_eq]
  have hlim : Tendsto (fun n ↦ ((∑' i, f n i) - ∑' i, g i) + 2 * ∑' i, h n i) atTop
      (𝓝 ((∑' i, g i - ∑' i, g i) + 2 * 0)) :=
    (htot.sub tendsto_const_nhds).add (hh_sum_tend.const_mul 2)
  simpa using hlim

/-- Uniform convergence of finite Borel measures on closed sets on a Noetherian topological space
implies convergence in total variation distance. -/
theorem tendsto_tvDist_of_tendsto_sSup_isClosed
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hclosed : Tendsto (fun n ↦ sSup {r : ℝ | ∃ F : Set X, IsClosed F ∧
      r = |(ν n).real F - μ.real F|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ MeasureTheory.tvDist (ν n) μ) atTop (𝓝 0) := by
  have hpt : ∀ Z : IrredClosed X,
      Tendsto (fun n ↦ genericMass (ν n) Z) atTop (𝓝 (genericMass μ Z)) := fun Z ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hclosed.const_mul 2) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ by
        simpa [Real.norm_eq_abs] using abs_genericMass_sub_le (ν n) μ Z)
  have htot : Tendsto (fun n ↦ ∑' Z : IrredClosed X, genericMass (ν n) Z) atTop
      (𝓝 (∑' Z : IrredClosed X, genericMass μ Z)) := by
    simp_rw [tsum_genericMass_eq_univ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hclosed
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ by
        simpa [Real.norm_eq_abs] using abs_measureReal_sub_le_sSup (ν n) μ isClosed_univ)
  have hscheffe := scheffe_tsum_abs_sub (fun n Z ↦ genericMass_nonneg (ν n) Z)
    (fun Z ↦ genericMass_nonneg μ Z) (fun n ↦ summable_genericMass (ν n))
    (summable_genericMass μ) hpt htot
  have htv_le : ∀ n, MeasureTheory.tvDist (ν n) μ ≤
      2 * ∑' Z : IrredClosed X, |genericMass (ν n) Z - genericMass μ Z| := by
    intro n
    set c := ∑' Z : IrredClosed X, |genericMass (ν n) Z - genericMass μ Z|
    have hc_nn : 0 ≤ c := tsum_nonneg fun _ ↦ abs_nonneg _
    have hdiff_sum : Summable (fun Z : IrredClosed X ↦
        |genericMass (ν n) Z - genericMass μ Z|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun Z ↦ (abs_sub _ _).trans (by
        rw [abs_of_nonneg (genericMass_nonneg (ν n) Z), abs_of_nonneg (genericMass_nonneg μ Z)]))
        ((summable_genericMass (ν n)).add (summable_genericMass μ))
    have hevent : ∀ E : Set X, MeasurableSet E → |(ν n).real E - μ.real E| ≤ c := by
      intro E hE
      rw [← reconstructMeasure_eq_self (ν n), ← reconstructMeasure_eq_self μ,
        reconstructMeasure_real_apply (ν n) hE, reconstructMeasure_real_apply μ hE,
        ← Summable.tsum_sub (summable_genericMass_mul_genericMeasure (ν n) E)
          (summable_genericMass_mul_genericMeasure μ E)]
      have hterm_le : ∀ Z : IrredClosed X,
          ‖(genericMass (ν n) Z - genericMass μ Z) * (genericMeasure Z).real E‖ ≤
            |genericMass (ν n) Z - genericMass μ Z| := fun Z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (genericMeasure_real_nonneg Z E)]
        exact mul_le_of_le_one_right (abs_nonneg _) (genericMeasure_real_le_one Z E)
      have hterm_sum : Summable (fun Z : IrredClosed X ↦
          ‖(genericMass (ν n) Z - genericMass μ Z) * (genericMeasure Z).real E‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdiff_sum
      simp_rw [← sub_mul]
      exact (norm_tsum_le_tsum_norm hterm_sum).trans
        (Summable.tsum_le_tsum hterm_le hterm_sum hdiff_sum)
    have hle_enn : ∀ (ρ₁ ρ₂ : Measure X) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
        {E : Set X}, ρ₁.real E ≤ ρ₂.real E + c → ρ₁ E ≤ ρ₂ E + ENNReal.ofReal c := by
      intro ρ₁ ρ₂ _ _ E hle
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ₁ E),
        ← ENNReal.ofReal_toReal (measure_ne_top ρ₂ E), ← measureReal_def, ← measureReal_def,
        ← ENNReal.ofReal_add measureReal_nonneg hc_nn]
      exact ENNReal.ofReal_le_ofReal hle
    have h_etv := etvDist_le_of_forall_le_add
      (fun E hE ↦ hle_enn (ν n) μ (by linarith [(abs_le.mp (hevent E hE)).2]))
      (fun E hE ↦ hle_enn μ (ν n) (by linarith [(abs_le.mp (hevent E hE)).1]))
    have h_tv : MeasureTheory.tvDist (ν n) μ ≤ (ENNReal.ofReal c + ENNReal.ofReal c).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h_etv
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc_nn, ← two_mul] at h_tv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hscheffe.const_mul 2) (Eventually.of_forall fun _ ↦ tvDist_nonneg)
    (Eventually.of_forall htv_le)

end TopologicalSpace.NoetherianSpace

end
