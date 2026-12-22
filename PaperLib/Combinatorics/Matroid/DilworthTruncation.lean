module

public import PaperLib.Combinatorics.Matroid.Intersection
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Intersecting Submodular Functions, Dunstan Truncation, Edmonds' Matroid, and Dilworth Truncation

Intersecting submodular set functions on finite ground sets, Dunstan's partition truncation,
Edmonds' matroid induced by a monotone intersecting submodular function, Dilworth truncation, the
Pym–Perfect matroid union identity (with sharpness witness), and the independent union
closure-exchange lemma.

## Main declarations
- `Matroid.IsSubmodularOn`, `Matroid.IsIntersectingSubmodularOn`, `Matroid.IsSubpartition`,
  `Matroid.IsPartition`, `Matroid.isSubmodularOn_of_tauCeti`, and separation witnesses.
- `Matroid.partitionTrunc`, `Matroid.isLeast_partitionTrunc`, `Matroid.partitionTrunc_mono`,
  `Matroid.partitionTrunc_eq_self`, `Matroid.partitionTrunc_map`,
  `Matroid.IsIntersectingSubmodularOn.isSubmodularOn_partitionTrunc` (Dunstan's theorem).
- `Matroid.subpartitionRank`, `Matroid.ofIntersectingSubmodular`,
  `Matroid.ofIntersectingSubmodular_indep_iff`, `Matroid.ofIntersectingSubmodular_rk_eq_self`,
  `Matroid.ofIntersectingSubmodular_partitionTrunc_eq`,
  `Matroid.ofIntersectingSubmodular_mapEmbedding`, `Matroid.dilworthTrunc`,
  `Matroid.dilworthTrunc_indep_iff`, `Matroid.dilworthTrunc_rk_eq_partitionTrunc`.
- `Matroid.ofIntersectingSubmodular_add_eq_matroidUnion` (Pym–Perfect theorem),
  `Matroid.exists_ofIntersectingSubmodular_add_ne_matroidUnion` (sharpness counterexample), and
  `Matroid.Indep.union_indep_of_disjoint_of_subset_closure`.
-/

@[expose] public section

open Set Function
open scoped BigOperators

namespace Matroid

/-! ### 1. Intersecting Submodularity, Subpartitions, and Partitions -/

section SubmodularPartition
variable {α β : Type*} [DecidableEq α]

/-- `f : Finset α → ℤ` is **submodular on `E`** if `f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y` on `E`. -/
def IsSubmodularOn (f : Finset α → ℤ) (E : Finset α) : Prop :=
  ∀ ⦃X⦄, X ⊆ E → ∀ ⦃Y⦄, Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

/-- Unfolded characterization of `Matroid.IsSubmodularOn`. -/
lemma isSubmodularOn_def (f : Finset α → ℤ) (E : Finset α) :
    IsSubmodularOn f E ↔ ∀ ⦃X⦄, X ⊆ E → ∀ ⦃Y⦄, Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y := Iff.rfl

/-- `f : Finset α → ℤ` is **intersecting submodular on `E`** if `f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y`
for all `X, Y ⊆ E` with `(X ∩ Y).Nonempty`. -/
def IsIntersectingSubmodularOn (f : Finset α → ℤ) (E : Finset α) : Prop :=
  ∀ ⦃X⦄, X ⊆ E → ∀ ⦃Y⦄, Y ⊆ E → (X ∩ Y).Nonempty → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

/-- Unfolded characterization of `Matroid.IsIntersectingSubmodularOn`. -/
lemma isIntersectingSubmodularOn_def (f : Finset α → ℤ) (E : Finset α) :
    IsIntersectingSubmodularOn f E ↔
      ∀ ⦃X⦄, X ⊆ E → ∀ ⦃Y⦄, Y ⊆ E → (X ∩ Y).Nonempty → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y := Iff.rfl

/-- Every `TauCeti.IsSubmodular` function on `Finset α` is submodular on every finite set `E`. -/
lemma isSubmodularOn_of_tauCeti {f : Finset α → ℤ} (hf : TauCeti.IsSubmodular f) (E : Finset α) :
    IsSubmodularOn f E := fun X _ Y _ ↦ by simpa [add_comm] using hf.apply X Y

/-- Submodularity on `E` implies intersecting submodularity on `E`. -/
lemma IsSubmodularOn.isIntersectingSubmodularOn {f : Finset α → ℤ} {E : Finset α}
    (hf : IsSubmodularOn f E) : IsIntersectingSubmodularOn f E := fun _ hX _ hY _ ↦ hf hX hY

lemma IsSubmodularOn.add {f g : Finset α → ℤ} {E : Finset α} (hf : IsSubmodularOn f E)
    (hg : IsSubmodularOn g E) : IsSubmodularOn (fun X ↦ f X + g X) E := fun _ hX _ hY ↦ by
  have := hf hX hY; have := hg hX hY; dsimp only; omega

lemma IsIntersectingSubmodularOn.add {f g : Finset α → ℤ} {E : Finset α}
    (hf : IsIntersectingSubmodularOn f E) (hg : IsIntersectingSubmodularOn g E) :
    IsIntersectingSubmodularOn (fun X ↦ f X + g X) E := fun _ hX _ hY hne ↦ by
  have := hf hX hY hne; have := hg hX hY hne; dsimp only; omega

lemma IsIntersectingSubmodularOn.sub_const {f : Finset α → ℤ} {E : Finset α}
    (hf : IsIntersectingSubmodularOn f E) (c : ℤ) :
    IsIntersectingSubmodularOn (fun X ↦ f X - c) E := fun _ hX _ hY hne ↦ by
  have := hf hX hY hne; dsimp only; omega

lemma IsIntersectingSubmodularOn.comp_map [DecidableEq β] {f : Finset β → ℤ} {E : Finset α}
    (e : α ↪ β) (hf : IsIntersectingSubmodularOn f (E.map e)) :
    IsIntersectingSubmodularOn (fun X ↦ f (X.map e)) E := fun _ hX _ hY hne ↦ by
  simpa [Finset.map_inter, Finset.map_union] using hf (Finset.map_subset_map.mpr hX)
    (Finset.map_subset_map.mpr hY) (by simpa [Finset.map_inter] using hne.map (f := e))

/-- `P : Finset (Finset α)` is a **subpartition** of `A`: nonempty pairwise-disjoint subsets. -/
def IsSubpartition (P : Finset (Finset α)) (A : Finset α) : Prop :=
  (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id ⊆ A

/-- Unfolded characterization of `Matroid.IsSubpartition`. -/
lemma isSubpartition_def (P : Finset (Finset α)) (A : Finset α) :
    IsSubpartition P A ↔
      (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id ⊆ A := Iff.rfl

lemma IsSubpartition.subset_of_mem {P : Finset (Finset α)} {A X : Finset α}
    (hP : IsSubpartition P A) (hX : X ∈ P) : X ⊆ A :=
  (Finset.subset_biUnion_of_mem id hX).trans hP.2.2

@[simp] lemma isSubpartition_empty (A : Finset α) : IsSubpartition ∅ A :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp, by simp⟩

lemma IsSubpartition.mono {P : Finset (Finset α)} {A B : Finset α} (hP : IsSubpartition P A)
    (hAB : A ⊆ B) : IsSubpartition P B := ⟨hP.1, hP.2.1, hP.2.2.trans hAB⟩

lemma isSubpartition_singleton {X A : Finset α} (hX : X.Nonempty) (hXA : X ⊆ A) :
    IsSubpartition {X} A := ⟨fun _ hY ↦ (Finset.mem_singleton.mp hY) ▸ hX, by simp, by simpa⟩

lemma IsSubpartition.card_biUnion {P : Finset (Finset α)} {A : Finset α}
    (hP : IsSubpartition P A) : (P.biUnion id).card = ∑ X ∈ P, X.card := Finset.card_biUnion hP.2.1

/-- `P : Finset (Finset α)` is a **partition** of `A`: nonempty disjoint blocks covering `A`. -/
def IsPartition (P : Finset (Finset α)) (A : Finset α) : Prop :=
  (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = A

/-- Unfolded characterization of `Matroid.IsPartition`. -/
lemma isPartition_def (P : Finset (Finset α)) (A : Finset α) :
    IsPartition P A ↔
      (∀ X ∈ P, X.Nonempty) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = A := Iff.rfl

lemma IsPartition.isSubpartition {P : Finset (Finset α)} {A : Finset α} (hP : IsPartition P A) :
    IsSubpartition P A := ⟨hP.1, hP.2.1, hP.2.2.subset⟩

@[simp] lemma isPartition_empty_iff {P : Finset (Finset α)} : IsPartition P ∅ ↔ P = ∅ :=
  ⟨fun hP ↦ Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
    obtain ⟨a, ha⟩ := hP.1 X hX
    exact Finset.notMem_empty a (hP.2.2 ▸ Finset.mem_biUnion.mpr ⟨X, hX, ha⟩),
   fun h ↦ h ▸ ⟨by simp, by simp, by simp⟩⟩

@[simp] lemma isPartition_singleton_iff {P : Finset (Finset α)} {a : α} :
    IsPartition P {a} ↔ P = {{a}} := by
  refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ ⟨by simp, by simp, by simp⟩⟩
  have hsub : ∀ Y ∈ P, Y = {a} := fun Y hY ↦ by
    obtain ⟨b, hbY⟩ := hP.1 Y hY
    exact Finset.Subset.antisymm (hP.isSubpartition.subset_of_mem hY)
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_singleton.mp (hP.isSubpartition.subset_of_mem hY hbY) ▸ hbY))
  obtain ⟨X, hXP, _⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ Finset.mem_singleton_self a)
  ext Y; exact ⟨fun hY ↦ Finset.mem_singleton.mpr (hsub Y hY),
    fun hY ↦ Finset.mem_singleton.mp hY ▸ hsub X hXP ▸ hXP⟩

lemma isPartition_singletons (A : Finset α) : IsPartition (A.image ({·})) A := by
  refine ⟨fun _ hX ↦ ?_, fun _ hX _ hY hXY ↦ ?_, by ext a; simp⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hX; exact Finset.singleton_nonempty a
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hY
    exact Finset.disjoint_singleton.mpr fun hab ↦ hXY (congrArg _ hab)

lemma isPartition_of_nonempty {A : Finset α} (hA : A.Nonempty) : IsPartition {A} A :=
  ⟨fun _ hX ↦ (Finset.mem_singleton.mp hX) ▸ hA, by simp, by simp⟩
end SubmodularPartition

section SubmodularPartitionWitnesses

/-- Separation witness on `[Nontrivial α]`: intersecting submodular does not imply submodular. -/
theorem exists_isIntersectingSubmodularOn_not_isSubmodularOn (α : Type*) [DecidableEq α]
    [Nontrivial α] : ∃ (E : Finset α) (f : Finset α → ℤ),
      E.Nonempty ∧ IsIntersectingSubmodularOn f E ∧ ¬ IsSubmodularOn f E := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Finset α := {a, b}; let f : Finset α → ℤ := fun X ↦ if a ∈ X ∧ b ∈ X then 1 else 0
  refine ⟨E, f, ⟨a, by simp [E]⟩, fun X hX Y hY ⟨c, hc⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · have hca : c = a ∨ c = b := by simpa [E] using hX (Finset.mem_inter.mp hc).1
    have hcX := (Finset.mem_inter.mp hc).1; have hcY := (Finset.mem_inter.mp hc).2
    rcases hca with hca | hcb
    · have haX : a ∈ X := hca ▸ hcX; have haY : a ∈ Y := hca ▸ hcY
      by_cases hbX : b ∈ X <;> by_cases hbY : b ∈ Y <;>
        simp [f, Finset.mem_inter, Finset.mem_union, haX, haY, hbX, hbY]
    · have hbX : b ∈ X := hcb ▸ hcX; have hbY : b ∈ Y := hcb ▸ hcY
      by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;>
        simp [f, Finset.mem_inter, Finset.mem_union, haX, haY, hbX, hbY]
  · have h := hsub (X := {a}) (by simp [E]) (Y := {b}) (by simp [E])
    rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hab),
      show ({a} : Finset α) ∪ {b} = {a, b} from rfl] at h
    simp only [f, Finset.notMem_empty, false_and, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, and_self, hab, hab.symm, and_false] at h; omega

/-- Non-tautology witness for `IsIntersectingSubmodularOn` on `Fin 3`. -/
theorem exists_not_isIntersectingSubmodularOn :
    ∃ (E : Finset (Fin 3)) (f : Finset (Fin 3) → ℤ),
      E.Nonempty ∧ ¬ IsIntersectingSubmodularOn f E := by
  let f : Finset (Fin 3) → ℤ := fun X ↦ if X = Finset.univ then 1 else 0
  exact ⟨Finset.univ, f, Finset.univ_nonempty, fun hsub ↦
    (by decide : ¬ (f ({0, 1} ∩ {1, 2}) + f ({0, 1} ∪ {1, 2}) ≤ f {0, 1} + f {1, 2}))
      (hsub (X := {0, 1}) (Finset.subset_univ _) (Y := {1, 2}) (Finset.subset_univ _)
        ⟨1, by decide⟩)⟩

/-- Separation witness for `IsSubpartition` vs `IsPartition` on any `[Nontrivial α]`. -/
theorem exists_isSubpartition_not_isPartition (α : Type*) [DecidableEq α] [Nontrivial α] :
    ∃ (A : Finset α) (P : Finset (Finset α)), IsSubpartition P A ∧ ¬ IsPartition P A := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨{a, b}, {{a}}, isSubpartition_singleton (Finset.singleton_nonempty a) (by simp),
    fun hP ↦ ?_⟩
  have hb : b ∈ ({{a}} : Finset (Finset α)).biUnion id := by rw [hP.2.2]; simp
  simp [hab.symm] at hb

/-- Non-tautology witness for `IsSubpartition` on any `[Nontrivial α]`. -/
theorem exists_not_isSubpartition (α : Type*) [DecidableEq α] [Nontrivial α] :
    ∃ (A : Finset α) (P : Finset (Finset α)), A.Nonempty ∧ ¬ IsSubpartition P A := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨{a, b}, {{a}, {a, b}}, ⟨a, by simp⟩, fun hP ↦ ?_⟩
  have hne : ({a} : Finset α) ≠ {a, b} := fun h ↦
    hab.symm (Finset.mem_singleton.mp (h ▸ by simp : b ∈ ({a} : Finset α)))
  exact Finset.disjoint_left.mp (hP.2.1 (by simp) (by simp) hne)
    (Finset.mem_singleton_self a) (by simp)
end SubmodularPartitionWitnesses

/-! ### 2. Dunstan's Partition Truncation -/

section PartitionTrunc
variable {α β : Type*} [DecidableEq α]

private lemma finite_setOf_isSubpartition (A : Finset α) :
    {P : Finset (Finset α) | IsSubpartition P A}.Finite :=
  A.powerset.powerset.finite_toSet.subset fun _ hP ↦
    Finset.mem_powerset.mpr fun _ hX ↦ Finset.mem_powerset.mpr (hP.subset_of_mem hX)

private lemma finite_setOf_isPartition (A : Finset α) :
    {P : Finset (Finset α) | IsPartition P A}.Finite :=
  (finite_setOf_isSubpartition A).subset fun _ hP ↦ hP.isSubpartition

/-- **Dunstan's partition truncation**: `min { ∑ X ∈ P, f X | IsPartition P A }` (`0` at `∅`). -/
noncomputable def partitionTrunc (f : Finset α → ℤ) (A : Finset α) : ℤ :=
  sInf ((fun P ↦ ∑ X ∈ P, f X) '' {P | IsPartition P A})

/-- Definitional expansion of `Matroid.partitionTrunc`. -/
lemma partitionTrunc_def (f : Finset α → ℤ) (A : Finset α) :
    partitionTrunc f A = sInf ((fun P ↦ ∑ X ∈ P, f X) '' {P | IsPartition P A}) := rfl

lemma partitionTrunc_le_sum_of_isPartition (f : Finset α → ℤ) {P : Finset (Finset α)} {A : Finset α}
    (hP : IsPartition P A) : partitionTrunc f A ≤ ∑ X ∈ P, f X :=
  csInf_le ((finite_setOf_isPartition A).image _).bddBelow ⟨P, hP, rfl⟩

lemma exists_isPartition_partitionTrunc_eq (f : Finset α → ℤ) (A : Finset α) :
    ∃ P : Finset (Finset α), IsPartition P A ∧ partitionTrunc f A = ∑ X ∈ P, f X := by
  have hne : ((fun P ↦ ∑ X ∈ P, f X) '' {P | IsPartition P A}).Nonempty :=
    ⟨_, A.image ({·}), isPartition_singletons A, rfl⟩
  obtain ⟨P, hP, hEq⟩ := Int.csInf_mem hne ((finite_setOf_isPartition A).image _).bddBelow
  exact ⟨P, hP, hEq.symm⟩

/-- `partitionTrunc f A` is the least partition sum over all partitions of `A`. -/
theorem isLeast_partitionTrunc (f : Finset α → ℤ) (A : Finset α) :
    IsLeast ((fun P ↦ ∑ X ∈ P, f X) '' {P | IsPartition P A}) (partitionTrunc f A) := by
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f A
  exact ⟨⟨P, hP, hEq.symm⟩, fun _ ⟨_, hQ, h⟩ ↦ h ▸ partitionTrunc_le_sum_of_isPartition f hQ⟩

@[simp, grind =] lemma partitionTrunc_empty (f : Finset α → ℤ) : partitionTrunc f ∅ = 0 := by
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f ∅
  rw [isPartition_empty_iff] at hP; rw [hEq, hP, Finset.sum_empty]

@[simp, grind =] lemma partitionTrunc_singleton (f : Finset α → ℤ) (a : α) :
    partitionTrunc f {a} = f {a} := by
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f {a}
  rw [isPartition_singleton_iff] at hP; rw [hEq, hP, Finset.sum_singleton]

lemma partitionTrunc_le_self (f : Finset α → ℤ) {A : Finset α} (hA : A.Nonempty) :
    partitionTrunc f A ≤ f A := by
  simpa using partitionTrunc_le_sum_of_isPartition f (isPartition_of_nonempty hA)

lemma partitionTrunc_congr {f₁ f₂ : Finset α → ℤ} {A : Finset α}
    (h : ∀ ⦃X⦄, X ⊆ A → X.Nonempty → f₁ X = f₂ X) : partitionTrunc f₁ A = partitionTrunc f₂ A := by
  have hle : ∀ g₁ g₂ : Finset α → ℤ, (∀ ⦃X⦄, X ⊆ A → X.Nonempty → g₁ X = g₂ X) →
      partitionTrunc g₁ A ≤ partitionTrunc g₂ A := fun g₁ g₂ h12 ↦ by
    obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq g₂ A; rw [hEq]
    exact (Finset.sum_congr rfl fun X hX ↦ h12 (hP.isSubpartition.subset_of_mem hX) (hP.1 X hX)) ▸
      partitionTrunc_le_sum_of_isPartition g₁ hP
  exact le_antisymm (hle f₁ f₂ h) (hle f₂ f₁ fun _ hX hne ↦ (h hX hne).symm)

lemma partitionTrunc_nonneg {f : Finset α → ℤ} {E A : Finset α}
    (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) (hAE : A ⊆ E) : 0 ≤ partitionTrunc f A := by
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f A; rw [hEq]
  exact Finset.sum_nonneg fun X hX ↦
    hnonneg ((hP.isSubpartition.subset_of_mem hX).trans hAE) (hP.1 X hX)

/-- If `f` is monotone and nonnegative on nonempty subsets of `E`, then `partitionTrunc f` is
monotone on all subsets of `E`. -/
theorem partitionTrunc_mono {f : Finset α → ℤ} {E A B : Finset α}
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y)
    (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) (hAB : A ⊆ B) (hBE : B ⊆ E) :
    partitionTrunc f A ≤ partitionTrunc f B := by
  obtain ⟨Q, hQ, hEq⟩ := exists_isPartition_partitionTrunc_eq f B; rw [hEq]
  let Q' := Q.filter (fun Y ↦ (Y ∩ A).Nonempty)
  have hinj : Set.InjOn (fun Y ↦ Y ∩ A) Q' := fun _ hY₁ _ hY₂ hEq' ↦ by
    dsimp only at hEq'; have h₁ := Finset.mem_filter.mp hY₁; have h₂ := Finset.mem_filter.mp hY₂
    by_contra hne; obtain ⟨a, ha⟩ := h₁.2
    exact Finset.disjoint_left.mp (hQ.2.1 h₁.1 h₂.1 hne)
      (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp (hEq' ▸ ha)).1
  have hP : IsPartition (Q'.image (· ∩ A)) A := by
    refine ⟨fun _ hX ↦ ?_, fun _ hX₁ _ hX₂ hne ↦ ?_, by
      ext a; simp only [Finset.mem_biUnion, id_eq, Q', Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, _, rfl⟩, ha⟩ ↦ (Finset.mem_inter.mp ha).2, fun haA ↦ ?_⟩
      obtain ⟨Y, hYQ, haY⟩ := Finset.mem_biUnion.mp (hQ.2.2.symm ▸ hAB haA)
      exact ⟨Y ∩ A, ⟨Y, ⟨hYQ, ⟨a, Finset.mem_inter.mpr ⟨haY, haA⟩⟩⟩, rfl⟩,
        Finset.mem_inter.mpr ⟨haY, haA⟩⟩⟩
    · obtain ⟨_, hY, rfl⟩ := Finset.mem_image.mp hX; exact (Finset.mem_filter.mp hY).2
    · obtain ⟨_, hY₁, rfl⟩ := Finset.mem_image.mp hX₁
      obtain ⟨_, hY₂, rfl⟩ := Finset.mem_image.mp hX₂
      exact (hQ.2.1 (Finset.mem_filter.mp hY₁).1 (Finset.mem_filter.mp hY₂).1
        (fun h ↦ hne (congrArg (· ∩ A) h))).mono Finset.inter_subset_left Finset.inter_subset_left
  calc partitionTrunc f A ≤ ∑ X ∈ Q'.image (· ∩ A), f X := partitionTrunc_le_sum_of_isPartition f hP
    _ = ∑ Y ∈ Q', f (Y ∩ A) := Finset.sum_image hinj
    _ ≤ ∑ Y ∈ Q', f Y := Finset.sum_le_sum fun _ hY ↦ hmono Finset.inter_subset_left
        ((hQ.isSubpartition.subset_of_mem (Finset.mem_filter.mp hY).1).trans hBE)
        (Finset.mem_filter.mp hY).2
    _ ≤ ∑ Y ∈ Q, f Y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q)
      fun Y hYQ _ ↦ hnonneg ((hQ.isSubpartition.subset_of_mem hYQ).trans hBE) (hQ.1 Y hYQ)

private lemma le_sum_of_isSubmodularOn_of_nonneg_empty {f : Finset α → ℤ} {E : Finset α}
    (hsub : IsSubmodularOn f E) (h0 : 0 ≤ f ∅) :
    ∀ {P : Finset (Finset α)}, (P : Set (Finset α)).PairwiseDisjoint id →
      (∀ X ∈ P, X ⊆ E) → P.Nonempty → f (P.biUnion id) ≤ ∑ X ∈ P, f X := by
  intro P; induction P using Finset.induction_on with
  | empty => intro _ _ hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert X S hXS ih =>
    intro hdisj hsubE _; rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hXS]
    by_cases hS : S.Nonempty
    · have hSsub : ∀ Y ∈ S, Y ⊆ E := fun Y hY ↦ hsubE Y (Finset.mem_insert_of_mem hY)
      have hXd : Disjoint X (S.biUnion id) := Finset.disjoint_left.mpr fun _ haX haU ↦ by
        obtain ⟨_, hYS, haY⟩ := Finset.mem_biUnion.mp haU
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self X S)
          (Finset.mem_insert_of_mem hYS) (fun h ↦ hXS (h ▸ hYS))) haX haY
      have hsm : f (X ∩ S.biUnion id) + f (X ∪ S.biUnion id) ≤ f X + f (S.biUnion id) :=
        hsub (hsubE X (Finset.mem_insert_self X S)) (Finset.biUnion_subset.mpr hSsub)
      rw [Finset.disjoint_iff_inter_eq_empty.mp hXd] at hsm
      have := ih (hdisj.subset (Finset.subset_insert X S)) hSsub hS; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- If `f` is submodular on `E` and `0 ≤ f ∅`, then `partitionTrunc f A = f A` for nonempty `A`. -/
theorem partitionTrunc_eq_self_of_nonempty {f : Finset α → ℤ} {E A : Finset α}
    (hsub : IsSubmodularOn f E) (h0 : 0 ≤ f ∅) (hAE : A ⊆ E) (hA : A.Nonempty) :
    partitionTrunc f A = f A := by
  refine le_antisymm (partitionTrunc_le_self f hA) ?_
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f A
  obtain ⟨_, ha⟩ := hA; obtain ⟨X, hX, _⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ ha)
  rw [hEq, ← hP.2.2]
  exact le_sum_of_isSubmodularOn_of_nonneg_empty hsub h0 hP.2.1
    (fun _ hY ↦ (hP.isSubpartition.subset_of_mem hY).trans hAE) ⟨X, hX⟩

/-- If `f` is submodular on `E` and `f ∅ = 0`, then `partitionTrunc f A = f A` for all `A ⊆ E`. -/
theorem partitionTrunc_eq_self {f : Finset α → ℤ} {E A : Finset α} (hsub : IsSubmodularOn f E)
    (h0 : f ∅ = 0) (hAE : A ⊆ E) : partitionTrunc f A = f A := by
  by_cases hA : A.Nonempty
  · exact partitionTrunc_eq_self_of_nonempty hsub (by omega) hAE hA
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, partitionTrunc_empty, h0]

/-- Invariance of `partitionTrunc` under an embedding `e : α ↪ β`. -/
theorem partitionTrunc_map [DecidableEq β] (e : α ↪ β) (f : Finset β → ℤ) (A : Finset α) :
    partitionTrunc f (A.map e) = partitionTrunc (fun X ↦ f (X.map e)) A := by
  apply le_antisymm
  · obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq (fun X ↦ f (X.map e)) A; rw [hEq]
    have hQ : IsPartition (P.image (Finset.map e)) (A.map e) := by
      refine ⟨fun _ hY ↦ ?_, fun _ hY₁ _ hY₂ hne ↦ ?_, by
        ext b; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_map]
        refine ⟨fun ⟨_, ⟨X, hX, rfl⟩, hbm⟩ ↦ ?_, fun ⟨a, haA, hba⟩ ↦ ?_⟩
        · obtain ⟨a, haX, rfl⟩ := Finset.mem_map.mp hbm
          exact ⟨a, hP.isSubpartition.subset_of_mem hX haX, rfl⟩
        · obtain ⟨X, hX, haX⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ haA)
          exact ⟨X.map e, ⟨X, hX, rfl⟩, Finset.mem_map.mpr ⟨a, haX, hba⟩⟩⟩
      · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY; exact (hP.1 X hX).map
      · obtain ⟨_, hX₁, rfl⟩ := Finset.mem_image.mp hY₁
        obtain ⟨_, hX₂, rfl⟩ := Finset.mem_image.mp hY₂
        exact Finset.disjoint_left.mpr fun _ hb₁ hb₂ ↦ by
          obtain ⟨_, ha₁, rfl⟩ := Finset.mem_map.mp hb₁
          obtain ⟨_, ha₂, h12⟩ := Finset.mem_map.mp hb₂
          exact Finset.disjoint_left.mp (hP.2.1 hX₁ hX₂ (fun h ↦ hne (congrArg _ h)))
            ha₁ (e.injective h12 ▸ ha₂)
    have hsum : ∑ Y ∈ P.image (Finset.map e), f Y = ∑ X ∈ P, f (X.map e) :=
      Finset.sum_image fun _ _ _ _ h ↦ Finset.map_injective e h
    exact hsum ▸ partitionTrunc_le_sum_of_isPartition f hQ
  · obtain ⟨Q, hQ, hEq⟩ := exists_isPartition_partitionTrunc_eq f (A.map e); rw [hEq]
    let pre : Finset β → Finset α := fun Y ↦ Y.preimage e e.injective.injOn
    have hmap : ∀ Y ∈ Q, (pre Y).map e = Y := fun Y hY ↦ by
      ext b; simp only [pre, Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨_, ha, hab⟩ ↦ hab ▸ ha, fun hbY ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hQ.isSubpartition.subset_of_mem hY hbY)
        exact ⟨a, hbY, rfl⟩⟩
    have hP : IsPartition (Q.image pre) A := by
      refine ⟨fun _ hX ↦ ?_, fun _ hX₁ _ hX₂ hne ↦ ?_, by
        ext a; simp only [pre, Finset.mem_biUnion, id_eq, Finset.mem_image]
        refine ⟨fun ⟨_, ⟨Y, hY, rfl⟩, haY⟩ ↦ (Finset.mem_map' e).mp
            (hQ.isSubpartition.subset_of_mem hY (Finset.mem_preimage.mp haY)), fun haA ↦ ?_⟩
        obtain ⟨Y, hY, haY⟩ :=
          Finset.mem_biUnion.mp (hQ.2.2.symm ▸ Finset.mem_map.mpr ⟨a, haA, rfl⟩)
        exact ⟨pre Y, ⟨Y, hY, rfl⟩, Finset.mem_preimage.mpr haY⟩⟩
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨b, hbY⟩ := hQ.1 Y hY
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hQ.isSubpartition.subset_of_mem hY hbY)
        exact ⟨a, Finset.mem_preimage.mpr hbY⟩
      · obtain ⟨_, hY₁, rfl⟩ := Finset.mem_image.mp hX₁
        obtain ⟨_, hY₂, rfl⟩ := Finset.mem_image.mp hX₂
        refine Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦ ?_; dsimp only [id, pre] at ha₁ ha₂
        exact Finset.disjoint_left.mp (hQ.2.1 hY₁ hY₂ (fun h ↦ hne (congrArg pre h)))
          (Finset.mem_preimage.mp ha₁) (Finset.mem_preimage.mp ha₂)
    have hsum : ∑ X ∈ Q.image pre, f (X.map e) = ∑ Y ∈ Q, f Y := by
      rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h ↦ by rw [← hmap Y₁ hY₁, ← hmap Y₂ hY₂, h])]
      exact Finset.sum_congr rfl fun Y hY ↦ congrArg f (hmap Y hY)
    exact hsum ▸ partitionTrunc_le_sum_of_isPartition (fun X ↦ f (X.map e)) hP

/-! #### Proof of Dunstan's Theorem via Quadratic-Weight Uncrossing -/

private lemma card_sq_lt_inter_sq_add_union_sq {A B : Finset α} (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    A.card ^ 2 + B.card ^ 2 < (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 := by
  have ha := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hAB)
  have hb := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hBA)
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card :=
    Finset.inter_comm A B ▸ Finset.card_sdiff_add_card_inter B A
  have hU := Finset.card_union_add_card_inter A B
  have hU' : (A ∪ B).card = (A ∩ B).card + (A \ B).card + (B \ A).card := by omega
  have : 0 < 2 * (A \ B).card * (B \ A).card := Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
  have : (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 =
      A.card ^ 2 + B.card ^ 2 + 2 * (A \ B).card * (B \ A).card := by rw [← hA, ← hB, hU']; ring
  omega

omit [DecidableEq α] in
private lemma multiset_sq_sum_le {F : Multiset (Finset α)} {E : Finset α}
    (hsub : ∀ S ∈ F, S ⊆ E) : (F.map (fun S ↦ S.card ^ 2)).sum ≤ F.card * E.card ^ 2 := by
  induction F using Multiset.induction_on with
  | empty => simp
  | @cons S R ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have := Nat.pow_le_pow_left (Finset.card_le_card (hsub S (Multiset.mem_cons_self S R))) 2
    have := ih fun T hT ↦ hsub T (Multiset.mem_cons_of_mem hT); rw [Nat.add_one_mul]; omega

private lemma card_filter_mem_eq_of_isPartition {P : Finset (Finset α)} {A : Finset α}
    (hP : IsPartition P A) (e : α) :
    (P.val.filter (fun S ↦ e ∈ S)).card = if e ∈ A then 1 else 0 := by
  change (P.filter (fun S ↦ e ∈ S)).card = if e ∈ A then 1 else 0; split_ifs with he
  · obtain ⟨X, hXP, heX⟩ := Finset.mem_biUnion.mp (hP.2.2.symm ▸ he)
    have hfilt : P.filter (fun S ↦ e ∈ S) = {X} := by
      ext Y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hYP, heY⟩ ↦ by_contra fun hne ↦
        Finset.disjoint_left.mp (hP.2.1 hYP hXP hne) heY heX, fun h ↦ h ▸ ⟨hXP, heX⟩⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ hSP heS ↦ he (hP.isSubpartition.subset_of_mem hSP heS)

private lemma isPartition_of_multiset_filter {Ims : Multiset (Finset α)} {Z : Finset α}
    (hne : ∀ S ∈ Ims, S.Nonempty)
    (hmult : ∀ e : α, (Ims.filter (fun S ↦ e ∈ S)).card = if e ∈ Z then 1 else 0) :
    ∃ hnodup : Ims.Nodup, IsPartition ⟨Ims, hnodup⟩ Z := by
  have hnodup : Ims.Nodup := Multiset.nodup_iff_count_le_one.mpr fun S ↦ by_contra fun hgt ↦ by
    obtain ⟨e, heS⟩ := hne S (Multiset.count_pos.mp (by omega))
    have hle : Ims.count S ≤ (Ims.filter (fun T ↦ e ∈ T)).card :=
      Multiset.count_filter_of_pos (p := fun T ↦ e ∈ T) heS ▸ Multiset.count_le_card S _
    rw [hmult e] at hle; split_ifs at hle <;> omega
  refine ⟨hnodup, hne, fun S₁ hS₁ S₂ hS₂ hne' ↦ ?_, by
    ext e; simp only [Finset.mem_biUnion, id_eq]; refine ⟨fun ⟨S, hSI, heS⟩ ↦ ?_, fun heZ ↦ ?_⟩
    · have hpos : 0 < (Ims.filter (fun T ↦ e ∈ T)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨S, Multiset.mem_filter.mpr ⟨hSI, heS⟩⟩
      rw [hmult e] at hpos; by_contra h; simp [h] at hpos
    · obtain ⟨S, hS⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hmult e]; simp [heZ])
      exact ⟨S, (Multiset.mem_filter.mp hS).1, (Multiset.mem_filter.mp hS).2⟩⟩
  change Disjoint S₁ S₂; rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne_int
  obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne_int
  have h2 : 2 ≤ (Ims.filter (fun T ↦ e ∈ T)).card := by
    change 2 ≤ ((⟨Ims, hnodup⟩ : Finset (Finset α)).filter (fun T ↦ e ∈ T)).card
    refine (Finset.card_pair hne').symm.trans_le (Finset.card_le_card fun T hT ↦ ?_)
    rcases Finset.mem_insert.mp hT with rfl | hT2
    · exact Finset.mem_filter.mpr ⟨hS₁, (Finset.mem_inter.mp he).1⟩
    · exact Finset.mem_singleton.mp hT2 ▸ Finset.mem_filter.mpr ⟨hS₂, (Finset.mem_inter.mp he).2⟩
  rw [hmult e] at h2; split_ifs at h2 <;> omega

private lemma exists_laminar_multiset {f : Finset α → ℤ} {E : Finset α}
    (hf : IsIntersectingSubmodularOn f E) :
    ∀ n : ℕ, ∀ F : Multiset (Finset α), (∀ S ∈ F, S.Nonempty ∧ S ⊆ E) →
      F.card * E.card ^ 2 - (F.map (fun S ↦ S.card ^ 2)).sum = n →
      ∃ G : Multiset (Finset α), (∀ S ∈ G, S.Nonempty ∧ S ⊆ E) ∧
        (∀ e : α, (G.filter (fun S ↦ e ∈ S)).card = (F.filter (fun S ↦ e ∈ S)).card) ∧
        (G.map f).sum ≤ (F.map f).sum ∧
        (∀ A ∈ G.toFinset, ∀ B ∈ G.toFinset, A ≠ B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hF hmeas
    by_cases hlam : ∀ A ∈ F.toFinset, ∀ B ∈ F.toFinset, A ≠ B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A
    · exact ⟨F, hF, fun _ ↦ rfl, le_rfl, hlam⟩
    push Not at hlam; obtain ⟨A, hAF, B, hBF, hAB_ne, hAB_inter, hAB_nsub, hBA_nsub⟩ := hlam
    rw [Multiset.mem_toFinset] at hAF hBF; let R := (F.erase A).erase B
    have hF_eq : F = A ::ₘ B ::ₘ R := by
      rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hAB_ne.symm).mpr hBF),
        Multiset.cons_erase hAF]
    let F' : Multiset (Finset α) := (A ∩ B) ::ₘ (A ∪ B) ::ₘ R
    have hF'_prop : ∀ S ∈ F', S.Nonempty ∧ S ⊆ E := fun S hS ↦ by
      rcases Multiset.mem_cons.mp hS with rfl | hS
      · exact ⟨hAB_inter, Finset.inter_subset_left.trans (hF A hAF).2⟩
      · rcases Multiset.mem_cons.mp hS with rfl | hSR
        · exact ⟨hAB_inter.mono (Finset.inter_subset_left.trans Finset.subset_union_left),
            Finset.union_subset (hF A hAF).2 (hF B hBF).2⟩
        · exact hF S (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hSR))
    have hlt : F'.card * E.card ^ 2 - (F'.map (fun S ↦ S.card ^ 2)).sum < n := by
      have hcard_eq : F'.card = F.card := by simp [F', hF_eq]
      have hsq_lt : (F.map (fun S ↦ S.card ^ 2)).sum < (F'.map (fun S ↦ S.card ^ 2)).sum := by
        rw [hF_eq]; simp only [F', Multiset.map_cons, Multiset.sum_cons]
        have := card_sq_lt_inter_sq_add_union_sq hAB_nsub hBA_nsub; omega
      have := multiset_sq_sum_le fun S hS ↦ (hF'_prop S hS).2
      rw [hcard_eq] at this ⊢; rw [← hmeas]; omega
    obtain ⟨G, hG_prop, hG_mult, hG_sum, hG_lam⟩ := ih _ hlt F' hF'_prop rfl
    refine ⟨G, hG_prop, fun e ↦ ?_, hG_sum.trans ?_, hG_lam⟩
    · rw [hG_mult e, hF_eq]; simp only [F', Multiset.filter_cons]
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;>
        simp [heA, heB, Finset.mem_inter, Finset.mem_union]
    · rw [hF_eq]; simp only [F', Multiset.map_cons, Multiset.sum_cons]
      have := hf (hF A hAF).2 (hF B hBF).2 hAB_inter; omega

/-- **Dunstan's Theorem**: if `f : Finset α → ℤ` is intersecting submodular on `E`, then
`partitionTrunc f` is fully submodular on `E`. -/
theorem IsIntersectingSubmodularOn.isSubmodularOn_partitionTrunc {f : Finset α → ℤ} {E : Finset α}
    (hf : IsIntersectingSubmodularOn f E) : IsSubmodularOn (partitionTrunc f) E := by
  intro X hXE Y hYE
  obtain ⟨P, hP, hPeq⟩ := exists_isPartition_partitionTrunc_eq f X
  obtain ⟨Q, hQ, hQeq⟩ := exists_isPartition_partitionTrunc_eq f Y
  let F₀ : Multiset (Finset α) := P.val + Q.val
  have hF₀ : ∀ S ∈ F₀, S.Nonempty ∧ S ⊆ E := fun S hS ↦ (Multiset.mem_add.mp hS).elim
    (fun h ↦ ⟨hP.1 S h, (hP.isSubpartition.subset_of_mem h).trans hXE⟩)
    (fun h ↦ ⟨hQ.1 S h, (hQ.isSubpartition.subset_of_mem h).trans hYE⟩)
  obtain ⟨G, hG_prop, hG_mult, hG_sum, hG_lam⟩ := exists_laminar_multiset hf _ F₀ hF₀ rfl
  have hmult_eq : ∀ e : α, (G.filter (fun S ↦ e ∈ S)).card =
      (if e ∈ X ∩ Y then 1 else 0) + (if e ∈ X ∪ Y then 1 else 0) := fun e ↦ by
    rw [hG_mult e]; simp only [F₀, Multiset.filter_add, Multiset.card_add,
      card_filter_mem_eq_of_isPartition hP e, card_filter_mem_eq_of_isPartition hQ e]
    by_cases heX : e ∈ X <;> by_cases heY : e ∈ Y <;>
      simp [heX, heY, Finset.mem_inter, Finset.mem_union]
  let U : Finset (Finset α) := G.toFinset.filter (fun S ↦ ∀ T ∈ G.toFinset, S ⊆ T → S = T)
  have hU_part : IsPartition U (X ∪ Y) := by
    refine ⟨fun S hS ↦ (hG_prop S (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hS).1)).1,
      fun S₁ hS₁ S₂ hS₂ hne ↦ ?_, by
        ext e; simp only [Finset.mem_biUnion, id_eq]; refine ⟨fun ⟨S, hSU, heS⟩ ↦ ?_, fun heXY ↦ ?_⟩
        · have hpos : 0 < (G.filter (fun T ↦ e ∈ T)).card := Multiset.card_pos_iff_exists_mem.mpr
            ⟨S, Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp (Finset.mem_filter.mp hSU).1,
              heS⟩⟩
          rw [hmult_eq e] at hpos; by_contra heXY
          have : e ∉ X ∩ Y := fun h ↦ heXY (Finset.mem_union_left Y (Finset.mem_inter.mp h).1)
          simp [heXY, this] at hpos
        · obtain ⟨S₀, hS₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hmult_eq e]; simp [heXY])
          obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image (G.toFinset.filter (fun T ↦ e ∈ T))
            Finset.card ⟨S₀, Finset.mem_filter.mpr
              ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hS₀).1,
                (Multiset.mem_filter.mp hS₀).2⟩⟩
          have hS' := Finset.mem_filter.mp hSm
          exact ⟨S, Finset.mem_filter.mpr ⟨hS'.1, fun T hTG hST ↦ Finset.eq_of_subset_of_card_le hST
            (hSmax T (Finset.mem_filter.mpr ⟨hTG, hST hS'.2⟩))⟩, hS'.2⟩⟩
    change Disjoint S₁ S₂; rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne_int
    have h₁ := Finset.mem_filter.mp hS₁; have h₂ := Finset.mem_filter.mp hS₂
    exact (hG_lam S₁ h₁.1 S₂ h₂.1 hne (Finset.ne_empty_iff_nonempty.mp hne_int)).elim
      (fun h ↦ hne (h₁.2 S₂ h₂.1 h)) (fun h ↦ hne (h₂.2 S₁ h₁.1 h).symm)
  have hU_le : U.val ≤ G := Multiset.le_iff_count.mpr fun S ↦ by
    by_cases hSU : S ∈ U
    · rw [Multiset.count_eq_one_of_mem U.nodup hSU]
      exact Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hSU).1)
    · rw [Multiset.count_eq_zero_of_notMem hSU]; exact Nat.zero_le _
  let Ims : Multiset (Finset α) := G - U.val
  have hG_split : U.val + Ims = G := add_tsub_cancel_of_le hU_le
  obtain ⟨hnodup, hI_part⟩ := isPartition_of_multiset_filter (Ims := Ims) (Z := X ∩ Y)
    (fun S hS ↦ (hG_prop S (hG_split ▸ Multiset.mem_add.mpr (Or.inr hS))).1) fun e ↦ by
      have hf' : (U.val.filter (fun S ↦ e ∈ S)).card + (Ims.filter (fun S ↦ e ∈ S)).card =
          (G.filter (fun S ↦ e ∈ S)).card := by
        rw [← Multiset.card_add, ← Multiset.filter_add, hG_split]
      rw [card_filter_mem_eq_of_isPartition hU_part e, hmult_eq e] at hf'; omega
  have hsum_UI : (∑ S ∈ U, f S) + (∑ S ∈ (⟨Ims, hnodup⟩ : Finset (Finset α)), f S) =
      (G.map f).sum := by
    change (U.val.map f).sum + (Ims.map f).sum = (G.map f).sum
    rw [← Multiset.sum_add, ← Multiset.map_add, hG_split]
  have hsum_F₀ : (F₀.map f).sum = (∑ S ∈ P, f S) + (∑ S ∈ Q, f S) := by
    change ((P.val + Q.val).map f).sum = (P.val.map f).sum + (Q.val.map f).sum
    rw [Multiset.map_add, Multiset.sum_add]
  have := partitionTrunc_le_sum_of_isPartition f hI_part
  have := partitionTrunc_le_sum_of_isPartition f hU_part; omega
end PartitionTrunc

/-! ### 3. Edmonds' Induced Matroid and Dilworth Truncation -/

section EdmondsMatroid
variable {α β : Type*} [DecidableEq α]

/-- **Edmonds' subpartition rank**: `min { |A \ ⋃ P| + ∑ X ∈ P, f X | IsSubpartition P A }`. -/
noncomputable def subpartitionRank (f : Finset α → ℤ) (A : Finset α) : ℤ :=
  sInf ((fun P ↦ ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X) '' {P | IsSubpartition P A})

/-- Definitional expansion of `Matroid.subpartitionRank`. -/
lemma subpartitionRank_def (f : Finset α → ℤ) (A : Finset α) :
    subpartitionRank f A =
      sInf ((fun P ↦ ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X) '' {P | IsSubpartition P A}) :=
  rfl

lemma subpartitionRank_le_of_isSubpartition (f : Finset α → ℤ) {P : Finset (Finset α)}
    {A : Finset α} (hP : IsSubpartition P A) :
    subpartitionRank f A ≤ ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X :=
  csInf_le ((finite_setOf_isSubpartition A).image _).bddBelow ⟨P, hP, rfl⟩

lemma exists_isSubpartition_subpartitionRank_eq (f : Finset α → ℤ) (A : Finset α) :
    ∃ P : Finset (Finset α),
      IsSubpartition P A ∧ subpartitionRank f A = ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X := by
  have hne : ((fun P ↦ ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X) ''
      {P | IsSubpartition P A}).Nonempty := ⟨_, ∅, isSubpartition_empty A, rfl⟩
  obtain ⟨P, hP, hEq⟩ := Int.csInf_mem hne ((finite_setOf_isSubpartition A).image _).bddBelow
  exact ⟨P, hP, hEq.symm⟩

/-- `subpartitionRank f A` is the least subpartition value over all subpartitions of `A`. -/
theorem isLeast_subpartitionRank (f : Finset α → ℤ) (A : Finset α) :
    IsLeast ((fun P ↦ ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X) '' {P | IsSubpartition P A})
      (subpartitionRank f A) := by
  obtain ⟨P, hP, hEq⟩ := exists_isSubpartition_subpartitionRank_eq f A
  exact ⟨⟨P, hP, hEq.symm⟩, fun _ ⟨_, hQ, h⟩ ↦ h ▸ subpartitionRank_le_of_isSubpartition f hQ⟩

@[simp, grind =] lemma subpartitionRank_empty (f : Finset α → ℤ) : subpartitionRank f ∅ = 0 := by
  obtain ⟨P, hP, hEq⟩ := exists_isSubpartition_subpartitionRank_eq f ∅
  have hP0 : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
    obtain ⟨a, ha⟩ := hP.1 X hX; exact Finset.notMem_empty a (hP.subset_of_mem hX ha)
  rw [hEq, hP0]; simp

lemma subpartitionRank_le_card (f : Finset α → ℤ) (A : Finset α) :
    subpartitionRank f A ≤ (A.card : ℤ) := by
  simpa using subpartitionRank_le_of_isSubpartition f (isSubpartition_empty A)

lemma subpartitionRank_le_card_sdiff_add_partitionTrunc (f : Finset α → ℤ) {A A₀ : Finset α}
    (hA₀ : A₀ ⊆ A) : subpartitionRank f A ≤ ((A \ A₀).card : ℤ) + partitionTrunc f A₀ := by
  obtain ⟨P, hP, hEq⟩ := exists_isPartition_partitionTrunc_eq f A₀
  have hle := subpartitionRank_le_of_isSubpartition f (hP.isSubpartition.mono hA₀)
  rwa [hP.2.2, ← hEq] at hle

lemma exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc (f : Finset α → ℤ)
    (A : Finset α) :
    ∃ A₀ ⊆ A, subpartitionRank f A = ((A \ A₀).card : ℤ) + partitionTrunc f A₀ := by
  obtain ⟨P, hP, hEq⟩ := exists_isSubpartition_subpartitionRank_eq f A
  refine ⟨P.biUnion id, hP.2.2,
    le_antisymm (subpartitionRank_le_card_sdiff_add_partitionTrunc f hP.2.2) ?_⟩
  have := partitionTrunc_le_sum_of_isPartition f (⟨hP.1, hP.2.1, rfl⟩ : IsPartition P _); omega

lemma subpartitionRank_nonneg {f : Finset α → ℤ} {E A : Finset α}
    (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) (hAE : A ⊆ E) :
    0 ≤ subpartitionRank f A := by
  obtain ⟨P, hP, hEq⟩ := exists_isSubpartition_subpartitionRank_eq f A; rw [hEq]
  exact add_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun X hX ↦
    hnonneg ((hP.subset_of_mem hX).trans hAE) (hP.1 X hX))

omit [DecidableEq α] in
private lemma coe_filter_mem_eq {E : Finset α} {X : Set α} (hXE : X ⊆ (E : Set α))
    [DecidablePred (· ∈ X)] : ((E.filter (· ∈ X) : Finset α) : Set α) = X := by
  ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hXE h, h⟩⟩

private lemma sInf_subpartitionRank_coe (E : Finset α) (f : Finset α → ℤ) {A : Finset α}
    (hAE : A ⊆ E) :
    sInf ((fun B : Finset α ↦ (subpartitionRank f B).toNat) '' {B | (B : Set α) = (A : Set α) ∩ E})
      = (subpartitionRank f A).toNat := by
  have hset : {B : Finset α | (B : Set α) = (A : Set α) ∩ E} = {A} := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.inter_eq_left.mpr (Finset.coe_subset.mpr hAE), Finset.coe_inj]
  rw [hset, Set.image_singleton, csInf_singleton]

private lemma finset_card_sdiff_inter_add_union_le (A B A₀ B₀ : Finset α) :
    ((A ∩ B) \ (A₀ ∩ B₀)).card + ((A ∪ B) \ (A₀ ∪ B₀)).card ≤ (A \ A₀).card + (B \ B₀).card := by
  have hU : (A ∩ B) \ (A₀ ∩ B₀) ⊆ (A \ A₀) ∪ (B \ B₀) := fun z hz ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hz ⊢
    exact (em (z ∈ A₀)).elim (fun h ↦ Or.inr ⟨hz.1.2, fun hB ↦ hz.2 ⟨h, hB⟩⟩)
      (fun h ↦ Or.inl ⟨hz.1.1, h⟩)
  have hV : (A ∪ B) \ (A₀ ∪ B₀) ⊆ (A \ A₀) ∪ (B \ B₀) := fun z hz ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢
    exact hz.1.elim (fun h ↦ Or.inl ⟨h, fun h' ↦ hz.2 (Or.inl h')⟩)
      (fun h ↦ Or.inr ⟨h, fun h' ↦ hz.2 (Or.inr h')⟩)
  have hUV : ((A ∩ B) \ (A₀ ∩ B₀)) ∩ ((A ∪ B) \ (A₀ ∪ B₀)) ⊆ (A \ A₀) ∩ (B \ B₀) := fun z hz ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hz ⊢
    exact ⟨⟨hz.1.1.1, fun h ↦ hz.2.2 (Or.inl h)⟩, ⟨hz.1.1.2, fun h ↦ hz.2.2 (Or.inr h)⟩⟩
  rw [← Finset.card_union_add_card_inter, ← Finset.card_union_add_card_inter (A \ A₀) (B \ B₀)]
  exact add_le_add (Finset.card_le_card (Finset.union_subset hU hV)) (Finset.card_le_card hUV)

private lemma isMatroidRankOn_subpartitionRank {E : Finset α} {f : Finset α → ℤ}
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y)
    (hsub : IsIntersectingSubmodularOn f E) (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) :
    IsMatroidRankOn (E : Set α) (fun S ↦
      sInf ((fun B : Finset α ↦ (subpartitionRank f B).toNat) '' {B | (B : Set α) = S ∩ E})) := by
  have hp_sub := hsub.isSubmodularOn_partitionTrunc
  have htoNat : ∀ A ⊆ E, ((subpartitionRank f A).toNat : ℤ) = subpartitionRank f A :=
    fun _ hAE ↦ Int.toNat_of_nonneg (subpartitionRank_nonneg hnonneg hAE)
  refine ⟨by
      have h0 := sInf_subpartitionRank_coe E f (Finset.empty_subset E)
      simp only [Finset.coe_empty, subpartitionRank_empty, Int.toNat_zero] at h0; exact h0,
    fun X hXE e heE ↦ ?_, fun X hXE Y hYE ↦ ?_⟩
  · classical
    let A := E.filter (· ∈ X); have hAE : A ⊆ E := Finset.filter_subset _ E
    have hinsE : insert e A ⊆ E := Finset.insert_subset_iff.mpr ⟨heE, hAE⟩
    dsimp only; rw [← coe_filter_mem_eq hXE, ← Finset.coe_insert, sInf_subpartitionRank_coe E f hAE,
      sInf_subpartitionRank_coe E f hinsE]
    constructor
    · rw [← Nat.cast_le (α := ℤ), htoNat A hAE, htoNat (insert e A) hinsE]
      obtain ⟨B₀, hB₀, hBeq⟩ :=
        exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f (insert e A); rw [hBeq]
      have := subpartitionRank_le_card_sdiff_add_partitionTrunc f
        (Finset.inter_subset_right : B₀ ∩ A ⊆ A)
      have := Finset.card_le_card (show A \ (B₀ ∩ A) ⊆ insert e A \ B₀ from fun z hz ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert] at hz ⊢
        exact ⟨Or.inr hz.1, fun hzB ↦ hz.2 ⟨hzB, hz.1⟩⟩)
      have := partitionTrunc_mono hmono hnonneg (Finset.inter_subset_left (s₂ := A))
        (hB₀.trans hinsE); omega
    · rw [← Nat.cast_le (α := ℤ), Nat.cast_add, Nat.cast_one, htoNat A hAE,
        htoNat (insert e A) hinsE]
      obtain ⟨A₀, hA₀, hAeq⟩ :=
        exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f A; rw [hAeq]
      have := subpartitionRank_le_card_sdiff_add_partitionTrunc f
        (hA₀.trans (Finset.subset_insert e A))
      have := (Finset.card_le_card (show insert e A \ A₀ ⊆ insert e (A \ A₀) from fun z hz ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hz ⊢
        exact hz.1.elim Or.inl fun hzA ↦ Or.inr ⟨hzA, hz.2⟩)).trans (Finset.card_insert_le e _)
      omega
  · classical
    let A := E.filter (· ∈ X); let B := E.filter (· ∈ Y)
    have hAE : A ⊆ E := Finset.filter_subset _ E; have hBE : B ⊆ E := Finset.filter_subset _ E
    dsimp only; rw [← coe_filter_mem_eq hXE, ← coe_filter_mem_eq hYE, ← Finset.coe_inter,
      ← Finset.coe_union, sInf_subpartitionRank_coe E f (Finset.inter_subset_left.trans hAE),
      sInf_subpartitionRank_coe E f (Finset.union_subset hAE hBE),
      sInf_subpartitionRank_coe E f hAE, sInf_subpartitionRank_coe E f hBE,
      ← Nat.cast_le (α := ℤ), Nat.cast_add, Nat.cast_add,
      htoNat (A ∩ B) (Finset.inter_subset_left.trans hAE),
      htoNat (A ∪ B) (Finset.union_subset hAE hBE), htoNat A hAE, htoNat B hBE]
    obtain ⟨A₀, hA₀, hAeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f A
    obtain ⟨B₀, hB₀, hBeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f B
    rw [hAeq, hBeq]
    have := subpartitionRank_le_card_sdiff_add_partitionTrunc f (Finset.inter_subset_inter hA₀ hB₀)
    have := subpartitionRank_le_card_sdiff_add_partitionTrunc f (Finset.union_subset_union hA₀ hB₀)
    have := hp_sub (hA₀.trans hAE) (hB₀.trans hBE)
    have := finset_card_sdiff_inter_add_union_le A B A₀ B₀; omega

omit [DecidableEq α] in
private lemma eq_of_rk_eq_on_finset {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite] {E : Finset α}
    (hE₁ : M₁.E = (E : Set α)) (hE₂ : M₂.E = (E : Set α))
    (hrk : ∀ A ⊆ E, M₁.rk (A : Set α) = M₂.rk (A : Set α)) : M₁ = M₂ := by
  rw [eq_ofSubmodularRank M₁, eq_ofSubmodularRank M₂]
  refine ext_indep (hE₁.trans hE₂.symm) fun I hIE ↦ ?_
  rw [ofSubmodularRank_indep_iff, ofSubmodularRank_indep_iff, ← hE₁.trans hE₂.symm]
  refine and_congr_right fun _ ↦ ?_; classical
  rw [← coe_filter_mem_eq (X := I) (hE₁ ▸ hIE), hrk (E.filter (· ∈ I)) (Finset.filter_subset _ E)]

/-- **Edmonds' induced matroid** on `(E : Set α)` from monotone nonnegative intersecting
submodular `f : Finset α → ℤ`. -/
noncomputable def ofIntersectingSubmodular (E : Finset α) (f : Finset α → ℤ)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y)
    (hsub : IsIntersectingSubmodularOn f E)
    (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) : Matroid α :=
  ofSubmodularRank E.finite_toSet
    (fun S ↦ sInf ((fun B : Finset α ↦ (subpartitionRank f B).toNat) '' {B | (B : Set α) = S ∩ E}))
    (by exact isMatroidRankOn_subpartitionRank hmono hsub hnonneg)

section OfIntersectingSubmodularAPI
variable {E : Finset α} {f : Finset α → ℤ}
  {hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y}
  {hsub : IsIntersectingSubmodularOn f E} {hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X}

/-- Ground set of `Matroid.ofIntersectingSubmodular`. -/
@[simp, grind =] theorem ofIntersectingSubmodular_ground :
    (ofIntersectingSubmodular E f hmono hsub hnonneg).E = (E : Set α) := rfl

/-- Every matroid constructed via `Matroid.ofIntersectingSubmodular` is finite. -/
instance instFiniteOfIntersectingSubmodular :
    (ofIntersectingSubmodular E f hmono hsub hnonneg).Finite := ⟨E.finite_toSet⟩

/-- **Edmonds' rank formula**: for `A ⊆ E`, the rank of `A` equals `subpartitionRank f A`. -/
theorem ofIntersectingSubmodular_rk_eq_subpartitionRank {A : Finset α} (hAE : A ⊆ E) :
    ((ofIntersectingSubmodular E f hmono hsub hnonneg).rk (A : Set α) : ℤ) =
      subpartitionRank f A := by
  rw [ofIntersectingSubmodular, ofSubmodularRank_rk_eq (Finset.coe_subset.mpr hAE),
    sInf_subpartitionRank_coe E f hAE, Int.toNat_of_nonneg (subpartitionRank_nonneg hnonneg hAE)]

/-- Subpartition upper bound for the rank in `ofIntersectingSubmodular`. -/
theorem ofIntersectingSubmodular_rk_le_of_isSubpartition {A : Finset α} (hAE : A ⊆ E)
    {P : Finset (Finset α)} (hP : IsSubpartition P A) :
    ((ofIntersectingSubmodular E f hmono hsub hnonneg).rk (A : Set α) : ℤ) ≤
      ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X :=
  (ofIntersectingSubmodular_rk_eq_subpartitionRank hAE).trans_le
    (subpartitionRank_le_of_isSubpartition f hP)

/-- Subpartition attainment for the rank in `ofIntersectingSubmodular`. -/
theorem exists_isSubpartition_ofIntersectingSubmodular_rk_eq {A : Finset α} (hAE : A ⊆ E) :
    ∃ P : Finset (Finset α), IsSubpartition P A ∧
      ((ofIntersectingSubmodular E f hmono hsub hnonneg).rk (A : Set α) : ℤ) =
        ((A \ P.biUnion id).card : ℤ) + ∑ X ∈ P, f X := by
  rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hAE]
  exact exists_isSubpartition_subpartitionRank_eq f A

/-- **Edmonds' independence characterization**: `I : Set α` is independent iff `I ⊆ E` and
`|X| ≤ f X` for all nonempty `X ⊆ I`. -/
theorem ofIntersectingSubmodular_indep_iff {I : Set α} :
    (ofIntersectingSubmodular E f hmono hsub hnonneg).Indep I ↔
      I ⊆ (E : Set α) ∧ ∀ ⦃X : Finset α⦄, (X : Set α) ⊆ I → X.Nonempty → (X.card : ℤ) ≤ f X := by
  classical
  rw [ofIntersectingSubmodular, ofSubmodularRank_indep_iff]
  refine and_congr_right fun hIE ↦ ?_
  let Ifin := E.filter (· ∈ I); have hIfinE : Ifin ⊆ E := Finset.filter_subset _ E
  have hIfin_coe : (Ifin : Set α) = I := coe_filter_mem_eq hIE
  rw [← hIfin_coe, sInf_subpartitionRank_coe E f hIfinE, Set.ncard_coe_finset]
  have hnn := subpartitionRank_nonneg hnonneg hIfinE
  have hle_card := subpartitionRank_le_card f Ifin
  constructor
  · intro heq X hXI hXne
    have hXsub : X ⊆ Ifin := Finset.coe_subset.mp hXI
    have hsp := subpartitionRank_le_of_isSubpartition f (isSubpartition_singleton hXne hXsub)
    have := Finset.card_sdiff_add_card_eq_card hXsub
    have : subpartitionRank f Ifin = (Ifin.card : ℤ) := by rw [← Int.toNat_of_nonneg hnn, heq]
    simp only [Finset.singleton_biUnion, id_eq, Finset.sum_singleton] at hsp; omega
  · intro hbound
    obtain ⟨P, hP, hPeq⟩ := exists_isSubpartition_subpartitionRank_eq f Ifin
    have := Finset.sum_le_sum fun X hX ↦
      hbound (Finset.coe_subset.mpr (hP.subset_of_mem hX)) (hP.1 X hX)
    have := Finset.card_sdiff_add_card_eq_card hP.2.2
    have hcard : ((P.biUnion id).card : ℤ) = ∑ X ∈ P, (X.card : ℤ) := by
      rw [hP.card_biUnion]
      exact Finset.induction_on P (by simp) fun _ _ h ih ↦ by simp [Finset.sum_insert h, ih]
    have : subpartitionRank f Ifin = (Ifin.card : ℤ) := le_antisymm hle_card (by omega)
    omega

/-- `Finset` form of Edmonds' independence characterization. -/
theorem ofIntersectingSubmodular_indep_coe_iff {I : Finset α} :
    (ofIntersectingSubmodular E f hmono hsub hnonneg).Indep (I : Set α) ↔
      I ⊆ E ∧ ∀ ⦃X : Finset α⦄, X ⊆ I → X.Nonempty → (X.card : ℤ) ≤ f X := by
  rw [ofIntersectingSubmodular_indep_iff]; simp only [Finset.coe_subset]

/-- **Edmonds' rank formula (singleton upper-bound specialization)**: if `f {e} ≤ 1` on `E`, then
`rk A = partitionTrunc f A` for all `A ⊆ E`. -/
theorem ofIntersectingSubmodular_rk_eq_partitionTrunc (hsingle : ∀ ⦃e⦄, e ∈ E → f {e} ≤ 1)
    {A : Finset α} (hAE : A ⊆ E) :
    ((ofIntersectingSubmodular E f hmono hsub hnonneg).rk (A : Set α) : ℤ) =
      partitionTrunc f A := by
  rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hAE]
  apply le_antisymm
  · simpa using subpartitionRank_le_card_sdiff_add_partitionTrunc f (Finset.Subset.refl A)
  · obtain ⟨P, hP, hEq⟩ := exists_isSubpartition_subpartitionRank_eq f A; rw [hEq]
    let R := A \ P.biUnion id; let Q : Finset (Finset α) := R.image ({·})
    have hdisj_PQ : Disjoint P Q := Finset.disjoint_left.mpr fun _ hXP hXQ ↦ by
      obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hXQ
      exact (Finset.mem_sdiff.mp hrR).2
        (Finset.mem_biUnion.mpr ⟨{r}, hXP, Finset.mem_singleton_self r⟩)
    have hPart : IsPartition (P ∪ Q) A := by
      refine ⟨fun X hX ↦ (Finset.mem_union.mp hX).elim (hP.1 X) fun hXQ ↦ by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hXQ; exact Finset.singleton_nonempty r,
        fun X hX Y hY hne ↦ ?_, by
          rw [Finset.union_biUnion, (isPartition_singletons R).2.2,
            Finset.union_sdiff_of_subset hP.2.2]⟩
      rcases Finset.mem_union.mp hX with hXP | hXQ <;> rcases Finset.mem_union.mp hY with hYP | hYQ
      · exact hP.2.1 hXP hYP hne
      · obtain ⟨_, hrR, rfl⟩ := Finset.mem_image.mp hYQ
        exact Finset.disjoint_singleton_right.mpr fun hrX ↦
          (Finset.mem_sdiff.mp hrR).2 (Finset.mem_biUnion.mpr ⟨X, hXP, hrX⟩)
      · obtain ⟨_, hrR, rfl⟩ := Finset.mem_image.mp hXQ
        exact Finset.disjoint_singleton_left.mpr fun hrY ↦
          (Finset.mem_sdiff.mp hrR).2 (Finset.mem_biUnion.mpr ⟨Y, hYP, hrY⟩)
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hXQ; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hYQ
        exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    have hQsum : ∑ X ∈ Q, f X ≤ ((A \ P.biUnion id).card : ℤ) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
      calc ∑ r ∈ R, f {r} ≤ ∑ _r ∈ R, (1 : ℤ) :=
            Finset.sum_le_sum fun _ hr ↦ hsingle (hAE (Finset.mem_sdiff.mp hr).1)
        _ = ((A \ P.biUnion id).card : ℤ) := by simp [R]
    have hle := partitionTrunc_le_sum_of_isPartition f hPart
    rw [Finset.sum_union hdisj_PQ] at hle; omega
end OfIntersectingSubmodularAPI

/-- Congruence: `ofIntersectingSubmodular` depends only on `E` and `f` on nonempty subsets. -/
theorem ofIntersectingSubmodular_congr {E₁ E₂ : Finset α} {f₁ f₂ : Finset α → ℤ}
    {hmono₁ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E₁ → X.Nonempty → f₁ X ≤ f₁ Y}
    {hsub₁ : IsIntersectingSubmodularOn f₁ E₁} {hnonneg₁ : ∀ ⦃X⦄, X ⊆ E₁ → X.Nonempty → 0 ≤ f₁ X}
    {hmono₂ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E₂ → X.Nonempty → f₂ X ≤ f₂ Y}
    {hsub₂ : IsIntersectingSubmodularOn f₂ E₂} {hnonneg₂ : ∀ ⦃X⦄, X ⊆ E₂ → X.Nonempty → 0 ≤ f₂ X}
    (hE : E₁ = E₂) (hf : ∀ ⦃X⦄, X ⊆ E₁ → X.Nonempty → f₁ X = f₂ X) :
    ofIntersectingSubmodular E₁ f₁ hmono₁ hsub₁ hnonneg₁ =
      ofIntersectingSubmodular E₂ f₂ hmono₂ hsub₂ hnonneg₂ := by
  subst hE; refine ext_indep rfl fun I hIE ↦ ?_
  rw [ofIntersectingSubmodular_indep_iff, ofIntersectingSubmodular_indep_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ hXI ↦ forall_congr' fun hXne ↦ by
    rw [hf (Finset.coe_subset.mp (hXI.trans hIE)) hXne]

section OfSubmodularSpecializations
variable {E : Finset α} {f : Finset α → ℤ}
  {hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y}
  {hsub : IsSubmodularOn f E} {hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X}

/-- **Edmonds' rank formula (submodular specialization, upper bound)**: `rk A ≤ |A \ B| + f B`. -/
theorem ofIntersectingSubmodular_rk_le_card_sdiff_add (h0 : f ∅ = 0) {A B : Finset α}
    (hBA : B ⊆ A) (hAE : A ⊆ E) :
    ((ofIntersectingSubmodular E f hmono hsub.isIntersectingSubmodularOn hnonneg).rk
      (A : Set α) : ℤ) ≤ ((A \ B).card : ℤ) + f B := by
  rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hAE,
    ← partitionTrunc_eq_self hsub h0 (hBA.trans hAE)]
  exact subpartitionRank_le_card_sdiff_add_partitionTrunc f hBA

/-- **Edmonds' rank formula (submodular specialization, attainment)**: `rk A = |A \ B| + f B`. -/
theorem exists_subset_ofIntersectingSubmodular_rk_eq_card_sdiff_add (h0 : f ∅ = 0) {A : Finset α}
    (hAE : A ⊆ E) :
    ∃ B ⊆ A, ((ofIntersectingSubmodular E f hmono hsub.isIntersectingSubmodularOn hnonneg).rk
      (A : Set α) : ℤ) = ((A \ B).card : ℤ) + f B := by
  rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hAE]
  obtain ⟨B, hBA, hBeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f A
  exact ⟨B, hBA, by rwa [partitionTrunc_eq_self hsub h0 (hBA.trans hAE)] at hBeq⟩

/-- **Edmonds' rank formula (direct specialization)**: `rk A = f A` when submodular, `f ∅ = 0`,
and `f {e} ≤ 1` on `E`. -/
theorem ofIntersectingSubmodular_rk_eq_self (h0 : f ∅ = 0) (hsingle : ∀ ⦃e⦄, e ∈ E → f {e} ≤ 1)
    {A : Finset α} (hAE : A ⊆ E) :
    ((ofIntersectingSubmodular E f hmono hsub.isIntersectingSubmodularOn hnonneg).rk
      (A : Set α) : ℤ) = f A := by
  rw [ofIntersectingSubmodular_rk_eq_partitionTrunc hsingle hAE, partitionTrunc_eq_self hsub h0 hAE]
end OfSubmodularSpecializations

/-- Replacing `f` by `partitionTrunc f` yields the same induced matroid on `E`. -/
theorem ofIntersectingSubmodular_partitionTrunc_eq (E : Finset α) (f : Finset α → ℤ)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y)
    (hsub : IsIntersectingSubmodularOn f E)
    (hnonneg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f X) :
    ofIntersectingSubmodular E (partitionTrunc f)
      (fun _ _ hXY hYE _ ↦ partitionTrunc_mono hmono hnonneg hXY hYE)
      hsub.isSubmodularOn_partitionTrunc.isIntersectingSubmodularOn
      (fun _ hXE _ ↦ partitionTrunc_nonneg hnonneg hXE) =
      ofIntersectingSubmodular E f hmono hsub hnonneg := by
  refine eq_of_rk_eq_on_finset rfl rfl fun A hAE ↦ (Nat.cast_inj (R := ℤ)).mp <| le_antisymm ?_ ?_
  · obtain ⟨B, hBA, hBeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f A
    rw [ofIntersectingSubmodular_rk_eq_subpartitionRank (f := f) hAE, hBeq]
    exact ofIntersectingSubmodular_rk_le_card_sdiff_add
      (hsub := hsub.isSubmodularOn_partitionTrunc) (partitionTrunc_empty f) hBA hAE
  · obtain ⟨B, hBA, hBeq⟩ := exists_subset_ofIntersectingSubmodular_rk_eq_card_sdiff_add
      (f := partitionTrunc f)
      (hmono := fun _ _ hXY hYE _ ↦ partitionTrunc_mono hmono hnonneg hXY hYE)
      (hsub := hsub.isSubmodularOn_partitionTrunc)
      (hnonneg := fun _ hXE _ ↦ partitionTrunc_nonneg hnonneg hXE) (partitionTrunc_empty f) hAE
    rw [ofIntersectingSubmodular_rk_eq_subpartitionRank (f := f) hAE]
    exact (subpartitionRank_le_card_sdiff_add_partitionTrunc f hBA).trans_eq hBeq.symm

/-- Transport of `ofIntersectingSubmodular` along an embedding `e : α ↪ β`. -/
theorem ofIntersectingSubmodular_mapEmbedding [DecidableEq β] (e : α ↪ β) (E : Finset α)
    {g : Finset α → ℤ} {f : Finset β → ℤ}
    (hmono_g : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → g X ≤ g Y)
    (hsub_g : IsIntersectingSubmodularOn g E) (hnonneg_g : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ g X)
    (hmono_f : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E.map e → X.Nonempty → f X ≤ f Y)
    (hsub_f : IsIntersectingSubmodularOn f (E.map e))
    (hnonneg_f : ∀ ⦃X⦄, X ⊆ E.map e → X.Nonempty → 0 ≤ f X)
    (hfg : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → g X = f (X.map e)) :
    (ofIntersectingSubmodular E g hmono_g hsub_g hnonneg_g).mapEmbedding e =
      ofIntersectingSubmodular (E.map e) f hmono_f hsub_f hnonneg_f := by
  have hE : (ofIntersectingSubmodular E g hmono_g hsub_g hnonneg_g |>.mapEmbedding e).E =
      ((E.map e : Finset β) : Set β) := by
    rw [mapEmbedding_ground_eq, ofIntersectingSubmodular_ground, Finset.coe_map]
  refine ext_indep hE fun I hIE ↦ ?_; rw [hE] at hIE
  rw [mapEmbedding_indep_iff, ofIntersectingSubmodular_indep_iff,
    ofIntersectingSubmodular_indep_iff]
  have hIr : I ⊆ Set.range e := hIE.trans (Finset.coe_map e E ▸ image_subset_range _ _)
  have hpre : e ⁻¹' I ⊆ (E : Set α) := fun _ ha ↦ by simpa using hIE ha
  rw [and_iff_left hIr, and_iff_right hpre, and_iff_right hIE]; refine ⟨fun h Y hYI hYne ↦ ?_, ?_⟩
  · let X := Y.preimage e e.injective.injOn
    have hXmap : X.map e = Y := by
      ext b; simp only [X, Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨_, ha, hab⟩ ↦ hab ▸ ha, fun hbY ↦ by
        obtain ⟨a, rfl⟩ := hIr (hYI hbY); exact ⟨a, hbY, rfl⟩⟩
    have hXsub : (X : Set α) ⊆ e ⁻¹' I := fun _ ha ↦ hYI (Finset.mem_preimage.mp ha)
    obtain ⟨_, hbY⟩ := hYne; obtain ⟨a, rfl⟩ := hIr (hYI hbY)
    have hXne : X.Nonempty := ⟨a, Finset.mem_preimage.mpr hbY⟩
    rw [← hXmap, Finset.card_map, ← hfg (Finset.coe_subset.mp (hXsub.trans hpre)) hXne]
    exact h hXsub hXne
  · intro h X hXI hXne
    rw [hfg (Finset.coe_subset.mp (hXI.trans hpre)) hXne, ← Finset.card_map e]
    exact h (by rw [Finset.coe_map]; rintro _ ⟨_, haX, rfl⟩; exact hXI haX) hXne.map

/-- **Dilworth truncation** `M(f - 1)` of monotone intersecting submodular `f` with `f {e} ≥ 1`. -/
noncomputable def dilworthTrunc (E : Finset α) (f : Finset α → ℤ)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y)
    (hsub : IsIntersectingSubmodularOn f E) (hone : ∀ ⦃e⦄, e ∈ E → 1 ≤ f {e}) : Matroid α :=
  ofIntersectingSubmodular E (fun X ↦ f X - 1)
    (fun _ _ hXY hYE hX ↦ sub_le_sub_right (hmono hXY hYE hX) 1) (hsub.sub_const 1)
    (fun _ hXE ⟨e, heX⟩ ↦ by
      have := hone (hXE heX)
      have := hmono (Finset.singleton_subset_iff.mpr heX) hXE (Finset.singleton_nonempty e); omega)

section DilworthTruncAPI
variable {E : Finset α} {f : Finset α → ℤ}
  {hmono : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f X ≤ f Y}
  {hsub : IsIntersectingSubmodularOn f E} {hone : ∀ ⦃e⦄, e ∈ E → 1 ≤ f {e}}

/-- Definitional unfolding of `Matroid.dilworthTrunc`. -/
lemma dilworthTrunc_def :
    dilworthTrunc E f hmono hsub hone = ofIntersectingSubmodular E (fun X ↦ f X - 1)
      (fun _ _ hXY hYE hX ↦ sub_le_sub_right (hmono hXY hYE hX) 1) (hsub.sub_const 1)
      (fun _ hXE ⟨e, heX⟩ ↦ by
        have := hone (hXE heX)
        have := hmono (Finset.singleton_subset_iff.mpr heX) hXE (Finset.singleton_nonempty e)
        omega) := rfl

/-- Ground set of `Matroid.dilworthTrunc`. -/
@[simp, grind =] theorem dilworthTrunc_ground :
    (dilworthTrunc E f hmono hsub hone).E = (E : Set α) := rfl

/-- Every Dilworth truncation `Matroid.dilworthTrunc` is finite. -/
instance instFiniteDilworthTrunc : (dilworthTrunc E f hmono hsub hone).Finite := ⟨E.finite_toSet⟩

/-- Independence characterization of `Matroid.dilworthTrunc`. -/
theorem dilworthTrunc_indep_iff {I : Set α} :
    (dilworthTrunc E f hmono hsub hone).Indep I ↔
      I ⊆ (E : Set α) ∧ ∀ ⦃X : Finset α⦄, (X : Set α) ⊆ I → X.Nonempty → (X.card : ℤ) ≤ f X - 1 :=
  ofIntersectingSubmodular_indep_iff

/-- `Finset` independence characterization of `Matroid.dilworthTrunc`. -/
theorem dilworthTrunc_indep_coe_iff {I : Finset α} :
    (dilworthTrunc E f hmono hsub hone).Indep (I : Set α) ↔
      I ⊆ E ∧ ∀ ⦃X : Finset α⦄, X ⊆ I → X.Nonempty → (X.card : ℤ) ≤ f X - 1 :=
  ofIntersectingSubmodular_indep_coe_iff

/-- General subpartition rank formula for `Matroid.dilworthTrunc`. -/
theorem dilworthTrunc_rk_eq_subpartitionRank {A : Finset α} (hAE : A ⊆ E) :
    ((dilworthTrunc E f hmono hsub hone).rk (A : Set α) : ℤ) =
      subpartitionRank (fun X ↦ f X - 1) A := ofIntersectingSubmodular_rk_eq_subpartitionRank hAE

/-- Partition-truncation rank formula for `Matroid.dilworthTrunc` whenever `f {e} ≤ 2` on `E`. -/
theorem dilworthTrunc_rk_eq_partitionTrunc (htwo : ∀ ⦃e⦄, e ∈ E → f {e} ≤ 2)
    {A : Finset α} (hAE : A ⊆ E) :
    ((dilworthTrunc E f hmono hsub hone).rk (A : Set α) : ℤ) =
      partitionTrunc (fun X ↦ f X - 1) A :=
  ofIntersectingSubmodular_rk_eq_partitionTrunc (fun _ he ↦ by have := htwo he; omega) hAE
end DilworthTruncAPI
end EdmondsMatroid

/-! ### 4. Pym–Perfect Matroid Union Theorem -/

section PymPerfect
variable {α : Type*} [DecidableEq α]

/-- **Pym–Perfect Matroid Union Theorem**: if `f₁, f₂ : Finset α → ℤ` are monotone on nonempty
subsets of `E`, submodular on `E`, and nonnegative on all subsets of `E` (including `∅`), then
`M(f₁ + f₂) = M(f₁) ∨ M(f₂)`. -/
theorem ofIntersectingSubmodular_add_eq_matroidUnion (E : Finset α) {f₁ f₂ : Finset α → ℤ}
    (hmono₁ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₁ X ≤ f₁ Y) (hsub₁ : IsSubmodularOn f₁ E)
    (hnonneg₁ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₁ X) (h0₁ : 0 ≤ f₁ ∅)
    (hmono₂ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₂ X ≤ f₂ Y) (hsub₂ : IsSubmodularOn f₂ E)
    (hnonneg₂ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₂ X) (h0₂ : 0 ≤ f₂ ∅) :
    ofIntersectingSubmodular E (fun X ↦ f₁ X + f₂ X)
      (fun _ _ hXY hYE hX ↦ add_le_add (hmono₁ hXY hYE hX) (hmono₂ hXY hYE hX))
      (hsub₁.add hsub₂).isIntersectingSubmodularOn
      (fun _ hXE hX ↦ add_nonneg (hnonneg₁ hXE hX) (hnonneg₂ hXE hX)) =
      (ofIntersectingSubmodular E f₁ hmono₁ hsub₁.isIntersectingSubmodularOn hnonneg₁).matroidUnion
        (ofIntersectingSubmodular E f₂ hmono₂ hsub₂.isIntersectingSubmodularOn hnonneg₂) := by
  have hpt_add : ∀ B ⊆ E,
      partitionTrunc (fun X ↦ f₁ X + f₂ X) B = partitionTrunc f₁ B + partitionTrunc f₂ B := by
    intro B hBE; by_cases hB : B.Nonempty
    · rw [partitionTrunc_eq_self_of_nonempty (hsub₁.add hsub₂) (add_nonneg h0₁ h0₂) hBE hB,
        partitionTrunc_eq_self_of_nonempty hsub₁ h0₁ hBE hB,
        partitionTrunc_eq_self_of_nonempty hsub₂ h0₂ hBE hB]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp
  refine eq_of_rk_eq_on_finset rfl (by simp) fun A hAE ↦ (Nat.cast_inj (R := ℤ)).mp ?_
  let M₁ := ofIntersectingSubmodular E f₁ hmono₁ hsub₁.isIntersectingSubmodularOn hnonneg₁
  let M₂ := ofIntersectingSubmodular E f₂ hmono₂ hsub₂.isIntersectingSubmodularOn hnonneg₂
  have hAE_set : (A : Set α) ∩ (M₁.E ∪ M₂.E) = (A : Set α) := by
    simp [M₁, M₂, Finset.coe_subset.mpr hAE]
  rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hAE]
  change subpartitionRank (fun X ↦ f₁ X + f₂ X) A = ((M₁.matroidUnion M₂).rk (A : Set α) : ℤ)
  apply le_antisymm
  · classical
    obtain ⟨Bset, hBAset, hBeq⟩ := exists_matroidUnion_rk_eq M₁ M₂ (A : Set α)
    rw [hAE_set] at hBAset hBeq; let B := E.filter (· ∈ Bset)
    have hB_coe : (B : Set α) = Bset := coe_filter_mem_eq (hBAset.trans (Finset.coe_subset.mpr hAE))
    have hBA : B ⊆ A := Finset.coe_subset.mp (hB_coe.symm ▸ hBAset); have hBE := hBA.trans hAE
    obtain ⟨C, hCB, hCeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f₁ B
    obtain ⟨D, hDB, hDeq⟩ := exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc f₂ B
    have hCD : C ∩ D ⊆ A := (Finset.inter_subset_left.trans hCB).trans hBA
    have hle_sum := subpartitionRank_le_card_sdiff_add_partitionTrunc (fun X ↦ f₁ X + f₂ X) hCD
    rw [hpt_add (C ∩ D) (hCD.trans hAE)] at hle_sum
    have hsdiff : A \ (C ∩ D) ⊆ (A \ B) ∪ (B \ C) ∪ (B \ D) := fun z hz ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hz ⊢
      exact (em (z ∈ B)).elim (fun hzB ↦ (em (z ∈ C)).elim
        (fun hzC ↦ Or.inr ⟨hzB, fun hzD ↦ hz.2 ⟨hzC, hzD⟩⟩) (fun hzC ↦ Or.inl (Or.inr ⟨hzB, hzC⟩)))
        (fun hzB ↦ Or.inl (Or.inl ⟨hz.1, hzB⟩))
    have := (Finset.card_le_card hsdiff).trans
      ((Finset.card_union_le _ _).trans (add_le_add_left (Finset.card_union_le _ _) _))
    have := partitionTrunc_mono hmono₁ hnonneg₁ (Finset.inter_subset_left (s₂ := D)) (hCB.trans hBE)
    have := partitionTrunc_mono hmono₂ hnonneg₂ (Finset.inter_subset_right (s₁ := C))
      (hDB.trans hBE)
    have hncard : ((A : Set α) \ Bset).ncard = (A \ B).card := by
      rw [← hB_coe, ← Finset.coe_sdiff, Set.ncard_coe_finset]
    have : (M₁.rk Bset : ℤ) = ((B \ C).card : ℤ) + partitionTrunc f₁ C := by
      rw [← hB_coe, ofIntersectingSubmodular_rk_eq_subpartitionRank hBE, hCeq]
    have : (M₂.rk Bset : ℤ) = ((B \ D).card : ℤ) + partitionTrunc f₂ D := by
      rw [← hB_coe, ofIntersectingSubmodular_rk_eq_subpartitionRank hBE, hDeq]
    have : ((M₁.matroidUnion M₂).rk (A : Set α) : ℤ) =
        (M₁.rk Bset : ℤ) + (M₂.rk Bset : ℤ) + ((A \ B).card : ℤ) := by
      rw [hBeq, hncard]; push_cast; rfl
    omega
  · obtain ⟨B, hBA, hBeq⟩ :=
      exists_subset_subpartitionRank_eq_card_sdiff_add_partitionTrunc (fun X ↦ f₁ X + f₂ X) A
    have hBE : B ⊆ E := hBA.trans hAE
    have hle_u := matroidUnion_rk_le M₁ M₂ (A : Set α) (B : Set α)
      (by rw [hAE_set]; exact Finset.coe_subset.mpr hBA)
    rw [hAE_set, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hle_u
    have hr1 : (M₁.rk (B : Set α) : ℤ) ≤ partitionTrunc f₁ B := by
      rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hBE]
      simpa using subpartitionRank_le_card_sdiff_add_partitionTrunc f₁ (Finset.Subset.refl B)
    have hr2 : (M₂.rk (B : Set α) : ℤ) ≤ partitionTrunc f₂ B := by
      rw [ofIntersectingSubmodular_rk_eq_subpartitionRank hBE]
      simpa using subpartitionRank_le_card_sdiff_add_partitionTrunc f₂ (Finset.Subset.refl B)
    have : ((M₁.matroidUnion M₂).rk (A : Set α) : ℤ) ≤
        (M₁.rk (B : Set α) : ℤ) + (M₂.rk (B : Set α) : ℤ) + ((A \ B).card : ℤ) := by
      exact_mod_cast hle_u
    rw [hBeq, hpt_add B hBE]; omega
end PymPerfect

section PymPerfectWitness

/-- **Sharpness counterexample for Pym–Perfect**: on any `[Nontrivial α]`, dropping `0 ≤ f₁ ∅`
breaks `M(f₁ + f₂) = M(f₁) ∨ M(f₂)`, even when `f₁, f₂` are monotone, fully submodular on `E`,
nonnegative on all nonempty subsets, and `f₂ ∅ = 0`. -/
theorem exists_ofIntersectingSubmodular_add_ne_matroidUnion (α : Type*) [DecidableEq α]
    [Nontrivial α] :
    ∃ (E : Finset α) (f₁ f₂ : Finset α → ℤ)
      (hmono₁ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₁ X ≤ f₁ Y)
      (hsub₁ : IsSubmodularOn f₁ E) (hnonneg₁ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₁ X)
      (hmono₂ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₂ X ≤ f₂ Y)
      (hsub₂ : IsSubmodularOn f₂ E) (hnonneg₂ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₂ X),
      f₂ ∅ = 0 ∧
      ofIntersectingSubmodular E (fun X ↦ f₁ X + f₂ X)
        (fun _ _ hXY hYE hX ↦ add_le_add (hmono₁ hXY hYE hX) (hmono₂ hXY hYE hX))
        (hsub₁.add hsub₂).isIntersectingSubmodularOn
        (fun _ hXE hX ↦ add_nonneg (hnonneg₁ hXE hX) (hnonneg₂ hXE hX)) ≠
      (ofIntersectingSubmodular E f₁ hmono₁ hsub₁.isIntersectingSubmodularOn hnonneg₁).matroidUnion
        (ofIntersectingSubmodular E f₂ hmono₂ hsub₂.isIntersectingSubmodularOn hnonneg₂) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Finset α := {a, b}; let f₁ : Finset α → ℤ := fun X ↦ (X.card : ℤ) - 1
  let f₂ : Finset α → ℤ := fun X ↦ if X = ∅ then 0 else 1
  have hm₁ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₁ X ≤ f₁ Y := fun _ _ h _ _ ↦ by
    have := Finset.card_le_card h; dsimp [f₁]; omega
  have hs₁ : IsSubmodularOn f₁ E := fun X _ Y _ ↦ by
    have := Finset.card_union_add_card_inter X Y; dsimp [f₁]; omega
  have hn₁ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₁ X := fun _ _ hX ↦ by
    have := Finset.card_pos.mpr hX; dsimp [f₁]; omega
  have hm₂ : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → X.Nonempty → f₂ X ≤ f₂ Y := fun _ _ hXY _ hX ↦ by
    simp [f₂, hX.ne_empty, (hX.mono hXY).ne_empty]
  have hs₂ : IsSubmodularOn f₂ E := fun X _ Y _ ↦ by
    rcases eq_or_ne X ∅ with rfl | hX; · simp [f₂]
    rcases eq_or_ne Y ∅ with rfl | hY; · simp [f₂]
    have hU : X ∪ Y ≠ ∅ :=
      ((Finset.ne_empty_iff_nonempty.mp hX).mono Finset.subset_union_left).ne_empty
    by_cases hI : X ∩ Y = ∅ <;> simp [f₂, hX, hY, hU, hI]
  have hn₂ : ∀ ⦃X⦄, X ⊆ E → X.Nonempty → 0 ≤ f₂ X := fun _ _ hX ↦ by simp [f₂, hX.ne_empty]
  refine ⟨E, f₁, f₂, hm₁, hs₁, hn₁, hm₂, hs₂, hn₂, rfl, fun heq ↦ ?_⟩
  have hind : (ofIntersectingSubmodular E (fun X ↦ f₁ X + f₂ X)
      (fun _ _ hXY hYE hX ↦ add_le_add (hm₁ hXY hYE hX) (hm₂ hXY hYE hX))
      (hs₁.add hs₂).isIntersectingSubmodularOn
      (fun _ hXE hX ↦ add_nonneg (hn₁ hXE hX) (hn₂ hXE hX))).Indep (E : Set α) :=
    ofIntersectingSubmodular_indep_coe_iff.mpr
      ⟨Finset.Subset.refl E, fun _ _ hXne ↦ by simp [f₁, f₂, hXne.ne_empty]⟩
  rw [heq, matroidUnion_indep_iff] at hind; obtain ⟨I₁, I₂, hI₁, hI₂, hE_union⟩ := hind
  have hI₁_empty : I₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h := (ofIntersectingSubmodular_indep_iff.mp hI₁).2 (X := {x})
      (by simpa using hx) (Finset.singleton_nonempty x)
    simp [f₁] at h
  rw [hI₁_empty, Set.empty_union] at hE_union
  rw [← hE_union, ofIntersectingSubmodular_indep_coe_iff] at hI₂
  have hEne : E.Nonempty := ⟨a, by simp [E]⟩
  have h := hI₂.2 (Finset.Subset.refl E) hEne
  rw [Finset.card_pair hab] at h; simp only [f₂, hEne.ne_empty, ↓reduceIte] at h; omega
end PymPerfectWitness

/-! ### 5. Independent Union Closure-Exchange Lemma -/

section ClosureExchange
variable {α : Type*}

/-- **Independent union closure-exchange lemma**: in any matroid `M` (finite or infinite), if
`I₁ ∪ I₃` is independent with `Disjoint I₁ I₃`, and `I₂` is an independent set contained in
`M.closure I₃`, then `I₁ ∪ I₂` is independent. -/
theorem Indep.union_indep_of_disjoint_of_subset_closure {M : Matroid α} {I₁ I₂ I₃ : Set α}
    (h13 : M.Indep (I₁ ∪ I₃)) (h2 : M.Indep I₂) (hdisj : Disjoint I₁ I₃)
    (h2cl : I₂ ⊆ M.closure I₃) : M.Indep (I₁ ∪ I₂) := by
  have hI₃ : M.Indep I₃ := h13.subset subset_union_right
  have hdisj_cl : Disjoint (M.closure I₃) I₁ := disjoint_left.mpr fun x hxcl hx1 ↦
    ((hI₃.notMem_closure_iff_of_notMem (disjoint_left.mp hdisj hx1)).mpr
      (h13.subset (insert_subset (Or.inl hx1) subset_union_right))) hxcl
  have hI₁_con : (M ／ M.closure I₃).Indep I₁ :=
    hI₃.isBasis_closure.contract_indep_iff.mpr ⟨h13, hdisj_cl⟩
  obtain ⟨B, hB, hI₂B⟩ := h2.subset_isBasis_of_subset h2cl
  exact ((hB.contract_indep_iff.mp hI₁_con).1).subset (union_subset_union_right I₁ hI₂B)
end ClosureExchange

end Matroid
