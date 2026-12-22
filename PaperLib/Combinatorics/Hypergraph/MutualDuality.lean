module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Mutual Hypergraph Duality, Conditional Expectations, and Recurrence Bounds

This module develops the combinatorial, derandomization, and recurrence prerequisites for the
Fredman--Khachiyan (1996) quasi-polynomial hypergraph dualization algorithm on finite set families
`F G : Finset (Finset V)` under standard Lean axioms, building on
`PaperLib.Combinatorics.Hypergraph.SpernerDuality`:

1. Inclusion-minimal normalization `H.minSets`, which turns an arbitrary finite hypergraph into a
   Sperner antichain with the same transversals, independent sets, minimal transversals, and
   transversal dual without increasing hyperedge cardinality.
2. Mutual intersection `AreMutuallyIntersecting F G`, duality witnesses `IsDualityWitness F G X`
   (simultaneous transversals of `F` and independent sets of `G`), symmetry under complementation,
   the witness characterization of `G = F.transversalDual` for `G ⊆ F.transversalDual`, and
   deterministic greedy shrinking `shrinkTransversal F X` to a minimal transversal in
   `F.transversalDual \ G`.
3. The integer-scaled bad-set weight `badWeight F G X U`, its exact binary splitting identity, the
   deterministic conditional-expectation witness finder `findWitnessByExpectation F G`, and the
   frequent-variable pigeonhole counting bound `badWeight_empty_univ_lt_of_no_frequent`.
4. The quasi-polynomial recursion bound `fkBound v` and the natural-number recurrence inequalities
   governing high-frequency (`1 / 2`) and medium-frequency (`1 / clog 2 v`) branching.

## Main declarations

- `Finset.minSets`, `Finset.minSets_subset`, `Finset.isAntichain_minSets`,
  `Finset.isTransversal_minSets_iff`, `Finset.transversalDual_minSets`,
  `Finset.minSets_eq_self_of_isAntichain`: inclusion-minimal normalization of a hypergraph.
- `Finset.AreMutuallyIntersecting`, `Finset.IsDualityWitness`,
  `Finset.isDualityWitness_iff_compl`, `Finset.areMutuallyIntersecting_of_subset_transversalDual`,
  `Finset.eq_transversalDual_iff_not_exists_isDualityWitness`, `Finset.shrinkTransversal`,
  `Finset.shrinkTransversal_mem_transversalDual`, `Finset.shrinkTransversal_notMem_of_isIndep`:
  mutual intersection, duality witnesses, complementation symmetry, and deterministic shrinking.
- `Finset.badWeight`, `Finset.badWeight_split`, `Finset.badWeight_empty_eq_zero_iff`,
  `Finset.findWitnessByExpectation`, `Finset.findWitnessByExpectation_spec`,
  `Finset.badWeight_empty_univ_lt_of_no_frequent`: exact integer conditional-expectation averaging,
  deterministic witness search, and frequent-variable counting.
- `Finset.fkBound`, `Finset.one_le_fkBound`, `Finset.fkBound_mono`,
  `Finset.fkBound_rec_case_half`, `Finset.fkBound_rec_case_freq`: quasi-polynomial recursion bound
  and recurrence inequalities.

## References

* Lhouari Nourine, Simon Vilmin, *Hierarchical decompositions of implicational bases for the
  enumeration of meet-irreducible elements*, arXiv:2202.05536 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Finset

namespace Finset

section NormalizationAndWitnesses

variable {V : Type*} [DecidableEq V]

/-- Decidability of `Finset.IsTransversal` on finite hypergraphs with decidable equality. -/
instance instDecidableIsTransversal (H : Finset (Finset V)) (T : Finset V) :
    Decidable (H.IsTransversal T) :=
  decidable_of_iff (∀ E ∈ H, (T ∩ E).Nonempty) isTransversal_iff.symm

/-- Decidability of `Finset.IsIndepFamily` on finite hypergraphs with decidable equality. -/
instance instDecidableIsIndepFamily (H : Finset (Finset V)) (I : Finset V) :
    Decidable (H.IsIndepFamily I) :=
  decidable_of_iff (∀ E ∈ H, ¬ E ⊆ I) isIndepFamily_iff.symm

/-- The inclusion-minimal normalization of a finite hypergraph `H : Finset (Finset V)`, retaining
precisely those hyperedges that contain no strictly smaller hyperedge of `H`. -/
def minSets (H : Finset (Finset V)) : Finset (Finset V) :=
  H.filter fun A ↦ ∀ B ∈ H, B ⊆ A → B = A

/-- Definitional unfolding of `Finset.minSets`. -/
lemma minSets_def (H : Finset (Finset V)) :
    H.minSets = H.filter fun A ↦ ∀ B ∈ H, B ⊆ A → B = A := by rfl

/-- Membership in `H.minSets`. -/
@[simp, grind =]
theorem mem_minSets_iff {H : Finset (Finset V)} {A : Finset V} :
    A ∈ H.minSets ↔ A ∈ H ∧ ∀ B ∈ H, B ⊆ A → B = A := by
  simp [minSets_def]

/-- `H.minSets` is a subfamily of `H`. -/
theorem minSets_subset (H : Finset (Finset V)) : H.minSets ⊆ H :=
  Finset.filter_subset _ H

/-- Normalization does not increase hyperedge count. -/
theorem card_minSets_le (H : Finset (Finset V)) : H.minSets.card ≤ H.card :=
  Finset.card_le_card (minSets_subset H)

/-- The inclusion-minimal normalization `H.minSets` is a Sperner antichain under inclusion. -/
theorem isAntichain_minSets (H : Finset (Finset V)) :
    IsAntichain (· ⊆ ·) (H.minSets : Set (Finset V)) := by
  intro A hA B hB hne hsub
  rw [Finset.mem_coe, mem_minSets_iff] at hA hB
  exact hne (hB.2 A hA.1 hsub)

/-- Every hyperedge of `H` contains an inclusion-minimal hyperedge in `H.minSets`. -/
theorem exists_mem_minSets_subset {H : Finset (Finset V)} {A : Finset V} (hA : A ∈ H) :
    ∃ B ∈ H.minSets, B ⊆ A := by
  let S : Finset (Finset V) := H.filter (· ⊆ A)
  have hSne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, Subset.rfl⟩⟩
  obtain ⟨B, hBS, hBmin⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter] at hBS
  refine ⟨B, mem_minSets_iff.mpr ⟨hBS.1, fun C hCH hCB ↦ ?_⟩, hBS.2⟩
  have hCS : C ∈ S := Finset.mem_filter.mpr ⟨hCH, hCB.trans hBS.2⟩
  exact Finset.eq_of_subset_of_card_le hCB (hBmin C hCS)

/-- `H.minSets` is empty if and only if `H` is empty. -/
@[simp]
theorem minSets_eq_empty_iff {H : Finset (Finset V)} : H.minSets = ∅ ↔ H = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hne
    obtain ⟨B, hB, _⟩ := exists_mem_minSets_subset hA
    rw [h] at hB
    exact Finset.notMem_empty B hB
  · rintro rfl
    simp [minSets_def]

/-- The empty set belongs to `H.minSets` if and only if it belongs to `H`. -/
theorem empty_mem_minSets_iff {H : Finset (Finset V)} : ∅ ∈ H.minSets ↔ ∅ ∈ H := by
  rw [mem_minSets_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun B _ hB ↦ Finset.subset_empty.mp hB⟩⟩

/-- If `H` is already a Sperner antichain under inclusion, its inclusion-minimal normalization
`H.minSets` equals `H`. -/
theorem minSets_eq_self_of_isAntichain {H : Finset (Finset V)}
    (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) : H.minSets = H := by
  ext A
  rw [mem_minSets_iff]
  exact ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, fun B hB hBA ↦ hH.eq hB hA hBA⟩⟩

/-- Normalization preserves transversals. -/
theorem isTransversal_minSets_iff {H : Finset (Finset V)} {T : Finset V} :
    H.minSets.IsTransversal T ↔ H.IsTransversal T := by
  rw [isTransversal_iff, isTransversal_iff]
  constructor
  · intro h A hA
    obtain ⟨B, hB, hBA⟩ := exists_mem_minSets_subset hA
    exact (h B hB).mono (Finset.inter_subset_inter Subset.rfl hBA)
  · intro h A hA
    exact h A (minSets_subset H hA)

/-- Normalization preserves independent sets. -/
theorem isIndepFamily_minSets_iff {H : Finset (Finset V)} {I : Finset V} :
    H.minSets.IsIndepFamily I ↔ H.IsIndepFamily I := by
  rw [isIndepFamily_iff, isIndepFamily_iff]
  constructor
  · intro h A hA hAI
    obtain ⟨B, hB, hBA⟩ := exists_mem_minSets_subset hA
    exact h B hB (hBA.trans hAI)
  · intro h A hA
    exact h A (minSets_subset H hA)

/-- Normalization preserves minimal transversals. -/
theorem isMinimalTransversal_minSets_iff {H : Finset (Finset V)} {T : Finset V} :
    H.minSets.IsMinimalTransversal T ↔ H.IsMinimalTransversal T := by
  simp only [isMinimalTransversal_iff, isTransversal_minSets_iff]

/-- Two finite hypergraphs `F` and `G` are *mutually intersecting* if every edge of `F` meets
every edge of `G`. -/
@[expose] def AreMutuallyIntersecting (F G : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty

/-- Definitional unfolding of `Finset.AreMutuallyIntersecting`. -/
lemma areMutuallyIntersecting_def (F G : Finset (Finset V)) :
    AreMutuallyIntersecting F G ↔ ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty := by rfl

/-- Characterization of `Finset.AreMutuallyIntersecting`. -/
@[grind =]
theorem areMutuallyIntersecting_iff {F G : Finset (Finset V)} :
    AreMutuallyIntersecting F G ↔ ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty := by rfl

/-- Mutual intersection is symmetric in `F` and `G`. -/
theorem AreMutuallyIntersecting.symm {F G : Finset (Finset V)}
    (h : AreMutuallyIntersecting F G) : AreMutuallyIntersecting G F := fun B hB A hA ↦ by
  rw [Finset.inter_comm]
  exact h A hA B hB

/-- Mutual intersection is preserved by normalization. -/
theorem areMutuallyIntersecting_minSets {F G : Finset (Finset V)}
    (h : AreMutuallyIntersecting F G) : AreMutuallyIntersecting F.minSets G.minSets :=
  fun A hA B hB ↦ h A (minSets_subset F hA) B (minSets_subset G hB)

/-- A subset `X : Finset V` is a *duality witness* for `(F, G)` if `X` is a transversal of `F`
and an independent set of `G` (equivalently, `X` hits every edge of `F` and contains no edge of
`G`). -/
@[expose] def IsDualityWitness (F G : Finset (Finset V)) (X : Finset V) : Prop :=
  F.IsTransversal X ∧ G.IsIndepFamily X

/-- Definitional unfolding of `Finset.IsDualityWitness`. -/
lemma isDualityWitness_def (F G : Finset (Finset V)) (X : Finset V) :
    IsDualityWitness F G X ↔ F.IsTransversal X ∧ G.IsIndepFamily X := by rfl

/-- Characterization of `Finset.IsDualityWitness`. -/
@[grind =]
theorem isDualityWitness_iff {F G : Finset (Finset V)} {X : Finset V} :
    IsDualityWitness F G X ↔ F.IsTransversal X ∧ G.IsIndepFamily X := by rfl

/-- Duality witnesses are invariant under normalization of `F` and `G`. -/
theorem isDualityWitness_minSets_iff {F G : Finset (Finset V)} {X : Finset V} :
    IsDualityWitness F.minSets G.minSets X ↔ IsDualityWitness F G X := by
  simp only [isDualityWitness_iff, isTransversal_minSets_iff, isIndepFamily_minSets_iff]

/-- Deterministically shrinks a finset `X` to a minimal transversal of `F` by scanning the
elements of `X` and deleting each vertex whose removal preserves `F.IsTransversal`. -/
noncomputable def shrinkTransversal (F : Finset (Finset V)) (X : Finset V) : Finset V :=
  X.toList.foldl (fun T u ↦ if F.IsTransversal (T.erase u) then T.erase u else T) X

/-- Definitional unfolding of `Finset.shrinkTransversal`. -/
lemma shrinkTransversal_def (F : Finset (Finset V)) (X : Finset V) :
    shrinkTransversal F X =
      X.toList.foldl (fun T u ↦ if F.IsTransversal (T.erase u) then T.erase u else T) X := by rfl

private lemma shrinkTransversal_foldl_aux (F : Finset (Finset V)) :
    ∀ (L : List V) (T : Finset V), F.IsTransversal T →
      let T' := L.foldl (fun S u ↦ if F.IsTransversal (S.erase u) then S.erase u else S) T
      T' ⊆ T ∧ F.IsTransversal T' ∧ ∀ u ∈ L, u ∈ T' → ¬ F.IsTransversal (T'.erase u)
  | [], T, hT => ⟨Subset.rfl, hT, fun _ hu ↦ False.elim (List.not_mem_nil hu)⟩
  | v :: L, T, hT => by
    dsimp only [List.foldl]
    split_ifs with hv
    · have ih := shrinkTransversal_foldl_aux F L (T.erase v) hv
      refine ⟨ih.1.trans (Finset.erase_subset v T), ih.2.1, fun u hu hu' ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | huL
      · exact False.elim ((Finset.mem_erase.mp (ih.1 hu')).1 rfl)
      · exact ih.2.2 u huL hu'
    · have ih := shrinkTransversal_foldl_aux F L T hT
      refine ⟨ih.1, ih.2.1, fun u hu hu' ↦ ?_⟩
      rcases List.mem_cons.mp hu with hu_eq | huL
      · subst hu_eq
        intro htr
        exact hv (htr.mono (Finset.erase_subset_erase u ih.1))
      · exact ih.2.2 u huL hu'

/-- `shrinkTransversal F X` is a subset of `X`. -/
theorem shrinkTransversal_subset {F : Finset (Finset V)} {X : Finset V}
    (hX : F.IsTransversal X) : shrinkTransversal F X ⊆ X :=
  (shrinkTransversal_foldl_aux F X.toList X hX).1

/-- For any transversal `X` of `F`, `shrinkTransversal F X` is an inclusion-minimal transversal
of `F`. -/
theorem shrinkTransversal_isMinimalTransversal {F : Finset (Finset V)} {X : Finset V}
    (hX : F.IsTransversal X) : F.IsMinimalTransversal (shrinkTransversal F X) := by
  have haux := shrinkTransversal_foldl_aux F X.toList X hX
  rw [isMinimalTransversal_iff]
  refine ⟨haux.2.1, fun T' hssub hT' ↦ ?_⟩
  obtain ⟨u, huT, huT'⟩ := Finset.exists_of_ssubset hssub
  have huL : u ∈ X.toList := Finset.mem_toList.mpr (haux.1 huT)
  have hsub : T' ⊆ (shrinkTransversal F X).erase u :=
    Finset.subset_erase.mpr ⟨hssub.subset, huT'⟩
  exact haux.2.2 u huL huT (hT'.mono hsub)

/-- If `X` is a duality witness for `(F, G)`, then `shrinkTransversal F X` does not belong to `G`.
-/
theorem shrinkTransversal_notMem_of_isIndep {F G : Finset (Finset V)} {X : Finset V}
    (hX : IsDualityWitness F G X) : shrinkTransversal F X ∉ G := by
  intro hmem
  exact hX.2 (shrinkTransversal F X) hmem (shrinkTransversal_subset hX.1)

/-- Integer-scaled bad-set weight for a partial assignment `(X, U)` (with `X` forced in and `U`
undecided): the sum of `2 ^ (U \ A).card` over edges `A ∈ F` disjoint from `X`, plus the sum of
`2 ^ (U \ B).card` over edges `B ∈ G` contained in `X ∪ U`. -/
def badWeight (F G : Finset (Finset V)) (X U : Finset V) : ℕ :=
  (F.filter fun A ↦ Disjoint A X).sum (fun A ↦ 2 ^ (U \ A).card) +
    (G.filter fun B ↦ B ⊆ X ∪ U).sum (fun B ↦ 2 ^ (U \ B).card)

/-- Definitional unfolding of `Finset.badWeight`. -/
lemma badWeight_def (F G : Finset (Finset V)) (X U : Finset V) :
    badWeight F G X U =
      (F.filter fun A ↦ Disjoint A X).sum (fun A ↦ 2 ^ (U \ A).card) +
        (G.filter fun B ↦ B ⊆ X ∪ U).sum (fun B ↦ 2 ^ (U \ B).card) := by rfl

private lemma sdiff_erase_card_pow {U A : Finset V} {u : V} (hu : u ∈ U) :
    (if u ∈ A then 0 else 2 ^ ((U.erase u) \ A).card) + 2 ^ ((U.erase u) \ A).card =
      2 ^ (U \ A).card := by
  split_ifs with huA
  · rw [zero_add]
    have hEq : (U.erase u) \ A = U \ A := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hyU⟩, hyA⟩ ↦ ⟨hyU, hyA⟩,
        fun ⟨hyU, hyA⟩ ↦ ⟨⟨fun h ↦ hyA (h ▸ huA), hyU⟩, hyA⟩⟩
    rw [hEq]
  · have hEq : (U.erase u) \ A = (U \ A).erase u := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · exact fun ⟨⟨hyu, hyU⟩, hyA⟩ ↦ ⟨hyu, hyU, hyA⟩
      · exact fun ⟨hyu, hyU, hyA⟩ ↦ ⟨⟨hyu, hyU⟩, hyA⟩
    have huUA : u ∈ U \ A := Finset.mem_sdiff.mpr ⟨hu, huA⟩
    rw [hEq, ← two_mul, ← pow_succ', Finset.card_erase_add_one huUA]

private lemma sdiff_erase_card_pow_right {U B : Finset V} {u : V} (hu : u ∈ U) :
    2 ^ ((U.erase u) \ B).card + (if u ∈ B then 0 else 2 ^ ((U.erase u) \ B).card) =
      2 ^ (U \ B).card := by
  rw [add_comm]
  exact sdiff_erase_card_pow hu

/-- **Exact averaging identity for `badWeight`.** For every partial assignment `(X, U)` with
`Disjoint X U` and every undecided vertex `u ∈ U`, splitting on whether `u` enters `X` preserves
`badWeight` identically. -/
theorem badWeight_split (F G : Finset (Finset V)) {X U : Finset V} (hdisj : Disjoint X U)
    {u : V} (hu : u ∈ U) :
    badWeight F G (insert u X) (U.erase u) + badWeight F G X (U.erase u) =
      badWeight F G X U := by
  have huX : u ∉ X := Finset.disjoint_right.mp hdisj hu
  have hunion : insert u X ∪ U.erase u = X ∪ U := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | hyX) | ⟨_, hyU⟩)
      · exact Or.inr hu
      · exact Or.inl hyX
      · exact Or.inr hyU
    · rintro (hyX | hyU)
      · exact Or.inl (Or.inr hyX)
      · by_cases hyu : y = u
        · exact Or.inl (Or.inl hyu)
        · exact Or.inr ⟨hyu, hyU⟩
  have hF :
      (F.filter fun A ↦ Disjoint A (insert u X)).sum (fun A ↦ 2 ^ ((U.erase u) \ A).card) +
        (F.filter fun A ↦ Disjoint A X).sum (fun A ↦ 2 ^ ((U.erase u) \ A).card) =
      (F.filter fun A ↦ Disjoint A X).sum (fun A ↦ 2 ^ (U \ A).card) := by
    have hfilt :
        F.filter (fun A ↦ Disjoint A (insert u X)) =
          (F.filter (fun A ↦ Disjoint A X)).filter (fun A ↦ u ∉ A) := by
      ext A
      simp only [Finset.mem_filter, Finset.disjoint_insert_right]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hfilt, Finset.sum_filter (p := fun A ↦ u ∉ A), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hite : (if u ∉ A then 2 ^ ((U.erase u) \ A).card else 0) =
        if u ∈ A then 0 else 2 ^ ((U.erase u) \ A).card := by
      by_cases h : u ∈ A <;> simp [h]
    rw [hite]
    exact sdiff_erase_card_pow hu
  have hG :
      (G.filter fun B ↦ B ⊆ insert u X ∪ U.erase u).sum (fun B ↦ 2 ^ ((U.erase u) \ B).card) +
        (G.filter fun B ↦ B ⊆ X ∪ U.erase u).sum (fun B ↦ 2 ^ ((U.erase u) \ B).card) =
      (G.filter fun B ↦ B ⊆ X ∪ U).sum (fun B ↦ 2 ^ (U \ B).card) := by
    rw [hunion]
    have hfilt :
        G.filter (fun B ↦ B ⊆ X ∪ U.erase u) =
          (G.filter (fun B ↦ B ⊆ X ∪ U)).filter (fun B ↦ u ∉ B) := by
      ext B
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hBG, hBsub⟩
        refine ⟨⟨hBG, hBsub.trans (Finset.union_subset_union Subset.rfl
          (Finset.erase_subset u U))⟩, ?_⟩
        intro huB
        rcases Finset.mem_union.mp (hBsub huB) with h1 | h2
        · exact huX h1
        · exact (Finset.mem_erase.mp h2).1 rfl
      · intro ⟨⟨hBG, hBsub⟩, huB⟩
        refine ⟨hBG, fun y hyB ↦ ?_⟩
        rcases Finset.mem_union.mp (hBsub hyB) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun h ↦ huB (h ▸ hyB), h2⟩)
    rw [hfilt, Finset.sum_filter (p := fun B ↦ u ∉ B), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hite : (if u ∉ B then 2 ^ ((U.erase u) \ B).card else 0) =
        if u ∈ B then 0 else 2 ^ ((U.erase u) \ B).card := by
      by_cases h : u ∈ B <;> simp [h]
    rw [hite]
    exact sdiff_erase_card_pow_right hu
  rw [badWeight_def, badWeight_def, badWeight_def]
  omega

/-- When `U = ∅`, `badWeight F G X ∅ = 0` holds if and only if `X` is a duality witness for
`(F, G)`. -/
theorem badWeight_empty_eq_zero_iff {F G : Finset (Finset V)} {X : Finset V} :
    badWeight F G X ∅ = 0 ↔ IsDualityWitness F G X := by
  rw [badWeight_def, isDualityWitness_iff, isTransversal_iff, isIndepFamily_iff]
  simp only [Finset.empty_sdiff, Finset.card_empty, pow_zero, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.union_empty, Nat.add_eq_zero_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun A _ ↦ ?_
    rw [Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm]
  · rfl

private lemma pigeonhole_freq_of_mutuallyIntersecting {F G : Finset (Finset V)}
    (hinter : AreMutuallyIntersecting F G) {A : Finset V} (hA : A ∈ F) :
    G.card ≤ A.sum fun x ↦ (G.filter (x ∈ ·)).card := by
  calc
    G.card = G.sum (fun _ ↦ (1 : ℕ)) := by simp
    _ ≤ G.sum (fun B ↦ (A ∩ B).card) := by
      refine Finset.sum_le_sum fun B hB ↦ ?_
      exact Finset.card_pos.mpr (hinter A hA B hB)
    _ = G.sum (fun B ↦ A.sum (fun x ↦ if x ∈ B then 1 else 0)) := by
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by ext x; simp [Finset.mem_inter])
    _ = A.sum (fun x ↦ G.sum (fun B ↦ if x ∈ B then 1 else 0)) := Finset.sum_comm
    _ = A.sum (fun x ↦ (G.filter (x ∈ ·)).card) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]

private lemma expectation_foldl_spec (F G : Finset (Finset V)) :
    ∀ (L : List V) (X U : Finset V),
      L.Nodup → (∀ v, v ∈ L ↔ v ∈ U) → Disjoint X U →
      badWeight F G X U < 2 ^ U.card →
      IsDualityWitness F G
        (L.foldl
          (fun (st : Finset V × Finset V) u ↦
            let X := st.1
            let U := st.2
            let U' := U.erase u
            let X' :=
              if badWeight F G (insert u X) U' ≤ badWeight F G X U' then insert u X else X
            (X', U'))
          (X, U)).1
  | [], X, U, _, hLU, _, hlt => by
    have hU : U = ∅ := by
      ext v
      simpa using (hLU v).symm
    subst hU
    simp only [Finset.card_empty, pow_zero, Nat.lt_one_iff] at hlt
    exact badWeight_empty_eq_zero_iff.mp hlt
  | u :: L, X, U, hnodup, hLU, hdisj, hlt => by
    dsimp only [List.foldl]
    have huU : u ∈ U := (hLU u).mp List.mem_cons_self
    have hnodup' : L.Nodup := (List.nodup_cons.mp hnodup).2
    have huL : u ∉ L := (List.nodup_cons.mp hnodup).1
    have hLU' : ∀ v, v ∈ L ↔ v ∈ U.erase u := by
      intro v
      rw [Finset.mem_erase, ← hLU v, List.mem_cons]
      constructor
      · intro hv
        exact ⟨fun h ↦ huL (h ▸ hv), Or.inr hv⟩
      · rintro ⟨hne, rfl | hv⟩
        · exact False.elim (hne rfl)
        · exact hv
    have hsplit := badWeight_split F G hdisj huU
    have hcard : U.card = (U.erase u).card + 1 := (Finset.card_erase_add_one huU).symm
    rw [hcard, pow_succ'] at hlt
    split_ifs with hle
    · have hdisj' : Disjoint (insert u X) (U.erase u) :=
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase u U,
          hdisj.mono_right (Finset.erase_subset u U)⟩
      exact expectation_foldl_spec F G L (insert u X) (U.erase u) hnodup' hLU' hdisj' (by omega)
    · have hdisj' : Disjoint X (U.erase u) := hdisj.mono_right (Finset.erase_subset u U)
      exact expectation_foldl_spec F G L X (U.erase u) hnodup' hLU' hdisj' (by omega)

end NormalizationAndWitnesses

section FintypeDualityAndExpectations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalization leaves the transversal dual unchanged: `H.minSetsᵈ = Hᵈ`. -/
@[simp]
theorem transversalDual_minSets (H : Finset (Finset V)) :
    H.minSets.transversalDual = H.transversalDual := by
  ext T
  rw [mem_transversalDual_iff, mem_transversalDual_iff, isMinimalTransversal_minSets_iff]

/-- Symmetry of duality witnesses under complementation: `X` is a witness for `(F, G)` if and only
if `Xᶜ` is a witness for `(G, F)`. -/
theorem isDualityWitness_iff_compl {F G : Finset (Finset V)} {X : Finset V} :
    IsDualityWitness F G X ↔ IsDualityWitness G F Xᶜ := by
  rw [isDualityWitness_iff, isDualityWitness_iff, isTransversal_iff_isIndepFamily_compl,
    isTransversal_iff_isIndepFamily_compl, compl_compl, and_comm]

/-- If `G ⊆ F.transversalDual`, then `F` and `G` are mutually intersecting. -/
theorem areMutuallyIntersecting_of_subset_transversalDual {F G : Finset (Finset V)}
    (hG : G ⊆ F.transversalDual) : AreMutuallyIntersecting F G := by
  intro A hA B hB
  rw [Finset.inter_comm]
  exact (mem_transversalDual_iff.mp (hG hB)).1 A hA

/-- For a finite hypergraph `F` and any subfamily `G ⊆ F.transversalDual`, `G` equals
`F.transversalDual` if and only if `(F, G)` admits no duality witness. -/
theorem eq_transversalDual_iff_not_exists_isDualityWitness {F G : Finset (Finset V)}
    (hG : G ⊆ F.transversalDual) :
    G = F.transversalDual ↔ ¬ ∃ X : Finset V, IsDualityWitness F G X := by
  constructor
  · rintro rfl ⟨X, htr, hind⟩
    obtain ⟨T, hTX, hTmin⟩ := exists_isMinimalTransversal_subset_of_isTransversal htr
    exact hind T (mem_transversalDual_iff.mpr hTmin) hTX
  · intro hno
    refine Finset.Subset.antisymm hG fun T hT ↦ ?_
    by_contra hTG
    apply hno
    refine ⟨T, (mem_transversalDual_iff.mp hT).1, fun B hB hBT ↦ ?_⟩
    have hBTmin := mem_transversalDual_iff.mp (hG hB)
    have hTmin := mem_transversalDual_iff.mp hT
    have hEq : B = T := by
      by_contra hne
      exact hTmin.2 B (hBT.ssubset_of_ne hne) hBTmin.1
    exact hTG (hEq ▸ hB)

/-- For any transversal `X` of `F`, `shrinkTransversal F X` lies in `F.transversalDual`. -/
theorem shrinkTransversal_mem_transversalDual {F : Finset (Finset V)} {X : Finset V}
    (hX : F.IsTransversal X) : shrinkTransversal F X ∈ F.transversalDual :=
  mem_transversalDual_iff.mpr (shrinkTransversal_isMinimalTransversal hX)

/-- Deterministic derandomized witness finder using the method of conditional expectations on
`badWeight`. Whenever `badWeight F G ∅ univ < 2 ^ Fintype.card V`, it returns a valid duality
witness for `(F, G)`. -/
noncomputable def findWitnessByExpectation (F G : Finset (Finset V)) : Finset V :=
  ((Finset.univ : Finset V).toList.foldl
    (fun (st : Finset V × Finset V) u ↦
      let X := st.1
      let U := st.2
      let U' := U.erase u
      let X' := if badWeight F G (insert u X) U' ≤ badWeight F G X U' then insert u X else X
      (X', U'))
    (∅, Finset.univ)).1

/-- Definitional unfolding of `Finset.findWitnessByExpectation`. -/
lemma findWitnessByExpectation_def (F G : Finset (Finset V)) :
    findWitnessByExpectation F G =
      ((Finset.univ : Finset V).toList.foldl
        (fun (st : Finset V × Finset V) u ↦
          let X := st.1
          let U := st.2
          let U' := U.erase u
          let X' :=
            if badWeight F G (insert u X) U' ≤ badWeight F G X U' then insert u X else X
          (X', U'))
        (∅, Finset.univ)).1 := by rfl

/-- Soundness of `findWitnessByExpectation`: if `badWeight F G ∅ univ < 2 ^ Fintype.card V`, then
`findWitnessByExpectation F G` is a duality witness for `(F, G)`. -/
theorem findWitnessByExpectation_spec {F G : Finset (Finset V)}
    (hlt : badWeight F G ∅ Finset.univ < 2 ^ Fintype.card V) :
    IsDualityWitness F G (findWitnessByExpectation F G) := by
  rw [findWitnessByExpectation_def]
  refine expectation_foldl_spec F G (Finset.univ : Finset V).toList ∅ Finset.univ
    (Finset.nodup_toList _) (fun v ↦ by simp) (Finset.disjoint_empty_left _) ?_
  simpa [Finset.card_univ] using hlt

/-- **Frequent-variable counting lemma.** Suppose `F` and `G` are mutually intersecting with
`2 ≤ F.card`, `2 ≤ G.card`, `∅ ∉ F`, `∅ ∉ G`, and let `k = Nat.clog 2 (F.card * G.card)`. If no
vertex occurs in at least a `1 / k`-fraction of `F` or a `1 / k`-fraction of `G`, then
`badWeight F G ∅ univ < 2 ^ Fintype.card V`, so `findWitnessByExpectation F G` produces a duality
witness. -/
theorem badWeight_empty_univ_lt_of_no_frequent {F G : Finset (Finset V)}
    (hinter : AreMutuallyIntersecting F G) (hF2 : 2 ≤ F.card) (hG2 : 2 ≤ G.card)
    (hFne : ∅ ∉ F) (hGne : ∅ ∉ G)
    (hnofreq : ∀ x : V,
      Nat.clog 2 (F.card * G.card) * (F.filter (x ∈ ·)).card < F.card ∧
      Nat.clog 2 (F.card * G.card) * (G.filter (x ∈ ·)).card < G.card) :
    badWeight F G ∅ Finset.univ < 2 ^ Fintype.card V := by
  set k := Nat.clog 2 (F.card * G.card)
  have hv4 : 4 ≤ F.card * G.card := Nat.mul_le_mul hF2 hG2
  have h2k : F.card * G.card ≤ 2 ^ k := Nat.le_pow_clog (by omega) _
  have hA_gt : ∀ A ∈ F, k < A.card := by
    intro A hA
    by_contra hle
    push Not at hle
    have hsum := pigeonhole_freq_of_mutuallyIntersecting hinter hA
    have hbound : k * A.sum (fun x ↦ (G.filter (x ∈ ·)).card) < A.card * G.card := by
      have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun h ↦ hFne (h ▸ hA))
      rw [Finset.mul_sum]
      calc
        A.sum (fun x ↦ k * (G.filter (x ∈ ·)).card)
            < A.sum (fun _ ↦ G.card) :=
          Finset.sum_lt_sum_of_nonempty hAne (fun x _ ↦ (hnofreq x).2)
        _ = A.card * G.card := by simp
    have h1 : k * G.card ≤ k * A.sum (fun x ↦ (G.filter (x ∈ ·)).card) :=
      Nat.mul_le_mul_left k hsum
    have h2 : A.card * G.card ≤ k * G.card := Nat.mul_le_mul_right G.card hle
    omega
  have hB_gt : ∀ B ∈ G, k < B.card := by
    intro B hB
    by_contra hle
    push Not at hle
    have hsum := pigeonhole_freq_of_mutuallyIntersecting hinter.symm hB
    have hbound : k * B.sum (fun x ↦ (F.filter (x ∈ ·)).card) < B.card * F.card := by
      have hBne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun h ↦ hGne (h ▸ hB))
      rw [Finset.mul_sum]
      calc
        B.sum (fun x ↦ k * (F.filter (x ∈ ·)).card)
            < B.sum (fun _ ↦ F.card) :=
          Finset.sum_lt_sum_of_nonempty hBne (fun x _ ↦ (hnofreq x).1)
        _ = B.card * F.card := by simp
    have h1 : k * F.card ≤ k * B.sum (fun x ↦ (F.filter (x ∈ ·)).card) :=
      Nat.mul_le_mul_left k hsum
    have h2 : B.card * F.card ≤ k * F.card := Nat.mul_le_mul_right F.card hle
    omega
  have htermF : ∀ A ∈ F, 2 * F.card * 2 ^ (Finset.univ \ A).card < 2 ^ Fintype.card V := by
    intro A hA
    have hAk : k + 1 ≤ A.card := hA_gt A hA
    have hpow : 2 ^ (k + 1) ≤ 2 ^ A.card := Nat.pow_le_pow_right (by omega) hAk
    have h2F : 2 * F.card < 2 ^ A.card := by
      have h4F : 4 * F.card ≤ 2 * (F.card * G.card) := by
        calc
          4 * F.card = 2 * (F.card * 2) := by ring
          _ ≤ 2 * (F.card * G.card) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left F.card hG2)
      have h2FG : 2 * (F.card * G.card) ≤ 2 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 h2k
      omega
    have hsplit : A.card + (Finset.univ \ A).card = Fintype.card V := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.add_sub_of_le (Finset.card_le_univ A)
    calc
      2 * F.card * 2 ^ (Finset.univ \ A).card
          < 2 ^ A.card * 2 ^ (Finset.univ \ A).card :=
        Nat.mul_lt_mul_of_pos_right h2F (Nat.two_pow_pos _)
      _ = 2 ^ Fintype.card V := by rw [← pow_add, hsplit]
  have htermG : ∀ B ∈ G, 2 * G.card * 2 ^ (Finset.univ \ B).card < 2 ^ Fintype.card V := by
    intro B hB
    have hBk : k + 1 ≤ B.card := hB_gt B hB
    have hpow : 2 ^ (k + 1) ≤ 2 ^ B.card := Nat.pow_le_pow_right (by omega) hBk
    have h2G : 2 * G.card < 2 ^ B.card := by
      have h4G : 4 * G.card ≤ 2 * (F.card * G.card) := by
        calc
          4 * G.card = 2 * (2 * G.card) := by ring
          _ ≤ 2 * (F.card * G.card) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right G.card hF2)
      have h2FG : 2 * (F.card * G.card) ≤ 2 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 h2k
      omega
    have hsplit : B.card + (Finset.univ \ B).card = Fintype.card V := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.add_sub_of_le (Finset.card_le_univ B)
    calc
      2 * G.card * 2 ^ (Finset.univ \ B).card
          < 2 ^ B.card * 2 ^ (Finset.univ \ B).card :=
        Nat.mul_lt_mul_of_pos_right h2G (Nat.two_pow_pos _)
      _ = 2 ^ Fintype.card V := by rw [← pow_add, hsplit]
  have hFne' : F.Nonempty := Finset.card_pos.mp (by omega)
  have hGne' : G.Nonempty := Finset.card_pos.mp (by omega)
  have hsumF : 2 * F.sum (fun A ↦ 2 ^ (Finset.univ \ A).card) < 2 ^ Fintype.card V := by
    have hmul : F.card * (2 * F.sum (fun A ↦ 2 ^ (Finset.univ \ A).card)) <
        F.card * 2 ^ Fintype.card V := by
      calc
        F.card * (2 * F.sum (fun A ↦ 2 ^ (Finset.univ \ A).card))
            = F.sum (fun A ↦ 2 * F.card * 2 ^ (Finset.univ \ A).card) := by
              rw [← mul_assoc, mul_comm F.card 2, Finset.mul_sum]
        _ < F.sum (fun _ ↦ 2 ^ Fintype.card V) :=
              Finset.sum_lt_sum_of_nonempty hFne' htermF
        _ = F.card * 2 ^ Fintype.card V := by simp
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hsumG : 2 * G.sum (fun B ↦ 2 ^ (Finset.univ \ B).card) < 2 ^ Fintype.card V := by
    have hmul : G.card * (2 * G.sum (fun B ↦ 2 ^ (Finset.univ \ B).card)) <
        G.card * 2 ^ Fintype.card V := by
      calc
        G.card * (2 * G.sum (fun B ↦ 2 ^ (Finset.univ \ B).card))
            = G.sum (fun B ↦ 2 * G.card * 2 ^ (Finset.univ \ B).card) := by
              rw [← mul_assoc, mul_comm G.card 2, Finset.mul_sum]
        _ < G.sum (fun _ ↦ 2 ^ Fintype.card V) :=
              Finset.sum_lt_sum_of_nonempty hGne' htermG
        _ = G.card * 2 ^ Fintype.card V := by simp
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [badWeight_def]
  have hfiltF : F.filter (fun A ↦ Disjoint A ∅) = F := by simp
  have hfiltG : G.filter (fun B ↦ B ⊆ ∅ ∪ Finset.univ) = G := by simp
  rw [hfiltF, hfiltG]
  omega

end FintypeDualityAndExpectations

section RecurrenceBound

/-- Quasi-polynomial upper bound `fkBound v` on the number of recursive calls of Fredman--Khachiyan
Algorithm B on an instance of volume `v = F.card * G.card`: `1` for `v < 4` and
`v ^ (2 * Nat.clog 2 v + 2)` for `v ≥ 4`. -/
def fkBound (v : ℕ) : ℕ :=
  if v < 4 then 1 else v ^ (2 * Nat.clog 2 v + 2)

/-- Definitional unfolding of `Finset.fkBound`. -/
lemma fkBound_def (v : ℕ) :
    fkBound v = if v < 4 then 1 else v ^ (2 * Nat.clog 2 v + 2) := by rfl

/-- `fkBound v` is always at least `1`. -/
theorem one_le_fkBound (v : ℕ) : 1 ≤ fkBound v := by
  rw [fkBound_def]
  split_ifs with h
  · exact le_rfl
  · exact Nat.one_le_pow _ _ (by omega)

/-- `fkBound` is monotone on `ℕ`. -/
theorem fkBound_mono : Monotone fkBound := by
  intro a b hab
  rw [fkBound_def, fkBound_def]
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.one_le_pow _ _ (by omega)
  · omega
  · calc
      a ^ (2 * Nat.clog 2 a + 2) ≤ b ^ (2 * Nat.clog 2 a + 2) := Nat.pow_le_pow_left hab _
      _ ≤ b ^ (2 * Nat.clog 2 b + 2) :=
        Nat.pow_le_pow_right (by omega) (by have := Nat.clog_mono_right 2 hab; omega)

private lemma add_pow_ge_first_two (a q : ℕ) :
    ∀ m : ℕ, 1 ≤ m → a ^ m + m * q * a ^ (m - 1) ≤ (a + q) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := add_pow_ge_first_two a q (m + 1) (by omega)
    rw [pow_succ' (a + q) (m + 1)]
    have hmul : (a + q) * (a ^ (m + 1) + (m + 1) * q * a ^ m) ≤ (a + q) * (a + q) ^ (m + 1) :=
      Nat.mul_le_mul_left (a + q) ih
    have hexpand : a ^ (m + 2) + (m + 2) * q * a ^ (m + 1) ≤
        (a + q) * (a ^ (m + 1) + (m + 1) * q * a ^ m) := by
      have hid : (a + q) * (a * a ^ m + (m + 1) * q * a ^ m) =
          (a * (a * a ^ m) + (m + 2) * q * (a * a ^ m)) + (m + 1) * q * q * a ^ m := by ring
      rw [pow_succ' a (m + 1), pow_succ' a m, hid]
      exact Nat.le_add_right _ _
    exact hexpand.trans hmul

private lemma fkBound_eq_of_lt {v : ℕ} (hv : v < 4) : fkBound v = 1 := by
  rw [fkBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

private lemma fkBound_eq_of_ge {v : ℕ} (hv : 4 ≤ v) :
    fkBound v = v ^ (2 * Nat.clog 2 v + 2) := by
  rw [fkBound_def, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma fkBound_half_bound {v : ℕ} (hv : 4 ≤ v) :
    4 * (v * fkBound (v / 2)) ≤ fkBound v := by
  set k := Nat.clog 2 v
  have hk2 : 2 ≤ k := by
    have : 1 < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  rw [fkBound_eq_of_ge hv]
  by_cases hhalf : v / 2 < 4
  · rw [fkBound_eq_of_lt hhalf, mul_one]
    calc
      4 * v ≤ v * v := Nat.mul_le_mul_right v hv
      _ = v ^ 2 := (sq v).symm
      _ ≤ v ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · rw [fkBound_eq_of_ge (by omega : 4 ≤ v / 2)]
    have hclog_half : Nat.clog 2 (v / 2) ≤ k - 1 := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      have h2k : v ≤ 2 ^ k := Nat.le_pow_clog (by omega) v
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      omega
    have hexp : 2 * Nat.clog 2 (v / 2) + 2 ≤ 2 * k := by omega
    have h1 : (v / 2) ^ (2 * Nat.clog 2 (v / 2) + 2) ≤ (v / 2) ^ (2 * k) :=
      Nat.pow_le_pow_right (by omega) hexp
    have h2 : 2 ^ (2 * k) * (v / 2) ^ (2 * k) ≤ v ^ (2 * k) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have h2k_ge : v ≤ 2 ^ k := Nat.le_pow_clog (by omega) v
    have hpow2k : v ^ 2 ≤ 2 ^ (2 * k) := by
      rw [two_mul, pow_add, sq]
      exact Nat.mul_le_mul h2k_ge h2k_ge
    have h3 : v ^ 2 * (v / 2) ^ (2 * k) ≤ v ^ (2 * k) :=
      (Nat.mul_le_mul_right _ hpow2k).trans h2
    have h4 : v ^ 2 * (4 * (v * (v / 2) ^ (2 * k))) ≤ v ^ 2 * v ^ (2 * k + 2) := by
      have hlhs : v ^ 2 * (4 * (v * (v / 2) ^ (2 * k))) =
          4 * v * (v ^ 2 * (v / 2) ^ (2 * k)) := by ring
      have hrhs : v ^ 2 * v ^ (2 * k + 2) = v ^ 4 * v ^ (2 * k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hlhs, hrhs]
      have h4v : 4 * v ≤ v ^ 4 := by
        have hsq : 4 ≤ v ^ 2 := by
          calc
            4 ≤ 4 * 4 := by omega
            _ ≤ v * v := Nat.mul_le_mul hv hv
            _ = v ^ 2 := (sq v).symm
        calc
          4 * v ≤ v ^ 2 * v := Nat.mul_le_mul_right v hsq
          _ = v ^ 3 := by ring
          _ ≤ v ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul h4v h3
    have hv2_pos : 0 < v ^ 2 := Nat.pow_pos (by omega)
    have h5 : 4 * (v * (v / 2) ^ (2 * k)) ≤ v ^ (2 * k + 2) :=
      Nat.le_of_mul_le_mul_left h4 hv2_pos
    exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left v h1)).trans h5

private lemma fkBound_half_le_pred_pow {v : ℕ} (hv : 4 ≤ v) :
    1 + fkBound (v / 2) ≤ (2 * Nat.clog 2 v + 2) * (v - 1) ^ (2 * Nat.clog 2 v + 1) := by
  set k := Nat.clog 2 v
  have hk2 : 2 ≤ k := by
    have : 1 < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  by_cases hhalf : v / 2 < 4
  · rw [fkBound_eq_of_lt hhalf]
    have h3 : 1 ≤ (v - 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
    calc
      1 + 1 = 2 * 1 := rfl
      _ ≤ (2 * k + 2) * (v - 1) ^ (2 * k + 1) := Nat.mul_le_mul (by omega) h3
  · rw [fkBound_eq_of_ge (by omega : 4 ≤ v / 2)]
    have hclog_half : Nat.clog 2 (v / 2) ≤ k - 1 := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      have h2k : v ≤ 2 ^ k := Nat.le_pow_clog (by omega) v
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      omega
    have hle1 : v / 2 ≤ v - 1 := by omega
    have hexp : 2 * Nat.clog 2 (v / 2) + 2 ≤ 2 * k + 1 := by omega
    have hpow : (v / 2) ^ (2 * Nat.clog 2 (v / 2) + 2) ≤ (v - 1) ^ (2 * k + 1) := by
      calc
        (v / 2) ^ (2 * Nat.clog 2 (v / 2) + 2) ≤ (v - 1) ^ (2 * Nat.clog 2 (v / 2) + 2) :=
          Nat.pow_le_pow_left hle1 _
        _ ≤ (v - 1) ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) hexp
    have hpos : 1 ≤ (v - 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
    calc
      1 + (v / 2) ^ (2 * Nat.clog 2 (v / 2) + 2)
          ≤ (v - 1) ^ (2 * k + 1) + (v - 1) ^ (2 * k + 1) := Nat.add_le_add hpos hpow
      _ = 2 * (v - 1) ^ (2 * k + 1) := (two_mul _).symm
      _ ≤ (2 * k + 2) * (v - 1) ^ (2 * k + 1) := Nat.mul_le_mul_right _ (by omega)

/-- Recurrence inequality for Case 1 / Case 2 (high-frequency branching at `1 / 2`):
`1 + fkBound (v / 2) + fkBound (v - 1) ≤ fkBound v` for all `v ≥ 4`. -/
theorem fkBound_rec_case_half {v : ℕ} (hv : 4 ≤ v) :
    1 + fkBound (v / 2) + fkBound (v - 1) ≤ fkBound v := by
  set k := Nat.clog 2 v
  have hk2 : 2 ≤ k := by
    have : 1 < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  have hfk_v : fkBound v = v ^ (2 * k + 2) := fkBound_eq_of_ge hv
  by_cases hpred : v - 1 < 4
  · rw [fkBound_eq_of_lt hpred]
    have hhalf := fkBound_half_bound hv
    have hhalf_small : 4 * fkBound (v / 2) ≤ fkBound v := by
      have : fkBound (v / 2) ≤ v * fkBound (v / 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hv_big : 16 ≤ fkBound v := by
      rw [hfk_v]
      calc
        16 = 4 ^ 2 := by norm_num
        _ ≤ v ^ 2 := Nat.pow_le_pow_left hv 2
        _ ≤ v ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hpred_le : fkBound (v - 1) ≤ (v - 1) ^ (2 * k + 2) := by
      rw [fkBound_eq_of_ge (by omega : 4 ≤ v - 1)]
      have hclog : Nat.clog 2 (v - 1) ≤ k := Nat.clog_mono_right 2 (by omega)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hdiff :
        (v - 1) ^ (2 * k + 2) + (2 * k + 2) * (v - 1) ^ (2 * k + 1) ≤ v ^ (2 * k + 2) := by
      have h := add_pow_ge_first_two (v - 1) 1 (2 * k + 2) (by omega)
      have hv_eq : v - 1 + 1 = v := Nat.sub_add_cancel (by omega)
      rw [hv_eq, mul_one] at h
      exact h
    have hgap : 1 + fkBound (v / 2) ≤ (2 * k + 2) * (v - 1) ^ (2 * k + 1) :=
      fkBound_half_le_pred_pow hv
    rw [hfk_v]
    omega

/-- Recurrence inequality for Case 3 (medium-frequency branching at `1 / k`):
for all `v ≥ 4` with `k = Nat.clog 2 v`,
`1 + fkBound (v - (v + k - 1) / k) + v * fkBound (v / 2) ≤ fkBound v`. -/
theorem fkBound_rec_case_freq {v : ℕ} (hv : 4 ≤ v) :
    let k := Nat.clog 2 v
    1 + fkBound (v - (v + k - 1) / k) + v * fkBound (v / 2) ≤ fkBound v := by
  dsimp only
  set k := Nat.clog 2 v
  set q := (v + k - 1) / k
  set a := v - q
  have hk2 : 2 ≤ k := by
    have : 1 < k := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
    omega
  have hfk_v : fkBound v = v ^ (2 * k + 2) := fkBound_eq_of_ge hv
  have hhalf := fkBound_half_bound hv
  have hv_big : 16 ≤ fkBound v := by
    rw [hfk_v]
    calc
      16 = 4 ^ 2 := by norm_num
      _ ≤ v ^ 2 := Nat.pow_le_pow_left hv 2
      _ ≤ v ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hkq : v ≤ k * q := by
    have hdiv : k * q + (v + k - 1) % k = v + k - 1 := Nat.div_add_mod (v + k - 1) k
    have hmod : (v + k - 1) % k < k := Nat.mod_lt (v + k - 1) (by omega : 0 < k)
    omega
  have hq_le_v : q ≤ v := by
    have : q ≤ (v + k - 1) / 2 := Nat.div_le_div_left hk2 (by omega)
    have hkv : k ≤ v := by
      have h1 : 2 ^ (k - 1) < v := Nat.pow_pred_clog_lt_self 2 (by omega)
      have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      omega
    omega
  have ha_add_q : a + q = v := Nat.sub_add_cancel hq_le_v
  have ha_le_v : a ≤ v := Nat.sub_le v q
  have hfk_a : 4 * fkBound a ≤ fkBound v := by
    by_cases ha4 : a < 4
    · rw [fkBound_eq_of_lt ha4]
      omega
    · have hfk_a_le : fkBound a ≤ a ^ (2 * k + 2) := by
        rw [fkBound_eq_of_ge (by omega : 4 ≤ a)]
        have hclog : Nat.clog 2 a ≤ k := Nat.clog_mono_right 2 ha_le_v
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_k : 2 * a ^ k ≤ v ^ k := by
        have h1 := add_pow_ge_first_two a q k (by omega)
        rw [ha_add_q] at h1
        have h2 : a ^ k = a * a ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        have h3 : a * a ^ (k - 1) ≤ k * q * a ^ (k - 1) :=
          Nat.mul_le_mul_right _ (ha_le_v.trans hkq)
        omega
      have hpow_2k : 4 * a ^ (2 * k) ≤ v ^ (2 * k) := by
        have hsq := Nat.mul_le_mul hpow_k hpow_k
        have hlhs : 2 * a ^ k * (2 * a ^ k) = 4 * a ^ (2 * k) := by
          calc
            2 * a ^ k * (2 * a ^ k) = 4 * (a ^ k * a ^ k) := by ring
            _ = 4 * a ^ (k + k) := by rw [← pow_add]
            _ = 4 * a ^ (2 * k) := by rw [two_mul]
        have hrhs : v ^ k * v ^ k = v ^ (2 * k) := by
          rw [two_mul, pow_add]
        rw [hlhs, hrhs] at hsq
        exact hsq
      have hpow_2 : a ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left ha_le_v 2
      have hpow_all : 4 * a ^ (2 * k + 2) ≤ v ^ (2 * k + 2) := by
        have hmul := Nat.mul_le_mul hpow_2k hpow_2
        have hlhs : 4 * a ^ (2 * k) * a ^ 2 = 4 * a ^ (2 * k + 2) := by
          rw [pow_add]
          ring
        have hrhs : v ^ (2 * k) * v ^ 2 = v ^ (2 * k + 2) := by
          rw [← pow_add]
        rw [hlhs, hrhs] at hmul
        exact hmul
      rw [hfk_v]
      exact (Nat.mul_le_mul_left 4 hfk_a_le).trans hpow_all
  omega

end RecurrenceBound

end Finset
