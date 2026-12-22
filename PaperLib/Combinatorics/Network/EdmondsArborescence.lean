/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.Branching
public import PaperLib.Combinatorics.Network.LocalConnectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Edmonds' Disjoint Arborescences Theorem and Lovász's Counterexample

This module proves Lovász's (1976) rooted arborescence extraction step, Edmonds' (1973) Disjoint
Arborescences Theorem in both local-connectivity and cut-in-degree forms (plus a three-way
`List.TFAE`), the uniform-in-degree flame decomposition corollary, and Lovász's (1973) five-vertex
flame counterexample refuting Robertson's conjecture on partial rooted branchings.

All theorems work on finite arrow subsets `E : Finset (Σ u v, Q u v)` of an arbitrary ambient
directed arrow family `Q : V → V → Type*`, natively supporting parallel arrows, antiparallel
arrows, and self-loops without discarding arrow identities.

## Main declarations

* `TauCeti.ArrowSubgraph.exists_mem_sdiff_and_mem_of_cutInDegree_lt`: if a subset `B ⊆ A` has
  strictly larger cut in-degree than `A`, some arrow leaves `A \ B` and enters `B`.
* `TauCeti.ArrowSubgraph.cutInDegree_sdiff_eq_of_disjoint_headSet`: removing a branching `B`
  preserves `cutInDegree` on every vertex set disjoint from `headSet B`.
* `TauCeti.ArrowSubgraph.isRootedArborescence_of_isBranching_headSet_eq_erase`: a branching on a
  finite vertex type whose head-set is `Finset.univ.erase r` is an arborescence rooted at `r`.
* `TauCeti.ArrowSubgraph.exists_isRootedArborescence_forall_le_localEdgeConn_sdiff`: Lovász's
  (1976) rooted arborescence extraction step reducing the uniform connectivity threshold `k ≥ 1`
  by `1`.
* `TauCeti.ArrowSubgraph.tfae_edmonds_disjoint_arborescences`,
  `TauCeti.ArrowSubgraph.exists_disjoint_isRootedArborescence_iff_forall_le_localEdgeConn`,
  `TauCeti.ArrowSubgraph.exists_disjoint_isRootedArborescence_iff_forall_le_cutInDegree`:
  Edmonds' Disjoint Arborescences Theorem in three-way `List.TFAE`, local-connectivity, and
  cut-in-degree forms.
* `TauCeti.ArrowSubgraph.exists_disjoint_isRootedArborescence_biUnion_eq`: uniform-in-degree
  flame decomposition corollary.
* `TauCeti.ArrowSubgraph.lovaszCounterexampleArcs`,
  `TauCeti.ArrowSubgraph.localEdgeConn_lovaszCounterexampleArcs`,
  `TauCeti.ArrowSubgraph.lovaszCounterexampleArcs_eq_inDegree`,
  `TauCeti.ArrowSubgraph.not_exists_robertson_branchings_lovaszCounterexampleArcs`: Lovász's
  five-vertex simple flame counterexample refuting Robertson's conjecture.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.ArrowSubgraph

open Finset Function

universe u v

/-! ### 1. Cut-In-Degree and Branching Head-Set Helpers -/

section Helpers

variable {V : Type u} {Q : V → V → Type v} [DecidableEq V]

/-- If `B ⊆ A` and `cutInDegree F A < cutInDegree F B`, then some arrow `e ∈ F` has tail in
`A \ B` and head in `B`. -/
theorem exists_mem_sdiff_and_mem_of_cutInDegree_lt {F : Finset (Σ u v, Q u v)} {A B : Finset V}
    (hBA : B ⊆ A) (hlt : cutInDegree F A < cutInDegree F B) :
    ∃ e ∈ F, e.1 ∈ A \ B ∧ e.2.1 ∈ B := by
  have hnot : ¬ cutInArcs F B ⊆ cutInArcs F A := fun hsub ↦ hlt.not_ge (card_le_card hsub)
  obtain ⟨e, heB, heA⟩ := not_subset.mp hnot
  obtain ⟨heF, he1B, he2B⟩ := mem_cutInArcs.mp heB
  have he1A : e.1 ∈ A := by_contra fun h ↦ heA (mem_cutInArcs.mpr ⟨heF, h, hBA he2B⟩)
  exact ⟨e, heF, mem_sdiff.mpr ⟨he1A, he1B⟩, he2B⟩

/-- Deleting an arrow set `B` from `E` leaves `cutInArcs · X` unchanged whenever `X` is disjoint
from `headSet B`. -/
theorem cutInArcs_sdiff_eq_of_disjoint_headSet [∀ u v, DecidableEq (Q u v)]
    {E B : Finset (Σ u v, Q u v)} {X : Finset V} (hdisj : Disjoint (headSet B) X) :
    cutInArcs (E \ B) X = cutInArcs E X := by
  ext a
  simp only [mem_cutInArcs, mem_sdiff]
  refine ⟨fun ⟨⟨haE, _⟩, h1, h2⟩ ↦ ⟨haE, h1, h2⟩, fun ⟨haE, h1, h2⟩ ↦ ⟨⟨haE, fun haB ↦ ?_⟩, h1, h2⟩⟩
  exact disjoint_left.mp hdisj (mem_headSet.mpr ⟨a, haB, rfl⟩) h2

/-- Deleting an arrow set `B` from `E` leaves `cutInDegree · X` unchanged whenever `X` is disjoint
from `headSet B`. -/
theorem cutInDegree_sdiff_eq_of_disjoint_headSet [∀ u v, DecidableEq (Q u v)]
    {E B : Finset (Σ u v, Q u v)} {X : Finset V} (hdisj : Disjoint (headSet B) X) :
    cutInDegree (E \ B) X = cutInDegree E X := by
  rw [cutInDegree_def, cutInDegree_def, cutInArcs_sdiff_eq_of_disjoint_headSet hdisj]

/-- On a finite vertex type `V`, a branching `B` whose head-set equals `Finset.univ.erase r` is an
arborescence rooted at `r`. -/
theorem isRootedArborescence_of_isBranching_headSet_eq_erase [Fintype V]
    {B : Finset (Σ u v, Q u v)} {r : V} (hB : IsBranching B)
    (hhead : headSet B = Finset.univ.erase r) : IsRootedArborescence r B := by
  rw [isRootedArborescence_iff_inDegree_and_reachable]
  refine ⟨?_, ?_, ?_⟩
  · exact notMem_headSet_iff_inDegree_eq_zero.mp (by rw [hhead]; simp)
  · intro v hv
    exact hB.inDegree_eq_one_iff.mpr (by rw [hhead]; simp [hv])
  · intro v
    obtain ⟨x, hxH, hreach⟩ := hB.exists_directed_walk_from_notMem_headSet v
    have hxr : x = r := by_contra fun hne ↦ hxH (by rw [hhead]; simp [hne])
    exact hxr ▸ hreach

end Helpers

/-! ### 2. Lovász's (1976) Rooted Arborescence Extraction Step -/

section Extraction

private theorem sdiff_insert_eq_erase {V : Type u} {Q : V → V → Type v} [DecidableEq V]
    [∀ u v, DecidableEq (Q u v)] (E B : Finset (Σ u v, Q u v)) (e : Σ u v, Q u v) :
    E \ insert e B = (E \ B).erase e := by
  ext a
  simp only [mem_sdiff, mem_insert, mem_erase, not_or]
  tauto

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

private theorem lovasz_extraction_aux [∀ u v, DecidableEq (Q u v)]
    (E : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) (hk : 1 ≤ k)
    (hconn : ∀ v ∈ Finset.univ.erase r, k ≤ localEdgeConn E r v) :
    ∀ n : ℕ, ∀ B : Finset (Σ u v, Q u v),
      B ⊆ E → IsBranching B → headSet B ⊆ Finset.univ.erase r →
      Disjoint (rootSet B) (Finset.univ.erase r) →
      (∀ v ∈ Finset.univ.erase r, k - 1 ≤ localEdgeConn (E \ B) r v) →
      ((Finset.univ.erase r) \ headSet B).card = n →
      ∃ B' : Finset (Σ u v, Q u v), B' ⊆ E ∧ IsRootedArborescence r B' ∧
        ∀ v ∈ Finset.univ.erase r, k - 1 ≤ localEdgeConn (E \ B') r v := by
  intro n
  induction n with
  | zero =>
    intro B hBE hB hH _ hrem hcard
    have hZemp : (Finset.univ.erase r) \ headSet B = ∅ := card_eq_zero.mp hcard
    have hHeq : headSet B = Finset.univ.erase r :=
      Subset.antisymm hH (sdiff_eq_empty_iff_subset.mp hZemp)
    exact ⟨B, hBE, isRootedArborescence_of_isBranching_headSet_eq_erase hB hHeq, hrem⟩
  | succ m ih =>
    intro B hBE hB hH hR hrem hcard
    set Z : Finset V := (Finset.univ.erase r) \ headSet B with hZ_def
    set F : Finset (Σ u v, Q u v) := E \ B with hF_def
    have hZ_ne : Z.Nonempty := card_pos.mp (by omega)
    have hZ_sub : Z ⊆ Finset.univ.erase r := sdiff_subset
    have hdisj_HZ : Disjoint (headSet B) Z := sdiff_disjoint.symm
    have hcut_subZ : ∀ X : Finset V, X.Nonempty → X ⊆ Z → k ≤ cutInDegree F X := by
      intro X ⟨x, hxX⟩ hXZ
      have hxU : x ∈ Finset.univ.erase r := hZ_sub (hXZ hxX)
      have hrX : r ∉ X := fun hr ↦ (mem_erase.mp (hZ_sub (hXZ hr))).1 rfl
      calc k ≤ localEdgeConn E r x := hconn x hxU
        _ ≤ cutInDegree E X := localEdgeConn_le_cutInDegree E hxX hrX
        _ = cutInDegree F X :=
          (cutInDegree_sdiff_eq_of_disjoint_headSet (hdisj_HZ.mono_right hXZ)).symm
    have hstep : ∃ e ∈ F, e.1 ∉ Z ∧ e.2.1 ∈ Z ∧
        ∀ w ∈ Finset.univ.erase r, k - 1 ≤ localEdgeConn (F.erase e) r w := by
      by_cases hlow : ∃ v ∈ Z, localEdgeConn F r v ≤ k - 1
      · let S : Finset V := Z.filter fun v ↦ localEdgeConn F r v ≤ k - 1
        have hS_ne : S.Nonempty := by
          obtain ⟨v, hvZ, hvle⟩ := hlow
          exact ⟨v, mem_filter.mpr ⟨hvZ, hvle⟩⟩
        obtain ⟨v₀, hv₀S, hv₀min⟩ := exists_min_image S (fun v ↦ (minTightSet F r v).card) hS_ne
        obtain ⟨hv₀Z, hv₀le⟩ := mem_filter.mp hv₀S
        have hv₀r : v₀ ≠ r := (mem_erase.mp (hZ_sub hv₀Z)).1
        let A : Finset V := minTightSet F r v₀
        have hAtight : IsTightSet F r v₀ A := isTightSet_minTightSet F hv₀r
        have hcutA : cutInDegree F A ≤ k - 1 := hAtight.cutInDegree_eq.trans_le hv₀le
        have hAZ_ne : (A ∩ Z).Nonempty := ⟨v₀, mem_inter.mpr ⟨hAtight.mem, hv₀Z⟩⟩
        have hcutAZ : k ≤ cutInDegree F (A ∩ Z) := hcut_subZ (A ∩ Z) hAZ_ne inter_subset_right
        have hlt : cutInDegree F A < cutInDegree F (A ∩ Z) := by omega
        obtain ⟨e, heF, he1, he2⟩ :=
          exists_mem_sdiff_and_mem_of_cutInDegree_lt inter_subset_left hlt
        obtain ⟨he1A, he1AZ⟩ := mem_sdiff.mp he1
        obtain ⟨he2A, he2Z⟩ := mem_inter.mp he2
        have he1Z : e.1 ∉ Z := fun h ↦ he1AZ (mem_inter.mpr ⟨he1A, h⟩)
        have he2r : e.2.1 ≠ r := (mem_erase.mp (hZ_sub he2Z)).1
        have he2S : e.2.1 ∈ S := by
          refine mem_filter.mpr ⟨he2Z, ?_⟩
          exact (localEdgeConn_le_cutInDegree F he2A hAtight.root_notMem).trans hcutA
        have hsub_min : minTightSet F r e.2.1 ⊆ A := minTightSet_subset_of_mem he2A
        have hmin_eq : minTightSet F r e.2.1 = A :=
          eq_of_subset_of_card_le hsub_min (hv₀min e.2.1 he2S)
        have he1_min : e.1 ∈ minTightSet F r e.2.1 := hmin_eq.symm ▸ he1A
        have hpres := (mem_minTightSet_iff_forall_localEdgeConn_erase_eq heF he2r).mp he1_min
        refine ⟨e, heF, he1Z, he2Z, fun w hw ↦ ?_⟩
        rw [hpres w (mem_erase.mp hw).1]
        exact hrem w hw
      · push Not at hlow
        have hhigh : ∀ v ∈ Z, k ≤ localEdgeConn F r v := fun v hvZ ↦ by
          have := hlow v hvZ; omega
        have hcutZ : k ≤ cutInDegree F Z := hcut_subZ Z hZ_ne Subset.rfl
        have hpos : 0 < (cutInArcs F Z).card := by rw [← cutInDegree_def]; omega
        obtain ⟨e, heZ⟩ := card_pos.mp hpos
        obtain ⟨heF, he1Z, he2Z⟩ := mem_cutInArcs.mp heZ
        refine ⟨e, heF, he1Z, he2Z, fun w hw ↦ ?_⟩
        by_cases hwk : k ≤ localEdgeConn F r w
        · have := localEdgeConn_le_erase_add_one F e r w; omega
        · have hwr : w ≠ r := (mem_erase.mp hw).1
          have heq : localEdgeConn (F.erase e) r w = localEdgeConn F r w := by
            rw [localEdgeConn_erase_eq_iff_forall_isTightSet heF hwr]
            intro Y hY heY
            have he2Y : e.2.1 ∈ Y := (mem_cutInArcs.mp heY).2.2
            have h1 := hhigh e.2.1 he2Z
            have h2 := localEdgeConn_le_cutInDegree F he2Y hY.root_notMem
            rw [hY.cutInDegree_eq] at h2
            omega
          rw [heq]
          exact hrem w hw
    obtain ⟨⟨u, v, a⟩, heF, huZ, hvZ, hrem'⟩ := hstep
    have haug := hB.insert_of_mem_sdiff a hR hvZ huZ
    have hsub' : insert ⟨u, v, a⟩ B ⊆ E :=
      insert_subset (mem_sdiff.mp heF).1 hBE
    have hH' : headSet (insert ⟨u, v, a⟩ B) ⊆ Finset.univ.erase r := by
      rw [haug.2.1]
      exact insert_subset (hZ_sub hvZ) hH
    have hrem'' : ∀ w ∈ Finset.univ.erase r, k - 1 ≤ localEdgeConn (E \ insert ⟨u, v, a⟩ B) r w :=
      fun w hw ↦ by rw [sdiff_insert_eq_erase]; exact hrem' w hw
    have hcard' : ((Finset.univ.erase r) \ headSet (insert ⟨u, v, a⟩ B)).card = m := by
      have hsdiff : (Finset.univ.erase r) \ headSet (insert ⟨u, v, a⟩ B) = Z.erase v := by
        rw [haug.2.1, hZ_def]
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      rw [hsdiff, card_erase_of_mem hvZ, hcard]
      omega
    exact ih (insert ⟨u, v, a⟩ B) hsub' haug.1 hH' haug.2.2 hrem'' hcard'

/-- **Lovász's (1976) Rooted Arborescence Extraction Step.** If `1 ≤ k` and every non-root vertex
`v` has `k ≤ localEdgeConn E r v`, then `E` contains an arborescence `B` rooted at `r` whose
removal leaves `k - 1 ≤ localEdgeConn (E \ B) r v` for every non-root vertex `v`. -/
theorem exists_isRootedArborescence_forall_le_localEdgeConn_sdiff [∀ u v, DecidableEq (Q u v)]
    {E : Finset (Σ u v, Q u v)} {r : V} {k : ℕ} (hk : 1 ≤ k)
    (hconn : ∀ v ∈ Finset.univ.erase r, k ≤ localEdgeConn E r v) :
    ∃ B : Finset (Σ u v, Q u v), B ⊆ E ∧ IsRootedArborescence r B ∧
      ∀ v ∈ Finset.univ.erase r, k - 1 ≤ localEdgeConn (E \ B) r v := by
  refine lovasz_extraction_aux E r k hk hconn ((Finset.univ.erase r) \ headSet ∅).card ∅
    (empty_subset E) isBranching_empty (by simp) (by simp) ?_ rfl
  intro v hv
  simpa using (Nat.sub_le k 1).trans (hconn v hv)

end Extraction

/-! ### 3. Edmonds' Disjoint Arborescences Theorem and Regular Flame Corollary -/

section Edmonds

variable {V : Type u} {Q : V → V → Type v}

private theorem exists_disjoint_isRootedArborescence_of_forall_le_localEdgeConn
    [Fintype V] [DecidableEq V] (r : V) :
    ∀ (k : ℕ) (E : Finset (Σ u v, Q u v)),
      (∀ v ∈ Finset.univ.erase r, k ≤ localEdgeConn E r v) →
      ∃ B : Fin k → Finset (Σ u v, Q u v),
        (∀ i, B i ⊆ E) ∧ (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B) := by
  classical
  intro k
  induction k with
  | zero =>
    intro E _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro E hconn
    obtain ⟨B₀, hB₀E, hB₀arb, hrem⟩ :=
      exists_isRootedArborescence_forall_le_localEdgeConn_sdiff (Nat.succ_pos n) hconn
    obtain ⟨B', hB'sub, hB'arb, hB'disj⟩ := ih (E \ B₀) (by simpa using hrem)
    refine ⟨Fin.cons B₀ B', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hB₀E (fun j ↦ (hB'sub j).trans sdiff_subset) i
    · intro i
      refine Fin.cases hB₀arb hB'arb i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        exact disjoint_sdiff_self_right.mono_right (hB'sub j')
      · intro i'
        refine Fin.cases (fun _ ↦ (disjoint_sdiff_self_right.mono_right (hB'sub i')).symm)
          (fun j' hne ↦ hB'disj fun h ↦ hne (congrArg Fin.succ h)) j

private theorem forall_le_cutInDegree_of_exists_disjoint_isRootedArborescence
    [Finite V] [DecidableEq V] {E : Finset (Σ u v, Q u v)} {r : V} {k : ℕ}
    {B : Fin k → Finset (Σ u v, Q u v)} (hsub : ∀ i, B i ⊆ E)
    (harb : ∀ i, IsRootedArborescence r (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ cutInDegree E X := by
  classical
  intro X hX hrX
  have hpos : ∀ i : Fin k, 1 ≤ cutInDegree (B i) X := fun i ↦
    ((isRootedArborescence_iff_inDegree_and_cut r (B i)).mp (harb i)).2.2 X hX hrX
  have hdisj_cut : Pairwise fun i j : Fin k ↦ Disjoint (cutInArcs (B i) X) (cutInArcs (B j) X) :=
    fun i j hij ↦ (hdisj hij).mono (cutInArcs_subset (B i) X) (cutInArcs_subset (B j) X)
  have hbi_sub : Finset.univ.biUnion (fun i : Fin k ↦ cutInArcs (B i) X) ⊆ cutInArcs E X :=
    biUnion_subset.mpr fun i _ ↦ cutInArcs_mono (hsub i) X
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, cutInDegree (B i) X := sum_le_sum fun i _ ↦ hpos i
    _ = (Finset.univ.biUnion (fun i : Fin k ↦ cutInArcs (B i) X)).card :=
      (card_biUnion fun i _ j _ hij ↦ hdisj_cut hij).symm
    _ ≤ cutInDegree E X := card_le_card hbi_sub

/-- **Edmonds' Disjoint Arborescences Theorem (three-way `List.TFAE`).** On a finite vertex type
`V`, the existence of `k` pairwise arrow-disjoint arborescences in `E` rooted at `r` is equivalent
both to `k ≤ localEdgeConn E r v` for every `v ≠ r` and to `k ≤ cutInDegree E X` for every nonempty
`X` avoiding `r`. -/
theorem tfae_edmonds_disjoint_arborescences [Finite V] [DecidableEq V]
    (E : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) :
    List.TFAE [
      ∃ B : Fin k → Finset (Σ u v, Q u v),
        (∀ i, B i ⊆ E) ∧ (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B),
      ∀ v : V, v ≠ r → k ≤ localEdgeConn E r v,
      ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ cutInDegree E X
    ] := by
  let _ : Fintype V := Fintype.ofFinite V
  tfae_have 1 → 3 := fun ⟨_, hsub, harb, hdisj⟩ ↦
    forall_le_cutInDegree_of_exists_disjoint_isRootedArborescence hsub harb hdisj
  tfae_have 3 → 2 := fun hcut v hv ↦ by
    obtain ⟨X, hX⟩ := exists_isTightSet E hv
    rw [← hX.cutInDegree_eq]
    exact hcut X ⟨v, hX.mem⟩ hX.root_notMem
  tfae_have 2 → 1 := fun hconn ↦
    exists_disjoint_isRootedArborescence_of_forall_le_localEdgeConn r k E
      fun v hv ↦ hconn v (mem_erase.mp hv).1
  tfae_finish

/-- **Edmonds' Disjoint Arborescences Theorem (local-connectivity form).** `E` contains `k`
pairwise arrow-disjoint arborescences rooted at `r` iff `k ≤ localEdgeConn E r v` for every
`v ∈ Finset.univ.erase r`. -/
theorem exists_disjoint_isRootedArborescence_iff_forall_le_localEdgeConn
    [Fintype V] [DecidableEq V] (E : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) :
    (∃ B : Fin k → Finset (Σ u v, Q u v),
      (∀ i, B i ⊆ E) ∧ (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ v ∈ Finset.univ.erase r, k ≤ localEdgeConn E r v :=
  ((tfae_edmonds_disjoint_arborescences E r k).out 1 2).trans <| by
    simp only [mem_erase, mem_univ, and_true]

/-- **Edmonds' Disjoint Arborescences Theorem (cut-in-degree form).** `E` contains `k` pairwise
arrow-disjoint arborescences rooted at `r` iff `k ≤ cutInDegree E X` for every nonempty `X` not
containing `r`. -/
theorem exists_disjoint_isRootedArborescence_iff_forall_le_cutInDegree
    [Finite V] [DecidableEq V] (E : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) :
    (∃ B : Fin k → Finset (Σ u v, Q u v),
      (∀ i, B i ⊆ E) ∧ (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ X : Finset V, X.Nonempty → r ∉ X → k ≤ cutInDegree E X :=
  (tfae_edmonds_disjoint_arborescences E r k).out 1 3

/-- **Uniform-in-degree flame decomposition corollary.** If `F` has no arrow entering `r` and every
non-root vertex `v` satisfies `localEdgeConn F r v = k` and `inDegree F v = k`, then `F` is the
disjoint union of `k` arborescences rooted at `r`. -/
theorem exists_disjoint_isRootedArborescence_biUnion_eq
    [Fintype V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r : V} {k : ℕ} (hroot : inDegree F r = 0)
    (hreg : ∀ v ∈ Finset.univ.erase r, localEdgeConn F r v = k ∧ inDegree F v = k) :
    ∃ B : Fin k → Finset (Σ u v, Q u v),
      (∀ i, IsRootedArborescence r (B i)) ∧ Pairwise (Disjoint on B) ∧
        Finset.univ.biUnion B = F := by
  obtain ⟨B, hsub, harb, hdisj⟩ :=
    (exists_disjoint_isRootedArborescence_iff_forall_le_localEdgeConn F r k).mpr
      fun v hv ↦ (hreg v hv).1.ge
  refine ⟨B, harb, hdisj, ?_⟩
  refine eq_of_subset_of_card_le (biUnion_subset.mpr fun i _ ↦ hsub i) ?_
  have hFcard : F.card = (Finset.univ.erase r).card * k := by
    rw [← (sum_erase_inDegree_eq_card_iff F r).mpr hroot,
      sum_congr rfl fun v hv ↦ (hreg v hv).2, sum_const, smul_eq_mul]
  have hBcard : (Finset.univ.biUnion B).card = k * (Finset.univ.erase r).card := by
    rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
    have hcard_i : ∀ i : Fin k, (B i).card = (Finset.univ.erase r).card := fun i ↦ by
      have hbr : IsBranching (B i) :=
        ((isArborescence_iff (B i)).mp ((isRootedArborescence_iff r (B i)).mp (harb i)).1).1
      rw [hbr.card_eq_card_headSet, (harb i).headSet_eq_erase]
    simp [hcard_i]
  rw [hFcard, hBcard, Nat.mul_comm]

end Edmonds

/-! ### 4. Lovász's Counterexample to Robertson's Conjecture and Parallel-Arc Witness -/

section Counterexample

/-- Lovász's (1973) five-vertex simple directed graph on `Fin 5` with root `0` and seven arrows
`0 → 3`, `0 → 4`, `3 → 2`, `4 → 2`, `2 → 1`, `1 → 3`, `1 → 4`. It is a flame with local rooted
edge-connectivities `λ(0, 1) = 1` and `λ(0, 2) = λ(0, 3) = λ(0, 4) = 2`, yet admits no family of
pairwise arrow-disjoint branchings rooted at `0` covering each non-root vertex `λ(0, v)` times. -/
def lovaszCounterexampleArcs : Finset (Σ _ _ : Fin 5, Unit) :=
  {⟨0, 3, ()⟩, ⟨0, 4, ()⟩, ⟨3, 2, ()⟩, ⟨4, 2, ()⟩, ⟨2, 1, ()⟩, ⟨1, 3, ()⟩, ⟨1, 4, ()⟩}

private theorem localEdgeConn_eq_of_cut_witness {F : Finset (Σ _ _ : Fin 5, Unit)} {v : Fin 5}
    {c : ℕ} (hv : v ≠ 0) (hub : cutInDegree F {v} = c)
    (hlb : ∀ X : Finset (Fin 5), v ∈ X → (0 : Fin 5) ∉ X → c ≤ cutInDegree F X) :
    localEdgeConn F 0 v = c := by
  refine le_antisymm ?_ ?_
  · exact (localEdgeConn_le_cutInDegree F (X := {v}) (mem_singleton_self v)
      (by simpa [eq_comm] using hv)).trans_eq hub
  · obtain ⟨X, hX⟩ := exists_isTightSet F hv
    rw [← hX.cutInDegree_eq]
    exact hlb X hX.mem hX.root_notMem

/-- Exact local rooted edge-connectivities of `lovaszCounterexampleArcs` from root `0`:
`λ(0, 1) = 1` and `λ(0, 2) = λ(0, 3) = λ(0, 4) = 2`. -/
theorem localEdgeConn_lovaszCounterexampleArcs :
    localEdgeConn lovaszCounterexampleArcs (0 : Fin 5) 1 = 1 ∧
      localEdgeConn lovaszCounterexampleArcs (0 : Fin 5) 2 = 2 ∧
      localEdgeConn lovaszCounterexampleArcs (0 : Fin 5) 3 = 2 ∧
      localEdgeConn lovaszCounterexampleArcs (0 : Fin 5) 4 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact localEdgeConn_eq_of_cut_witness (by decide) (by decide) (by decide)
  · exact localEdgeConn_eq_of_cut_witness (by decide) (by decide) (by decide)
  · exact localEdgeConn_eq_of_cut_witness (by decide) (by decide) (by decide)
  · exact localEdgeConn_eq_of_cut_witness (by decide) (by decide) (by decide)

/-- `lovaszCounterexampleArcs` has zero in-degree at the root `0` and satisfies
`localEdgeConn = inDegree` at every non-root vertex (it is a flame rooted at `0`). -/
theorem lovaszCounterexampleArcs_eq_inDegree :
    inDegree lovaszCounterexampleArcs (0 : Fin 5) = 0 ∧
      ∀ v : Fin 5, v ≠ 0 →
        localEdgeConn lovaszCounterexampleArcs 0 v = inDegree lovaszCounterexampleArcs v := by
  obtain ⟨h1, h2, h3, h4⟩ := localEdgeConn_lovaszCounterexampleArcs
  refine ⟨by decide, fun v hv ↦ ?_⟩
  fin_cases v
  · exact (hv rfl).elim
  · change localEdgeConn lovaszCounterexampleArcs 0 1 = inDegree lovaszCounterexampleArcs 1
    rw [h1]; decide
  · change localEdgeConn lovaszCounterexampleArcs 0 2 = inDegree lovaszCounterexampleArcs 2
    rw [h2]; decide
  · change localEdgeConn lovaszCounterexampleArcs 0 3 = inDegree lovaszCounterexampleArcs 3
    rw [h3]; decide
  · change localEdgeConn lovaszCounterexampleArcs 0 4 = inDegree lovaszCounterexampleArcs 4
    rw [h4]; decide

private theorem not_isBranching_of_closed_subset {V : Type u} {Q : V → V → Type v} [DecidableEq V]
    {B : Finset (Σ u v, Q u v)} (hB : IsBranching B) {S : Finset V} (hSne : S.Nonempty)
    (hShead : S ⊆ headSet B) (hSclosed : ∀ a ∈ B, a.2.1 ∈ S → a.1 ∈ S) : False := by
  obtain ⟨v, hvS⟩ := hSne
  obtain ⟨r, hrH, hreach⟩ := hB.exists_directed_walk_from_notMem_headSet v
  obtain ⟨p, hp⟩ := reachableWithout_def.mp hreach
  have hmem : ∀ {x y : V} (q : ArrowWalk Q x y),
      (∀ a ∈ ArrowWalk.arrows (Q := Q) q, a ∈ B) → y ∈ S → x ∈ S := by
    intro x y q
    induction q with
    | nil => intro _ hy; exact hy
    | @cons u w q e ih =>
      intro hq hwS
      have heB : (⟨u, w, e⟩ : Σ x y, Q x y) ∈ B := hq ⟨u, w, e⟩ (by simp [ArrowWalk.arrows_cons])
      have huS : u ∈ S := hSclosed ⟨u, w, e⟩ heB hwS
      exact ih (fun a ha ↦ hq a (by simp [ArrowWalk.arrows_cons, ha])) huS
  have hrS : r ∈ S := hmem p (fun a ha ↦ by simpa using hp a ha) hvS
  exact hrH (hShead hrS)

/-- **Lovász's (1973) Counterexample to Robertson's Conjecture.** On `lovaszCounterexampleArcs`
(a five-vertex simple flame rooted at `0`), there does not exist any finite family of pairwise
arrow-disjoint branchings with root-sets contained in `{0}` such that every non-root vertex `v`
belongs to the head-set of at least `λ(0, v)` of them. -/
theorem not_exists_robertson_branchings_lovaszCounterexampleArcs {ι : Type*} [Fintype ι] :
    ¬ ∃ B : ι → Finset (Σ _ _ : Fin 5, Unit),
        (∀ i, B i ⊆ lovaszCounterexampleArcs) ∧
        (∀ i, IsBranching (B i)) ∧
        (∀ i, rootSet (B i) ⊆ {0}) ∧
        Pairwise (Disjoint on B) ∧
        ∀ v : Fin 5, v ≠ 0 →
          localEdgeConn lovaszCounterexampleArcs 0 v ≤
            (Finset.univ.filter fun i ↦ v ∈ headSet (B i)).card := by
  classical
  rintro ⟨B, hsub, hbr, hroot, hdisj, hcov⟩
  set E := lovaszCounterexampleArcs
  have hflame := lovaszCounterexampleArcs_eq_inDegree.2
  have hcover_arc : ∀ v : Fin 5, v ≠ 0 → ∀ a ∈ inArcs E v, ∃ i : ι, a ∈ B i := by
    intro v hv a ha
    have hdisj_in : Pairwise fun i j : ι ↦ Disjoint (inArcs (B i) v) (inArcs (B j) v) :=
      fun i j hij ↦ (hdisj hij).mono (inArcs_subset (B i) v) (inArcs_subset (B j) v)
    have hbi_sub : Finset.univ.biUnion (fun i : ι ↦ inArcs (B i) v) ⊆ inArcs E v :=
      biUnion_subset.mpr fun i _ ↦ inArcs_mono (hsub i) v
    have hcard_eq : (Finset.univ.biUnion (fun i : ι ↦ inArcs (B i) v)).card =
        (Finset.univ.filter fun i : ι ↦ v ∈ headSet (B i)).card := by
      rw [card_biUnion fun i _ j _ hij ↦ hdisj_in hij, card_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← inDegree_def]
      split_ifs with hmem
      · exact (hbr i).inDegree_eq_one_iff.mpr hmem
      · exact notMem_headSet_iff_inDegree_eq_zero.mp hmem
    have hbi_eq : Finset.univ.biUnion (fun i : ι ↦ inArcs (B i) v) = inArcs E v :=
      eq_of_subset_of_card_le hbi_sub (by
        rw [hcard_eq, ← inDegree_def, ← hflame v hv]; exact hcov v hv)
    have ha' : a ∈ Finset.univ.biUnion (fun i : ι ↦ inArcs (B i) v) := hbi_eq.symm ▸ ha
    obtain ⟨i, _, hai⟩ := mem_biUnion.mp ha'
    exact ⟨i, (mem_inArcs.mp hai).1⟩
  have hsrc_head : ∀ (i : ι) (x : Fin 5), x ≠ 0 → (∃ a ∈ B i, a.1 = x) → x ∈ headSet (B i) := by
    intro i x hx0 hex
    by_contra hxH
    have hxR : x ∈ rootSet (B i) := mem_rootSet.mpr ⟨hex, hxH⟩
    exact hx0 (mem_singleton.mp (hroot i hxR))
  let a₁₃ : Σ _ _ : Fin 5, Unit := ⟨1, 3, ()⟩
  let a₁₄ : Σ _ _ : Fin 5, Unit := ⟨1, 4, ()⟩
  let a₂₁ : Σ _ _ : Fin 5, Unit := ⟨2, 1, ()⟩
  let a₃₂ : Σ _ _ : Fin 5, Unit := ⟨3, 2, ()⟩
  let a₄₂ : Σ _ _ : Fin 5, Unit := ⟨4, 2, ()⟩
  obtain ⟨i, hi13⟩ := hcover_arc 3 (by decide) a₁₃ (by decide)
  obtain ⟨j, hj14⟩ := hcover_arc 4 (by decide) a₁₄ (by decide)
  have h1_in : ∀ k : ι, (1 : Fin 5) ∈ headSet (B k) → a₂₁ ∈ B k := by
    intro k hk
    obtain ⟨a, haB, ha1⟩ := mem_headSet.mp hk
    have haE : a ∈ E := hsub k haB
    have ha_eq : a = a₂₁ := by
      simp only [E, lovaszCounterexampleArcs, mem_insert, mem_singleton] at haE
      rcases haE with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
    exact ha_eq ▸ haB
  have hi21 : a₂₁ ∈ B i := h1_in i (hsrc_head i 1 (by decide) ⟨a₁₃, hi13, rfl⟩)
  have hj21 : a₂₁ ∈ B j := h1_in j (hsrc_head j 1 (by decide) ⟨a₁₄, hj14, rfl⟩)
  have hij : i = j := by_contra fun hne ↦ disjoint_left.mp (hdisj hne) hi21 hj21
  have hi14 : a₁₄ ∈ B i := hij ▸ hj14
  have h2head : (2 : Fin 5) ∈ headSet (B i) := hsrc_head i 2 (by decide) ⟨a₂₁, hi21, rfl⟩
  obtain ⟨b, hbB, hb2⟩ := mem_headSet.mp h2head
  have hbE : b ∈ E := hsub i hbB
  have hb_cases : b = a₃₂ ∨ b = a₄₂ := by
    simp only [E, lovaszCounterexampleArcs, mem_insert, mem_singleton] at hbE
    rcases hbE with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  have huniq : ∀ v : Fin 5, ∀ ⦃a b : Σ _ _ : Fin 5, Unit⦄,
      a ∈ B i → b ∈ B i → a.2.1 = v → b.2.1 = v → a = b :=
    ((isBranching_iff (B i)).mp (hbr i)).2
  rcases hb_cases with rfl | rfl
  · refine not_isBranching_of_closed_subset (hbr i) (S := ({1, 2, 3} : Finset (Fin 5)))
      ⟨1, by decide⟩ ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_headSet.mpr ⟨a₂₁, hi21, rfl⟩
      · exact mem_headSet.mpr ⟨a₃₂, hbB, rfl⟩
      · exact mem_headSet.mpr ⟨a₁₃, hi13, rfl⟩
    · intro a haB haS
      simp only [mem_insert, mem_singleton] at haS
      rcases haS with h1 | h2 | h3
      · rw [huniq 1 haB hi21 h1 rfl]; decide
      · rw [huniq 2 haB hbB h2 rfl]; decide
      · rw [huniq 3 haB hi13 h3 rfl]; decide
  · refine not_isBranching_of_closed_subset (hbr i) (S := ({1, 2, 4} : Finset (Fin 5)))
      ⟨1, by decide⟩ ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_headSet.mpr ⟨a₂₁, hi21, rfl⟩
      · exact mem_headSet.mpr ⟨a₄₂, hbB, rfl⟩
      · exact mem_headSet.mpr ⟨a₁₄, hi14, rfl⟩
    · intro a haB haS
      simp only [mem_insert, mem_singleton] at haS
      rcases haS with h1 | h2 | h4
      · rw [huniq 1 haB hi21 h1 rfl]; decide
      · rw [huniq 2 haB hbB h2 rfl]; decide
      · rw [huniq 4 haB hi14 h4 rfl]; decide

/-- Non-vacuity witness on parallel arrows: `parallelTwoArcs` (two parallel arrows `0 → 1` on
`Fin 2`) decomposes into `2` pairwise arrow-disjoint arborescences rooted at `0`, while
`lovaszCounterexampleArcs` admits `1` rooted arborescence but not `2` pairwise disjoint ones. -/
theorem exists_two_disjoint_arborescences_parallelTwoArcs :
    (∃ B : Fin 2 → Finset (Σ u v : Fin 2, ParallelTwoHom u v),
      (∀ i, IsRootedArborescence (0 : Fin 2) (B i)) ∧ Pairwise (Disjoint on B) ∧
        Finset.univ.biUnion B = parallelTwoArcs) ∧
    (∃ B : Fin 1 → Finset (Σ _ _ : Fin 5, Unit),
      (∀ i, B i ⊆ lovaszCounterexampleArcs) ∧
        (∀ i, IsRootedArborescence (0 : Fin 5) (B i)) ∧ Pairwise (Disjoint on B)) ∧
    ¬ (∃ B : Fin 2 → Finset (Σ _ _ : Fin 5, Unit),
      (∀ i, B i ⊆ lovaszCounterexampleArcs) ∧
        (∀ i, IsRootedArborescence (0 : Fin 5) (B i)) ∧ Pairwise (Disjoint on B)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine exists_disjoint_isRootedArborescence_biUnion_eq (by decide) fun v hv ↦ ?_
    have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    exact ⟨localEdgeConn_parallelTwoArcs.2.1, by decide⟩
  · rw [exists_disjoint_isRootedArborescence_iff_forall_le_localEdgeConn]
    obtain ⟨h1, h2, h3, h4⟩ := localEdgeConn_lovaszCounterexampleArcs
    intro v hv
    fin_cases v <;> simp_all
  · rw [exists_disjoint_isRootedArborescence_iff_forall_le_localEdgeConn]
    intro h
    have h1 := h 1 (by decide)
    rw [localEdgeConn_lovaszCounterexampleArcs.1] at h1
    omega

end Counterexample

end TauCeti.ArrowSubgraph
