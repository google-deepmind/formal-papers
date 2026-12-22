/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic
public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import PaperLib.Combinatorics.Network.LocalConnectivity

import Mathlib.Tactic.FinCases

/-!
# Flames, Lovász's Flame Theorem, Joó's Flame Greedoid, and Local Edge-Gammoids

This module develops directed flames, Lovász's flame theorem, Joó's flame greedoid theorem, and
local edge-gammoids with their direct sum matroid on finite spanning arrow subsets
`F : Finset (Σ u v, Q u v)` of an ambient arrow family `Q : V → V → Type*` (allowing parallel
arcs, antiparallel arcs, and self-loops), extending `LocalConnectivity.lean` over
`TauCeti.ArrowSubgraph`, `PaperLib.Greedoid.IsGreedoid`, and Mathlib `Matroid` /
`Matroid.disjointSigma`.

## Main declarations

* `IsFlame`, `IsMaximalFlame`, root-arc invariance (`localEdgeConn_sdiff_inArcs_root`,
  `IsFlame.sdiff_inArcs_root`, `IsMaximalFlame.union_subset_inArcs_root`), and cardinality
  identities (`card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame_and_inDegree_root`).
* `IsFlame.insert_of_mem_maxTightSet`, `exists_insert_isFlame_of_localEdgeConn_lt`,
  `IsFlame.exists_superset_isMaximalFlame`, `exists_isMaximalFlame` (Lovász's flame theorem).
* `flameFamily`, `rootZeroFlameFamily`, `isGreedoid_flameFamily`, `isGreedoid_rootZeroFlameFamily`,
  base characterizations, and `not_hereditary_flameFamily` / `not_hereditary_rootZeroFlameFamily`.
* `lastArrow`, `localGammoid`, `localGammoid_indep_coe_iff_exists_paths`, `localGammoid_rank_eq`,
  `flameDirectSumMatroid`, `flameDirectSumMatroid_rank_eq`,
  `IsMaximalFlame.isBase_flameDirectSumMatroid`, `parallelTwoArcs_flame_and_gammoid_witness`.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.ArrowSubgraph

open Finset

universe u v

/-! ### 1. Flames, Maximal Flames, Root-Arc Invariance, and Cardinality -/

section RootArcLemmas

variable {V : Type u} {Q : V → V → Type v} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]

/-- Deleting all arrows entering `r` leaves `inArcs F v` unchanged for every `v ≠ r`. -/
theorem inArcs_sdiff_inArcs_root (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    inArcs (F \ inArcs F r) v = inArcs F v := by
  ext a; simp only [mem_inArcs, mem_sdiff, not_and]
  exact ⟨fun ⟨⟨haF, _⟩, h⟩ ↦ ⟨haF, h⟩,
    fun ⟨haF, h⟩ ↦ ⟨⟨haF, fun _ hr ↦ hv (h.symm.trans hr)⟩, h⟩⟩

/-- Deleting all arrows entering `r` leaves `inDegree F v` unchanged for every `v ≠ r`. -/
theorem inDegree_sdiff_inArcs_root (F : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r) :
    inDegree (F \ inArcs F r) v = inDegree F v := by
  rw [inDegree_def, inDegree_def, inArcs_sdiff_inArcs_root F hv]

/-- After deleting `inArcs F r`, the root `r` has in-degree `0`. -/
@[simp]
theorem inDegree_sdiff_inArcs_root_self (F : Finset (Σ u v, Q u v)) (r : V) :
    inDegree (F \ inArcs F r) r = 0 :=
  inDegree_eq_zero_iff.mpr fun _ ha h ↦
    (mem_sdiff.mp ha).2 (mem_inArcs.mpr ⟨(mem_sdiff.mp ha).1, h⟩)

/-- Adding any set of arrows all entering `r` preserves `inDegree F v` for every `v ≠ r`. -/
theorem inDegree_union_of_forall_head_eq (F R : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r)
    (hR : ∀ a ∈ R, a.2.1 = r) : inDegree (F ∪ R) v = inDegree F v := by
  rw [inDegree_def, inDegree_def]; congr 1; ext a; simp only [mem_inArcs, mem_union]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha.elim id fun h' ↦ (hv (h.symm.trans (hR a h'))).elim, h⟩,
    fun ⟨haF, h⟩ ↦ ⟨Or.inl haF, h⟩⟩

end RootArcLemmas

section RootArcConnectivity

variable {V : Type u} {Q : V → V → Type v} [Finite V] [DecidableEq V]

private lemma localEdgeConn_eq_of_cutInDegree_eq {F₁ F₂ : Finset (Σ u v, Q u v)} {r : V}
    (hcut : ∀ X : Finset V, r ∉ X → cutInDegree F₁ X = cutInDegree F₂ X) (v : V) :
    localEdgeConn F₁ r v = localEdgeConn F₂ r v := by
  by_cases hv : v = r
  · subst hv; simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨X, hX⟩ := exists_isTightSet F₂ hv
      exact (localEdgeConn_le_cutInDegree F₁ hX.mem hX.root_notMem).trans_eq
        ((hcut X hX.root_notMem).trans hX.cutInDegree_eq)
    · obtain ⟨X, hX⟩ := exists_isTightSet F₁ hv
      exact (localEdgeConn_le_cutInDegree F₂ hX.mem hX.root_notMem).trans_eq
        ((hcut X hX.root_notMem).symm.trans hX.cutInDegree_eq)

/-- Deleting all arrows entering the root `r` preserves `localEdgeConn F r v` for every `v`. -/
@[simp]
theorem localEdgeConn_sdiff_inArcs_root [∀ u v, DecidableEq (Q u v)]
    (F : Finset (Σ u v, Q u v)) (r v : V) :
    localEdgeConn (F \ inArcs F r) r v = localEdgeConn F r v := by
  refine localEdgeConn_eq_of_cutInDegree_eq (fun X hrX ↦ ?_) v
  rw [cutInDegree_def, cutInDegree_def]; congr 1; ext a
  simp only [mem_cutInArcs, mem_sdiff, mem_inArcs, not_and]
  exact ⟨fun ⟨⟨haF, _⟩, h1, h2⟩ ↦ ⟨haF, h1, h2⟩,
    fun ⟨haF, h1, h2⟩ ↦ ⟨⟨haF, fun _ h ↦ hrX (h ▸ h2)⟩, h1, h2⟩⟩

/-- Adding any set of arrows all entering `r` preserves `localEdgeConn F r v` for every `v`. -/
theorem localEdgeConn_union_of_forall_head_eq [∀ u v, DecidableEq (Q u v)]
    (F R : Finset (Σ u v, Q u v)) (r v : V) (hR : ∀ a ∈ R, a.2.1 = r) :
    localEdgeConn (F ∪ R) r v = localEdgeConn F r v := by
  refine localEdgeConn_eq_of_cutInDegree_eq (fun X hrX ↦ ?_) v
  rw [cutInDegree_def, cutInDegree_def]; congr 1; ext a; simp only [mem_cutInArcs, mem_union]
  exact ⟨fun ⟨ha, h1, h2⟩ ↦ ⟨ha.elim id fun h' ↦ (hrX (hR a h' ▸ h2)).elim, h1, h2⟩,
    fun ⟨haF, h1, h2⟩ ↦ ⟨Or.inl haF, h1, h2⟩⟩

end RootArcConnectivity

section Flames

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- A finite arrow subset `F` rooted at `r` is a *flame* (Calvillo-Vives 1978, Lovász 1973) if
`localEdgeConn F r v = inDegree F v` holds for every vertex `v ≠ r`. -/
@[expose]
def IsFlame (r : V) (F : Finset (Σ u v, Q u v)) : Prop :=
  ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v = inDegree F v

/-- Definitional unfolding of `IsFlame`. -/
theorem isFlame_def (r : V) (F : Finset (Σ u v, Q u v)) :
    IsFlame r F =
      (∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v = inDegree F v) := rfl

/-- Characterization of `IsFlame` quantified over `v ≠ r`. -/
@[grind =]
theorem isFlame_iff {r : V} {F : Finset (Σ u v, Q u v)} :
    IsFlame r F ↔ ∀ v ≠ r, localEdgeConn F r v = inDegree F v := by
  simp only [isFlame_def, mem_erase, mem_univ, and_true]

/-- A finite arrow subset `F` is a flame rooted at `r` iff `inDegree F v ≤ localEdgeConn F r v`
for every `v ≠ r`. -/
theorem isFlame_iff_forall_le {r : V} {F : Finset (Σ u v, Q u v)} :
    IsFlame r F ↔ ∀ v ≠ r, inDegree F v ≤ localEdgeConn F r v :=
  isFlame_iff.trans <| forall₂_congr fun v _ ↦
    ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (localEdgeConn_le_inDegree F r v) h⟩

/-- The empty arrow set is a flame for every root `r`. -/
@[simp]
theorem isFlame_empty (r : V) : IsFlame r (∅ : Finset (Σ u v, Q u v)) := by simp [isFlame_iff]

/-- In a flame rooted at `r`, local rooted edge-connectivity equals in-degree at every `v ≠ r`. -/
theorem IsFlame.localEdgeConn_eq_inDegree {r : V} {F : Finset (Σ u v, Q u v)} (hF : IsFlame r F)
    {v : V} (hv : v ≠ r) : localEdgeConn F r v = inDegree F v := isFlame_iff.mp hF v hv

/-- A finite arrow subset `F` is a *maximal flame* of `E` rooted at `r` if `F ⊆ E`, `F` is a flame
rooted at `r`, and `F` preserves `localEdgeConn E r v` for every `v ≠ r`. -/
@[expose]
def IsMaximalFlame (E : Finset (Σ u v, Q u v)) (r : V) (F : Finset (Σ u v, Q u v)) : Prop :=
  F ⊆ E ∧ IsFlame r F ∧
    ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v = localEdgeConn E r v

/-- Definitional unfolding of `IsMaximalFlame`. -/
theorem isMaximalFlame_def (E : Finset (Σ u v, Q u v)) (r : V) (F : Finset (Σ u v, Q u v)) :
    IsMaximalFlame E r F = (F ⊆ E ∧ IsFlame r F ∧
      ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v = localEdgeConn E r v) := rfl

/-- Characterization of `IsMaximalFlame` quantified over `v ≠ r`. -/
@[grind =]
theorem isMaximalFlame_iff {E : Finset (Σ u v, Q u v)} {r : V} {F : Finset (Σ u v, Q u v)} :
    IsMaximalFlame E r F ↔
      F ⊆ E ∧ IsFlame r F ∧ ∀ v ≠ r, localEdgeConn F r v = localEdgeConn E r v := by
  simp only [isMaximalFlame_def, mem_erase, mem_univ, and_true]

/-- Every maximal flame of `E` is a subset of `E`. -/
theorem IsMaximalFlame.subset {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsMaximalFlame E r F) : F ⊆ E := hF.1

/-- Every maximal flame of `E` is a flame rooted at `r`. -/
theorem IsMaximalFlame.isFlame {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsMaximalFlame E r F) : IsFlame r F := hF.2.1

/-- A maximal flame of `E` preserves `localEdgeConn E r v` for every `v ≠ r`. -/
theorem IsMaximalFlame.localEdgeConn_eq {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsMaximalFlame E r F) {v : V} (hv : v ≠ r) :
    localEdgeConn F r v = localEdgeConn E r v := (isMaximalFlame_iff.mp hF).2.2 v hv

/-- In a maximal flame `F` of `E`, the in-degree of every `v ≠ r` equals `localEdgeConn E r v`. -/
theorem IsMaximalFlame.inDegree_eq_localEdgeConn {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsMaximalFlame E r F) {v : V} (hv : v ≠ r) : inDegree F v = localEdgeConn E r v :=
  (hF.isFlame.localEdgeConn_eq_inDegree hv).symm.trans (hF.localEdgeConn_eq hv)

/-- Deleting all arrows entering `r` preserves the flame property. -/
theorem IsFlame.sdiff_inArcs_root [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {r : V} (hF : IsFlame r F) : IsFlame r (F \ inArcs F r) := isFlame_iff.mpr fun v hv ↦ by
  rw [localEdgeConn_sdiff_inArcs_root, inDegree_sdiff_inArcs_root F hv]
  exact hF.localEdgeConn_eq_inDegree hv

/-- Deleting all arrows entering `r` preserves maximal flames. -/
theorem IsMaximalFlame.sdiff_inArcs_root [∀ u v, DecidableEq (Q u v)]
    {E F : Finset (Σ u v, Q u v)} {r : V} (hF : IsMaximalFlame E r F) :
    IsMaximalFlame E r (F \ inArcs F r) :=
  isMaximalFlame_iff.mpr ⟨sdiff_subset.trans hF.subset, hF.isFlame.sdiff_inArcs_root,
    fun v hv ↦ by rw [localEdgeConn_sdiff_inArcs_root]; exact hF.localEdgeConn_eq hv⟩

/-- Adding any set of arrows all entering `r` preserves `IsFlame r`. -/
theorem IsFlame.union_of_forall_head_eq [∀ u v, DecidableEq (Q u v)]
    {F R : Finset (Σ u v, Q u v)} {r : V} (hF : IsFlame r F) (hR : ∀ a ∈ R, a.2.1 = r) :
    IsFlame r (F ∪ R) := isFlame_iff.mpr fun v hv ↦ by
  rw [localEdgeConn_union_of_forall_head_eq F R r v hR, inDegree_union_of_forall_head_eq F R hv hR]
  exact hF.localEdgeConn_eq_inDegree hv

/-- Adding any subset `R ⊆ inArcs E r` preserves `IsFlame r`. -/
theorem IsFlame.union_subset_inArcs_root [∀ u v, DecidableEq (Q u v)]
    {E F R : Finset (Σ u v, Q u v)} {r : V} (hF : IsFlame r F) (hR : R ⊆ inArcs E r) :
    IsFlame r (F ∪ R) := hF.union_of_forall_head_eq fun _ ha ↦ (mem_inArcs.mp (hR ha)).2

/-- Adding any subset `R ⊆ inArcs E r` to a maximal flame of `E` yields a maximal flame of `E`. -/
theorem IsMaximalFlame.union_subset_inArcs_root [∀ u v, DecidableEq (Q u v)]
    {E F R : Finset (Σ u v, Q u v)} {r : V} (hF : IsMaximalFlame E r F) (hR : R ⊆ inArcs E r) :
    IsMaximalFlame E r (F ∪ R) :=
  let hhead : ∀ a ∈ R, a.2.1 = r := fun _ ha ↦ (mem_inArcs.mp (hR ha)).2
  isMaximalFlame_iff.mpr ⟨union_subset hF.subset (hR.trans (inArcs_subset E r)),
    hF.isFlame.union_of_forall_head_eq hhead, fun v hv ↦ by
      rw [localEdgeConn_union_of_forall_head_eq F R r v hhead]; exact hF.localEdgeConn_eq hv⟩

/-- Inserting a single arrow entering `r` preserves `IsFlame r`. -/
theorem IsFlame.insert_of_head_eq [∀ u v, DecidableEq (Q u v)] {F : Finset (Σ u v, Q u v)}
    {r : V} (hF : IsFlame r F) {e : Σ u v, Q u v} (he : e.2.1 = r) : IsFlame r (insert e F) :=
  union_singleton (s := F) (x := e) ▸
    hF.union_of_forall_head_eq fun _ ha ↦ by rw [mem_singleton.mp ha, he]

/-- Cardinality of a flame rooted at `r`: `#F = ϱ_F(r) + ∑_{v ≠ r} λ_F(r, v)`. -/
theorem IsFlame.card_eq_inDegree_root_add_sum_erase_localEdgeConn {F : Finset (Σ u v, Q u v)}
    {r : V} (hF : IsFlame r F) :
    F.card = inDegree F r + ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v := by
  rw [← sum_inDegree_eq_card F, ← add_sum_erase univ (inDegree F) (mem_univ r)]
  exact congrArg _ (sum_congr rfl fun v hv ↦ (hF v hv).symm)

/-- Cardinality of a root-zero flame: `#F = ∑_{v ≠ r} λ_F(r, v)` when `inDegree F r = 0`. -/
theorem IsFlame.card_eq_sum_erase_localEdgeConn {F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsFlame r F) (hr : inDegree F r = 0) :
    F.card = ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v := by
  rw [hF.card_eq_inDegree_root_add_sum_erase_localEdgeConn, hr, zero_add]

/-- **Trivial connectivity lower bound.** Any arrow subset `H` with `λ_E(r, v) ≤ λ_H(r, v)` for
all `v ≠ r` has cardinality at least `∑_{v ≠ r} λ_E(r, v)`. -/
theorem sum_erase_localEdgeConn_le_card_of_forall_le {E H : Finset (Σ u v, Q u v)} {r : V}
    (hH : ∀ v ≠ r, localEdgeConn E r v ≤ localEdgeConn H r v) :
    ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn E r v ≤ H.card :=
  (sum_le_sum fun v hv ↦ (hH v (mem_erase.mp hv).1).trans (localEdgeConn_le_inDegree H r v)).trans
    (sum_erase_inDegree_le_card H r)

/-- **Uniform connectivity lower bound.** Any arrow subset `H` with `k ≤ λ_H(r, v)` for all
`v ≠ r` has cardinality at least `k * ((Finset.univ : Finset V).erase r).card`. -/
theorem mul_card_erase_le_card_of_forall_le_localEdgeConn {H : Finset (Σ u v, Q u v)} {r : V}
    {k : ℕ} (hH : ∀ v ≠ r, k ≤ localEdgeConn H r v) :
    k * ((Finset.univ : Finset V).erase r).card ≤ H.card := by
  calc k * ((Finset.univ : Finset V).erase r).card
      = ∑ _v ∈ (Finset.univ : Finset V).erase r, k := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn H r v :=
      sum_le_sum fun v hv ↦ hH v (mem_erase.mp hv).1
    _ ≤ H.card := sum_erase_localEdgeConn_le_card_of_forall_le (fun _ _ ↦ le_rfl)

/-- **Minimum-size characterization of root-zero maximal flames.** Among subsets `F ⊆ E`
preserving all local rooted edge-connectivities, `#F = ∑_{v ≠ r} λ_E(r, v)` holds iff `F` is a
maximal flame of `E` with `inDegree F r = 0`. -/
theorem card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame_and_inDegree_root
    {E F : Finset (Σ u v, Q u v)} {r : V} (hFE : F ⊆ E)
    (hconn : ∀ v ≠ r, localEdgeConn E r v ≤ localEdgeConn F r v) :
    F.card = ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn E r v ↔
      IsMaximalFlame E r F ∧ inDegree F r = 0 := by
  constructor
  · intro hcard
    have hconn_eq : ∀ v ≠ r, localEdgeConn F r v = localEdgeConn E r v := fun v hv ↦
      le_antisymm (localEdgeConn_mono hFE r v) (hconn v hv)
    have hsum_le : ∑ v ∈ univ.erase r, localEdgeConn E r v ≤
        ∑ v ∈ univ.erase r, inDegree F v :=
      sum_le_sum fun v hv ↦ (hconn v (mem_erase.mp hv).1).trans (localEdgeConn_le_inDegree F r v)
    have hsum_eq_card : ∑ v ∈ univ.erase r, inDegree F v = F.card :=
      le_antisymm (sum_erase_inDegree_le_card F r) (hcard.symm ▸ hsum_le)
    have hsum_eq : ∑ v ∈ univ.erase r, localEdgeConn F r v =
        ∑ v ∈ univ.erase r, inDegree F v := by
      rw [hsum_eq_card, hcard]
      exact sum_congr rfl fun v hv ↦ hconn_eq v (mem_erase.mp hv).1
    refine ⟨isMaximalFlame_iff.mpr ⟨hFE, fun v hv ↦ ?_, hconn_eq⟩,
      (sum_erase_inDegree_eq_card_iff F r).mp hsum_eq_card⟩
    exact (sum_eq_sum_iff_of_le fun w _ ↦ localEdgeConn_le_inDegree F r w).mp hsum_eq v hv
  · rintro ⟨hM, hr⟩
    rw [hM.isFlame.card_eq_sum_erase_localEdgeConn hr]
    exact sum_congr rfl fun v hv ↦ hM.localEdgeConn_eq (mem_erase.mp hv).1

/-- Every root-zero subflame `F ⊆ E` has cardinality at most `∑_{v ≠ r} λ_E(r, v)`. -/
theorem IsFlame.card_le_sum_erase_localEdgeConn {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsFlame r F) (hFE : F ⊆ E) (hr : inDegree F r = 0) :
    F.card ≤ ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn E r v := by
  rw [hF.card_eq_sum_erase_localEdgeConn hr]
  exact sum_le_sum fun v _ ↦ localEdgeConn_mono hFE r v

/-- A root-zero subflame `F ⊆ E` attains `#F = ∑_{v ≠ r} λ_E(r, v)` iff it is a maximal flame
of `E`. -/
theorem IsFlame.card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame {E F : Finset (Σ u v, Q u v)}
    {r : V} (hF : IsFlame r F) (hFE : F ⊆ E) (hr : inDegree F r = 0) :
    F.card = ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn E r v ↔
      IsMaximalFlame E r F := by
  rw [hF.card_eq_sum_erase_localEdgeConn hr, isMaximalFlame_def,
    sum_eq_sum_iff_of_le fun v _ ↦ localEdgeConn_mono hFE r v]
  exact ⟨fun h ↦ ⟨hFE, hF, h⟩, fun h ↦ h.2.2⟩

end Flames

/-! ### 2. Joó's Single-Edge Flame Augmentation and Lovász's Flame Theorem -/

section LovaszFlameTheorem

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- **Joó's single-edge flame augmentation lemma.** If `F` is a flame rooted at `r` and an arrow
`e ∉ F` enters `maxTightSet F r v`, then `insert e F` is also a flame rooted at `r`. -/
theorem IsFlame.insert_of_mem_maxTightSet [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r v : V} {e : Σ u v, Q u v} (hF : IsFlame r F) (he : e ∉ F)
    (hu : e.1 ∉ maxTightSet F r v) (hw : e.2.1 ∈ maxTightSet F r v) :
    IsFlame r (insert e F) := isFlame_iff_forall_le.mpr fun x hx ↦ by
  rw [inDegree_insert he x]; split_ifs with hex
  · subst hex
    rw [← hF.localEdgeConn_eq_inDegree hx,
      localEdgeConn_insert_eq_add_one_of_mem_maxTightSet he hu hw]
  · rw [add_zero, ← hF.localEdgeConn_eq_inDegree hx]
    exact localEdgeConn_mono (subset_insert e F) r x

/-- If `F` is a flame rooted at `r` and `λ_F(r, v) < λ_E(r, v)` for some `v ≠ r`, then there is
an arrow `e ∈ E \ F` with `e.2.1 ≠ r` such that `insert e F` is a flame rooted at `r`. -/
theorem exists_insert_isFlame_of_localEdgeConn_lt [∀ u v, DecidableEq (Q u v)]
    {E F : Finset (Σ u v, Q u v)} {r v : V} (hF : IsFlame r F) (hv : v ≠ r)
    (hlt : localEdgeConn F r v < localEdgeConn E r v) :
    ∃ e ∈ E \ F, e.2.1 ≠ r ∧ IsFlame r (insert e F) := by
  have htight := isTightSet_maxTightSet F hv
  have hcut_lt : cutInDegree F (maxTightSet F r v) < cutInDegree E (maxTightSet F r v) :=
    htight.cutInDegree_eq.trans_lt <|
      hlt.trans_le (localEdgeConn_le_cutInDegree E htight.mem htight.root_notMem)
  obtain ⟨e, he_sdiff, he_cut⟩ := exists_mem_sdiff_and_mem_inter_of_cutInDegree_lt hcut_lt
  obtain ⟨-, hu, hw⟩ := mem_cutInArcs.mp he_cut
  exact ⟨e, he_sdiff, fun h ↦ htight.root_notMem (h ▸ hw),
    hF.insert_of_mem_maxTightSet (mem_sdiff.mp he_sdiff).2 hu hw⟩

/-- **Extension to a maximal flame.** Every subflame `F ⊆ E` extends to a maximal flame `F' ⊆ E`
with the same root-entering arrows `inArcs F' r = inArcs F r`. -/
theorem IsFlame.exists_superset_isMaximalFlame {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsFlame r F) (hFE : F ⊆ E) :
    ∃ F' ⊆ E, F ⊆ F' ∧ IsMaximalFlame E r F' ∧ inArcs F' r = inArcs F r := by
  classical
  let candidates : Finset (Finset (Σ u v, Q u v)) :=
    E.powerset.filter fun G ↦ F ⊆ G ∧ IsFlame r G ∧ inArcs G r = inArcs F r
  obtain ⟨F', hF'mem, hF'max⟩ := exists_max_image candidates Finset.card
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr hFE, Subset.rfl, hF, rfl⟩⟩
  obtain ⟨hF'pow, hFF', hF'flame, hF'in⟩ := mem_filter.mp hF'mem
  have hF'E : F' ⊆ E := mem_powerset.mp hF'pow
  refine ⟨F', hF'E, hFF', isMaximalFlame_iff.mpr ⟨hF'E, hF'flame, fun v hv ↦ ?_⟩, hF'in⟩
  refine le_antisymm (localEdgeConn_mono hF'E r v) (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨e, he, hne, hins⟩ := exists_insert_isFlame_of_localEdgeConn_lt hF'flame hv hlt
  obtain ⟨heE, heF'⟩ := mem_sdiff.mp he
  have hcard_le := hF'max (insert e F') <| mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset heE hF'E), hFF'.trans (subset_insert e F'), hins,
      by rw [inArcs_insert, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hF'in]⟩
  rw [card_insert_of_notMem heF'] at hcard_le; omega

/-- **Lovász's Flame Theorem.** Every finite arrow subset `E` with root `r` contains a maximal
flame `F` with `inDegree F r = 0` (and hence `#F = ∑_{v ≠ r} λ_E(r, v)`). -/
theorem exists_isMaximalFlame (E : Finset (Σ u v, Q u v)) (r : V) :
    ∃ F, IsMaximalFlame E r F ∧ inDegree F r = 0 := by
  obtain ⟨F, -, -, hMF, hin⟩ :=
    (isFlame_empty (Q := Q) r).exists_superset_isMaximalFlame (empty_subset E)
  exact ⟨F, hMF, by rw [inDegree_def, hin, inArcs_empty, card_empty]⟩

end LovaszFlameTheorem

/-! ### 3. Joó's Flame Greedoid Theorem -/

section FlameGreedoid

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- The family of all subflames of `E` rooted at `r`. -/
@[expose]
def flameFamily (E : Finset (Σ u v, Q u v)) (r : V) : Set (Finset (Σ u v, Q u v)) :=
  {F | F ⊆ E ∧ IsFlame r F}

/-- Definitional unfolding of `flameFamily`. -/
theorem flameFamily_def (E : Finset (Σ u v, Q u v)) (r : V) :
    flameFamily E r = {F | F ⊆ E ∧ IsFlame r F} := rfl

/-- Membership characterization for `flameFamily`. -/
@[simp, grind =]
theorem mem_flameFamily {E F : Finset (Σ u v, Q u v)} {r : V} :
    F ∈ flameFamily E r ↔ F ⊆ E ∧ IsFlame r F := Iff.rfl

/-- The family of all root-zero subflames of `E` rooted at `r` (`inDegree F r = 0`). -/
@[expose]
def rootZeroFlameFamily (E : Finset (Σ u v, Q u v)) (r : V) : Set (Finset (Σ u v, Q u v)) :=
  {F | F ⊆ E ∧ inDegree F r = 0 ∧ IsFlame r F}

/-- Definitional unfolding of `rootZeroFlameFamily`. -/
theorem rootZeroFlameFamily_def (E : Finset (Σ u v, Q u v)) (r : V) :
    rootZeroFlameFamily E r = {F | F ⊆ E ∧ inDegree F r = 0 ∧ IsFlame r F} := rfl

/-- Membership characterization for `rootZeroFlameFamily`. -/
@[simp, grind =]
theorem mem_rootZeroFlameFamily {E F : Finset (Σ u v, Q u v)} {r : V} :
    F ∈ rootZeroFlameFamily E r ↔ F ⊆ E ∧ inDegree F r = 0 ∧ IsFlame r F := Iff.rfl

/-- **Joó's Flame Greedoid Theorem (full subflame family).** The subflames of `E` rooted at `r`
form a finite greedoid on `E`. -/
theorem isGreedoid_flameFamily [∀ u v, DecidableEq (Q u v)] (E : Finset (Σ u v, Q u v)) (r : V) :
    PaperLib.Greedoid.IsGreedoid E (flameFamily E r) := by
  refine ⟨fun _ hF ↦ hF.1, ⟨empty_subset E, isFlame_empty r⟩, ?_⟩
  intro F₁ F₂ hF₁ hF₂ hlt
  rw [hF₁.2.card_eq_inDegree_root_add_sum_erase_localEdgeConn,
    hF₂.2.card_eq_inDegree_root_add_sum_erase_localEdgeConn] at hlt
  by_cases hroot : inDegree F₁ r < inDegree F₂ r
  · obtain ⟨e, he₂, he₁⟩ := not_subset.mp fun hsub ↦ hroot.not_ge (card_le_card hsub)
    obtain ⟨heF₂, hehead⟩ := mem_inArcs.mp he₂
    exact ⟨e, mem_sdiff.mpr ⟨heF₂, fun h ↦ he₁ (mem_inArcs.mpr ⟨h, hehead⟩)⟩,
      ⟨insert_subset (hF₂.1 heF₂) hF₁.1, hF₁.2.insert_of_head_eq hehead⟩⟩
  · obtain ⟨v, hv, hltv⟩ := exists_lt_of_sum_lt (show
        ∑ v ∈ univ.erase r, localEdgeConn F₁ r v <
          ∑ v ∈ univ.erase r, localEdgeConn F₂ r v by omega)
    obtain ⟨e, he, -, hins⟩ :=
      exists_insert_isFlame_of_localEdgeConn_lt hF₁.2 (mem_erase.mp hv).1 hltv
    exact ⟨e, he, ⟨insert_subset (hF₂.1 (mem_sdiff.mp he).1) hF₁.1, hins⟩⟩

/-- **Joó's Flame Greedoid Theorem (root-zero subflame family).** The root-zero subflames of `E`
rooted at `r` form a finite greedoid on `E`. -/
theorem isGreedoid_rootZeroFlameFamily [∀ u v, DecidableEq (Q u v)] (E : Finset (Σ u v, Q u v))
    (r : V) : PaperLib.Greedoid.IsGreedoid E (rootZeroFlameFamily E r) := by
  refine ⟨fun _ hF ↦ hF.1, ⟨empty_subset E, inDegree_empty r, isFlame_empty r⟩,
    fun F₁ F₂ hF₁ hF₂ hlt ↦ ?_⟩
  rw [hF₁.2.2.card_eq_sum_erase_localEdgeConn hF₁.2.1,
    hF₂.2.2.card_eq_sum_erase_localEdgeConn hF₂.2.1] at hlt
  obtain ⟨v, hv, hltv⟩ := exists_lt_of_sum_lt hlt
  obtain ⟨e, he, hne, hins⟩ :=
    exists_insert_isFlame_of_localEdgeConn_lt hF₁.2.2 (mem_erase.mp hv).1 hltv
  exact ⟨e, he, insert_subset (hF₂.1 (mem_sdiff.mp he).1) hF₁.1, by
    rw [inDegree_insert (mem_sdiff.mp he).2 r, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
      add_zero, hF₁.2.1], hins⟩

/-- The greedoid bases of `rootZeroFlameFamily E r` are precisely the root-zero maximal flames
of `E`. -/
theorem isGreedoidBase_rootZeroFlameFamily_iff (E : Finset (Σ u v, Q u v)) (r : V)
    (F : Finset (Σ u v, Q u v)) :
    PaperLib.Greedoid.IsGreedoidBase (rootZeroFlameFamily E r) F ↔
      IsMaximalFlame E r F ∧ inDegree F r = 0 := by
  constructor
  · rintro ⟨⟨hFE, hr, hF⟩, hmax⟩
    obtain ⟨M, hM, hMr⟩ := exists_isMaximalFlame E r
    have hMcard := (hM.isFlame.card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame hM.subset hMr).mpr
      hM
    exact ⟨(hF.card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame hFE hr).mp
      (le_antisymm (hF.card_le_sum_erase_localEdgeConn hFE hr)
        (hMcard ▸ hmax M ⟨hM.subset, hMr, hM.isFlame⟩)), hr⟩
  · rintro ⟨hM, hr⟩
    refine ⟨⟨hM.subset, hr, hM.isFlame⟩, fun G ⟨hGE, hGr, hG⟩ ↦ ?_⟩
    exact (hG.card_le_sum_erase_localEdgeConn hGE hGr).trans_eq
      ((hM.isFlame.card_eq_sum_erase_localEdgeConn_iff_isMaximalFlame hM.subset hr).mpr hM).symm

/-- The greedoid bases of `flameFamily E r` are precisely the maximal flames of `E` containing all
arrows of `E` entering `r`. -/
theorem isGreedoidBase_flameFamily_iff (E : Finset (Σ u v, Q u v)) (r : V)
    (F : Finset (Σ u v, Q u v)) :
    PaperLib.Greedoid.IsGreedoidBase (flameFamily E r) F ↔
      IsMaximalFlame E r F ∧ inArcs F r = inArcs E r := by
  classical
  constructor
  · rintro ⟨⟨hFE, hF⟩, hmax⟩
    obtain ⟨M₀, hM₀, -⟩ := exists_isMaximalFlame E r
    let M : Finset (Σ u v, Q u v) := M₀ ∪ inArcs E r
    have hM : IsMaximalFlame E r M := hM₀.union_subset_inArcs_root Subset.rfl
    have hMin : inArcs M r = inArcs E r := Subset.antisymm (inArcs_mono hM.subset r) fun a ha ↦
      mem_inArcs.mpr ⟨mem_union_right M₀ ha, (mem_inArcs.mp ha).2⟩
    have hMcard : M.card = inDegree E r + ∑ v ∈ univ.erase r, localEdgeConn E r v := by
      rw [hM.isFlame.card_eq_inDegree_root_add_sum_erase_localEdgeConn, inDegree_def, hMin,
        ← inDegree_def]
      exact congrArg _ (sum_congr rfl fun v hv ↦ hM.localEdgeConn_eq (mem_erase.mp hv).1)
    have hle_root : inDegree F r ≤ inDegree E r := inDegree_mono hFE r
    have hle_sum : ∑ v ∈ univ.erase r, localEdgeConn F r v ≤
        ∑ v ∈ univ.erase r, localEdgeConn E r v :=
      sum_le_sum fun v _ ↦ localEdgeConn_mono hFE r v
    have hMF_le := hmax M ⟨hM.subset, hM.isFlame⟩
    rw [hMcard, hF.card_eq_inDegree_root_add_sum_erase_localEdgeConn] at hMF_le
    have hroot_eq : inDegree F r = inDegree E r := by omega
    have hsum_eq : ∑ v ∈ univ.erase r, localEdgeConn F r v =
        ∑ v ∈ univ.erase r, localEdgeConn E r v := by omega
    have hconn := (sum_eq_sum_iff_of_le fun v _ ↦ localEdgeConn_mono hFE r v).mp hsum_eq
    exact ⟨⟨hFE, hF, hconn⟩,
      eq_of_subset_of_card_le (inArcs_mono hFE r) (by simpa [inDegree_def] using hroot_eq.ge)⟩
  · rintro ⟨hM, hin⟩
    refine ⟨⟨hM.subset, hM.isFlame⟩, fun G ⟨hGE, hG⟩ ↦ ?_⟩
    rw [hG.card_eq_inDegree_root_add_sum_erase_localEdgeConn,
      hM.isFlame.card_eq_inDegree_root_add_sum_erase_localEdgeConn]
    have hroot_eq : inDegree F r = inDegree E r := by rw [inDegree_def, hin, ← inDegree_def]
    refine Nat.add_le_add (hroot_eq.symm ▸ inDegree_mono hGE r) (sum_le_sum fun v hv ↦ ?_)
    rw [hM.localEdgeConn_eq (mem_erase.mp hv).1]
    exact localEdgeConn_mono hGE r v

end FlameGreedoid

/-! ### 4. Local Edge-Gammoids and Their Direct Sum Matroid -/

section LastArrow

variable {V : Type u} {Q : V → V → Type v}

/-- The final arrow of a directed walk between distinct vertices `s ≠ t`. -/
def lastArrow {s t : V} (hst : s ≠ t) (p : ArrowWalk Q s t) : Σ x y, Q x y :=
  p.arrows.getLast (p.arrows_ne_nil hst)

/-- The final arrow of `q.cons e` is `⟨u, t, e⟩`. -/
@[simp]
theorem lastArrow_cons {s u t : V} (hst : s ≠ t) (q : ArrowWalk Q s u) (e : Q u t) :
    lastArrow hst (q.cons e) = ⟨u, t, e⟩ := by simp [lastArrow]

/-- The target (head) of `lastArrow hst p` is the walk's endpoint `t`. -/
@[simp]
theorem lastArrow_target {s t : V} (hst : s ≠ t) (p : ArrowWalk Q s t) :
    (lastArrow hst p).2.1 = t := by
  cases p with
  | nil => exact (hst rfl).elim
  | cons q e => rw [lastArrow_cons]

/-- The final arrow `lastArrow hst p` is traversed by `p`. -/
theorem lastArrow_mem_arrows {s t : V} (hst : s ≠ t) (p : ArrowWalk Q s t) :
    lastArrow hst p ∈ p.arrows :=
  List.getLast_mem (p.arrows_ne_nil hst)

/-- In a simple directed path `p` from `s` to `t ≠ s`, an arrow of `p` has head `t` iff it is
`lastArrow hst p`. -/
theorem mem_arrows_target_eq_iff_eq_lastArrow {s t : V} (hst : s ≠ t)
    {p : ArrowWalk Q s t} (hp : p.IsPath) {a : Σ x y, Q x y} (ha : a ∈ p.arrows) :
    a.2.1 = t ↔ a = lastArrow hst p := by
  refine ⟨fun hhead ↦ ?_, fun heq ↦ heq ▸ lastArrow_target hst p⟩
  cases p with
  | nil => exact (hst rfl).elim
  | cons q e =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exfalso; apply hp.target_notMem_vertices_of_cons
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (hhead ▸ List.mem_map_of_mem (f := fun b ↦ b.2.1) ha)
    · rw [lastArrow_cons]

private lemma lastArrow_mapWalkOfSubset {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂)
    {s t : V} (hst : s ≠ t) (p : ArrowWalk (restrictHom F₁) s t) :
    arrowIncl F₂ (lastArrow hst (mapWalkOfSubset h p)) = arrowIncl F₁ (lastArrow hst p) := by
  cases p with
  | nil => exact (hst rfl).elim
  | cons q e => simp

private lemma exists_lift_walk_of_arrows_mem {E F : Finset (Σ u v, Q u v)} {s t : V}
    (p : ArrowWalk (restrictHom E) s t) (hp : ∀ a ∈ p.arrows, arrowIncl E a ∈ F) :
    ∃ q : ArrowWalk (restrictHom F) s t,
      q.arrows.map (arrowIncl F) = p.arrows.map (arrowIncl E) := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil s, by simp⟩
  | cons p e ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
    obtain ⟨q, hq⟩ := ih fun a ha ↦ hp a (Or.inl ha)
    exact ⟨q.cons ⟨e.val, hp _ (Or.inr rfl)⟩, by simp [hq]⟩

end LastArrow

section LocalGammoid

variable {V : Type u} {Q : V → V → Type v} [DecidableEq V] [∀ u v, DecidableEq (Q u v)]

private lemma inArcs_sdiff_union_eq {E X : Finset (Σ u v, Q u v)} {v : V} (hX : X ⊆ inArcs E v) :
    inArcs ((E \ inArcs E v) ∪ X) v = X := by
  ext a; simp only [mem_inArcs, mem_union, mem_sdiff]
  exact ⟨fun ⟨ha, h⟩ ↦ ha.elim (fun ⟨haE, hnot⟩ ↦ (hnot ⟨haE, h⟩).elim) id,
    fun haX ↦ ⟨Or.inr haX, (mem_inArcs.mp (hX haX)).2⟩⟩

section LocalGammoidCore

variable [Finite V]

private lemma localGammoid_indep_empty (E : Finset (Σ u v, Q u v)) (r v : V) :
    (∅ : Finset (Σ u w, Q u w)) ⊆ inArcs E v ∧
      localEdgeConn ((E \ inArcs E v) ∪ ∅) r v = (∅ : Finset (Σ u w, Q u w)).card := by
  refine ⟨empty_subset _, ?_⟩
  rw [union_empty, card_empty]
  have hzero : inArcs (E \ inArcs E v) v = ∅ := by
    ext a; simp only [mem_inArcs, mem_sdiff, notMem_empty, iff_false, not_and]
    exact fun ⟨haE, hnot⟩ h ↦ hnot haE h
  exact Nat.eq_zero_of_le_zero <| (localEdgeConn_le_inDegree (E \ inArcs E v) r v).trans_eq <| by
    rw [inDegree_def, hzero, card_empty]

private lemma localGammoid_indep_subset {E : Finset (Σ u v, Q u v)} {r v : V} (hv : v ≠ r)
    {Y X : Finset (Σ u w, Q u w)}
    (hX : X ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ X) r v = X.card)
    (hYX : Y ⊆ X) :
    Y ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ Y) r v = Y.card := by
  have hYsub : Y ⊆ inArcs E v := hYX.trans hX.1
  refine ⟨hYsub, le_antisymm ((localEdgeConn_le_inDegree _ r v).trans_eq
    (by rw [inDegree_def, inArcs_sdiff_union_eq hYsub])) ?_⟩
  obtain ⟨Z, hZ⟩ := exists_isTightSet ((E \ inArcs E v) ∪ Y) hv
  have hunion : (E \ inArcs E v) ∪ X = ((E \ inArcs E v) ∪ Y) ∪ (X \ Y) := by
    ext a; simp only [mem_union, mem_sdiff]
    by_cases haY : a ∈ Y
    · exact ⟨fun _ ↦ Or.inl (Or.inr haY), fun _ ↦ Or.inr (hYX haY)⟩
    · tauto
  have hdisj : Disjoint ((E \ inArcs E v) ∪ Y) (X \ Y) :=
    disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      obtain ⟨haX, haY⟩ := mem_sdiff.mp ha₂
      exact (mem_union.mp ha₁).elim (fun haE ↦ (mem_sdiff.mp haE).2 (hX.1 haX)) haY
  have hle : X.card ≤ localEdgeConn ((E \ inArcs E v) ∪ Y) r v + (X \ Y).card :=
    calc X.card = localEdgeConn ((E \ inArcs E v) ∪ X) r v := hX.2.symm
      _ ≤ cutInDegree ((E \ inArcs E v) ∪ X) Z :=
        localEdgeConn_le_cutInDegree _ hZ.mem hZ.root_notMem
      _ = cutInDegree ((E \ inArcs E v) ∪ Y) Z + cutInDegree (X \ Y) Z := by
        rw [hunion, cutInDegree_union_of_disjoint hdisj Z]
      _ ≤ localEdgeConn ((E \ inArcs E v) ∪ Y) r v + (X \ Y).card :=
        Nat.add_le_add hZ.cutInDegree_eq.le (card_le_card (cutInArcs_subset _ _))
  have hcard_sdiff := card_sdiff_add_card_eq_card hYX
  omega

private lemma localGammoid_indep_aug {E : Finset (Σ u v, Q u v)} {r v : V} (hv : v ≠ r)
    {X Y : Finset (Σ u w, Q u w)}
    (hX : X ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ X) r v = X.card)
    (hY : Y ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ Y) r v = Y.card)
    (hlt : X.card < Y.card) :
    ∃ e ∈ Y, e ∉ X ∧ insert e X ⊆ inArcs E v ∧
      localEdgeConn ((E \ inArcs E v) ∪ insert e X) r v = (insert e X).card := by
  let FX : Finset (Σ u w, Q u w) := (E \ inArcs E v) ∪ X
  let FY : Finset (Σ u w, Q u w) := (E \ inArcs E v) ∪ Y
  have htight := isTightSet_maxTightSet FX hv
  have hcut_lt : cutInDegree FX (maxTightSet FX r v) < cutInDegree FY (maxTightSet FX r v) :=
    (htight.cutInDegree_eq.trans hX.2).trans_lt <|
      hlt.trans_le (hY.2 ▸ localEdgeConn_le_cutInDegree FY htight.mem htight.root_notMem)
  obtain ⟨e, he_sdiff, he_cut⟩ := exists_mem_sdiff_and_mem_inter_of_cutInDegree_lt hcut_lt
  obtain ⟨heFY, heFX⟩ := mem_sdiff.mp he_sdiff
  have heY : e ∈ Y := (mem_union.mp heFY).elim (fun h ↦ (heFX (mem_union_left X h)).elim) id
  have heX : e ∉ X := fun h ↦ heFX (mem_union_right _ h)
  obtain ⟨-, hu, hw⟩ := mem_cutInArcs.mp he_cut
  have hstep := localEdgeConn_insert_eq_add_one_of_mem_maxTightSet heFX hu hw
  rw [(mem_inArcs.mp (hY.1 heY)).2, show insert e FX = (E \ inArcs E v) ∪ insert e X by
    ext a; simp [FX], hX.2] at hstep
  exact ⟨e, heY, heX, insert_subset (hY.1 heY) hX.1,
    hstep.trans (card_insert_of_notMem heX).symm⟩

/-- The **local edge-gammoid** `𝒢_E(v)` at vertex `v` with respect to root `r`, as a finite
`Matroid (Σ u v, Q u v)` on ground set `(inArcs E v : Set _)`. For `v ≠ r`, `X ⊆ inArcs E v` is
independent iff `localEdgeConn ((E \ inArcs E v) ∪ X) r v = X.card`; for `v = r`,
`localGammoid E r r = Matroid.loopyOn (inArcs E r)`. -/
noncomputable def localGammoid (E : Finset (Σ u v, Q u v)) (r v : V) : Matroid (Σ u v, Q u v) :=
  if hv : v = r then
    Matroid.loopyOn (inArcs E r : Set (Σ u w, Q u w))
  else
    (IndepMatroid.ofFinset
      (E := (inArcs E v : Set (Σ u w, Q u w)))
      (Indep := fun X ↦ X ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ X) r v = X.card)
      (indep_empty := localGammoid_indep_empty E r v)
      (indep_subset := fun _ _ hX hYX ↦ localGammoid_indep_subset hv hX hYX)
      (indep_aug := fun _ _ hX hY hlt ↦ localGammoid_indep_aug hv hX hY hlt)
      (subset_ground := fun _ hX ↦ Finset.coe_subset.mpr hX.1)).matroid

/-- The ground set of `localGammoid E r v` is `(inArcs E v : Set _)`. -/
@[simp]
theorem localGammoid_ground (E : Finset (Σ u v, Q u v)) (r v : V) :
    (localGammoid E r v).E = (inArcs E v : Set (Σ u w, Q u w)) := by
  unfold localGammoid; split_ifs with hv
  · subst hv; rfl
  · rfl

/-- Every local edge-gammoid `localGammoid E r v` is a finite matroid. -/
instance instFiniteLocalGammoid (E : Finset (Σ u v, Q u v)) (r v : V) :
    (localGammoid E r v).Finite :=
  ⟨by rw [localGammoid_ground]; exact (inArcs E v).finite_toSet⟩

/-- At the root `r`, `localGammoid E r r` is the loopy matroid on `inArcs E r`. -/
@[simp]
theorem localGammoid_self (E : Finset (Σ u v, Q u v)) (r : V) :
    localGammoid E r r = Matroid.loopyOn (inArcs E r : Set (Σ u w, Q u w)) := by
  simp [localGammoid]

/-- Finite independence characterization of `localGammoid E r v` for `v ≠ r`. -/
theorem localGammoid_indep_coe_iff (E : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r)
    (X : Finset (Σ u w, Q u w)) :
    (localGammoid E r v).Indep (X : Set (Σ u w, Q u w)) ↔
      X ⊆ inArcs E v ∧ localEdgeConn ((E \ inArcs E v) ∪ X) r v = X.card := by
  unfold localGammoid; split_ifs with h
  · exact (hv h).elim
  · simp

/-- **Directed-path characterization of `localGammoid E r v`.** For `v ≠ r`, a finite arrow set
`X` is independent in `localGammoid E r v` iff there exist `X.card` pairwise arrow-disjoint
simple directed `r`--`v` paths in `restrictHom E` whose final arrows are precisely `X`. -/
theorem localGammoid_indep_coe_iff_exists_paths (E : Finset (Σ u v, Q u v)) {r v : V}
    (hv : v ≠ r) (X : Finset (Σ u w, Q u w)) :
    (localGammoid E r v).Indep (X : Set (Σ u w, Q u w)) ↔
      ∃ P : Fin X.card → ArrowWalk (restrictHom E) r v,
        (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) ∧
        Finset.univ.image (fun i ↦ arrowIncl E (lastArrow hv.symm (P i))) = X := by
  rw [localGammoid_indep_coe_iff E hv X]
  constructor
  · rintro ⟨hXsub, hconn⟩
    let FX : Finset (Σ u w, Q u w) := (E \ inArcs E v) ∪ X
    have hFXsub : FX ⊆ E := union_subset sdiff_subset (hXsub.trans (inArcs_subset E v))
    obtain ⟨P₀, hP₀path, hP₀disj⟩ := exists_paths_eq_localEdgeConn FX hv
    let P : Fin X.card → ArrowWalk (restrictHom E) r v :=
      fun i ↦ mapWalkOfSubset hFXsub (P₀ (Fin.cast hconn.symm i))
    have hPdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := fun i j hij ↦
      disjoint_arrows_mapWalkOfSubset hFXsub
        (hP₀disj fun h ↦ hij (Fin.cast_injective hconn.symm h))
    refine ⟨P, fun i ↦ isPath_mapWalkOfSubset hFXsub (hP₀path _), hPdisj, ?_⟩
    have himg_sub : univ.image (fun i ↦ arrowIncl E (lastArrow hv.symm (P i))) ⊆ X := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := mem_image.mp ha
      rw [lastArrow_mapWalkOfSubset hFXsub hv.symm]
      have hmem : arrowIncl FX (lastArrow hv.symm (P₀ (Fin.cast hconn.symm i))) ∈ inArcs FX v :=
        mem_inArcs.mpr ⟨arrowIncl_mem FX _, lastArrow_target hv.symm _⟩
      rwa [inArcs_sdiff_union_eq hXsub] at hmem
    have hinj : Function.Injective (fun i ↦ arrowIncl E (lastArrow hv.symm (P i))) :=
      fun i j heq ↦ by_contra fun hne ↦ hPdisj hne (lastArrow_mem_arrows hv.symm (P i))
        ((arrowIncl E).injective heq ▸ lastArrow_mem_arrows hv.symm (P j))
    exact eq_of_subset_of_card_le himg_sub (by rw [card_image_of_injective _ hinj, card_fin])
  · rintro ⟨P, hPpath, hPdisj, hXeq⟩
    have hXsub : X ⊆ inArcs E v := fun a ha ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp (hXeq.symm ▸ ha)
      exact mem_inArcs.mpr ⟨arrowIncl_mem E _, lastArrow_target hv.symm _⟩
    let FX : Finset (Σ u w, Q u w) := (E \ inArcs E v) ∪ X
    have harrows_mem : ∀ i, ∀ a ∈ (P i).arrows, arrowIncl E a ∈ FX := fun i a ha ↦ by
      by_cases hhead : a.2.1 = v
      · have hlast := (mem_arrows_target_eq_iff_eq_lastArrow hv.symm (hPpath i) ha).mp hhead
        exact mem_union_right _ (hXeq ▸ hlast ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
      · exact mem_union_left X
          (mem_sdiff.mpr ⟨arrowIncl_mem E a, fun h ↦ hhead (mem_inArcs.mp h).2⟩)
    choose P₀ hP₀ using fun i ↦ exists_lift_walk_of_arrows_mem (P i) (harrows_mem i)
    have hP₀disj : Pairwise fun i j ↦ (P₀ i).arrows.Disjoint (P₀ j).arrows :=
      fun i j hij a hi hj ↦
        let ⟨b₁, hb₁, h₁⟩ := List.mem_map.mp (hP₀ i ▸ List.mem_map_of_mem hi)
        let ⟨b₂, hb₂, h₂⟩ := List.mem_map.mp (hP₀ j ▸ List.mem_map_of_mem hj)
        hPdisj hij hb₁ ((arrowIncl E).injective (h₁.trans h₂.symm) ▸ hb₂)
    exact ⟨hXsub, le_antisymm ((localEdgeConn_le_inDegree FX r v).trans_eq <| by
        rw [inDegree_def, inArcs_sdiff_union_eq hXsub])
      (by simpa using card_le_localEdgeConn_of_paths hv hP₀disj)⟩

/-- Pairwise disjointness of the ground sets of `localGammoid E r v` for distinct `v ≠ r`. -/
theorem pairwise_disjoint_localGammoid_ground (E : Finset (Σ u v, Q u v)) (r : V) :
    Pairwise (Function.onFun Disjoint fun v : {v : V // v ≠ r} ↦ (localGammoid E r v.val).E) :=
  fun _ _ hne ↦ by
    simp only [Function.onFun, localGammoid_ground]
    exact Finset.disjoint_coe.mpr (disjoint_inArcs E (Subtype.coe_ne_coe.mpr hne))

/-- The **direct sum matroid** `⨁_{v ≠ r} 𝒢_E(v)` of the local edge-gammoids over non-root
vertices, constructed via Mathlib's `Matroid.disjointSigma`. -/
noncomputable def flameDirectSumMatroid (E : Finset (Σ u v, Q u v)) (r : V) :
    Matroid (Σ u v, Q u v) :=
  Matroid.disjointSigma (fun v : {v : V // v ≠ r} ↦ localGammoid E r v.val)
    (pairwise_disjoint_localGammoid_ground E r)

/-- The ground set of `flameDirectSumMatroid E r` is `E \ inArcs E r`. -/
@[simp]
theorem flameDirectSumMatroid_ground (E : Finset (Σ u v, Q u v)) (r : V) :
    (flameDirectSumMatroid E r).E = ((E \ inArcs E r : Finset (Σ u v, Q u v)) : Set _) := by
  rw [flameDirectSumMatroid, Matroid.disjointSigma_ground_eq]; ext a
  simp only [Set.mem_iUnion, localGammoid_ground, Finset.mem_coe, mem_inArcs, mem_sdiff, not_and]
  exact ⟨fun ⟨⟨_, hv⟩, haE, h⟩ ↦ ⟨haE, fun _ hr ↦ hv (h.symm.trans hr)⟩,
    fun ⟨haE, hne⟩ ↦ ⟨⟨a.2.1, hne haE⟩, haE, rfl⟩⟩

/-- `flameDirectSumMatroid E r` is a finite matroid. -/
instance instFiniteFlameDirectSumMatroid (E : Finset (Σ u v, Q u v)) (r : V) :
    (flameDirectSumMatroid E r).Finite :=
  ⟨by rw [flameDirectSumMatroid_ground]; exact (E \ inArcs E r).finite_toSet⟩

private lemma subset_iUnion_localGammoid_ground_iff {E F : Finset (Σ u v, Q u v)} {r : V} :
    (F : Set (Σ u v, Q u v)) ⊆ (⋃ v : {v : V // v ≠ r}, (localGammoid E r v.val).E) ↔
      F ⊆ E ∧ inDegree F r = 0 := by
  have hground : (⋃ v : {v : V // v ≠ r}, (localGammoid E r v.val).E) =
      ((E \ inArcs E r : Finset (Σ u v, Q u v)) : Set _) := by
    rw [← Matroid.disjointSigma_ground_eq (h := pairwise_disjoint_localGammoid_ground E r),
      ← flameDirectSumMatroid, flameDirectSumMatroid_ground]
  rw [hground, Finset.coe_subset, inDegree_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (mem_sdiff.mp (h ha)).1, fun a ha hr ↦
      (mem_sdiff.mp (h ha)).2 (mem_inArcs.mpr ⟨(mem_sdiff.mp (h ha)).1, hr⟩)⟩,
    fun ⟨hFE, hd⟩ a ha ↦ mem_sdiff.mpr ⟨hFE ha, fun h ↦ hd a ha (mem_inArcs.mp h).2⟩⟩

private lemma coe_inter_localGammoid_ground {E F : Finset (Σ u v, Q u v)} (hFE : F ⊆ E)
    (r v : V) :
    (F : Set (Σ u w, Q u w)) ∩ (localGammoid E r v).E = (inArcs F v : Set (Σ u w, Q u w)) := by
  rw [localGammoid_ground]; ext a; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_inArcs]
  exact ⟨fun ⟨haF, _, h⟩ ↦ ⟨haF, h⟩, fun ⟨haF, h⟩ ↦ ⟨haF, hFE haF, h⟩⟩

/-- Finite independence characterization of `flameDirectSumMatroid E r`. -/
theorem flameDirectSumMatroid_indep_coe_iff (E : Finset (Σ u v, Q u v)) (r : V)
    (F : Finset (Σ u v, Q u v)) :
    (flameDirectSumMatroid E r).Indep (F : Set (Σ u v, Q u v)) ↔
      F ⊆ E ∧ inDegree F r = 0 ∧
        ∀ v ≠ r, (localGammoid E r v).Indep (inArcs F v : Set (Σ u v, Q u v)) := by
  rw [flameDirectSumMatroid, Matroid.disjointSigma_indep_iff,
    subset_iUnion_localGammoid_ground_iff]
  exact ⟨fun ⟨hc, hFE, hr⟩ ↦ ⟨hFE, hr, fun v hv ↦ by
      have h := hc ⟨v, hv⟩; rwa [coe_inter_localGammoid_ground hFE r v] at h⟩,
    fun ⟨hFE, hr, hc⟩ ↦ ⟨fun ⟨v, hv⟩ ↦ by
      rw [coe_inter_localGammoid_ground hFE r v]; exact hc v hv, hFE, hr⟩⟩

/-- Finite base characterization of `flameDirectSumMatroid E r`. -/
theorem flameDirectSumMatroid_isBase_coe_iff (E : Finset (Σ u v, Q u v)) (r : V)
    (F : Finset (Σ u v, Q u v)) :
    (flameDirectSumMatroid E r).IsBase (F : Set (Σ u v, Q u v)) ↔
      F ⊆ E ∧ inDegree F r = 0 ∧
        ∀ v ≠ r, (localGammoid E r v).IsBase (inArcs F v : Set (Σ u v, Q u v)) := by
  rw [flameDirectSumMatroid, Matroid.disjointSigma_isBase_iff,
    subset_iUnion_localGammoid_ground_iff]
  exact ⟨fun ⟨hc, hFE, hr⟩ ↦ ⟨hFE, hr, fun v hv ↦ by
      have h := hc ⟨v, hv⟩; rwa [coe_inter_localGammoid_ground hFE r v] at h⟩,
    fun ⟨hFE, hr, hc⟩ ↦ ⟨fun ⟨v, hv⟩ ↦ by
      rw [coe_inter_localGammoid_ground hFE r v]; exact hc v hv, hFE, hr⟩⟩

private lemma localEdgeConn_sdiff_union_inArcs_eq {E F : Finset (Σ u v, Q u v)} {r v : V}
    (hFE : F ⊆ E) (hconn : localEdgeConn F r v = localEdgeConn E r v) :
    localEdgeConn ((E \ inArcs E v) ∪ inArcs F v) r v = localEdgeConn E r v := by
  have hsub₁ : F ⊆ (E \ inArcs E v) ∪ inArcs F v := fun a ha ↦ by
    by_cases hhead : a.2.1 = v
    · exact mem_union_right _ (mem_inArcs.mpr ⟨ha, hhead⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hFE ha, fun h ↦ hhead (mem_inArcs.mp h).2⟩)
  exact le_antisymm
    (localEdgeConn_mono (union_subset sdiff_subset ((inArcs_subset F v).trans hFE)) r v)
    (hconn ▸ localEdgeConn_mono hsub₁ r v)

/-- The rank of `localGammoid E r v` equals `localEdgeConn E r v` (for every `v : V`). -/
theorem localGammoid_rank_eq (E : Finset (Σ u v, Q u v)) (r v : V) :
    (localGammoid E r v).rank = localEdgeConn E r v := by
  by_cases hv : v = r
  · subst hv
    rw [localGammoid_self, localEdgeConn_self, Matroid.rank_def, Matroid.eRank_loopyOn]; rfl
  · refine le_antisymm ?_ ?_
    · obtain ⟨B, hB⟩ := (localGammoid E r v).exists_isBase
      have hBfin : B.Finite := (localGammoid E r v).set_finite B hB.subset_ground
      let Bf : Finset (Σ u w, Q u w) := hBfin.toFinset
      have hBf_ind := (localGammoid_indep_coe_iff E hv Bf).mp (hBfin.coe_toFinset.symm ▸ hB.indep)
      rw [← hB.ncard_eq_rank, ← hBfin.coe_toFinset, Set.ncard_coe_finset, ← hBf_ind.2]
      exact localEdgeConn_mono (union_subset sdiff_subset (hBf_ind.1.trans (inArcs_subset E v))) r v
    · let _ : Fintype V := Fintype.ofFinite V
      obtain ⟨F, hF, -⟩ := exists_isMaximalFlame E r
      have hind : (localGammoid E r v).Indep (inArcs F v : Set (Σ u w, Q u w)) :=
        (localGammoid_indep_coe_iff E hv _).mpr ⟨inArcs_mono hF.subset v, by
          rw [localEdgeConn_sdiff_union_inArcs_eq hF.subset (hF.localEdgeConn_eq hv),
            ← inDegree_def, hF.inDegree_eq_localEdgeConn hv]⟩
      calc localEdgeConn E r v = (inArcs F v).card := by
            rw [← inDegree_def, hF.inDegree_eq_localEdgeConn hv]
        _ = (localGammoid E r v).rk (inArcs F v : Set (Σ u w, Q u w)) := by
            rw [hind.rk_eq_ncard, Set.ncard_coe_finset]
        _ ≤ (localGammoid E r v).rank := (localGammoid E r v).rk_le_rank _

/-- Characterization of finite bases of `localGammoid E r v` for `v ≠ r`. -/
theorem localGammoid_isBase_coe_iff (E : Finset (Σ u v, Q u v)) {r v : V} (hv : v ≠ r)
    (B : Finset (Σ u w, Q u w)) :
    (localGammoid E r v).IsBase (B : Set (Σ u w, Q u w)) ↔
      B ⊆ inArcs E v ∧ B.card = localEdgeConn E r v ∧
        localEdgeConn ((E \ inArcs E v) ∪ B) r v = localEdgeConn E r v := by
  constructor
  · intro hB
    obtain ⟨hBsub, hBconn⟩ := (localGammoid_indep_coe_iff E hv B).mp hB.indep
    have hcard : B.card = localEdgeConn E r v := by
      rw [← Set.ncard_coe_finset, hB.ncard_eq_rank, localGammoid_rank_eq]
    exact ⟨hBsub, hcard, hBconn.trans hcard⟩
  · rintro ⟨hBsub, hBcard, hBconn⟩
    have hind := (localGammoid_indep_coe_iff E hv B).mpr ⟨hBsub, hBconn.trans hBcard.symm⟩
    refine hind.isBase_of_eRk_ge B.finite_toSet ?_
    rw [← Matroid.cast_rank_eq (localGammoid E r v), localGammoid_rank_eq, ← hBcard,
      hind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]

end LocalGammoidCore

section LocalGammoidRank

variable [Fintype V]

/-- For every maximal flame `F` of `E` rooted at `r` and every `v ≠ r`, `inArcs F v` is a base of
`localGammoid E r v`. -/
theorem IsMaximalFlame.isBase_localGammoid {E F : Finset (Σ u v, Q u v)} {r v : V}
    (hF : IsMaximalFlame E r F) (hv : v ≠ r) :
    (localGammoid E r v).IsBase (inArcs F v : Set (Σ u w, Q u w)) :=
  (localGammoid_isBase_coe_iff E hv _).mpr
    ⟨inArcs_mono hF.subset v, by rw [← inDegree_def, hF.inDegree_eq_localEdgeConn hv],
      localEdgeConn_sdiff_union_inArcs_eq hF.subset (hF.localEdgeConn_eq hv)⟩

/-- The rank of `flameDirectSumMatroid E r` equals `∑_{v ≠ r} λ_E(r, v)`. -/
theorem flameDirectSumMatroid_rank_eq (E : Finset (Σ u v, Q u v)) (r : V) :
    (flameDirectSumMatroid E r).rank =
      ∑ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn E r v := by
  rw [flameDirectSumMatroid, Matroid.disjointSigma_rank]
  simp only [localGammoid_rank_eq]
  exact Finset.sum_nbij Subtype.val (fun v _ ↦ mem_erase.mpr ⟨v.property, mem_univ v.val⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Every root-zero maximal flame of `E` is a base of `flameDirectSumMatroid E r`. -/
theorem IsMaximalFlame.isBase_flameDirectSumMatroid {E F : Finset (Σ u v, Q u v)} {r : V}
    (hF : IsMaximalFlame E r F) (hr : inDegree F r = 0) :
    (flameDirectSumMatroid E r).IsBase (F : Set (Σ u v, Q u v)) :=
  (flameDirectSumMatroid_isBase_coe_iff E r F).mpr
    ⟨hF.subset, hr, fun _ hv ↦ hF.isBase_localGammoid hv⟩

end LocalGammoidRank

end LocalGammoid

/-! ### 5. Non-Heredity and Parallel-Arc Multigraph Witnesses -/

section Witnesses

private theorem chainThreeArcs_isFlame : IsFlame (0 : Fin 3) chainThreeArcs :=
  isFlame_iff.mpr fun v hv ↦ by
    fin_cases v
    · exact (hv rfl).elim
    · change localEdgeConn chainThreeArcs (0 : Fin 3) 1 = inDegree chainThreeArcs (1 : Fin 3)
      rw [show inDegree chainThreeArcs (1 : Fin 3) = 1 by decide]
      refine le_antisymm ((localEdgeConn_le_cutInDegree chainThreeArcs (X := {1})
        (by decide) (by decide)).trans_eq (by decide)) ?_
      obtain ⟨X, hX⟩ := exists_isTightSet chainThreeArcs (by decide : (1 : Fin 3) ≠ 0)
      rw [← hX.cutInDegree_eq, cutInDegree_def]
      exact card_pos.mpr
        ⟨⟨0, 1, ()⟩, mem_cutInArcs.mpr ⟨by decide, hX.root_notMem, hX.mem⟩⟩
    · change localEdgeConn chainThreeArcs (0 : Fin 3) 2 = inDegree chainThreeArcs (2 : Fin 3)
      rw [chainThreeArcs_tight_sets.1, show inDegree chainThreeArcs (2 : Fin 3) = 1 by decide]

private theorem not_isFlame_singleton_chainThreeArcs :
    ¬ IsFlame (0 : Fin 3) ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit)) := fun hF ↦ by
  have heq := hF.localEdgeConn_eq_inDegree (by decide : (2 : Fin 3) ≠ 0)
  have hdeg : inDegree ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit)) (2 : Fin 3) = 1 := by
    decide
  have hcut : cutInDegree ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit))
      ({1, 2} : Finset (Fin 3)) = 0 := by decide
  have hle := localEdgeConn_le_cutInDegree ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit))
    (r := (0 : Fin 3)) (v := (2 : Fin 3)) (X := ({1, 2} : Finset (Fin 3))) (by decide) (by decide)
  omega

/-- **Flames are not hereditary (full family).** On `0 → 1 → 2` rooted at `0`, `chainThreeArcs`
is a flame while `{⟨1, 2, ()⟩}` is not; hence subflames do not form a matroid. -/
theorem not_hereditary_flameFamily :
    ¬ ∀ ⦃A B : Finset (Σ _ _ : Fin 3, Unit)⦄,
        A ⊆ B → B ∈ flameFamily chainThreeArcs (0 : Fin 3) →
          A ∈ flameFamily chainThreeArcs (0 : Fin 3) := fun h ↦
  not_isFlame_singleton_chainThreeArcs
    (h (by decide : ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit)) ⊆ chainThreeArcs)
      ⟨Subset.rfl, chainThreeArcs_isFlame⟩).2

/-- **Root-zero flames are not hereditary.** On `0 → 1 → 2` rooted at `0`, `chainThreeArcs`
belongs to `rootZeroFlameFamily`, while its subset `{⟨1, 2, ()⟩}` does not. -/
theorem not_hereditary_rootZeroFlameFamily :
    ¬ ∀ ⦃A B : Finset (Σ _ _ : Fin 3, Unit)⦄,
        A ⊆ B → B ∈ rootZeroFlameFamily chainThreeArcs (0 : Fin 3) →
          A ∈ rootZeroFlameFamily chainThreeArcs (0 : Fin 3) := fun h ↦
  not_isFlame_singleton_chainThreeArcs
    (h (by decide : ({⟨1, 2, ()⟩} : Finset (Σ _ _ : Fin 3, Unit)) ⊆ chainThreeArcs)
      ⟨Subset.rfl, by decide, chainThreeArcs_isFlame⟩).2.2

/-- Non-vacuity and non-tautology witness on the two-parallel-arc multigraph `parallelTwoArcs`
on `Fin 2` rooted at `0`: `parallelTwoArcs` is a root-zero maximal flame and a base of
`flameDirectSumMatroid` of rank `2`, `∅` is a flame that is not maximal, and a single parallel
arc is independent in `localGammoid` without being a base. -/
theorem parallelTwoArcs_flame_and_gammoid_witness :
    IsMaximalFlame parallelTwoArcs (0 : Fin 2) parallelTwoArcs ∧
      inDegree parallelTwoArcs (0 : Fin 2) = 0 ∧
      ¬ IsMaximalFlame parallelTwoArcs (0 : Fin 2) ∅ ∧
      (localGammoid parallelTwoArcs (0 : Fin 2) 1).rank = 2 ∧
      (flameDirectSumMatroid parallelTwoArcs (0 : Fin 2)).rank = 2 ∧
      (flameDirectSumMatroid parallelTwoArcs (0 : Fin 2)).IsBase
        (parallelTwoArcs : Set (Σ u v : Fin 2, ParallelTwoHom u v)) ∧
      (localGammoid parallelTwoArcs (0 : Fin 2) 1).Indep
        (({⟨0, 1, .e0⟩} : Finset (Σ u v : Fin 2, ParallelTwoHom u v)) : Set _) ∧
      ¬ (localGammoid parallelTwoArcs (0 : Fin 2) 1).IsBase
        (({⟨0, 1, .e0⟩} : Finset (Σ u v : Fin 2, ParallelTwoHom u v)) : Set _) := by
  have hconn := localEdgeConn_parallelTwoArcs.2.1
  have hdeg0 : inDegree parallelTwoArcs (0 : Fin 2) = 0 := by decide
  have hflame : IsFlame (0 : Fin 2) parallelTwoArcs := isFlame_iff.mpr fun v hv ↦ by
    fin_cases v
    · exact (hv rfl).elim
    · change localEdgeConn parallelTwoArcs (0 : Fin 2) 1 = inDegree parallelTwoArcs (1 : Fin 2)
      rw [hconn, show inDegree parallelTwoArcs (1 : Fin 2) = 2 by decide]
  have hmax : IsMaximalFlame parallelTwoArcs (0 : Fin 2) parallelTwoArcs :=
    isMaximalFlame_iff.mpr ⟨Subset.rfl, hflame, fun _ _ ↦ rfl⟩
  have hbase_g : (localGammoid parallelTwoArcs (0 : Fin 2) 1).IsBase
      (parallelTwoArcs : Set (Σ u v : Fin 2, ParallelTwoHom u v)) := by
    have hin : inArcs parallelTwoArcs (1 : Fin 2) = parallelTwoArcs := by decide
    simpa [hin] using hmax.isBase_localGammoid (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨hmax, hdeg0, fun h ↦ by
      have heq := h.localEdgeConn_eq (by decide : (1 : Fin 2) ≠ 0)
      rw [localEdgeConn_empty, hconn] at heq; omega,
    by rw [localGammoid_rank_eq, hconn],
    by rw [flameDirectSumMatroid_rank_eq,
      show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton, hconn],
    hmax.isBase_flameDirectSumMatroid hdeg0,
    hbase_g.indep.subset (Finset.coe_subset.mpr (by decide)), ?_⟩
  rw [localGammoid_isBase_coe_iff parallelTwoArcs (by decide : (1 : Fin 2) ≠ 0)]
  rintro ⟨-, hcard, -⟩; rw [card_singleton, hconn] at hcard; omega

end Witnesses

end TauCeti.ArrowSubgraph
