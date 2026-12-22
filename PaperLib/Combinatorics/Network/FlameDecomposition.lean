/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.EdmondsArborescence
public import PaperLib.Combinatorics.Network.Flame

import Mathlib.Tactic.FinCases

/-!
# Szeszlér's Flame Branching Decomposition Theorem

This module proves Szeszlér's (2025) Flame Branching Decomposition Theorem on finite spanning arrow
subsets `F : Finset (Σ u v, Q u v)` of an ambient directed arrow family `Q : V → V → Type*`
(allowing parallel arcs, antiparallel arcs, and self-loops).

First, **Szeszlér's extraction step** (`exists_isBranching_sdiff_isFlame`) takes any root-zero
flame `F` with maximum non-root local connectivity at most `k + 1` and extracts a branching
`B ⊆ F` whose head-set is precisely the top-connectivity layer
`S := {v ≠ r | λ_F(r, v) = k + 1}`, such that `F \ B` remains a root-zero flame whose local rooted
edge-connectivities equal `min (λ_F(r, v)) k` everywhere off `r`.

Iterating this extraction downward from a root-zero maximal flame yields **Szeszlér's Flame
Branching Decomposition Theorem** (`exists_chain_isBranching_sdiff_of_isFlame`,
`exists_chain_isFlame_isBranching_sdiff`, and `exists_disjoint_isBranching_biUnion_eq_of_isFlame`):
every finite digraph `E` with root `r` admits a monotone chain of root-zero subflames
`∅ = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_m ⊆ E` (where `m = sup_{v ≠ r} λ_E(r, v)`) whose successive differences
`F_{i+1} \ F_i` are branchings and whose level-`i` connectivities satisfy
`λ_{F_i}(r, v) = min (λ_E(r, v)) i`. In contrast to Robertson's conjecture (refuted by
`not_exists_robertson_branchings_lovaszCounterexampleArcs`), the root-sets of the layer
branchings `F_{i+1} \ F_i` need not stay inside `{r}`, as witnessed explicitly on
`lovaszCounterexampleArcs` and `parallelTwoArcs`.

## Main declarations

* `Combinatorics.Network.exists_isBranching_sdiff_isFlame`: Szeszlér's single-layer branching
  extraction step preserving flames and truncating local connectivity at `k`.
* `Combinatorics.Network.exists_chain_isBranching_sdiff_of_isFlame`: monotone flame chain and
  branching-difference decomposition of any root-zero flame.
* `Combinatorics.Network.exists_chain_isFlame_isBranching_sdiff`: Szeszlér's branching
  decomposition theorem for arbitrary finite arrow subsets `E` via a root-zero maximal flame.
* `Combinatorics.Network.exists_disjoint_isBranching_biUnion_eq_of_isFlame`: pairwise
  arrow-disjoint branching partition form for any root-zero flame.
* `Combinatorics.Network.lovaszCounterexampleArcs_szeszler_witness`,
  `Combinatorics.Network.parallelTwoArcs_szeszler_witness`: concrete decompositions on
  `lovaszCounterexampleArcs` (`Fin 5`, `m = 2`) and `parallelTwoArcs` (`Fin 2`, `m = 2`).

## References

* Zsuzsanna Jankó, Attila Joó, *Well-order a flame*, arXiv:2602.01184 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Network

open Finset Function TauCeti.ArrowSubgraph

universe u v

/-! ### 1. Szeszlér's Single-Layer Branching Extraction Step -/

section Extraction

private theorem sdiff_insert_eq_erase {V : Type u} {Q : V → V → Type v} [DecidableEq V]
    [∀ u v, DecidableEq (Q u v)] (E B : Finset (Σ u v, Q u v)) (e : Σ u v, Q u v) :
    E \ insert e B = (E \ B).erase e := by
  ext a
  simp only [mem_sdiff, mem_insert, mem_erase, not_or]
  tauto

private def IsSDangerous {V : Type u} {Q : V → V → Type v} [DecidableEq V]
    (F' : Finset (Σ u v, Q u v)) (r : V) (S : Finset V) (k : ℕ) (X : Finset V) : Prop :=
  r ∉ X ∧ (X ∩ S).Nonempty ∧ cutInDegree F' X = k

private lemma isSDangerous_inter_of_nonempty {V : Type u} {Q : V → V → Type v} [DecidableEq V]
    {F' : Finset (Σ u v, Q u v)} {r : V} {S : Finset V} {k : ℕ} {X Y : Finset V}
    (hinv : ∀ Z : Finset V, r ∉ Z → (Z ∩ S).Nonempty → k ≤ cutInDegree F' Z)
    (hX : IsSDangerous F' r S k X) (hY : IsSDangerous F' r S k Y)
    (hXY : (X ∩ Y ∩ S).Nonempty) : IsSDangerous F' r S k (X ∩ Y) := by
  have hrU : r ∉ X ∪ Y := fun h ↦ (mem_union.mp h).elim hX.1 hY.1
  have hrI : r ∉ X ∩ Y := fun h ↦ hX.1 (mem_inter.mp h).1
  have hUS : ((X ∪ Y) ∩ S).Nonempty := by
    obtain ⟨w, hw⟩ := hXY
    obtain ⟨hwXY, hwS⟩ := mem_inter.mp hw
    exact ⟨w, mem_inter.mpr ⟨mem_union_left Y (mem_inter.mp hwXY).1, hwS⟩⟩
  have hsub := (isSubmodular_cutInDegree F').apply X Y
  have hleU := hinv (X ∪ Y) hrU hUS
  have hleI := hinv (X ∩ Y) hrI hXY
  have hXeq := hX.2.2
  have hYeq := hY.2.2
  exact ⟨hrI, hXY, by omega⟩

private lemma cutInDegree_erase_ge_of_forall_not_cutInArcs {V : Type u} {Q : V → V → Type v}
    [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {F' : Finset (Σ u v, Q u v)} {r : V} {S : Finset V} {k : ℕ} {e : Σ u v, Q u v}
    (heF' : e ∈ F') (hinv : ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree F' X)
    (hno : ∀ Y : Finset V, IsSDangerous F' r S k Y → e ∉ cutInArcs F' Y) :
    ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree (F'.erase e) X := by
  intro X hrX hXS
  have hle := hinv X hrX hXS
  rw [cutInDegree_erase heF' X]
  split_ifs with heX
  · by_cases hlt : k < cutInDegree F' X
    · omega
    · exfalso
      have hX_dang : IsSDangerous F' r S k X := ⟨hrX, hXS, by omega⟩
      exact hno X hX_dang (mem_cutInArcs.mpr ⟨heF', heX⟩)
  · omega

private lemma exists_erase_preserving_cutInDegree_sdiff {V : Type u} {Q : V → V → Type v}
    [Finite V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {F' : Finset (Σ u v, Q u v)} {r : V} {S Z : Finset V} {k : ℕ}
    (hZ_ne : Z.Nonempty) (hZ_sub : Z ⊆ S)
    (hcut_subZ : ∀ X : Finset V, X.Nonempty → X ⊆ Z → k + 1 ≤ cutInDegree F' X)
    (hinv : ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree F' X) :
    ∃ e ∈ F', e.1 ∉ Z ∧ e.2.1 ∈ Z ∧
      ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree (F'.erase e) X := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcase : ∃ v ∈ Z, ∃ X : Finset V, IsSDangerous F' r S k X ∧ v ∈ X
  · let P : Finset (V × Finset V) :=
      (Z ×ˢ (Finset.univ : Finset (Finset V))).filter fun p ↦
        IsSDangerous F' r S k p.2 ∧ p.1 ∈ p.2
    have hP_ne : P.Nonempty := by
      obtain ⟨v, hvZ, X, hX, hvX⟩ := hcase
      exact ⟨(v, X), mem_filter.mpr ⟨mem_product.mpr ⟨hvZ, mem_univ X⟩, hX, hvX⟩⟩
    obtain ⟨⟨v₀, A⟩, hv₀A_mem, hmin⟩ := exists_min_image P (fun p ↦ p.2.card) hP_ne
    obtain ⟨hv₀Z_mem, hA, hv₀A⟩ := mem_filter.mp hv₀A_mem
    have hv₀Z : v₀ ∈ Z := (mem_product.mp hv₀Z_mem).1
    have hAZ_ne : (A ∩ Z).Nonempty := ⟨v₀, mem_inter.mpr ⟨hv₀A, hv₀Z⟩⟩
    have hcutAZ : k + 1 ≤ cutInDegree F' (A ∩ Z) := hcut_subZ (A ∩ Z) hAZ_ne inter_subset_right
    have hlt : cutInDegree F' A < cutInDegree F' (A ∩ Z) := by rw [hA.2.2]; omega
    obtain ⟨e, heF', he1, he2⟩ := exists_mem_sdiff_and_mem_of_cutInDegree_lt inter_subset_left hlt
    obtain ⟨he1A, he1AZ⟩ := mem_sdiff.mp he1
    obtain ⟨he2A, he2Z⟩ := mem_inter.mp he2
    have he1Z : e.1 ∉ Z := fun h ↦ he1AZ (mem_inter.mpr ⟨he1A, h⟩)
    refine ⟨e, heF', he1Z, he2Z, cutInDegree_erase_ge_of_forall_not_cutInArcs heF' hinv ?_⟩
    intro Y hY heY
    obtain ⟨-, he1Y, he2Y⟩ := mem_cutInArcs.mp heY
    have he2_inter : (A ∩ Y ∩ S).Nonempty :=
      ⟨e.2.1, mem_inter.mpr ⟨mem_inter.mpr ⟨he2A, he2Y⟩, hZ_sub he2Z⟩⟩
    have hAY : IsSDangerous F' r S k (A ∩ Y) := isSDangerous_inter_of_nonempty hinv hA hY he2_inter
    have hmemAY : (e.2.1, A ∩ Y) ∈ P := mem_filter.mpr
      ⟨mem_product.mpr ⟨he2Z, mem_univ (A ∩ Y)⟩, hAY, mem_inter.mpr ⟨he2A, he2Y⟩⟩
    have hcard : A.card ≤ (A ∩ Y).card := hmin (e.2.1, A ∩ Y) hmemAY
    have heq : A ∩ Y = A := eq_of_subset_of_card_le inter_subset_left hcard
    exact he1Y (mem_inter.mp (heq ▸ he1A)).2
  · have hcutZ : k + 1 ≤ cutInDegree F' Z := hcut_subZ Z hZ_ne Subset.rfl
    have hpos : 0 < (cutInArcs F' Z).card := by rw [← cutInDegree_def]; omega
    obtain ⟨e, heZ⟩ := card_pos.mp hpos
    obtain ⟨heF', he1Z, he2Z⟩ := mem_cutInArcs.mp heZ
    refine ⟨e, heF', he1Z, he2Z, cutInDegree_erase_ge_of_forall_not_cutInArcs heF' hinv ?_⟩
    intro Y hY heY
    exact hcase ⟨e.2.1, he2Z, Y, hY, (mem_cutInArcs.mp heY).2.2⟩

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

private theorem szeszler_extraction_aux [∀ u v, DecidableEq (Q u v)]
    (F : Finset (Σ u v, Q u v)) (r : V) (k : ℕ) :
    let S := (Finset.univ.erase r).filter fun v ↦ localEdgeConn F r v = k + 1
    ∀ n : ℕ, ∀ B : Finset (Σ u v, Q u v),
      B ⊆ F → TauCeti.IsBranching B → TauCeti.headSet B ⊆ S →
      Disjoint (TauCeti.rootSet B) S →
      (∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree (F \ B) X) →
      (S \ TauCeti.headSet B).card = n →
      ∃ B' ⊆ F, TauCeti.IsBranching B' ∧ TauCeti.headSet B' = S ∧
        ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree (F \ B') X := by
  intro S n
  induction n with
  | zero =>
    intro B hBF hB hH _ hinv hcard
    have hZemp : S \ TauCeti.headSet B = ∅ := card_eq_zero.mp hcard
    have hHeq : TauCeti.headSet B = S := Subset.antisymm hH (sdiff_eq_empty_iff_subset.mp hZemp)
    exact ⟨B, hBF, hB, hHeq, hinv⟩
  | succ m ih =>
    intro B hBF hB hH hR hinv hcard
    set Z : Finset V := S \ TauCeti.headSet B with hZ_def
    set F' : Finset (Σ u v, Q u v) := F \ B with hF'_def
    have hZ_ne : Z.Nonempty := card_pos.mp (by omega)
    have hZ_sub : Z ⊆ S := sdiff_subset
    have hS_sub : S ⊆ Finset.univ.erase r := filter_subset _ _
    have hdisj_HZ : Disjoint (TauCeti.headSet B) Z := sdiff_disjoint.symm
    have hcut_subZ : ∀ X : Finset V, X.Nonempty → X ⊆ Z → k + 1 ≤ cutInDegree F' X := by
      intro X ⟨x, hxX⟩ hXZ
      have hxS : x ∈ S := hZ_sub (hXZ hxX)
      have hx_eq : localEdgeConn F r x = k + 1 := (mem_filter.mp hxS).2
      have hrX : r ∉ X := fun hr ↦ (mem_erase.mp (hS_sub (hZ_sub (hXZ hr)))).1 rfl
      calc k + 1 = localEdgeConn F r x := hx_eq.symm
        _ ≤ cutInDegree F X := localEdgeConn_le_cutInDegree F hxX hrX
        _ = cutInDegree F' X :=
          (cutInDegree_sdiff_eq_of_disjoint_headSet (hdisj_HZ.mono_right hXZ)).symm
    obtain ⟨⟨u, v, a⟩, heF', huZ, hvZ, hinv'⟩ :=
      exists_erase_preserving_cutInDegree_sdiff hZ_ne hZ_sub hcut_subZ hinv
    have haug := hB.insert_of_mem_sdiff a hR hvZ huZ
    have hsub' : insert ⟨u, v, a⟩ B ⊆ F := insert_subset (mem_sdiff.mp heF').1 hBF
    have hH' : TauCeti.headSet (insert ⟨u, v, a⟩ B) ⊆ S := by
      rw [haug.2.1]
      exact insert_subset (hZ_sub hvZ) hH
    have hinv'' : ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty →
        k ≤ cutInDegree (F \ insert ⟨u, v, a⟩ B) X := fun X hrX hXS ↦ by
      rw [sdiff_insert_eq_erase]
      exact hinv' X hrX hXS
    have hcard' : (S \ TauCeti.headSet (insert ⟨u, v, a⟩ B)).card = m := by
      have hsdiff : S \ TauCeti.headSet (insert ⟨u, v, a⟩ B) = Z.erase v := by
        rw [haug.2.1, hZ_def]
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      rw [hsdiff, card_erase_of_mem hvZ, hcard]
      omega
    exact ih (insert ⟨u, v, a⟩ B) hsub' haug.1 hH' haug.2.2 hinv'' hcard'

/-- **Szeszlér's Extraction Step.** Given a root-zero flame `F` rooted at `r` whose non-root local
edge-connectivities are at most `k + 1`, there exists a branching `B ⊆ F` whose head-set equals
`{v ∈ Finset.univ.erase r | localEdgeConn F r v = k + 1}` such that `F \ B` is a root-zero flame
satisfying `localEdgeConn (F \ B) r v = min (localEdgeConn F r v) k` for every `v ≠ r`. -/
theorem exists_isBranching_sdiff_isFlame [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r : V} (hF : IsFlame r F) (hroot : inDegree F r = 0)
    (k : ℕ) (hmax : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn F r v ≤ k + 1) :
    ∃ B ⊆ F, TauCeti.IsBranching B ∧
      TauCeti.headSet B =
        (Finset.univ.erase r).filter (fun v ↦ localEdgeConn F r v = k + 1) ∧
      IsFlame r (F \ B) ∧ inDegree (F \ B) r = 0 ∧
      ∀ v ∈ (Finset.univ : Finset V).erase r,
        localEdgeConn (F \ B) r v = min (localEdgeConn F r v) k := by
  let S : Finset V := (Finset.univ.erase r).filter fun v ↦ localEdgeConn F r v = k + 1
  have hinv₀ : ∀ X : Finset V, r ∉ X → (X ∩ S).Nonempty → k ≤ cutInDegree (F \ ∅) X := by
    intro X hrX ⟨x, hx⟩
    obtain ⟨hxX, hxS⟩ := mem_inter.mp hx
    have hx_eq : localEdgeConn F r x = k + 1 := (mem_filter.mp hxS).2
    rw [sdiff_empty]
    have hle := localEdgeConn_le_cutInDegree F hxX hrX
    omega
  obtain ⟨B, hBF, hB, hhead, hinv⟩ := szeszler_extraction_aux F r k
    (S \ TauCeti.headSet (∅ : Finset (Σ u v, Q u v))).card ∅ (empty_subset F)
    TauCeti.isBranching_empty (by simp) (by simp) hinv₀ rfl
  have hFBroot : inDegree (F \ B) r = 0 :=
    Nat.eq_zero_of_le_zero ((inDegree_mono sdiff_subset r).trans_eq hroot)
  have hmain : ∀ v ∈ (Finset.univ : Finset V).erase r,
      localEdgeConn (F \ B) r v = min (localEdgeConn F r v) k ∧
        localEdgeConn (F \ B) r v = inDegree (F \ B) v := by
    intro v hv
    have hvr : v ≠ r := (mem_erase.mp hv).1
    by_cases hvS : v ∈ S
    · have hconn_v : localEdgeConn F r v = k + 1 := (mem_filter.mp hvS).2
      have hmin_eq : min (localEdgeConn F r v) k = k := by rw [hconn_v]; omega
      have hdegB : inDegree B v = 1 := hB.inDegree_eq_one_iff.mpr (hhead ▸ hvS)
      have hdegF : inDegree F v = k + 1 := (hF.localEdgeConn_eq_inDegree hvr).symm.trans hconn_v
      have hdegFB : inDegree (F \ B) v = k := by
        rw [inDegree_sdiff_of_subset hBF v, hdegF, hdegB, Nat.add_sub_cancel]
      have hle_k : localEdgeConn (F \ B) r v ≤ k :=
        (localEdgeConn_le_inDegree (F \ B) r v).trans_eq hdegFB
      obtain ⟨X, hX⟩ := exists_isTightSet (F \ B) hvr
      have hk_le : k ≤ localEdgeConn (F \ B) r v := by
        rw [← hX.cutInDegree_eq]
        exact hinv X hX.root_notMem ⟨v, mem_inter.mpr ⟨hX.mem, hvS⟩⟩
      have heq_k : localEdgeConn (F \ B) r v = k := le_antisymm hle_k hk_le
      exact ⟨heq_k.trans hmin_eq.symm, heq_k.trans hdegFB.symm⟩
    · have hne_succ : localEdgeConn F r v ≠ k + 1 := fun h ↦
        hvS (mem_filter.mpr ⟨hv, h⟩)
      have hle_k : localEdgeConn F r v ≤ k := by have := hmax v hv; omega
      have hmin_eq : min (localEdgeConn F r v) k = localEdgeConn F r v := min_eq_left hle_k
      have hdegB : inDegree B v = 0 :=
        TauCeti.notMem_headSet_iff_inDegree_eq_zero.mp (hhead ▸ hvS)
      have hdegFB : inDegree (F \ B) v = localEdgeConn F r v := by
        rw [inDegree_sdiff_of_subset hBF v, hdegB, Nat.sub_zero, hF.localEdgeConn_eq_inDegree hvr]
      have hle_F : localEdgeConn (F \ B) r v ≤ localEdgeConn F r v :=
        localEdgeConn_mono sdiff_subset r v
      obtain ⟨X, hX⟩ := exists_isTightSet (F \ B) hvr
      have hF_le : localEdgeConn F r v ≤ localEdgeConn (F \ B) r v := by
        by_cases hXS : (X ∩ S).Nonempty
        · have hk_le : k ≤ cutInDegree (F \ B) X := hinv X hX.root_notMem hXS
          rw [hX.cutInDegree_eq] at hk_le
          exact hle_k.trans hk_le
        · have hdisj : Disjoint (TauCeti.headSet B) X := by
            rw [hhead, disjoint_left]
            intro x hxS hxX
            exact hXS ⟨x, mem_inter.mpr ⟨hxX, hxS⟩⟩
          rw [← hX.cutInDegree_eq, cutInDegree_sdiff_eq_of_disjoint_headSet hdisj]
          exact localEdgeConn_le_cutInDegree F hX.mem hX.root_notMem
      have heq_F : localEdgeConn (F \ B) r v = localEdgeConn F r v := le_antisymm hle_F hF_le
      exact ⟨heq_F.trans hmin_eq.symm, heq_F.trans hdegFB.symm⟩
  exact ⟨B, hBF, hB, hhead, fun v hv ↦ (hmain v hv).2, hFBroot, fun v hv ↦ (hmain v hv).1⟩

end Extraction

/-! ### 2. Szeszlér's Flame Branching Decomposition Theorem -/

section Decomposition

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [DecidableEq V]

/-- **Szeszlér's Flame Branching Decomposition Theorem (flame form).** Every root-zero flame `M`
rooted at `r` with `localEdgeConn M r v ≤ k` for all `v ≠ r` admits a monotone chain of
root-zero flames `∅ = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_k = M` whose successive differences `F_{i+1} \ F_i` are
branchings and whose level-`i` connectivities equal `min (localEdgeConn M r v) i`. -/
theorem exists_chain_isBranching_sdiff_of_isFlame [∀ u v, DecidableEq (Q u v)]
    {M : Finset (Σ u v, Q u v)} {r : V} (hM : IsFlame r M) (hroot : inDegree M r = 0)
    (k : ℕ) (hmax : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn M r v ≤ k) :
    ∃ F : Fin (k + 1) → Finset (Σ u v, Q u v),
      F 0 = ∅ ∧ F (Fin.last k) = M ∧ Monotone F ∧
      (∀ i : Fin (k + 1), IsFlame r (F i)) ∧
      (∀ i : Fin (k + 1), inDegree (F i) r = 0) ∧
      (∀ i : Fin (k + 1), ∀ v ∈ (Finset.univ : Finset V).erase r,
        localEdgeConn (F i) r v = min (localEdgeConn M r v) i.val) ∧
      (∀ i : Fin k, TauCeti.IsBranching (F i.succ \ F i.castSucc)) := by
  induction k generalizing M with
  | zero =>
    have hMcard : M.card = 0 := by
      rw [hM.card_eq_sum_erase_localEdgeConn hroot]
      exact Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hmax v hv)
    have hM0 : M = ∅ := card_eq_zero.mp hMcard
    subst hM0
    refine ⟨fun _ ↦ ∅, rfl, rfl, fun _ _ _ ↦ Subset.rfl, fun _ ↦ isFlame_empty r,
      fun _ ↦ inDegree_empty r, fun i v hv ↦ by simp, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨B, hBM, hB, -, hMB_flame, hMB_root, hMB_conn⟩ :=
      exists_isBranching_sdiff_isFlame hM hroot n hmax
    have hMB_max : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn (M \ B) r v ≤ n := by
      intro v hv
      rw [hMB_conn v hv]
      exact min_le_right _ _
    obtain ⟨F', hF'0, hF'last, hF'mono, hF'flame, hF'root, hF'conn, hF'br⟩ :=
      ih hMB_flame hMB_root hMB_max
    refine ⟨Fin.snoc F' M, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.snoc_apply_zero, hF'0]
    · intro i j hij
      revert i hij
      refine Fin.lastCases ?_ ?_ j
      · intro i _
        rw [Fin.snoc_last]
        refine Fin.lastCases (by rw [Fin.snoc_last]) (fun i' ↦ ?_) i
        rw [Fin.snoc_castSucc]
        exact (hF'mono (Fin.le_last i')).trans (hF'last.symm ▸ sdiff_subset)
      · intro j' i hij
        rw [Fin.snoc_castSucc]
        revert hij
        refine Fin.lastCases (fun h ↦ ?_) (fun i' h ↦ ?_) i
        · exfalso
          have h1 : (n + 1 : ℕ) ≤ j'.val := h
          have h2 : j'.val < n + 1 := j'.isLt
          omega
        · rw [Fin.snoc_castSucc]
          exact hF'mono h
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hM
      · intro i'; rw [Fin.snoc_castSucc]; exact hF'flame i'
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hroot
      · intro i'; rw [Fin.snoc_castSucc]; exact hF'root i'
    · intro i v hv
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, Fin.val_last]
        exact (min_eq_left (hmax v hv)).symm
      · intro i'
        rw [Fin.snoc_castSucc, Fin.val_castSucc, hF'conn i' v hv, hMB_conn v hv, min_assoc,
          min_eq_right (Nat.le_of_lt_succ i'.isLt)]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hF'last,
          Finset.sdiff_sdiff_eq_self hBM]
        exact hB
      · intro j
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hF'br j

/-- **Szeszlér's Flame Branching Decomposition Theorem.** For every finite arrow subset `E` and
root `r`, setting `m := (Finset.univ.erase r).sup (localEdgeConn E r)`, there exists a monotone
chain `∅ = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_m ⊆ E` of root-zero flames whose successive differences `F_{i+1} \ F_i`
are branchings and satisfy `localEdgeConn (F_{i+1}) r v = min (localEdgeConn E r v) (i + 1)`
for every `v ≠ r`. -/
theorem exists_chain_isFlame_isBranching_sdiff [∀ u v, DecidableEq (Q u v)]
    (E : Finset (Σ u v, Q u v)) (r : V) :
    ∃ F : Fin ((Finset.univ.erase r).sup (localEdgeConn E r) + 1) → Finset (Σ u v, Q u v),
      F 0 = ∅ ∧ Monotone F ∧ (∀ i, F i ⊆ E) ∧
      (∀ i : Fin ((Finset.univ.erase r).sup (localEdgeConn E r)), IsFlame r (F i.succ)) ∧
      (∀ i : Fin ((Finset.univ.erase r).sup (localEdgeConn E r)), inDegree (F i.succ) r = 0) ∧
      (∀ i : Fin ((Finset.univ.erase r).sup (localEdgeConn E r)),
        ∀ v ∈ (Finset.univ : Finset V).erase r,
          localEdgeConn (F i.succ) r v = min (localEdgeConn E r v) (i.val + 1)) ∧
      (∀ i : Fin ((Finset.univ.erase r).sup (localEdgeConn E r)),
        TauCeti.IsBranching (F i.succ \ F i.castSucc)) := by
  obtain ⟨M, hM, hMroot⟩ := exists_isMaximalFlame E r
  let m : ℕ := (Finset.univ.erase r).sup (localEdgeConn E r)
  have hMmax : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn M r v ≤ m := fun v hv ↦ by
    rw [hM.localEdgeConn_eq (mem_erase.mp hv).1]
    exact Finset.le_sup hv
  obtain ⟨F, hF0, hFlast, hFmono, hFflame, hFroot, hFconn, hFbr⟩ :=
    exists_chain_isBranching_sdiff_of_isFlame hM.isFlame hMroot m hMmax
  refine ⟨F, hF0, hFmono, fun i ↦ (hFmono (Fin.le_last i)).trans (hFlast.symm ▸ hM.subset),
    fun i ↦ hFflame i.succ, fun i ↦ hFroot i.succ, fun i v hv ↦ ?_, hFbr⟩
  rw [hFconn i.succ v hv, Fin.val_succ, hM.localEdgeConn_eq (mem_erase.mp hv).1]

private lemma biUnion_sdiff_prefix_eq {α : Type*} [DecidableEq α] {k : ℕ}
    (F : Fin (k + 1) → Finset α) (h0 : F 0 = ∅) (hmono : Monotone F) (j : Fin (k + 1)) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < j.val).biUnion (fun i ↦ F i.succ \ F i.castSucc) =
      F j := by
  induction j using Fin.induction with
  | zero =>
    rw [h0]
    simp
  | succ j ih =>
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < j.succ.val) =
        insert j (Finset.univ.filter fun i : Fin k ↦ i.val < j.castSucc.val) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq ↦
        Or.inl (Fin.ext heq)), fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self _)
        (fun hlt ↦ hlt.trans (Nat.lt_succ_self _))⟩
    rw [hfilt, biUnion_insert, ih, sdiff_union_of_subset (hmono (Fin.castSucc_le_succ j))]

/-- **Disjoint branching partition of a root-zero flame.** Every root-zero flame `M` partitions into
`m := (Finset.univ.erase r).sup (localEdgeConn M r)` pairwise arrow-disjoint branchings
`B : Fin m → Finset (Σ u v, Q u v)` whose prefix unions are root-zero flames realizing the
truncated connectivities `min (localEdgeConn M r v) (j + 1)`. -/
theorem exists_disjoint_isBranching_biUnion_eq_of_isFlame [∀ u v, DecidableEq (Q u v)]
    {M : Finset (Σ u v, Q u v)} {r : V} (hM : IsFlame r M) (hroot : inDegree M r = 0) :
    ∃ B : Fin ((Finset.univ.erase r).sup (localEdgeConn M r)) → Finset (Σ u v, Q u v),
      (∀ i, TauCeti.IsBranching (B i)) ∧ Pairwise (Disjoint on B) ∧ Finset.univ.biUnion B = M ∧
      (∀ j : Fin ((Finset.univ.erase r).sup (localEdgeConn M r)),
        IsFlame r (Finset.biUnion (Finset.Iic j) B)) ∧
      (∀ j : Fin ((Finset.univ.erase r).sup (localEdgeConn M r)),
        inDegree (Finset.biUnion (Finset.Iic j) B) r = 0) ∧
      (∀ j : Fin ((Finset.univ.erase r).sup (localEdgeConn M r)),
        ∀ v ∈ (Finset.univ : Finset V).erase r,
          localEdgeConn (Finset.biUnion (Finset.Iic j) B) r v =
            min (localEdgeConn M r v) (j.val + 1)) := by
  let m : ℕ := (Finset.univ.erase r).sup (localEdgeConn M r)
  have hmax : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn M r v ≤ m :=
    fun v hv ↦ Finset.le_sup hv
  obtain ⟨F, hF0, hFlast, hFmono, hFflame, hFroot, hFconn, hFbr⟩ :=
    exists_chain_isBranching_sdiff_of_isFlame hM hroot m hmax
  let B : Fin m → Finset (Σ u v, Q u v) := fun i ↦ F i.succ \ F i.castSucc
  have hdisj_lt : ∀ {i j : Fin m}, i < j → Disjoint (B i) (B j) := fun {i j} hlt ↦
    disjoint_sdiff_self_right.mono_left
      (sdiff_subset.trans (hFmono (show i.succ ≤ j.castSucc by
        simpa [Fin.le_def] using Nat.succ_le_of_lt hlt)))
  have hdisj : Pairwise (Disjoint on B) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim hdisj_lt fun hlt ↦ (hdisj_lt hlt).symm
  have hpref : ∀ j : Fin m, Finset.biUnion (Finset.Iic j) B = F j.succ := by
    intro j
    have hfilt : Finset.Iic j = Finset.univ.filter (fun i : Fin m ↦ i.val < j.succ.val) := by
      ext i
      simp only [Finset.mem_Iic, mem_filter, mem_univ, true_and, Fin.val_succ]
      exact Nat.lt_succ_iff.symm
    rw [hfilt]
    exact biUnion_sdiff_prefix_eq F hF0 hFmono j.succ
  have hunion : Finset.univ.biUnion B = M := by
    have hfilt : (Finset.univ : Finset (Fin m)) =
        Finset.univ.filter (fun i : Fin m ↦ i.val < (Fin.last m).val) := by
      ext i
      simp
    rw [hfilt, biUnion_sdiff_prefix_eq F hF0 hFmono (Fin.last m), hFlast]
  refine ⟨B, hFbr, hdisj, hunion, fun j ↦ ?_, fun j ↦ ?_, fun j v hv ↦ ?_⟩
  · rw [hpref j]; exact hFflame j.succ
  · rw [hpref j]; exact hFroot j.succ
  · rw [hpref j, hFconn j.succ v hv, Fin.val_succ]

end Decomposition

/-! ### 3. Concrete Witnesses on `lovaszCounterexampleArcs` and `parallelTwoArcs` -/

section Witnesses

private lemma isRootedArborescence_isBranching {V : Type u} {Q : V → V → Type v} {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B) :
    TauCeti.IsBranching B :=
  ((TauCeti.isArborescence_iff B).mp ((TauCeti.isRootedArborescence_iff r B).mp hB).1).1

private theorem isRootedArborescence_localEdgeConn_and_isFlame {V : Type u} {Q : V → V → Type v}
    [Fintype V] [DecidableEq V] {B : Finset (Σ u v, Q u v)} {r : V}
    (hB : TauCeti.IsRootedArborescence r B) :
    IsFlame r B ∧ inDegree B r = 0 ∧
      ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn B r v = 1 := by
  have hchar := (TauCeti.isRootedArborescence_iff_inDegree_and_cut r B).mp hB
  have hconn : ∀ v ∈ (Finset.univ : Finset V).erase r, localEdgeConn B r v = 1 := by
    intro v hv
    have hvr : v ≠ r := (mem_erase.mp hv).1
    refine le_antisymm
      ((localEdgeConn_le_inDegree B r v).trans_eq (hchar.2.1 v hvr)) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet B hvr
    rw [← hX.cutInDegree_eq]
    exact hchar.2.2 X ⟨v, hX.mem⟩ hX.root_notMem
  exact ⟨fun v hv ↦ (hconn v hv).trans (hchar.2.1 v (mem_erase.mp hv).1).symm, hchar.1, hconn⟩

/-- Explicit Szeszlér branching decomposition of `lovaszCounterexampleArcs` (`Fin 5`, `m = 2`) into
`∅ = F₀ ⊆ F₁ ⊆ F₂ = lovaszCounterexampleArcs` with branchings `F₁` and
`F₂ \ F₁ = {⟨0, 4, ()⟩, ⟨4, 2, ()⟩, ⟨1, 3, ()⟩}`. Because vertex `1` has `λ(0, 1) = 1`, vertex `1`
enters `rootSet (F₂ \ F₁)` rather than `headSet (F₂ \ F₁)`, contrasting directly with Robertson's
conjecture (`not_exists_robertson_branchings_lovaszCounterexampleArcs`). -/
theorem lovaszCounterexampleArcs_szeszler_witness :
    ((Finset.univ : Finset (Fin 5)).erase 0).sup
        (localEdgeConn lovaszCounterexampleArcs 0) = 2 ∧
      (∃ F : Fin 3 → Finset (Σ _ _ : Fin 5, Unit),
        F 0 = ∅ ∧
        F 1 = {⟨0, 3, ()⟩, ⟨3, 2, ()⟩, ⟨2, 1, ()⟩, ⟨1, 4, ()⟩} ∧
        F 2 = lovaszCounterexampleArcs ∧
        Monotone F ∧
        (∀ i : Fin 2, IsFlame (0 : Fin 5) (F i.succ)) ∧
        (∀ i : Fin 2, inDegree (F i.succ) (0 : Fin 5) = 0) ∧
        (∀ i : Fin 2, ∀ v ∈ (Finset.univ : Finset (Fin 5)).erase 0,
          localEdgeConn (F i.succ) 0 v =
            min (localEdgeConn lovaszCounterexampleArcs 0 v) (i.val + 1)) ∧
        (∀ i : Fin 2, TauCeti.IsBranching (F i.succ \ F i.castSucc)) ∧
        (1 : Fin 5) ∈ TauCeti.rootSet (F 2 \ F 1) ∧
        ¬ TauCeti.rootSet (F 2 \ F 1) ⊆ {0}) ∧
      ¬ ∃ B : Fin 2 → Finset (Σ _ _ : Fin 5, Unit),
        (∀ i, B i ⊆ lovaszCounterexampleArcs) ∧
        (∀ i, TauCeti.IsBranching (B i)) ∧
        (∀ i, TauCeti.rootSet (B i) ⊆ {0}) ∧
        Pairwise (Disjoint on B) ∧
        ∀ v : Fin 5, v ≠ 0 →
          localEdgeConn lovaszCounterexampleArcs 0 v ≤
            (Finset.univ.filter fun i ↦ v ∈ TauCeti.headSet (B i)).card := by
  have hconnE := localEdgeConn_lovaszCounterexampleArcs
  have hE_bounds : ∀ v : Fin 5, v ≠ 0 →
      1 ≤ localEdgeConn lovaszCounterexampleArcs 0 v ∧
        localEdgeConn lovaszCounterexampleArcs 0 v ≤ 2 := fun v hv ↦ by
    fin_cases v
    · exact (hv rfl).elim
    · change 1 ≤ localEdgeConn lovaszCounterexampleArcs 0 1 ∧
        localEdgeConn lovaszCounterexampleArcs 0 1 ≤ 2
      rw [hconnE.1]; omega
    · change 1 ≤ localEdgeConn lovaszCounterexampleArcs 0 2 ∧
        localEdgeConn lovaszCounterexampleArcs 0 2 ≤ 2
      rw [hconnE.2.1]; omega
    · change 1 ≤ localEdgeConn lovaszCounterexampleArcs 0 3 ∧
        localEdgeConn lovaszCounterexampleArcs 0 3 ≤ 2
      rw [hconnE.2.2.1]; omega
    · change 1 ≤ localEdgeConn lovaszCounterexampleArcs 0 4 ∧
        localEdgeConn lovaszCounterexampleArcs 0 4 ≤ 2
      rw [hconnE.2.2.2]; omega
  have hsup : ((Finset.univ : Finset (Fin 5)).erase 0).sup
      (localEdgeConn lovaszCounterexampleArcs 0) = 2 := by
    refine le_antisymm (Finset.sup_le fun v hv ↦ (hE_bounds v (mem_erase.mp hv).1).2) ?_
    exact hconnE.2.1.symm.le.trans (Finset.le_sup (by decide : (2 : Fin 5) ∈ univ.erase 0))
  let F₁ : Finset (Σ _ _ : Fin 5, Unit) := {⟨0, 3, ()⟩, ⟨3, 2, ()⟩, ⟨2, 1, ()⟩, ⟨1, 4, ()⟩}
  let B₂_sup : Finset (Σ _ _ : Fin 5, Unit) := {⟨0, 4, ()⟩, ⟨4, 2, ()⟩, ⟨2, 1, ()⟩, ⟨1, 3, ()⟩}
  have hF₁_arb : TauCeti.IsRootedArborescence (0 : Fin 5) F₁ := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> first | exact (hv rfl).elim | decide
    · have h03 : TauCeti.DirectedReachable F₁ (0 : Fin 5) 3 :=
        (TauCeti.ReachableWithout.refl _ 0).tail () (by decide)
      have h02 : TauCeti.DirectedReachable F₁ (0 : Fin 5) 2 := h03.tail () (by decide)
      have h01 : TauCeti.DirectedReachable F₁ (0 : Fin 5) 1 := h02.tail () (by decide)
      fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact h01
      · exact h02
      · exact h03
      · exact h01.tail () (by decide)
  have hB₂_arb : TauCeti.IsRootedArborescence (0 : Fin 5) B₂_sup := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> first | exact (hv rfl).elim | decide
    · have h04 : TauCeti.DirectedReachable B₂_sup (0 : Fin 5) 4 :=
        (TauCeti.ReachableWithout.refl _ 0).tail () (by decide)
      have h02 : TauCeti.DirectedReachable B₂_sup (0 : Fin 5) 2 := h04.tail () (by decide)
      have h01 : TauCeti.DirectedReachable B₂_sup (0 : Fin 5) 1 := h02.tail () (by decide)
      fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact h01
      · exact h02
      · exact h01.tail () (by decide)
      · exact h04
  have hF₁_props := isRootedArborescence_localEdgeConn_and_isFlame hF₁_arb
  have hE_props := lovaszCounterexampleArcs_eq_inDegree
  let F : Fin 3 → Finset (Σ _ _ : Fin 5, Unit) := ![∅, F₁, lovaszCounterexampleArcs]
  have hFmono : Monotone F := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert hij; decide)
  have hB₂_eq : F 2 \ F 1 = {⟨0, 4, ()⟩, ⟨4, 2, ()⟩, ⟨1, 3, ()⟩} := by decide
  have hB₂_br : TauCeti.IsBranching (F 2 \ F 1) :=
    (isRootedArborescence_isBranching hB₂_arb).subset (by rw [hB₂_eq]; decide)
  have h1_root : (1 : Fin 5) ∈ TauCeti.rootSet (F 2 \ F 1) := by
    rw [TauCeti.mem_rootSet]
    refine ⟨⟨⟨1, 3, ()⟩, by decide, rfl⟩, ?_⟩
    rw [TauCeti.notMem_headSet_iff_inDegree_eq_zero]
    decide
  refine ⟨hsup, ⟨F, rfl, rfl, rfl, hFmono, fun i ↦ ?_, fun i ↦ ?_, fun i v hv ↦ ?_, fun i ↦ ?_,
      h1_root, fun hsub ↦ by have := hsub h1_root; contradiction⟩,
    not_exists_robertson_branchings_lovaszCounterexampleArcs⟩
  · fin_cases i
    · exact hF₁_props.1
    · exact fun v hv ↦ hE_props.2 v (mem_erase.mp hv).1
  · fin_cases i
    · exact hF₁_props.2.1
    · exact hE_props.1
  · have hbound := hE_bounds v (mem_erase.mp hv).1
    fin_cases i
    · change localEdgeConn F₁ 0 v = min (localEdgeConn lovaszCounterexampleArcs 0 v) 1
      rw [hF₁_props.2.2 v hv]; omega
    · change localEdgeConn lovaszCounterexampleArcs 0 v =
        min (localEdgeConn lovaszCounterexampleArcs 0 v) 2
      omega
  · fin_cases i
    · change TauCeti.IsBranching (F₁ \ ∅)
      rw [sdiff_empty]; exact isRootedArborescence_isBranching hF₁_arb
    · exact hB₂_br

/-- Explicit Szeszlér branching decomposition on the two-parallel-arc multigraph `parallelTwoArcs`
(`Fin 2`, `m = 2`), splitting the two parallel arrows `0 → 1` into two `1`-arc branchings
`{⟨0, 1, .e0⟩}` and `{⟨0, 1, .e1⟩}`. -/
theorem parallelTwoArcs_szeszler_witness :
    ((Finset.univ : Finset (Fin 2)).erase 0).sup (localEdgeConn parallelTwoArcs 0) = 2 ∧
      ∃ F : Fin 3 → Finset (Σ u v : Fin 2, ParallelTwoHom u v),
        F 0 = ∅ ∧
        F 1 = {⟨0, 1, .e0⟩} ∧
        F 2 = parallelTwoArcs ∧
        Monotone F ∧
        (∀ i : Fin 2, IsFlame (0 : Fin 2) (F i.succ)) ∧
        (∀ i : Fin 2, inDegree (F i.succ) (0 : Fin 2) = 0) ∧
        (∀ i : Fin 2, ∀ v ∈ (Finset.univ : Finset (Fin 2)).erase 0,
          localEdgeConn (F i.succ) 0 v = min (localEdgeConn parallelTwoArcs 0 v) (i.val + 1)) ∧
        (∀ i : Fin 2, TauCeti.IsBranching (F i.succ \ F i.castSucc)) := by
  have hconn := localEdgeConn_parallelTwoArcs.2.1
  have hsup : ((Finset.univ : Finset (Fin 2)).erase 0).sup
      (localEdgeConn parallelTwoArcs 0) = 2 := by
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sup_singleton, hconn]
  let F₁ : Finset (Σ u v : Fin 2, ParallelTwoHom u v) := {⟨0, 1, .e0⟩}
  let B₂ : Finset (Σ u v : Fin 2, ParallelTwoHom u v) := {⟨0, 1, .e1⟩}
  have hF₁_arb : TauCeti.IsRootedArborescence (0 : Fin 2) F₁ := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · decide
    · fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact (TauCeti.ReachableWithout.refl _ 0).tail .e0 (by decide)
  have hB₂_arb : TauCeti.IsRootedArborescence (0 : Fin 2) B₂ := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · decide
    · fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact (TauCeti.ReachableWithout.refl _ 0).tail .e1 (by decide)
  have hF₁_props := isRootedArborescence_localEdgeConn_and_isFlame hF₁_arb
  let F : Fin 3 → Finset (Σ u v : Fin 2, ParallelTwoHom u v) := ![∅, F₁, parallelTwoArcs]
  have hFmono : Monotone F := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert hij; decide)
  have hF₂_flame : IsFlame (0 : Fin 2) parallelTwoArcs := fun v hv ↦ by
    have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    change localEdgeConn parallelTwoArcs (0 : Fin 2) 1 = inDegree parallelTwoArcs (1 : Fin 2)
    rw [hconn]; decide
  refine ⟨hsup, F, rfl, rfl, rfl, hFmono, fun i ↦ ?_, fun i ↦ ?_, fun i v hv ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact hF₁_props.1
    · exact hF₂_flame
  · fin_cases i
    · exact hF₁_props.2.1
    · decide
  · have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1
    fin_cases i
    · change localEdgeConn F₁ 0 1 = min (localEdgeConn parallelTwoArcs 0 1) 1
      rw [hF₁_props.2.2 1 (by decide), hconn]; decide
    · change localEdgeConn parallelTwoArcs 0 1 = min (localEdgeConn parallelTwoArcs 0 1) 2
      rw [hconn]; decide
  · fin_cases i
    · change TauCeti.IsBranching (F₁ \ ∅)
      rw [sdiff_empty]; exact isRootedArborescence_isBranching hF₁_arb
    · change TauCeti.IsBranching (F 2 \ F 1)
      have heq : F 2 \ F 1 = B₂ := by decide
      rw [heq]; exact isRootedArborescence_isBranching hB₂_arb

end Witnesses

end Combinatorics.Network
