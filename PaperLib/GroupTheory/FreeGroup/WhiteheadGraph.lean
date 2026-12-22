module

public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import PaperLib.GroupTheory.Automorphism.WhiteheadAlgebra
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Cyclic Whitehead Graphs, Vertex-Deletion Disconnection, and Cut-Vertex Criteria

This module develops cyclic Whitehead graphs of words and free-group elements relative to a free
basis, vertex-deletion disconnection of simple graphs, the omitted-generator cut-vertex criterion,
and the Bestvina--Bridson--Wade cut-vertex-free theorem for minimal-length non-simple elements:

1. **Cyclic Whitehead graphs (`FreeGroup.wordWhiteheadGraph`, `FreeGroupBasis.whiteheadGraph`)**:
   the simple graph on signed basis generators $\iota \times \mathrm{Bool}$ recording cyclic
   adjacent letter transitions of the cyclic reduction of a word or free-group element, together
   with basis reindexing and group-isomorphism transport.
2. **Conjugacy, inversion, and subword monotonicity**: conjugacy and inversion invariance of
   `FreeGroupBasis.whiteheadGraph`, as well as subgraph inclusion from cyclic adjacent-pair
   inclusion and rotated contiguous subwords.
3. **Vertex-deletion disconnection and cut-vertex monotonicity**:
   `SimpleGraph.IsDisconnectingVertex` and `SimpleGraph.HasDisconnectingVertex`, equivalence with
   `TauCeti`'s `SimpleGraph.IsCutVertex` on connected graphs, graph-isomorphism invariance, and
   downward monotonicity under subgraph inclusion.
4. **Omitted-generator cut-vertex criterion**: in rank $\ge 2$, if the cyclic reduction (or
   reduced word) of $w$ relative to a free basis omits a generator index $i_0$, then the signed
   vertices $(i_0, \mathrm{true})$ and $(i_0, \mathrm{false})$ are isolated in the cyclic
   Whitehead graph and hence any remaining vertex is a disconnecting vertex
   (`FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_not_mem_reduceCyclically`,
   `FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_not_mem_toWord`).
5. **Bestvina--Bridson--Wade cut-vertex-free theorem**: for any finite free basis $\mathcal{S}$ of
   $G$, the cyclic Whitehead graph of every minimal-length non-simple element has no disconnecting
   vertex (`FreeGroupBasis.not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut`,
   `FreeGroupBasis.not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength`).
6. **Rank-$2$ witnesses**: explicit evaluation on $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$
   showing that $x_0 x_1$ has a disconnecting vertex whereas the commutator $[x_0, x_1]$ has no
   disconnecting vertex.

## Main declarations

- `FreeGroup.wordWhiteheadGraph`, `FreeGroup.wordWhiteheadGraph_def`,
  `FreeGroup.wordWhiteheadGraph_adj_iff`, `FreeGroup.wordWhiteheadGraph_nil`,
  `FreeGroup.wordWhiteheadGraph_reduce`, `FreeGroup.wordWhiteheadGraph_reduceCyclically`,
  `FreeGroup.wordWhiteheadGraph_adj_iff_of_isReduced`,
  `FreeGroup.wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced`,
  `FreeGroup.wordWhiteheadGraph_eq_of_isRotated`, `FreeGroup.wordWhiteheadGraph_invRev`:
  cyclic Whitehead graph of a word over $\iota \times \mathrm{Bool}$.
- `FreeGroupBasis.whiteheadGraph`, `FreeGroupBasis.whiteheadGraph_def`,
  `FreeGroupBasis.whiteheadGraph_eq_wordWhiteheadGraph`, `FreeGroupBasis.whiteheadGraph_adj_iff`,
  `FreeGroupBasis.whiteheadGraph_one`, `FreeGroupBasis.whiteheadGraph_reindex`,
  `FreeGroupBasis.whiteheadGraph_reindex_adj`,
  `FreeGroupBasis.whiteheadGraph_map`, `FreeGroupBasis.whiteheadGraph_conj`,
  `FreeGroupBasis.whiteheadGraph_inv`, `FreeGroupBasis.whiteheadGraph_le_of_cyclicAdjPairs_subset`,
  `FreeGroupBasis.whiteheadGraph_le_of_rotated_infix`:
  basis-relative cyclic Whitehead graph and invariance/monotonicity properties.
- `SimpleGraph.IsDisconnectingVertex`, `SimpleGraph.HasDisconnectingVertex`,
  `SimpleGraph.isDisconnectingVertex_def`, `SimpleGraph.isDisconnectingVertex_iff`,
  `SimpleGraph.hasDisconnectingVertex_def`, `SimpleGraph.hasDisconnectingVertex_iff`,
  `SimpleGraph.IsCutVertex.isDisconnectingVertex`,
  `SimpleGraph.Connected.isDisconnectingVertex_iff_isCutVertex`,
  `SimpleGraph.Iso.isDisconnectingVertex_iff`, `SimpleGraph.Iso.hasDisconnectingVertex_iff`,
  `SimpleGraph.IsDisconnectingVertex.of_le`, `SimpleGraph.HasDisconnectingVertex.of_le`,
  `FreeGroupBasis.isDisconnectingVertex_whiteheadGraph_of_le`,
  `FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_le`,
  `FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_rotated_infix`:
  vertex-deletion disconnection, cut-vertex bridge, and subgraph monotonicity.
- `FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_not_mem_reduceCyclically`,
  `FreeGroupBasis.hasDisconnectingVertex_whiteheadGraph_of_not_mem_toWord`:
  omitted-generator cut-vertex criterion in rank $\ge 2$.
- `FreeGroup.not_hasDisconnectingVertex_wordWhiteheadGraph_of_locallyMinimal`,
  `FreeGroupBasis.not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut`,
  `FreeGroupBasis.not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength`:
  Bestvina--Bridson--Wade cut-vertex-free theorem for minimal-length non-simple elements.
- `FreeGroup.hasDisconnectingVertex_whiteheadGraph_mul_fin_two`,
  `FreeGroup.not_hasDisconnectingVertex_whiteheadGraph_commutator_fin_two`:
  rank-$2$ witnesses on `FreeGroup (Fin 2)`.

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### 1. Cyclic Whitehead Graphs of Words and Free-Group Elements -/

namespace FreeGroup

section WordWhiteheadGraphHelpers

private lemma isCyclicallyReduced_reduceCyclically_reduce {α : Type*} [DecidableEq α]
    (L : List (α × Bool)) : IsCyclicallyReduced (reduceCyclically (reduce L)) :=
  reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := mk L))

private lemma reduceCyclically_reduce_isRotated_of_isConj {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} (h : IsConj (mk L₁) (mk L₂)) :
    reduceCyclically (reduce L₁) ~r reduceCyclically (reduce L₂) :=
  isConj_iff_isRotated_reduceCyclically.mp h

private lemma cyclicAdjPairs_map {α β : Type*} (f : α → β) (w : List α) :
    cyclicAdjPairs (w.map f) = (cyclicAdjPairs w).map (Prod.map f f) := by
  cases w with
  | nil => simp
  | cons a l => rw [List.map_cons, cyclicAdjPairs_cons, cyclicAdjPairs_cons, ← List.zip_map]; simp

private lemma isCyclicallyReduced_map_prod {ι κ : Type*} {e : ι ≃ κ} {w : List (ι × Bool)}
    (hw : IsCyclicallyReduced w) : IsCyclicallyReduced (w.map (Prod.map e id)) := by
  rw [isCyclicallyReduced_iff_head_getLast] at hw ⊢
  refine ⟨?_, fun a b ha hb ↦ ?_⟩
  · rw [FreeGroup.IsReduced, List.isChain_map]
    exact hw.1.imp fun u v huv hfst ↦ huv (e.injective hfst)
  · rw [List.head?_map, Option.map_eq_some_iff] at ha
    rw [List.getLast?_map, Option.map_eq_some_iff] at hb
    obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
    intro hbar; apply hw.2 u v hu hv
    rcases u with ⟨ui, ub⟩; rcases v with ⟨vi, vb⟩
    simp only [Prod.map_apply, id_eq, SignedGen.bar_mk, Prod.mk.injEq] at hbar
    exact Prod.ext (e.injective hbar.1) hbar.2

private lemma reduceCyclically_reduce_map_prod_isRotated {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (L : List (ι × Bool)) :
    reduceCyclically (reduce (L.map (Prod.map e id))) ~r
      (reduceCyclically (reduce L)).map (Prod.map e id) := by
  have hcyc := isCyclicallyReduced_reduceCyclically_reduce L
  have hcyc_map : IsCyclicallyReduced ((reduceCyclically (reduce L)).map (Prod.map e id)) :=
    isCyclicallyReduced_map_prod hcyc
  have hmap_word : ∀ W : List (ι × Bool),
      freeGroupCongr e (mk W) = mk (W.map (Prod.map e id)) := fun W ↦ by
    change map e (mk W) = _; rw [map.mk]; rfl
  have hconj_map :
      mk ((reduceCyclically.conjugator (reduce L)).map (Prod.map e id)) *
        mk ((reduceCyclically (reduce L)).map (Prod.map e id)) *
        (mk ((reduceCyclically.conjugator (reduce L)).map (Prod.map e id)))⁻¹ =
        mk (L.map (Prod.map e id)) := by
    have hcongr := congrArg (freeGroupCongr e)
      (mk_conjugator_mul_mk_reduceCyclically (reduce L))
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← toWord_mk (L₁ := L), mk_toWord,
      hmap_word, hmap_word, hmap_word] at hcongr
    exact hcongr
  rw [← isConj_mk_iff_isRotated (isCyclicallyReduced_reduceCyclically_reduce _) hcyc_map]
  exact (isConj_mk_reduceCyclically (reduce (L.map (Prod.map e id)))).symm.trans
    ((isConj_iff.mpr ⟨mk ((reduceCyclically.conjugator (reduce L)).map (Prod.map e id)),
      by simpa [← toWord_mk, mk_toWord] using hconj_map⟩).symm)

end WordWhiteheadGraphHelpers

/-- The **cyclic Whitehead graph** of a word `L : List (ι × Bool)` over signed generators
$\iota \times \mathrm{Bool}$: the simple graph with vertex set $\iota \times \mathrm{Bool}$ where
distinct vertices $x \ne y$ are adjacent iff $(x, \bar{y})$ or $(y, \bar{x})$ occurs as a cyclic
adjacent letter pair in the cyclic reduction of `FreeGroup.reduce L`. -/
noncomputable def wordWhiteheadGraph {ι : Type*} (L : List (ι × Bool)) : SimpleGraph (ι × Bool) :=
  let _ := Classical.decEq ι
  { Adj := fun x y ↦ x ≠ y ∧
      ((x, SignedGen.bar y) ∈ cyclicAdjPairs (reduceCyclically (reduce L)) ∨
        (y, SignedGen.bar x) ∈ cyclicAdjPairs (reduceCyclically (reduce L)))
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }

/-- Definitional formula for `FreeGroup.wordWhiteheadGraph`. -/
theorem wordWhiteheadGraph_def {ι : Type*} (L : List (ι × Bool)) (x y : ι × Bool) :
    (wordWhiteheadGraph L).Adj x y =
      (let _ := Classical.decEq ι
       x ≠ y ∧
         ((x, SignedGen.bar y) ∈ cyclicAdjPairs (reduceCyclically (reduce L)) ∨
           (y, SignedGen.bar x) ∈ cyclicAdjPairs (reduceCyclically (reduce L)))) := by rfl

/-- Adjacency characterization of `FreeGroup.wordWhiteheadGraph` using an ambient `[DecidableEq ι]`
instance. -/
theorem wordWhiteheadGraph_adj_iff {ι : Type*} [DecidableEq ι] (L : List (ι × Bool))
    (x y : ι × Bool) :
    (wordWhiteheadGraph L).Adj x y ↔
      x ≠ y ∧
        ((x, SignedGen.bar y) ∈ cyclicAdjPairs (reduceCyclically (reduce L)) ∨
          (y, SignedGen.bar x) ∈ cyclicAdjPairs (reduceCyclically (reduce L))) := by
  dsimp only [wordWhiteheadGraph]
  cases Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›
  rfl

/-- The cyclic Whitehead graph of the empty word has no edges. -/
@[simp, grind =] theorem wordWhiteheadGraph_nil {ι : Type*} :
    wordWhiteheadGraph ([] : List (ι × Bool)) = ⊥ := by
  classical
  ext x y
  rw [wordWhiteheadGraph_adj_iff]
  simp

/-- Passing to `FreeGroup.reduce` does not change `FreeGroup.wordWhiteheadGraph`. -/
@[simp, grind =] theorem wordWhiteheadGraph_reduce {ι : Type*} [DecidableEq ι]
    (L : List (ι × Bool)) :
    wordWhiteheadGraph (reduce L) = wordWhiteheadGraph L := by
  ext x y
  rw [wordWhiteheadGraph_adj_iff, wordWhiteheadGraph_adj_iff,
    ← toWord_mk (L₁ := reduce L), ← toWord_mk (L₁ := L), mk_toWord]

/-- Passing to `FreeGroup.reduceCyclically` does not change `FreeGroup.wordWhiteheadGraph`. -/
@[simp, grind =] theorem wordWhiteheadGraph_reduceCyclically {ι : Type*} [DecidableEq ι]
    (L : List (ι × Bool)) :
    wordWhiteheadGraph (reduceCyclically L) = wordWhiteheadGraph L := by
  have hrot := reduceCyclically_reduce_isRotated_of_isConj (isConj_mk_reduceCyclically L)
  ext x y
  rw [wordWhiteheadGraph_adj_iff, wordWhiteheadGraph_adj_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hor ↦ hor.elim (fun h1 ↦ Or.inl (mem_cyclicAdjPairs_of_isRotated hrot.symm h1))
        (fun h2 ↦ Or.inr (mem_cyclicAdjPairs_of_isRotated hrot.symm h2)),
     fun hor ↦ hor.elim (fun h1 ↦ Or.inl (mem_cyclicAdjPairs_of_isRotated hrot h1))
        (fun h2 ↦ Or.inr (mem_cyclicAdjPairs_of_isRotated hrot h2))⟩

/-- Adjacency characterization of `FreeGroup.wordWhiteheadGraph` on a reduced word. -/
theorem wordWhiteheadGraph_adj_iff_of_isReduced {ι : Type*} [DecidableEq ι]
    {w : List (ι × Bool)} (hw : IsReduced w) (x y : ι × Bool) :
    (wordWhiteheadGraph w).Adj x y ↔
      x ≠ y ∧
        ((x, SignedGen.bar y) ∈ cyclicAdjPairs (reduceCyclically w) ∨
          (y, SignedGen.bar x) ∈ cyclicAdjPairs (reduceCyclically w)) := by
  rw [wordWhiteheadGraph_adj_iff, hw.reduce_eq]

/-- Adjacency characterization of `FreeGroup.wordWhiteheadGraph` on a cyclically reduced word. -/
theorem wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced {ι : Type*} {w : List (ι × Bool)}
    (hw : IsCyclicallyReduced w) (x y : ι × Bool) :
    (wordWhiteheadGraph w).Adj x y ↔
      x ≠ y ∧
        ((x, SignedGen.bar y) ∈ cyclicAdjPairs w ∨
          (y, SignedGen.bar x) ∈ cyclicAdjPairs w) := by
  classical
  rw [wordWhiteheadGraph_adj_iff, hw.1.reduce_eq,
    reduceCyclically_eq_self_of_isCyclicallyReduced hw]

/-- Cyclic rotation preserves `FreeGroup.wordWhiteheadGraph`. -/
theorem wordWhiteheadGraph_eq_of_isRotated {ι : Type*} {L₁ L₂ : List (ι × Bool)} (h : L₁ ~r L₂) :
    wordWhiteheadGraph L₁ = wordWhiteheadGraph L₂ := by
  classical
  have hrot_cyc := reduceCyclically_reduce_isRotated_of_isConj (isConj_mk_of_isRotated h)
  ext x y
  rw [wordWhiteheadGraph_adj_iff, wordWhiteheadGraph_adj_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hor ↦ hor.elim (fun h1 ↦ Or.inl (mem_cyclicAdjPairs_of_isRotated hrot_cyc h1))
        (fun h2 ↦ Or.inr (mem_cyclicAdjPairs_of_isRotated hrot_cyc h2)),
     fun hor ↦ hor.elim (fun h1 ↦ Or.inl (mem_cyclicAdjPairs_of_isRotated hrot_cyc.symm h1))
        (fun h2 ↦ Or.inr (mem_cyclicAdjPairs_of_isRotated hrot_cyc.symm h2))⟩

/-- Formal word inversion preserves `FreeGroup.wordWhiteheadGraph`. -/
@[simp, grind =] theorem wordWhiteheadGraph_invRev {ι : Type*} (L : List (ι × Bool)) :
    wordWhiteheadGraph (invRev L) = wordWhiteheadGraph L := by
  classical
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_mk_reduceCyclically (reduce L))
  have hc' : c * mk L * c⁻¹ = mk (reduceCyclically (reduce L)) := by
    simpa only [← toWord_mk (L₁ := L), mk_toWord] using hc
  have hconj : IsConj (mk (invRev L)) (mk (invRev (reduceCyclically (reduce L)))) := by
    refine isConj_iff.mpr ⟨c, ?_⟩
    rw [← inv_mk (L := L), ← inv_mk (L := reduceCyclically (reduce L)), ← hc']
    group
  have hrot : reduceCyclically (reduce (invRev L)) ~r invRev (reduceCyclically (reduce L)) := by
    have h1 := reduceCyclically_reduce_isRotated_of_isConj hconj
    have hcyc := isCyclicallyReduced_invRev (isCyclicallyReduced_reduceCyclically_reduce L)
    rwa [hcyc.1.reduce_eq, reduceCyclically_eq_self_of_isCyclicallyReduced hcyc] at h1
  ext x y
  rw [wordWhiteheadGraph_adj_iff, wordWhiteheadGraph_adj_iff]
  refine and_congr_right fun _ ↦ ?_
  have hiff : ∀ u v : ι × Bool,
      (u, SignedGen.bar v) ∈ cyclicAdjPairs (reduceCyclically (reduce (invRev L))) ↔
        (v, SignedGen.bar u) ∈ cyclicAdjPairs (reduceCyclically (reduce L)) := by
    intro u v
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have h1' := mem_cyclicAdjPairs_of_isRotated hrot h1
      rw [mem_cyclicAdjPairs_invRev_iff, SignedGen.bar_bar] at h1'
      exact h1'
    · have h2' : (SignedGen.bar (SignedGen.bar v), SignedGen.bar u) ∈
          cyclicAdjPairs (reduceCyclically (reduce L)) := by simpa using h2
      exact mem_cyclicAdjPairs_of_isRotated hrot.symm (mem_cyclicAdjPairs_invRev_iff.mpr h2')
  exact ⟨fun hor ↦ hor.elim (fun h1 ↦ Or.inr ((hiff x y).mp h1))
      (fun h2 ↦ Or.inl ((hiff y x).mp h2)),
    fun hor ↦ hor.elim (fun h1 ↦ Or.inr ((hiff y x).mpr h1))
      (fun h2 ↦ Or.inl ((hiff x y).mpr h2))⟩

private lemma wordWhiteheadGraph_map_prod {ι κ : Type*} (e : ι ≃ κ) (L : List (ι × Bool)) :
    wordWhiteheadGraph (L.map (Prod.map e id)) =
      (wordWhiteheadGraph L).map (Equiv.prodCongr e (Equiv.refl Bool)).toEmbedding := by
  classical
  have hrot := reduceCyclically_reduce_map_prod_isRotated e L
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  rw [wordWhiteheadGraph_adj_iff, SimpleGraph.map_adj]
  have hmem_iff : ∀ u v : κ × Bool,
      (u, SignedGen.bar v) ∈ cyclicAdjPairs (reduceCyclically (reduce (L.map (Prod.map e id)))) ↔
        (u, SignedGen.bar v) ∈ cyclicAdjPairs ((reduceCyclically (reduce L)).map (Prod.map e id)) :=
    fun u v ↦ ⟨mem_cyclicAdjPairs_of_isRotated hrot, mem_cyclicAdjPairs_of_isRotated hrot.symm⟩
  rw [hmem_iff, hmem_iff, cyclicAdjPairs_map]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨(e.symm i₁, b₁), (e.symm i₂, b₂), ?_, by simp, by simp⟩
    rw [wordWhiteheadGraph_adj_iff]
    refine ⟨fun heq ↦ hne ?_, ?_⟩
    · have h1 := congrArg (Prod.map e id) heq
      simpa using h1
    · rcases hor with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨⟨u, v⟩, huv, heq⟩ := h1
        refine Or.inl ?_
        have hbar : (SignedGen.bar (e.symm i₂, b₂)) = (e.symm i₂, !b₂) := rfl
        rw [hbar]
        rcases u with ⟨ui, ub⟩; rcases v with ⟨vi, vb⟩
        simp only [Prod.map_apply, id_eq, SignedGen.bar_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨hvi, rfl⟩⟩
        have hvi' : vi = e.symm i₂ := e.injective (by simpa using hvi)
        subst hvi'; simpa using huv
      · rw [List.mem_map] at h2
        obtain ⟨⟨u, v⟩, huv, heq⟩ := h2
        refine Or.inr ?_
        have hbar : (SignedGen.bar (e.symm i₁, b₁)) = (e.symm i₁, !b₁) := rfl
        rw [hbar]
        rcases u with ⟨ui, ub⟩; rcases v with ⟨vi, vb⟩
        simp only [Prod.map_apply, id_eq, SignedGen.bar_mk, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨hvi, rfl⟩⟩
        have hvi' : vi = e.symm i₁ := e.injective (by simpa using hvi)
        subst hvi'; simpa using huv
  · rintro ⟨⟨u₁, s₁⟩, ⟨u₂, s₂⟩, hadj, heq₁, heq₂⟩
    rw [wordWhiteheadGraph_adj_iff] at hadj
    simp only [Equiv.toEmbedding_apply, Equiv.prodCongr_apply] at heq₁ heq₂
    rcases heq₁ with ⟨rfl, rfl⟩; rcases heq₂ with ⟨rfl, rfl⟩
    refine ⟨fun h ↦ hadj.1 ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) h.2
    · rcases hadj.2 with h1 | h2
      · left; rw [List.mem_map]
        exact ⟨((u₁, s₁), SignedGen.bar (u₂, s₂)), h1, rfl⟩
      · right; rw [List.mem_map]
        exact ⟨((u₂, s₂), SignedGen.bar (u₁, s₁)), h2, rfl⟩

end FreeGroup

namespace FreeGroupBasis

section BasisWhiteheadGraphDefs

variable {G : Type*} [Group G] {ι : Type*}

/-- The **cyclic Whitehead graph** of `w : G` with respect to `b : FreeGroupBasis ι G`: the simple
graph `FreeGroup.wordWhiteheadGraph (b.repr w).toWord` on $\iota \times \mathrm{Bool}$. -/
noncomputable def whiteheadGraph (b : FreeGroupBasis ι G) (w : G) : SimpleGraph (ι × Bool) := by
  classical
  exact FreeGroup.wordWhiteheadGraph (b.repr w).toWord

/-- Definitional formula for `FreeGroupBasis.whiteheadGraph`. -/
theorem whiteheadGraph_def (b : FreeGroupBasis ι G) (w : G) :
    b.whiteheadGraph w = (by classical exact FreeGroup.wordWhiteheadGraph (b.repr w).toWord) := by
  rfl

/-- Bridge between `FreeGroupBasis.whiteheadGraph` and `FreeGroup.wordWhiteheadGraph` when
`[DecidableEq ι]` is available. -/
theorem whiteheadGraph_eq_wordWhiteheadGraph [DecidableEq ι] (b : FreeGroupBasis ι G) (w : G) :
    b.whiteheadGraph w = FreeGroup.wordWhiteheadGraph (b.repr w).toWord := by
  dsimp only [whiteheadGraph]
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  convert rfl

/-- Adjacency characterization of `FreeGroupBasis.whiteheadGraph`. -/
theorem whiteheadGraph_adj_iff [DecidableEq ι] (b : FreeGroupBasis ι G) (w : G)
    (x y : ι × Bool) :
    (b.whiteheadGraph w).Adj x y ↔
      x ≠ y ∧
        ((x, FreeGroup.SignedGen.bar y) ∈
            FreeGroup.cyclicAdjPairs (FreeGroup.reduceCyclically (b.repr w).toWord) ∨
          (y, FreeGroup.SignedGen.bar x) ∈
            FreeGroup.cyclicAdjPairs (FreeGroup.reduceCyclically (b.repr w).toWord)) := by
  rw [b.whiteheadGraph_eq_wordWhiteheadGraph, FreeGroup.wordWhiteheadGraph_adj_iff,
    FreeGroup.reduce_toWord]

/-- The cyclic Whitehead graph of the identity element `1 : G` is empty (`⊥`). -/
@[simp, grind =] theorem whiteheadGraph_one (b : FreeGroupBasis ι G) :
    b.whiteheadGraph 1 = ⊥ := by
  classical
  rw [b.whiteheadGraph_eq_wordWhiteheadGraph, map_one, FreeGroup.toWord_one,
    FreeGroup.wordWhiteheadGraph_nil]

end BasisWhiteheadGraphDefs

/-- Reindexing a free basis `b : FreeGroupBasis ι G` along `e : ι ≃ κ` pushes forward
`FreeGroupBasis.whiteheadGraph` along `Equiv.prodCongr e (Equiv.refl Bool)`. -/
@[simp, grind =] theorem whiteheadGraph_reindex {G : Type*} [Group G] {ι κ : Type*}
    (b : FreeGroupBasis ι G) (e : ι ≃ κ) (w : G) :
    (b.reindex e).whiteheadGraph w =
      (b.whiteheadGraph w).map (Equiv.prodCongr e (Equiv.refl Bool)).toEmbedding := by
  classical
  rw [(b.reindex e).whiteheadGraph_eq_wordWhiteheadGraph, b.whiteheadGraph_eq_wordWhiteheadGraph]
  have hword : ((b.reindex e).repr w).toWord = (b.repr w).toWord.map (Prod.map e id) := by
    change (FreeGroup.map e (b.repr w)).toWord = _
    conv_lhs => rw [← FreeGroup.mk_toWord (x := b.repr w), FreeGroup.map.mk]
    rw [FreeGroup.toWord_mk]
    refine FreeGroup.IsReduced.reduce_eq ?_
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact FreeGroup.isReduced_toWord.imp fun u v huv hfst ↦ huv (e.injective hfst)
  rw [hword]
  exact FreeGroup.wordWhiteheadGraph_map_prod e (b.repr w).toWord

/-- Adjacency equivalence under `FreeGroupBasis.reindex`. -/
theorem whiteheadGraph_reindex_adj {G : Type*} [Group G] {ι κ : Type*}
    (b : FreeGroupBasis ι G) (e : ι ≃ κ) (w : G) (i j : ι) (s t : Bool) :
    ((b.reindex e).whiteheadGraph w).Adj (e i, s) (e j, t) ↔
      (b.whiteheadGraph w).Adj (i, s) (j, t) := by
  simp only [whiteheadGraph_reindex, SimpleGraph.map_adj, Equiv.toEmbedding_apply,
    Equiv.prodCongr_apply]
  exact ⟨fun ⟨a, b₁, hab, ha, hb⟩ ↦ by
    have ha' : a = (i, s) := Prod.ext (e.injective (Prod.mk.inj ha).1) (Prod.mk.inj ha).2
    have hb' : b₁ = (j, t) := Prod.ext (e.injective (Prod.mk.inj hb).1) (Prod.mk.inj hb).2
    rwa [ha', hb'] at hab,
    fun h ↦ ⟨(i, s), (j, t), h, rfl, rfl⟩⟩

/-- Pushing a free basis forward along a group isomorphism `e : G ≃* H` transports
`FreeGroupBasis.whiteheadGraph` contravariantly via `e.symm`. -/
@[simp, grind =] theorem whiteheadGraph_map {G H : Type*} [Group G] [Group H] {ι : Type*}
    (b : FreeGroupBasis ι G) (e : G ≃* H) (v : H) :
    (b.map e).whiteheadGraph v = b.whiteheadGraph (e.symm v) := by rfl

/-! ### 2. Conjugacy, Inversion, and Subword Monotonicity of Whitehead Graphs -/

/-- **Conjugacy invariance**: conjugate elements of `G` have identical cyclic Whitehead graphs
with respect to any free basis `b : FreeGroupBasis ι G`. -/
@[simp, grind =] theorem whiteheadGraph_conj {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (g w : G) :
    b.whiteheadGraph (g * w * g⁻¹) = b.whiteheadGraph w := by
  classical
  rw [b.whiteheadGraph_eq_wordWhiteheadGraph, b.whiteheadGraph_eq_wordWhiteheadGraph]
  have hconj : IsConj (b.repr (g * w * g⁻¹)) (b.repr w) := by
    rw [map_mul, map_mul, map_inv]
    exact isConj_iff.mpr ⟨(b.repr g)⁻¹, by group⟩
  have hrot := FreeGroup.isConj_iff_isRotated_reduceCyclically.mp hconj
  rw [← FreeGroup.wordWhiteheadGraph_reduceCyclically (b.repr (g * w * g⁻¹)).toWord,
    ← FreeGroup.wordWhiteheadGraph_reduceCyclically (b.repr w).toWord]
  exact FreeGroup.wordWhiteheadGraph_eq_of_isRotated hrot

/-- **Inversion invariance**: `w⁻¹` and `w` have identical cyclic Whitehead graphs with respect to
any free basis `b : FreeGroupBasis ι G`. -/
@[simp, grind =] theorem whiteheadGraph_inv {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (w : G) :
    b.whiteheadGraph w⁻¹ = b.whiteheadGraph w := by
  classical
  rw [b.whiteheadGraph_eq_wordWhiteheadGraph, b.whiteheadGraph_eq_wordWhiteheadGraph, map_inv,
    FreeGroup.toWord_inv, FreeGroup.wordWhiteheadGraph_invRev]

/-- **Cyclic adjacent-pair monotonicity**: if every cyclic adjacent letter pair in the cyclic
reduction of `u` also occurs in the cyclic reduction of `v`, then `b.whiteheadGraph u ≤
b.whiteheadGraph v`. -/
theorem whiteheadGraph_le_of_cyclicAdjPairs_subset {G : Type*} [Group G] {ι : Type*}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {u v : G}
    (hsub : ∀ p ∈ FreeGroup.cyclicAdjPairs (FreeGroup.reduceCyclically (b.repr u).toWord),
      p ∈ FreeGroup.cyclicAdjPairs (FreeGroup.reduceCyclically (b.repr v).toWord)) :
    b.whiteheadGraph u ≤ b.whiteheadGraph v := by
  intro x y hxy
  rw [b.whiteheadGraph_adj_iff] at hxy ⊢
  exact ⟨hxy.1, hxy.2.imp (fun h1 ↦ hsub _ h1) (fun h2 ↦ hsub _ h2)⟩

/-- **Rotated contiguous-subword monotonicity**: for cyclically reduced elements `u, v : G` relative
to `b`, if every cyclic adjacent letter pair in some cyclic rotation `L₁` of `(b.repr u).toWord`
occurs as a two-letter contiguous subword (`<:+:`) in some cyclic rotation `L₂` of
`(b.repr v).toWord` or `(b.repr v⁻¹).toWord`, then `b.whiteheadGraph u ≤ b.whiteheadGraph v`. -/
theorem whiteheadGraph_le_of_rotated_infix {G : Type*} [Group G] {ι : Type*}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {u v : G}
    (hu : b.IsCyclicallyReduced u) (hv : b.IsCyclicallyReduced v)
    {L₁ : List (ι × Bool)} (hL₁ : L₁ ~r (b.repr u).toWord)
    (hinf : ∀ p ∈ FreeGroup.cyclicAdjPairs L₁,
      ∃ L₂ : List (ι × Bool),
        (L₂ ~r (b.repr v).toWord ∨ L₂ ~r (b.repr v⁻¹).toWord) ∧ [p.1, p.2] <:+: L₂) :
    b.whiteheadGraph u ≤ b.whiteheadGraph v := by
  have hu_cyc : FreeGroup.IsCyclicallyReduced (b.repr u).toWord :=
    b.isCyclicallyReduced_iff_toWord.mp hu
  have hv_cyc : FreeGroup.IsCyclicallyReduced (b.repr v).toWord :=
    b.isCyclicallyReduced_iff_toWord.mp hv
  have hv_inv_cyc : FreeGroup.IsCyclicallyReduced (b.repr v⁻¹).toWord := by
    rw [map_inv, FreeGroup.toWord_inv]; exact FreeGroup.isCyclicallyReduced_invRev hv_cyc
  intro x y hxy
  rw [b.whiteheadGraph_adj_iff,
    FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced hu_cyc] at hxy
  have hpair : ∀ {a c : ι × Bool},
      (a, FreeGroup.SignedGen.bar c) ∈ FreeGroup.cyclicAdjPairs (b.repr u).toWord →
      a ≠ c → (b.whiteheadGraph v).Adj a c := by
    intro a c hac hne
    obtain ⟨L₂, hrot₂, hsub₂⟩ :=
      hinf _ (FreeGroup.mem_cyclicAdjPairs_of_isRotated hL₁.symm hac)
    have hmem₂ : (a, FreeGroup.SignedGen.bar c) ∈ FreeGroup.cyclicAdjPairs L₂ :=
      FreeGroup.mem_cyclicAdjPairs_of_infix hsub₂
    rcases hrot₂ with hL₂_v | hL₂_vinv
    · rw [b.whiteheadGraph_adj_iff,
        FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced hv_cyc]
      exact ⟨hne, Or.inl (FreeGroup.mem_cyclicAdjPairs_of_isRotated hL₂_v hmem₂)⟩
    · rw [← b.whiteheadGraph_inv v, b.whiteheadGraph_adj_iff,
        FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced hv_inv_cyc]
      exact ⟨hne, Or.inl (FreeGroup.mem_cyclicAdjPairs_of_isRotated hL₂_vinv hmem₂)⟩
  rcases hxy.2 with h1 | h2
  · exact hpair h1 hxy.1
  · exact (hpair h2 hxy.1.symm).symm

end FreeGroupBasis

/-! ### 3. Vertex-Deletion Disconnection and Cut-Vertex Monotonicity -/

namespace SimpleGraph

section DisconnectingVertexDefs

variable {V : Type*}

/-- A vertex `v : V` is a **disconnecting vertex** of `G : SimpleGraph V` if deleting `v` yields a
non-preconnected induced subgraph `G.induce {x | x ≠ v}`. -/
def IsDisconnectingVertex (G : SimpleGraph V) (v : V) : Prop :=
  ¬ (G.induce {x | x ≠ v}).Preconnected

/-- Definitional formula for `SimpleGraph.IsDisconnectingVertex`. -/
theorem isDisconnectingVertex_def (G : SimpleGraph V) (v : V) :
    G.IsDisconnectingVertex v = ¬ (G.induce {x | x ≠ v}).Preconnected := by rfl

/-- Equivalence characterization for `SimpleGraph.IsDisconnectingVertex`. -/
theorem isDisconnectingVertex_iff {G : SimpleGraph V} {v : V} :
    G.IsDisconnectingVertex v ↔ ¬ (G.induce {x | x ≠ v}).Preconnected := Iff.rfl

/-- A simple graph `G : SimpleGraph V` **has a disconnecting vertex** if there exists `v : V`
whose deletion leaves a non-preconnected graph. -/
def HasDisconnectingVertex (G : SimpleGraph V) : Prop :=
  ∃ v : V, G.IsDisconnectingVertex v

/-- Definitional formula for `SimpleGraph.HasDisconnectingVertex`. -/
theorem hasDisconnectingVertex_def (G : SimpleGraph V) :
    G.HasDisconnectingVertex = ∃ v : V, G.IsDisconnectingVertex v := by rfl

/-- Equivalence characterization for `SimpleGraph.HasDisconnectingVertex`. -/
theorem hasDisconnectingVertex_iff {G : SimpleGraph V} :
    G.HasDisconnectingVertex ↔ ∃ v : V, G.IsDisconnectingVertex v := Iff.rfl

end DisconnectingVertexDefs

private lemma walk_induce_notMem_support {V : Type*} {G : SimpleGraph V} {v : V}
    {a b : {x : V | x ≠ v}} (q : (G.induce {x | x ≠ v}).Walk a b) :
    v ∉ (q.map (Embedding.induce {x | x ≠ v}).toHom).support := by
  induction q with
  | @nil u => exact fun h ↦ u.property (List.mem_singleton.mp h).symm
  | @cons x y z _ _ ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨x.property.symm, ih⟩

/-- Every cut vertex of a simple graph in the sense of `TauCeti` is a disconnecting vertex. -/
theorem IsCutVertex.isDisconnectingVertex {V : Type*} {G : SimpleGraph V} {v : V}
    (h : G.IsCutVertex v) : G.IsDisconnectingVertex v := by
  obtain ⟨u, w, huv, hwv, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp h
  intro hpre
  obtain ⟨q⟩ := hpre ⟨u, huv⟩ ⟨w, hwv⟩
  exact walk_induce_notMem_support q (hall (q.map (Embedding.induce {x | x ≠ v}).toHom))

/-- On a connected simple graph, `SimpleGraph.IsDisconnectingVertex` coincides with
`TauCeti`'s `SimpleGraph.IsCutVertex`. -/
theorem Connected.isDisconnectingVertex_iff_isCutVertex {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {v : V} :
    G.IsDisconnectingVertex v ↔ G.IsCutVertex v := by
  refine ⟨fun hdisc ↦ ?_, IsCutVertex.isDisconnectingVertex⟩
  rw [SimpleGraph.isDisconnectingVertex_iff, Preconnected] at hdisc
  push Not at hdisc
  obtain ⟨u, w, hnot⟩ := hdisc
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨u.val, w.val, u.property, w.property, hG.preconnected u.val w.val, fun p ↦ ?_⟩
  by_contra hvp
  exact hnot ⟨p.induce {x | x ≠ v} fun y hy hyx ↦ hvp (hyx ▸ hy)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDisconnectingVertex`. -/
theorem Iso.isDisconnectingVertex_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (v : V) :
    G₂.IsDisconnectingVertex (e v) ↔ G₁.IsDisconnectingVertex v := by
  rw [SimpleGraph.isDisconnectingVertex_iff, SimpleGraph.isDisconnectingVertex_iff, not_iff_not]
  let f : (G₁.induce {x | x ≠ v}) →g (G₂.induce {y | y ≠ e v}) :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
      map_rel' := fun hadj ↦ e.map_rel_iff.mpr hadj }
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨⟨e.symm y.val, fun h ↦ y.property (by have h' := congrArg e h; simpa using h')⟩,
      Subtype.ext (RelIso.apply_symm_apply e y.val)⟩
  let f' : (G₂.induce {y | y ≠ e v}) →g (G₁.induce {x | x ≠ v}) :=
    { toFun := fun y ↦
        ⟨e.symm y.val, fun h ↦ y.property (by have h' := congrArg e h; simpa using h')⟩
      map_rel' := fun hadj ↦ e.symm.map_rel_iff.mpr hadj }
  have hf'_surj : Function.Surjective f' := fun x ↦
    ⟨⟨e x.val, fun h ↦ x.property (e.injective h)⟩,
      Subtype.ext (RelIso.symm_apply_apply e x.val)⟩
  exact ⟨fun h2 ↦ h2.map f' hf'_surj, fun h1 ↦ h1.map f hf_surj⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasDisconnectingVertex`. -/
theorem Iso.hasDisconnectingVertex_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) :
    G₂.HasDisconnectingVertex ↔ G₁.HasDisconnectingVertex :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, (e.isDisconnectingVertex_iff (e.symm w)).mp
      (by simpa using hw)⟩,
   fun ⟨v, hv⟩ ↦ ⟨e v, (e.isDisconnectingVertex_iff v).mpr hv⟩⟩

/-- **Subgraph monotonicity of disconnecting vertices**: if `G₁ ≤ G₂` and `v` disconnects `G₂`,
then `v` also disconnects `G₁`. -/
theorem IsDisconnectingVertex.of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {v : V} (hv : G₂.IsDisconnectingVertex v) :
    G₁.IsDisconnectingVertex v := by
  intro hpre
  exact hv (hpre.mono fun _ _ hadj ↦ hle hadj)

/-- **Subgraph monotonicity of having a disconnecting vertex**: if `G₁ ≤ G₂` and `G₂` has a
disconnecting vertex, then `G₁` also has a disconnecting vertex. -/
theorem HasDisconnectingVertex.of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : G₂.HasDisconnectingVertex) :
    G₁.HasDisconnectingVertex :=
  let ⟨v, hv⟩ := h; ⟨v, hv.of_le hle⟩

end SimpleGraph

namespace FreeGroupBasis

/-- Subgraph monotonicity of `SimpleGraph.IsDisconnectingVertex` for cyclic Whitehead graphs. -/
theorem isDisconnectingVertex_whiteheadGraph_of_le {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {u v : G} (hle : b.whiteheadGraph u ≤ b.whiteheadGraph v)
    {x : ι × Bool} (hx : (b.whiteheadGraph v).IsDisconnectingVertex x) :
    (b.whiteheadGraph u).IsDisconnectingVertex x :=
  hx.of_le hle

/-- Subgraph monotonicity of `SimpleGraph.HasDisconnectingVertex` for cyclic Whitehead graphs. -/
theorem hasDisconnectingVertex_whiteheadGraph_of_le {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {u v : G} (hle : b.whiteheadGraph u ≤ b.whiteheadGraph v)
    (hv : (b.whiteheadGraph v).HasDisconnectingVertex) :
    (b.whiteheadGraph u).HasDisconnectingVertex :=
  hv.of_le hle

/-- If `u, v : G` are cyclically reduced relative to `b`, every cyclic adjacent letter pair of some
cyclic rotation of `(b.repr u).toWord` appears as a contiguous subword in some cyclic rotation of
`(b.repr v).toWord` or `(b.repr v⁻¹).toWord`, and `b.whiteheadGraph v` has a disconnecting vertex,
then `b.whiteheadGraph u` also has a disconnecting vertex. -/
theorem hasDisconnectingVertex_whiteheadGraph_of_rotated_infix {G : Type*} [Group G] {ι : Type*}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {u v : G}
    (hu : b.IsCyclicallyReduced u) (hv : b.IsCyclicallyReduced v)
    {L₁ : List (ι × Bool)} (hL₁ : L₁ ~r (b.repr u).toWord)
    (hinf : ∀ p ∈ FreeGroup.cyclicAdjPairs L₁,
      ∃ L₂ : List (ι × Bool),
        (L₂ ~r (b.repr v).toWord ∨ L₂ ~r (b.repr v⁻¹).toWord) ∧ [p.1, p.2] <:+: L₂)
    (hdisc : (b.whiteheadGraph v).HasDisconnectingVertex) :
    (b.whiteheadGraph u).HasDisconnectingVertex :=
  hdisc.of_le (b.whiteheadGraph_le_of_rotated_infix hu hv hL₁ hinf)

end FreeGroupBasis

/-! ### 4 & 5. Hoare Turn-Cut Bounds, Cut-Vertex-Free Theorem, and Whitehead's Cut-Vertex Lemma -/

namespace FreeGroup

section CutSetAndHoareBounds

private def barEquiv (g : ℕ) : (Fin g × Bool) ≃ (Fin g × Bool) where
  toFun := SignedGen.bar
  invFun := SignedGen.bar
  left_inv := SignedGen.bar_bar
  right_inv := SignedGen.bar_bar

private def barFinset {g : ℕ} (D : Finset (Fin g × Bool)) : Finset (Fin g × Bool) :=
  D.map (barEquiv g).toEmbedding

private lemma mem_barFinset_iff {g : ℕ} {D : Finset (Fin g × Bool)} {z : Fin g × Bool} :
    z ∈ barFinset D ↔ SignedGen.bar z ∈ D := by
  simp only [barFinset, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ by rw [← hzw]; simpa [barEquiv] using hw,
    fun h ↦ ⟨SignedGen.bar z, h, SignedGen.bar_bar z⟩⟩

private lemma isWhiteheadCut_barFinset_iff {g : ℕ} (D : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    IsWhiteheadCut (barFinset D) a ↔ SignedGen.bar a ∈ D ∧ a ∉ D := by
  rw [isWhiteheadCut_iff, mem_barFinset_iff, mem_barFinset_iff, SignedGen.bar_bar]

private lemma mem_cyclicAdjPairs_ne_bar {α : Type*} {w : List (α × Bool)}
    (hw : IsCyclicallyReduced w) {p : (α × Bool) × (α × Bool)} (hp : p ∈ cyclicAdjPairs w) :
    p.1 ≠ SignedGen.bar p.2 := by
  cases w with
  | nil => simp at hp
  | cons a l =>
    rw [cyclicAdjPairs_cons] at hp
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
      min_self] at hk_lt
    simp only [List.getElem_zip] at hk_eq
    rw [← hk_eq]; dsimp only
    by_cases hlast : k + 1 < (a :: l).length
    · have hk_l : k < l.length := by simp at hlast; omega
      have hget : (l ++ [a])[k]'(by simp; omega) = (a :: l)[k + 1]'hlast := by
        rw [List.getElem_append_left hk_l]; rfl
      rw [hget]
      have hchain := List.isChain_iff_getElem.mp hw.1 k hlast
      intro hbar
      set p₁ := (a :: l)[k]
      set p₂ := (a :: l)[k + 1]'hlast
      rcases p₁ with ⟨i₁, b₁⟩; rcases p₂ with ⟨i₂, b₂⟩
      simp only [SignedGen.bar_mk, Prod.mk.injEq] at hbar
      rcases hbar with ⟨rfl, rfl⟩
      have hb := hchain rfl
      cases b₂ <;> simp at hb
    · have hk_eq_len : k = l.length := by simp at hlast; omega
      subst k
      have hfst : (a :: l)[l.length]'(by simp) =
          (a :: l).getLast (List.cons_ne_nil a l) := by
        simp [List.getLast_eq_getElem]
      have hsnd : (l ++ [a])[l.length]'(by simp) = a := by simp
      rw [hfst, hsnd]
      intro hbar
      exact ((isCyclicallyReduced_iff_head_getLast (a :: l)).mp hw).2 a
        ((a :: l).getLast (List.cons_ne_nil a l)) rfl (List.getLast?_eq_some_getLast _)
        (by rw [hbar, SignedGen.bar_bar])

private lemma countP_cyclicAdjPairs_fst {α : Type*} (w : List α) (p : α → Bool) :
    (cyclicAdjPairs w).countP (fun q ↦ p q.1) = w.countP p := by
  change (cyclicAdjPairs w).countP (p ∘ Prod.fst) = w.countP p
  cases w with
  | nil => simp
  | cons a l =>
    rw [cyclicAdjPairs_cons, ← List.countP_map,
      List.map_fst_zip (by simp : (a :: l).length ≤ (l ++ [a]).length)]

private lemma countP_cyclicAdjPairs_snd {α : Type*} (w : List α) (p : α → Bool) :
    (cyclicAdjPairs w).countP (fun q ↦ p q.2) = w.countP p := by
  change (cyclicAdjPairs w).countP (p ∘ Prod.snd) = w.countP p
  cases w with
  | nil => simp
  | cons a l =>
    rw [cyclicAdjPairs_cons, ← List.countP_map,
      List.map_snd_zip (by simp : (l ++ [a]).length ≤ (a :: l).length), List.countP_append,
      List.countP_cons, List.countP_nil, List.countP_cons]; omega

private lemma countP_genOccCount_eq_add {g : ℕ} (w : List (Fin g × Bool)) (v₀ : Fin g × Bool) :
    w.countP (fun s ↦ decide (s = v₀)) + w.countP (fun s ↦ decide (s = SignedGen.bar v₀)) =
      genOccCount w v₀.1 := by
  induction w with
  | nil => simp
  | cons s rest ih =>
    rw [List.countP_cons, List.countP_cons, genOccCount_cons]
    rcases s with ⟨i, sb⟩; rcases v₀ with ⟨vi, vb⟩
    by_cases hi : i = vi
    · subst hi; cases sb <;> cases vb <;> simp at * <;> omega
    · simp [hi]; omega

private lemma countP_le_and_eq_of_forall {α : Type*} (L : List α) (f g₁ g₂ : α → Bool)
    (hle : ∀ x ∈ L, (f x).toNat ≤ (g₁ x).toNat + (g₂ x).toNat) :
    L.countP f ≤ L.countP g₁ + L.countP g₂ ∧
      (L.countP f = L.countP g₁ + L.countP g₂ →
        ∀ x ∈ L, (f x).toNat = (g₁ x).toNat + (g₂ x).toNat) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ih_le, ih_eq⟩ := ih fun z hz ↦ hle z (List.mem_cons_of_mem x hz)
    have hx := hle x List.mem_cons_self
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    refine ⟨?_, fun heq z hz ↦ ?_⟩
    · cases hfx : f x <;> cases hg1 : g₁ x <;> cases hg2 : g₂ x <;>
        simp [hfx, hg1, hg2] at hx ⊢ <;> omega
    · have hxs : xs.countP f = xs.countP g₁ + xs.countP g₂ ∧
          (f x).toNat = (g₁ x).toNat + (g₂ x).toNat := by
        cases hfx : f x <;> cases hg1 : g₁ x <;> cases hg2 : g₂ x <;>
          simp [hfx, hg1, hg2] at hx heq ⊢ <;> omega
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxs.2
      · exact ih_eq hxs.1 z hz'

private lemma turnCutCap_barFinset_le_genOccCount {g : ℕ} {w : List (Fin g × Bool)}
    (hw : IsCyclicallyReduced w) {v₀ : Fin g × Bool} {D : Finset (Fin g × Bool)}
    (hv₀ : v₀ ∉ D)
    (hno_edge : ∀ x ∈ D, ∀ z ∈ (insert v₀ D)ᶜ, ¬ (wordWhiteheadGraph w).Adj x z) :
    turnCutCap w (barFinset D) ≤ genOccCount w v₀.1 ∧
      (turnCutCap w (barFinset D) = genOccCount w v₀.1 →
        ∀ p ∈ cyclicAdjPairs w,
          (p.1 = v₀ → SignedGen.bar p.2 ∈ D) ∧
          (p.2 = SignedGen.bar v₀ → p.1 ∈ D)) := by
  let crossD : (Fin g × Bool) × (Fin g × Bool) → Bool :=
    fun p ↦ xor (decide (p.1 ∈ D)) (decide (SignedGen.bar p.2 ∈ D))
  let isFst : (Fin g × Bool) × (Fin g × Bool) → Bool := fun p ↦ decide (p.1 = v₀)
  let isSnd : (Fin g × Bool) × (Fin g × Bool) → Bool := fun p ↦ decide (p.2 = SignedGen.bar v₀)
  have hcap : turnCutCap w (barFinset D) = (cyclicAdjPairs w).countP crossD := by
    rw [turnCutCap_def, cyclicTurns_eq_map_cyclicAdjPairs, List.countP_map]
    congr 1; ext ⟨x, q⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, turnCrosses_mk, mem_barFinset_iff,
      SignedGen.bar_bar, crossD]
  have hocc : genOccCount w v₀.1 =
      (cyclicAdjPairs w).countP isFst + (cyclicAdjPairs w).countP isSnd := by
    rw [countP_cyclicAdjPairs_fst w (fun s ↦ decide (s = v₀)),
      countP_cyclicAdjPairs_snd w (fun s ↦ decide (s = SignedGen.bar v₀)),
      countP_genOccCount_eq_add]
  have hpt : ∀ p ∈ cyclicAdjPairs w, (crossD p).toNat ≤ (isFst p).toNat + (isSnd p).toNat := by
    rintro ⟨x, q⟩ hp
    have hne_bar : x ≠ SignedGen.bar q := mem_cyclicAdjPairs_ne_bar hw hp
    have hadj : (wordWhiteheadGraph w).Adj x (SignedGen.bar q) := by
      rw [wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw]
      exact ⟨hne_bar, Or.inl (by simpa using hp)⟩
    dsimp only [crossD, isFst, isSnd]
    by_cases hx : x ∈ D <;> by_cases hq : SignedGen.bar q ∈ D
    · simp [hx, hq]
    · have hq_in : SignedGen.bar q ∈ insert v₀ D := by
        by_contra hnot
        exact hno_edge x hx (SignedGen.bar q) (Finset.mem_compl.mpr hnot) hadj
      rcases Finset.mem_insert.mp hq_in with hqv | hqD
      · have hq_eq : q = SignedGen.bar v₀ := by
          simpa using congrArg SignedGen.bar hqv
        simp [hx, hq_eq, hv₀]
      · exact (hq hqD).elim
    · have hx_in : x ∈ insert v₀ D := by
        by_contra hnot
        exact hno_edge (SignedGen.bar q) hq x (Finset.mem_compl.mpr hnot) hadj.symm
      rcases Finset.mem_insert.mp hx_in with hxv | hxD
      · simp [hq, hxv, hv₀]
      · exact (hx hxD).elim
    · simp [hx, hq]
  obtain ⟨hle, heq⟩ := countP_le_and_eq_of_forall (cyclicAdjPairs w) crossD isFst isSnd hpt
  rw [hcap, hocc]
  refine ⟨hle, fun hsum p hp ↦ ?_⟩
  have hp_eq := heq hsum p hp
  dsimp only [crossD, isFst, isSnd] at hp_eq
  refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
  · rw [hp1, decide_eq_true rfl, Bool.toNat_true, decide_eq_false_iff_not.mpr hv₀] at hp_eq
    by_contra hnot
    rw [decide_eq_false_iff_not.mpr hnot] at hp_eq
    cases h2 : decide (p.2 = SignedGen.bar v₀) <;> simp [h2] at hp_eq
  · rw [hp2, SignedGen.bar_bar, decide_eq_true rfl, Bool.toNat_true,
      decide_eq_false_iff_not.mpr hv₀] at hp_eq
    by_contra hnot
    rw [decide_eq_false_iff_not.mpr hnot] at hp_eq
    cases h1 : decide (p.1 = v₀) <;> simp [h1] at hp_eq

private lemma exists_cutPartition_of_isDisconnectingVertex {g : ℕ}
    {w : List (Fin g × Bool)} {v₀ : Fin g × Bool}
    (hdisc : (wordWhiteheadGraph w).IsDisconnectingVertex v₀) :
    ∃ D : Finset (Fin g × Bool),
      v₀ ∉ D ∧ SignedGen.bar v₀ ∈ D ∧ 1 ≤ D.card ∧ D.card + 2 ≤ 2 * g ∧
        ∀ x ∈ D, ∀ z ∈ (insert v₀ D)ᶜ, ¬ (wordWhiteheadGraph w).Adj x z := by
  classical
  rw [SimpleGraph.isDisconnectingVertex_iff, SimpleGraph.Preconnected] at hdisc
  push Not at hdisc
  obtain ⟨u, y, hnot_reach⟩ := hdisc
  let G' := (wordWhiteheadGraph w).induce {x | x ≠ v₀}
  let D₀ : Finset (Fin g × Bool) :=
    Finset.univ.filter fun z ↦ ∃ hz : z ≠ v₀, G'.Reachable u ⟨z, hz⟩
  have hu_mem : u.val ∈ D₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, SimpleGraph.Reachable.refl u⟩
  have hv₀_not : v₀ ∉ D₀ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  have hy_not : y.val ∉ insert v₀ D₀ := by
    rw [Finset.mem_insert, not_or]
    refine ⟨y.property, fun h ↦ ?_⟩
    obtain ⟨_, hyz, hr⟩ := Finset.mem_filter.mp h
    exact hnot_reach hr
  have hno₀ : ∀ x ∈ D₀, ∀ z ∈ (insert v₀ D₀)ᶜ, ¬ (wordWhiteheadGraph w).Adj x z := by
    intro x hx z hz hadj
    obtain ⟨_, hxv, hrx⟩ := Finset.mem_filter.mp hx
    have hz_not : z ∉ insert v₀ D₀ := Finset.mem_compl.mp hz
    have hzv : z ≠ v₀ := fun h ↦ hz_not (h ▸ Finset.mem_insert_self v₀ D₀)
    have hadj' : G'.Adj ⟨x, hxv⟩ ⟨z, hzv⟩ := hadj
    exact hz_not (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hrx.trans hadj'.reachable⟩))
  have hcard_univ : Fintype.card (Fin g × Bool) = 2 * g := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hD₀_card_pos : 1 ≤ D₀.card := Finset.card_pos.mpr ⟨u.val, hu_mem⟩
  have hD₀_card_le : D₀.card + 2 ≤ 2 * g := by
    have hsub : ({v₀, y.val} : Finset (Fin g × Bool)) ⊆ D₀ᶜ := by
      intro z hz; rw [Finset.mem_compl]
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact hv₀_not
      · rw [Finset.mem_singleton.mp hzy]; exact fun h ↦ hy_not (Finset.mem_insert_of_mem h)
    have hp := Finset.card_pair y.property.symm
    have hle := Finset.card_le_card hsub
    have hc := Finset.card_compl D₀
    rw [hcard_univ] at hc
    omega
  by_cases hbar : SignedGen.bar v₀ ∈ D₀
  · exact ⟨D₀, hv₀_not, hbar, hD₀_card_pos, hD₀_card_le, hno₀⟩
  · let D₁ := (insert v₀ D₀)ᶜ
    have hv₀_not₁ : v₀ ∉ D₁ := by simp [D₁]
    have hbar₁ : SignedGen.bar v₀ ∈ D₁ := by
      simp [D₁, SignedGen.bar_ne_self v₀, hbar]
    have hD₁_card : D₁.card + D₀.card + 1 = 2 * g := by
      have hc := Finset.card_compl (insert v₀ D₀)
      rw [Finset.card_insert_of_notMem hv₀_not, hcard_univ] at hc
      dsimp only [D₁]; omega
    have hins_D₁ : (insert v₀ D₁)ᶜ = D₀ := by
      ext z; simp [D₁, hv₀_not]
    refine ⟨D₁, hv₀_not₁, hbar₁, by omega, by omega, fun x hx z hz hadj ↦ ?_⟩
    rw [hins_D₁] at hz
    exact hno₀ z hz x hx hadj.symm

private lemma mem_of_mem_of_forall_cyclicAdjPairs {α : Type*} {P : α → Prop} {w : List α}
    (hstep : ∀ p ∈ cyclicAdjPairs w, P p.1 → P p.2) {s : α} (hs : s ∈ w) (hPs : P s) :
    ∀ t ∈ w, P t := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs
  have hrot : (s :: (l₂ ++ l₁)) ~r (l₁ ++ s :: l₂) := by
    simpa [List.append_assoc] using (List.isRotated_append (l := l₁) (l' := s :: l₂)).symm
  have hstep' : ∀ p ∈ cyclicAdjPairs (s :: (l₂ ++ l₁)), P p.1 → P p.2 := fun p hp ↦
    hstep p (mem_cyclicAdjPairs_of_isRotated hrot hp)
  let L := s :: (l₂ ++ l₁)
  have hidx : ∀ k (hk : k < L.length), P (L[k]) := by
    intro k
    induction k with
    | zero => intro _; exact hPs
    | succ k ih =>
      intro hk
      have hk_prev : k < L.length := by omega
      have hk_tail : k < (l₂ ++ l₁).length := by
        have hk' : k + 1 < (s :: (l₂ ++ l₁)).length := hk
        simp only [List.length_cons] at hk'
        omega
      have hpair : (L[k], L[k + 1]) ∈ cyclicAdjPairs L := by
        dsimp only [L]
        rw [cyclicAdjPairs_cons]
        have hk_zip : k < ((s :: (l₂ ++ l₁)).zip ((l₂ ++ l₁) ++ [s])).length := by
          simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
            min_self]
          dsimp only [L] at hk_prev
          simp only [List.length_cons, List.length_append] at hk_prev
          omega
        refine List.mem_iff_getElem.mpr ⟨k, hk_zip, ?_⟩
        simp only [List.getElem_zip, Prod.mk.injEq]
        exact ⟨trivial, List.getElem_append_left hk_tail⟩
      exact hstep' _ hpair (ih hk_prev)
  have hall : ∀ t ∈ L, P t := fun t ht ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    exact hidx k hk
  intro t ht
  rcases List.mem_append.mp ht with ht₁ | ht₂
  · exact hall t (List.mem_cons_of_mem s (List.mem_append_right _ ht₁))
  · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
    · exact hPs
    · exact hall t (List.mem_cons_of_mem s (List.mem_append_left _ ht₂'))

/-- If a cyclically reduced word `w` over `Fin g × Bool` involves every generator `i : Fin g` and
cannot be strictly shortened in cyclic length by any Whitehead cut automorphism, then its cyclic
Whitehead graph `FreeGroup.wordWhiteheadGraph w` has no disconnecting vertex. -/
theorem not_hasDisconnectingVertex_wordWhiteheadGraph_of_locallyMinimal {g : ℕ}
    {w : List (Fin g × Bool)} (hw : IsCyclicallyReduced w)
    (hex_gen : ∀ i : Fin g, ∃ s : Bool, (i, s) ∈ w)
    (hmin : ∀ (A : Finset (Fin g × Bool)) (a : Fin g × Bool),
      IsWhiteheadCut A a → w.length ≤ (whiteheadAut A a (mk w)).cyclicNorm) :
    ¬ (wordWhiteheadGraph w).HasDisconnectingVertex := by
  rintro ⟨v₀, hdisc⟩
  obtain ⟨D, hv₀_not, hbar_in, _, hD_le, hno_edge⟩ :=
    exists_cutPartition_of_isDisconnectingVertex hdisc
  obtain ⟨hcap_le, hcap_eq⟩ := turnCutCap_barFinset_le_genOccCount hw hv₀_not hno_edge
  have hcut_D : IsWhiteheadCut (barFinset D) v₀ :=
    (isWhiteheadCut_barFinset_iff D v₀).mpr ⟨hbar_in, hv₀_not⟩
  have hHoare_D := cyclicNorm_whiteheadAut_mk_eq hcut_D hw
  have hmin_D := hmin (barFinset D) v₀ hcut_D
  have hcap_exact : turnCutCap w (barFinset D) = genOccCount w v₀.1 := by omega
  have hforced := hcap_eq hcap_exact
  let D' := (insert v₀ D)ᶜ
  have hv₀_not' : v₀ ∉ D' := by simp [D']
  have hcard_univ : Fintype.card (Fin g × Bool) = 2 * g := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hD'_nonempty : D'.Nonempty := by
    rw [← Finset.card_pos]
    have hc := Finset.card_compl (insert v₀ D)
    rw [Finset.card_insert_of_notMem hv₀_not, hcard_univ] at hc
    dsimp only [D']; omega
  have hcross_D' : ∀ p ∈ cyclicAdjPairs w, p.1 ∈ D' ↔ SignedGen.bar p.2 ∈ D' := by
    rintro ⟨x, q⟩ hp
    have hne_bar : x ≠ SignedGen.bar q := mem_cyclicAdjPairs_ne_bar hw hp
    have hadj : (wordWhiteheadGraph w).Adj x (SignedGen.bar q) := by
      rw [wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw]
      exact ⟨hne_bar, Or.inl (by simpa using hp)⟩
    have hfq := hforced (x, q) hp
    dsimp only at hfq ⊢
    constructor
    · intro hxD'
      by_contra hq_notD'
      have hq_ins : SignedGen.bar q ∈ insert v₀ D := by
        by_contra hnot; exact hq_notD' (Finset.mem_compl.mpr hnot)
      rcases Finset.mem_insert.mp hq_ins with hqv | hqD
      · have hq_bar : q = SignedGen.bar v₀ := by simpa using congrArg SignedGen.bar hqv
        exact (Finset.mem_compl.mp hxD') (Finset.mem_insert_of_mem (hfq.2 hq_bar))
      · exact hno_edge (SignedGen.bar q) hqD x hxD' hadj.symm
    · intro hqD'
      by_contra hxD'
      have hx_ins : x ∈ insert v₀ D := by
        by_contra hnot; exact hxD' (Finset.mem_compl.mpr hnot)
      rcases Finset.mem_insert.mp hx_ins with hxv | hxD
      · exact (Finset.mem_compl.mp hqD') (Finset.mem_insert_of_mem (hfq.1 hxv))
      · exact hno_edge x hxD (SignedGen.bar q) hqD' hadj
  have hcap_D' : turnCutCap w (barFinset D') = 0 := by
    rw [turnCutCap_def, cyclicTurns_eq_map_cyclicAdjPairs, List.countP_map, List.countP_eq_zero]
    rintro ⟨x, q⟩ hp
    simp only [Function.comp_apply, Prod.map_apply, id_eq, turnCrosses_mk, mem_barFinset_iff,
      SignedGen.bar_bar, bne_iff_ne, ne_eq, decide_eq_decide]
    exact fun hnot ↦ hnot (hcross_D' (x, q) hp)
  have hex_bar_in_D : ∃ z₀ ∈ D', SignedGen.bar z₀ ∈ D := by
    by_contra! hclosed
    have hD'_bar_iff : ∀ z : Fin g × Bool, z ∈ D' ↔ SignedGen.bar z ∈ D' := by
      suffices hfwd : ∀ z ∈ D', SignedGen.bar z ∈ D' from
        fun z ↦ ⟨hfwd z, fun h ↦ by simpa using hfwd _ h⟩
      intro z hz
      rw [Finset.mem_compl, Finset.mem_insert, not_or]
      refine ⟨fun h ↦ ?_, hclosed z hz⟩
      have hz_eq : z = SignedGen.bar v₀ := by simpa using congrArg SignedGen.bar h
      exact (Finset.mem_compl.mp hz) (Finset.mem_insert_of_mem (hz_eq ▸ hbar_in))
    have hstep_D' : ∀ p ∈ cyclicAdjPairs w, p.1 ∈ D' → p.2 ∈ D' := fun p hp hxD' ↦
      (hD'_bar_iff p.2).mpr ((hcross_D' p hp).mp hxD')
    obtain ⟨z₀, hz₀⟩ := hD'_nonempty
    obtain ⟨sz, hsz_w⟩ := hex_gen z₀.1
    have hsz_in_D' : (z₀.1, sz) ∈ D' := by
      rcases (SignedGen.fst_eq_iff_eq_or_eq_bar (z₀.1, sz) z₀).mp rfl with h | h
      · exact h ▸ hz₀
      · rw [h]; exact (hD'_bar_iff z₀).mp hz₀
    have hall_D' : ∀ t ∈ w, t ∈ D' :=
      mem_of_mem_of_forall_cyclicAdjPairs hstep_D' hsz_w hsz_in_D'
    obtain ⟨sv, hsv_w⟩ := hex_gen v₀.1
    have hsv_D' := hall_D' (v₀.1, sv) hsv_w
    rcases (SignedGen.fst_eq_iff_eq_or_eq_bar (v₀.1, sv) v₀).mp rfl with h | h
    · exact hv₀_not' (h ▸ hsv_D')
    · rw [h] at hsv_D'
      exact (Finset.mem_compl.mp hsv_D') (Finset.mem_insert_of_mem hbar_in)
  obtain ⟨z₀, hz₀, hbar_z₀_in_D⟩ := hex_bar_in_D
  have hcut_D' : IsWhiteheadCut (barFinset D') (SignedGen.bar z₀) :=
    (isWhiteheadCut_barFinset_iff D' (SignedGen.bar z₀)).mpr
      ⟨by simpa using hz₀, fun h ↦ (Finset.mem_compl.mp h) (Finset.mem_insert_of_mem hbar_z₀_in_D)⟩
  have hHoare_D' := cyclicNorm_whiteheadAut_mk_eq hcut_D' hw
  have hmin_D' := hmin (barFinset D') (SignedGen.bar z₀) hcut_D'
  have hocc_pos : 1 ≤ genOccCount w z₀.1 := by
    obtain ⟨sz, hsz_w⟩ := hex_gen z₀.1
    rw [genOccCount_def]
    exact List.countP_pos_iff.mpr ⟨(z₀.1, sz), hsz_w, by simp⟩
  rw [hcap_D', SignedGen.bar_fst] at hHoare_D'
  omega

end CutSetAndHoareBounds

end FreeGroup

namespace FreeGroupBasis

private def iso_whiteheadGraph_reindex {G : Type*} [Group G] {ι κ : Type*}
    (b : FreeGroupBasis ι G) (e : ι ≃ κ) (w : G) :
    b.whiteheadGraph w ≃g (b.reindex e).whiteheadGraph w where
  toEquiv := e.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    intro x y
    rw [b.whiteheadGraph_reindex e w, SimpleGraph.map_adj]
    exact ⟨fun ⟨a, b₁, hab, ha, hb⟩ ↦ by
      rw [← (e.prodCongr (Equiv.refl Bool)).injective ha,
        ← (e.prodCongr (Equiv.refl Bool)).injective hb]; exact hab,
      fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩

/-- **Bestvina--Bridson--Wade cut-vertex-free theorem (automorphism form)**: if `ι` is finite,
`w : G` is not a simple element, and `b.wordLength w ≤ b.wordLength (φ w)` for every automorphism
`φ : MulAut G`, then `b.whiteheadGraph w` has no disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut {G : Type*} [Group G]
    {ι : Type*} [Finite ι] (b : FreeGroupBasis ι G)
    {w : G} (hw_ns : ¬ Group.IsSimpleElement w)
    (hmin : ∀ φ : MulAut G, b.wordLength w ≤ b.wordLength (φ w)) :
    ¬ (b.whiteheadGraph w).HasDisconnectingVertex := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hw_min : b.MinimizesLength w := b.minimizesLength_iff_forall_mulAut.mpr hmin
  have hw_cyc : b.IsCyclicallyReduced w :=
    FreeGroupBasis.IsCyclicallyReduced.of_minimizesLength hw_min
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b' : FreeGroupBasis (Fin (Fintype.card ι)) G := b.reindex e
  rw [← (iso_whiteheadGraph_reindex b e w).hasDisconnectingVertex_iff]
  have hw'_toWord_cyc : FreeGroup.IsCyclicallyReduced (b'.repr w).toWord := by
    rw [b.isCyclicallyReduced_iff_toWord] at hw_cyc
    have hmap : (b'.repr w).toWord = (b.repr w).toWord.map (Prod.map e id) := by
      change (FreeGroup.map e (b.repr w)).toWord = _
      conv_lhs => rw [← FreeGroup.mk_toWord (x := b.repr w), FreeGroup.map.mk, FreeGroup.toWord_mk]
      have hred : FreeGroup.IsReduced ((b.repr w).toWord.map (Prod.map e id)) := by
        rw [FreeGroup.IsReduced, List.isChain_map]
        exact FreeGroup.isReduced_toWord.imp fun a c hac h1 ↦ hac (e.injective h1)
      exact hred.reduce_eq
    rw [hmap]
    exact FreeGroup.isCyclicallyReduced_map_prod hw_cyc
  rw [b'.whiteheadGraph_eq_wordWhiteheadGraph]
  have hmk_ns : ¬ Group.IsSimpleElement (FreeGroup.mk (b'.repr w).toWord) := by
    rw [FreeGroup.mk_toWord]
    exact fun h ↦ hw_ns ((MulEquiv.isSimpleElement_map_iff b'.repr).mp h)
  have hex_gen : ∀ i : Fin (Fintype.card ι), ∃ s : Bool, (i, s) ∈ (b'.repr w).toWord := by
    intro i
    obtain ⟨s, hs⟩ := (FreeGroupBasis.ofFreeGroup (Fin (Fintype.card ι)))
      |>.exists_mem_reduceCyclically_of_not_isSimpleElement hmk_ns i
    refine ⟨s, ?_⟩
    change (i, s) ∈ FreeGroup.reduceCyclically (FreeGroup.mk (b'.repr w).toWord).toWord at hs
    rwa [FreeGroup.toWord_mk, hw'_toWord_cyc.1.reduce_eq,
      FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced hw'_toWord_cyc] at hs
  refine FreeGroup.not_hasDisconnectingVertex_wordWhiteheadGraph_of_locallyMinimal
    hw'_toWord_cyc hex_gen fun A a hcut ↦ ?_
  obtain ⟨z, hz⟩ := FreeGroup.exists_conj_norm_eq_cyclicNorm
    (FreeGroup.whiteheadAut A a (b'.repr w))
  let ψ : MulAut G :=
    (b'.repr.trans ((FreeGroup.whiteheadAut A a).trans (MulAut.conj z))).trans b'.repr.symm
  have hlen_le : b'.wordLength w ≤ b'.wordLength (ψ w) := by
    dsimp only [b']
    rw [FreeGroupBasis.wordLength_reindex, FreeGroupBasis.wordLength_reindex]
    exact hmin ψ
  have hψ_norm : b'.wordLength (ψ w) = (FreeGroup.whiteheadAut A a (b'.repr w)).cyclicNorm := by
    rw [b'.wordLength_eq_norm]
    have hψ_repr : b'.repr (ψ w) = z * FreeGroup.whiteheadAut A a (b'.repr w) * z⁻¹ := by
      simp [ψ]
    rw [hψ_repr, hz]
  have hw'_len : (b'.repr w).toWord.length = b'.wordLength w := by
    rw [b'.wordLength_eq_norm]; rfl
  rw [FreeGroup.mk_toWord, hw'_len, ← hψ_norm]
  exact hlen_le

/-- **Bestvina--Bridson--Wade cut-vertex-free theorem (`MinimizesLength` form)**: if `ι` is finite,
`w : G` is not a simple element, and `b.MinimizesLength w`, then `b.whiteheadGraph w` has no
disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength {G : Type*} [Group G]
    {ι : Type*} [Finite ι] (b : FreeGroupBasis ι G)
    {w : G} (hw_ns : ¬ Group.IsSimpleElement w) (hmin : b.MinimizesLength w) :
    ¬ (b.whiteheadGraph w).HasDisconnectingVertex :=
  b.not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut hw_ns
    (b.minimizesLength_iff_forall_mulAut.mp hmin)

end FreeGroupBasis

/-! ### 4. Omitted-Generator Cut-Vertex Criterion -/

namespace FreeGroup

section WhiteheadCutVertexLemma

private lemma hasDisconnectingVertex_of_isolated {V : Type*} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) {G : SimpleGraph V} {u₁ : V} (hiso : ∀ z : V, ¬ G.Adj u₁ z) :
    G.HasDisconnectingVertex := by
  classical
  have hex_v : ∃ v : V, v ≠ u₁ := by
    by_contra! hall
    have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by rw [hall a, hall b]
    omega
  obtain ⟨v, hvu₁⟩ := hex_v
  have hex_u₂ : ∃ u₂ : V, u₂ ∉ ({u₁, v} : Finset V) := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ {u₁, v} := fun x _ ↦ hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    have hpair := Finset.card_le_two (a := u₁) (b := v)
    omega
  obtain ⟨u₂, hu₂⟩ := hex_u₂
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₂
  refine ⟨v, fun hpre ↦ ?_⟩
  obtain ⟨q⟩ := hpre ⟨u₁, hvu₁.symm⟩ ⟨u₂, hu₂.2⟩
  cases q with
  | nil => exact hu₂.1 rfl
  | @cons _ y _ hadj _ => exact hiso y.val hadj

private lemma hasDisconnectingVertex_wordWhiteheadGraph_of_omitted_gen {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {w : List (ι × Bool)} (hw : IsCyclicallyReduced w) {i₀ : ι}
    (hnot_mem : ∀ s : Bool, (i₀, s) ∉ w) :
    (wordWhiteheadGraph w).HasDisconnectingVertex := by
  have hcard' : 3 ≤ Fintype.card (ι × Bool) := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  refine hasDisconnectingVertex_of_isolated hcard' (u₁ := (i₀, true)) fun z hadj ↦ ?_
  rw [wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw] at hadj
  cases w with
  | nil => simp at hadj
  | cons a l =>
    rw [cyclicAdjPairs_cons] at hadj
    rcases hadj.2 with h1 | h2
    · exact hnot_mem true (List.of_mem_zip h1).1
    · have hm := (List.of_mem_zip h2).2
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm' | hm'
      · exact hnot_mem false (List.mem_cons_of_mem a hm')
      · exact hnot_mem false (hm' ▸ List.mem_cons_self)

end WhiteheadCutVertexLemma

end FreeGroup

namespace FreeGroupBasis

/-- **Omitted-generator cut-vertex criterion (cyclic reduction form)**: if `ι` is finite with
`2 ≤ Fintype.card ι` and the cyclic reduction of `w : G` relative to `b : FreeGroupBasis ι G`
omits a generator index `i₀ : ι` (with both signs), then `b.whiteheadGraph w` has a disconnecting
vertex. -/
theorem hasDisconnectingVertex_whiteheadGraph_of_not_mem_reduceCyclically
    {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : FreeGroupBasis ι G) (hcard : 2 ≤ Fintype.card ι) {w : G} {i₀ : ι}
    (homit : ∀ s : Bool, (i₀, s) ∉ FreeGroup.reduceCyclically (b.repr w).toWord) :
    (b.whiteheadGraph w).HasDisconnectingVertex := by
  rw [b.whiteheadGraph_eq_wordWhiteheadGraph, ← FreeGroup.wordWhiteheadGraph_reduceCyclically]
  exact FreeGroup.hasDisconnectingVertex_wordWhiteheadGraph_of_omitted_gen hcard
    (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord) homit

/-- **Omitted-generator cut-vertex criterion (reduced word form)**: if `ι` is finite with
`2 ≤ Fintype.card ι` and the reduced word of `w : G` relative to `b : FreeGroupBasis ι G` omits a
generator index `i₀ : ι` (with both signs), then `b.whiteheadGraph w` has a disconnecting vertex. -/
theorem hasDisconnectingVertex_whiteheadGraph_of_not_mem_toWord
    {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : FreeGroupBasis ι G) (hcard : 2 ≤ Fintype.card ι) {w : G} {i₀ : ι}
    (homit : ∀ s : Bool, (i₀, s) ∉ (b.repr w).toWord) :
    (b.whiteheadGraph w).HasDisconnectingVertex :=
  b.hasDisconnectingVertex_whiteheadGraph_of_not_mem_reduceCyclically hcard fun s hs ↦
    homit s (List.IsInfix.mem
      (hl := ⟨FreeGroup.reduceCyclically.conjugator _,
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator _),
        FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _⟩) hs)

end FreeGroupBasis

/-! ### 6. Concrete Rank-2 Witnesses -/

namespace FreeGroup

section RankTwoWitnesses

/-- In rank $2$, the cyclic Whitehead graph of the primitive element $x_0 x_1$ has a disconnecting
vertex (for example $(0, \mathrm{true})$). -/
theorem hasDisconnectingVertex_whiteheadGraph_mul_fin_two :
    ((FreeGroupBasis.ofFreeGroup (Fin 2)).whiteheadGraph
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))).HasDisconnectingVertex := by
  have hw_mul : ((FreeGroupBasis.ofFreeGroup (Fin 2)).repr
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))).toWord =
      [(0, true), (1, true)] := by
    change (FreeGroup.mk [(0, true), (1, true)]).toWord = _
    rw [FreeGroup.toWord_mk]; decide
  have hw_cyc : IsCyclicallyReduced ([(0, true), (1, true)] : List (Fin 2 × Bool)) :=
    (isCyclicallyReduced_iff_head_getLast _).mpr
      ⟨(isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, IsReduced.singleton⟩, by decide⟩
  refine ⟨(0, true), fun hpre ↦ ?_⟩
  obtain ⟨q⟩ := hpre ⟨((1 : Fin 2), false), by decide⟩ ⟨((0 : Fin 2), false), by decide⟩
  cases q with
  | @cons _ y _ hadj _ =>
    change ((FreeGroupBasis.ofFreeGroup (Fin 2)).whiteheadGraph
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))).Adj ((1 : Fin 2), false) y.val at hadj
    rw [FreeGroupBasis.whiteheadGraph_eq_wordWhiteheadGraph, hw_mul,
      wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw_cyc] at hadj
    rcases y with ⟨⟨zi, zb⟩, hz⟩
    dsimp only at hadj hz
    fin_cases zi <;> fin_cases zb <;>
      first | exact (hz rfl).elim | simp at hadj

/-- In rank $2$, the cyclic Whitehead graph of $[x_0, x_1] = x_0 x_1 x_0^{-1} x_1^{-1}$ is a
$4$-cycle and has no disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_commutator_fin_two :
    ¬ ((FreeGroupBasis.ofFreeGroup (Fin 2)).whiteheadGraph
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹)).HasDisconnectingVertex := by
  have hw_comm : ((FreeGroupBasis.ofFreeGroup (Fin 2)).repr
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
        (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹)).toWord =
      [(0, true), (1, true), (0, false), (1, false)] := by
    change (FreeGroup.mk [(0, true), (1, true), (0, false), (1, false)]).toWord = _
    rw [FreeGroup.toWord_mk]; decide
  have hw_cyc : IsCyclicallyReduced
      ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)) :=
    (isCyclicallyReduced_iff_head_getLast _).mpr
      ⟨(isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
        (isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
          (isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, IsReduced.singleton⟩⟩⟩, by decide⟩
  let G := (FreeGroupBasis.ofFreeGroup (Fin 2)).whiteheadGraph
    (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
      (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2))⁻¹)
  have hadj : ∀ u v : Fin 2 × Bool,
      ((u = (0, true) ∧ v = (1, false)) ∨ (u = (1, false) ∧ v = (0, false)) ∨
       (u = (0, false) ∧ v = (1, true)) ∨ (u = (1, true) ∧ v = (0, true))) → G.Adj u v := by
    intro u v h
    dsimp only [G]
    rw [FreeGroupBasis.whiteheadGraph_eq_wordWhiteheadGraph, hw_comm,
      wordWhiteheadGraph_adj_iff_of_isCyclicallyReduced hw_cyc]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [cyclicAdjPairs_cons, SignedGen.bar_mk]; decide)
  have h01 : G.Adj (0, true) (1, false) := hadj _ _ (Or.inl ⟨rfl, rfl⟩)
  have h10 : G.Adj (1, false) (0, false) := hadj _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h00 : G.Adj (0, false) (1, true) := hadj _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h11 : G.Adj (1, true) (0, true) := hadj _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  rintro ⟨⟨vi, vb⟩, hdisc⟩
  apply hdisc
  have hreach : ∀ (u₀ : {z : Fin 2 × Bool | z ≠ (vi, vb)})
      (h : ∀ z : {z : Fin 2 × Bool | z ≠ (vi, vb)},
        (G.induce {z | z ≠ (vi, vb)}).Reachable z u₀),
      ∀ x y : {z : Fin 2 × Bool | z ≠ (vi, vb)},
        (G.induce {z | z ≠ (vi, vb)}).Reachable x y :=
    fun u₀ h x y ↦ (h x).trans (h y).symm
  fin_cases vi <;> fin_cases vb
  · refine hreach ⟨((0 : Fin 2), false), by decide⟩ fun ⟨⟨zi, zb⟩, hz⟩ ↦ ?_
    fin_cases zi <;> fin_cases zb <;>
      first | exact (hz rfl).elim | exact SimpleGraph.Reachable.refl _ |
        exact SimpleGraph.Adj.reachable h10 | exact SimpleGraph.Adj.reachable h00.symm
  · refine hreach ⟨((0 : Fin 2), true), by decide⟩ fun ⟨⟨zi, zb⟩, hz⟩ ↦ ?_
    fin_cases zi <;> fin_cases zb <;>
      first | exact (hz rfl).elim | exact SimpleGraph.Reachable.refl _ |
        exact SimpleGraph.Adj.reachable h01.symm | exact SimpleGraph.Adj.reachable h11
  · refine hreach ⟨((1 : Fin 2), false), by decide⟩ fun ⟨⟨zi, zb⟩, hz⟩ ↦ ?_
    fin_cases zi <;> fin_cases zb <;>
      first | exact (hz rfl).elim | exact SimpleGraph.Reachable.refl _ |
        exact SimpleGraph.Adj.reachable h10.symm | exact SimpleGraph.Adj.reachable h01
  · refine hreach ⟨((1 : Fin 2), true), by decide⟩ fun ⟨⟨zi, zb⟩, hz⟩ ↦ ?_
    fin_cases zi <;> fin_cases zb <;>
      first | exact (hz rfl).elim | exact SimpleGraph.Reachable.refl _ |
        exact SimpleGraph.Adj.reachable h00 | exact SimpleGraph.Adj.reachable h11.symm

end RankTwoWitnesses

end FreeGroup
