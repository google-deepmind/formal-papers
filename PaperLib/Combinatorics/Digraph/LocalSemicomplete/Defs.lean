module

public import PaperLib.Combinatorics.Digraph.Chordal
public import PaperLib.Combinatorics.Digraph.LocallySemicomplete

/-!
# Locally Semicomplete Digraphs: API, Violating Triples, and Vertex Types

This module provides the full neighborhood-subdigraph, loopless-clause, decidability, boundary,
converse, embedding, induced-subdigraph, and isomorphism API for `Digraph.IsLocallySemicomplete`
(imported from `PaperLib.Combinatorics.Digraph.LocallySemicomplete`), together with violating
triples, canonical violating triples, and Type 1 / Type 2 vertices for the Huang–Ye chordality
theory:

1. **Locally semicomplete digraph API (`Digraph.IsLocallySemicomplete`)**:
   - `Digraph.isLocallySemicomplete_iff_induce_neighbors`,
     `Digraph.IsLocallySemicomplete.isLoopless`,
     `Digraph.isLocallySemicomplete_iff_of_isLoopless`, `Digraph.isLocallySemicomplete_iff`,
     `Digraph.isLoopless_and_isLocallySemicomplete_iff_induce_neighbors`, and
     `Digraph.instDecidableIsLocallySemicomplete`.
   - Direct neighbor-adjacency accessors (`IsLocallySemicomplete.adj_of_mem_inNeighbor`,
     `IsLocallySemicomplete.adj_of_mem_outNeighbor`), extreme and boundary instances
     (`isLocallySemicomplete_bot`, `isLocallySemicomplete_toDigraph_top`,
     `not_isLocallySemicomplete_top`), inclusion of semicomplete digraphs
     (`IsSemicomplete.isLocallySemicomplete`), and invariance under arc reversal, embeddings,
     induced subdigraphs, and isomorphisms.
2. **Violating triples, canonical violating triples, and Type 1 / Type 2 vertices**:
   - `Digraph.IsViolatingTriple`, `Digraph.IsCanonicalViolatingTriple`, `Digraph.IsTypeOne`, and
     `Digraph.IsTypeTwo` with characterization, converse, isomorphism, disjointness, and
     non-symmetric-arc lemmas.

## Main declarations

- `Digraph.instDecidableIsLocallySemicomplete`,
  `Digraph.isLocallySemicomplete_iff_induce_neighbors`,
  `Digraph.isLocallySemicomplete_iff_of_isLoopless`,
  `Digraph.isLoopless_and_isLocallySemicomplete_iff_induce_neighbors`,
  `Digraph.IsLocallySemicomplete.isLoopless`,
  `Digraph.IsLocallySemicomplete.adj_of_mem_inNeighbor`,
  `Digraph.IsLocallySemicomplete.adj_of_mem_outNeighbor`
- `Digraph.isLocallySemicomplete_bot`, `Digraph.isLocallySemicomplete_toDigraph_top`,
  `Digraph.not_isLocallySemicomplete_top`, `Digraph.IsSemicomplete.isLocallySemicomplete`,
  `Digraph.IsLocallySemicomplete.reverse`, `Digraph.isLocallySemicomplete_reverse_iff`,
  `Digraph.Embedding.isLocallySemicomplete`, `Digraph.IsLocallySemicomplete.induce`,
  `Digraph.Iso.isLocallySemicomplete_iff`
- `Digraph.IsViolatingTriple`, `Digraph.IsCanonicalViolatingTriple`, `Digraph.IsTypeOne`,
  `Digraph.IsTypeTwo` and their algebra lemmas

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Digraph

namespace Digraph

/-! ### 1. Locally Semicomplete Digraphs API -/

section LocallySemicomplete
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph `D` is locally semicomplete if and only if for every vertex `v`, both its
in-neighborhood `D.inNeighborSet v` and its out-neighborhood `D.outNeighborSet v` induce
semicomplete subdigraphs. -/
theorem isLocallySemicomplete_iff_induce_neighbors (D : Digraph V) :
    D.IsLocallySemicomplete ↔
      ∀ v : V, (D.induce (D.inNeighborSet v)).IsSemicomplete ∧
        (D.induce (D.outNeighborSet v)).IsSemicomplete := by
  rw [isLocallySemicomplete_def, isLocallyOutSemicomplete_def, isLocallyInSemicomplete_def,
    and_comm, forall_and]

/-- Every locally semicomplete digraph is loopless, as any self-loop at `v` would induce a
self-loop on `D.outNeighborSet v`. -/
theorem IsLocallySemicomplete.isLoopless (h : D.IsLocallySemicomplete) : D.IsLoopless :=
  fun v hvv ↦ (h.1 v).isLoopless ⟨v, hvv⟩ (induce_adj.mpr hvv)

/-- Distinct in-neighbors of a common vertex in a locally semicomplete digraph are adjacent. -/
theorem IsLocallySemicomplete.adj_of_mem_inNeighbor (h : D.IsLocallySemicomplete)
    {v u w : V} (hne : u ≠ w) (hu : u ∈ D.inNeighborSet v) (hw : w ∈ D.inNeighborSet v) :
    D.Adj u w ∨ D.Adj w u := by
  simpa only [induce_adj] using
    (h.2 v).adj_or_adj (Subtype.coe_ne_coe.mp hne : (⟨u, hu⟩ : D.inNeighborSet v) ≠ ⟨w, hw⟩)

/-- Distinct out-neighbors of a common vertex in a locally semicomplete digraph are adjacent. -/
theorem IsLocallySemicomplete.adj_of_mem_outNeighbor (h : D.IsLocallySemicomplete)
    {v u w : V} (hne : u ≠ w) (hu : u ∈ D.outNeighborSet v) (hw : w ∈ D.outNeighborSet v) :
    D.Adj u w ∨ D.Adj w u := by
  simpa only [induce_adj] using
    (h.1 v).adj_or_adj (Subtype.coe_ne_coe.mp hne : (⟨u, hu⟩ : D.outNeighborSet v) ≠ ⟨w, hw⟩)

/-- When `D` is loopless, `D` is locally semicomplete if and only if any two distinct in-neighbors
of any vertex have an arc between them and any two distinct out-neighbors of any vertex have an arc
between them. -/
theorem isLocallySemicomplete_iff_of_isLoopless (hL : D.IsLoopless) :
    D.IsLocallySemicomplete ↔
      (∀ ⦃v u w : V⦄, u ≠ w → D.Adj u v → D.Adj w v → D.Adj u w ∨ D.Adj w u) ∧
        (∀ ⦃v u w : V⦄, u ≠ w → D.Adj v u → D.Adj v w → D.Adj u w ∨ D.Adj w u) := by
  refine ⟨fun h ↦ ⟨fun _ _ _ hne hu hw ↦ h.adj_of_mem_inNeighbor hne hu hw,
      fun _ _ _ hne hu hw ↦ h.adj_of_mem_outNeighbor hne hu hw⟩,
    fun ⟨hin, hout⟩ ↦ (isLocallySemicomplete_iff_induce_neighbors D).mpr fun v ↦
      ⟨⟨hL.induce _, fun u w hne ↦ by
         simpa only [induce_adj] using hin (Subtype.coe_ne_coe.mpr hne)
           (mem_inNeighborSet_iff.mp u.property) (mem_inNeighborSet_iff.mp w.property)⟩,
       ⟨hL.induce _, fun u w hne ↦ by
         simpa only [induce_adj] using hout (Subtype.coe_ne_coe.mpr hne)
           (mem_outNeighborSet_iff.mp u.property) (mem_outNeighborSet_iff.mp w.property)⟩⟩⟩

-- `@[simp]` omitted so `isLocallySemicomplete_bot` and `isLocallySemicomplete_toDigraph_top` stay
-- in `simpNF`.
/-- Characterization of `Digraph.IsLocallySemicomplete` via looplessness and pairwise adjacency
among distinct in-neighbors and among distinct out-neighbors. -/
@[grind =] theorem isLocallySemicomplete_iff :
    D.IsLocallySemicomplete ↔
      D.IsLoopless ∧
        (∀ ⦃v u w : V⦄, u ≠ w → D.Adj u v → D.Adj w v → D.Adj u w ∨ D.Adj w u) ∧
        (∀ ⦃v u w : V⦄, u ≠ w → D.Adj v u → D.Adj v w → D.Adj u w ∨ D.Adj w u) :=
  ⟨fun h ↦ ⟨h.isLoopless, (isLocallySemicomplete_iff_of_isLoopless h.isLoopless).mp h⟩,
   fun ⟨hL, h⟩ ↦ (isLocallySemicomplete_iff_of_isLoopless hL).mpr h⟩

/-- Decidability of `Digraph.IsLocallySemicomplete` on a finite digraph with decidable
adjacency. -/
instance instDecidableIsLocallySemicomplete [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable D.IsLocallySemicomplete :=
  decidable_of_iff' _ isLocallySemicomplete_iff

/-- Every in-neighborhood and out-neighborhood of `D` induces a semicomplete subdigraph if and
only if `D` is loopless and locally semicomplete. -/
theorem isLoopless_and_isLocallySemicomplete_iff_induce_neighbors :
    D.IsLoopless ∧ D.IsLocallySemicomplete ↔
      ∀ v : V, (D.induce (D.inNeighborSet v)).IsSemicomplete ∧
        (D.induce (D.outNeighborSet v)).IsSemicomplete :=
  ⟨fun ⟨_, h⟩ ↦ (isLocallySemicomplete_iff_induce_neighbors D).mp h,
   fun h ↦ let hlsc := (isLocallySemicomplete_iff_induce_neighbors D).mpr h
     ⟨hlsc.isLoopless, hlsc⟩⟩

/-- The empty digraph `⊥` is locally semicomplete. -/
@[simp] theorem isLocallySemicomplete_bot : (⊥ : Digraph V).IsLocallySemicomplete :=
  (isLocallySemicomplete_iff_of_isLoopless isLoopless_bot).mpr
    ⟨fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim⟩

/-- The loopless complete bidirected digraph `(⊤ : SimpleGraph V).toDigraph` is locally
semicomplete. -/
@[simp] theorem isLocallySemicomplete_toDigraph_top :
    (⊤ : SimpleGraph V).toDigraph.IsLocallySemicomplete :=
  (isLocallySemicomplete_iff_of_isLoopless (SimpleGraph.isLoopless_toDigraph ⊤)).mpr
    ⟨fun _ _ _ hne _ _ ↦ .inl hne, fun _ _ _ hne _ _ ↦ .inl hne⟩

/-- Because `(⊤ : Digraph V)` has self-loops, it fails local semicompleteness whenever `V` is
nontrivial. -/
theorem not_isLocallySemicomplete_top [Nontrivial V] :
    ¬ (⊤ : Digraph V).IsLocallySemicomplete := by
  intro h
  obtain ⟨v, _⟩ := exists_pair_ne V
  exact h.isLoopless v trivial

/-- Every semicomplete digraph is locally semicomplete. -/
theorem IsSemicomplete.isLocallySemicomplete (h : D.IsSemicomplete) : D.IsLocallySemicomplete :=
  (isLocallySemicomplete_iff_of_isLoopless h.isLoopless).mpr
    ⟨fun _ _ _ hne _ _ ↦ h.adj_or_adj hne, fun _ _ _ hne _ _ ↦ h.adj_or_adj hne⟩

/-- Reversing all arcs preserves local semicompleteness. -/
theorem IsLocallySemicomplete.reverse (h : D.IsLocallySemicomplete) :
    D.reverse.IsLocallySemicomplete :=
  (isLocallySemicomplete_iff_of_isLoopless (isLoopless_reverse_iff.mpr h.isLoopless)).mpr
    ⟨fun _ _ _ hne hu hw ↦ (h.adj_of_mem_outNeighbor hne hu hw).symm,
     fun _ _ _ hne hu hw ↦ (h.adj_of_mem_inNeighbor hne hu hw).symm⟩

/-- Arc reversal preserves and reflects local semicompleteness. -/
@[simp] theorem isLocallySemicomplete_reverse_iff :
    D.reverse.IsLocallySemicomplete ↔ D.IsLocallySemicomplete :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsLocallySemicomplete.reverse⟩

/-- Pulling back along a digraph embedding preserves local semicompleteness. -/
theorem Embedding.isLocallySemicomplete (f : D.Embedding E) (hE : E.IsLocallySemicomplete) :
    D.IsLocallySemicomplete := by
  have hL : D.IsLoopless := fun v hvv ↦ hE.isLoopless (f v) (f.map_rel_iff.mpr hvv)
  refine (isLocallySemicomplete_iff_of_isLoopless hL).mpr
    ⟨fun _ _ _ hne hu hw ↦ ?_, fun _ _ _ hne hu hw ↦ ?_⟩
  · simpa only [f.map_rel_iff] using
      hE.adj_of_mem_inNeighbor (f.injective.ne hne)
        (f.map_rel_iff.mpr hu) (f.map_rel_iff.mpr hw)
  · simpa only [f.map_rel_iff] using
      hE.adj_of_mem_outNeighbor (f.injective.ne hne)
        (f.map_rel_iff.mpr hu) (f.map_rel_iff.mpr hw)

/-- Local semicompleteness is hereditary under taking induced subdigraphs. -/
theorem IsLocallySemicomplete.induce (h : D.IsLocallySemicomplete) (S : Set V) :
    (D.induce S).IsLocallySemicomplete := (D.induceEmbedding S).isLocallySemicomplete h

/-- Digraph isomorphisms preserve and reflect local semicompleteness. -/
theorem Iso.isLocallySemicomplete_iff (φ : D.Iso E) :
    D.IsLocallySemicomplete ↔ E.IsLocallySemicomplete :=
  ⟨Embedding.isLocallySemicomplete φ.symm.toRelEmbedding,
   Embedding.isLocallySemicomplete φ.toRelEmbedding⟩

end LocallySemicomplete

/-! ### 2. Violating Triples, Canonical Violating Triples, and Type 1 / Type 2 Vertices -/

section ViolatingTriples
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A triple `(u, v, w)` is a *violating triple* in `D` if `v` is di-simplicial in `D.symmPart`,
`u → v → w` holds in `D` with `u ≠ w`, yet `u → w` fails in `D`. -/
def IsViolatingTriple (D : Digraph V) (u v w : V) : Prop :=
  D.symmPart.IsDiSimplicial v ∧ D.Adj u v ∧ D.Adj v w ∧ u ≠ w ∧ ¬ D.Adj u w

/-- Definitional unfolding of `Digraph.IsViolatingTriple`. -/
lemma isViolatingTriple_def (D : Digraph V) (u v w : V) :
    D.IsViolatingTriple u v w =
      (D.symmPart.IsDiSimplicial v ∧ D.Adj u v ∧ D.Adj v w ∧ u ≠ w ∧ ¬ D.Adj u w) := rfl

-- `@[simp]` omitted so `not_isViolatingTriple_bot` / `_top` stay in `simpNF`.
/-- Characterization of `Digraph.IsViolatingTriple`. -/
@[grind =] theorem isViolatingTriple_iff {u v w : V} :
    D.IsViolatingTriple u v w ↔
      D.symmPart.IsDiSimplicial v ∧ D.Adj u v ∧ D.Adj v w ∧ u ≠ w ∧ ¬ D.Adj u w := .rfl

/-- No triple is violating in the empty digraph `⊥`. -/
@[simp] theorem not_isViolatingTriple_bot (u v w : V) :
    ¬ (⊥ : Digraph V).IsViolatingTriple u v w := fun h ↦ h.2.1

/-- No triple is violating in the complete digraph `⊤`. -/
@[simp] theorem not_isViolatingTriple_top (u v w : V) :
    ¬ (⊤ : Digraph V).IsViolatingTriple u v w := fun h ↦ h.2.2.2.2 trivial

/-- Any vertex that is di-simplicial in `D.symmPart` but not in `D` is the center of a violating
triple. -/
theorem exists_isViolatingTriple_of_not_isDiSimplicial {v : V}
    (hs : D.symmPart.IsDiSimplicial v) (hns : ¬ D.IsDiSimplicial v) :
    ∃ u w : V, D.IsViolatingTriple u v w := by
  rw [isDiSimplicial_iff] at hns; push Not at hns
  obtain ⟨u, w, huv, hvw, hne, hnuw⟩ := hns; exact ⟨u, w, hs, huv, hvw, hne, hnuw⟩

/-- The center of a violating triple is not di-simplicial in `D`. -/
theorem IsViolatingTriple.not_isDiSimplicial {u v w : V} (h : D.IsViolatingTriple u v w) :
    ¬ D.IsDiSimplicial v := fun hd ↦ h.2.2.2.2 (hd h.2.1 h.2.2.1 h.2.2.2.1)

/-- Reversing `D` sends a violating triple `(u, v, w)` to `(w, v, u)`. -/
theorem IsViolatingTriple.reverse {u v w : V} (h : D.IsViolatingTriple u v w) :
    D.reverse.IsViolatingTriple w v u :=
  ⟨by simpa [symmPart_reverse] using h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2⟩

/-- Arc reversal preserves and reflects violating triples (with reversed endpoints). -/
@[simp] theorem isViolatingTriple_reverse_iff {u v w : V} :
    D.reverse.IsViolatingTriple w v u ↔ D.IsViolatingTriple u v w :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsViolatingTriple.reverse⟩

/-- Digraph isomorphisms preserve and reflect violating triples. -/
theorem Iso.isViolatingTriple_iff (φ : D.Iso E) (u v w : V) :
    E.IsViolatingTriple (φ u) (φ v) (φ w) ↔ D.IsViolatingTriple u v w := by
  have hs := φ.symmPart.isDiSimplicial_iff v; rw [Iso.symmPart_apply] at hs
  rw [Digraph.isViolatingTriple_iff, Digraph.isViolatingTriple_iff, hs,
    φ.map_rel_iff, φ.map_rel_iff, φ.map_rel_iff, φ.injective.ne_iff]

/-- Both legs `(u, v)` and `(v, w)` of a violating triple cannot simultaneously lie in
`D.symmPart`. -/
theorem IsViolatingTriple.not_symmPart_both {u v w : V} (h : D.IsViolatingTriple u v w) :
    ¬ (D.symmPart.Adj u v ∧ D.symmPart.Adj v w) :=
  fun ⟨huv, hvw⟩ ↦ h.2.2.2.2 (h.1 huv hvw h.2.2.2.1).1

/-- At least one leg of every violating triple is a non-symmetric arc of `D`. -/
theorem IsViolatingTriple.exists_asym {u v w : V} (h : D.IsViolatingTriple u v w) :
    D.asymPart.Adj u v ∨ D.asymPart.Adj v w := by
  by_cases hvu : D.Adj v u
  · exact .inr ⟨h.2.2.1, fun hwv ↦ h.not_symmPart_both ⟨⟨h.2.1, hvu⟩, ⟨h.2.2.1, hwv⟩⟩⟩
  · exact .inl ⟨h.2.1, hvu⟩

/-- A violating triple `(u, v, w)` is *canonical* if every non-symmetric leg `(u, v)` or
`(v, w)` has its outer endpoint `u` or `w` di-simplicial in `D.symmPart`. -/
def IsCanonicalViolatingTriple (D : Digraph V) (u v w : V) : Prop :=
  D.IsViolatingTriple u v w ∧
    (D.asymPart.Adj u v → D.symmPart.IsDiSimplicial u) ∧
    (D.asymPart.Adj v w → D.symmPart.IsDiSimplicial w)

/-- Definitional unfolding of `Digraph.IsCanonicalViolatingTriple`. -/
lemma isCanonicalViolatingTriple_def (D : Digraph V) (u v w : V) :
    D.IsCanonicalViolatingTriple u v w =
      (D.IsViolatingTriple u v w ∧
        (D.asymPart.Adj u v → D.symmPart.IsDiSimplicial u) ∧
        (D.asymPart.Adj v w → D.symmPart.IsDiSimplicial w)) := rfl

-- `@[simp]` omitted so `not_isCanonicalViolatingTriple_bot` / `_top` stay in `simpNF`.
/-- Characterization of `Digraph.IsCanonicalViolatingTriple`. -/
@[grind =] theorem isCanonicalViolatingTriple_iff {u v w : V} :
    D.IsCanonicalViolatingTriple u v w ↔ D.IsViolatingTriple u v w ∧
      (D.asymPart.Adj u v → D.symmPart.IsDiSimplicial u) ∧
      (D.asymPart.Adj v w → D.symmPart.IsDiSimplicial w) := .rfl

/-- No triple is canonical violating in the empty digraph `⊥`. -/
@[simp] theorem not_isCanonicalViolatingTriple_bot (u v w : V) :
    ¬ (⊥ : Digraph V).IsCanonicalViolatingTriple u v w :=
  fun h ↦ not_isViolatingTriple_bot u v w h.1

/-- No triple is canonical violating in the complete digraph `⊤`. -/
@[simp] theorem not_isCanonicalViolatingTriple_top (u v w : V) :
    ¬ (⊤ : Digraph V).IsCanonicalViolatingTriple u v w :=
  fun h ↦ not_isViolatingTriple_top u v w h.1

/-- Extract the underlying violating triple from a canonical violating triple. -/
theorem IsCanonicalViolatingTriple.isViolatingTriple {u v w : V}
    (h : D.IsCanonicalViolatingTriple u v w) : D.IsViolatingTriple u v w := h.1

/-- Reversing `D` sends a canonical violating triple `(u, v, w)` to `(w, v, u)`. -/
theorem IsCanonicalViolatingTriple.reverse {u v w : V}
    (h : D.IsCanonicalViolatingTriple u v w) : D.reverse.IsCanonicalViolatingTriple w v u := by
  refine ⟨h.1.reverse, fun hwv ↦ ?_, fun hvu ↦ ?_⟩
  · rw [asymPart_reverse, reverse_adj] at hwv; simpa [symmPart_reverse] using h.2.2 hwv
  · rw [asymPart_reverse, reverse_adj] at hvu; simpa [symmPart_reverse] using h.2.1 hvu

/-- Arc reversal preserves and reflects canonical violating triples (with reversed endpoints). -/
@[simp] theorem isCanonicalViolatingTriple_reverse_iff {u v w : V} :
    D.reverse.IsCanonicalViolatingTriple w v u ↔ D.IsCanonicalViolatingTriple u v w :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsCanonicalViolatingTriple.reverse⟩

/-- Digraph isomorphisms preserve and reflect canonical violating triples. -/
theorem Iso.isCanonicalViolatingTriple_iff (φ : D.Iso E) (u v w : V) :
    E.IsCanonicalViolatingTriple (φ u) (φ v) (φ w) ↔ D.IsCanonicalViolatingTriple u v w := by
  have hsu := φ.symmPart.isDiSimplicial_iff u; have hsw := φ.symmPart.isDiSimplicial_iff w
  have hauv : E.asymPart.Adj (φ u) (φ v) ↔ D.asymPart.Adj u v := φ.asymPart.map_rel_iff
  have havw : E.asymPart.Adj (φ v) (φ w) ↔ D.asymPart.Adj v w := φ.asymPart.map_rel_iff
  rw [Iso.symmPart_apply] at hsu hsw
  rw [Digraph.isCanonicalViolatingTriple_iff, Digraph.isCanonicalViolatingTriple_iff,
    φ.isViolatingTriple_iff, hauv, havw, hsu, hsw]

/-- A vertex `v` is *Type 1* in `D` if it is di-simplicial in `D.symmPart`, not di-simplicial in
`D`, and both legs `(u, v)` and `(v, w)` of every violating triple centered at `v` are
non-symmetric. -/
def IsTypeOne (D : Digraph V) (v : V) : Prop :=
  D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧
    ∀ ⦃u w : V⦄, D.IsViolatingTriple u v w → D.asymPart.Adj u v ∧ D.asymPart.Adj v w

/-- A vertex `v` is *Type 2* in `D` if it is di-simplicial in `D.symmPart`, not di-simplicial in
`D`, and not Type 1 (i.e., some violating triple centered at `v` has a symmetric leg). -/
def IsTypeTwo (D : Digraph V) (v : V) : Prop :=
  D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧ ¬ D.IsTypeOne v

/-- Definitional unfolding of `Digraph.IsTypeOne`. -/
lemma isTypeOne_def (D : Digraph V) (v : V) :
    D.IsTypeOne v = (D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧
      ∀ ⦃u w : V⦄, D.IsViolatingTriple u v w → D.asymPart.Adj u v ∧ D.asymPart.Adj v w) := rfl

/-- Definitional unfolding of `Digraph.IsTypeTwo`. -/
lemma isTypeTwo_def (D : Digraph V) (v : V) :
    D.IsTypeTwo v = (D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧ ¬ D.IsTypeOne v) := rfl

-- `@[simp]` omitted so `not_isTypeOne_bot` / `_top` and `not_isTypeTwo_bot` / `_top` stay in
-- `simpNF`.
/-- Characterization of `Digraph.IsTypeOne`. -/
@[grind =] theorem isTypeOne_iff {v : V} :
    D.IsTypeOne v ↔ D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧
      ∀ ⦃u w : V⦄, D.IsViolatingTriple u v w → D.asymPart.Adj u v ∧ D.asymPart.Adj v w := .rfl

/-- Characterization of `Digraph.IsTypeTwo`. -/
@[grind =] theorem isTypeTwo_iff {v : V} :
    D.IsTypeTwo v ↔ D.symmPart.IsDiSimplicial v ∧ ¬ D.IsDiSimplicial v ∧ ¬ D.IsTypeOne v := .rfl

/-- No vertex is Type 1 in the empty digraph `⊥`. -/
@[simp] theorem not_isTypeOne_bot (v : V) : ¬ (⊥ : Digraph V).IsTypeOne v :=
  fun h ↦ h.2.1 (isDiSimplicial_bot v)

/-- No vertex is Type 1 in the complete digraph `⊤`. -/
@[simp] theorem not_isTypeOne_top (v : V) : ¬ (⊤ : Digraph V).IsTypeOne v :=
  fun h ↦ h.2.1 (isDiSimplicial_top v)

/-- No vertex is Type 2 in the empty digraph `⊥`. -/
@[simp] theorem not_isTypeTwo_bot (v : V) : ¬ (⊥ : Digraph V).IsTypeTwo v :=
  fun h ↦ h.2.1 (isDiSimplicial_bot v)

/-- No vertex is Type 2 in the complete digraph `⊤`. -/
@[simp] theorem not_isTypeTwo_top (v : V) : ¬ (⊤ : Digraph V).IsTypeTwo v :=
  fun h ↦ h.2.1 (isDiSimplicial_top v)

/-- Type 1 and Type 2 vertices are disjoint. -/
theorem IsTypeOne.not_isTypeTwo {v : V} (h : D.IsTypeOne v) : ¬ D.IsTypeTwo v := fun h2 ↦ h2.2.2 h

/-- Every vertex that is di-simplicial in `D.symmPart` but not in `D` is either Type 1 or
Type 2. -/
theorem isTypeOne_or_isTypeTwo_of_symmPart_isDiSimplicial_of_not_isDiSimplicial {v : V}
    (hs : D.symmPart.IsDiSimplicial v) (hns : ¬ D.IsDiSimplicial v) :
    D.IsTypeOne v ∨ D.IsTypeTwo v :=
  (em (D.IsTypeOne v)).imp_right fun hnot ↦ ⟨hs, hns, hnot⟩

/-- Arc reversal preserves Type 1 vertices. -/
theorem IsTypeOne.reverse {v : V} (h : D.IsTypeOne v) : D.reverse.IsTypeOne v := by
  refine ⟨by simpa [symmPart_reverse] using h.1, by simpa using h.2.1, fun u w hviol ↦ ?_⟩
  have h12 := h.2.2 hviol.reverse
  exact ⟨by simpa [asymPart_reverse] using h12.2, by simpa [asymPart_reverse] using h12.1⟩

/-- Arc reversal preserves and reflects Type 1 vertices. -/
@[simp] theorem isTypeOne_reverse_iff {v : V} : D.reverse.IsTypeOne v ↔ D.IsTypeOne v :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsTypeOne.reverse⟩

/-- Arc reversal preserves Type 2 vertices. -/
theorem IsTypeTwo.reverse {v : V} (h : D.IsTypeTwo v) : D.reverse.IsTypeTwo v :=
  ⟨by simpa [symmPart_reverse] using h.1, by simpa using h.2.1,
    fun h1 ↦ h.2.2 (isTypeOne_reverse_iff.mp h1)⟩

/-- Arc reversal preserves and reflects Type 2 vertices. -/
@[simp] theorem isTypeTwo_reverse_iff {v : V} : D.reverse.IsTypeTwo v ↔ D.IsTypeTwo v :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsTypeTwo.reverse⟩

/-- Digraph isomorphisms preserve and reflect Type 1 vertices. -/
theorem Iso.isTypeOne_iff (φ : D.Iso E) (v : V) : E.IsTypeOne (φ v) ↔ D.IsTypeOne v := by
  have hs := φ.symmPart.isDiSimplicial_iff v; rw [Iso.symmPart_apply] at hs
  rw [Digraph.isTypeOne_iff, Digraph.isTypeOne_iff, hs, φ.isDiSimplicial_iff]
  refine and_congr_right' (and_congr_right' ⟨fun h u w hviol ↦ ?_, fun h x y hviol ↦ ?_⟩)
  · have h1 := h ((φ.isViolatingTriple_iff u v w).mpr hviol)
    exact ⟨(φ.asymPart.map_rel_iff (a := u) (b := v)).mp h1.1,
      (φ.asymPart.map_rel_iff (a := v) (b := w)).mp h1.2⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨w, rfl⟩ := φ.surjective y
    have h1 := h ((φ.isViolatingTriple_iff u v w).mp hviol)
    exact ⟨(φ.asymPart.map_rel_iff (a := u) (b := v)).mpr h1.1,
      (φ.asymPart.map_rel_iff (a := v) (b := w)).mpr h1.2⟩

/-- Digraph isomorphisms preserve and reflect Type 2 vertices. -/
theorem Iso.isTypeTwo_iff (φ : D.Iso E) (v : V) : E.IsTypeTwo (φ v) ↔ D.IsTypeTwo v := by
  have hs := φ.symmPart.isDiSimplicial_iff v; rw [Iso.symmPart_apply] at hs
  rw [Digraph.isTypeTwo_iff, Digraph.isTypeTwo_iff, hs, φ.isDiSimplicial_iff, φ.isTypeOne_iff]

end ViolatingTriples

end Digraph
