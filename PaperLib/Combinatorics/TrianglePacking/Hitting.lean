module

public import PaperLib.Combinatorics.TrianglePacking.ZykovSymmetrization
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import PaperLib.Combinatorics.TrianglePacking.Multipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Hitting Sets, Tuza's Conjecture, and the Nordhaus--Stewart--Bollobás Bound

This module develops minimum triangle hitting sets (`τ₃(G)`), packing--hitting duality bounds
against `maxEdgeDisjointTriangles` (`t_e(G)`), the canonical statement of **Tuza's conjecture**
together with its unconditional proof on graphs of order at most `4`, the complete-multipartite
Zykov maximization theorem for arbitrary clique-linear objectives, and the universal
**Nordhaus--Stewart--Bollobás triangle lower bound** on canonical `Mathlib` `SimpleGraph` carriers.

## Main declarations

* **Triangle hitting sets and `minTriangleHitting`**:
  `SimpleGraph.IsTriangleHitting` (`isTriangleHitting_def`, `isTriangleHitting_iff`,
  `IsTriangleHitting.subset_edgeSet`, `IsTriangleHitting.cliqueFree_deleteEdges`,
  `isTriangleHitting_edgeSet`, `isTriangleHitting_empty_iff`, `isTriangleHitting_coe_iff`),
  `SimpleGraph.triangleHittingFinsets` (`triangleHittingFinsets_def`,
  `mem_triangleHittingFinsets_iff`, `triangleHittingFinsets_nonempty`),
  `SimpleGraph.minTriangleHitting` (`minTriangleHitting_def`,
  `IsTriangleHitting.minTriangleHitting_le_card`,
  `minTriangleHitting_le_card_inter_edgeFinset_of_cliqueFree_deleteEdges`,
  `minTriangleHitting_le_card_of_cliqueFree_deleteEdges`,
  `exists_isTriangleHitting_card_eq_minTriangleHitting`, `minTriangleHitting_bot`,
  `minTriangleHitting_eq_zero_iff`, `minTriangleHitting_pos_iff`, `minTriangleHitting_mono`,
  `minTriangleHitting_map`, `minTriangleHitting_congr`).
* **Packing--hitting duality inequalities**:
  `SimpleGraph.maxEdgeDisjointTriangles_le_minTriangleHitting`,
  `SimpleGraph.minTriangleHitting_le_three_mul_maxEdgeDisjointTriangles`,
  `SimpleGraph.minTriangleHitting_eq_maxEdgeDisjointTriangles_of_edgeDisjointTriangles`,
  `SimpleGraph.minTriangleHitting_le_card_of_cliqueFree_sdiff`,
  `SimpleGraph.minTriangleHitting_le_card_sdiff_of_isBipartite`.
* **Tuza's conjecture and small-order theorem**:
  `SimpleGraph.SatisfiesTuzaBound` (`satisfiesTuzaBound_def`, `satisfiesTuzaBound_iff`,
  `Iso.satisfiesTuzaBound_iff`), `SimpleGraph.TuzaConjecture` (`tuzaConjecture_def`,
  `tuzaConjecture_iff`, `TuzaConjecture.minTriangleHitting_le`),
  `SimpleGraph.maxEdgeDisjointTriangles_le_one_of_card_le_four`,
  `SimpleGraph.minTriangleHitting_le_two_of_card_le_four`,
  `SimpleGraph.satisfiesTuzaBound_of_card_le_four`.
* **Zykov multipartite maximization and Nordhaus--Stewart--Bollobás triangle bound**:
  `SimpleGraph.isCompleteMultipartite_iff_exists_comap_top`,
  `SimpleGraph.exists_comap_top_cliqueLinearObjective_le`,
  `SimpleGraph.exists_isCompleteMultipartite_cliqueLinearObjective_le`,
  `SimpleGraph.nordhaus_stewart_bollobas_int`,
  `SimpleGraph.nordhaus_stewart_bollobas_nat`,
  `SimpleGraph.nordhaus_stewart_bollobas`.
* **Concrete `[Nontrivial]` witnesses and tightness**:
  `SimpleGraph.minTriangleHitting_top_fin_three`,
  `SimpleGraph.maxEdgeDisjointTriangles_top_fin_three`,
  `SimpleGraph.nordhaus_stewart_bollobas_top_fin_three_eq`,
  `SimpleGraph.minTriangleHitting_top_fin_four`,
  `SimpleGraph.maxEdgeDisjointTriangles_top_fin_four`,
  `SimpleGraph.minTriangleHitting_top_fin_four_eq_two_mul`.

## References

* Luis Chahua, Juan Gutiérrez, *On Tuza's Conjecture in Dense Graphs*, arXiv:2405.11409 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Triangle hitting sets and minimum triangle hitting number -/

section TriangleHitting

/-- A set of edges `F : Set (Sym2 V)` is a *triangle hitting set* of `G` if `F ⊆ G.edgeSet` and
deleting `F` from `G` destroys all triangles (`(G.deleteEdges F).CliqueFree 3`). -/
def IsTriangleHitting {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (G.deleteEdges F).CliqueFree 3

/-- Definitional expansion of `SimpleGraph.IsTriangleHitting`. -/
theorem isTriangleHitting_def {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsTriangleHitting F = (F ⊆ G.edgeSet ∧ (G.deleteEdges F).CliqueFree 3) :=
  rfl

/-- Equivalence unfolding `SimpleGraph.IsTriangleHitting`. -/
@[simp, grind =]
theorem isTriangleHitting_iff {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)} :
    G.IsTriangleHitting F ↔ F ⊆ G.edgeSet ∧ (G.deleteEdges F).CliqueFree 3 :=
  Iff.rfl

/-- Every triangle hitting set of `G` is contained in `G.edgeSet`. -/
theorem IsTriangleHitting.subset_edgeSet {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsTriangleHitting F) : F ⊆ G.edgeSet :=
  hF.1

/-- Deleting a triangle hitting set leaves a triangle-free graph. -/
theorem IsTriangleHitting.cliqueFree_deleteEdges {V : Type*} {G : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : G.IsTriangleHitting F) : (G.deleteEdges F).CliqueFree 3 :=
  hF.2

/-- The full edge set `G.edgeSet` is always a triangle hitting set of `G`. -/
theorem isTriangleHitting_edgeSet {V : Type*} (G : SimpleGraph V) :
    G.IsTriangleHitting G.edgeSet := by
  refine ⟨Set.Subset.rfl, ?_⟩
  rw [G.deleteEdges_eq_bot.mpr Set.Subset.rfl]
  exact cliqueFree_bot (by decide)

/-- The empty set is a triangle hitting set of `G` if and only if `G` is triangle-free. -/
theorem isTriangleHitting_empty_iff {V : Type*} (G : SimpleGraph V) :
    G.IsTriangleHitting ∅ ↔ G.CliqueFree 3 := by
  rw [isTriangleHitting_iff, G.deleteEdges_empty, and_iff_right (Set.empty_subset _)]

/-- Characterization of `SimpleGraph.IsTriangleHitting` for a finite edge set `E : Finset (Sym2 V)`
in terms of `G.edgeFinset`. -/
theorem isTriangleHitting_coe_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {E : Finset (Sym2 V)} :
    G.IsTriangleHitting (E : Set (Sym2 V)) ↔
      E ⊆ G.edgeFinset ∧ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := by
  classical
  rw [isTriangleHitting_iff, ← G.coe_edgeFinset, Finset.coe_subset]

/-- Decidability of `CliqueFree` after deleting a `Finset` of edges on a finite vertex type. -/
local instance instDecidableCliqueFreeDeleteEdgesCoe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) (n : ℕ) :
    Decidable ((G.deleteEdges (E : Set (Sym2 V))).CliqueFree n) :=
  let _ : DecidablePred (· ∈ (E : Set (Sym2 V))) :=
    fun e ↦ decidable_of_iff (e ∈ E) Finset.mem_coe.symm
  decidable_of_iff ((G.deleteEdges (E : Set (Sym2 V))).cliqueFinset n = ∅)
    (G.deleteEdges (E : Set (Sym2 V))).cliqueFinset_eq_empty_iff

/-- Decidability of `SimpleGraph.IsTriangleHitting` for a `Finset` of edges on a finite graph. -/
instance instDecidableIsTriangleHittingCoe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) :
    Decidable (G.IsTriangleHitting (E : Set (Sym2 V))) :=
  decidable_of_iff
    (E ⊆ G.edgeFinset ∧ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3)
    isTriangleHitting_coe_iff.symm

/-- The finset of all triangle hitting edge subsets of a finite simple graph `G`. -/
def triangleHittingFinsets {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter
    fun E : Finset (Sym2 V) ↦ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3

/-- Definitional expansion of `SimpleGraph.triangleHittingFinsets`. -/
theorem triangleHittingFinsets_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.triangleHittingFinsets =
      G.edgeFinset.powerset.filter
        fun E : Finset (Sym2 V) ↦ (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 :=
  rfl

/-- Membership in `G.triangleHittingFinsets` characterizes triangle hitting finsets of `G`. -/
@[simp, grind =]
theorem mem_triangleHittingFinsets_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)} :
    E ∈ G.triangleHittingFinsets ↔ G.IsTriangleHitting (E : Set (Sym2 V)) := by
  rw [triangleHittingFinsets_def, Finset.mem_filter, Finset.mem_powerset, isTriangleHitting_coe_iff]

/-- The full edge finset `G.edgeFinset` belongs to `G.triangleHittingFinsets`. -/
theorem edgeFinset_mem_triangleHittingFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset ∈ G.triangleHittingFinsets := by
  rw [mem_triangleHittingFinsets_iff, G.coe_edgeFinset]
  exact G.isTriangleHitting_edgeSet

/-- Every finite simple graph has at least one triangle hitting finset (namely `G.edgeFinset`). -/
theorem triangleHittingFinsets_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.triangleHittingFinsets.Nonempty :=
  ⟨G.edgeFinset, G.edgeFinset_mem_triangleHittingFinsets⟩

/-- The minimum triangle hitting number `τ₃(G)`: the minimum cardinality of a triangle hitting
set in a finite simple graph `G`. -/
def minTriangleHitting {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  (G.triangleHittingFinsets.image Finset.card).min'
    (G.triangleHittingFinsets_nonempty.image Finset.card)

/-- Definitional expansion of `SimpleGraph.minTriangleHitting`. -/
theorem minTriangleHitting_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.minTriangleHitting =
      (G.triangleHittingFinsets.image Finset.card).min'
        (G.triangleHittingFinsets_nonempty.image Finset.card) :=
  rfl

/-- Every triangle hitting finset `E` of `G` has cardinality at least `G.minTriangleHitting`. -/
theorem IsTriangleHitting.minTriangleHitting_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : G.IsTriangleHitting (E : Set (Sym2 V))) :
    G.minTriangleHitting ≤ #E :=
  Finset.min'_le _ _
    (Finset.mem_image_of_mem Finset.card (G.mem_triangleHittingFinsets_iff.mpr hE))

/-- For any finset `E : Finset (Sym2 V)` (not necessarily contained in `G.edgeFinset`) whose
deletion leaves `G` triangle-free, `G.minTriangleHitting ≤ #(E ∩ G.edgeFinset)`. -/
theorem minTriangleHitting_le_card_inter_edgeFinset_of_cliqueFree_deleteEdges {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3) :
    G.minTriangleHitting ≤ #(E ∩ G.edgeFinset) := by
  have hit : G.IsTriangleHitting ((E ∩ G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [isTriangleHitting_coe_iff]
    refine ⟨Finset.inter_subset_right, ?_⟩
    rw [Finset.coe_inter, G.coe_edgeFinset, ← G.deleteEdges_eq_inter_edgeSet]
    exact hcf
  exact hit.minTriangleHitting_le_card

/-- For any finset `E : Finset (Sym2 V)` whose deletion leaves `G` triangle-free,
`G.minTriangleHitting ≤ #E`. -/
theorem minTriangleHitting_le_card_of_cliqueFree_deleteEdges {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3) :
    G.minTriangleHitting ≤ #E :=
  (minTriangleHitting_le_card_inter_edgeFinset_of_cliqueFree_deleteEdges hcf).trans
    (Finset.card_le_card Finset.inter_subset_left)

/-- The minimum triangle hitting number is at most the total number of edges of `G`. -/
theorem minTriangleHitting_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleHitting ≤ #G.edgeFinset :=
  (G.mem_triangleHittingFinsets_iff.mp
    G.edgeFinset_mem_triangleHittingFinsets).minTriangleHitting_le_card

/-- There exists a triangle hitting finset of `G` attaining cardinality `G.minTriangleHitting`. -/
theorem exists_isTriangleHitting_card_eq_minTriangleHitting {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ E : Finset (Sym2 V),
      G.IsTriangleHitting (E : Set (Sym2 V)) ∧ #E = G.minTriangleHitting := by
  have hmem := Finset.min'_mem (G.triangleHittingFinsets.image Finset.card)
    (G.triangleHittingFinsets_nonempty.image Finset.card)
  obtain ⟨E, hE, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨E, G.mem_triangleHittingFinsets_iff.mp hE, hcard⟩

/-- The minimum triangle hitting number of the edgeless graph on a finite vertex type is zero. -/
@[simp, grind =]
theorem minTriangleHitting_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).minTriangleHitting = 0 := by
  refine Nat.le_zero.mp ?_
  simpa using minTriangleHitting_le_card_of_cliqueFree_deleteEdges
    (G := (⊥ : SimpleGraph V)) (E := ∅) (by
      rw [Finset.coe_empty, deleteEdges_empty]
      exact cliqueFree_bot (by decide))

/-- A finite simple graph has minimum triangle hitting number `0` iff it is triangle-free. -/
theorem minTriangleHitting_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleHitting = 0 ↔ G.CliqueFree 3 := by
  refine ⟨fun h0 ↦ ?_, fun hcf ↦ Nat.le_zero.mp ?_⟩
  · obtain ⟨E, hE, hcard⟩ := G.exists_isTriangleHitting_card_eq_minTriangleHitting
    have hE_emp : E = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    subst hE_emp
    exact (G.isTriangleHitting_empty_iff).mp (by simpa using hE)
  · simpa using minTriangleHitting_le_card_of_cliqueFree_deleteEdges (G := G) (E := ∅)
      (by simpa [deleteEdges_empty] using hcf)

/-- A finite simple graph has positive minimum triangle hitting number iff it contains a
triangle. -/
theorem minTriangleHitting_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.minTriangleHitting ↔ ¬ G.CliqueFree 3 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, G.minTriangleHitting_eq_zero_iff]

/-- The minimum triangle hitting number is monotone under the subgraph order on a fixed vertex
type. -/
@[gcongr, mono]
theorem minTriangleHitting_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) :
    G.minTriangleHitting ≤ H.minTriangleHitting := by
  obtain ⟨E, hE, hcard⟩ := H.exists_isTriangleHitting_card_eq_minTriangleHitting
  rw [← hcard]
  exact minTriangleHitting_le_card_of_cliqueFree_deleteEdges
    (hE.cliqueFree_deleteEdges.anti (deleteEdges_mono h))

private lemma minTriangleHitting_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj] (hGH : G = H) :
    G.minTriangleHitting = H.minTriangleHitting := by
  subst hGH
  rw [Subsingleton.elim hG hH]

private lemma map_toEmbedding_eq_self {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.map e.toEquiv.toEmbedding = H := by
  ext a b
  simp only [map_adj, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_adj_iff.mpr hab,
    fun hab ↦ ⟨e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab, e.apply_symm_apply a,
      e.apply_symm_apply b⟩⟩

/-- Mapping a finite graph along a vertex embedding preserves its minimum triangle hitting
number. -/
@[simp, grind =]
theorem minTriangleHitting_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W)
    [DecidableRel (G.map f).Adj] :
    (G.map f).minTriangleHitting = G.minTriangleHitting := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, hcard⟩ := G.exists_isTriangleHitting_card_eq_minTriangleHitting
    let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    let E' : Finset (Sym2 W) := E.map emb
    have hcf' : ((G.map f).deleteEdges (E' : Set (Sym2 W))).CliqueFree 3 := by
      have hgr : (G.map f).deleteEdges (E' : Set (Sym2 W)) =
          (G.deleteEdges (E : Set (Sym2 V))).map f := by
        ext a b
        simp only [deleteEdges_adj, map_adj, Finset.mem_coe, E', Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨u, v, huv, rfl, rfl⟩, hnot⟩
          exact ⟨u, v, ⟨huv, fun he ↦ hnot ⟨s(u, v), he, rfl⟩⟩, rfl, rfl⟩
        · rintro ⟨u, v, ⟨huv, hnot⟩, rfl, rfl⟩
          refine ⟨⟨u, v, huv, rfl, rfl⟩, ?_⟩
          rintro ⟨e, he, hmap⟩
          have hmap' : Sym2.map f e = Sym2.map f s(u, v) := hmap
          exact hnot (Sym2.map.injective f.injective hmap' ▸ he)
      rw [hgr]
      intro s hs
      obtain ⟨t, ht, _⟩ := (isNClique_map_iff (by decide)).mp hs
      exact hE.cliqueFree_deleteEdges t ht
    calc (G.map f).minTriangleHitting ≤ #E' :=
          minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf'
      _ = #E := Finset.card_map emb
      _ = G.minTriangleHitting := hcard
  · obtain ⟨E', hE', hcard'⟩ := (G.map f).exists_isTriangleHitting_card_eq_minTriangleHitting
    let E : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ Sym2.map f e ∈ E'
    have hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := by
      intro s hs
      refine hE'.cliqueFree_deleteEdges (s.map f) ⟨?_, by simpa using hs.card_eq⟩
      intro a' ha' b' hb' hne'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha')
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb')
      have hab_ne : a ≠ b := fun h ↦ hne' (congrArg f h)
      have hadj_del : (G.deleteEdges (E : Set (Sym2 V))).Adj a b := hs.isClique ha hb hab_ne
      rw [deleteEdges_adj, Finset.mem_coe] at hadj_del
      rw [deleteEdges_adj, Finset.mem_coe, map_adj]
      refine ⟨⟨a, b, hadj_del.1, rfl, rfl⟩, fun hmem' ↦ hadj_del.2 ?_⟩
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj_del.1, hmem'⟩
    have hle_card : #E ≤ #E' :=
      Finset.card_le_card_of_injOn (Sym2.map f)
        (fun _ he ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Sym2.map.injective f.injective h)
    calc G.minTriangleHitting ≤ #E := minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf
      _ ≤ #E' := hle_card
      _ = (G.map f).minTriangleHitting := hcard'

/-- Graph isomorphisms preserve the minimum triangle hitting number `τ₃(G)`. -/
theorem minTriangleHitting_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.minTriangleHitting = H.minTriangleHitting := by
  classical
  rw [← minTriangleHitting_map G e.toEquiv.toEmbedding]
  exact minTriangleHitting_eq_of_eq (map_toEmbedding_eq_self e)

end TriangleHitting

/-! ### 2. Basic packing--hitting duality inequalities -/

section DualityBounds

/-- Any edge-disjoint triangle family `𝒯` in `G` has cardinality at most `#E` whenever deleting
`E` destroys all triangles of `G`. -/
theorem IsEdgeDisjointTriangleFamily.card_le_card_of_cliqueFree_deleteEdges {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) {E : Finset (Sym2 V)}
    (hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3) :
    #𝒯 ≤ #E := by
  have hex : ∀ s ∈ 𝒯, ∃ e ∈ E, ∃ u v : V, u ≠ v ∧ u ∈ s ∧ v ∈ s ∧ e = s(u, v) := by
    intro s hs
    have hs3 := h𝒯.isNClique hs
    have hnot : ¬ (G.deleteEdges (E : Set (Sym2 V))).IsClique (s : Set V) :=
      fun hcl ↦ hcf s ⟨hcl, hs3.card_eq⟩
    rw [IsClique, Set.Pairwise] at hnot
    push Not at hnot
    obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hnot
    have hadj : G.Adj u v := hs3.isClique hu hv huv
    rw [deleteEdges_adj, Finset.mem_coe, not_and, not_not] at hnadj
    exact ⟨s(u, v), hnadj hadj, u, v, huv, hu, hv, rfl⟩
  choose φ hφ_mem hφ_verts using fun (x : {s // s ∈ 𝒯}) ↦ hex x.val x.property
  have hinj : Function.Injective φ := by
    intro x y hEq
    by_contra hne
    have hne_val : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨u₁, v₁, huv₁, hu₁, hv₁, hφ₁⟩ := hφ_verts x
    obtain ⟨u₂, v₂, _, hu₂, hv₂, hφ₂⟩ := hφ_verts y
    have hsym : (s(u₁, v₁) : Sym2 V) = s(u₂, v₂) := hφ₁.symm.trans (hEq.trans hφ₂)
    have hsub : ({u₁, v₁} : Finset V) ⊆ x.val ∩ y.val := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · refine Finset.mem_inter.mpr ⟨hu₁, ?_⟩
        have hm : w ∈ (s(u₂, v₂) : Sym2 V) := hsym ▸ Sym2.mem_mk_left w v₁
        rcases Sym2.mem_iff.mp hm with rfl | rfl <;> assumption
      · rw [Finset.mem_singleton.mp hw']
        refine Finset.mem_inter.mpr ⟨hv₁, ?_⟩
        have hm : v₁ ∈ (s(u₂, v₂) : Sym2 V) := hsym ▸ Sym2.mem_mk_right u₁ v₁
        rcases Sym2.mem_iff.mp hm with rfl | rfl <;> assumption
    have hle1 := h𝒯.card_inter_le_one x.property y.property hne_val
    have hge2 : 2 ≤ #(x.val ∩ y.val) := (Finset.card_pair huv₁).symm ▸ Finset.card_le_card hsub
    omega
  rw [← Finset.card_attach]
  exact Finset.card_le_card_of_injOn φ (fun x _ ↦ Finset.mem_coe.mpr (hφ_mem x))
    (fun _ _ _ _ h ↦ hinj h)

/-- **Lower packing--hitting bound**: in every finite simple graph `G`,
`G.maxEdgeDisjointTriangles ≤ G.minTriangleHitting`. -/
theorem maxEdgeDisjointTriangles_le_minTriangleHitting {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEdgeDisjointTriangles ≤ G.minTriangleHitting := by
  obtain ⟨𝒯, h𝒯, hcard𝒯⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  obtain ⟨E, hE, hcardE⟩ := G.exists_isTriangleHitting_card_eq_minTriangleHitting
  rw [← hcard𝒯, ← hcardE]
  exact h𝒯.card_le_card_of_cliqueFree_deleteEdges hE.cliqueFree_deleteEdges

/-- **Upper packing--hitting bound**: in every finite simple graph `G`,
`G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles`. -/
theorem minTriangleHitting_le_three_mul_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles := by
  obtain ⟨𝒯, h𝒯, hcard𝒯⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  let E : Finset (Sym2 V) := 𝒯.biUnion fun s ↦ s.sym2 ∩ G.edgeFinset
  have hcard_le : #E ≤ 3 * #𝒯 := by
    have hper : ∀ s ∈ 𝒯, #(s.sym2 ∩ G.edgeFinset) ≤ 3 := by
      intro s hs
      obtain ⟨a, b, c, _, _, _, rfl⟩ := is3Clique_iff.mp (h𝒯.isNClique hs)
      have hsub : ({a, b, c} : Finset V).sym2 ∩ G.edgeFinset ⊆ {s(a, b), s(a, c), s(b, c)} := by
        intro e he
        obtain ⟨hes, heG⟩ := Finset.mem_inter.mp he
        have hadj := G.mem_edgeFinset.mp heG
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := hadj.ne
        have hx : x ∈ ({a, b, c} : Finset V) :=
          (Finset.mem_sym2_iff.mp hes) x (Sym2.mem_mk_left _ _)
        have hy : y ∈ ({a, b, c} : Finset V) :=
          (Finset.mem_sym2_iff.mp hes) y (Sym2.mem_mk_right _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim
          | exact Or.inl rfl
          | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr Sym2.eq_swap)
      have h3 : #({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      exact (Finset.card_le_card hsub).trans h3
    calc #E ≤ ∑ s ∈ 𝒯, #(s.sym2 ∩ G.edgeFinset) := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ 𝒯, 3 := Finset.sum_le_sum hper
      _ = 3 * #𝒯 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := by
    intro t ht
    have htG : G.IsNClique 3 t := ht.mono (G.deleteEdges_le _)
    have hdisj : ∀ s ∈ 𝒯, #(t ∩ s) ≤ 1 := by
      intro s hs
      by_contra! hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      have hxt := (Finset.mem_inter.mp hx).1
      have hxs := (Finset.mem_inter.mp hx).2
      have hyt := (Finset.mem_inter.mp hy).1
      have hys := (Finset.mem_inter.mp hy).2
      have hadj_del := ht.isClique hxt hyt hxy
      rw [deleteEdges_adj, Finset.mem_coe] at hadj_del
      refine hadj_del.2 (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.mem_sym2_iff.mpr fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · exact G.mem_edgeFinset.mpr hadj_del.1
    have ht_not : t ∉ 𝒯 := by
      intro ht_mem
      obtain ⟨a, b, c, _, _, _, heq⟩ := is3Clique_iff.mp htG
      have hle := hdisj t ht_mem
      rw [Finset.inter_self, htG.card_eq] at hle
      omega
    have hins : G.IsEdgeDisjointTriangleFamily (insert t 𝒯) := by
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact htG
        · exact h𝒯.isNClique hs'
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu' <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
        · exact (huv rfl).elim
        · exact hdisj v hv'
        · rw [Finset.inter_comm]; exact hdisj u hu'
        · exact h𝒯.card_inter_le_one hu' hv' huv
    have hle_max := hins.card_le_maxEdgeDisjointTriangles
    rw [Finset.card_insert_of_notMem ht_not, hcard𝒯] at hle_max
    omega
  calc G.minTriangleHitting ≤ #E := minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf
    _ ≤ 3 * #𝒯 := hcard_le
    _ = 3 * G.maxEdgeDisjointTriangles := by rw [hcard𝒯]

/-- When all triangles of `G` are pairwise edge-disjoint (`G.EdgeDisjointTriangles`), the minimum
triangle hitting number equals `G.maxEdgeDisjointTriangles`. -/
theorem minTriangleHitting_eq_maxEdgeDisjointTriangles_of_edgeDisjointTriangles {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hed : G.EdgeDisjointTriangles) :
    G.minTriangleHitting = G.maxEdgeDisjointTriangles := by
  refine le_antisymm ?_ G.maxEdgeDisjointTriangles_le_minTriangleHitting
  have hex : ∀ s ∈ G.cliqueFinset 3, ∃ e ∈ G.edgeFinset, e ∈ s.sym2 := by
    intro s hs
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    refine ⟨s(a, b), G.mem_edgeFinset.mpr hab, Finset.mem_sym2_iff.mpr fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  choose φ hφ_edge hφ_sym using fun (x : {s // s ∈ G.cliqueFinset 3}) ↦ hex x.val x.property
  let E : Finset (Sym2 V) := (G.cliqueFinset 3).attach.image φ
  have hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := by
    intro s hs
    have hsG : s ∈ G.cliqueFinset 3 :=
      mem_cliqueFinset_iff.mpr (hs.mono (G.deleteEdges_le _))
    obtain ⟨e, heE, he_edge, he_sym⟩ : ∃ e ∈ E, e ∈ G.edgeFinset ∧ e ∈ s.sym2 :=
      ⟨φ ⟨s, hsG⟩, Finset.mem_image_of_mem φ (Finset.mem_attach _ ⟨s, hsG⟩),
        hφ_edge ⟨s, hsG⟩, hφ_sym ⟨s, hsG⟩⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (G.mem_edgeFinset.mp he_edge).ne
    have hu : u ∈ s := (Finset.mem_sym2_iff.mp he_sym) u (Sym2.mem_mk_left _ _)
    have hv : v ∈ s := (Finset.mem_sym2_iff.mp he_sym) v (Sym2.mem_mk_right _ _)
    have hadj_del := hs.isClique hu hv huv
    rw [deleteEdges_adj, Finset.mem_coe] at hadj_del
    exact hadj_del.2 heE
  rw [G.maxEdgeDisjointTriangles_eq_triangleCount_iff.mpr hed, triangleCount_def]
  calc G.minTriangleHitting ≤ #E := minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf
    _ ≤ #(G.cliqueFinset 3).attach := Finset.card_image_le
    _ = #(G.cliqueFinset 3) := Finset.card_attach

/-- If `H ≤ G` is a triangle-free spanning subgraph of `G`, then
`G.minTriangleHitting ≤ #G.edgeFinset - #H.edgeFinset`. -/
theorem minTriangleHitting_le_card_of_cliqueFree_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hH : H.CliqueFree 3) :
    G.minTriangleHitting ≤ #G.edgeFinset - #H.edgeFinset := by
  let E : Finset (Sym2 V) := G.edgeFinset \ H.edgeFinset
  have hdel : G.deleteEdges (E : Set (Sym2 V)) = H := by
    rw [Finset.coe_sdiff, G.coe_edgeFinset, H.coe_edgeFinset]
    exact G.deleteEdges_sdiff_eq_of_le hHG
  have hcf : (G.deleteEdges (E : Set (Sym2 V))).CliqueFree 3 := hdel ▸ hH
  calc G.minTriangleHitting ≤ #E := minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf
    _ = #G.edgeFinset - #H.edgeFinset := Finset.card_sdiff_of_subset (edgeFinset_mono hHG)

/-- If `H ≤ G` is a bipartite spanning subgraph of `G`, then
`G.minTriangleHitting ≤ #G.edgeFinset - #H.edgeFinset`. -/
theorem minTriangleHitting_le_card_sdiff_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hH : H.IsBipartite) :
    G.minTriangleHitting ≤ #G.edgeFinset - #H.edgeFinset :=
  minTriangleHitting_le_card_of_cliqueFree_sdiff hHG (hH.cliqueFree (by decide))

end DualityBounds

/-! ### 3. Tuza's conjecture and unconditional proof for `|V| ≤ 4` -/

section TuzaConjecture

/-- A finite simple graph `G` *satisfies Tuza's bound* if
`G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles`. -/
def SatisfiesTuzaBound {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Prop :=
  G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles

/-- Definitional expansion of `SimpleGraph.SatisfiesTuzaBound`. -/
theorem satisfiesTuzaBound_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.SatisfiesTuzaBound = (G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles) :=
  rfl

/-- Equivalence unfolding `SimpleGraph.SatisfiesTuzaBound`. -/
@[simp, grind =]
theorem satisfiesTuzaBound_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.SatisfiesTuzaBound ↔ G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles :=
  Iff.rfl

/-- Decidability of `SimpleGraph.SatisfiesTuzaBound`. -/
instance instDecidableSatisfiesTuzaBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable G.SatisfiesTuzaBound :=
  Nat.decLe G.minTriangleHitting (2 * G.maxEdgeDisjointTriangles)

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesTuzaBound`. -/
theorem Iso.satisfiesTuzaBound_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.SatisfiesTuzaBound ↔ H.SatisfiesTuzaBound := by
  simp only [SatisfiesTuzaBound, minTriangleHitting_congr e, maxEdgeDisjointTriangles_eq_of_iso e]

/-- Every edgeless finite graph satisfies Tuza's bound. -/
theorem satisfiesTuzaBound_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).SatisfiesTuzaBound := by
  simp [SatisfiesTuzaBound]

/-- Every triangle-free finite graph satisfies Tuza's bound. -/
theorem satisfiesTuzaBound_of_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    G.SatisfiesTuzaBound := by
  rw [satisfiesTuzaBound_iff, G.minTriangleHitting_eq_zero_iff.mpr hcf]
  exact Nat.zero_le _

/-- Every finite graph whose triangles are pairwise edge-disjoint satisfies Tuza's bound. -/
theorem satisfiesTuzaBound_of_edgeDisjointTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hed : G.EdgeDisjointTriangles) :
    G.SatisfiesTuzaBound := by
  rw [satisfiesTuzaBound_iff,
    minTriangleHitting_eq_maxEdgeDisjointTriangles_of_edgeDisjointTriangles hed]
  omega

private def isoMapOfEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

/-- **Tuza's Conjecture** (Z. Tuza, *Conjecture in: Finite and Infinite Sets*, Proc. Colloq. Math.
Soc. J. Bolyai 37 (1981), p. 888; Z. Tuza, *A conjecture on triangles of graphs*, Graphs Combin.
6(4) (1990), 373–380): in every finite simple graph `G`, the minimum size of a triangle hitting
set is at most twice the maximum size of an edge-disjoint triangle packing
(`G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles`). -/
def TuzaConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesTuzaBound

/-- Definitional expansion of `SimpleGraph.TuzaConjecture`. -/
theorem tuzaConjecture_def :
    TuzaConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesTuzaBound :=
  rfl

/-- Universe-polymorphic characterization of `SimpleGraph.TuzaConjecture` over all `[Fintype V]`
vertex types in `Type u`. -/
theorem tuzaConjecture_iff.{u} :
    TuzaConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.SatisfiesTuzaBound := by
  refine ⟨fun h V _ _ G _ ↦ ?_, fun h n G _ ↦ ?_⟩
  · classical
    exact ((isoMapOfEquiv G (Fintype.equivFin V)).satisfiesTuzaBound_iff).mpr
      (h (Fintype.card V) _)
  · classical
    exact ((isoMapOfEquiv G Equiv.ulift.{u}.symm).satisfiesTuzaBound_iff).mpr
      (h (ULift.{u} (Fin n)) _)

/-- Elimination of `SimpleGraph.TuzaConjecture` to an arbitrary finite simple graph `G` in any
universe. -/
theorem TuzaConjecture.minTriangleHitting_le.{u} (h : TuzaConjecture)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minTriangleHitting ≤ 2 * G.maxEdgeDisjointTriangles :=
  satisfiesTuzaBound_iff.mp (tuzaConjecture_iff.{u}.mp h V G)

/-- Every graph on at most `4` vertices has `maxEdgeDisjointTriangles ≤ 1`. -/
theorem maxEdgeDisjointTriangles_le_one_of_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 4) :
    G.maxEdgeDisjointTriangles ≤ 1 := by
  obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
  rw [← hcard]
  refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
  by_contra hne
  have hs3 := (h𝒯.isNClique hs).card_eq
  have ht3 := (h𝒯.isNClique ht).card_eq
  have hunion : #(s ∪ t) ≤ 4 := (Finset.card_le_univ (s ∪ t)).trans hV
  have hinter := h𝒯.card_inter_le_one hs ht hne
  have hadd := Finset.card_union_add_card_inter s t
  omega

/-- Every graph on at most `4` vertices has `minTriangleHitting ≤ 2` (partitioning `V` into two
parts of size at most `2` deletes at most `2` internal edges to leave a bipartite graph). -/
theorem minTriangleHitting_le_two_of_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 4) :
    G.minTriangleHitting ≤ 2 := by
  by_cases hle2 : Fintype.card V ≤ 2
  · rw [G.minTriangleHitting_eq_zero_iff.mpr (G.cliqueFree_of_card_lt (by omega))]
    omega
  · by_cases h3 : Fintype.card V = 3
    · by_cases hcf : G.CliqueFree 3
      · rw [G.minTriangleHitting_eq_zero_iff.mpr hcf]; omega
      · rw [CliqueFree] at hcf; push Not at hcf
        obtain ⟨s, hs⟩ := hcf
        obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp hs
        have hcf_del : (G.deleteEdges ({s(a, b)} : Finset (Sym2 V))).CliqueFree 3 := by
          intro t ht
          have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (ht.card_eq.trans h3.symm)
          have hadj := ht.isClique (ht_univ ▸ Finset.mem_univ a) (ht_univ ▸ Finset.mem_univ b)
            hab.ne
          rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton] at hadj
          exact hadj.2 rfl
        exact (minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf_del).trans (by simp)
    · have h4 : Fintype.card V = 4 := by omega
      let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
      let E : Finset (Sym2 V) := {s(e.symm 0, e.symm 1), s(e.symm 2, e.symm 3)}
      have hcardE : #E ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hcol : (G.deleteEdges (E : Set (Sym2 V))).Colorable 2 := by
        refine ⟨Coloring.mk (fun v ↦ if (e v).val < 2 then (0 : Fin 2) else 1) ?_⟩
        intro u v huv hc
        rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at huv
        have hne_fin : e u ≠ e v := e.injective.ne huv.1.ne
        by_cases hu : (e u).val < 2 <;> by_cases hv : (e v).val < 2
        · have hpair : (s(u, v) : Sym2 V) = s(e.symm 0, e.symm 1) := by
            have hu01 : e u = 0 ∨ e u = 1 := by omega
            have hv01 : e v = 0 ∨ e v = 1 := by omega
            rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2
            · exact (hne_fin (h1.trans h2.symm)).elim
            · rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, h1, h2]
            · rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, h1, h2, Sym2.eq_swap]
            · exact (hne_fin (h1.trans h2.symm)).elim
          exact huv.2 (Or.inl hpair)
        · simp [hu, hv] at hc
        · simp [hu, hv] at hc
        · have hpair : (s(u, v) : Sym2 V) = s(e.symm 2, e.symm 3) := by
            have hu23 : e u = 2 ∨ e u = 3 := by omega
            have hv23 : e v = 2 ∨ e v = 3 := by omega
            rcases hu23 with h1 | h1 <;> rcases hv23 with h2 | h2
            · exact (hne_fin (h1.trans h2.symm)).elim
            · rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, h1, h2]
            · rw [← e.symm_apply_apply u, ← e.symm_apply_apply v, h1, h2, Sym2.eq_swap]
            · exact (hne_fin (h1.trans h2.symm)).elim
          exact huv.2 (Or.inr hpair)
      exact (minTriangleHitting_le_card_of_cliqueFree_deleteEdges
        (hcol.cliqueFree (by decide))).trans hcardE

/-- Every finite simple graph on at most `4` vertices satisfies Tuza's bound unconditionally. -/
theorem satisfiesTuzaBound_of_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 4) :
    G.SatisfiesTuzaBound := by
  by_cases hcf : G.CliqueFree 3
  · exact satisfiesTuzaBound_of_cliqueFree hcf
  · rw [satisfiesTuzaBound_iff]
    have hpos : 1 ≤ G.maxEdgeDisjointTriangles := by
      have hne : G.maxEdgeDisjointTriangles ≠ 0 :=
        mt G.maxEdgeDisjointTriangles_eq_zero_iff.mp hcf
      omega
    have hle2 := G.minTriangleHitting_le_two_of_card_le_four hV
    omega

end TuzaConjecture

/-! ### 4. Zykov complete-multipartite maximization & Nordhaus--Stewart--Bollobás bound -/

section NordhausStewartBollobas

/-- A simple graph `H` on `V` is complete multipartite if and only if it arises as
`SimpleGraph.comap p (⊤ : SimpleGraph V)` for some vertex part assignment `p : V → V`. -/
theorem isCompleteMultipartite_iff_exists_comap_top {V : Type*} (H : SimpleGraph V) :
    H.IsCompleteMultipartite ↔ ∃ p : V → V, H = SimpleGraph.comap p (⊤ : SimpleGraph V) := by
  refine ⟨fun h ↦ ⟨fun v ↦ (Quotient.mk h.setoid v).out, ?_⟩, ?_⟩
  · ext u v
    simp only [comap_adj, top_adj, ne_eq, Quotient.out_inj, Quotient.eq]
    change H.Adj u v ↔ ¬ ¬ H.Adj u v
    exact not_not.symm
  · rintro ⟨p, rfl⟩
    exact isCompleteMultipartite_comap_top p

private lemma card_image_le_of_eq_imp_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) {f : α → β} {g : α → γ}
    (hfg : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    #(s.image g) ≤ #(s.image f) := by
  choose φ hφ_mem hφ_eq using fun (c : {c // c ∈ s.image g}) ↦ Finset.mem_image.mp c.property
  rw [← Finset.card_attach]
  exact Finset.card_le_card_of_injOn (fun c ↦ f (φ c))
    (fun c _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem f (hφ_mem c)))
    (fun c₁ _ c₂ _ hEq ↦ Subtype.ext (by
      rw [← hφ_eq c₁, ← hφ_eq c₂]
      exact hfg (φ c₁) (hφ_mem c₁) (φ c₂) (hφ_mem c₂) hEq))

private lemma neighborFinset_eq_of_neighborSet_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {x y : V}
    (h : H.neighborSet x = H.neighborSet y) :
    H.neighborFinset x = H.neighborFinset y := by
  ext z
  simp only [mem_neighborFinset, ← mem_neighborSet, h]

private lemma isIndepTwinSet_filter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.IsIndepTwinSet (Finset.univ.filter fun x ↦ H.neighborFinset x = H.neighborFinset v) v := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, fun x hx ↦ ?_⟩
  have hEq := (Finset.mem_filter.mp hx).2
  ext y
  simp only [mem_neighborSet, ← mem_neighborFinset, hEq]

/-- **Zykov complete-multipartite maximization theorem**: for every finite simple graph `G` on `V`
and every clique-linear objective `(d, w, c)`, there exists a part map `p : V → V` such that
`H = SimpleGraph.comap p (⊤ : SimpleGraph V)` satisfies
`G.cliqueLinearObjective d w c ≤ H.cliqueLinearObjective d w c` and preserves `CliqueFree m`
for every `m : ℕ`. -/
theorem exists_comap_top_cliqueLinearObjective_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    ∃ p : V → V,
      G.cliqueLinearObjective d w c ≤
        (SimpleGraph.comap p (⊤ : SimpleGraph V)).cliqueLinearObjective d w c ∧
      ∀ m : ℕ, G.CliqueFree m → (SimpleGraph.comap p (⊤ : SimpleGraph V)).CliqueFree m := by
  suffices h_ind : ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #(Finset.univ.image (fun v ↦ H.neighborFinset v)) = k →
      ∃ p : V → V,
        H.cliqueLinearObjective d w c ≤
          (SimpleGraph.comap p (⊤ : SimpleGraph V)).cliqueLinearObjective d w c ∧
        ∀ m : ℕ, H.CliqueFree m → (SimpleGraph.comap p (⊤ : SimpleGraph V)).CliqueFree m from
    h_ind #(Finset.univ.image (fun v ↦ G.neighborFinset v)) G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H _ hk
    by_cases hmp : H.IsCompleteMultipartite
    · obtain ⟨p, hp⟩ := (isCompleteMultipartite_iff_exists_comap_top H).mp hmp
      refine ⟨p, ?_, fun m hm ↦ hp ▸ hm⟩
      have hEq : ∀ {G₁ G₂ : SimpleGraph V} [h₁ : DecidableRel G₁.Adj] [h₂ : DecidableRel G₂.Adj],
          G₁ = G₂ → G₁.cliqueLinearObjective d w c = G₂.cliqueLinearObjective d w c := by
        intro G₁ G₂ h₁ h₂ h12; subst h12; rw [Subsingleton.elim h₁ h₂]
      exact (hEq hp).le
    · have hex : ∃ a b : V, ¬ H.Adj a b ∧ H.neighborFinset a ≠ H.neighborFinset b := by
        by_contra! hall
        refine hmp ⟨fun u v z huv hvz huz ↦ hvz ?_⟩
        have hnb := hall u v huv
        exact (H.mem_neighborFinset v z).mp (hnb ▸ (H.mem_neighborFinset u z).mpr huz)
      obtain ⟨a, b, hnadj, hne_nb⟩ := hex
      let A : Finset V := Finset.univ.filter fun x ↦ H.neighborFinset x = H.neighborFinset a
      let B : Finset V := Finset.univ.filter fun x ↦ H.neighborFinset x = H.neighborFinset b
      have hA : H.IsIndepTwinSet A a := isIndepTwinSet_filter_neighborFinset H a
      have hB : H.IsIndepTwinSet B b := isIndepTwinSet_filter_neighborFinset H b
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        hne_nb (((Finset.mem_filter.mp hxA).2).symm.trans (Finset.mem_filter.mp hxB).2)
      let H' : SimpleGraph V := H.symmetrizeTwinPair d w A B a b
      have hobj : H.cliqueLinearObjective d w c ≤ H'.cliqueLinearObjective d w c :=
        cliqueLinearObjective_le_symmetrizeTwinPair hA hB hnadj
      have hunion : H'.IsIndepTwinSet (A ∪ B) a :=
        isIndepTwinSet_union_symmetrizeTwinPair d w hA hB hdisj
      have hcompat : ∀ x y : V, H.neighborFinset x = H.neighborFinset y →
          H'.neighborFinset x = H'.neighborFinset y := by
        intro x y hxy
        by_cases hxAB : x ∈ A ∪ B
        · have hyAB : y ∈ A ∪ B := by
            rcases Finset.mem_union.mp hxAB with hxA | hxB
            · exact Finset.mem_union_left B (Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, hxy.symm.trans (Finset.mem_filter.mp hxA).2⟩)
            · exact Finset.mem_union_right A (Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, hxy.symm.trans (Finset.mem_filter.mp hxB).2⟩)
          exact neighborFinset_eq_of_neighborSet_eq H'
            ((hunion.neighborSet_eq hxAB).trans (hunion.neighborSet_eq hyAB).symm)
        · let T : Finset V := Finset.univ.filter fun z ↦ H.neighborFinset z = H.neighborFinset x
          have hT : H.IsIndepTwinSet T x := isIndepTwinSet_filter_neighborFinset H x
          have hdisjT : Disjoint T (A ∪ B) := by
            refine Finset.disjoint_left.mpr fun z hzT hzAB ↦ hxAB ?_
            have hzx := (Finset.mem_filter.mp hzT).2
            rcases Finset.mem_union.mp hzAB with hzA | hzB
            · exact Finset.mem_union_left B (Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, hzx.symm.trans (Finset.mem_filter.mp hzA).2⟩)
            · exact Finset.mem_union_right A (Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, hzx.symm.trans (Finset.mem_filter.mp hzB).2⟩)
          have hT' : H'.IsIndepTwinSet T x :=
            isIndepTwinSet_symmetrizeTwinPair_of_disjoint d w hT hdisjT
          have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm⟩
          exact neighborFinset_eq_of_neighborSet_eq H' (hT'.neighborSet_eq hyT).symm
      let S : Finset V := Finset.univ \ B
      have haS : a ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ a, Finset.disjoint_left.mp hdisj hA.mem⟩
      have himg_eq : Finset.univ.image (fun v ↦ H'.neighborFinset v) =
          S.image (fun v ↦ H'.neighborFinset v) := by
        refine le_antisymm (fun N hN ↦ ?_) (Finset.image_subset_image (Finset.subset_univ S))
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hN
        by_cases hvB : v ∈ B
        · have hvEq : H'.neighborFinset v = H'.neighborFinset a :=
            neighborFinset_eq_of_neighborSet_eq H'
              (hunion.neighborSet_eq (Finset.mem_union_right A hvB))
          exact hvEq ▸ Finset.mem_image_of_mem (fun v ↦ H'.neighborFinset v) haS
        · exact Finset.mem_image_of_mem (fun v ↦ H'.neighborFinset v)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)
      have hssub : S.image (fun v ↦ H.neighborFinset v) ⊂
          Finset.univ.image (fun v ↦ H.neighborFinset v) := by
        rw [Finset.ssubset_iff_of_subset (Finset.image_subset_image (Finset.subset_univ S))]
        refine ⟨H.neighborFinset b,
          Finset.mem_image_of_mem (fun v ↦ H.neighborFinset v) (Finset.mem_univ b), ?_⟩
        intro hmem
        obtain ⟨x, hxS, hxb⟩ := Finset.mem_image.mp hmem
        exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩)
      have hlt : #(Finset.univ.image (fun v ↦ H'.neighborFinset v)) < k := by
        rw [← hk, himg_eq]
        exact (card_image_le_of_eq_imp_eq S fun x _ y _ hxy ↦ hcompat x y hxy).trans_lt
          (Finset.card_lt_card hssub)
      obtain ⟨p, hp_obj, hp_cf⟩ :=
        ih #(Finset.univ.image (fun v ↦ H'.neighborFinset v)) hlt H' rfl
      exact ⟨p, hobj.trans hp_obj,
        fun m hm ↦ hp_cf m (hm.symmetrizeTwinPair d w A B a b)⟩

/-- `IsCompleteMultipartite` form of `SimpleGraph.exists_comap_top_cliqueLinearObjective_le`. -/
theorem exists_isCompleteMultipartite_cliqueLinearObjective_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.IsCompleteMultipartite ∧
      G.cliqueLinearObjective d w c ≤ H.cliqueLinearObjective d w c ∧
      ∀ m : ℕ, G.CliqueFree m → H.CliqueFree m := by
  obtain ⟨p, hobj, hcf⟩ := exists_comap_top_cliqueLinearObjective_le G d w c
  exact ⟨SimpleGraph.comap p (⊤ : SimpleGraph V), inferInstance,
    isCompleteMultipartite_comap_top p, hobj, hcf⟩

private lemma nordhaus_stewart_bollobas_comap_top_int {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → V) :
    (Fintype.card V : ℤ) *
        (4 * (#(SimpleGraph.comap p (⊤ : SimpleGraph V)).edgeFinset : ℤ) -
          (Fintype.card V : ℤ) ^ 2) ≤
      9 * ((SimpleGraph.comap p (⊤ : SimpleGraph V)).triangleCount : ℤ) := by
  let H := SimpleGraph.comap p (⊤ : SimpleGraph V)
  set n : ℤ := (Fintype.card V : ℤ)
  set e : ℤ := (#H.edgeFinset : ℤ)
  set t : ℤ := (H.triangleCount : ℤ)
  have ht_nonneg : 0 ≤ t := Int.natCast_nonneg _
  by_cases hV : Fintype.card V = 0
  · have hn0 : n = 0 := by simp [n, hV]
    rw [hn0]; linarith
  have hn_pos : 0 < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hV)
  by_cases h4e : 4 * e ≤ n ^ 2
  · nlinarith
  push Not at h4e
  by_cases h3e : n ^ 2 ≤ 3 * e
  · have hmm := card_cliqueFinset_three_ge_of_edges H
    have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [← H.triangleCount_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmm
    have hmul : 3 * (#H.edgeFinset : ℝ) *
        (4 * (#H.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
        9 * (Fintype.card V : ℝ) * (H.triangleCount : ℝ) := by linarith
    have h3eR : (Fintype.card V : ℝ) ^ 2 ≤ 3 * (#H.edgeFinset : ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr h3e
      push_cast [n, e] at h
      exact h
    have h4eR : 0 ≤ 4 * (#H.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2 := by
      have h := (Int.cast_lt (R := ℝ)).mpr h4e
      push_cast [n, e] at h
      linarith
    have hlow : (Fintype.card V : ℝ) ^ 2 *
        (4 * (#H.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
        3 * (#H.edgeFinset : ℝ) *
          (4 * (#H.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h3eR h4eR
    have hreal : (Fintype.card V : ℝ) *
        (4 * (#H.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
        9 * (H.triangleCount : ℝ) := by nlinarith
    refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast [n, e, t]
    exact hreal
  · push Not at h3e
    have _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
    obtain ⟨l, hl⟩ := exists_max_fiberCard p
    set r : ℤ := (fiberCard p l : ℤ)
    have hr_nonneg : 0 ≤ r := Int.natCast_nonneg _
    have hr_le_card : fiberCard p l ≤ Fintype.card V := Finset.card_le_univ _
    have hdeg_le : Fintype.card V * (Fintype.card V - fiberCard p l) ≤ 2 * #H.edgeFinset := by
      rw [← H.sum_degrees_eq_twice_card_edges]
      calc Fintype.card V * (Fintype.card V - fiberCard p l)
          = ∑ _v : V, (Fintype.card V - fiberCard p l) := by simp
        _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum fun v _ ↦ by
            rw [degree_comap_top p v]
            exact Nat.sub_le_sub_left (hl (p v)) _
    have h2e_ge : n * (n - r) ≤ 2 * e := by
      have hcast : ((Fintype.card V * (Fintype.card V - fiberCard p l) : ℕ) : ℤ) ≤
          ((2 * #H.edgeFinset : ℕ) : ℤ) := Int.ofNat_le.mpr hdeg_le
      rw [Nat.cast_mul, Nat.cast_sub hr_le_card, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    have hn_le_3r : n ≤ 3 * r := by nlinarith
    have hpoly : r * (e - r * (n - r)) ≤ t := by
      simpa only [n, e, t, r, H, triangleCount_def] using comap_top_poly_le p l
    have hid : n ^ 2 * (9 * r * (e - r * (n - r)) - n * (4 * e - n ^ 2)) =
        (4 * e - n ^ 2) * (3 * r - n) ^ 3 + (n ^ 2 - 3 * e) * (9 * r * (n - 2 * r) ^ 2) := by
      ring
    have hrhs_nonneg :
        0 ≤ (4 * e - n ^ 2) * (3 * r - n) ^ 3 +
          (n ^ 2 - 3 * e) * (9 * r * (n - 2 * r) ^ 2) := by
      have hA : 0 ≤ 4 * e - n ^ 2 := by linarith
      have hB : 0 ≤ n ^ 2 - 3 * e := by linarith
      have hC : 0 ≤ 3 * r - n := by linarith
      positivity
    nlinarith

/-- **Nordhaus--Stewart--Bollobás universal triangle lower bound (integer form)**
(E. A. Nordhaus and B. M. Stewart, *Triangles in an ordinary graph*, Canad. J. Math. 15 (1963),
33–41; B. Bollobás, *Extremal Graph Theory*, Academic Press (1978), Ch. VI): every finite simple
graph `G` on `n = Fintype.card V` vertices with `e = #G.edgeFinset` edges and `t = G.triangleCount`
triangles satisfies `n * (4 * e - n ^ 2) ≤ 9 * t`. -/
theorem nordhaus_stewart_bollobas_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℤ) * (4 * (#G.edgeFinset : ℤ) - (Fintype.card V : ℤ) ^ 2) ≤
      9 * (G.triangleCount : ℤ) := by
  let w : ℕ → ℝ := fun k ↦
    if k = 2 then 4 * (Fintype.card V : ℝ) else if k = 3 then -9 else 0
  have heval : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.cliqueLinearObjective 4 w 0 =
        4 * (Fintype.card V : ℝ) * (#K.edgeFinset : ℝ) - 9 * (K.triangleCount : ℝ) := by
    intro K _
    rw [cliqueLinearObjective_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, w]
    rw [← K.card_edgeFinset_eq_card_cliqueFinset_two, ← K.triangleCount_def]
    norm_num
    ring
  obtain ⟨p, hobj, -⟩ := exists_comap_top_cliqueLinearObjective_le G 4 w 0
  rw [heval G, heval (SimpleGraph.comap p (⊤ : SimpleGraph V))] at hobj
  have hobj_int :
      4 * (Fintype.card V : ℤ) * (#G.edgeFinset : ℤ) - 9 * (G.triangleCount : ℤ) ≤
      4 * (Fintype.card V : ℤ) *
        (#(SimpleGraph.comap p (⊤ : SimpleGraph V)).edgeFinset : ℤ) -
        9 * ((SimpleGraph.comap p (⊤ : SimpleGraph V)).triangleCount : ℤ) := by
    exact_mod_cast hobj
  have hmp := nordhaus_stewart_bollobas_comap_top_int p
  linarith

/-- **Nordhaus--Stewart--Bollobás universal triangle lower bound (natural-number form)**:
every finite simple graph `G` satisfies
`4 * Fintype.card V * #G.edgeFinset ≤ Fintype.card V ^ 3 + 9 * G.triangleCount`. -/
theorem nordhaus_stewart_bollobas_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * Fintype.card V * #G.edgeFinset ≤ Fintype.card V ^ 3 + 9 * G.triangleCount := by
  have hint := nordhaus_stewart_bollobas_int G
  have hle : ((4 * Fintype.card V * #G.edgeFinset : ℕ) : ℤ) ≤
      ((Fintype.card V ^ 3 + 9 * G.triangleCount : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Int.ofNat_le.mp hle

/-- **Nordhaus--Stewart--Bollobás universal triangle lower bound (real form)**:
every finite simple graph `G` satisfies
`((Fintype.card V : ℝ) / 9) * (4 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
  (G.triangleCount : ℝ)`. -/
theorem nordhaus_stewart_bollobas {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) / 9) * (4 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
      (G.triangleCount : ℝ) := by
  have hreal : (Fintype.card V : ℝ) *
      (4 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2) ≤
      9 * (G.triangleCount : ℝ) := by
    exact_mod_cast nordhaus_stewart_bollobas_int G
  linarith

end NordhausStewartBollobas

/-! ### 5. Concrete `[Nontrivial]` evaluations and tightness witnesses -/

section Witnesses

/-- `K₃` on `Fin 3` has exactly `1` triangle. -/
theorem triangleCount_top_fin_three : (⊤ : SimpleGraph (Fin 3)).triangleCount = 1 := by
  rw [triangleCount_def]
  decide

/-- `K₃` on `Fin 3` has `maxEdgeDisjointTriangles = 1`. -/
theorem maxEdgeDisjointTriangles_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles = 1 := by
  refine le_antisymm
    (maxEdgeDisjointTriangles_le_one_of_card_le_four _ (by decide)) ?_
  have h3 : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
    ⟨fun _ _ _ _ hne ↦ hne, by decide⟩
  simpa using (((⊤ : SimpleGraph (Fin 3)).isEdgeDisjointTriangleFamily_singleton_iff
    Finset.univ).mpr h3).card_le_maxEdgeDisjointTriangles

/-- `K₃` on `Fin 3` has `minTriangleHitting = 1`. -/
theorem minTriangleHitting_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).minTriangleHitting = 1 := by
  refine le_antisymm ?_ ?_
  · have hcf : ((⊤ : SimpleGraph (Fin 3)).deleteEdges
        ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3)))).CliqueFree 3 := by
      intro t ht
      have huniv : t = Finset.univ := Finset.eq_univ_of_card t (ht.card_eq.trans (by decide))
      have hadj := ht.isClique (huniv ▸ Finset.mem_univ (0 : Fin 3))
        (huniv ▸ Finset.mem_univ (1 : Fin 3)) (by decide)
      rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton] at hadj
      exact hadj.2 rfl
    exact (minTriangleHitting_le_card_of_cliqueFree_deleteEdges hcf).trans (by simp)
  · rw [← maxEdgeDisjointTriangles_top_fin_three]
    exact (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles_le_minTriangleHitting

/-- Tightness of the Nordhaus--Stewart--Bollobás bound on `[Nontrivial]` `Fin 3` (`K₃`):
`3 * (4 * 3 - 3 ^ 2) = 9 = 9 * 1`. -/
theorem nordhaus_stewart_bollobas_top_fin_three_eq :
    Nontrivial (Fin 3) ∧
      (Fintype.card (Fin 3) : ℤ) *
          (4 * (#(⊤ : SimpleGraph (Fin 3)).edgeFinset : ℤ) - (Fintype.card (Fin 3) : ℤ) ^ 2) =
        9 * ((⊤ : SimpleGraph (Fin 3)).triangleCount : ℤ) := by
  refine ⟨inferInstance, ?_⟩
  have he : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  rw [he, triangleCount_top_fin_three, Fintype.card_fin]
  norm_num

/-- `K₄` on `Fin 4` has `maxEdgeDisjointTriangles = 1`. -/
theorem maxEdgeDisjointTriangles_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 := by
  refine le_antisymm
    (maxEdgeDisjointTriangles_le_one_of_card_le_four _ (by decide)) ?_
  have h3 : (⊤ : SimpleGraph (Fin 4)).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) :=
    ⟨fun _ _ _ _ hne ↦ hne, by decide⟩
  simpa using (((⊤ : SimpleGraph (Fin 4)).isEdgeDisjointTriangleFamily_singleton_iff
    {0, 1, 2}).mpr h3).card_le_maxEdgeDisjointTriangles

/-- `K₄` on `Fin 4` has `minTriangleHitting = 2`. -/
theorem minTriangleHitting_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).minTriangleHitting = 2 := by
  refine le_antisymm (minTriangleHitting_le_two_of_card_le_four _ (by decide)) ?_
  obtain ⟨E, hE, hcard⟩ :=
    (⊤ : SimpleGraph (Fin 4)).exists_isTriangleHitting_card_eq_minTriangleHitting
  rw [← hcard]
  let _ : DecidablePred (· ∈ (E : Set (Sym2 (Fin 4)))) :=
    fun e ↦ decidable_of_iff (e ∈ E) Finset.mem_coe.symm
  have hmantel := mantel_card_edgeFinset_le
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges (E : Set (Sym2 (Fin 4))))
    hE.cliqueFree_deleteEdges
  have he_top : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have he_sub : E ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := (isTriangleHitting_coe_iff.mp hE).1
  have he_del :
      #((⊤ : SimpleGraph (Fin 4)).deleteEdges (E : Set (Sym2 (Fin 4)))).edgeFinset =
        #(⊤ : SimpleGraph (Fin 4)).edgeFinset - #E := by
    rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset he_sub]
  rw [he_del, he_top, Fintype.card_fin] at hmantel
  omega

/-- Tightness of Tuza's conjecture bound on `[Nontrivial]` `Fin 4` (`K₄`):
`minTriangleHitting = 2 = 2 * maxEdgeDisjointTriangles`. -/
theorem minTriangleHitting_top_fin_four_eq_two_mul :
    Nontrivial (Fin 4) ∧
      (⊤ : SimpleGraph (Fin 4)).minTriangleHitting =
        2 * (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles := by
  refine ⟨inferInstance, ?_⟩
  rw [minTriangleHitting_top_fin_four, maxEdgeDisjointTriangles_top_fin_four]

end Witnesses

end SimpleGraph
