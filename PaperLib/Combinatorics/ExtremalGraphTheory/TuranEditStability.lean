module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast

/-!
# Turán Edit-Distance Stability

This module develops a symmetric-difference edge edit-distance API for finite simple graphs and
proves colorable rebalancing, the Erdős–Frankl–Rödl (1986) clique-removal lemma, Erdős–Simonovits
stability, and `K_{r+1}`-free stability in symmetrized-difference edit-distance form relative to
Turán graphs:

1. **Symmetric-difference edit-distance API**: `mk'_mem_symmDiff_edgeFinset_iff`,
   `symmDiff_edgeFinset_eq_sdiff_of_le`, `card_symmDiff_edgeFinset_eq_zero_iff`,
   `card_symmDiff_edgeFinset_eq`, `card_symmDiff_edgeFinset_eq_of_le`,
   `deleteEdges_sup_fromEdgeSet_eq`, `card_symmDiff_edgeFinset_triangle`,
   `card_symmDiff_edgeFinset_le_sdiff_add_symmDiff`, `card_symmDiff_edgeFinset_le_of_le`,
   `card_symmDiff_edgeFinset_real_le_of_le`, `card_symmDiff_edgeFinset_map`,
   `card_symmDiff_edgeFinset_comap`, `eq_comap_turanGraph_of_iso`,
   `isBipartite_of_iso_turanGraph_two`, and `exists_iso_turanGraph_card_symmDiff_le_congr`.
2. **Colorable near-Turán rebalancing**: any `r`-colorable graph on `n ≥ 1` vertices with at least
   `(1 - 1 / r) * n² / 2 - η * n²` edges is within `(η + √(2 r η) + r / n) * n²` edge edits of a
   graph isomorphic to `turanGraph n r` (`exists_iso_turanGraph_card_symmDiff_le_of_colorable`).
3. **Erdős–Frankl–Rödl clique-removal lemma (1986)**: for any finite graph `H` with
   `H.chromaticNumber = r + 1` (`r : ℕ`) and every `ε > 0`, there exists `n₀ > 0` such that every
   `H`-free graph `G` on `n > n₀` vertices admits a `K_{r+1}`-free spanning subgraph `G' ≤ G`
   obtained by removing strictly fewer than `ε * n²` edges (`exists_cliqueFree_sub_of_free`,
   `exists_cliqueFree_sub_of_free_ge`).
4. **Erdős–Simonovits Turán edit-distance stability**: for any finite graph `F` with
   `F.chromaticNumber = r + 1` (`1 ≤ r`) and every `ε > 0`, there exist `δ > 0` and `N₀` such that
   every `F`-free graph `G` on `n ≥ N₀` vertices with at least `(1 - 1 / r - δ) * C(n, 2)` edges
   (or `(1 - 1 / r - δ) * n² / 2` edges) satisfies `#(G.edgeFinset ∆ T.edgeFinset) ≤ ε * n²` for
   some `T ≃g turanGraph n r` (`exists_iso_turanGraph_card_symmDiff_le_of_free`,
   `exists_iso_turanGraph_card_symmDiff_le_of_free_sq`).
5. **`K_{r+1}`-free Turán edit-distance stability**: quantitative polynomial stability without graph
   removal (`exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_real`) and the asymptotic
   `CliqueFree (r + 1)` corollaries (`exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree`,
   `exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_sq`).
6. **Non-vacuity and sharpness witnesses**: non-degenerate edit distance between `cycleGraph 5` and
   `turanGraph 5 2`, necessity of `F.Free` / `CliqueFree` on `⊤`, necessity of a density floor on
   `⊥`, and sharpness of the `1 - 1 / r` threshold on `turanGraph (r * (r - 1) * k) (r - 1)`.

## Main declarations

- `SimpleGraph.mk'_mem_symmDiff_edgeFinset_iff`, `SimpleGraph.symmDiff_edgeFinset_eq_sdiff_of_le`,
  `SimpleGraph.card_symmDiff_edgeFinset_eq_zero_iff`, `SimpleGraph.card_symmDiff_edgeFinset_eq`,
  `SimpleGraph.card_symmDiff_edgeFinset_eq_of_le`, `SimpleGraph.deleteEdges_sup_fromEdgeSet_eq`,
  `SimpleGraph.card_symmDiff_edgeFinset_triangle`,
  `SimpleGraph.card_symmDiff_edgeFinset_le_sdiff_add_symmDiff`,
  `SimpleGraph.card_symmDiff_edgeFinset_le_of_le`,
  `SimpleGraph.card_symmDiff_edgeFinset_real_le_of_le`,
  `SimpleGraph.card_symmDiff_edgeFinset_map`, `SimpleGraph.card_symmDiff_edgeFinset_comap`,
  `SimpleGraph.eq_comap_turanGraph_of_iso`, `SimpleGraph.isBipartite_of_iso_turanGraph_two`,
  `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_congr`.
- `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_colorable`.
- `SimpleGraph.exists_cliqueFree_sub_of_free`, `SimpleGraph.exists_cliqueFree_sub_of_free_ge`.
- `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_free`,
  `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_free_sq`.
- `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_real`,
  `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree`,
  `SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_sq`.
- `SimpleGraph.card_symmDiff_edgeFinset_cycleGraph_five_turanGraph`,
  `SimpleGraph.card_symmDiff_edgeFinset_top_turanGraph_gt`,
  `SimpleGraph.card_symmDiff_edgeFinset_bot_turanGraph_gt`,
  `SimpleGraph.card_symmDiff_edgeFinset_turanGraph_pred_gt`.

## References

* Chunmeng Liu, Changjiang Bu, *A tensor's spectral bound on the clique number*,
  arXiv:2412.19481 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset
open scoped symmDiff

/-! ### 1. Symmetric-Difference Edit-Distance API -/

section EditDistanceAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A pair `s(u, v)` belongs to `G.edgeFinset ∆ T.edgeFinset` if and only if `G` and `T` disagree
on adjacency between `u` and `v`. -/
theorem mk'_mem_symmDiff_edgeFinset_iff {G T : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel T.Adj] {u v : V} :
    s(u, v) ∈ G.edgeFinset ∆ T.edgeFinset ↔ ¬ (G.Adj u v ↔ T.Adj u v) := by
  rw [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet]
  tauto

/-- When `T` is a spanning subgraph of `G`, the symmetric difference `G.edgeFinset ∆ T.edgeFinset`
equals the deleted edge set `G.edgeFinset \ T.edgeFinset`. -/
theorem symmDiff_edgeFinset_eq_sdiff_of_le {G T : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel T.Adj] (h : T ≤ G) :
    G.edgeFinset ∆ T.edgeFinset = G.edgeFinset \ T.edgeFinset :=
  symmDiff_of_ge (edgeFinset_mono h)

/-- Two graphs on the same vertex type have edit distance `0` if and only if they are equal. -/
theorem card_symmDiff_edgeFinset_eq_zero_iff (G T : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel T.Adj] :
    #(G.edgeFinset ∆ T.edgeFinset) = 0 ↔ G = T := by
  rw [Finset.card_eq_zero, Finset.symmDiff_eq_empty, edgeFinset_inj]

/-- The symmetric-difference edit distance decomposes as the number of edge deletions plus the
number of edge additions. -/
theorem card_symmDiff_edgeFinset_eq (G T : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel T.Adj] :
    #(G.edgeFinset ∆ T.edgeFinset) =
      #(G.edgeFinset \ T.edgeFinset) + #(T.edgeFinset \ G.edgeFinset) := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- When `T ≤ G`, the symmetric-difference edit distance equals `#G.edgeFinset - #T.edgeFinset`. -/
theorem card_symmDiff_edgeFinset_eq_of_le {G T : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel T.Adj] (h : T ≤ G) :
    #(G.edgeFinset ∆ T.edgeFinset) = #G.edgeFinset - #T.edgeFinset := by
  rw [symmDiff_edgeFinset_eq_sdiff_of_le h, Finset.card_sdiff_of_subset (edgeFinset_mono h)]

/-- Explicit edit realization: `G` is obtained from `T` by deleting the edge set
`T.edgeFinset \ G.edgeFinset` and adding the edge set `G.edgeFinset \ T.edgeFinset`. -/
theorem deleteEdges_sup_fromEdgeSet_eq (G T : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel T.Adj] :
    (T.deleteEdges ((T.edgeFinset \ G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V))) ⊔
        SimpleGraph.fromEdgeSet ((G.edgeFinset \ T.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
      G := by
  ext u v
  simp only [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Finset.mem_coe, mem_edgeFinset,
    mem_edgeSet, Finset.mem_sdiff]
  constructor
  · rintro (⟨hT, hnot⟩ | ⟨⟨hG, _⟩, _⟩)
    · by_contra hnotG
      exact hnot ⟨hT, hnotG⟩
    · exact hG
  · intro hG
    by_cases hT : T.Adj u v
    · exact Or.inl ⟨hT, fun ⟨_, hnotG⟩ ↦ hnotG hG⟩
    · exact Or.inr ⟨⟨hG, hT⟩, hG.ne⟩

/-- Triangle inequality for the symmetric-difference edit distance on `SimpleGraph V`. -/
theorem card_symmDiff_edgeFinset_triangle (G T H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel T.Adj] [DecidableRel H.Adj] :
    #(G.edgeFinset ∆ H.edgeFinset) ≤
      #(G.edgeFinset ∆ T.edgeFinset) + #(T.edgeFinset ∆ H.edgeFinset) :=
  (Finset.card_le_card (symmDiff_triangle G.edgeFinset T.edgeFinset H.edgeFinset)).trans
    (Finset.card_union_le _ _)

/-- Deleting edges from `G` to reach a spanning subgraph `G' ≤ G` bounds the edit distance from `G`
to any target `T` via the triangle inequality. -/
theorem card_symmDiff_edgeFinset_le_sdiff_add_symmDiff {G G' T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel T.Adj] (hG' : G' ≤ G) :
    #(G.edgeFinset ∆ T.edgeFinset) ≤
      #(G.edgeFinset \ G'.edgeFinset) + #(G'.edgeFinset ∆ T.edgeFinset) := by
  calc #(G.edgeFinset ∆ T.edgeFinset)
      ≤ #(G.edgeFinset ∆ G'.edgeFinset) + #(G'.edgeFinset ∆ T.edgeFinset) :=
        card_symmDiff_edgeFinset_triangle G G' T
    _ = #(G.edgeFinset \ G'.edgeFinset) + #(G'.edgeFinset ∆ T.edgeFinset) := by
        rw [symmDiff_edgeFinset_eq_sdiff_of_le hG']

/-- If `G'` is a common spanning subgraph of `G` and `T`, the symmetric-difference edit distance
between `G` and `T` is bounded by
`#(G.edgeFinset \ G'.edgeFinset) + (#T.edgeFinset - #G'.edgeFinset)`. -/
theorem card_symmDiff_edgeFinset_le_of_le {G G' T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel T.Adj]
    (hG : G' ≤ G) (hT : G' ≤ T) :
    #(G.edgeFinset ∆ T.edgeFinset) ≤
      #(G.edgeFinset \ G'.edgeFinset) + (#T.edgeFinset - #G'.edgeFinset) := by
  calc #(G.edgeFinset ∆ T.edgeFinset)
      ≤ #(G.edgeFinset \ G'.edgeFinset) + #(G'.edgeFinset ∆ T.edgeFinset) :=
        card_symmDiff_edgeFinset_le_sdiff_add_symmDiff hG
    _ = #(G.edgeFinset \ G'.edgeFinset) + (#T.edgeFinset - #G'.edgeFinset) := by
        rw [symmDiff_comm, card_symmDiff_edgeFinset_eq_of_le hT]

/-- Real-valued version of `card_symmDiff_edgeFinset_le_of_le`: if `G' ≤ G` and `G' ≤ T`, then
`#(G.edgeFinset ∆ T.edgeFinset) ≤`
`2 * #(G.edgeFinset \ G'.edgeFinset) + (#T.edgeFinset - #G.edgeFinset)`. -/
theorem card_symmDiff_edgeFinset_real_le_of_le {G G' T : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel T.Adj]
    (hG : G' ≤ G) (hT : G' ≤ T) :
    (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + ((#T.edgeFinset : ℝ) - (#G.edgeFinset : ℝ)) := by
  have hle : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + ((#T.edgeFinset : ℝ) - (#G'.edgeFinset : ℝ)) := by
    have hnat := card_symmDiff_edgeFinset_le_of_le hG hT
    have hsub := Finset.card_le_card (edgeFinset_mono hT)
    have hcast : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
        ((#(G.edgeFinset \ G'.edgeFinset) + (#T.edgeFinset - #G'.edgeFinset) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [hsub] at hcast
    exact hcast
  have hGsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG
  have hGeq :
      (#G.edgeFinset : ℝ) = (#G'.edgeFinset : ℝ) + (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hGsub).symm.trans (add_comm _ _)
  linarith

/-- Symmetric-difference edit distance is preserved under mapping along a vertex embedding. -/
theorem card_symmDiff_edgeFinset_map {W : Type*} [Fintype W] [DecidableEq W]
    (f : V ↪ W) (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj] :
    #((G.map f).edgeFinset ∆ (T.map f).edgeFinset) = #(G.edgeFinset ∆ T.edgeFinset) := by
  rw [edgeFinset_map, edgeFinset_map]
  have hmap : (G.edgeFinset.map f.sym2Map) ∆ (T.edgeFinset.map f.sym2Map) =
      (G.edgeFinset ∆ T.edgeFinset).map f.sym2Map := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
      · exact ⟨a, Or.inl ⟨ha, fun haT ↦ hnot ⟨a, haT, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨ha, fun haG ↦ hnot ⟨a, haG, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦ ha.2 (f.sym2Map.injective hab ▸ hb)⟩
      · exact Or.inr ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦ ha.2 (f.sym2Map.injective hab ▸ hb)⟩
  rw [hmap, Finset.card_map]

/-- Symmetric-difference edit distance is preserved under pulling back along a vertex bijection. -/
theorem card_symmDiff_edgeFinset_comap {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj] :
    #((G.comap e).edgeFinset ∆ (T.comap e).edgeFinset) = #(G.edgeFinset ∆ T.edgeFinset) := by
  have heq (H : SimpleGraph V) [DecidableRel H.Adj] :
      (H.comap e).edgeFinset.map e.toEmbedding.sym2Map = H.edgeFinset := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    simp only [Finset.mem_map, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨y, hy, hyx⟩
      induction y using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, comap_adj] at hy
      rw [Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding, Sym2.map_mk, Sym2.eq_iff] at hyx
      rcases hyx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · exact (h1 ▸ h2 ▸ hy).symm
    · intro huv
      refine ⟨s(e.symm u, e.symm v), by simpa using huv, ?_⟩
      simp [Function.Embedding.sym2Map_apply]
  have hsd :
      ((G.comap e).edgeFinset ∆ (T.comap e).edgeFinset).map e.toEmbedding.sym2Map =
        G.edgeFinset ∆ T.edgeFinset := by
    rw [← heq G, ← heq T]
    ext x
    simp only [Finset.mem_map, Finset.mem_symmDiff]
    constructor
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦
          ha.2 (e.toEmbedding.sym2Map.injective hab ▸ hb)⟩
      · exact Or.inr ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hab⟩ ↦
          ha.2 (e.toEmbedding.sym2Map.injective hab ▸ hb)⟩
    · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
      · exact ⟨a, Or.inl ⟨ha, fun haT ↦ hnot ⟨a, haT, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨ha, fun haG ↦ hnot ⟨a, haG, rfl⟩⟩, rfl⟩
  rw [← hsd, Finset.card_map]

private lemma exists_iso_turanGraph_card_symmDiff_le_of_iso {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} [DecidableRel GA.Adj] [DecidableRel GB.Adj]
    (f : GA ≃g GB) (r k : ℕ) :
    (∃ (TA : SimpleGraph A) (_ : DecidableRel TA.Adj),
        Nonempty (TA ≃g turanGraph (Fintype.card A) r) ∧ #(GA.edgeFinset ∆ TA.edgeFinset) ≤ k) →
      (∃ (TB : SimpleGraph B) (_ : DecidableRel TB.Adj),
        Nonempty (TB ≃g turanGraph (Fintype.card B) r) ∧ #(GB.edgeFinset ∆ TB.edgeFinset) ≤ k) := by
  rintro ⟨TA, _, ⟨isoTA⟩, hle⟩
  let TB : SimpleGraph B := TA.comap f.symm
  have hTB_iso : Nonempty (TB ≃g turanGraph (Fintype.card B) r) := by
    rw [← f.card_eq]
    exact ⟨(Iso.comap f.symm.toEquiv TA).trans isoTA⟩
  have hGA_edge : (GB.comap f.toEquiv).edgeFinset = GA.edgeFinset := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    simp [f.map_adj_iff]
  have hTB_edge : (TB.comap f.toEquiv).edgeFinset = TA.edgeFinset := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, comap_adj]
    simp [TB]
  have hcard : #(GB.edgeFinset ∆ TB.edgeFinset) = #(GA.edgeFinset ∆ TA.edgeFinset) := by
    rw [← card_symmDiff_edgeFinset_comap f.toEquiv GB TB, hGA_edge, hTB_edge]
  exact ⟨TB, inferInstance, hTB_iso, hcard ▸ hle⟩

/-- Existence of a Turán graph copy within `k` symmetric-difference edits is invariant under graph
isomorphism. -/
theorem exists_iso_turanGraph_card_symmDiff_le_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (r k : ℕ) :
    (∃ (T₁ : SimpleGraph V) (_ : DecidableRel T₁.Adj),
        Nonempty (T₁ ≃g turanGraph (Fintype.card V) r) ∧ #(G₁.edgeFinset ∆ T₁.edgeFinset) ≤ k) ↔
      (∃ (T₂ : SimpleGraph W) (_ : DecidableRel T₂.Adj),
        Nonempty (T₂ ≃g turanGraph (Fintype.card W) r) ∧ #(G₂.edgeFinset ∆ T₂.edgeFinset) ≤ k) :=
  ⟨exists_iso_turanGraph_card_symmDiff_le_of_iso e r k,
    exists_iso_turanGraph_card_symmDiff_le_of_iso e.symm r k⟩

end EditDistanceAPI

/-- Any graph `T` isomorphic to `turanGraph (Fintype.card V) r` equals the pullback of
`turanGraph (Fintype.card V) r` along the underlying vertex equivalence. -/
theorem eq_comap_turanGraph_of_iso {V : Type*} [Fintype V] {T : SimpleGraph V} {r : ℕ}
    (f : T ≃g turanGraph (Fintype.card V) r) :
    T = (turanGraph (Fintype.card V) r).comap f.toEquiv := by
  ext u v
  exact f.map_adj_iff.symm

/-- Every graph isomorphic to `turanGraph n 2` is bipartite. -/
theorem isBipartite_of_iso_turanGraph_two {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (hT : Nonempty (T ≃g turanGraph n 2)) : T.IsBipartite := by
  obtain ⟨f⟩ := hT
  have hcol : (turanGraph n 2).Colorable 2 :=
    ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      fun huv hmod ↦ huv (congrArg Fin.val hmod)⟩
  exact hcol.of_hom f.toHom

/-! ### 2. Colorable Near-Turán Rebalancing -/

section Rebalancing

private lemma sum_card_colorClass_sq_add_two_mul_card_edgeFinset
    {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ c u ≠ c v) :
    2 * H.edgeFinset.card + ∑ i : Fin r, (univ.filter (fun v ↦ c v = i)).card ^ 2 =
      (Fintype.card V) ^ 2 := by
  classical
  have hdeg : ∀ u : V, (∑ v : V, if H.Adj u v then 1 else 0) = H.degree u := fun u ↦ by
    rw [← card_filter, ← H.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [mem_neighborFinset]
  have h2e : 2 * H.edgeFinset.card = ∑ u : V, ∑ v : V, if c u ≠ c v then 1 else 0 := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    simp_rw [← hdeg, hH]
  have hsq : ∑ i : Fin r, (univ.filter (fun v ↦ c v = i)).card ^ 2 =
      ∑ u : V, ∑ v : V, if c u = c v then 1 else 0 := by
    have hpart (i : Fin r) : (univ.filter (fun v ↦ c v = i)).card ^ 2 =
        ∑ u ∈ univ.filter (fun v ↦ c v = i), ∑ v : V, if c u = c v then 1 else 0 := by
      have hinner : ∀ u ∈ univ.filter (fun v ↦ c v = i),
          (∑ v : V, if c u = c v then 1 else 0) = (univ.filter (fun v ↦ c v = i)).card := by
        intro u hu
        have hcu : c u = i := (mem_filter.mp hu).2
        rw [← card_filter]
        congr 1; ext v; simp [hcu, eq_comm]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, sq]
    simp_rw [hpart]
    exact sum_fiberwise univ c (fun u ↦ ∑ v : V, if c u = c v then 1 else 0)
  rw [h2e, hsq, ← sum_add_distrib]
  have hrow (u : V) : (∑ v : V, if c u ≠ c v then 1 else 0) +
      (∑ v : V, if c u = c v then 1 else 0) = Fintype.card V := by
    rw [← sum_add_distrib]
    trans ∑ _v : V, 1
    · exact sum_congr rfl fun v _ ↦ by by_cases h : c u = c v <;> simp [h]
    · simp
  simp_rw [hrow, sum_const, card_univ, smul_eq_mul, sq]

private lemma sum_sq_sub_mean_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (a : Fin r → ℕ)
    (hsum : ∑ i : Fin r, a i = n) :
    ∑ i : Fin r, ((a i : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
      ∑ i : Fin r, (a i : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hsum_r : ∑ i : Fin r, (a i : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hexp : ∀ i : Fin r, ((a i : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
      (a i : ℝ) ^ 2 - 2 * ((n : ℝ) / (r : ℝ)) * (a i : ℝ) + ((n : ℝ) / (r : ℝ)) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_r, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma sum_balanced_sizes_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ i : Fin r, (n / r + if i.val < n % r then 1 else 0) = n := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hlt : n % r < r := Nat.mod_lt n hr
  have hcnt : (∑ i : Fin r, if i.val < n % r then (1 : ℕ) else 0) =
      (univ.filter (fun i : Fin r ↦ i.val < n % r)).card := by
    rw [← card_filter]
  have hcard_eq : (univ.filter (fun i : Fin r ↦ i.val < n % r)).card = n % r := by
    trans (univ : Finset (Fin (n % r))).card
    · refine card_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_
      · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _
        exact ⟨⟨j.val, j.isLt.trans hlt⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    · rw [card_univ, Fintype.card_fin]
  rw [hcnt, hcard_eq, mul_comm]
  exact Nat.div_add_mod n r

private lemma abs_balanced_sub_mean_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (i : Fin r) :
    |((n / r + if i.val < n % r then 1 else 0 : ℕ) : ℝ) - (n : ℝ) / (r : ℝ)| ≤ 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn_eq : (n : ℝ) / (r : ℝ) = ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) / (r : ℝ) := by
    have hdiv : (n : ℝ) = (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hdiv]
    field_simp [hr_pos.ne']
  have hmod_nonneg : (0 : ℝ) ≤ ((n % r : ℕ) : ℝ) / (r : ℝ) := by positivity
  have hmod_lt : ((n % r : ℕ) : ℝ) / (r : ℝ) < 1 := by
    rw [div_lt_one hr_pos]
    exact_mod_cast Nat.mod_lt n hr
  by_cases hi : i.val < n % r
  · simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one, hn_eq]
    rw [abs_le]
    constructor <;> linarith
  · simp only [hi, ↓reduceIte, add_zero, hn_eq]
    rw [abs_le]
    constructor <;> linarith

private lemma exists_balanced_coloring_card_ne_le
    {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    (b : Fin r → ℕ) (hb : ∑ i : Fin r, b i = Fintype.card V) :
    ∃ c' : V → Fin r,
      (∀ i : Fin r, (univ.filter (fun v ↦ c' v = i)).card = b i) ∧
      ((univ.filter (fun v ↦ c v ≠ c' v)).card : ℝ) ≤
        ∑ i : Fin r, |((univ.filter (fun v ↦ c v = i)).card : ℝ) - (b i : ℝ)| := by
  classical
  let C (i : Fin r) : Finset V := univ.filter (fun v ↦ c v = i)
  let a (i : Fin r) : ℕ := (C i).card
  let m (i : Fin r) : ℕ := min (a i) (b i)
  have hS_ex : ∀ i : Fin r, ∃ S : Finset V, S ⊆ C i ∧ S.card = m i := fun i ↦
    exists_subset_card_eq (min_le_left (a i) (b i))
  choose S hS_sub hS_card using hS_ex
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hij ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    (hC_disj hij).mono (hS_sub i) (hS_sub j)
  let Sall : Finset V := univ.biUnion S
  let R : Finset V := univ \ Sall
  have hSall_card : Sall.card = ∑ i : Fin r, m i := by
    rw [card_biUnion (fun i _ j _ hij ↦ hS_disj hij)]
    exact sum_congr rfl fun i _ ↦ hS_card i
  have hR_card : R.card = Fintype.card V - ∑ i : Fin r, m i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hSall_card]
  have hm_sum_le : ∑ i : Fin r, m i ≤ Fintype.card V := by
    rw [← hb]
    exact sum_le_sum fun i _ ↦ min_le_right _ _
  have hd_sum : ∑ i : Fin r, (b i - m i) = R.card := by
    have hadd : ∑ i : Fin r, (b i - m i) + ∑ i : Fin r, m i = ∑ i : Fin r, b i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (min_le_right _ _)
    rw [hb] at hadd
    omega
  have hcard_eq : Fintype.card R = Fintype.card (Σ i : Fin r, Fin (b i - m i)) := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact hd_sum.symm
  let eR : R ≃ Σ i : Fin r, Fin (b i - m i) := Fintype.equivOfCardEq hcard_eq
  let c' : V → Fin r := fun v ↦
    if hv : v ∈ Sall then c v else (eR ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩).1
  refine ⟨c', fun i ↦ ?_, ?_⟩
  · let Ri : Finset V := (univ.filter (fun x : R ↦ (eR x).1 = i)).image Subtype.val
    have hRi_sub : Ri ⊆ R := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨x, _, rfl⟩
      exact x.property
    have hpart_eq : univ.filter (fun v ↦ c' v = i) = S i ∪ Ri := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, Ri, mem_image]
      by_cases hv : v ∈ Sall
      · have hnotRi : ¬ ∃ x : R, (eR x).1 = i ∧ (x : V) = v := by
          rintro ⟨x, _, rfl⟩
          exact (mem_sdiff.mp x.property).2 hv
        have hc'v : c' v = c v := by simp [c', hv]
        rw [hc'v]
        constructor
        · intro hcv
          rcases mem_biUnion.mp hv with ⟨j, _, hvSj⟩
          have hcj : c v = j := (mem_filter.mp (hS_sub j hvSj)).2
          exact Or.inl ((hcv ▸ hcj) ▸ hvSj)
        · rintro (hvSi | hex)
          · exact (mem_filter.mp (hS_sub i hvSi)).2
          · exact (hnotRi hex).elim
      · have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ v, hv⟩
        have hnotSi : v ∉ S i := fun h ↦ hv (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
        have hc'v : c' v = (eR ⟨v, hvR⟩).1 := by simp [c', hv]
        rw [hc'v]
        constructor
        · intro hi
          exact Or.inr ⟨⟨v, hvR⟩, hi, rfl⟩
        · rintro (hSi | ⟨x, hx, hxv⟩)
          · exact (hnotSi hSi).elim
          · have hx_eq : x = ⟨v, hvR⟩ := Subtype.ext hxv
            exact hx_eq ▸ hx
    have hdisj_SR : Disjoint (S i) Ri := Finset.disjoint_left.mpr fun v hvS hvR ↦ by
      have hv1 : v ∈ Sall := mem_biUnion.mpr ⟨i, mem_univ i, hvS⟩
      have hv2 : v ∈ R := hRi_sub hvR
      exact (mem_sdiff.mp hv2).2 hv1
    have hRi_card : Ri.card = b i - m i := by
      rw [card_image_of_injective _ Subtype.val_injective, ← Fintype.card_coe,
        ← Fintype.card_fin (b i - m i)]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ ↦ ⟨(eR x).2.val, by
            have hmem := (mem_filter.mp hx).2
            rw [← hmem]
            exact (eR x).2.isLt⟩
          invFun := fun k ↦ ⟨eR.symm ⟨i, k⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            have hmem : (eR x).1 = i := (mem_filter.mp hx).2
            ext1
            apply eR.injective
            rw [eR.apply_symm_apply]
            refine Sigma.ext hmem.symm ?_
            exact (Fin.heq_ext_iff (by rw [hmem])).mpr rfl
          right_inv := fun k ↦ by
            ext
            have h : eR (eR.symm ⟨i, k⟩) = ⟨i, k⟩ := eR.apply_symm_apply ⟨i, k⟩
            exact congrArg (fun p : Σ j : Fin r, Fin (b j - m j) ↦ p.2.val) h }
    rw [hpart_eq, card_union_of_disjoint hdisj_SR, hS_card i, hRi_card,
      Nat.add_sub_cancel' (min_le_right _ _)]
  · have hsub_R : univ.filter (fun v ↦ c v ≠ c' v) ⊆ R := fun v hv ↦ by
      have hne := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_univ v, fun hvS ↦ hne ?_⟩
      simp [c', hvS]
    have ha_sum : ∑ i : Fin r, a i = Fintype.card V := by
      simp_rw [a, C]
      rw [← card_biUnion (fun i _ j _ hij ↦ hC_disj hij)]
      congr 1; ext v; simp [C]
    have hR_sum : R.card = ∑ i : Fin r, (a i - m i) := by
      have hadd : ∑ i : Fin r, (a i - m i) + ∑ i : Fin r, m i = ∑ i : Fin r, a i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (min_le_left _ _)
      rw [ha_sum] at hadd
      omega
    have hcard_le : ((univ.filter (fun v ↦ c v ≠ c' v)).card : ℝ) ≤
        ∑ i : Fin r, ((a i - m i : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hsub_R).trans_eq hR_sum
    refine hcard_le.trans (sum_le_sum fun i _ ↦ ?_)
    have hmin_le : m i ≤ a i := min_le_left _ _
    rw [Nat.cast_sub hmin_le]
    by_cases hab : a i ≤ b i
    · have hm_eq : m i = a i := min_eq_left hab
      rw [hm_eq, sub_self]
      exact abs_nonneg _
    · have hm_eq : m i = b i := min_eq_right (le_of_not_ge hab)
      rw [hm_eq]
      exact le_abs_self _

private lemma iso_turanGraph_of_card_colorClass_eq_balanced
    {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (c' : V → Fin r) (T : SimpleGraph V) (hT : ∀ u v, T.Adj u v ↔ c' u ≠ c' v)
    (hb : ∀ i : Fin r, (univ.filter (fun v ↦ c' v = i)).card =
      Fintype.card V / r + if i.val < Fintype.card V % r then 1 else 0) :
    Nonempty (T ≃g turanGraph (Fintype.card V) r) := by
  classical
  set n := Fintype.card V
  let b (i : Fin r) : ℕ := n / r + if i.val < n % r then 1 else 0
  let P (i : Fin r) : Finset V := univ.filter (fun v ↦ c' v = i)
  have heP_i : ∀ i : Fin r, {v : V // c' v = i} ≃ Fin (b i) := fun i ↦
    (Equiv.subtypeEquivRight fun v ↦ by simp [P]).trans
      ((P i).equivFin.trans (finCongr (hb i)))
  let eP : V ≃ Σ i : Fin r, Fin (b i) :=
    (Equiv.sigmaFiberEquiv c').symm.trans (Equiv.sigmaCongrRight heP_i)
  have hlt_n (p : Σ i : Fin r, Fin (b i)) : p.2.val * r + p.1.val < n := by
    have hk := p.2.isLt
    dsimp only [b] at hk
    have hdiv : (n / r) * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
    by_cases hi : p.1.val < n % r
    · simp only [hi, ↓reduceIte] at hk
      have hmul : p.2.val * r ≤ (n / r) * r := Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp hk)
      omega
    · simp only [hi, ↓reduceIte, add_zero] at hk
      have hmul : (p.2.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hk
      have hadd : p.2.val * r + r = (p.2.val + 1) * r := by ring
      have hir : p.1.val < r := p.1.isLt
      omega
  let toFin : (Σ i : Fin r, Fin (b i)) → Fin n := fun p ↦ ⟨p.2.val * r + p.1.val, hlt_n p⟩
  have htoFin_inj : Function.Injective toFin := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hval : k₁.val * r + i₁.val = k₂.val * r + i₂.val := congrArg Fin.val heq
    have hmod : (k₁.val * r + i₁.val) % r = (k₂.val * r + i₂.val) % r := congrArg (· % r) hval
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.isLt,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₂.isLt] at hmod
    have hi : i₁ = i₂ := Fin.ext hmod
    subst hi
    have hk_mul : k₁.val * r = k₂.val * r := by omega
    have hk : k₁ = k₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hr hk_mul)
    rw [hk]
  have hcard_eq : Fintype.card (Σ i : Fin r, Fin (b i)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp_rw [Fintype.card_fin]
    exact sum_balanced_sizes_eq hr n
  let eBal : (Σ i : Fin r, Fin (b i)) ≃ Fin n :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨htoFin_inj, hcard_eq⟩)
  let φ : V ≃ Fin n := eP.trans eBal
  refine ⟨⟨φ, ?_⟩⟩
  intro u v
  have hmod (w : V) : (φ w).val % r = (c' w).val := by
    change ((heP_i (c' w) ⟨w, rfl⟩).val * r + (c' w).val) % r = (c' w).val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (c' w).isLt]
  rw [turanGraph_adj, hT, hmod u, hmod v, ne_eq, ne_eq, Fin.ext_iff]

/-- **Colorable near-Turán rebalancing.** Every `r`-colorable finite graph `G'` on `n ≥ 1` vertices
with at least `(1 - 1 / r) * n² / 2 - η * n²` edges (`1 ≤ r`, `0 ≤ η`) is within
`(η + √(2 r η) + r / n) * n²` symmetric-difference edge edits of a graph `T ≃g turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_colorable
    {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ Fintype.card V)
    (hcol : G'.Colorable r) {η : ℝ} (hη : 0 ≤ η)
    (hedges : (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) -
        η * (Fintype.card V : ℝ) ^ 2 ≤ (G'.edgeFinset.card : ℝ)) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
      (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
        (η + Real.sqrt (2 * (r : ℝ) * η) + (r : ℝ) / (Fintype.card V : ℝ)) *
          (Fintype.card V : ℝ) ^ 2 := by
  set n := Fintype.card V
  obtain ⟨c⟩ := hcol
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ c u ≠ c v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  have decH : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable (c u ≠ c v))
  have hG'_le_H : G' ≤ H := fun _ _ hadj ↦ c.valid hadj
  have hH_col : H.Colorable r := ⟨Coloring.mk c fun hadj ↦ hadj⟩
  have hH_cf : H.CliqueFree (r + 1) := hH_col.cliqueFree (Nat.lt_succ_self r)
  have hH_turan : (#H.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
    have h1 : (#H.edgeFinset : ℝ) ≤ ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast hH_cf.card_edgeFinset_le
    exact h1.trans (card_edgeFinset_turanGraph_le_real n r hr)
  have hGH_dist : (#(G'.edgeFinset ∆ H.edgeFinset) : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    rw [symmDiff_comm, card_symmDiff_edgeFinset_eq_of_le hG'_le_H]
    have hG'_le_H_card : G'.edgeFinset.card ≤ H.edgeFinset.card :=
      card_le_card (edgeFinset_mono hG'_le_H)
    rw [Nat.cast_sub hG'_le_H_card]
    linarith
  let C (i : Fin r) : Finset V := univ.filter (fun v ↦ c v = i)
  let a (i : Fin r) : ℕ := (C i).card
  have ha_sum : ∑ i : Fin r, a i = n := by
    have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hij ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
    simp_rw [a, C]
    rw [← card_biUnion (fun i _ j _ hij ↦ hC_disj hij)]
    congr 1; ext v; simp [C]
  have hsum_sq_eq := sum_card_colorClass_sq_add_two_mul_card_edgeFinset c H (fun _ _ ↦ Iff.rfl)
  have hvar_eq : ∑ i : Fin r, ((a i : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 =
      (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 - 2 * (#H.edgeFinset : ℝ) := by
    rw [sum_sq_sub_mean_eq hr n a ha_sum]
    have hcast : 2 * (#H.edgeFinset : ℝ) + ∑ i : Fin r, (a i : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      exact_mod_cast hsum_sq_eq
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    have h1r : (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ) := by
      field_simp
    linarith
  have hG'_le_H_real : (#G'.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (card_le_card (edgeFinset_mono hG'_le_H))
  have hvar_le : ∑ i : Fin r, ((a i : ℝ) - (n : ℝ) / (r : ℝ)) ^ 2 ≤ 2 * η * (n : ℝ) ^ 2 := by
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r)))
    (f := fun i ↦ |(a i : ℝ) - (n : ℝ) / (r : ℝ)|)
  rw [card_univ, Fintype.card_fin] at hcs
  simp_rw [sq_abs] at hcs
  have hsum_abs_sq : (∑ i : Fin r, |(a i : ℝ) - (n : ℝ) / (r : ℝ)|) ^ 2 ≤
      2 * (r : ℝ) * η * (n : ℝ) ^ 2 :=
    hcs.trans (by nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r])
  have hsum_abs_le : ∑ i : Fin r, |(a i : ℝ) - (n : ℝ) / (r : ℝ)| ≤
      Real.sqrt (2 * (r : ℝ) * η) * (n : ℝ) := by
    have hrt := Real.sqrt_le_sqrt hsum_abs_sq
    rw [Real.sqrt_sq (sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)] at hrt
    exact hrt
  let b (i : Fin r) : ℕ := n / r + if i.val < n % r then 1 else 0
  obtain ⟨c', hc'_card, hc'_ne⟩ :=
    exists_balanced_coloring_card_ne_le c b (sum_balanced_sizes_eq hr n)
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ c' u ≠ c' v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  have decT : DecidableRel T.Adj := fun u v ↦ inferInstanceAs (Decidable (c' u ≠ c' v))
  have hT_iso : Nonempty (T ≃g turanGraph n r) :=
    iso_turanGraph_of_card_colorClass_eq_balanced hr c' T (fun _ _ ↦ Iff.rfl) hc'_card
  let Rdiff : Finset V := univ.filter (fun v ↦ c v ≠ c' v)
  have hHT_sub : H.edgeFinset ∆ T.edgeFinset ⊆
      (Rdiff ×ˢ (univ : Finset V)).image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mk'_mem_symmDiff_edgeFinset_iff] at he
    have hdisj : c u ≠ c' u ∨ c v ≠ c' v := by
      by_contra hboth
      push Not at hboth
      exact he (by simp [H, T, hboth.1, hboth.2])
    rw [mem_image]
    rcases hdisj with hu | hv
    · exact ⟨(u, v), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, hu⟩, mem_univ v⟩, rfl⟩
    · exact ⟨(v, u), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ v, hv⟩, mem_univ u⟩, Sym2.eq_swap⟩
  have hHT_card : #(H.edgeFinset ∆ T.edgeFinset) ≤ Rdiff.card * n :=
    (card_le_card hHT_sub).trans (card_image_le.trans (by rw [card_product, card_univ]))
  have hRdiff_real : (Rdiff.card : ℝ) ≤ Real.sqrt (2 * (r : ℝ) * η) * (n : ℝ) + (r : ℝ) := by
    have h1 : (Rdiff.card : ℝ) ≤ ∑ i : Fin r, |(a i : ℝ) - (b i : ℝ)| := hc'_ne
    have h2 : ∑ i : Fin r, |(a i : ℝ) - (b i : ℝ)| ≤
        ∑ i : Fin r, (|(a i : ℝ) - (n : ℝ) / (r : ℝ)| + 1) := by
      refine sum_le_sum fun i _ ↦ ?_
      have hb_le := abs_balanced_sub_mean_le hr n i
      have hcomm : |(n : ℝ) / (r : ℝ) - (b i : ℝ)| = |(b i : ℝ) - (n : ℝ) / (r : ℝ)| :=
        abs_sub_comm _ _
      linarith [abs_sub_le (a i : ℝ) ((n : ℝ) / (r : ℝ)) (b i : ℝ)]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hHT_real : (#(H.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (Real.sqrt (2 * (r : ℝ) * η) + (r : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 := by
    have h1 : (#(H.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ (Rdiff.card : ℝ) * (n : ℝ) := by
      exact_mod_cast hHT_card
    calc (#(H.edgeFinset ∆ T.edgeFinset) : ℝ)
        ≤ (Rdiff.card : ℝ) * (n : ℝ) := h1
      _ ≤ (Real.sqrt (2 * (r : ℝ) * η) * (n : ℝ) + (r : ℝ)) * (n : ℝ) := by gcongr
      _ = (Real.sqrt (2 * (r : ℝ) * η) + (r : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
  have htri : (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (#(G'.edgeFinset ∆ H.edgeFinset) : ℝ) + (#(H.edgeFinset ∆ T.edgeFinset) : ℝ) := by
    exact_mod_cast card_symmDiff_edgeFinset_triangle G' H T
  refine ⟨T, decT, hT_iso, ?_⟩
  linarith

end Rebalancing

/-! ### 3. Erdős–Frankl–Rödl Graph Clique-Removal Lemma (1986) -/

section CliqueRemoval

private lemma labelledCopyCount_top_fin_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.labelledCopyCount (⊤ : SimpleGraph (Fin k)) = k.factorial * #(G.cliqueFinset k) := by
  classical
  let eEquiv : {f : (⊤ : SimpleGraph (Fin k)) →g G // Function.Injective f} ≃
      Σ t : G.cliqueFinset k, (Fin k ≃ t.val) :=
    { toFun := fun ⟨f, hf⟩ ↦
        have hcl : univ.image f ∈ G.cliqueFinset k := by
          rw [SimpleGraph.mem_cliqueFinset_iff]
          refine ⟨fun x hx y hy hxy ↦ ?_, by
            rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]⟩
          rcases mem_image.mp (mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases mem_image.mp (mem_coe.mp hy) with ⟨b, _, rfl⟩
          exact f.map_rel fun hab ↦ hxy (congrArg f hab)
        ⟨⟨univ.image f, hcl⟩,
          Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
            ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
             fun ⟨v, hv⟩ ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩⟩
      invFun := fun ⟨⟨t, ht⟩, e⟩ ↦
        ⟨⟨fun i ↦ (e i).val, fun {a b} hab ↦
            (SimpleGraph.mem_cliqueFinset_iff.mp ht).isClique (e a).property (e b).property
              fun h ↦ hab (e.injective (Subtype.ext h))⟩,
          Subtype.val_injective.comp e.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun ⟨⟨t, ht⟩, e⟩ ↦ by
        have himg : univ.image (fun i : Fin k ↦ (e i).val) = t := by
          ext v; simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
        have hsig : ∀ (s : Finset V) (hs : s ∈ G.cliqueFinset k) (_ : s = t) (e' : Fin k ≃ s),
            (∀ i, (e' i : V) = (e i : V)) →
              (⟨⟨s, hs⟩, e'⟩ : Σ u : G.cliqueFinset k, Fin k ≃ u.val) = ⟨⟨t, ht⟩, e⟩ := by
          rintro _ _ rfl e' h; congr 1; ext i; exact h i
        exact hsig _ _ himg _ fun _ ↦ rfl }
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, Nat.card_congr eEquiv,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ t : G.cliqueFinset k, Fintype.card (Fin k ≃ t.val) = k.factorial := fun t ↦ by
    have ht : Fintype.card t.val = k := by
      rw [Fintype.card_coe, (SimpleGraph.mem_cliqueFinset_iff.mp t.property).card_eq]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq ht)),
      Fintype.card_perm, Fintype.card_fin]
  simp_rw [hfiber]; rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private def cliqueHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : TauCeti.UniformHypergraph r V where
  edges := G.cliqueFinset r
  edge_card _ he := (mem_cliqueFinset_iff.mp he).card_eq

private lemma not_embeds_completeMultipartite_cliqueHypergraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r m : ℕ} (hm : 1 ≤ m) (hfree : ¬ completeEquipartiteGraph r m ⊑ G) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ m)).Embeds
        (cliqueHypergraph G r) := by
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff]
  rintro ⟨f, hf_inj, hf_edges⟩
  let φ : Fin r × Fin m → V := fun p ↦ f ⟨p.1, p.2⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    have hp := hf_inj h; injection hp with hi hj; subst hi; exact Prod.ext rfl hj
  refine hfree ⟨⟨⟨φ, fun {p₁ p₂} hp ↦ ?_⟩, hφ_inj⟩⟩
  rw [completeEquipartiteGraph_adj] at hp
  let g : Fin r → Fin m := fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else ⟨0, hm⟩
  exact (mem_cliqueFinset_iff.mp (hf_edges g)).isClique
    (mem_image.mpr ⟨p₁.1, mem_univ _, by simp [φ, g]⟩)
    (mem_image.mpr ⟨p₂.1, mem_univ _, by simp [φ, g, hp.symm]⟩)
    (hφ_inj.ne (fun h ↦ hp (congrArg Prod.fst h)))

private lemma rpow_inv_le_of_pow_le {M m n : ℕ} (hm : 1 ≤ m) (hM_le : M ^ m ≤ n) :
    (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_le : ((M ^ m : ℕ) : ℝ) ≤ n)
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have h3 : (((M ^ m : ℕ) : ℝ)) ^ (1 / (m : ℝ)) = (M : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rwa [h3] at h2

/-- **Erdős–Frankl–Rödl Graph Clique-Removal Lemma (1986).** For every finite simple graph `H`
with `H.chromaticNumber = r + 1` and every `ε > 0`, there exists `n₀ > 0` such that every `H`-free
finite graph `G` on `n > n₀` vertices admits a `K_{r+1}`-free spanning subgraph `G' ≤ G`
obtained by removing strictly fewer than `ε * n ^ 2` edges. -/
theorem exists_cliqueFree_sub_of_free.{u, w}
    {W : Type w} [Finite W] (H : SimpleGraph W) (r : ℕ)
    (hχ : H.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ < Fintype.card V → H.Free G →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 ∧
          G'.CliqueFree (r + 1) := by
  classical
  have instFinW : Fintype W := Fintype.ofFinite W
  obtain ⟨CH⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨max 1 (Fintype.card W), lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
        fun {V} _ _ G _ hn hfree ↦ ?_⟩
    have hcard : Fintype.card W ≤ Fintype.card V :=
      (le_max_right 1 (Fintype.card W)).trans hn.le
    obtain ⟨f⟩ := (Function.Embedding.nonempty_iff_card_le).mpr hcard
    exfalso
    exact hfree ⟨⟨⟨f, fun {a b} hab ↦
      False.elim (CH.valid hab (Fin.ext (by
        have ha := (CH a).isLt
        have hb := (CH b).isLt
        omega)))⟩, f.injective⟩⟩
  · let m : ℕ := max 1 (Fintype.card W)
    have hm : 1 ≤ m := le_max_left 1 _
    have hH_in_K : H ⊑ completeEquipartiteGraph (r + 1) m :=
      isContained_completeEquipartiteGraph_of_colorable CH m
        fun _ ↦ (Fintype.card_subtype_le _).trans (le_max_right 1 _)
    obtain ⟨C, _, hHT⟩ :=
      TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
        (r + 1) (by omega) (fun _ ↦ m) (fun _ ↦ hm)
    obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ :=
      graph_removal.{u, 0} (⊤ : SimpleGraph (Fin (r + 1)))
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ (by positivity : 0 < ε / 2)
    obtain ⟨M, hM⟩ := exists_nat_ge (((r + 1).factorial : ℝ) * C / δ_rem)
    let n₀ : ℕ := max 1 (M ^ (m ^ r))
    refine ⟨n₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
        fun {V} _ _ G _ hn hfree ↦ ?_⟩
    set n := Fintype.card V
    have hn_pos_nat : 0 < n := (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hM_le_n : M ^ (m ^ r) ≤ n := (le_max_right 1 _).trans hn.le
    have hH_free := not_embeds_completeMultipartite_cliqueHypergraph G hm
      (fun h ↦ hfree (hH_in_K.trans h))
    have hclique_bound : (#(G.cliqueFinset (r + 1)) : ℝ) ≤
        C * (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) - 1 / ((m : ℝ) ^ r)) := by
      have h := hHT (cliqueHypergraph G (r + 1)) hH_free
      have hprod : (∏ _i : Fin ((r + 1) - 1), (m : ℝ)) = (m : ℝ) ^ r := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simpa [cliqueHypergraph, hprod] using h
    have hrpow_M : (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ) ^ r) := by
      have h := rpow_inv_le_of_pow_le (Nat.one_le_pow r m hm) hM_le_n
      rwa [Nat.cast_pow] at h
    have hcopy_bound : (G.labelledCopyCount (⊤ : SimpleGraph (Fin (r + 1))) : ℝ) ≤
        δ_rem * (n : ℝ) ^ Fintype.card (Fin (r + 1)) := by
      rw [labelledCopyCount_top_fin_eq, Fintype.card_fin, Nat.cast_mul]
      have hfac_C : ((r + 1).factorial : ℝ) * C ≤ δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ r) := by
        have hdiv := (div_le_iff₀ hδ_rem_pos).mp (hM.trans hrpow_M)
        linarith
      calc ((r + 1).factorial : ℝ) * (#(G.cliqueFinset (r + 1)) : ℝ)
          ≤ (((r + 1).factorial : ℝ) * C) *
              (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) - 1 / (m : ℝ) ^ r) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hclique_bound (by positivity)
        _ ≤ (δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ r)) *
              (n : ℝ) ^ (((r + 1 : ℕ) : ℝ) - 1 / (m : ℝ) ^ r) := by gcongr
        _ = δ_rem * (n : ℝ) ^ (r + 1) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
    obtain ⟨G', decG', hG'_le, hG'_del, hG'_free⟩ := hrem G hcopy_bound
    have hG'_cf : G'.CliqueFree (r + 1) := by
      rw [← Fintype.card_fin (r + 1)]
      exact (cliqueFree_card_iff_free_top (G := G') (β := Fin (r + 1))).mpr hG'_free
    have hG'_lt : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) < ε * (n : ℝ) ^ 2 := by
      have hhalf : (ε / 2) * (n : ℝ) ^ 2 < ε * (n : ℝ) ^ 2 := by
        nlinarith [sq_pos_of_pos hn_pos]
      exact hG'_del.trans_lt hhalf
    exact ⟨G', decG', hG'_le, hG'_lt, hG'_cf⟩

/-- Non-strict vertex-threshold form of `exists_cliqueFree_sub_of_free`: for every finite `H` with
`H.chromaticNumber = r + 1` and `ε > 0`, there exists `N₀ > 0` such that every `H`-free graph `G`
on `n ≥ N₀` vertices has a `K_{r+1}`-free spanning subgraph `G' ≤ G` with at most `ε * n ^ 2`
edges removed. -/
theorem exists_cliqueFree_sub_of_free_ge.{u, w}
    {W : Type w} [Finite W] (H : SimpleGraph W) (r : ℕ)
    (hχ : H.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → H.Free G →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          G'.CliqueFree (r + 1) := by
  obtain ⟨n₀, hn₀, h⟩ := exists_cliqueFree_sub_of_free.{u, w} H r hχ hε
  refine ⟨n₀ + 1, Nat.succ_pos n₀, fun {V} _ _ G _ hn hfree ↦ ?_⟩
  obtain ⟨G', decG', hle, hlt, hcf⟩ := h G (by omega) hfree
  exact ⟨G', decG', hle, hlt.le, hcf⟩

end CliqueRemoval

/-! ### 4. Erdős–Simonovits Turán Edit-Distance Stability and `K_{r+1}`-Free Stability -/

section TuranEditStability

/-- **Erdős–Simonovits stability in Turán symmetric-difference edit-distance form.** For every
finite simple graph `F` with `F.chromaticNumber = r + 1` (`1 ≤ r`) and every `ε > 0`, there exist
`δ > 0` and `N₀ : ℕ` such that every `F`-free finite graph `G` on `n ≥ N₀` vertices with at least
`(1 - 1 / r - δ) * C(n, 2)` edges satisfies `#(G.edgeFinset ∆ T.edgeFinset) ≤ ε * n²` for some
graph `T` isomorphic to `turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_free.{u, w}
    {W : Type w} [Finite W] (F : SimpleGraph W) {r : ℕ} (hr : 1 ≤ r)
    (hχ : F.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      F.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
        (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let c : ℝ := min (ε / 8) (ε ^ 2 / (128 * (r : ℝ)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le_eps : c ≤ ε / 8 := min_le_left _ _
  have hc_le_sq : c ≤ ε ^ 2 / (128 * (r : ℝ)) := min_le_right _ _
  obtain ⟨δ₁, hδ₁_pos, N₁, hstab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{u, w} F hr hχ hc_pos
  let δ : ℝ := min δ₁ c
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hc_pos
  let N₀ : ℕ := max N₁ (max (⌈1 / (2 * c)⌉₊ + 1) (⌈4 * (r : ℝ) / ε⌉₊ + 1))
  refine ⟨δ, hδ_pos, N₀, fun {V} _ _ G _ hn hfree hedges ↦ ?_⟩
  set n := Fintype.card V
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_pos_nat : 1 ≤ n :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hceil₁ : 1 / (2 * c) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hceil₂ : 4 * (r : ℝ) / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hedges₁ : (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have hmul : (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤
        (1 - 1 / (r : ℝ) - δ) * ((n.choose 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact hmul.trans hedges
  obtain ⟨G', _, hG'_le, hG'_col, hG'_del⟩ := hstab G hN₁ hfree hedges₁
  have hG'_card : (#G'.edgeFinset : ℝ) =
      (#G.edgeFinset : ℝ) - (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'_le
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    ring
  have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
    rw [Nat.cast_choose_two]; ring
  have hδ_le_c : δ ≤ c := min_le_right _ _
  have hcoef_le : 1 - 1 / (r : ℝ) - δ ≤ 1 := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hn_half_le : (n : ℝ) / 2 ≤ c * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hceil₁ (by positivity : 0 ≤ c)
    have hcancel : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    nlinarith
  have hG'_lb : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (3 * c) * (n : ℝ) ^ 2 ≤
      (#G'.edgeFinset : ℝ) := by
    rw [hchoose_real] at hedges
    have hlin : (1 - 1 / (r : ℝ) - δ) * ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2) =
        (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (1 - 1 / (r : ℝ) - δ) * ((n : ℝ) / 2) -
          δ * ((n : ℝ) ^ 2 / 2) := by ring
    have h1 : (1 - 1 / (r : ℝ) - δ) * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 :=
      mul_le_of_le_one_left (by positivity) hcoef_le
    have h2 : δ * ((n : ℝ) ^ 2 / 2) ≤ c * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  obtain ⟨T, decT, hT_iso, hG'T⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_colorable G' hr hn_pos_nat hG'_col (by positivity)
      hG'_lb
  have hsqrt_le : Real.sqrt (2 * (r : ℝ) * (3 * c)) ≤ ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : 2 * (r : ℝ) * (3 * c) ≤ 2 * (r : ℝ) * (3 * (ε ^ 2 / (128 * (r : ℝ)))) := by gcongr
    have h2 : 2 * (r : ℝ) * (3 * (ε ^ 2 / (128 * (r : ℝ)))) = (6 / 128 : ℝ) * ε ^ 2 := by
      field_simp [hr_pos.ne']
      ring
    have h3 : (6 / 128 : ℝ) * ε ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith [sq_nonneg ε]
    linarith
  have hrn_le : (r : ℝ) / (n : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 4 * (r : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil₂
    linarith
  have htri : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) := by
    exact_mod_cast card_symmDiff_edgeFinset_le_sdiff_add_symmDiff hG'_le
  refine ⟨T, decT, hT_iso, ?_⟩
  have hsum : c + (3 * c + Real.sqrt (2 * (r : ℝ) * (3 * c)) + (r : ℝ) / (n : ℝ)) ≤ ε := by
    linarith
  calc (#(G.edgeFinset ∆ T.edgeFinset) : ℝ)
      ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) := htri
    _ ≤ c * (n : ℝ) ^ 2 +
          (3 * c + Real.sqrt (2 * (r : ℝ) * (3 * c)) + (r : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 := by
        exact add_le_add hG'_del hG'T
    _ = (c + (3 * c + Real.sqrt (2 * (r : ℝ) * (3 * c)) + (r : ℝ) / (n : ℝ))) * (n : ℝ) ^ 2 := by
        ring
    _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

/-- **Erdős–Simonovits Turán edit-distance stability (`n² / 2` density form).** For every finite
simple graph `F` with `F.chromaticNumber = r + 1` (`1 ≤ r`) and every `ε > 0`, there exist `δ > 0`
and `N₀ : ℕ` such that every `F`-free finite graph `G` on `n ≥ N₀` vertices with at least
`(1 - 1 / r - δ) * (n² / 2)` edges satisfies `#(G.edgeFinset ∆ T.edgeFinset) ≤ ε * n²` for some
graph `T` isomorphic to `turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_free_sq.{u, w}
    {W : Type w} [Finite W] (F : SimpleGraph W) {r : ℕ} (hr : 1 ≤ r)
    (hχ : F.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      F.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
        (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ₁, hδ₁_pos, N₀, hstab⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_free.{u, w} F hr hχ hε
  let δ : ℝ := min δ₁ (1 / 2)
  refine ⟨δ, lt_min hδ₁_pos (by norm_num), N₀, fun {V} _ _ G _ hn hfree hedges ↦ ?_⟩
  set n := Fintype.card V
  have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have h1 : (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hstep1 : (1 - 1 / (r : ℝ) - δ₁) * ((n.choose 2 : ℕ) : ℝ) ≤
        (1 - 1 / (r : ℝ) - δ) * ((n.choose 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hneg : (1 - 1 / ((1 : ℕ) : ℝ) - δ) * ((n.choose 2 : ℕ) : ℝ) ≤ 0 := by
        have hlt : 0 < δ := lt_min hδ₁_pos (by norm_num)
        have hle : 1 - 1 / ((1 : ℕ) : ℝ) - δ ≤ 0 := by norm_num; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
      exact hstep1.trans (hneg.trans (Nat.cast_nonneg _))
    · have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hdiv_le : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2_real
      have hcoef_nonneg : 0 ≤ 1 - 1 / (r : ℝ) - δ := by linarith
      exact hstep1.trans ((mul_le_mul_of_nonneg_left hchoose_le hcoef_nonneg).trans hedges)
  exact hstab G hn hfree h1

/-- **Quantitative `K_{r+1}`-free Turán edit-distance stability.** Every `K_{r+1}`-free graph `G`
on `n ≥ 1` vertices (`1 ≤ r`) with at least `(1 - 1 / r) * n² / 2 - δ * n²` edges (`0 ≤ δ`) is
within `(3 * δ + 2 * √(r * δ) + r / n) * n²` symmetric-difference edge edits of some graph `T`
isomorphic to `turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_real
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ Fintype.card V)
    (hcf : G.CliqueFree (r + 1)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hedges : (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) -
        δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ)) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
      (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
        (3 * δ + 2 * Real.sqrt ((r : ℝ) * δ) + (r : ℝ) / (Fintype.card V : ℝ)) *
          (Fintype.card V : ℝ) ^ 2 := by
  set n := Fintype.card V
  let k : ℕ := (turanGraph n r).edgeFinset.card - G.edgeFinset.card
  obtain ⟨s, hs_sub, hs_card, hs_col⟩ :=
    exists_deleteEdges_colorable_of_cliqueFree G r k hcf (by dsimp only [k, n]; omega)
  let G' : SimpleGraph V := G.deleteEdges s
  have hG'_le : G' ≤ G := G.deleteEdges_le s
  have hk_real : (k : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    dsimp only [k]
    by_cases hle : G.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card
    · rw [Nat.cast_sub hle]
      linarith [card_edgeFinset_turanGraph_le_real n r hr]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      positivity
  have hs_real : (s.card : ℝ) ≤ δ * (n : ℝ) ^ 2 := (Nat.cast_le.mpr hs_card).trans hk_real
  have hG'_sdiff : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have hG'_edges : G'.edgeFinset = G.edgeFinset \ s := by simp [G']
    rw [hG'_edges, Finset.sdiff_sdiff_eq_self hs_sub]
    exact hs_real
  have hG'_card : (#G'.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) - (s.card : ℝ) := by
    have hG'_edges : G'.edgeFinset = G.edgeFinset \ s := by simp [G']
    rw [hG'_edges, card_sdiff_of_subset hs_sub, Nat.cast_sub (card_le_card hs_sub)]
  have hG'_lb : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (2 * δ) * (n : ℝ) ^ 2 ≤
      (#G'.edgeFinset : ℝ) := by
    linarith
  obtain ⟨T, decT, hT_iso, hG'T⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_colorable G' hr hn hs_col (by positivity) hG'_lb
  have hsqrt_eq : Real.sqrt (2 * (r : ℝ) * (2 * δ)) = 2 * Real.sqrt ((r : ℝ) * δ) := by
    have hprod : 2 * (r : ℝ) * (2 * δ) = 2 ^ 2 * ((r : ℝ) * δ) := by ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have htri : (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤
      (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#(G'.edgeFinset ∆ T.edgeFinset) : ℝ) := by
    exact_mod_cast card_symmDiff_edgeFinset_le_sdiff_add_symmDiff hG'_le
  refine ⟨T, decT, hT_iso, ?_⟩
  rw [hsqrt_eq] at hG'T
  linarith

/-- **`K_{r+1}`-free Turán edit-distance stability (`C(n, 2)` form).** For every `r ≥ 1` and
`ε > 0`, there exist `δ > 0` and `N₀ : ℕ` (with explicit polynomial dependence on `ε` and `r`)
such that every `K_{r+1}`-free finite graph `G` on `n ≥ N₀` vertices with at least
`(1 - 1 / r - δ) * C(n, 2)` edges satisfies `#(G.edgeFinset ∆ T.edgeFinset) ≤ ε * n²` for some
graph `T` isomorphic to `turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree.{u}
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      G.CliqueFree (r + 1) →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
        (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let c : ℝ := min (ε / 12) (ε ^ 2 / (128 * (r : ℝ)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let N₀ : ℕ := max (⌈1 / (2 * c)⌉₊ + 1) (⌈4 * (r : ℝ) / ε⌉₊ + 1)
  refine ⟨c, hc_pos, N₀, fun {V} _ _ G _ hn hcf hedges ↦ ?_⟩
  set n := Fintype.card V
  have hn_pos_nat : 1 ≤ n :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hceil₁ : 1 / (2 * c) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hn))
  have hceil₂ : 4 * (r : ℝ) / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
  have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
    rw [Nat.cast_choose_two]; ring
  have hcoef_le : 1 - 1 / (r : ℝ) - c ≤ 1 := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hn_half_le : (n : ℝ) / 2 ≤ c * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hceil₁ (by positivity : 0 ≤ c)
    have hcancel : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    nlinarith
  have hedges_sq : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (2 * c) * (n : ℝ) ^ 2 ≤
      (G.edgeFinset.card : ℝ) := by
    rw [hchoose_real] at hedges
    have hlin : (1 - 1 / (r : ℝ) - c) * ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2) =
        (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (1 - 1 / (r : ℝ) - c) * ((n : ℝ) / 2) -
          c * ((n : ℝ) ^ 2 / 2) := by ring
    have h1 : (1 - 1 / (r : ℝ) - c) * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 :=
      mul_le_of_le_one_left (by positivity) hcoef_le
    have h2 : c * ((n : ℝ) ^ 2 / 2) ≤ c * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    linarith
  obtain ⟨T, decT, hT_iso, hGT⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_real G hr hn_pos_nat hcf (by positivity)
      hedges_sq
  have hsqrt_le : 2 * Real.sqrt ((r : ℝ) * (2 * c)) ≤ ε / 4 := by
    have h1 : Real.sqrt ((r : ℝ) * (2 * c)) ≤ ε / 8 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have ha : (r : ℝ) * (2 * c) ≤ (r : ℝ) * (2 * (ε ^ 2 / (128 * (r : ℝ)))) := by
        gcongr; exact min_le_right _ _
      have hb : (r : ℝ) * (2 * (ε ^ 2 / (128 * (r : ℝ)))) = (2 / 128 : ℝ) * ε ^ 2 := by
        field_simp [hr_pos.ne']
      have hc : (2 / 128 : ℝ) * ε ^ 2 ≤ (ε / 8) ^ 2 := by nlinarith [sq_nonneg ε]
      linarith
    linarith
  have hc_eps : 3 * (2 * c) ≤ ε / 2 := by
    have : c ≤ ε / 12 := min_le_left _ _
    linarith
  have hrn_le : (r : ℝ) / (n : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 4 * (r : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil₂
    linarith
  refine ⟨T, decT, hT_iso, hGT.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- **`K_{r+1}`-free Turán edit-distance stability (`n² / 2` form).** For every `r ≥ 1` and `ε > 0`,
there exist `δ > 0` and `N₀ : ℕ` such that every `K_{r+1}`-free finite graph `G` on `n ≥ N₀`
vertices with at least `(1 - 1 / r - δ) * (n² / 2)` edges satisfies
`#(G.edgeFinset ∆ T.edgeFinset) ≤ ε * n²` for some graph `T` isomorphic to `turanGraph n r`. -/
theorem exists_iso_turanGraph_card_symmDiff_le_of_cliqueFree_sq.{u}
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      G.CliqueFree (r + 1) →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
        Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
        (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hχ : (⊤ : SimpleGraph (Fin (r + 1))).chromaticNumber = ((r + 1 : ℕ) : ℕ∞) := by simp
  obtain ⟨δ, hδ, N₀, hstab⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_free_sq.{u, 0}
      (⊤ : SimpleGraph (Fin (r + 1))) hr hχ hε
  refine ⟨δ, hδ, N₀, fun {V} _ _ G _ hn hcf hedges ↦ hstab G hn ?_ hedges⟩
  rw [← Fintype.card_fin (r + 1)] at hcf
  exact (cliqueFree_card_iff_free_top (G := G) (β := Fin (r + 1))).mp hcf

end TuranEditStability

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-degenerate edit-distance witness: `cycleGraph 5` differs from `turanGraph 5 2` by `3`
symmetric-difference edges (`1` edge deletion and `2` edge additions). -/
theorem card_symmDiff_edgeFinset_cycleGraph_five_turanGraph :
    #((cycleGraph 5).edgeFinset ∆ (turanGraph 5 2).edgeFinset) = 3 ∧
      #((cycleGraph 5).edgeFinset \ (turanGraph 5 2).edgeFinset) = 1 ∧
      #((turanGraph 5 2).edgeFinset \ (cycleGraph 5).edgeFinset) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Sharpness of `F.Free` / `CliqueFree (r + 1)`: for every `r ≥ 1` and `n ≥ 4 * r`, the complete
graph `⊤ : SimpleGraph (Fin n)` satisfies `(1 - 1 / r) * C(n, 2) ≤ #⊤.edgeFinset`, yet lies at
edit distance strictly greater than `n² / (4 * r)` from every copy of `turanGraph n r`. -/
theorem card_symmDiff_edgeFinset_top_turanGraph_gt {r n : ℕ} (hr : 1 ≤ r) (hn : 4 * r ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : Nonempty (T ≃g turanGraph n r)) :
    (1 - 1 / (r : ℝ)) * ((n.choose 2 : ℕ) : ℝ) ≤
        ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) ∧
      (1 / (4 * (r : ℝ))) * (n : ℝ) ^ 2 <
        (#((⊤ : SimpleGraph (Fin n)).edgeFinset ∆ T.edgeFinset) : ℝ) := by
  have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  constructor
  · rw [htop_card]
    have hcoef : 1 - 1 / (r : ℝ) ≤ 1 := by linarith [show 0 ≤ 1 / (r : ℝ) by positivity]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hcoef
  · obtain ⟨f⟩ := hT
    have hT_card : (#T.edgeFinset : ℝ) = ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast f.card_edgeFinset_eq
    have hT_le : (#T.edgeFinset : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
      hT_card ▸ card_edgeFinset_turanGraph_le_real n r hr
    have hsymm : (#((⊤ : SimpleGraph (Fin n)).edgeFinset ∆ T.edgeFinset) : ℝ) =
        ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) - (#T.edgeFinset : ℝ) := by
      rw [card_symmDiff_edgeFinset_eq_of_le (le_top : T ≤ ⊤)]
      rw [Nat.cast_sub (card_le_card (edgeFinset_mono (le_top : T ≤ ⊤)))]
    have htop_real : ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) =
        (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
      rw [htop_card, Nat.cast_choose_two]; ring
    have hn_real : 4 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_div : (n : ℝ) / 2 ≤ (n : ℝ) ^ 2 / (8 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hid : (n : ℝ) ^ 2 / 2 - (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) =
        (n : ℝ) ^ 2 / (2 * (r : ℝ)) := by
      field_simp [hr_pos.ne']
      ring
    have hgap : (1 / (4 * (r : ℝ))) * (n : ℝ) ^ 2 <
        (n : ℝ) ^ 2 / (2 * (r : ℝ)) - (n : ℝ) ^ 2 / (8 * (r : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hdiff : (n : ℝ) ^ 2 / (2 * (r : ℝ)) - (n : ℝ) ^ 2 / (8 * (r : ℝ)) -
          (1 / (4 * (r : ℝ))) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / (8 * (r : ℝ)) := by
        field_simp [hr_pos.ne']
        ring
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 / (8 * (r : ℝ)) := by positivity
      linarith
    linarith

/-- Necessity of an edge-density lower bound for `r ≥ 2`: for every `r ≥ 2`, `n ≥ 2`, and finite
`F` with `F.chromaticNumber = r + 1`, the empty graph `⊥ : SimpleGraph (Fin n)` is `F`-free yet
lies at edit distance strictly greater than `n² / 8` from every copy of `turanGraph n r`. -/
theorem card_symmDiff_edgeFinset_bot_turanGraph_gt {W : Type*} {F : SimpleGraph W}
    {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hχ : F.chromaticNumber = (r + 1 : ℕ))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : Nonempty (T ≃g turanGraph n r)) :
    F.Free (⊥ : SimpleGraph (Fin n)) ∧
      (1 / 8 : ℝ) * (n : ℝ) ^ 2 <
        (#((⊥ : SimpleGraph (Fin n)).edgeFinset ∆ T.edgeFinset) : ℝ) := by
  constructor
  · have hn_col : ¬ F.Colorable 1 := by
      intro hc
      have hle : F.chromaticNumber ≤ ((1 : ℕ) : ℕ∞) := hc.chromaticNumber_le
      rw [hχ] at hle
      have hlt : ((3 : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      exact absurd (hlt.trans hle) (by decide)
    exact free_of_colorable hn_col (by simp : (⊥ : SimpleGraph (Fin n)).Colorable 1)
  · obtain ⟨f⟩ := hT
    have hT_card : (#T.edgeFinset : ℝ) = ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast f.card_edgeFinset_eq
    have ht2_cf : (turanGraph n 2).CliqueFree (r + 1) :=
      (turanGraph_cliqueFree (n := n) (by norm_num)).mono (by omega)
    have ht2_le : (turanGraph n 2).edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
      simpa using ht2_cf.card_edgeFinset_le
    have ht2_eq : (turanGraph n 2).edgeFinset.card = n ^ 2 / 4 := by
      simpa using turanNumber_two (n := n)
    have hsymm : #((⊥ : SimpleGraph (Fin n)).edgeFinset ∆ T.edgeFinset) = #T.edgeFinset := by
      rw [edgeFinset_bot, symmDiff_def, empty_sdiff, sdiff_empty, empty_union]
    rw [hsymm]
    have hle_real : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (#T.edgeFinset : ℝ) := by
      rw [hT_card]
      exact_mod_cast ht2_eq ▸ ht2_le
    have hdiv_lt : (1 / 8 : ℝ) * (n : ℝ) ^ 2 < ((n ^ 2 / 4 : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · norm_num
      · have hn3' : 3 ≤ n := hn3
        rcases eq_or_lt_of_le hn3' with rfl | hn4
        · norm_num
        · have hmod : ((n ^ 2 / 4 : ℕ) : ℝ) ≥ ((n : ℝ) ^ 2 - 3) / 4 := by
            have hdiv := Nat.div_add_mod (n ^ 2) 4
            have hrem := Nat.mod_lt (n ^ 2) (by norm_num : 0 < 4)
            have hnat : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
            have hnat_r : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
            linarith
          have hn_4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          have hn_sq : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          linarith
    linarith

/-- Sharpness of the `1 - 1 / r` edge-density threshold: for every `r ≥ 2`, `k : ℕ`, and finite
`F` with `F.chromaticNumber = r + 1`, taking `n = r * (r - 1) * k`, the `(r - 1)`-partite Turán
graph `G = turanGraph n (r - 1)` is `F`-free with exact density `(1 - 1 / (r - 1)) * n² / 2`, yet
its edit distance to every copy of `turanGraph n r` is at least `n² / (2 * r * (r - 1))`. -/
theorem card_symmDiff_edgeFinset_turanGraph_pred_gt {W : Type*} {F : SimpleGraph W}
    {r k : ℕ} (hr : 2 ≤ r) (hχ : F.chromaticNumber = (r + 1 : ℕ))
    (T : SimpleGraph (Fin (r * (r - 1) * k))) [DecidableRel T.Adj]
    (hT : Nonempty (T ≃g turanGraph (r * (r - 1) * k) r)) :
    let n := r * (r - 1) * k
    F.Free (turanGraph n (r - 1)) ∧
      ((turanGraph n (r - 1)).edgeFinset.card : ℝ) =
        (1 - 1 / ((r - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) ∧
      (1 / (2 * (r : ℝ) * ((r : ℝ) - 1))) * (n : ℝ) ^ 2 ≤
        (#((turanGraph n (r - 1)).edgeFinset ∆ T.edgeFinset) : ℝ) := by
  intro n
  have hr1_pos : 0 < r - 1 := by omega
  have hr_pos : 0 < r := by omega
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hdvd_r : r ∣ n := ⟨(r - 1) * k, by dsimp [n]; ring⟩
  have hdvd_pred : (r - 1) ∣ n := ⟨r * k, by dsimp [n]; ring⟩
  have hG_eq : ((turanGraph n (r - 1)).edgeFinset.card : ℝ) =
      (1 - 1 / ((r - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
    (card_edgeFinset_turanGraph_eq_iff_dvd n (r - 1) hr1_pos).mpr hdvd_pred
  have hTr_eq : ((turanGraph n r).edgeFinset.card : ℝ) =
      (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
    (card_edgeFinset_turanGraph_eq_iff_dvd n r hr_pos).mpr hdvd_r
  refine ⟨?_, hG_eq, ?_⟩
  · have hF_nocol : ¬ F.Colorable (r - 1) := by
      intro hc
      have hle : F.chromaticNumber ≤ ((r - 1 : ℕ) : ℕ∞) := hc.chromaticNumber_le
      rw [hχ] at hle
      have hlt : ((r - 1 : ℕ) : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
      exact absurd hle (not_le_of_gt hlt)
    have hG_col : (turanGraph n (r - 1)).Colorable (r - 1) := by
      refine ⟨Coloring.mk (fun v ↦ ⟨v.val % (r - 1), Nat.mod_lt _ hr1_pos⟩) ?_⟩
      intro u v huv heq
      exact huv (congrArg Fin.val heq)
    exact free_of_colorable hF_nocol hG_col
  · obtain ⟨f⟩ := hT
    have hT_card : (#T.edgeFinset : ℝ) = ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast f.card_edgeFinset_eq
    have hT_sub_G : (#T.edgeFinset : ℝ) - ((turanGraph n (r - 1)).edgeFinset.card : ℝ) ≤
        (#((turanGraph n (r - 1)).edgeFinset ∆ T.edgeFinset) : ℝ) := by
      have hcard_nat : #T.edgeFinset - #(turanGraph n (r - 1)).edgeFinset ≤
          #((turanGraph n (r - 1)).edgeFinset ∆ T.edgeFinset) := by
        have hsub : T.edgeFinset \ (turanGraph n (r - 1)).edgeFinset ⊆
            (turanGraph n (r - 1)).edgeFinset ∆ T.edgeFinset :=
          Finset.symmDiff_subset_sdiff'
        have hdiff_le : #T.edgeFinset - #(turanGraph n (r - 1)).edgeFinset ≤
            #(T.edgeFinset \ (turanGraph n (r - 1)).edgeFinset) := by
          have := Finset.card_le_card_sdiff_add_card (s := T.edgeFinset)
            (t := (turanGraph n (r - 1)).edgeFinset)
          omega
        exact hdiff_le.trans (Finset.card_le_card hsub)
      have hle_real : (#T.edgeFinset : ℝ) - ((turanGraph n (r - 1)).edgeFinset.card : ℝ) ≤
          ((#T.edgeFinset - #(turanGraph n (r - 1)).edgeFinset : ℕ) : ℝ) := by
        by_cases h : (turanGraph n (r - 1)).edgeFinset.card ≤ T.edgeFinset.card
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
          have : (#T.edgeFinset : ℝ) ≤ ((turanGraph n (r - 1)).edgeFinset.card : ℝ) := by
            exact_mod_cast le_of_not_ge h
          linarith
      exact hle_real.trans (Nat.cast_le.mpr hcard_nat)
    have hdiff_id : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) -
        (1 - 1 / ((r - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) =
        (1 / (2 * (r : ℝ) * ((r : ℝ) - 1))) * (n : ℝ) ^ 2 := by
      rw [hr1_cast]
      have : (r : ℝ) ≠ 0 := by linarith
      have : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith

end Witnesses

end SimpleGraph
