/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Beineke's Forbidden Subgraphs and the van Rooij–Wilf Odd-Triangle Condition

This module defines Beineke's nine minimal forbidden induced subgraphs `beinekeL1` through
`beinekeL9` (`PaperLib.SimpleGraph.beinekeGraph`, `PaperLib.SimpleGraph.IsBeinekeFree`) and the
`[DecidableEq]`-free odd-triangle / van Rooij–Wilf condition
(`PaperLib.SimpleGraph.IsOddTriangleTriple`, `PaperLib.SimpleGraph.IsVanRooijWilf`) on canonical
Mathlib `SimpleGraph` carriers under standard Lean axioms, bridging directly to
`PaperLib.Combinatorics.SimpleGraph.LineGraph.{Krausz,Whitney}`.

## Main declarations

- **Line-graph bridges and indexed Krausz covers**:
  `PaperLib.SimpleGraph.Embedding.isLineGraph`, `PaperLib.SimpleGraph.isLineGraph_top`,
  `PaperLib.SimpleGraph.exists_isKrauszPartition_of_indexed_cliques`,
  `PaperLib.SimpleGraph.isLineGraph_of_finset_krausz`,
  `PaperLib.SimpleGraph.isLineGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.IsLineGraph.isClawFree`.
- **Beineke's nine forbidden induced subgraphs**:
  `PaperLib.SimpleGraph.beinekeL1` through `PaperLib.SimpleGraph.beinekeL9`,
  `PaperLib.SimpleGraph.beinekeOrder`, `PaperLib.SimpleGraph.beinekeGraph`,
  `PaperLib.SimpleGraph.isClawFree_iff_isInducedSubgraphFree_beinekeL1`,
  `PaperLib.SimpleGraph.IsBeinekeFree`, `PaperLib.SimpleGraph.isBeinekeFree_def`,
  `PaperLib.SimpleGraph.isBeinekeFree_iff`,
  `PaperLib.SimpleGraph.isBeinekeFree_iff_forall_beinekeGraph`,
  `PaperLib.SimpleGraph.Iso.isBeinekeFree_iff`,
  `PaperLib.SimpleGraph.Embedding.isBeinekeFree`,
  `PaperLib.SimpleGraph.IsBeinekeFree.induce`.
- **Odd-triangle triples and the van Rooij–Wilf condition**:
  `PaperLib.SimpleGraph.IsOddTriangleTriple`, `PaperLib.SimpleGraph.isOddTriangleTriple_def`,
  `PaperLib.SimpleGraph.isOddTriangleTriple_iff`,
  `PaperLib.SimpleGraph.isOddTriangleTriple_iff_isOddTriangle`,
  `PaperLib.SimpleGraph.IsOddTriangleTriple.symm_ab`,
  `PaperLib.SimpleGraph.IsOddTriangleTriple.symm_bc`,
  `PaperLib.SimpleGraph.IsOddTriangleTriple.symm_ac`,
  `PaperLib.SimpleGraph.IsVanRooijWilf`, `PaperLib.SimpleGraph.isVanRooijWilf_def`,
  `PaperLib.SimpleGraph.isVanRooijWilf_iff`,
  `PaperLib.SimpleGraph.Embedding.isVanRooijWilf`,
  `PaperLib.SimpleGraph.Iso.isVanRooijWilf_iff`,
  `PaperLib.SimpleGraph.IsLineGraph.isVanRooijWilf`.
- **Witnesses**:
  `PaperLib.SimpleGraph.isBeinekeFree_top`, `PaperLib.SimpleGraph.isBeinekeFree_bot`,
  `PaperLib.SimpleGraph.isVanRooijWilf_top`,
  `PaperLib.SimpleGraph.not_isBeinekeFree_beinekeL1`,
  `PaperLib.SimpleGraph.not_isLineGraph_beinekeL1`.

## References

* Lowell W. Beineke, *Characterizations of derived graphs*, Journal of Combinatorial Theory
  (1970), DOI `10.1016/s0021-9800(70)80019-9`.
* A. C. M. van Rooij and H. S. Wilf, *The interchange graph of a finite graph*, Acta Mathematica
  Academiae Scientiarum Hungaricae (1965), DOI `10.1007/bf01904834`.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer Berlin Heidelberg
  (2017), DOI `10.1007/978-3-662-53622-3`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
* Hany Ibrahim, Peter Tittmann, *Edge Contraction and Line Graphs*, arXiv:2212.10354 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### 1. Induced Embeddings, Indexed Clique Covers, and Claw-Freeness of Line Graphs -/

section LineGraphBridges

/-- Any graph admitting an induced embedding into a line graph is a line graph. -/
theorem Embedding.isLineGraph {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsLineGraph H) : IsLineGraph G := by
  let e : G ≃g H.induce (Set.range f) :=
    ⟨Equiv.ofInjective f f.injective, fun {a b} ↦ f.map_rel_iff'⟩
  exact (Iso.isLineGraph_iff e).mpr (hH.induce (Set.range f))

/-- Every complete graph `⊤ : SimpleGraph V` is a line graph. -/
theorem isLineGraph_top (V : Type u) : IsLineGraph (⊤ : SimpleGraph V) :=
  isLineGraph_completeGraph V

/-- Any indexed family `C : ι → Set V` of cliques covering every edge of `G` at a unique index and
containing every vertex at most twice yields a Krausz partition `ℐ : Set (Set V)` of `G`. -/
theorem exists_isKrauszPartition_of_indexed_cliques {V : Type u} {ι : Type v}
    {G : SimpleGraph V} (C : ι → Set V)
    (hcl : ∀ i : ι, G.IsClique (C i))
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → ∃! i : ι, u ∈ C i ∧ v ∈ C i)
    (hdeg : ∀ v : V, ∀ i j k : ι, v ∈ C i → v ∈ C j → v ∈ C k → i = j ∨ i = k ∨ j = k) :
    ∃ ℐ : Set (Set V), IsKrauszPartition G ℐ := by
  refine ⟨{S : Set V | ∃ i : ι, C i = S}, isKrauszPartition_iff_triple.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro S ⟨i, rfl⟩
    exact hcl i
  · intro u v huv
    obtain ⟨i, ⟨hui, hvi⟩, huniq⟩ := hedge huv
    refine ⟨C i, ⟨⟨i, rfl⟩, hui, hvi⟩, ?_⟩
    rintro S ⟨⟨j, rfl⟩, huj, hvj⟩
    exact congrArg C (huniq j ⟨huj, hvj⟩)
  · rintro v _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hvi hvj hvk
    rcases hdeg v i j k hvi hvj hvk with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Finite-family specialization of Krausz's theorem: if `C : Fin m → Finset V` is a finite family
of cliques partitioning the edges of `G` such that every vertex lies in at most two cliques, then
`G` is a line graph. -/
theorem isLineGraph_of_finset_krausz {V : Type u} {m : ℕ} (G : SimpleGraph V)
    (C : Fin m → Finset V)
    (hcl : ∀ i : Fin m, G.IsClique (C i : Set V))
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → ∃! i : Fin m, u ∈ C i ∧ v ∈ C i)
    (hdeg : ∀ v : V, ∀ i j k : Fin m, v ∈ C i → v ∈ C j → v ∈ C k → i = j ∨ i = k ∨ j = k) :
    IsLineGraph G :=
  (isLineGraph_iff_exists_isKrauszPartition G).mpr
    (exists_isKrauszPartition_of_indexed_cliques (fun i ↦ (C i : Set V)) hcl hedge hdeg)

/-- The `4`-cycle `cycleGraph 4` is a line graph, witnessed by its four edges as `2`-cliques. -/
theorem isLineGraph_cycleGraph_four : IsLineGraph (cycleGraph 4) := by
  let C : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {3, 0}]
  refine isLineGraph_of_finset_krausz (cycleGraph 4) C (by decide) ?_ (by decide)
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd hj (by decide)⟩
    | exact ⟨1, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd hj (by decide)⟩
    | exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd hj (by decide)⟩
    | exact ⟨3, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd hj (by decide)⟩

private lemma lineGraph_isClawFree {W : Type v} (H : SimpleGraph W) : H.lineGraph.IsClawFree := by
  classical
  intro e t hsub ⟨hind, hcard⟩
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨_, v₁, hv₁e, hv₁⟩ := lineGraph_adj_iff_exists.mp (hsub (by simp) : H.lineGraph.Adj e e₁)
  obtain ⟨_, v₂, hv₂e, hv₂⟩ := lineGraph_adj_iff_exists.mp (hsub (by simp) : H.lineGraph.Adj e e₂)
  obtain ⟨_, v₃, hv₃e, hv₃⟩ := lineGraph_adj_iff_exists.mp (hsub (by simp) : H.lineGraph.Adj e e₃)
  rcases e with ⟨x, hx⟩
  induction x using Sym2.ind with
  | _ u w =>
    simp only [Sym2.mem_iff] at hv₁e hv₂e hv₃e
    rcases hv₁e with rfl | rfl <;> rcases hv₂e with rfl | rfl <;> rcases hv₃e with rfl | rfl
    · exact hind (by simp) (by simp) h12 (lineGraph_adj_iff_exists.mpr ⟨h12, _, hv₁, hv₂⟩)
    · exact hind (by simp) (by simp) h12 (lineGraph_adj_iff_exists.mpr ⟨h12, _, hv₁, hv₂⟩)
    · exact hind (by simp) (by simp) h13 (lineGraph_adj_iff_exists.mpr ⟨h13, _, hv₁, hv₃⟩)
    · exact hind (by simp) (by simp) h23 (lineGraph_adj_iff_exists.mpr ⟨h23, _, hv₂, hv₃⟩)
    · exact hind (by simp) (by simp) h23 (lineGraph_adj_iff_exists.mpr ⟨h23, _, hv₂, hv₃⟩)
    · exact hind (by simp) (by simp) h13 (lineGraph_adj_iff_exists.mpr ⟨h13, _, hv₁, hv₃⟩)
    · exact hind (by simp) (by simp) h12 (lineGraph_adj_iff_exists.mpr ⟨h12, _, hv₁, hv₂⟩)
    · exact hind (by simp) (by simp) h12 (lineGraph_adj_iff_exists.mpr ⟨h12, _, hv₁, hv₂⟩)

/-- Every line graph is claw-free. -/
theorem IsLineGraph.isClawFree {V : Type u} {G : SimpleGraph V} (hG : IsLineGraph G) :
    G.IsClawFree := by
  rcases hG with ⟨W, H, ⟨e⟩⟩
  exact e.isClawFree_iff.mpr (lineGraph_isClawFree H)

end LineGraphBridges

/-! ### 2. Beineke's Nine Forbidden Induced Subgraphs -/

section BeinekeGraphs

/-- Beineke's forbidden induced subgraph $L_1$ (the claw $K_{1,3}$ on `Fin 4`, degree sequence
`[1, 1, 1, 3]`): edges `{0,1}, {0,2}, {0,3}`. -/
@[expose] def beinekeL1 : SimpleGraph (Fin 4) where
  Adj a b := ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × Fin 4)).any
    (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_2$ on `Fin 5` (degree sequence `[2, 3, 3, 3, 3]`):
edges `{4,0}, {0,3}, {4,1}, {1,3}, {4,2}, {2,3}, {2,1}`. -/
@[expose] def beinekeL2 : SimpleGraph (Fin 5) where
  Adj a b :=
    ([(4, 0), (0, 3), (4, 1), (1, 3), (4, 2), (2, 3), (2, 1)] : List (Fin 5 × Fin 5)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_3$ on `Fin 6` (degree sequence `[2, 2, 3, 3, 3, 3]`):
edges `{4,5}, {5,0}, {0,3}, {4,1}, {1,3}, {4,2}, {2,3}, {2,1}`. -/
@[expose] def beinekeL3 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(4, 5), (5, 0), (0, 3), (4, 1), (1, 3), (4, 2), (2, 3), (2, 1)] : List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_4$ on `Fin 6` (degree sequence `[1, 1, 3, 3, 3, 3]`):
edges `{4,5}, {0,3}, {4,1}, {1,3}, {4,2}, {2,3}, {2,1}`. -/
@[expose] def beinekeL4 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(4, 5), (0, 3), (4, 1), (1, 3), (4, 2), (2, 3), (2, 1)] : List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_5$ on `Fin 6` (degree sequence `[1, 3, 3, 3, 4, 4]`):
edges `{0,1}, {1,2}, {2,3}, {3,1}, {3,4}, {4,5}, {5,2}, {2,4}, {3,5}`. -/
@[expose] def beinekeL5 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(0, 1), (1, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 2), (2, 4), (3, 5)] :
      List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_6$ on `Fin 6` (degree sequence `[3, 3, 3, 3, 5, 5]`):
edges `{0,1}, {1,2}, {2,3}, {3,0}, {0,2}, {3,1}, {3,4}, {4,5}, {5,2}, {2,4}, {3,5}`. -/
@[expose] def beinekeL6 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (3, 1), (3, 4), (4, 5), (5, 2), (2, 4), (3, 5)] :
      List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_7$ on `Fin 6` (degree sequence `[2, 2, 3, 3, 4, 4]`):
edges `{0,1}, {1,2}, {2,3}, {3,0}, {0,2}, {3,4}, {4,5}, {3,5}, {5,2}`. -/
@[expose] def beinekeL7 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (3, 4), (4, 5), (3, 5), (5, 2)] :
      List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_8$ ($K_5 - e$ on `Fin 5`, degree sequence
`[3, 3, 4, 4, 4]`): edges `{0,1}, {1,2}, {2,0}, {0,3}, {3,1}, {3,2}, {2,4}, {4,0}, {4,1}`. -/
@[expose] def beinekeL8 : SimpleGraph (Fin 5) where
  Adj a b :=
    ([(0, 1), (1, 2), (2, 0), (0, 3), (3, 1), (3, 2), (2, 4), (4, 0), (4, 1)] :
      List (Fin 5 × Fin 5)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Beineke's forbidden induced subgraph $L_9$ (the 5-wheel $W_5$ on `Fin 6`, degree sequence
`[3, 3, 3, 3, 3, 5]`): edges `{1,2}, {2,3}, {3,4}, {4,5}, {5,1}, {1,0}, {0,2}, {3,0}, {0,4},
{0,5}`. -/
@[expose] def beinekeL9 : SimpleGraph (Fin 6) where
  Adj a b :=
    ([(1, 2), (2, 3), (3, 4), (4, 5), (5, 1), (1, 0), (0, 2), (3, 0), (0, 4), (0, 5)] :
      List (Fin 6 × Fin 6)).any
      (fun p ↦ (a == p.1 && b == p.2) || (a == p.2 && b == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `beinekeL1`. -/
instance instDecidableRelBeinekeL1 : DecidableRel beinekeL1.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL2`. -/
instance instDecidableRelBeinekeL2 : DecidableRel beinekeL2.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL3`. -/
instance instDecidableRelBeinekeL3 : DecidableRel beinekeL3.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL4`. -/
instance instDecidableRelBeinekeL4 : DecidableRel beinekeL4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL5`. -/
instance instDecidableRelBeinekeL5 : DecidableRel beinekeL5.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL6`. -/
instance instDecidableRelBeinekeL6 : DecidableRel beinekeL6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL7`. -/
instance instDecidableRelBeinekeL7 : DecidableRel beinekeL7.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL8`. -/
instance instDecidableRelBeinekeL8 : DecidableRel beinekeL8.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable adjacency instance for `beinekeL9`. -/
instance instDecidableRelBeinekeL9 : DecidableRel beinekeL9.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Vertex counts of Beineke's nine forbidden induced subgraphs `beinekeL1` through `beinekeL9`
indexed by `Fin 9`. -/
@[expose] def beinekeOrder : Fin 9 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 5
  | ⟨8, _⟩ => 6

/-- Indexed family of Beineke's nine minimal forbidden induced subgraphs `beinekeL1` through
`beinekeL9`. -/
@[expose] def beinekeGraph : (i : Fin 9) → SimpleGraph (Fin (beinekeOrder i))
  | ⟨0, _⟩ => beinekeL1
  | ⟨1, _⟩ => beinekeL2
  | ⟨2, _⟩ => beinekeL3
  | ⟨3, _⟩ => beinekeL4
  | ⟨4, _⟩ => beinekeL5
  | ⟨5, _⟩ => beinekeL6
  | ⟨6, _⟩ => beinekeL7
  | ⟨7, _⟩ => beinekeL8
  | ⟨8, _⟩ => beinekeL9

/-- Decidable adjacency instance for every graph in `beinekeGraph`. -/
instance instDecidableRelBeinekeGraphAdj (i : Fin 9) : DecidableRel (beinekeGraph i).Adj :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel beinekeL1.Adj)
  | ⟨1, _⟩ => inferInstanceAs (DecidableRel beinekeL2.Adj)
  | ⟨2, _⟩ => inferInstanceAs (DecidableRel beinekeL3.Adj)
  | ⟨3, _⟩ => inferInstanceAs (DecidableRel beinekeL4.Adj)
  | ⟨4, _⟩ => inferInstanceAs (DecidableRel beinekeL5.Adj)
  | ⟨5, _⟩ => inferInstanceAs (DecidableRel beinekeL6.Adj)
  | ⟨6, _⟩ => inferInstanceAs (DecidableRel beinekeL7.Adj)
  | ⟨7, _⟩ => inferInstanceAs (DecidableRel beinekeL8.Adj)
  | ⟨8, _⟩ => inferInstanceAs (DecidableRel beinekeL9.Adj)

/-- A graph is claw-free if and only if it is induced-`beinekeL1`-free. -/
theorem isClawFree_iff_isInducedSubgraphFree_beinekeL1 {V : Type*} (G : SimpleGraph V) :
    G.IsClawFree ↔ G.IsInducedSubgraphFree beinekeL1 := by
  classical
  rw [isClawFree_iff, isInducedSubgraphFree_iff, isEmpty_iff]
  constructor
  · intro hcf f
    let t : Finset V := {f 1, f 2, f 3}
    have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
    have h13 : f 1 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
    have h23 : f 2 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
    have hcard : t.card = 3 := by simp [t, Finset.card_insert_of_notMem, h12, h13, h23]
    have hsub : (t : Set V) ⊆ G.neighborSet (f 0) := by
      intro x hx
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact f.map_rel_iff.mpr (by decide)
    have hind : G.IsIndepSet (t : Set V) := by
      intro x hx y hy hxy hadj
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact hxy rfl | exact absurd (f.map_rel_iff.mp hadj) (by decide)
    exact hcf (f 0) t hsub ⟨hind, hcard⟩
  · intro hfree v t hsub ⟨hind, hcard⟩
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
    have hv1 : G.Adj v x₁ := hsub (by simp)
    have hv2 : G.Adj v x₂ := hsub (by simp)
    have hv3 : G.Adj v x₃ := hsub (by simp)
    have hn12 : ¬ G.Adj x₁ x₂ := hind (by simp) (by simp) h12
    have hn13 : ¬ G.Adj x₁ x₃ := hind (by simp) (by simp) h13
    have hn23 : ¬ G.Adj x₂ x₃ := hind (by simp) (by simp) h23
    let fn : Fin 4 → V := ![v, x₁, x₂, x₃]
    have hfn_inj : Function.Injective fn := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [fn] at hab
      all_goals first
        | rfl
        | exact absurd hab hv1.ne | exact absurd hab.symm hv1.ne
        | exact absurd hab hv2.ne | exact absurd hab.symm hv2.ne
        | exact absurd hab hv3.ne | exact absurd hab.symm hv3.ne
        | exact absurd hab h12 | exact absurd hab.symm h12
        | exact absurd hab h13 | exact absurd hab.symm h13
        | exact absurd hab h23 | exact absurd hab.symm h23
    refine hfree ⟨⟨fn, hfn_inj⟩, fun {a b} ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> dsimp [fn]
    · simp
    · exact iff_of_true hv1 (by decide)
    · exact iff_of_true hv2 (by decide)
    · exact iff_of_true hv3 (by decide)
    · exact iff_of_true hv1.symm (by decide)
    · simp
    · exact iff_of_false hn12 (by decide)
    · exact iff_of_false hn13 (by decide)
    · exact iff_of_true hv2.symm (by decide)
    · exact iff_of_false (fun h ↦ hn12 h.symm) (by decide)
    · simp
    · exact iff_of_false hn23 (by decide)
    · exact iff_of_true hv3.symm (by decide)
    · exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
    · exact iff_of_false (fun h ↦ hn23 h.symm) (by decide)
    · simp

/-- A simple graph `G` is **Beineke-free** if it contains none of Beineke's nine minimal forbidden
induced subgraphs `beinekeL1` through `beinekeL9`. -/
@[expose] def IsBeinekeFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree beinekeL1 ∧
  G.IsInducedSubgraphFree beinekeL2 ∧
  G.IsInducedSubgraphFree beinekeL3 ∧
  G.IsInducedSubgraphFree beinekeL4 ∧
  G.IsInducedSubgraphFree beinekeL5 ∧
  G.IsInducedSubgraphFree beinekeL6 ∧
  G.IsInducedSubgraphFree beinekeL7 ∧
  G.IsInducedSubgraphFree beinekeL8 ∧
  G.IsInducedSubgraphFree beinekeL9

lemma isBeinekeFree_def {V : Type*} (G : SimpleGraph V) :
    IsBeinekeFree G =
      (G.IsInducedSubgraphFree beinekeL1 ∧
       G.IsInducedSubgraphFree beinekeL2 ∧
       G.IsInducedSubgraphFree beinekeL3 ∧
       G.IsInducedSubgraphFree beinekeL4 ∧
       G.IsInducedSubgraphFree beinekeL5 ∧
       G.IsInducedSubgraphFree beinekeL6 ∧
       G.IsInducedSubgraphFree beinekeL7 ∧
       G.IsInducedSubgraphFree beinekeL8 ∧
       G.IsInducedSubgraphFree beinekeL9) := rfl

@[grind =] lemma isBeinekeFree_iff {V : Type*} (G : SimpleGraph V) :
    IsBeinekeFree G ↔
      G.IsInducedSubgraphFree beinekeL1 ∧
      G.IsInducedSubgraphFree beinekeL2 ∧
      G.IsInducedSubgraphFree beinekeL3 ∧
      G.IsInducedSubgraphFree beinekeL4 ∧
      G.IsInducedSubgraphFree beinekeL5 ∧
      G.IsInducedSubgraphFree beinekeL6 ∧
      G.IsInducedSubgraphFree beinekeL7 ∧
      G.IsInducedSubgraphFree beinekeL8 ∧
      G.IsInducedSubgraphFree beinekeL9 := Iff.rfl

/-- `G` is Beineke-free if and only if `G` is induced-subgraph-free of `beinekeGraph i` for every
`i : Fin 9`. -/
theorem isBeinekeFree_iff_forall_beinekeGraph {V : Type*} (G : SimpleGraph V) :
    IsBeinekeFree G ↔ ∀ i : Fin 9, G.IsInducedSubgraphFree (beinekeGraph i) := by
  rw [isBeinekeFree_iff]
  refine ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ i ↦ ?_,
    fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩⟩
  fin_cases i <;> assumption

/-- Being Beineke-free is preserved under graph isomorphism. -/
lemma Iso.isBeinekeFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBeinekeFree G ↔ IsBeinekeFree H := by
  simp only [PaperLib.SimpleGraph.isBeinekeFree_iff, e.isInducedSubgraphFree_iff_left]

/-- Being Beineke-free is hereditary under induced embeddings. -/
lemma Embedding.isBeinekeFree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsBeinekeFree H) : IsBeinekeFree G := by
  rcases hH with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1.of_embedding f, h2.of_embedding f, h3.of_embedding f, h4.of_embedding f,
    h5.of_embedding f, h6.of_embedding f, h7.of_embedding f, h8.of_embedding f, h9.of_embedding f⟩

/-- Every induced subgraph of a Beineke-free graph is Beineke-free. -/
lemma IsBeinekeFree.induce {V : Type*} {G : SimpleGraph V} (hG : IsBeinekeFree G) (s : Set V) :
    IsBeinekeFree (G.induce s) :=
  Embedding.isBeinekeFree (_root_.SimpleGraph.Embedding.induce s) hG

end BeinekeGraphs

/-! ### 3. Odd-Triangle Triples and the van Rooij–Wilf Condition -/

section VanRooijWilf

variable {V W : Type*}

/-- A triple `(a, b, c)` of vertices in `G` forms an **odd triangle** if `{a, b, c}` is a triangle
in `G` and there exists a vertex `x` adjacent to an odd number (`1` or `3`) of vertices in
`{a, b, c}`. -/
@[expose] def IsOddTriangleTriple (G : SimpleGraph V) (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
    ∃ x : V,
      (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) ∨
      (G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨
      (¬ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c) ∨
      (¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c)

lemma isOddTriangleTriple_def (G : SimpleGraph V) (a b c : V) :
    IsOddTriangleTriple G a b c =
      (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        ∃ x : V,
          (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) ∨
          (G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨
          (¬ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c) ∨
          (¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c)) := rfl

@[grind =] lemma isOddTriangleTriple_iff (G : SimpleGraph V) (a b c : V) :
    IsOddTriangleTriple G a b c ↔
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        ∃ x : V,
          (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) ∨
          (G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨
          (¬ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c) ∨
          (¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c) := Iff.rfl

/-- Symmetry of `IsOddTriangleTriple` swapping the first two vertices. -/
lemma IsOddTriangleTriple.symm_ab {G : SimpleGraph V} {a b c : V}
    (h : IsOddTriangleTriple G a b c) : IsOddTriangleTriple G b a c := by
  rcases h with ⟨hab, hac, hbc, x, hx⟩
  exact ⟨hab.symm, hbc, hac, x, by tauto⟩

/-- Symmetry of `IsOddTriangleTriple` swapping the last two vertices. -/
lemma IsOddTriangleTriple.symm_bc {G : SimpleGraph V} {a b c : V}
    (h : IsOddTriangleTriple G a b c) : IsOddTriangleTriple G a c b := by
  rcases h with ⟨hab, hac, hbc, x, hx⟩
  exact ⟨hac, hab, hbc.symm, x, by tauto⟩

/-- Symmetry of `IsOddTriangleTriple` swapping the first and third vertices. -/
lemma IsOddTriangleTriple.symm_ac {G : SimpleGraph V} {a b c : V}
    (h : IsOddTriangleTriple G a b c) : IsOddTriangleTriple G c b a :=
  h.symm_ab.symm_bc.symm_ab

private lemma odd_ncard_triple_iff [DecidableEq V] {G : SimpleGraph V} {a b c x : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Odd ({y : V | y ∈ ({a, b, c} : Finset V) ∧ G.Adj x y}.ncard) ↔
      (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) ∨
      (G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨
      (¬ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c) ∨
      (¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c) := by
  classical
  have hfin : {y : V | y ∈ ({a, b, c} : Finset V) ∧ G.Adj x y} =
      (({a, b, c} : Finset V).filter (G.Adj x) : Set V) := by
    ext y; simp
  rw [hfin, Set.ncard_coe_finset]
  by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b <;> by_cases hc : G.Adj x c <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hab, hac, hbc, ha, hb, hc,
      (by decide : Odd 3), (by decide : ¬ Odd 2), (by decide : Odd 1), (by decide : ¬ Odd 0)]

/-- Equivalence between the `[DecidableEq]`-free vertex-triple predicate `IsOddTriangleTriple` and
`PaperLib.SimpleGraph.IsOddTriangle` on the `3`-element finset `{a, b, c}`. -/
theorem isOddTriangleTriple_iff_isOddTriangle [DecidableEq V] {G : SimpleGraph V} {a b c : V} :
    IsOddTriangleTriple G a b c ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IsOddTriangle G ({a, b, c} : Finset V) := by
  constructor
  · rintro ⟨hab, hac, hbc, x, hx⟩
    have hcl : G.IsNClique 3 ({a, b, c} : Finset V) := by
      refine ⟨fun u hu v hv huv ↦ ?_,
        by simp [Finset.card_insert_of_notMem, hab.ne, hac.ne, hbc.ne]⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl huv | exact hab | exact hab.symm
        | exact hac | exact hac.symm | exact hbc | exact hbc.symm
    have hx_notMem : x ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;>
        rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      all_goals first
        | exact G.loopless.irrefl _ h1 | exact G.loopless.irrefl _ h2
        | exact G.loopless.irrefl _ h3 | exact h2 hab | exact h3 hac
        | exact h1 hab.symm | exact h3 hbc | exact h1 hac.symm | exact h2 hbc.symm
    exact ⟨hab.ne, hac.ne, hbc.ne, hcl, x, hx_notMem,
      (odd_ncard_triple_iff hab.ne hac.ne hbc.ne).mpr hx⟩
  · rintro ⟨hab_ne, hac_ne, hbc_ne, hcl, x, _, hodd⟩
    exact ⟨hcl.isClique (by simp) (by simp) hab_ne, hcl.isClique (by simp) (by simp) hac_ne,
      hcl.isClique (by simp) (by simp) hbc_ne, x,
          (odd_ncard_triple_iff hab_ne hac_ne hbc_ne).mp hodd⟩

private lemma isOddTriangleTriple_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {a b c : V} (h : IsOddTriangleTriple G a b c) :
    IsOddTriangleTriple H (f a) (f b) (f c) := by
  rcases h with ⟨hab, hac, hbc, x, hx⟩
  refine ⟨f.map_rel_iff.mpr hab, f.map_rel_iff.mpr hac, f.map_rel_iff.mpr hbc, f x, ?_⟩
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨f.map_rel_iff.mpr h1, f.map_rel_iff.mpr h2, f.map_rel_iff.mpr h3⟩
  · exact Or.inr (Or.inl ⟨f.map_rel_iff.mpr h1, mt f.map_rel_iff.mp h2, mt f.map_rel_iff.mp h3⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨mt f.map_rel_iff.mp h1, f.map_rel_iff.mpr h2, mt f.map_rel_iff.mp h3⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨mt f.map_rel_iff.mp h1, mt f.map_rel_iff.mp h2, f.map_rel_iff.mpr h3⟩))

/-- A graph `G` satisfies the **van Rooij–Wilf condition** if `G` is claw-free and whenever two
distinct odd triangles `{a, b, c}` and `{a, b, d}` share an edge `{a, b}`, the opposite vertices
`c` and `d` are adjacent (i.e., no two odd triangles share an edge in an induced diamond). -/
@[expose] def IsVanRooijWilf (G : SimpleGraph V) : Prop :=
  G.IsClawFree ∧
    ∀ ⦃a b c d : V⦄,
      IsOddTriangleTriple G a b c → IsOddTriangleTriple G a b d → c ≠ d → G.Adj c d

lemma isVanRooijWilf_def (G : SimpleGraph V) :
    IsVanRooijWilf G =
      (G.IsClawFree ∧
        ∀ ⦃a b c d : V⦄,
          IsOddTriangleTriple G a b c → IsOddTriangleTriple G a b d → c ≠ d → G.Adj c d) := rfl

@[grind =] lemma isVanRooijWilf_iff (G : SimpleGraph V) :
    IsVanRooijWilf G ↔
      G.IsClawFree ∧
        ∀ ⦃a b c d : V⦄,
          IsOddTriangleTriple G a b c → IsOddTriangleTriple G a b d → c ≠ d → G.Adj c d :=
  Iff.rfl

/-- Being van Rooij–Wilf is hereditary under induced embeddings. -/
theorem Embedding.isVanRooijWilf {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsVanRooijWilf H) : IsVanRooijWilf G := by
  refine ⟨?_, fun a b c d habc habd hcd ↦
    f.map_rel_iff.mp (hH.2 (isOddTriangleTriple_map f habc) (isOddTriangleTriple_map f habd)
      (f.injective.ne hcd))⟩
  rw [isClawFree_iff_isInducedSubgraphFree_beinekeL1]
  exact ((isClawFree_iff_isInducedSubgraphFree_beinekeL1 H).mp hH.1).of_embedding f

/-- The van Rooij–Wilf condition is invariant under graph isomorphism. -/
lemma Iso.isVanRooijWilf_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsVanRooijWilf G ↔ IsVanRooijWilf H :=
  ⟨fun h ↦ Embedding.isVanRooijWilf e.symm.toEmbedding h,
    fun h ↦ Embedding.isVanRooijWilf e.toEmbedding h⟩

private lemma sym2_eq_of_mem_mem {x : Sym2 W} {u v : W} (huv : u ≠ v)
    (hu : u ∈ x) (hv : v ∈ x) : x = s(u, v) := by
  induction x using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

private lemma sym2_mem_eq_of_adj {H : SimpleGraph W} {a b : H.edgeSet}
    {u v : W} (huv : u ≠ v) (hu : u ∈ (a : Sym2 W)) (hv : v ∈ (a : Sym2 W))
    (hbu : u ∈ (b : Sym2 W)) (hbv : v ∈ (b : Sym2 W)) : a = b :=
  Subtype.ext ((sym2_eq_of_mem_mem huv hu hv).trans (sym2_eq_of_mem_mem huv hbu hbv).symm)

private lemma lineGraph_triangle_star_or_k3 {H : SimpleGraph W} {a b c : H.edgeSet}
    (hab : H.lineGraph.Adj a b) (hac : H.lineGraph.Adj a c) (hbc : H.lineGraph.Adj b c) :
    (∃ w : W, w ∈ (a : Sym2 W) ∧ w ∈ (b : Sym2 W) ∧ w ∈ (c : Sym2 W)) ∨
    (∃ u v w : W, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (a : Sym2 W) = s(u, v) ∧ (b : Sym2 W) = s(u, w) ∧ (c : Sym2 W) = s(v, w)) := by
  obtain ⟨hneab, u, hua, hub⟩ := lineGraph_adj_iff_exists.mp hab
  by_cases huc : u ∈ (c : Sym2 W)
  · exact Or.inl ⟨u, hua, hub, huc⟩
  · obtain ⟨_, v, hva, hvc⟩ := lineGraph_adj_iff_exists.mp hac
    obtain ⟨_, w, hwb, hwc⟩ := lineGraph_adj_iff_exists.mp hbc
    have huv : u ≠ v := fun h ↦ huc (h ▸ hvc)
    have huw : u ≠ w := fun h ↦ huc (h ▸ hwc)
    have ha_eq : (a : Sym2 W) = s(u, v) := sym2_eq_of_mem_mem huv hua hva
    have hb_eq : (b : Sym2 W) = s(u, w) := sym2_eq_of_mem_mem huw hub hwb
    have hvw : v ≠ w := fun h ↦ by subst h; exact hneab (Subtype.ext (ha_eq.trans hb_eq.symm))
    exact Or.inr ⟨u, v, w, huv, huw, hvw, ha_eq, hb_eq, sym2_eq_of_mem_mem hvw hvc hwc⟩

private lemma lineGraph_adj_pair_iff {H : SimpleGraph W} {p q u v : W}
    {hpq : s(p, q) ∈ H.edgeSet} {a : H.edgeSet} (ha : (a : Sym2 W) = s(u, v))
    (hne : (⟨s(p, q), hpq⟩ : H.edgeSet) ≠ a) :
    H.lineGraph.Adj ⟨s(p, q), hpq⟩ a ↔ p = u ∨ p = v ∨ q = u ∨ q = v := by
  rw [lineGraph_adj_iff_exists, ha]
  simp only [hne, ne_eq, not_false_eq_true, true_and, Sym2.mem_iff]
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> tauto, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨p, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨q, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨q, Or.inr rfl, Or.inr rfl⟩

private lemma lineGraph_oddTriangle_is_star {H : SimpleGraph W} {a b c : H.edgeSet}
    (h : IsOddTriangleTriple H.lineGraph a b c) :
    ∃ w : W, w ∈ (a : Sym2 W) ∧ w ∈ (b : Sym2 W) ∧ w ∈ (c : Sym2 W) := by
  rcases h with ⟨hab, hac, hbc, x, hx⟩
  rcases lineGraph_triangle_star_or_k3 hab hac hbc with
    hstar | ⟨u, v, w, huv, huw, hvw, ha, hb, hc⟩
  · exact hstar
  · exfalso
    rcases x with ⟨ex, hex⟩
    induction ex using Sym2.ind with
    | _ p q =>
      have hx_ne_a : (⟨s(p, q), hex⟩ : H.edgeSet) ≠ a := by
        rintro rfl
        rcases hx with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
        · exact H.lineGraph.loopless.irrefl _ h1
        · exact H.lineGraph.loopless.irrefl _ h1
        · exact h3 hac
        · exact h2 hab
      have hx_ne_b : (⟨s(p, q), hex⟩ : H.edgeSet) ≠ b := by
        rintro rfl
        rcases hx with ⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩
        · exact H.lineGraph.loopless.irrefl _ h2
        · exact h3 hbc
        · exact H.lineGraph.loopless.irrefl _ h2
        · exact h1 hab.symm
      have hx_ne_c : (⟨s(p, q), hex⟩ : H.edgeSet) ≠ c := by
        rintro rfl
        rcases hx with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
        · exact H.lineGraph.loopless.irrefl _ h3
        · exact h2 hbc.symm
        · exact h1 hac.symm
        · exact H.lineGraph.loopless.irrefl _ h3
      rw [lineGraph_adj_pair_iff ha hx_ne_a, lineGraph_adj_pair_iff hb hx_ne_b,
        lineGraph_adj_pair_iff hc hx_ne_c] at hx
      rcases hx with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
      · rcases ha' with rfl | rfl | rfl | rfl
        · rcases hc' with h | h | rfl | rfl
          · exact huv h
          · exact huw h
          · exact hx_ne_a (Subtype.ext ha.symm)
          · exact hx_ne_b (Subtype.ext hb.symm)
        · rcases hb' with h | h | rfl | rfl
          · exact huv h.symm
          · exact hvw h
          · exact hx_ne_a (Subtype.ext (Sym2.eq_swap.trans ha.symm))
          · exact hx_ne_c (Subtype.ext hc.symm)
        · rcases hc' with rfl | rfl | h | h
          · exact hx_ne_a (Subtype.ext (Sym2.eq_swap.trans ha.symm))
          · exact hx_ne_b (Subtype.ext (Sym2.eq_swap.trans hb.symm))
          · exact huv h
          · exact huw h
        · rcases hb' with rfl | rfl | h | h
          · exact hx_ne_a (Subtype.ext ha.symm)
          · exact hx_ne_c (Subtype.ext (Sym2.eq_swap.trans hc.symm))
          · exact huv h.symm
          · exact hvw h
      · rcases ha' with rfl | rfl | rfl | rfl <;> tauto
      · rcases hb' with rfl | rfl | rfl | rfl <;> tauto
      · rcases hc' with rfl | rfl | rfl | rfl <;> tauto

/-- Every line graph satisfies the van Rooij–Wilf condition. -/
theorem IsLineGraph.isVanRooijWilf {V : Type u} {G : SimpleGraph V} (hG : IsLineGraph G) :
    IsVanRooijWilf G := by
  rcases hG with ⟨W, H, ⟨e⟩⟩
  refine (Iso.isVanRooijWilf_iff e).mpr ⟨lineGraph_isClawFree H, ?_⟩
  intro a b c d habc habd hcd
  obtain ⟨w₁, hw₁a, hw₁b, hw₁c⟩ := lineGraph_oddTriangle_is_star habc
  obtain ⟨w₂, hw₂a, hw₂b, hw₂d⟩ := lineGraph_oddTriangle_is_star habd
  have hw : w₁ = w₂ := by
    by_contra hne
    exact habc.1.ne (sym2_mem_eq_of_adj hne hw₁a hw₂a hw₁b hw₂b)
  rw [lineGraph_adj_iff_exists]
  exact ⟨hcd, w₁, hw₁c, hw ▸ hw₂d⟩

end VanRooijWilf

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

private lemma top_isInducedSubgraphFree_of_exists_nonadj {V W : Type*} {H : SimpleGraph W}
    (h : ∃ a b : W, a ≠ b ∧ ¬ H.Adj a b) : (⊤ : SimpleGraph V).IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f; rcases h with ⟨a, b, hab, hna⟩
  exact hna (f.map_rel_iff.mp (f.injective.ne hab))

private lemma bot_isInducedSubgraphFree_of_exists_adj {V W : Type*} {H : SimpleGraph W}
    (h : ∃ a b : W, H.Adj a b) : (⊥ : SimpleGraph V).IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f; rcases h with ⟨a, b, ha⟩; exact f.map_rel_iff.mpr ha

/-- Every complete graph is Beineke-free. -/
theorem isBeinekeFree_top (V : Type*) : IsBeinekeFree (⊤ : SimpleGraph V) :=
  ⟨top_isInducedSubgraphFree_of_exists_nonadj ⟨1, 2, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 1, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 1, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 1, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 2, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 4, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨0, 4, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨3, 4, by decide, by decide⟩,
   top_isInducedSubgraphFree_of_exists_nonadj ⟨1, 3, by decide, by decide⟩⟩

/-- Every edgeless graph is Beineke-free. -/
theorem isBeinekeFree_bot (V : Type*) : IsBeinekeFree (⊥ : SimpleGraph V) :=
  ⟨bot_isInducedSubgraphFree_of_exists_adj ⟨0, 1, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨4, 0, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨4, 5, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨4, 5, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨0, 1, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨0, 1, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨0, 1, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨0, 1, by decide⟩,
   bot_isInducedSubgraphFree_of_exists_adj ⟨1, 2, by decide⟩⟩

/-- Every complete graph satisfies the van Rooij–Wilf condition. -/
theorem isVanRooijWilf_top (V : Type*) : IsVanRooijWilf (⊤ : SimpleGraph V) :=
  (isLineGraph_top V).isVanRooijWilf

/-- The claw `beinekeL1` is not Beineke-free. -/
theorem not_isBeinekeFree_beinekeL1 : ¬ IsBeinekeFree beinekeL1 := fun h ↦
  h.1 ⟨_root_.SimpleGraph.Embedding.refl⟩

/-- The claw `beinekeL1` is not a line graph. -/
theorem not_isLineGraph_beinekeL1 : ¬ IsLineGraph beinekeL1 := fun h ↦
  ((isClawFree_iff_isInducedSubgraphFree_beinekeL1 beinekeL1).mp h.isClawFree)
    ⟨_root_.SimpleGraph.Embedding.refl⟩

end Witnesses

end PaperLib.SimpleGraph
