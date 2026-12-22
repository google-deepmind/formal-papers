/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphDesign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Sum

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ringel, Bipartite Ringel, and Graham--Häggkvist Tree-Decomposition Conjectures

This module formalizes the classical tree-decomposition conjectures of Ringel (1963), the
bipartite Ringel conjecture, and the regular and bipartite strengthenings of Graham and
Häggkvist (1989) in terms of `SimpleGraph.IsGraphDesign` and `SimpleGraph.HasGraphDesign`,
together with structural implications from Graham--Häggkvist to the complete and complete-bipartite
Ringel conjectures, universe-polymorphic transport across arbitrary finite tree vertex types, and
unconditional base cases at `s = 0` and `s = 1`.

## Main declarations

* `SimpleGraph.HasFiniteGraphDesign`, `SimpleGraph.hasFiniteGraphDesign_def`,
  `SimpleGraph.hasFiniteGraphDesign_iff`: existence of a finite family of subgraphs forming
  a `G`-design (`SimpleGraph.IsGraphDesign Γ G H`) for some part count `k : ℕ`.
* `SimpleGraph.HasGraphDesign.hasFiniteGraphDesign`,
  `SimpleGraph.HasFiniteGraphDesign.iso_left`,
  `SimpleGraph.HasFiniteGraphDesign.iso_right`: conversion from `HasGraphDesign` and
  invariance under host and pattern graph isomorphisms.
* `SimpleGraph.RingelConjecture`, `SimpleGraph.ringelConjecture_def`,
  `SimpleGraph.ringelConjecture_iff`, `SimpleGraph.RingelConjecture.hasGraphDesign_of_isTree`:
  Ringel's conjecture (1963) that for every tree `T` with `s` edges, the complete graph `K_{2s+1}`
  decomposes into `2s + 1` edge-disjoint copies of `T`, and its universe-polymorphic consequence
  for any finite tree `T : SimpleGraph W` with `s` edges.
* `SimpleGraph.BipartiteRingelConjecture`, `SimpleGraph.bipartiteRingelConjecture_def`,
  `SimpleGraph.bipartiteRingelConjecture_iff`,
  `SimpleGraph.BipartiteRingelConjecture.hasGraphDesign_of_isTree`: the bipartite Ringel
  conjecture that for every tree `T` with `s` edges, `K_{s,s}` decomposes into `s` edge-disjoint
  copies of `T`, and its universe-polymorphic consequence.
* `SimpleGraph.GrahamHaggkvistRegularConjecture`,
  `SimpleGraph.grahamHaggkvistRegularConjecture_def`,
  `SimpleGraph.grahamHaggkvistRegularConjecture_iff`,
  `SimpleGraph.GrahamHaggkvistBipartiteConjecture`,
  `SimpleGraph.grahamHaggkvistBipartiteConjecture_def`,
  `SimpleGraph.grahamHaggkvistBipartiteConjecture_iff`,
  `SimpleGraph.GrahamHaggkvistConjecture`, `SimpleGraph.grahamHaggkvistConjecture_def`,
  `SimpleGraph.grahamHaggkvistConjecture_iff`: the Graham--Häggkvist (1989) conjectures that every
  finite `2s`-regular graph and every finite `s`-regular bipartite graph decompose into copies of
  any `s`-edge tree `T`.
* `SimpleGraph.isRegularOfDegree_top_fin`,
  `SimpleGraph.isRegularOfDegree_completeBipartiteGraph_self`,
  `SimpleGraph.GrahamHaggkvistRegularConjecture.hasFiniteGraphDesign_top`,
  `SimpleGraph.GrahamHaggkvistBipartiteConjecture.hasFiniteGraphDesign_completeBipartiteGraph`:
  degree regularity of `K_{2s+1}` and `K_{V,V}`, and deduction of the complete and
  complete-bipartite decomposition instances from the Graham--Häggkvist conjectures.
* `SimpleGraph.hasGraphDesign_completeBipartiteGraph_zero`,
  `SimpleGraph.completeBipartiteGraphOneIsoPathGraphTwo`,
  `SimpleGraph.hasGraphDesign_completeBipartiteGraph_one_pathGraph_two`: unconditional base cases
  at `s = 0` and `s = 1`.

## References

* Michael Plantholt, Hamidreza Habibi, Benjamin Mussell, *On f-Derangements and Decomposing
  Bipartite Graphs into Paths*, arXiv:2201.02332 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Finite Graph-Design Existence Predicate -/

section HasFiniteGraphDesign

variable {V V' W W' : Type*}

/-- A host graph `Γ` admits a **finite `G`-design** (edge decomposition into finitely many
edge-disjoint copies of `G`) if `Γ` admits a `k`-part `G`-design
(`SimpleGraph.HasGraphDesign Γ G k`) for some natural number `k`. -/
@[expose] def HasFiniteGraphDesign (Γ : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ k : ℕ, HasGraphDesign Γ G k

/-- Definitional expansion of `SimpleGraph.HasFiniteGraphDesign`. -/
theorem hasFiniteGraphDesign_def (Γ : SimpleGraph V) (G : SimpleGraph W) :
    HasFiniteGraphDesign Γ G = ∃ k : ℕ, HasGraphDesign Γ G k :=
  rfl

/-- Characterization of `SimpleGraph.HasFiniteGraphDesign`. -/
theorem hasFiniteGraphDesign_iff {Γ : SimpleGraph V} {G : SimpleGraph W} :
    HasFiniteGraphDesign Γ G ↔ ∃ k : ℕ, HasGraphDesign Γ G k :=
  Iff.rfl

/-- Any `k`-part `G`-design witnesses `SimpleGraph.HasFiniteGraphDesign`. -/
theorem HasGraphDesign.hasFiniteGraphDesign {Γ : SimpleGraph V} {G : SimpleGraph W} {k : ℕ}
    (h : HasGraphDesign Γ G k) : HasFiniteGraphDesign Γ G :=
  ⟨k, h⟩

/-- Host-graph isomorphism transport for `SimpleGraph.HasFiniteGraphDesign`. -/
theorem HasFiniteGraphDesign.iso_left {Γ : SimpleGraph V} {Γ' : SimpleGraph V'}
    {G : SimpleGraph W} (e : Γ ≃g Γ') (h : HasFiniteGraphDesign Γ G) :
    HasFiniteGraphDesign Γ' G := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.iso_left e⟩

/-- Pattern-graph isomorphism transport for `SimpleGraph.HasFiniteGraphDesign`. -/
theorem HasFiniteGraphDesign.iso_right {Γ : SimpleGraph V} {G : SimpleGraph W}
    {G' : SimpleGraph W'} (e : G ≃g G') (h : HasFiniteGraphDesign Γ G) :
    HasFiniteGraphDesign Γ G' := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.iso_right e⟩

end HasFiniteGraphDesign

/-! ### 2. Ringel, Bipartite Ringel, and Graham--Häggkvist Conjectures -/

section Conjectures

/-- **Ringel's Conjecture (1963)**: for every `s : ℕ` and every tree `T` on `s + 1` vertices
(so `T` has `s` edges), the complete graph `K_{2s+1}` decomposes into `2s + 1` edge-disjoint
subgraphs each isomorphic to `T`. -/
@[expose] def RingelConjecture : Prop :=
  ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
    T.IsTree → HasGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1))) T (2 * s + 1)

/-- Definitional expansion of `SimpleGraph.RingelConjecture`. -/
theorem ringelConjecture_def :
    RingelConjecture =
      ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
        T.IsTree → HasGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1))) T (2 * s + 1) :=
  rfl

/-- Characterization of `SimpleGraph.RingelConjecture`. -/
theorem ringelConjecture_iff :
    RingelConjecture ↔
      ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
        T.IsTree → HasGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1))) T (2 * s + 1) :=
  Iff.rfl

/-- **Bipartite Ringel Conjecture**: for every `s : ℕ` and every tree `T` on `s + 1` vertices
(so `T` has `s` edges), the complete bipartite graph `K_{s,s}` decomposes into `s` edge-disjoint
subgraphs each isomorphic to `T`. -/
@[expose] def BipartiteRingelConjecture : Prop :=
  ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
    T.IsTree → HasGraphDesign (completeBipartiteGraph (Fin s) (Fin s)) T s

/-- Definitional expansion of `SimpleGraph.BipartiteRingelConjecture`. -/
theorem bipartiteRingelConjecture_def :
    BipartiteRingelConjecture =
      ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
        T.IsTree → HasGraphDesign (completeBipartiteGraph (Fin s) (Fin s)) T s :=
  rfl

/-- Characterization of `SimpleGraph.BipartiteRingelConjecture`. -/
theorem bipartiteRingelConjecture_iff :
    BipartiteRingelConjecture ↔
      ∀ (s : ℕ) (T : SimpleGraph (Fin (s + 1))),
        T.IsTree → HasGraphDesign (completeBipartiteGraph (Fin s) (Fin s)) T s :=
  Iff.rfl

/-- **Graham--Häggkvist Regular Decomposition Conjecture (1989, Part 1)**: for every `s : ℕ` and
every tree `T` with `s` edges, every finite `2s`-regular simple graph admits an edge decomposition
into subgraphs isomorphic to `T`. -/
@[expose] def GrahamHaggkvistRegularConjecture : Prop :=
  ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
    T.IsTree → Γ.IsRegularOfDegree (2 * s) → HasFiniteGraphDesign Γ T

/-- Definitional expansion of `SimpleGraph.GrahamHaggkvistRegularConjecture`. -/
theorem grahamHaggkvistRegularConjecture_def :
    GrahamHaggkvistRegularConjecture =
      ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
        T.IsTree → Γ.IsRegularOfDegree (2 * s) → HasFiniteGraphDesign Γ T :=
  rfl

/-- Characterization of `SimpleGraph.GrahamHaggkvistRegularConjecture`. -/
theorem grahamHaggkvistRegularConjecture_iff :
    GrahamHaggkvistRegularConjecture ↔
      ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
        T.IsTree → Γ.IsRegularOfDegree (2 * s) → HasFiniteGraphDesign Γ T :=
  Iff.rfl

/-- **Graham--Häggkvist Bipartite Decomposition Conjecture (1989, Part 2)**: for every `s : ℕ` and
every tree `T` with `s` edges, every finite `s`-regular bipartite simple graph admits an edge
decomposition into subgraphs isomorphic to `T`. -/
@[expose] def GrahamHaggkvistBipartiteConjecture : Prop :=
  ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
    T.IsTree → Γ.IsBipartite → Γ.IsRegularOfDegree s → HasFiniteGraphDesign Γ T

/-- Definitional expansion of `SimpleGraph.GrahamHaggkvistBipartiteConjecture`. -/
theorem grahamHaggkvistBipartiteConjecture_def :
    GrahamHaggkvistBipartiteConjecture =
      ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
        T.IsTree → Γ.IsBipartite → Γ.IsRegularOfDegree s → HasFiniteGraphDesign Γ T :=
  rfl

/-- Characterization of `SimpleGraph.GrahamHaggkvistBipartiteConjecture`. -/
theorem grahamHaggkvistBipartiteConjecture_iff :
    GrahamHaggkvistBipartiteConjecture ↔
      ∀ (s n : ℕ) (T : SimpleGraph (Fin (s + 1))) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj],
        T.IsTree → Γ.IsBipartite → Γ.IsRegularOfDegree s → HasFiniteGraphDesign Γ T :=
  Iff.rfl

/-- **Combined Graham--Häggkvist Conjecture (1989)**: conjunction of the `2s`-regular and
`s`-regular bipartite tree-decomposition conjectures. -/
@[expose] def GrahamHaggkvistConjecture : Prop :=
  GrahamHaggkvistRegularConjecture ∧ GrahamHaggkvistBipartiteConjecture

/-- Definitional expansion of `SimpleGraph.GrahamHaggkvistConjecture`. -/
theorem grahamHaggkvistConjecture_def :
    GrahamHaggkvistConjecture =
      (GrahamHaggkvistRegularConjecture ∧ GrahamHaggkvistBipartiteConjecture) :=
  rfl

/-- Characterization of `SimpleGraph.GrahamHaggkvistConjecture`. -/
theorem grahamHaggkvistConjecture_iff :
    GrahamHaggkvistConjecture ↔
      GrahamHaggkvistRegularConjecture ∧ GrahamHaggkvistBipartiteConjecture :=
  Iff.rfl

end Conjectures

/-! ### 3. Universe-Polymorphic Tree Transport and Graham--Häggkvist Implications -/

section Implications

private theorem Iso.isTree {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (hG : G.IsTree) : G'.IsTree :=
  ⟨e.connected_iff.mp hG.connected,
    fun _ p hp ↦ hG.isAcyclic (p.map e.symm.toHom) (hp.map e.symm.injective)⟩

/-- Under `SimpleGraph.RingelConjecture`, any tree `T` on an arbitrary finite vertex type `W` with
`s` edges gives a `(2s + 1)`-part `T`-design of `K_{2s+1}`. -/
theorem RingelConjecture.hasGraphDesign_of_isTree (hR : RingelConjecture)
    {W : Type*} [Finite W] {s : ℕ} (T : SimpleGraph W) [Fintype T.edgeSet]
    (hT : T.IsTree) (hs : T.edgeFinset.card = s) :
    HasGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1))) T (2 * s + 1) := by
  classical
  cases nonempty_fintype W
  have hcard : Fintype.card W = Fintype.card (Fin (s + 1)) := by
    rw [Fintype.card_fin, ← hT.card_edgeFinset, hs]
  let e : W ≃ Fin (s + 1) := Fintype.equivOfCardEq hcard
  let eG : T.map e.toEmbedding ≃g T := (Iso.map e T).symm
  have hTree' : (T.map e.toEmbedding).IsTree := eG.symm.isTree hT
  exact (hR s (T.map e.toEmbedding) hTree').iso_right eG

/-- Under `SimpleGraph.BipartiteRingelConjecture`, any tree `T` on an arbitrary finite vertex type
`W` with `s` edges gives an `s`-part `T`-design of `K_{s,s}`. -/
theorem BipartiteRingelConjecture.hasGraphDesign_of_isTree (hBR : BipartiteRingelConjecture)
    {W : Type*} [Finite W] {s : ℕ} (T : SimpleGraph W) [Fintype T.edgeSet]
    (hT : T.IsTree) (hs : T.edgeFinset.card = s) :
    HasGraphDesign (completeBipartiteGraph (Fin s) (Fin s)) T s := by
  classical
  cases nonempty_fintype W
  have hcard : Fintype.card W = Fintype.card (Fin (s + 1)) := by
    rw [Fintype.card_fin, ← hT.card_edgeFinset, hs]
  let e : W ≃ Fin (s + 1) := Fintype.equivOfCardEq hcard
  let eG : T.map e.toEmbedding ≃g T := (Iso.map e T).symm
  have hTree' : (T.map e.toEmbedding).IsTree := eG.symm.isTree hT
  exact (hBR s (T.map e.toEmbedding) hTree').iso_right eG

/-- The complete graph `⊤ : SimpleGraph (Fin (d + 1))` is `d`-regular. -/
theorem isRegularOfDegree_top_fin (d : ℕ) :
    (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d := by
  intro v
  rw [SimpleGraph.degree, neighborFinset_top, Finset.card_compl, Finset.card_singleton,
    Fintype.card_fin, Nat.add_sub_cancel]

/-- The complete bipartite graph `completeBipartiteGraph V V` is `Fintype.card V`-regular. -/
private theorem isRegularOfDegree_completeBipartiteGraph_self (V : Type*) [Fintype V]
    [DecidableRel (completeBipartiteGraph V V).Adj] :
    (completeBipartiteGraph V V).IsRegularOfDegree (Fintype.card V) := by
  classical
  intro v
  rcases v with i | j
  · have hEq : (completeBipartiteGraph V V).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      rcases w with a | a <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
    rw [SimpleGraph.degree, hEq, Finset.card_map, Finset.card_univ]
  · have hEq : (completeBipartiteGraph V V).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w
      rcases w with a | a <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
    rw [SimpleGraph.degree, hEq, Finset.card_map, Finset.card_univ]

/-- Part 1 of the Graham--Häggkvist conjecture (`SimpleGraph.GrahamHaggkvistRegularConjecture`)
implies that `K_{2s+1}` decomposes into copies of any `s`-edge tree `T`. -/
theorem GrahamHaggkvistRegularConjecture.hasFiniteGraphDesign_top
    (hGH : GrahamHaggkvistRegularConjecture) (s : ℕ) (T : SimpleGraph (Fin (s + 1)))
    (hT : T.IsTree) :
    HasFiniteGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1))) T :=
  hGH s (2 * s + 1) T ⊤ hT (isRegularOfDegree_top_fin (2 * s))

/-- Part 2 of the Graham--Häggkvist conjecture (`SimpleGraph.GrahamHaggkvistBipartiteConjecture`)
implies that `K_{s,s}` decomposes into copies of any `s`-edge tree `T`. -/
theorem GrahamHaggkvistBipartiteConjecture.hasFiniteGraphDesign_completeBipartiteGraph
    (hGH : GrahamHaggkvistBipartiteConjecture) (s : ℕ) (T : SimpleGraph (Fin (s + 1)))
    (hT : T.IsTree) :
    HasFiniteGraphDesign (completeBipartiteGraph (Fin s) (Fin s)) T := by
  classical
  let e : Fin s ⊕ Fin s ≃ Fin (s + s) := finSumFinEquiv
  let Γ : SimpleGraph (Fin (s + s)) :=
    (completeBipartiteGraph (Fin s) (Fin s)).map e.toEmbedding
  let eIso : completeBipartiteGraph (Fin s) (Fin s) ≃g Γ :=
    Iso.map e (completeBipartiteGraph (Fin s) (Fin s))
  have hBip : Γ.IsBipartite := by
    obtain ⟨f⟩ := IsBipartite.completeBipartiteGraph (Fin s) (Fin s)
    exact ⟨f.comp eIso.symm.toHom⟩
  have hReg : Γ.IsRegularOfDegree s := by
    intro v
    rw [← eIso.symm.degree_eq v]
    simpa using isRegularOfDegree_completeBipartiteGraph_self (Fin s) (eIso.symm v)
  exact (hGH s (s + s) T Γ hT hBip hReg).iso_left eIso.symm

end Implications

/-! ### 4. Unconditional Base Cases (`s = 0` and `s = 1`) -/

section BaseCases

/-- At `s = 0`, the empty bipartite graph `K_{0,0}` admits a `0`-part `T`-design for every graph
`T` on `Fin 1`. -/
theorem hasGraphDesign_completeBipartiteGraph_zero (T : SimpleGraph (Fin 1)) :
    HasGraphDesign (completeBipartiteGraph (Fin 0) (Fin 0)) T 0 := by
  have hbot : completeBipartiteGraph (Fin 0) (Fin 0) = ⊥ := by
    ext u v
    rcases u with i | i <;> exact Fin.elim0 i
  rw [hbot]
  exact hasGraphDesign_bot_zero (Fin 0 ⊕ Fin 0) T

/-- The complete bipartite graph `K_{1,1}` is isomorphic to the single-edge path `pathGraph 2`. -/
def completeBipartiteGraphOneIsoPathGraphTwo :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g pathGraph 2 where
  toFun := fun v ↦ Sum.casesOn v (fun _ ↦ 0) (fun _ ↦ 1)
  invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv := by
    rintro (i | i) <;> rw [Subsingleton.elim i 0] <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl
  map_rel_iff' := by
    rintro (i | i) (j | j) <;>
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0, pathGraph_adj, completeBipartiteGraph_adj]

/-- At `s = 1`, the complete bipartite graph `K_{1,1}` admits a `1`-part `pathGraph 2`-design
(the `s = 1` base case of the Bipartite Ringel Conjecture for `T = pathGraph 2`). -/
theorem hasGraphDesign_completeBipartiteGraph_one_pathGraph_two :
    HasGraphDesign (completeBipartiteGraph (Fin 1) (Fin 1)) (pathGraph 2) 1 :=
  (HasGraphDesign.refl (completeBipartiteGraph (Fin 1) (Fin 1))).iso_right
    completeBipartiteGraphOneIsoPathGraphTwo

end BaseCases

end SimpleGraph
