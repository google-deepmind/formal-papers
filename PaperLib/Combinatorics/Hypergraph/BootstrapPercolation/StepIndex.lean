/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic

/-!
# Edge-Addition Step Indices and Single-Edge Deletion Bridge for Bootstrap Percolation

This module extends `PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic` with:

1. **Edge-addition step index (`bootstrapAddStep`)**: for an `r`-uniform hypergraph `H` on `V`,
   a target `r`-uniform hypergraph `F` on `U`, and a finite subset `e : Finset V`,
   `H.bootstrapAddStep F e` records the earliest step `s : ℕ` at which `e` appears in
   `H.bootstrapIter F s` (or `0` if `e` never appears), together with characterization lemmas
   `bootstrapAddStep_eq_zero_iff`, `mem_bootstrapIter_of_bootstrapAddStep_le`,
   `notMem_bootstrapIter_of_lt_bootstrapAddStep`, `bootstrapAddStep_eq_succ_iff`, and
   `bootstrapAddStep_le_bootstrapTime`.
2. **Empty-target companions**: `isBootstrapStable_empty_right` and `maxBootstrapTime_empty_right`.
3. **Single-edge deletion bridge (`SimpleGraph.toUniformHypergraph_deleteEdges_singleton`)**:
   exact agreement between `(F.deleteEdges {s(u, v)}).toUniformHypergraph` and
   `F.toUniformHypergraph.eraseEdge {u, v}`.

All declarations are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.UniformHypergraph.bootstrapAddStep`: earliest step `s : ℕ` at which `e` belongs to
  `H.bootstrapIter F s`, totalized to `0` when `e` never appears.

## Main results

* `TauCeti.UniformHypergraph.isBootstrapStable_empty_right`,
  `TauCeti.UniformHypergraph.maxBootstrapTime_empty_right`: stability and zero extremal running
  time for the edgeless target `empty r U`.
* `TauCeti.UniformHypergraph.bootstrapAddStep_def`,
  `TauCeti.UniformHypergraph.bootstrapAddStep_eq_zero_iff`,
  `TauCeti.UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le`,
  `TauCeti.UniformHypergraph.notMem_bootstrapIter_of_lt_bootstrapAddStep`,
  `TauCeti.UniformHypergraph.bootstrapAddStep_eq_succ_iff`,
  `TauCeti.UniformHypergraph.bootstrapAddStep_le_bootstrapTime`: step-index calculus and
  running-time bound for `bootstrapAddStep`.
* `SimpleGraph.toUniformHypergraph_deleteEdges_singleton`: compatibility between single-edge
  deletion on simple graphs and `eraseEdge` on `2`-uniform hypergraphs.

## Implementation notes

`TauCeti.UniformHypergraph.bootstrapAddStep` returns `0` both for initially present hyperedges
and as a totalized fallback for subsets that never enter `H.bootstrapClosure F`; callers should
pair `bootstrapAddStep_eq_zero_iff` and `mem_bootstrapIter_of_bootstrapAddStep_le` with membership
in `(H.bootstrapClosure F).edges`.

## References

* J. Balogh, B. Bollobás, and R. Morris, *Graph bootstrap percolation*, Random Structures and
  Algorithms **41** (2012), 413–440, `doi:10.1002/rsa.20458`.
* J. Balogh, B. Bollobás, R. Morris, and O. Riordan, *Linear algebra and bootstrap percolation*,
  J. Combin. Theory Ser. A **119** (2012), 1328–1335, `doi:10.1016/j.jcta.2012.03.005`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, 2011,
  `doi:10.1007/978-3-642-17364-6`.
* Weichan Liu, Xiangxiang Nie, Simón Piga, Bjarne Schülke, *Upper bounds on the running time of
  bootstrap percolation*, arXiv:2604.22630 (2026) (source licensed under CC BY 4.0).

## Tags

combinatorics, hypergraph, bootstrap percolation, weak saturation, step index, simple graph
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

section StepIndex

variable {r : ℕ} {U V : Type*}

private lemma edges_bootstrapIter_subset_bootstrapClosure [Fintype V]
    (H : UniformHypergraph r V) (F : UniformHypergraph r U) (s : ℕ) :
    (H.bootstrapIter F s).edges ⊆ (H.bootstrapClosure F).edges := by
  rcases le_total s (H.bootstrapTime F) with hle | hge
  · exact bootstrapIter_mono_nat H F hle
  · rw [bootstrapIter_eq_bootstrapClosure_of_le hge]

/-- Every hypergraph is stable for the edgeless target hypergraph `empty r U`. -/
theorem isBootstrapStable_empty_right [Fintype V] (H : UniformHypergraph r V) :
    H.IsBootstrapStable (empty r U) :=
  bootstrapStep_empty_right H

/-- The extremal running time for the edgeless target hypergraph is `0`. -/
@[simp] theorem maxBootstrapTime_empty_right (n : ℕ) :
    (empty r U).maxBootstrapTime n = 0 := by
  rw [← Nat.le_zero, maxBootstrapTime_le_iff]
  exact fun H ↦ (H.bootstrapTime_empty_right).le

/-- The edge addition step index `H.bootstrapAddStep F e`: the earliest step `s : ℕ` at which
`e` appears in `H.bootstrapIter F s`, or `0` if `e` never appears. -/
@[expose] noncomputable def bootstrapAddStep [Fintype V] (H : UniformHypergraph r V)
    (F : UniformHypergraph r U) (e : Finset V) : ℕ := by
  classical
  exact if h : ∃ s, e ∈ (H.bootstrapIter F s).edges then Nat.find h else 0

/-- Definitional unfolding of `H.bootstrapAddStep F e`. -/
lemma bootstrapAddStep_def [Fintype V] (H : UniformHypergraph r V)
    (F : UniformHypergraph r U) (e : Finset V) :
    H.bootstrapAddStep F e =
      by classical exact if h : ∃ s, e ∈ (H.bootstrapIter F s).edges then Nat.find h else 0 := by
  rfl

/-- A hyperedge in `H.bootstrapClosure F` has addition step `0` if and only if it belongs to the
initial hypergraph `H`. -/
@[simp] theorem bootstrapAddStep_eq_zero_iff [Fintype V]
    {H : UniformHypergraph r V} {F : UniformHypergraph r U} {e : Finset V}
    (he : e ∈ (H.bootstrapClosure F).edges) :
    H.bootstrapAddStep F e = 0 ↔ e ∈ H.edges := by
  classical
  have hex : ∃ s, e ∈ (H.bootstrapIter F s).edges := ⟨H.bootstrapTime F, he⟩
  simp only [bootstrapAddStep_def, hex, ↓reduceDIte, Nat.find_eq_zero, bootstrapIter_zero]

/-- Any hyperedge `e ∈ (H.bootstrapClosure F).edges` belongs to `H.bootstrapIter F s` for every
`s ≥ H.bootstrapAddStep F e`. -/
theorem mem_bootstrapIter_of_bootstrapAddStep_le [Fintype V]
    {H : UniformHypergraph r V} {F : UniformHypergraph r U} {e : Finset V}
    (he : e ∈ (H.bootstrapClosure F).edges) {s : ℕ} (hs : H.bootstrapAddStep F e ≤ s) :
    e ∈ (H.bootstrapIter F s).edges := by
  classical
  have hex : ∃ t, e ∈ (H.bootstrapIter F t).edges := ⟨H.bootstrapTime F, he⟩
  have hspec : e ∈ (H.bootstrapIter F (H.bootstrapAddStep F e)).edges := by
    simp only [bootstrapAddStep_def, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  exact bootstrapIter_mono_nat H F hs hspec

/-- No hyperedge `e` belongs to `H.bootstrapIter F s` at any step `s < H.bootstrapAddStep F e`. -/
theorem notMem_bootstrapIter_of_lt_bootstrapAddStep [Fintype V]
    {H : UniformHypergraph r V} {F : UniformHypergraph r U} {e : Finset V} {s : ℕ}
    (hs : s < H.bootstrapAddStep F e) : e ∉ (H.bootstrapIter F s).edges := by
  classical
  rw [bootstrapAddStep_def] at hs
  split_ifs at hs with hex
  · exact Nat.find_min hex hs
  · exact absurd hs (Nat.not_lt_zero s)

/-- `H.bootstrapAddStep F e = s + 1` if and only if `e` is newly added at step `s + 1`. -/
theorem bootstrapAddStep_eq_succ_iff [Fintype V] {H : UniformHypergraph r V}
    {F : UniformHypergraph r U} {e : Finset V} {s : ℕ} :
    H.bootstrapAddStep F e = s + 1 ↔
      e ∈ (H.bootstrapIter F (s + 1)).edges ∧ e ∉ (H.bootstrapIter F s).edges := by
  classical
  refine ⟨fun hEq ↦ ?_, fun ⟨h1, h0⟩ ↦ ?_⟩
  · by_cases hex : ∃ t, e ∈ (H.bootstrapIter F t).edges
    · simp only [bootstrapAddStep_def, hex, ↓reduceDIte] at hEq
      exact ⟨hEq ▸ Nat.find_spec hex, Nat.find_min hex (by omega)⟩
    · simp only [bootstrapAddStep_def, hex, ↓reduceDIte] at hEq
      omega
  · have hex : ∃ t, e ∈ (H.bootstrapIter F t).edges := ⟨s + 1, h1⟩
    simp only [bootstrapAddStep_def, hex, ↓reduceDIte]
    have hle : Nat.find hex ≤ s + 1 := Nat.find_min' hex h1
    have hgt : ¬ Nat.find hex ≤ s := fun h ↦
      h0 (bootstrapIter_mono_nat H F h (Nat.find_spec hex))
    omega

/-- Every edge addition step index is bounded above by `H.bootstrapTime F`. -/
theorem bootstrapAddStep_le_bootstrapTime [Fintype V]
    (H : UniformHypergraph r V) (F : UniformHypergraph r U) (e : Finset V) :
    H.bootstrapAddStep F e ≤ H.bootstrapTime F := by
  classical
  rw [bootstrapAddStep_def]
  split_ifs with hex
  · rcases hex with ⟨s, hs⟩
    exact Nat.find_min' ⟨s, hs⟩ (edges_bootstrapIter_subset_bootstrapClosure H F s hs)
  · exact Nat.zero_le _

end StepIndex

end TauCeti.UniformHypergraph

namespace SimpleGraph

section DeleteEdgeBridge

variable {W : Type*}

private lemma pair_eq_pair_iff_sym2_eq [DecidableEq W] {a b x y : W} (hxy : x ≠ y) :
    ({x, y} : Finset W) = {a, b} ↔ s(x, y) = s(a, b) := by
  rw [Sym2.eq_iff]
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hx : x ∈ ({a, b} : Finset W) := hEq ▸ mem_insert_self x {y}
    have hy : y ∈ ({a, b} : Finset W) := hEq ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _

/-- Deleting a single edge `{s(u, v)}` from a simple graph `F` corresponds to erasing `{u, v}`
from `F.toUniformHypergraph`. -/
theorem toUniformHypergraph_deleteEdges_singleton [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (u v : W) [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).toUniformHypergraph = F.toUniformHypergraph.eraseEdge {u, v} := by
  ext e
  by_cases hcard : #e = 2
  · rcases card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, TauCeti.UniformHypergraph.mem_eraseEdge_edges_iff,
      SimpleGraph.insert_mem_toUniformHypergraph_edges, and_comm]
    exact and_congr (not_congr (pair_eq_pair_iff_sym2_eq hxy).symm) Iff.rfl
  · exact ⟨fun h ↦ absurd ((F.deleteEdges {s(u, v)}).toUniformHypergraph.edge_card e h) hcard,
      fun h ↦ absurd ((F.toUniformHypergraph.eraseEdge {u, v}).edge_card e h) hcard⟩

end DeleteEdgeBridge

end SimpleGraph
