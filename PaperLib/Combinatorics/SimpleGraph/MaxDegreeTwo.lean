module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Logic.Equiv.Fintype

/-!
# Finite Graphs of Maximum Degree Two: Connected-Component Structure

This module classifies the connected components of finite simple graphs of maximum degree at most
`2` as finite path graphs (`pathGraph n`, `1 ≤ n`) or cycle graphs (`cycleGraph n`, `3 ≤ n`),
proves that every finite connected `2`-regular graph is isomorphic to a cycle graph, and shows that
path graphs and cycle graphs of length at least `3` are pairwise non-isomorphic.

## Main declarations

- `SimpleGraph.Connected.nonempty_iso_cycleGraph_of_isRegularOfDegree_two`: every finite connected
  `2`-regular simple graph has at least `3` vertices and is isomorphic to
  `cycleGraph (Fintype.card V)`.
- `SimpleGraph.ConnectedComponent.pathGraph_or_cycleGraph_of_degree_le_two`: every connected
  component of a finite simple graph of maximum degree at most `2` is either a tree isomorphic to
  `pathGraph n` (`1 ≤ n`) or isomorphic to `cycleGraph (Nat.card c)` (`3 ≤ Nat.card c`).
- `SimpleGraph.forall_degree_le_two_iff_forall_connectedComponent`: characterization of finite
  graphs of maximum degree at most `2` by their connected components.
- `SimpleGraph.not_nonempty_iso_pathGraph_cycleGraph`: no `pathGraph m` is isomorphic to
  `cycleGraph n` for `3 ≤ n`.

## References

* Myungho Choi, Hojin Chu, Suh-Ryung Kim, *Competition-common enemy graphs of degree-bounded
  digraphs*, arXiv:2405.13363 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*}

private lemma connectedComponent_degree_toSimpleGraph {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : c)
    [Fintype (c.toSimpleGraph.neighborSet v)] [Fintype (G.neighborSet v.val)] :
    c.toSimpleGraph.degree v = G.degree v.val := by
  rw [← c.toSimpleGraph.card_neighborSet_eq_degree v, ← G.card_neighborSet_eq_degree v.val]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, c.mem_supp_of_adj_mem_supp v.property y.property⟩, y.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- A finite connected simple graph of maximum degree at most `2` that is not acyclic has at
least `3` vertices and is isomorphic to `cycleGraph (Fintype.card V)`. -/
private lemma connected_iso_cycleGraph_of_not_isAcyclic_of_degree_le_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 2) (hnot : ¬ G.IsAcyclic) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  obtain ⟨u, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  have hn : 3 ≤ p.length := hp.three_le_length
  let n : ℕ := p.length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (by omega : 2 < n)).mpr ⟨u, p, hp, rfl⟩
  have hfinj : Function.Injective f := f.injective
  have hdeg_cycle : ∀ i : Fin n, (cycleGraph n).degree i = 2 :=
    fun i ↦ cycleGraph_degree_eq_two hn i
  have hnb : ∀ i : Fin n, f '' (cycleGraph n).neighborSet i = G.neighborSet (f i) := by
    intro i
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (G.neighborSet (f i)).toFinite
    · rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_adj hj
    · rw [Set.ncard_image_of_injective _ hfinj, ncard_neighborSet (G := cycleGraph n),
        hdeg_cycle i, ncard_neighborSet (G := G)]
      exact hdeg (f i)
  have hsurj : Function.Surjective f := by
    intro y
    by_contra hy
    let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨d, -, hfst, hsnd⟩ :=
      (hconn (f i₀) y).some.exists_boundary_dart (Set.range f) ⟨i₀, rfl⟩ hy
    obtain ⟨i, hi⟩ := hfst
    have hmem : d.snd ∈ G.neighborSet (f i) := by
      rw [mem_neighborSet, hi]
      exact d.adj
    rw [← hnb i] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    exact hsnd ⟨j, hj⟩
  have hadj : ∀ i j : Fin n, G.Adj (f i) (f j) ↔ (cycleGraph n).Adj i j := by
    intro i j
    refine ⟨fun h ↦ ?_, fun h ↦ f.toHom.map_adj h⟩
    have hmem : f j ∈ G.neighborSet (f i) := h
    rw [← hnb i] at hmem
    obtain ⟨k, hk, hkj⟩ := hmem
    exact hfinj hkj ▸ hk
  let iso : cycleGraph n ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfinj, hsurj⟩
      map_rel_iff' := fun {i j} ↦ hadj i j }
  have hcard : Fintype.card V = n := by
    rw [← Fintype.card_fin n]
    exact Fintype.card_congr iso.toEquiv.symm
  rw [hcard]
  exact ⟨hn, ⟨iso.symm⟩⟩

/-- Every finite connected `2`-regular simple graph has at least `3` vertices and is isomorphic
to `cycleGraph (Fintype.card V)`. -/
theorem Connected.nonempty_iso_cycleGraph_of_isRegularOfDegree_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hnot : ¬ G.IsAcyclic := by
    intro hacyc
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    have h1 : G.edgeFinset.card + 1 = Fintype.card V := htree.card_edgeFinset
    have h2 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have h3 : ∑ v : V, G.degree v = 2 * Fintype.card V := by
      simp [hreg.degree_eq, mul_comm]
    omega
  exact connected_iso_cycleGraph_of_not_isAcyclic_of_degree_le_two
    hconn (fun v ↦ (hreg.degree_eq v).le) hnot

/-- Every connected component `c` of a finite simple graph of maximum degree at most `2` induces
either a tree isomorphic to `pathGraph n` (`1 ≤ n`) or a cycle graph isomorphic to
`cycleGraph (Nat.card c)` (`3 ≤ Nat.card c`). -/
theorem ConnectedComponent.pathGraph_or_cycleGraph_of_degree_le_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) (c : G.ConnectedComponent) :
    (c.toSimpleGraph.IsTree ∧ ∃ n, 1 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g pathGraph n)) ∨
      (3 ≤ Nat.card c ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph (Nat.card c))) := by
  classical
  have : Fintype c := Fintype.ofFinite c
  have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
  have hdeg_c : ∀ v : c, c.toSimpleGraph.degree v ≤ 2 := fun v ↦ by
    rw [connectedComponent_degree_toSimpleGraph c v]
    exact hdeg v.val
  by_cases hacyc : c.toSimpleGraph.IsAcyclic
  · have htree : c.toSimpleGraph.IsTree := ⟨hconn, hacyc⟩
    have hpos : 1 ≤ Fintype.card c := by
      have : Nonempty c := hconn.nonempty
      exact Fintype.card_pos
    exact .inl ⟨htree, Fintype.card c, hpos,
      htree.nonempty_iso_pathGraph_of_degree_le_two hdeg_c⟩
  · obtain ⟨h3, hiso⟩ :=
      connected_iso_cycleGraph_of_not_isAcyclic_of_degree_le_two hconn hdeg_c hacyc
    rw [← Nat.card_eq_fintype_card] at h3 hiso
    exact .inr ⟨h3, hiso⟩

/-- A finite simple graph has maximum degree at most `2` if and only if each of its connected
components is isomorphic either to `pathGraph n` (`1 ≤ n`) or to `cycleGraph n` (`3 ≤ n`). -/
theorem forall_degree_le_two_iff_forall_connectedComponent
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    (∀ v, G.degree v ≤ 2) ↔
      ∀ c : G.ConnectedComponent,
        (∃ n, 1 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g pathGraph n)) ∨
          (∃ n, 3 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph n)) := by
  refine ⟨fun hdeg c ↦ ?_, fun hc v ↦ ?_⟩
  · rcases c.pathGraph_or_cycleGraph_of_degree_le_two hdeg with
      ⟨_, n, hn, hiso⟩ | ⟨hn, hiso⟩
    · exact .inl ⟨n, hn, hiso⟩
    · exact .inr ⟨Nat.card c, hn, hiso⟩
  · classical
    let c : G.ConnectedComponent := G.connectedComponentMk v
    let v' : c := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    have : Fintype c := Fintype.ofFinite c
    rw [← connectedComponent_degree_toSimpleGraph c v']
    rcases hc c with ⟨n, _, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
    · rw [← e.degree_eq v']
      by_cases hle : n ≤ 2
      · have hlt := (pathGraph n).degree_lt_card_verts (e v')
        rw [Fintype.card_fin] at hlt
        omega
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        subst hm
        calc
          (pathGraph (m + 3)).degree (e v') ≤ (cycleGraph (m + 3)).degree (e v') :=
            degree_le_of_le pathGraph_le_cycleGraph
          _ = 2 := cycleGraph_degree_three_le
    · rw [← e.degree_eq v']
      exact (cycleGraph_degree_eq_two hn (e v')).le

/-- No path graph `pathGraph m` is isomorphic to a cycle graph `cycleGraph n` of length
`n ≥ 3`. -/
theorem not_nonempty_iso_pathGraph_cycleGraph {m n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (pathGraph m ≃g cycleGraph n) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : m = n := by
    simpa using Fintype.card_congr e.toEquiv
  subst hcard
  let z : Fin m := ⟨0, by omega⟩
  have hsub : (pathGraph m).neighborFinset z ⊆ {⟨1, by omega⟩} := by
    intro j hj
    rw [mem_neighborFinset, pathGraph_adj] at hj
    rw [Finset.mem_singleton]
    apply Fin.ext
    change j.val = 1
    have hz : z.val = 0 := rfl
    omega
  have hdeg0 : (pathGraph m).degree z ≤ 1 := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdeg_c : (cycleGraph m).degree (e z) = 2 :=
    cycleGraph_degree_eq_two hn (e z)
  have hdeg_eq := e.degree_eq z
  omega

end SimpleGraph
