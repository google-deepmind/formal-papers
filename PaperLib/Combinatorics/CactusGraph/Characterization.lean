/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Structural Characterizations of Cactus Graphs

This module establishes the classical structural equivalences for cactus graphs on canonical
Mathlib `SimpleGraph` carriers:

1. **Simple cycle subgraphs (`SimpleGraph.IsSimpleCycleSubgraph`)**: subgraphs `C : G.Subgraph`
   whose coerced graph `C.coe` is isomorphic to `cycleGraph n` for some `n ≥ 3`, proved equivalent
   to being the subgraph traced by a cycle walk `c.toSubgraph` (`c.IsCycle`).
2. **Unique edge-cycle property (`SimpleGraph.HasUniqueEdgeCycles`)**: no edge of `G` belongs to
   two distinct simple cycle subgraphs; invariant under graph isomorphism and hereditary under
   graph embeddings, induced subgraphs, and spanning subgraphs.
3. **2-connected block characterization (`SimpleGraph.IsTwoConnectedCactus`)**: every vertex subset
   `S : Set V` inducing a `2`-vertex-connected subgraph induces a cycle `cycleGraph n` (`n ≥ 3`);
   invariant under graph isomorphism and hereditary under graph embeddings and induced subgraphs.
4. **Four-way characterization (`SimpleGraph.isCactus_tfae`)**: for any finite connected simple
   graph `G`, the following are equivalent:
   - `G.IsCactus` (every block is a singleton, edge, or cycle),
   - `¬ SimpleGraph.diamondGraph.IsTopologicalMinor G` (no diamond topological minor / subdivision),
   - `G.IsTwoConnectedCactus` (every `2`-vertex-connected induced subgraph is a cycle),
   - `G.HasUniqueEdgeCycles` (every edge lies in at most one simple cycle subgraph).
   For arbitrary finite (possibly disconnected) graphs, the last three conditions remain equivalent
   (`SimpleGraph.not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus`,
   `SimpleGraph.isTwoConnectedCactus_iff_hasUniqueEdgeCycles`).
5. **Concrete witnesses**: `SimpleGraph.diamondGraph` fails all four conditions, while
   `cycleGraph n` (`n ≥ 3`, in particular `cycleGraph 4`) and `SimpleGraph.twoTriangleCactus`
   satisfy all four.

## Main declarations

- `SimpleGraph.IsSimpleCycleSubgraph`, `SimpleGraph.isSimpleCycleSubgraph_def`,
  `SimpleGraph.isSimpleCycleSubgraph_iff`, `SimpleGraph.Iso.isSimpleCycleSubgraph_map_iff`,
  `SimpleGraph.Walk.IsCycle.isSimpleCycleSubgraph_toSubgraph`,
  `SimpleGraph.isSimpleCycleSubgraph_iff_exists_isCycle`,
  `SimpleGraph.IsSimpleCycleSubgraph.isVertexConnected_two`.
- `SimpleGraph.HasUniqueEdgeCycles`, `SimpleGraph.hasUniqueEdgeCycles_def`,
  `SimpleGraph.hasUniqueEdgeCycles_iff`, `SimpleGraph.Iso.hasUniqueEdgeCycles_iff`,
  `SimpleGraph.HasUniqueEdgeCycles.induce`, `SimpleGraph.HasUniqueEdgeCycles.mono`.
- `SimpleGraph.IsTwoConnectedCactus`, `SimpleGraph.isTwoConnectedCactus_def`,
  `SimpleGraph.isTwoConnectedCactus_iff`, `SimpleGraph.Iso.isTwoConnectedCactus_iff`,
  `SimpleGraph.IsTwoConnectedCactus.induce`, `SimpleGraph.not_isTopologicalMinor_induce`.
- `SimpleGraph.isCactus_iff_not_isTopologicalMinor_diamondGraph`,
  `SimpleGraph.not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus`,
  `SimpleGraph.isTwoConnectedCactus_iff_hasUniqueEdgeCycles`,
  `SimpleGraph.isCactus_iff_isTwoConnectedCactus`,
  `SimpleGraph.isCactus_iff_hasUniqueEdgeCycles`, `SimpleGraph.isCactus_tfae`.
- Concrete witnesses: `SimpleGraph.isTopologicalMinor_diamondGraph_self`,
  `SimpleGraph.not_isCactus_diamondGraph`, `SimpleGraph.not_isTwoConnectedCactus_diamondGraph`,
  `SimpleGraph.not_hasUniqueEdgeCycles_diamondGraph`,
  `SimpleGraph.not_isTopologicalMinor_diamondGraph_cycleGraph`,
  `SimpleGraph.isTwoConnectedCactus_cycleGraph`, `SimpleGraph.hasUniqueEdgeCycles_cycleGraph`,
  `SimpleGraph.not_isTopologicalMinor_diamondGraph_cycleGraph_four`,
  `SimpleGraph.isTwoConnectedCactus_cycleGraph_four`,
  `SimpleGraph.hasUniqueEdgeCycles_cycleGraph_four`,
  `SimpleGraph.not_isTopologicalMinor_diamondGraph_twoTriangleCactus`,
  `SimpleGraph.isTwoConnectedCactus_twoTriangleCactus`,
  `SimpleGraph.hasUniqueEdgeCycles_twoTriangleCactus`.

## Formalization notes

None.

## References

* René Brandenberg, Paul Stursberg, *Extremal solutions for Network Flow with Differential
  Constraints -- A Generalization of Spanning Trees*, arXiv:2308.07396 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Set

section SimpleCycleSubgraphs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subgraph `C : G.Subgraph` is a **simple cycle subgraph** when its underlying simple graph
`C.coe` is isomorphic to `cycleGraph n` for some `n ≥ 3`. -/
def IsSimpleCycleSubgraph (G : SimpleGraph V) (C : G.Subgraph) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (C.coe ≃g cycleGraph n)

/-- Definitional expansion of `SimpleGraph.IsSimpleCycleSubgraph`. -/
theorem isSimpleCycleSubgraph_def (G : SimpleGraph V) (C : G.Subgraph) :
    G.IsSimpleCycleSubgraph C = (∃ n : ℕ, 3 ≤ n ∧ Nonempty (C.coe ≃g cycleGraph n)) :=
  rfl

/-- Characterization of `SimpleGraph.IsSimpleCycleSubgraph`. -/
@[simp, grind =]
theorem isSimpleCycleSubgraph_iff (G : SimpleGraph V) (C : G.Subgraph) :
    G.IsSimpleCycleSubgraph C ↔ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (C.coe ≃g cycleGraph n) :=
  Iff.rfl

private noncomputable def subgraphCoeMapIso {C : G.Subgraph} (f : G →g H)
    (hf : Function.Injective f) : C.coe ≃g (C.map f).coe where
  toFun v := ⟨f v.val, Set.mem_image_of_mem f v.property⟩
  invFun w := ⟨(Set.mem_image f C.verts w.val).mp w.property |>.choose,
    ((Set.mem_image f C.verts w.val).mp w.property).choose_spec.1⟩
  left_inv v := Subtype.ext (hf (((Set.mem_image f C.verts (f v.val)).mp
    (Set.mem_image_of_mem f v.property)).choose_spec.2))
  right_inv w := Subtype.ext (((Set.mem_image f C.verts w.val).mp w.property).choose_spec.2)
  map_rel_iff' {a b} := by
    change (C.map f).Adj (f a.val) (f b.val) ↔ C.Adj a.val b.val
    rw [Subgraph.map_adj]
    refine ⟨?_, fun h ↦ ⟨a.val, b.val, h, rfl, rfl⟩⟩
    rintro ⟨x, y, hxy, hx, hy⟩
    rw [← hf hx, ← hf hy]
    exact hxy

/-- Injective graph homomorphisms preserve simple cycle subgraphs via `Subgraph.map`. -/
theorem IsSimpleCycleSubgraph.map {C : G.Subgraph} (hC : G.IsSimpleCycleSubgraph C)
    (f : G →g H) (hf : Function.Injective f) : H.IsSimpleCycleSubgraph (C.map f) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  exact ⟨n, hn, ⟨(subgraphCoeMapIso f hf).symm.trans e⟩⟩

/-- Graph isomorphisms preserve and reflect simple cycle subgraphs via `Subgraph.map`. -/
theorem Iso.isSimpleCycleSubgraph_map_iff (e : G ≃g H) (C : G.Subgraph) :
    H.IsSimpleCycleSubgraph (C.map e.toHom) ↔ G.IsSimpleCycleSubgraph C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toHom e.injective⟩
  have hcomp : (C.map e.toHom).map e.symm.toHom = C := by
    rw [← Subgraph.map_comp]
    ext a b <;> simp
  exact hcomp ▸ h.map e.symm.toHom e.symm.injective

/-- A simple cycle subgraph has a finite vertex set. -/
theorem IsSimpleCycleSubgraph.finite_verts {C : G.Subgraph} (hC : G.IsSimpleCycleSubgraph C) :
    C.verts.Finite := by
  obtain ⟨n, _, ⟨e⟩⟩ := hC
  have : Finite C.verts := Finite.of_equiv (Fin n) e.symm.toEquiv
  exact Set.toFinite C.verts

/-- A simple cycle subgraph has at least three vertices. -/
theorem IsSimpleCycleSubgraph.three_le_ncard {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) : 3 ≤ C.verts.ncard := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
  exact hn

/-- A simple cycle subgraph has extended vertex cardinality at least `3`. -/
theorem IsSimpleCycleSubgraph.three_le_encard {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) : 3 ≤ C.verts.encard := by
  rw [← hC.finite_verts.cast_ncard_eq]
  exact_mod_cast hC.three_le_ncard

/-- A simple cycle subgraph has nonempty vertex set. -/
theorem IsSimpleCycleSubgraph.nonempty_verts {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) : C.verts.Nonempty := by
  have hpos : 0 < C.verts.ncard := lt_of_lt_of_le (by omega) hC.three_le_ncard
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

/-- A simple cycle subgraph is connected. -/
theorem IsSimpleCycleSubgraph.connected {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) : C.Connected := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨e.connected_iff.mpr connected_cycleGraph_add_one⟩

/-- A simple cycle subgraph has no cut vertices in `C.coe`. -/
theorem IsSimpleCycleSubgraph.not_isCutVertex {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) (v : C.verts) : ¬ C.coe.IsCutVertex v := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  rw [← e.isCutVertex_iff]
  exact not_isCutVertex_cycleGraph hn (e v)

/-- A simple cycle subgraph induces a `2`-vertex-connected graph `C.coe`. -/
theorem IsSimpleCycleSubgraph.isVertexConnected_two {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) : C.coe.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff, ENat.card_coe_set_eq]
  exact ⟨hC.three_le_encard, hC.connected, hC.not_isCutVertex⟩

/-- Every vertex of a simple cycle subgraph has exactly two neighbors in the subgraph. -/
theorem IsSimpleCycleSubgraph.ncard_neighborSet_eq_two {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) {v : V} (hv : v ∈ C.verts) :
    (C.neighborSet v).ncard = 2 := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e₁ : C.coe.neighborSet ⟨v, hv⟩ ≃ (cycleGraph (m + 3)).neighborSet (e ⟨v, hv⟩) :=
    { toFun w := ⟨e w.val, e.map_adj_iff.mpr w.property⟩
      invFun w := ⟨e.symm w.val, e.map_adj_iff.mp (by rw [e.apply_symm_apply]; exact w.property)⟩
      left_inv w := Subtype.ext (e.symm_apply_apply w.val)
      right_inv w := Subtype.ext (e.apply_symm_apply w.val) }
  have h1 : Nat.card (C.coe.neighborSet ⟨v, hv⟩) =
      Nat.card ((cycleGraph (m + 3)).neighborSet (e ⟨v, hv⟩)) :=
    Nat.card_congr e₁
  have h2 : Nat.card (C.neighborSet v) = Nat.card (C.coe.neighborSet ⟨v, hv⟩) :=
    Nat.card_congr (C.coeNeighborSetEquiv ⟨v, hv⟩).symm
  have h3 : Nat.card ((cycleGraph (m + 3)).neighborSet (e ⟨v, hv⟩)) = 2 := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, cycleGraph_degree_three_le]
  rw [← Nat.card_coe_set_eq, h2, h1, h3]

private lemma mem_edges_getVert_add_one {u v : V} (p : G.Walk u v) {k : ℕ} (hk : k < p.length) :
    s(p.getVert k, p.getVert (k + 1)) ∈ p.edges := by
  induction p generalizing k with
  | nil => simp at hk
  | @cons a b c hadj q ih =>
    cases k with
    | zero => simp [Walk.getVert_zero]
    | succ k' =>
      simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hk
      rw [Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih hk)

private lemma exists_getVert_eq_of_mem_edges {u v : V} (p : G.Walk u v) {e : Sym2 V}
    (he : e ∈ p.edges) : ∃ k < p.length, e = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp at he
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact ⟨0, by simp, by simp [Walk.getVert_zero]⟩
    · obtain ⟨k, hk, rfl⟩ := ih heq
      exact ⟨k + 1, by simp [hk], by simp [Walk.getVert_cons_succ]⟩

private noncomputable def toSubgraphIsoCycleGraph {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    cycleGraph c.length ≃g c.toSubgraph.coe := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hne0 : 0 < c.length := by omega
  let _ : NeZero c.length := ⟨by omega⟩
  let f : Fin c.length → c.toSubgraph.verts := fun i ↦
    ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hval : c.getVert i.val = c.getVert j.val := congrArg Subtype.val hij
    exact Fin.ext (hc.getVert_injOn' (Set.mem_Iio.mpr i.isLt)
      (Set.mem_Iio.mpr j.isLt) hval)
  have hfsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rw [c.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hv
    obtain ⟨m, hm_eq, hm_le⟩ := hv
    by_cases hml : m = c.length
    · refine ⟨⟨0, hne0⟩, Subtype.ext ?_⟩
      change c.getVert 0 = v
      rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hml, hm_eq]
    · exact ⟨⟨m, lt_of_le_of_ne hm_le hml⟩, Subtype.ext hm_eq⟩
  let e : Fin c.length ≃ c.toSubgraph.verts := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨e, fun {i j} ↦ ?_⟩
  change c.toSubgraph.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j
  rw [← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
  have hmod : ∀ k : Fin c.length,
      c.getVert (k.val + 1) = c.getVert ((k + 1 : Fin c.length).val) := by
    intro k
    have h1 : (1 : Fin c.length).val = 1 := by
      change 1 % c.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    by_cases hlast : k.val + 1 = c.length
    · rw [hlast, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have step_mem : ∀ k : Fin c.length,
      s(c.getVert k.val, c.getVert (k + 1).val) ∈ c.edges := by
    intro k
    rw [← hmod k]
    exact mem_edges_getVert_add_one c k.isLt
  constructor
  · intro he
    obtain ⟨k, hk, heq⟩ := exists_getVert_eq_of_mem_edges c he
    let k' : Fin c.length := ⟨k, hk⟩
    have heq' : s(c.getVert i.val, c.getVert j.val) =
        s(c.getVert k'.val, c.getVert (k' + 1).val) := by
      simpa only [k', ← hmod k'] using heq
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i = k' := hfinj (Subtype.ext hi)
      have hj' : j = k' + 1 := hfinj (Subtype.ext hj)
      subst hi' hj'
      rw [cycleGraph_adj']
      right
      have h1 : (k' + 1 - k' : Fin c.length).val = 1 := by
        rw [add_sub_cancel_left]; change 1 % c.length = 1; exact Nat.mod_eq_of_lt (by omega)
      exact h1
    · have hi' : i = k' + 1 := hfinj (Subtype.ext hi)
      have hj' : j = k' := hfinj (Subtype.ext hj)
      subst hi' hj'
      rw [cycleGraph_adj']
      left
      have h1 : (k' + 1 - k' : Fin c.length).val = 1 := by
        rw [add_sub_cancel_left]; change 1 % c.length = 1; exact Nat.mod_eq_of_lt (by omega)
      exact h1
  · intro hadj
    rw [cycleGraph_adj'] at hadj
    have h1val : (1 : Fin c.length).val = 1 := by
      change 1 % c.length = 1; exact Nat.mod_eq_of_lt (by omega)
    rcases hadj with hji | hij
    · have hdiff : i - j = 1 := Fin.ext (hji.trans h1val.symm)
      have hjeq : i = j + 1 := by rw [← hdiff, add_comm, sub_add_cancel]
      rw [hjeq, Sym2.eq_swap]
      exact step_mem j
    · have hdiff : j - i = 1 := Fin.ext (hij.trans h1val.symm)
      have hieq : j = i + 1 := by rw [← hdiff, add_comm, sub_add_cancel]
      rw [hieq]
      exact step_mem i

/-- The subgraph traced by any cycle walk is a simple cycle subgraph. -/
theorem Walk.IsCycle.isSimpleCycleSubgraph_toSubgraph {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : G.IsSimpleCycleSubgraph c.toSubgraph :=
  ⟨c.length, hc.three_le_length, ⟨(toSubgraphIsoCycleGraph c hc).symm⟩⟩

private lemma cycleGraph_cycle_toSubgraph_eq_top (m : ℕ) :
    (cycleGraph.cycle m).toSubgraph = ⊤ := by
  ext a b
  · simp [cycleGraph.mem_support_cycle]
  · rw [← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph, Subgraph.top_adj]
    refine ⟨fun he ↦ (cycleGraph.cycle m).adj_of_mem_edges he, fun hadj ↦ ?_⟩
    have step : ∀ k : Fin (m + 3), s(k, k - 1) ∈ (cycleGraph.cycle m).edges := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        subst hk
        have hstep := mem_edges_getVert_add_one (cycleGraph.cycle m) (k := 0) (by simp)
        have h0 : (cycleGraph.cycle m).getVert 0 = 0 := Walk.getVert_zero _
        have h1 : (cycleGraph.cycle m).getVert 1 = (0 - 1 : Fin (m + 3)) := by
          apply Fin.ext
          rw [cycleGraph.getVert_cycle (by omega)]
          have hlt : (0 : Fin (m + 3)) < 1 := by
            change (0 : ℕ) < 1 % (m + 3)
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hsub : ((0 : Fin (m + 3)) - 1).val = m + 2 := by
            rw [Fin.coe_sub_iff_lt.mpr hlt]
            have h1v : (1 : Fin (m + 3)).val = 1 := by
              change 1 % (m + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v]
            simp
          change (m + 3 - 1) % (m + 3) = ((0 : Fin (m + 3)) - 1).val
          rw [hsub, show m + 3 - 1 = m + 2 by omega, Nat.mod_eq_of_lt (by omega)]
        rwa [h0, h1] at hstep
      · let r : ℕ := m + 3 - k.val
        have hr_lt : r < (cycleGraph.cycle m).length := by
          rw [cycleGraph.length_cycle]; omega
        have hstep := mem_edges_getVert_add_one (cycleGraph.cycle m) hr_lt
        have hr0 : (cycleGraph.cycle m).getVert r = k := by
          rw [cycleGraph.getVert_cycle (by omega)]
          ext
          simp only [r, Nat.sub_sub_self k.isLt.le, Nat.mod_eq_of_lt k.isLt]
        have hr1 : (cycleGraph.cycle m).getVert (r + 1) = k - 1 := by
          apply Fin.ext
          rw [cycleGraph.getVert_cycle (by omega)]
          have hsub : m + 3 - (r + 1) = k.val - 1 := by omega
          change (m + 3 - (r + 1)) % (m + 3) = (k - 1).val
          rw [hsub, Nat.mod_eq_of_lt (by omega),
            Fin.val_sub_one_of_ne_zero (Fin.ext_iff.not.mpr hk0)]
        rwa [hr0, hr1] at hstep
    have hnb : b ∈ (cycleGraph (m + 3)).neighborSet a := hadj
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hnb
    rcases hnb with rfl | rfl
    · exact step a
    · have heq : s(a, a + 1) = s(a + 1, (a + 1) - 1) := by
        rw [add_sub_cancel_right, Sym2.eq_swap]
      rw [heq]
      exact step (a + 1)

/-- Every simple cycle subgraph is the subgraph traced by a cycle walk in `G`. -/
theorem IsSimpleCycleSubgraph.exists_isCycle {C : G.Subgraph}
    (hC : G.IsSimpleCycleSubgraph C) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ C = c.toSubgraph := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let f : cycleGraph (m + 3) →g G := C.hom.comp e.symm.toHom
  have hf : Function.Injective f := C.hom_injective.comp e.symm.injective
  let c : G.Walk (f 0) (f 0) := (cycleGraph.cycle m).map f
  refine ⟨f 0, c, cycleGraph.isCycle_cycle.map hf, ?_⟩
  rw [Walk.toSubgraph_map, cycleGraph_cycle_toSubgraph_eq_top m]
  apply Subgraph.ext
  · ext a
    simp only [Subgraph.map_verts, Subgraph.verts_top, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun ha ↦ ⟨e ⟨a, ha⟩, by simp [f]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · ext a b
    simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map]
    refine ⟨fun hab ↦ ?_, ?_⟩
    · refine ⟨e ⟨a, C.edge_vert hab⟩, e ⟨b, C.edge_vert (Subgraph.Adj.symm hab)⟩, ?_,
        by simp [f], by simp [f]⟩
      exact e.symm.map_adj_iff.mp (by simpa using hab)
    · rintro ⟨i, j, hij, rfl, rfl⟩
      exact e.symm.map_adj_iff.mpr hij

/-- Characterization of simple cycle subgraphs as subgraphs traced by cycle walks. -/
theorem isSimpleCycleSubgraph_iff_exists_isCycle {C : G.Subgraph} :
    G.IsSimpleCycleSubgraph C ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ C = c.toSubgraph :=
  ⟨IsSimpleCycleSubgraph.exists_isCycle, fun ⟨_, _, hc, h⟩ ↦
    h ▸ hc.isSimpleCycleSubgraph_toSubgraph⟩

end SimpleCycleSubgraphs

section UniqueEdgeCycles

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph has **unique edge cycles** when no edge belongs to two distinct simple cycle
subgraphs. -/
def HasUniqueEdgeCycles (G : SimpleGraph V) : Prop :=
  ∀ ⦃C₁ C₂ : G.Subgraph⦄, G.IsSimpleCycleSubgraph C₁ → G.IsSimpleCycleSubgraph C₂ →
    ∀ ⦃u v : V⦄, C₁.Adj u v → C₂.Adj u v → C₁ = C₂

/-- Definitional expansion of `SimpleGraph.HasUniqueEdgeCycles`. -/
theorem hasUniqueEdgeCycles_def (G : SimpleGraph V) :
    G.HasUniqueEdgeCycles =
      (∀ ⦃C₁ C₂ : G.Subgraph⦄, G.IsSimpleCycleSubgraph C₁ → G.IsSimpleCycleSubgraph C₂ →
        ∀ ⦃u v : V⦄, C₁.Adj u v → C₂.Adj u v → C₁ = C₂) := rfl

/-- Characterization of `SimpleGraph.HasUniqueEdgeCycles`. -/
@[simp, grind =]
theorem hasUniqueEdgeCycles_iff (G : SimpleGraph V) :
    G.HasUniqueEdgeCycles ↔
      ∀ ⦃C₁ C₂ : G.Subgraph⦄, G.IsSimpleCycleSubgraph C₁ → G.IsSimpleCycleSubgraph C₂ →
        ∀ ⦃u v : V⦄, C₁.Adj u v → C₂.Adj u v → C₁ = C₂ := Iff.rfl

/-- Unfolding helper for two cycle walks sharing an edge in a `HasUniqueEdgeCycles` graph. -/
theorem HasUniqueEdgeCycles.toSubgraph_eq_of_mem_edges (hG : G.HasUniqueEdgeCycles)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) {e : Sym2 V}
    (he₁ : e ∈ c₁.edges) (he₂ : e ∈ c₂.edges) : c₁.toSubgraph = c₂.toSubgraph := by
  induction e using Sym2.ind with
  | _ a b =>
    exact hG hc₁.isSimpleCycleSubgraph_toSubgraph hc₂.isSimpleCycleSubgraph_toSubgraph
      (Walk.adj_toSubgraph_iff_mem_edges.mpr he₁) (Walk.adj_toSubgraph_iff_mem_edges.mpr he₂)

/-- `HasUniqueEdgeCycles` pulls back along injective graph homomorphisms. -/
theorem HasUniqueEdgeCycles.of_injective_hom {f : G →g H} (hf : Function.Injective f)
    (hH : H.HasUniqueEdgeCycles) : G.HasUniqueEdgeCycles := by
  intro C₁ C₂ hC₁ hC₂ u v huv₁ huv₂
  have hmap : C₁.map f = C₂.map f :=
    hH (hC₁.map f hf) (hC₂.map f hf) ⟨u, v, huv₁, rfl, rfl⟩ ⟨u, v, huv₂, rfl, rfl⟩
  ext x y
  · have hv := congrArg Subgraph.verts hmap
    simpa [Subgraph.map_verts, Set.mem_image, hf.eq_iff] using
      congrFun (congrArg Membership.mem hv) (f x)
  · have ha := congrArg (fun K : H.Subgraph ↦ K.Adj (f x) (f y)) hmap
    simpa [Subgraph.map_adj, Relation.Map, hf.eq_iff] using ha

/-- `HasUniqueEdgeCycles` is hereditary under graph embeddings. -/
theorem HasUniqueEdgeCycles.embedding (f : G ↪g H) (hH : H.HasUniqueEdgeCycles) :
    G.HasUniqueEdgeCycles :=
  hH.of_injective_hom (f := f.toHom) f.injective

/-- `HasUniqueEdgeCycles` is hereditary under induced subgraphs. -/
theorem HasUniqueEdgeCycles.induce (hG : G.HasUniqueEdgeCycles) (S : Set V) :
    (G.induce S).HasUniqueEdgeCycles :=
  hG.embedding (Embedding.induce S)

/-- `HasUniqueEdgeCycles` is hereditary under spanning subgraphs. -/
theorem HasUniqueEdgeCycles.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hG₂ : G₂.HasUniqueEdgeCycles) : G₁.HasUniqueEdgeCycles :=
  hG₂.of_injective_hom (f := ⟨id, fun h ↦ hle h⟩) Function.injective_id

/-- `HasUniqueEdgeCycles` is invariant under graph isomorphism. -/
theorem Iso.hasUniqueEdgeCycles_iff (e : G ≃g H) :
    H.HasUniqueEdgeCycles ↔ G.HasUniqueEdgeCycles :=
  ⟨fun hH ↦ hH.embedding e.toEmbedding, fun hG ↦ hG.embedding e.symm.toEmbedding⟩

end UniqueEdgeCycles

section TwoConnectedCactus

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is a **2-connected cactus** when every vertex subset inducing a
`2`-vertex-connected subgraph induces a simple cycle `cycleGraph n` (`n ≥ 3`). -/
def IsTwoConnectedCactus (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).IsVertexConnected 2 →
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n)

/-- Definitional expansion of `SimpleGraph.IsTwoConnectedCactus`. -/
theorem isTwoConnectedCactus_def (G : SimpleGraph V) :
    G.IsTwoConnectedCactus =
      (∀ S : Set V, (G.induce S).IsVertexConnected 2 →
        ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n)) := rfl

/-- Characterization of `SimpleGraph.IsTwoConnectedCactus`. -/
@[simp, grind =]
theorem isTwoConnectedCactus_iff (G : SimpleGraph V) :
    G.IsTwoConnectedCactus ↔
      ∀ S : Set V, (G.induce S).IsVertexConnected 2 →
        ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n) := Iff.rfl

private noncomputable def induceImageIsoOfEmb (f : G ↪g H) (S : Set V) :
    G.induce S ≃g H.induce (f '' S) where
  toEquiv := Equiv.Set.image f S f.injective
  map_rel_iff' := by
    intro a b
    exact f.map_adj_iff

/-- `IsTwoConnectedCactus` is hereditary under graph embeddings. -/
theorem IsTwoConnectedCactus.embedding (f : G ↪g H) (hH : H.IsTwoConnectedCactus) :
    G.IsTwoConnectedCactus := by
  intro S hS
  have himg : (H.induce (f '' S)).IsVertexConnected 2 :=
    (induceImageIsoOfEmb f S).isVertexConnected_iff.mpr hS
  obtain ⟨n, hn, ⟨e⟩⟩ := hH (f '' S) himg
  exact ⟨n, hn, ⟨(induceImageIsoOfEmb f S).trans e⟩⟩

/-- `IsTwoConnectedCactus` is hereditary under induced subgraphs. -/
theorem IsTwoConnectedCactus.induce (hG : G.IsTwoConnectedCactus) (S : Set V) :
    (G.induce S).IsTwoConnectedCactus :=
  hG.embedding (Embedding.induce S)

/-- `IsTwoConnectedCactus` is invariant under graph isomorphism. -/
theorem Iso.isTwoConnectedCactus_iff (e : G ≃g H) :
    H.IsTwoConnectedCactus ↔ G.IsTwoConnectedCactus :=
  ⟨fun hH ↦ hH.embedding e.toEmbedding, fun hG ↦ hG.embedding e.symm.toEmbedding⟩

/-- Topological-minor exclusion is hereditary under graph embeddings. -/
theorem not_isTopologicalMinor_of_embedding {P : SimpleGraph U} (f : G ↪g H)
    (hH : ¬ P.IsTopologicalMinor H) : ¬ P.IsTopologicalMinor G :=
  fun hPG ↦ hH (hPG.trans f.toCopy.isTopologicalMinor)

/-- Topological-minor exclusion is hereditary under induced subgraphs. -/
theorem not_isTopologicalMinor_induce {P : SimpleGraph U} (hG : ¬ P.IsTopologicalMinor G)
    (S : Set V) : ¬ P.IsTopologicalMinor (G.induce S) :=
  not_isTopologicalMinor_of_embedding (Embedding.induce S) hG

end TwoConnectedCactus

section EquivalenceProofs

variable {V : Type*} {G : SimpleGraph V}

private lemma cycle_subgraph_eq_of_isCycle_induce {S : Set V} {n : ℕ} (hn : 3 ≤ n)
    (φ : G.induce S ≃g cycleGraph n) {C : G.Subgraph} (hC : G.IsSimpleCycleSubgraph C)
    (hCS : C.verts ⊆ S) :
    C.verts = S ∧ ∀ a b : V, C.Adj a b ↔ a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
  classical
  have hnb : ∀ a ∈ C.verts, ∀ b ∈ S, G.Adj a b → C.Adj a b := by
    intro a ha b hb hab
    let g : C.coe.neighborSet ⟨a, ha⟩ → (G.induce S).neighborSet ⟨a, hCS ha⟩ :=
      fun w ↦ ⟨⟨w.val.val, hCS w.val.property⟩, C.adj_sub w.property⟩
    have hginj : Function.Injective g := fun w₁ w₂ heq ↦
      Subtype.ext (Subtype.ext
        (congrArg (fun z : (G.induce S).neighborSet ⟨a, hCS ha⟩ ↦ z.val.val) heq))
    have hC2 : (C.coe.neighborSet ⟨a, ha⟩).ncard = 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr (C.coeNeighborSetEquiv ⟨a, ha⟩),
        Nat.card_coe_set_eq]
      exact hC.ncard_neighborSet_eq_two ha
    have hSfin : ((G.induce S).neighborSet ⟨a, hCS ha⟩).Finite := by
      let ψ : (G.induce S).neighborSet ⟨a, hCS ha⟩ → (cycleGraph n).neighborSet (φ ⟨a, hCS ha⟩) :=
        fun z ↦ ⟨φ z.val, φ.map_adj_iff.mpr z.property⟩
      have hψinj : Function.Injective ψ :=
        fun z₁ z₂ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))
      have : Finite ((G.induce S).neighborSet ⟨a, hCS ha⟩) := Finite.of_injective ψ hψinj
      exact Set.toFinite _
    have hS2 : ((G.induce S).neighborSet ⟨a, hCS ha⟩).ncard = 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      let ψ : (G.induce S).neighborSet ⟨a, hCS ha⟩ ≃
          (cycleGraph (m + 3)).neighborSet (φ ⟨a, hCS ha⟩) :=
        { toFun z := ⟨φ z.val, φ.map_adj_iff.mpr z.property⟩
          invFun w := ⟨φ.symm w.val, φ.map_adj_iff.mp
              (by rw [φ.apply_symm_apply]; exact w.property)⟩
          left_inv z := Subtype.ext (φ.symm_apply_apply z.val)
          right_inv w := Subtype.ext (φ.apply_symm_apply w.val) }
      rw [← Nat.card_coe_set_eq, Nat.card_congr ψ, Nat.card_eq_fintype_card,
        card_neighborSet_eq_degree, cycleGraph_degree_three_le]
    have hsub : Set.range g ⊆ Set.univ := Set.subset_univ _
    have hcard_range : (Set.range g).ncard = 2 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
        Nat.card_coe_set_eq, hC2]
    have hrange_univ : Set.range g = Set.univ :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [hcard_range, Set.ncard_univ, Nat.card_coe_set_eq, hS2])
        (Set.finite_univ_iff.mpr hSfin.to_subtype)
    have hmem : (⟨⟨b, hb⟩, hab⟩ : (G.induce S).neighborSet ⟨a, hCS ha⟩) ∈ Set.range g := by
      rw [hrange_univ]; exact Set.mem_univ _
    obtain ⟨⟨⟨w, hwC⟩, hwa⟩, hweq⟩ := hmem
    have hwb : w = b :=
      congrArg (fun z : (G.induce S).neighborSet ⟨a, hCS ha⟩ ↦ z.val.val) hweq
    exact hwb ▸ hwa
  have hSconn : (G.induce S).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : Nonempty S := ⟨φ.symm 0⟩
    refine ⟨fun x y ↦ ?_⟩
    simpa [φ.symm_apply_apply] using
      (connected_cycleGraph_add_one.preconnected (φ x) (φ y)).map φ.symm.toHom
  have hSC : S ⊆ C.verts := by
    intro w hw
    obtain ⟨a₀, ha₀⟩ := hC.nonempty_verts
    obtain ⟨p⟩ := hSconn.preconnected ⟨a₀, hCS ha₀⟩ ⟨w, hw⟩
    suffices ∀ {x y : S} (q : (G.induce S).Walk x y), x.val ∈ C.verts → y.val ∈ C.verts from
      this p ha₀
    intro x y q
    induction q with
    | nil => exact id
    | @cons x z y hxz _ ih =>
      intro hxC
      exact ih (C.edge_vert (hnb x.val hxC z.val z.property hxz).symm)
  have hverts : C.verts = S := Set.Subset.antisymm hCS hSC
  refine ⟨hverts, fun a b ↦ ⟨fun hab ↦ ⟨hverts ▸ C.edge_vert hab, hverts ▸ C.edge_vert hab.symm,
    C.adj_sub hab⟩, fun ⟨ha, hb, hab⟩ ↦ hnb a (hverts ▸ ha) b hb hab⟩⟩

/-- Every `2`-connected cactus graph has the unique edge-cycle property (with no finiteness
assumption). -/
theorem IsTwoConnectedCactus.hasUniqueEdgeCycles (hG : G.IsTwoConnectedCactus) :
    G.HasUniqueEdgeCycles := by
  intro C₁ C₂ hC₁ hC₂ u v huv₁ huv₂
  let S : Set V := C₁.verts ∪ C₂.verts
  have h3 : 3 ≤ ENat.card S := by
    rw [ENat.card_coe_set_eq]
    exact hC₁.three_le_encard.trans (Set.encard_le_encard Set.subset_union_left)
  have hconn : (G.induce S).Connected := by
    let φ₁ : C₁.coe →g G.induce S :=
      { toFun a := ⟨a.val, Or.inl a.property⟩, map_rel' h := C₁.adj_sub h }
    let φ₂ : C₂.coe →g G.induce S :=
      { toFun a := ⟨a.val, Or.inr a.property⟩, map_rel' h := C₂.adj_sub h }
    have hne : Nonempty S := ⟨⟨u, Or.inl (C₁.edge_vert huv₁)⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have to_u : ∀ x : S, (G.induce S).Reachable x ⟨u, Or.inl (C₁.edge_vert huv₁)⟩ := by
      rintro ⟨x, hx | hx⟩
      · exact (hC₁.connected.preconnected ⟨x, hx⟩ ⟨u, C₁.edge_vert huv₁⟩).map φ₁
      · exact (hC₂.connected.preconnected ⟨x, hx⟩ ⟨u, C₂.edge_vert huv₂⟩).map φ₂
    exact (to_u a).trans (to_u b).symm
  have hcut : ∀ x : S, ¬ (G.induce S).IsCutVertex x := by
    intro x
    apply not_isCutVertex_of_preconnected_induce_compl
    have huv : u ≠ v := (C₁.adj_sub huv₁).ne
    obtain ⟨z, hz₁, hz₂, hzx⟩ : ∃ z, z ∈ C₁.verts ∧ z ∈ C₂.verts ∧ z ≠ x.val := by
      by_cases hxu : x.val = u
      · exact ⟨v, C₁.edge_vert huv₁.symm, C₂.edge_vert huv₂.symm,
          fun h ↦ huv (hxu.symm.trans h.symm)⟩
      · exact ⟨u, C₁.edge_vert huv₁, C₂.edge_vert huv₂, Ne.symm hxu⟩
    let z' : ↑({x}ᶜ : Set S) := ⟨⟨z, Or.inl hz₁⟩, fun h ↦ hzx (congrArg Subtype.val h)⟩
    intro a b
    have to_z : ∀ y : ↑({x}ᶜ : Set S), ((G.induce S).induce ({x}ᶜ : Set S)).Reachable y z' := by
      intro y
      have hyx : y.val.val ≠ x.val := fun h ↦ y.property (Subtype.ext h)
      have walk_avoid : ∀ {K : G.Subgraph}, G.IsSimpleCycleSubgraph K →
          K.verts ⊆ S → ∀ (hyK : y.val.val ∈ K.verts) (hzK : z ∈ K.verts),
          ((G.induce S).induce ({x}ᶜ : Set S)).Reachable y z' := by
        intro K hK hKS hyK hzK
        obtain ⟨p, hp⟩ : ∃ p : K.coe.Walk ⟨y.val.val, hyK⟩ ⟨z, hzK⟩,
            ∀ w ∈ p.support, (w : V) ≠ x.val := by
          by_cases hxK : x.val ∈ K.verts
          · obtain ⟨p, hp⟩ := (hK.connected.preconnected ⟨y.val.val, hyK⟩ ⟨z, hzK⟩)
              |>.exists_walk_notMem_support_of_not_isCutVertex (hK.not_isCutVertex ⟨x.val, hxK⟩)
              (fun h ↦ hyx (congrArg (Subtype.val : K.verts → V) h))
              (fun h ↦ hzx (congrArg (Subtype.val : K.verts → V) h))
            exact ⟨p, fun w hw hwx ↦
              hp (by obtain rfl : w = ⟨x.val, hxK⟩ := Subtype.ext hwx; exact hw)⟩
          · obtain ⟨p⟩ := hK.connected.preconnected ⟨y.val.val, hyK⟩ ⟨z, hzK⟩
            exact ⟨p, fun w _ hwx ↦ hxK (hwx ▸ w.property)⟩
        have hlift : ∀ {a₀ b₀ : K.verts} (q : K.coe.Walk a₀ b₀)
            (ha₀ : (a₀ : V) ≠ x.val) (hb₀ : (b₀ : V) ≠ x.val),
            (∀ w ∈ q.support, (w : V) ≠ x.val) →
            ((G.induce S).induce ({x}ᶜ : Set S)).Walk
              ⟨⟨a₀.val, hKS a₀.property⟩, fun h ↦ ha₀ (congrArg Subtype.val h)⟩
              ⟨⟨b₀.val, hKS b₀.property⟩, fun h ↦ hb₀ (congrArg Subtype.val h)⟩ := by
          intro a₀ b₀ q ha₀ hb₀ hq
          induction q with
          | nil => exact Walk.nil
          | @cons a₀ c₀ b₀ hac₀ q' ih =>
            have hc₀ : (c₀ : V) ≠ x.val :=
              hq c₀ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
            have hadj : ((G.induce S).induce ({x}ᶜ : Set S)).Adj
                ⟨⟨a₀.val, hKS a₀.property⟩, fun h ↦ ha₀ (congrArg Subtype.val h)⟩
                ⟨⟨c₀.val, hKS c₀.property⟩, fun h ↦ hc₀ (congrArg Subtype.val h)⟩ :=
              K.adj_sub hac₀
            exact Walk.cons hadj (ih hc₀ hb₀ fun w hw ↦ hq w (List.mem_cons_of_mem _ hw))
        exact ⟨hlift p hyx hzx hp⟩
      rcases y.val.property with hy₁ | hy₂
      · exact walk_avoid hC₁ Set.subset_union_left hy₁ hz₁
      · exact walk_avoid hC₂ Set.subset_union_right hy₂ hz₂
    exact (to_z a).trans (to_z b).symm
  have h2S : (G.induce S).IsVertexConnected 2 :=
    isVertexConnected_two_iff.mpr ⟨h3, hconn, hcut⟩
  obtain ⟨n, hn, ⟨φ⟩⟩ := hG S h2S
  obtain ⟨hv₁, ha₁⟩ := cycle_subgraph_eq_of_isCycle_induce hn φ hC₁ Set.subset_union_left
  obtain ⟨hv₂, ha₂⟩ := cycle_subgraph_eq_of_isCycle_induce hn φ hC₂ Set.subset_union_right
  ext a b
  · rw [hv₁, hv₂]
  · rw [ha₁, ha₂]

private lemma isPath_append_of_inter_eq {a b c : V} {A : G.Walk a b} {B : G.Walk b c}
    (hA : A.IsPath) (hB : B.IsPath) (hinter : ∀ w ∈ A.support, w ∈ B.support → w = b) :
    (A.append B).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hA, hB.tail, fun w hwA hwB ↦ ?_⟩
  have hwb := hinter w hwA (List.mem_of_mem_tail hwB)
  exact hB.start_notMem_tail_support (hwb ▸ hwB)

private lemma isCycle_append_of_inter_eq {a b : V} {A : G.Walk a b} {B : G.Walk b a}
    (hA : A.IsPath) (hB : B.IsPath) (hAlen : 1 < A.length)
    (hinter : ∀ w ∈ A.support, w ∈ B.support → w = a ∨ w = b) :
    (A.append B).IsCycle := by
  refine hA.isCycle_append hB (fun w hwA hwB ↦ ?_) (Or.inl hAlen)
  rcases hinter w (List.mem_of_mem_tail hwA) (List.mem_of_mem_tail hwB) with rfl | rfl
  · exact hA.start_notMem_tail_support hwA
  · exact hB.start_notMem_tail_support hwB

/-- Every graph with unique edge cycles excludes `diamondGraph` as a topological minor (with no
finiteness assumption). -/
theorem HasUniqueEdgeCycles.not_isTopologicalMinor_diamondGraph (hG : G.HasUniqueEdgeCycles) :
    ¬ diamondGraph.IsTopologicalMinor G := by
  rintro ⟨f, hf⟩
  let P := hf.2.choose
  have hP := hf.2.choose_spec
  have hpath := hP.2.1
  have havoid := hP.2.2.1
  have hdisj := hP.2.2.2
  have h01 : diamondGraph.Adj 0 1 := by decide
  have h12 : diamondGraph.Adj 1 2 := by decide
  have h20 : diamondGraph.Adj 2 0 := by decide
  have h13 : diamondGraph.Adj 1 3 := by decide
  have h32 : diamondGraph.Adj 3 2 := by decide
  have h012_inter : ∀ w ∈ (P h01).support, w ∈ (P h12).support → w = f 1 := fun w hw₁ hw₂ ↦ by
    rcases hdisj h01 h12 (by decide) w hw₁ hw₂ with ⟨rfl | rfl, h | h⟩
    · exact absurd (hf.injective h) (by decide)
    · exact absurd (hf.injective h) (by decide)
    · rfl
    · rfl
  have h012_path : ((P h01).append (P h12)).IsPath :=
    isPath_append_of_inter_eq (hpath h01) (hpath h12) h012_inter
  have h012_20_inter : ∀ w ∈ ((P h01).append (P h12)).support, w ∈ (P h20).support →
      w = f 0 ∨ w = f 2 := by
    intro w hw₁ hw₂
    rw [Walk.mem_support_append_iff] at hw₁
    rcases hw₁ with hw | hw
    · rcases hdisj h01 h20 (by decide) w hw hw₂ with ⟨rfl | rfl, h | h⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
    · rcases hdisj h12 h20 (by decide) w hw hw₂ with ⟨rfl | rfl, h | h⟩
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
      · exact Or.inr rfl
      · exact Or.inr rfl
  have hc1_len : 1 < ((P h01).append (P h12)).length := by
    have l01 : 0 < (P h01).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hf.injective.ne (by decide)))
    have l12 : 0 < (P h12).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hf.injective.ne (by decide)))
    rw [Walk.length_append]; omega
  let c₁ : G.Walk (f 0) (f 0) := ((P h01).append (P h12)).append (P h20)
  have hc₁ : c₁.IsCycle :=
    isCycle_append_of_inter_eq h012_path (hpath h20) hc1_len h012_20_inter
  have h132_inter : ∀ w ∈ (P h13).support, w ∈ (P h32).support → w = f 3 := fun w hw₁ hw₂ ↦ by
    rcases hdisj h13 h32 (by decide) w hw₁ hw₂ with ⟨rfl | rfl, h | h⟩
    · exact absurd (hf.injective h) (by decide)
    · exact absurd (hf.injective h) (by decide)
    · rfl
    · rfl
  have h132_path : ((P h13).append (P h32)).IsPath :=
    isPath_append_of_inter_eq (hpath h13) (hpath h32) h132_inter
  have h0132_inter : ∀ w ∈ (P h01).support, w ∈ ((P h13).append (P h32)).support → w = f 1 := by
    intro w hw₁ hw₂
    rw [Walk.mem_support_append_iff] at hw₂
    rcases hw₂ with hw | hw
    · rcases hdisj h01 h13 (by decide) w hw₁ hw with ⟨rfl | rfl, h | h⟩
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
      · rfl
      · rfl
    · rcases hdisj h01 h32 (by decide) w hw₁ hw with ⟨rfl | rfl, h | h⟩ <;>
        exact absurd (hf.injective h) (by decide)
  have h0132_path : ((P h01).append ((P h13).append (P h32))).IsPath :=
    isPath_append_of_inter_eq (hpath h01) h132_path h0132_inter
  have h0132_20_inter : ∀ w ∈ ((P h01).append ((P h13).append (P h32))).support,
      w ∈ (P h20).support → w = f 0 ∨ w = f 2 := by
    intro w hw₁ hw₂
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hw₁
    rcases hw₁ with hw | hw | hw
    · rcases hdisj h01 h20 (by decide) w hw hw₂ with ⟨rfl | rfl, h | h⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
    · rcases hdisj h13 h20 (by decide) w hw hw₂ with ⟨rfl | rfl, h | h⟩ <;>
        exact absurd (hf.injective h) (by decide)
    · rcases hdisj h32 h20 (by decide) w hw hw₂ with ⟨rfl | rfl, h | h⟩
      · exact absurd (hf.injective h) (by decide)
      · exact absurd (hf.injective h) (by decide)
      · exact Or.inr rfl
      · exact Or.inr rfl
  have hc2_len : 1 < ((P h01).append ((P h13).append (P h32))).length := by
    have l01 : 0 < (P h01).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hf.injective.ne (by decide)))
    have l13 : 0 < (P h13).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hf.injective.ne (by decide)))
    rw [Walk.length_append, Walk.length_append]; omega
  let c₂ : G.Walk (f 0) (f 0) := ((P h01).append ((P h13).append (P h32))).append (P h20)
  have hc₂ : c₂.IsCycle :=
    isCycle_append_of_inter_eq h0132_path (hpath h20) hc2_len h0132_20_inter
  have h01_pos : 0 < (P h01).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (hf.injective.ne (by decide)))
  let e₀ : Sym2 V := s((P h01).getVert 0, (P h01).getVert 1)
  have he₀ : e₀ ∈ (P h01).edges := mem_edges_getVert_add_one (P h01) h01_pos
  have he₀₁ : e₀ ∈ c₁.edges := by
    simp only [c₁, Walk.edges_append, List.mem_append]; exact Or.inl (Or.inl he₀)
  have he₀₂ : e₀ ∈ c₂.edges := by
    simp only [c₂, Walk.edges_append, List.mem_append]; exact Or.inl (Or.inl he₀)
  have hsub_eq : c₁.toSubgraph = c₂.toSubgraph := hG.toSubgraph_eq_of_mem_edges hc₁ hc₂ he₀₁ he₀₂
  have hf3_c2 : f 3 ∈ c₂.toSubgraph.verts := by
    rw [Walk.mem_verts_toSubgraph]
    simp only [c₂, Walk.mem_support_append_iff]
    exact Or.inl (Or.inr (Or.inl (Walk.end_mem_support _)))
  have hf3_c1 : f 3 ∈ c₁.support := by
    rwa [← Walk.mem_verts_toSubgraph, hsub_eq]
  simp only [c₁, Walk.mem_support_append_iff] at hf3_c1
  rcases hf3_c1 with (hf3 | hf3) | hf3
  · exact absurd (havoid h01 (3 : Fin 4) hf3) (by decide)
  · exact absurd (havoid h12 (3 : Fin 4) hf3) (by decide)
  · exact absurd (havoid h20 (3 : Fin 4) hf3) (by decide)

/-- Every `2`-connected cactus graph excludes `diamondGraph` as a topological minor (with no
finiteness assumption). -/
theorem IsTwoConnectedCactus.not_isTopologicalMinor_diamondGraph (hG : G.IsTwoConnectedCactus) :
    ¬ diamondGraph.IsTopologicalMinor G :=
  hG.hasUniqueEdgeCycles.not_isTopologicalMinor_diamondGraph

private lemma mem_takeUntil_inter_dropUntil [DecidableEq V] {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.support) (hxv : x ≠ v) :
    ∀ z ∈ (p.takeUntil x hx).support, z ∈ (p.dropUntil x hx).support → z = x := by
  intro z hz₁ hz₂
  by_contra hzx
  have happ : ((p.takeUntil x hx).append (p.dropUntil x hx)).IsPath := (p.take_spec hx).symm ▸ hp
  have hdisj := (Walk.isPath_append (p.takeUntil x hx) (p.dropUntil x hx)).mp happ |>.2.2
  have hz_tail : z ∈ (p.dropUntil x hx).support.tail := by
    have hnn : ¬ (p.dropUntil x hx).Nil := Walk.not_nil_of_ne hxv
    rcases hp_drop : p.dropUntil x hx with _ | ⟨hadj, q⟩
    · exact absurd Walk.Nil.nil (hp_drop ▸ hnn)
    · rw [Walk.support_cons, List.tail_cons]
      have hz_mem : z ∈ (Walk.cons hadj q).support := hp_drop ▸ hz₂
      rw [Walk.support_cons, List.mem_cons] at hz_mem
      exact hz_mem.resolve_left hzx
  exact hdisj hz₁ hz_tail

private lemma exists_diamondGraph_isTopologicalMinor_of_three_paths {W : Type*} {H : SimpleGraph W}
    {u v : W} (huv : u ≠ v) (A B C : H.Walk u v) (hA : A.IsPath) (hB : B.IsPath) (hC : C.IsPath)
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hAB : A.InternallyDisjoint B) (hAC : A.InternallyDisjoint C) (hBC : B.InternallyDisjoint C) :
    diamondGraph.IsTopologicalMinor H := by
  classical
  have hAB' : ∀ z ∈ A.support, z ∈ B.support → z = u ∨ z = v := Walk.internallyDisjoint_def.mp hAB
  have hAC' : ∀ z ∈ A.support, z ∈ C.support → z = u ∨ z = v := Walk.internallyDisjoint_def.mp hAC
  have hBC' : ∀ z ∈ B.support, z ∈ C.support → z = u ∨ z = v := Walk.internallyDisjoint_def.mp hBC
  let x₀ := A.getVert 1
  let x₃ := B.getVert 1
  have hx₀A : x₀ ∈ A.support := A.getVert_mem_support 1
  have hx₃B : x₃ ∈ B.support := B.getVert_mem_support 1
  have hx₀u : x₀ ≠ u := fun h ↦ by
    have h0 := (hA.getVert_eq_start_iff (by omega)).mp h
    omega
  have hx₀v : x₀ ≠ v := fun h ↦ by
    have hlen := (hA.getVert_eq_end_iff (by omega)).mp h
    omega
  have hx₃u : x₃ ≠ u := fun h ↦ by
    have h0 := (hB.getVert_eq_start_iff (by omega)).mp h
    omega
  have hx₃v : x₃ ≠ v := fun h ↦ by
    have hlen := (hB.getVert_eq_end_iff (by omega)).mp h
    omega
  have hx₀₃ : x₀ ≠ x₃ := fun h ↦ by
    rcases hAB' x₀ hx₀A (h ▸ hx₃B) with hx0 | hx0
    · exact hx₀u hx0
    · exact hx₀v hx0
  let A₁ := A.takeUntil x₀ hx₀A
  let A₂ := A.dropUntil x₀ hx₀A
  let B₁ := B.takeUntil x₃ hx₃B
  let B₂ := B.dropUntil x₃ hx₃B
  have hA₁ : A₁.IsPath := hA.takeUntil hx₀A
  have hA₂ : A₂.IsPath := hA.dropUntil hx₀A
  have hB₁ : B₁.IsPath := hB.takeUntil hx₃B
  have hB₂ : B₂.IsPath := hB.dropUntil hx₃B
  have hA₁_sub : A₁.support ⊆ A.support := A.support_takeUntil_subset_support hx₀A
  have hA₂_sub : A₂.support ⊆ A.support := A.support_dropUntil_subset_support hx₀A
  have hB₁_sub : B₁.support ⊆ B.support := B.support_takeUntil_subset_support hx₃B
  have hB₂_sub : B₂.support ⊆ B.support := B.support_dropUntil_subset_support hx₃B
  have hv_A₁ : v ∉ A₁.support := Walk.endpoint_notMem_support_takeUntil hA hx₀A hx₀v.symm
  have hA₁₂ : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x₀ :=
    mem_takeUntil_inter_dropUntil hA hx₀A hx₀v
  have hu_A₂ : u ∉ A₂.support := fun hu ↦ hx₀u (hA₁₂ u A₁.start_mem_support hu).symm
  have hv_B₁ : v ∉ B₁.support := Walk.endpoint_notMem_support_takeUntil hB hx₃B hx₃v.symm
  have hB₁₂ : ∀ z ∈ B₁.support, z ∈ B₂.support → z = x₃ :=
    mem_takeUntil_inter_dropUntil hB hx₃B hx₃v
  have hu_B₂ : u ∉ B₂.support := fun hu ↦ hx₃u (hB₁₂ u B₁.start_mem_support hu).symm
  let f : Fin 4 → W := fun | 0 => x₀ | 1 => u | 2 => v | 3 => x₃
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;>
      first | rfl | exact absurd hab hx₀u | exact absurd hab hx₀v | exact absurd hab hx₀₃ |
        exact absurd hab.symm hx₀u | exact absurd hab huv | exact absurd hab.symm hx₃u |
        exact absurd hab.symm hx₀v | exact absurd hab.symm huv | exact absurd hab.symm hx₃v |
        exact absurd hab.symm hx₀₃ | exact absurd hab hx₃u | exact absurd hab hx₃v
  let P : ∀ {a b : Fin 4}, diamondGraph.Adj a b → H.Walk (f a) (f b)
    | 0, 1, _ => A₁.reverse
    | 1, 0, _ => A₁
    | 0, 2, _ => A₂
    | 2, 0, _ => A₂.reverse
    | 1, 2, _ => C
    | 2, 1, _ => C.reverse
    | 1, 3, _ => B₁
    | 3, 1, _ => B₁.reverse
    | 2, 3, _ => B₂.reverse
    | 3, 2, _ => B₂
    | 0, 0, h | 0, 3, h | 1, 1, h | 2, 2, h | 3, 0, h | 3, 3, h => False.elim (by revert h; decide)
  have hP_path : ∀ ⦃a b : Fin 4⦄ (h : diamondGraph.Adj a b), (P h).IsPath := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [P] <;>
      first | exact absurd hab (by decide) | exact hA₁ | exact hA₁.reverse |
        exact hA₂ | exact hA₂.reverse | exact hC | exact hC.reverse |
        exact hB₁ | exact hB₁.reverse | exact hB₂ | exact hB₂.reverse
  have hsupp_mem : ∀ {a b : Fin 4} (hab : diamondGraph.Adj a b) (z : W),
      z ∈ (P hab).support →
        ((s(a, b) = s(0, 1) ∧ z ∈ A₁.support) ∨
         (s(a, b) = s(0, 2) ∧ z ∈ A₂.support) ∨
         (s(a, b) = s(1, 2) ∧ z ∈ C.support) ∨
         (s(a, b) = s(1, 3) ∧ z ∈ B₁.support) ∨
         (s(a, b) = s(2, 3) ∧ z ∈ B₂.support)) := by
    intro a b hab z hz
    fin_cases a <;> fin_cases b <;> dsimp only [P] at hz <;>
      try simp only [Walk.support_reverse, List.mem_reverse] at hz
    · exact absurd hab (by decide)
    · exact Or.inl ⟨rfl, hz⟩
    · exact Or.inr (Or.inl ⟨rfl, hz⟩)
    · exact absurd hab (by decide)
    · exact Or.inl ⟨Sym2.eq_swap, hz⟩
    · exact absurd hab (by decide)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hz⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz⟩)))
    · exact Or.inr (Or.inl ⟨Sym2.eq_swap, hz⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hz⟩))
    · exact absurd hab (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hz⟩)))
    · exact absurd hab (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, hz⟩)))
    · exact absurd hab (by decide)
  have hmem_pair : ∀ {a b : Fin 4} {e : Sym2 (Fin 4)} {z : W},
      s(a, b) = e → (z = f 0 ∧ (0 : Fin 4) ∈ e) ∨ (z = f 1 ∧ (1 : Fin 4) ∈ e) ∨
        (z = f 2 ∧ (2 : Fin 4) ∈ e) ∨ (z = f 3 ∧ (3 : Fin 4) ∈ e) → z = f a ∨ z = f b := by
    intro a b e z he hz
    subst he
    rcases hz with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;>
      rcases Sym2.mem_iff.mp hm with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hbranch_avoid : ∀ {a b c : Fin 4} (hab : diamondGraph.Adj a b),
      f c ∈ (P hab).support → c = a ∨ c = b := by
    intro a b c hab hmem
    rcases hsupp_mem hab (f c) hmem with ⟨he, hz⟩ | ⟨he, hz⟩ | ⟨he, hz⟩ | ⟨he, hz⟩ | ⟨he, hz⟩
    · fin_cases c <;> dsimp [f] at hz
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (0 : Fin 4) ∈ s(0, 1)))
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (1 : Fin 4) ∈ s(0, 1)))
      · exact (hv_A₁ hz).elim
      · rcases hAB' x₃ (hA₁_sub hz) hx₃B with hx3 | hx3
        · exact (hx₃u hx3).elim
        · exact (hx₃v hx3).elim
    · fin_cases c <;> dsimp [f] at hz
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (0 : Fin 4) ∈ s(0, 2)))
      · exact (hu_A₂ hz).elim
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (2 : Fin 4) ∈ s(0, 2)))
      · rcases hAB' x₃ (hA₂_sub hz) hx₃B with hx3 | hx3
        · exact (hx₃u hx3).elim
        · exact (hx₃v hx3).elim
    · fin_cases c <;> dsimp [f] at hz
      · rcases hAC' x₀ hx₀A hz with hx0 | hx0
        · exact (hx₀u hx0).elim
        · exact (hx₀v hx0).elim
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (1 : Fin 4) ∈ s(1, 2)))
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (2 : Fin 4) ∈ s(1, 2)))
      · rcases hBC' x₃ hx₃B hz with hx3 | hx3
        · exact (hx₃u hx3).elim
        · exact (hx₃v hx3).elim
    · fin_cases c <;> dsimp [f] at hz
      · rcases hAB' x₀ hx₀A (hB₁_sub hz) with hx0 | hx0
        · exact (hx₀u hx0).elim
        · exact (hx₀v hx0).elim
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (1 : Fin 4) ∈ s(1, 3)))
      · exact (hv_B₁ hz).elim
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (3 : Fin 4) ∈ s(1, 3)))
    · fin_cases c <;> dsimp [f] at hz
      · rcases hAB' x₀ hx₀A (hB₂_sub hz) with hx0 | hx0
        · exact (hx₀u hx0).elim
        · exact (hx₀v hx0).elim
      · exact (hu_B₂ hz).elim
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (2 : Fin 4) ∈ s(2, 3)))
      · exact Sym2.mem_iff.mp (he ▸ (by simp : (3 : Fin 4) ∈ s(2, 3)))
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hfinj (fun _ _ h ↦ P h) hP_path
    (fun _ _ h w hw ↦ hbranch_avoid h hw) ?_⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne x hx₁ hx₂
  have key : ∀ {a₁ b₁ a₂ b₂ : Fin 4} (ha₁ : diamondGraph.Adj a₁ b₁) (ha₂ : diamondGraph.Adj a₂ b₂),
      s(a₁, b₁) ≠ s(a₂, b₂) → x ∈ (P ha₁).support → x ∈ (P ha₂).support →
      x = f a₁ ∨ x = f b₁ := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hsne hxa hxb
    rcases hsupp_mem ha₁ x hxa with ⟨he₁, h₁'⟩ | ⟨he₁, h₁'⟩ | ⟨he₁, h₁'⟩ |
      ⟨he₁, h₁'⟩ | ⟨he₁, h₁'⟩ <;>
    rcases hsupp_mem ha₂ x hxb with ⟨he₂, h₂'⟩ | ⟨he₂, h₂'⟩ | ⟨he₂, h₂'⟩ |
      ⟨he₂, h₂'⟩ | ⟨he₂, h₂'⟩
    · exact absurd (he₁.trans he₂.symm) hsne
    · exact hmem_pair he₁ (Or.inl ⟨hA₁₂ x h₁' h₂', by simp⟩)
    · rcases hAC' x (hA₁_sub h₁') h₂' with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_A₁ h₁').elim
    · rcases hAB' x (hA₁_sub h₁') (hB₁_sub h₂') with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_A₁ h₁').elim
    · rcases hAB' x (hA₁_sub h₁') (hB₂_sub h₂') with rfl | rfl
      · exact (hu_B₂ h₂').elim
      · exact (hv_A₁ h₁').elim
    · exact hmem_pair he₁ (Or.inl ⟨hA₁₂ x h₂' h₁', by simp⟩)
    · exact absurd (he₁.trans he₂.symm) hsne
    · rcases hAC' x (hA₂_sub h₁') h₂' with rfl | rfl
      · exact (hu_A₂ h₁').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · rcases hAB' x (hA₂_sub h₁') (hB₁_sub h₂') with rfl | rfl
      · exact (hu_A₂ h₁').elim
      · exact (hv_B₁ h₂').elim
    · rcases hAB' x (hA₂_sub h₁') (hB₂_sub h₂') with rfl | rfl
      · exact (hu_A₂ h₁').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · rcases hAC' x (hA₁_sub h₂') h₁' with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_A₁ h₂').elim
    · rcases hAC' x (hA₂_sub h₂') h₁' with rfl | rfl
      · exact (hu_A₂ h₂').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · exact absurd (he₁.trans he₂.symm) hsne
    · rcases hBC' x (hB₁_sub h₂') h₁' with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_B₁ h₂').elim
    · rcases hBC' x (hB₂_sub h₂') h₁' with rfl | rfl
      · exact (hu_B₂ h₂').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · rcases hAB' x (hA₁_sub h₂') (hB₁_sub h₁') with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_B₁ h₁').elim
    · rcases hAB' x (hA₂_sub h₂') (hB₁_sub h₁') with rfl | rfl
      · exact (hu_A₂ h₂').elim
      · exact (hv_B₁ h₁').elim
    · rcases hBC' x (hB₁_sub h₁') h₂' with rfl | rfl
      · exact hmem_pair he₁ (Or.inr (Or.inl ⟨rfl, by simp⟩))
      · exact (hv_B₁ h₁').elim
    · exact absurd (he₁.trans he₂.symm) hsne
    · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inr ⟨hB₁₂ x h₁' h₂', by simp⟩)))
    · rcases hAB' x (hA₁_sub h₂') (hB₂_sub h₁') with rfl | rfl
      · exact (hu_B₂ h₁').elim
      · exact (hv_A₁ h₂').elim
    · rcases hAB' x (hA₂_sub h₂') (hB₂_sub h₁') with rfl | rfl
      · exact (hu_A₂ h₂').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · rcases hBC' x (hB₂_sub h₁') h₂' with rfl | rfl
      · exact (hu_B₂ h₁').elim
      · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩)))
    · exact hmem_pair he₁ (Or.inr (Or.inr (Or.inr ⟨hB₁₂ x h₂' h₁', by simp⟩)))
    · exact absurd (he₁.trans he₂.symm) hsne
  exact ⟨key h₁ h₂ hne hx₁ hx₂, key h₂ h₁ hne.symm hx₂ hx₁⟩

private lemma earStart_exists_cycle {W : Type*} {H : SimpleGraph W} {K : H.Subgraph}
    (s : H.EarStart K) (hs : s.IsCycle) :
    ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ K = c.toSubgraph := by
  cases s with
  | vertex v => exact (EarStart.isCycle_vertex v |>.mp hs).elim
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

/-- In a finite graph, excluding `diamondGraph` as a topological minor forces every
`2`-vertex-connected induced subgraph to be a cycle. -/
theorem isTwoConnectedCactus_of_not_isTopologicalMinor_diamondGraph [Finite V]
    (hG : ¬ diamondGraph.IsTopologicalMinor G) : G.IsTwoConnectedCactus := by
  intro S hS
  classical
  let H := G.induce S
  have hH_no : ¬ diamondGraph.IsTopologicalMinor H := not_isTopologicalMinor_induce hG S
  obtain ⟨d, hd⟩ := isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hS
  obtain ⟨r, c, hc, hsub0⟩ := earStart_exists_cycle d.start hd.start_isCycle
  by_cases hlen : d.length = 0
  · have htop : (⊤ : H.Subgraph) = c.toSubgraph := by
      rw [← d.subgraphAfter_last, ← hsub0]
      exact congrArg d.subgraphAfter (Fin.ext (by simp [hlen]))
    have hiso : H ≃g c.toSubgraph.coe := by
      refine Subgraph.topIso.symm.trans ?_
      rw [htop]
    exact ⟨c.length, hc.three_le_length, ⟨hiso.trans (toSubgraphIsoCycleGraph c hc).symm⟩⟩
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero hlen
    let i₀ : Fin d.length := ⟨0, hpos⟩
    have hkind := hd.earAt_kind_eq_open i₀
    have hsub0' : d.subgraphAfter i₀.castSucc = c.toSubgraph := hsub0
    cases hear : d.earAt i₀ with
    | closed =>
      rw [hear, Ear.kind_closed] at hkind
      exact EarKind.noConfusion hkind
    | @«open» u v p hp hu hv huv hint hedge =>
      have hu_supp : u ∈ c.support := by
        rw [← Walk.mem_verts_toSubgraph, ← hsub0']; exact hu
      have hv_supp : v ∈ c.support := by
        rw [← Walk.mem_verts_toSubgraph, ← hsub0']; exact hv
      have hint' : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ c.support := by
        intro w hw hwu hwv hwc
        rw [← Walk.mem_verts_toSubgraph, ← hsub0'] at hwc
        exact hint w hw hwu hwv hwc
      have hedge' : ∀ e ∈ p.edges, e ∉ c.edges := by
        intro e he hec
        rw [← Walk.mem_edges_toSubgraph, ← hsub0'] at hec
        exact hedge e he hec
      let c' := c.rotate u hu_supp
      have hc' : c'.IsCycle := hc.rotate hu_supp
      have hv' : v ∈ c'.support := (c.mem_support_rotate_iff u hu_supp).2 hv_supp
      let p₁ := c'.takeUntil v hv'
      let p₂ := (c'.dropUntil v hv').reverse
      have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hv'
      have hp₂ : p₂.IsPath := by
        rw [Walk.isPath_reverse_iff]
        have hnn : ¬ p₁.Nil := Walk.not_nil_of_ne huv
        exact Walk.IsCycle.isPath_of_append_right hnn
          (by simpa only [p₁, Walk.take_spec] using hc')
      have hp₁₂ : p₁.InternallyDisjoint p₂ :=
        hc'.takeUntil_internallyDisjoint_dropUntil_reverse hv'
      have hp₁_supp : ∀ w ∈ p₁.support, w ∈ c.support := fun w hw ↦
        (c.mem_support_rotate_iff u hu_supp).mp (c'.support_takeUntil_subset_support hv' hw)
      have hp₂_supp : ∀ w ∈ p₂.support, w ∈ c.support := fun w hw ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact (c.mem_support_rotate_iff u hu_supp).mp (c'.support_dropUntil_subset_support hv' hw)
      have hp₁_p : p₁.InternallyDisjoint p := Walk.internallyDisjoint_def.mpr fun w hw₁ hwp ↦ by
        by_contra! hne
        exact hint' w hwp hne.1 hne.2 (hp₁_supp w hw₁)
      have hp₂_p : p₂.InternallyDisjoint p := Walk.internallyDisjoint_def.mpr fun w hw₂ hwp ↦ by
        by_contra! hne
        exact hint' w hwp hne.1 hne.2 (hp₂_supp w hw₂)
      have hlen12 : 3 ≤ p₁.length + p₂.length := by
        have h3 := hc'.three_le_length
        have hspec := congrArg Walk.length (c'.take_spec hv')
        rw [Walk.length_append] at hspec
        simp only [p₁, p₂, Walk.length_reverse]
        omega
      have hex_diam : diamondGraph.IsTopologicalMinor H := by
        by_cases hp_len : 2 ≤ p.length
        · by_cases hp₁_len : 2 ≤ p₁.length
          · exact exists_diamondGraph_isTopologicalMinor_of_three_paths huv p₁ p p₂
              hp₁ hp hp₂ hp₁_len hp_len hp₁_p hp₁₂ hp₂_p.symm
          · have hp₂_len : 2 ≤ p₂.length := by omega
            exact exists_diamondGraph_isTopologicalMinor_of_three_paths huv p₂ p p₁
              hp₂ hp hp₁ hp₂_len hp_len hp₂_p hp₁₂.symm hp₁_p.symm
        · have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
          have hp_eq1 : p.length = 1 := by omega
          have hedge_uv : s(u, v) ∈ p.edges := by
            have hmem := mem_edges_getVert_add_one p (k := 0) (by omega)
            have h1 : (0 + 1 : ℕ) = p.length := by omega
            rwa [Walk.getVert_zero, h1, Walk.getVert_length] at hmem
          have hnot_c' : s(u, v) ∉ c'.edges := fun h ↦
            hedge' s(u, v) hedge_uv ((c.rotate_edges u hu_supp).mem_iff.mp h)
          have hp₁_len : 2 ≤ p₁.length := by
            by_contra! hlt
            have hp₁_pos : 0 < p₁.length :=
              Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
            have hp₁_eq1 : p₁.length = 1 := by omega
            have hmem1 : s(u, v) ∈ p₁.edges := by
              have hmem := mem_edges_getVert_add_one p₁ (k := 0) (by omega)
              have h1 : (0 + 1 : ℕ) = p₁.length := by omega
              rwa [Walk.getVert_zero, h1, Walk.getVert_length] at hmem
            exact hnot_c' (c'.edges_takeUntil_subset_edges hv' hmem1)
          have hp₂_len : 2 ≤ p₂.length := by
            by_contra! hlt
            have hp₂_pos : 0 < p₂.length :=
              Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
            have hp₂_eq1 : p₂.length = 1 := by omega
            have hmem2 : s(u, v) ∈ p₂.edges := by
              have hmem := mem_edges_getVert_add_one p₂ (k := 0) (by omega)
              have h1 : (0 + 1 : ℕ) = p₂.length := by omega
              rwa [Walk.getVert_zero, h1, Walk.getVert_length] at hmem
            rw [Walk.edges_reverse, List.mem_reverse] at hmem2
            exact hnot_c' (c'.edges_dropUntil_subset_edges hv' hmem2)
          exact exists_diamondGraph_isTopologicalMinor_of_three_paths huv p₁ p₂ p
            hp₁ hp₂ hp hp₁_len hp₂_len hp₁₂ hp₁_p hp₂_p
      exact absurd hex_diam hH_no

/-- For a finite graph, excluding `diamondGraph` as a topological minor is equivalent to every
`2`-vertex-connected induced subgraph being a cycle. -/
theorem not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus [Finite V] :
    ¬ diamondGraph.IsTopologicalMinor G ↔ G.IsTwoConnectedCactus :=
  ⟨isTwoConnectedCactus_of_not_isTopologicalMinor_diamondGraph,
    IsTwoConnectedCactus.not_isTopologicalMinor_diamondGraph⟩

/-- For a finite graph, being a `2`-connected cactus is equivalent to having unique edge cycles. -/
theorem isTwoConnectedCactus_iff_hasUniqueEdgeCycles [Finite V] :
    G.IsTwoConnectedCactus ↔ G.HasUniqueEdgeCycles :=
  ⟨IsTwoConnectedCactus.hasUniqueEdgeCycles, fun hG ↦
    isTwoConnectedCactus_of_not_isTopologicalMinor_diamondGraph
      hG.not_isTopologicalMinor_diamondGraph⟩

/-- For a finite graph, excluding `diamondGraph` as a topological minor is equivalent to having
unique edge cycles. -/
theorem not_isTopologicalMinor_diamondGraph_iff_hasUniqueEdgeCycles [Finite V] :
    ¬ diamondGraph.IsTopologicalMinor G ↔ G.HasUniqueEdgeCycles :=
  not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus.trans
    isTwoConnectedCactus_iff_hasUniqueEdgeCycles

private lemma enat_add_one_le_of_lt {a : ℕ} {x : ℕ∞} (h : (a : ℕ∞) < x) :
    ((a + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe n =>
    rw [ENat.natCast_lt_natCast] at h
    exact ENat.natCast_le_natCast.mpr h

/-- Every connected `2`-connected cactus graph is a cactus graph (with no finiteness assumption). -/
theorem IsTwoConnectedCactus.isCactus (hconn : G.Connected) (hG : G.IsTwoConnectedCactus) :
    G.IsCactus := by
  refine ⟨hconn, fun B hB ↦ ?_⟩
  rcases le_or_gt B.encard 1 with h1 | h1
  · exact Or.inl (Set.encard_le_one_iff_subsingleton.mp h1)
  · have h2 : (2 : ℕ∞) ≤ B.encard := enat_add_one_le_of_lt h1
    rcases eq_or_lt_of_le h2 with heq | hgt
    · refine Or.inr (Or.inl ⟨hB, ?_⟩)
      have hfin : B.Finite := Set.encard_lt_top_iff.mp (heq ▸ (by decide : (2 : ℕ∞) < ⊤))
      have hcast : (B.ncard : ℕ∞) = 2 := by rw [hfin.cast_ncard_eq, heq]
      exact_mod_cast hcast
    · have h3 : (3 : ℕ∞) ≤ B.encard := enat_add_one_le_of_lt hgt
      obtain ⟨n, hn, ⟨e⟩⟩ := hG B (hB.isVertexConnected_two h3)
      exact Or.inr (Or.inr ⟨hB, n, hn, ⟨e⟩⟩)

private def cycleGraphComplIsoPathGraph (m : ℕ) (v : Fin (m + 3)) :
    (cycleGraph (m + 3)).induce {y : Fin (m + 3) | y ≠ v} ≃g pathGraph (m + 2) := by
  let toFun : {y : Fin (m + 3) | y ≠ v} → Fin (m + 2) := fun ⟨y, hy⟩ ↦
    ⟨(y - v).val - 1, by
      have hpos : 0 < (y - v).val := by
        by_contra h0
        have h0' : y - v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        exact hy (sub_eq_zero.mp h0')
      have hlt := (y - v).isLt
      omega⟩
  let invFun : Fin (m + 2) → {y : Fin (m + 3) | y ≠ v} := fun k ↦
    ⟨v + ⟨k.val + 1, by omega⟩, fun h ↦ by
      have hsub : (⟨k.val + 1, by omega⟩ : Fin (m + 3)) = 0 := by
        simpa using congrArg (· - v) h
      have hval := congrArg Fin.val hsub
      simp at hval⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    have hpos : 0 < (y - v).val := by
      by_contra h0
      exact hy (sub_eq_zero.mp (Fin.ext (by simp only [Fin.val_zero]; omega)))
    have hfin : (⟨(y - v).val - 1 + 1, by omega⟩ : Fin (m + 3)) = y - v :=
      Fin.ext (Nat.sub_add_cancel hpos)
    dsimp [invFun, toFun]
    rw [hfin, add_sub_cancel]
  have hright : Function.RightInverse invFun toFun := by
    intro k
    apply Fin.ext
    dsimp [toFun, invFun]
    rw [add_sub_cancel_left]
    simp
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun {a b} ↦ ?_⟩
  change (pathGraph (m + 2)).Adj (toFun a) (toFun b) ↔ (cycleGraph (m + 3)).Adj a.val b.val
  rw [cycleGraph_adj, pathGraph_adj]
  have ha_pos : 0 < (a.val - v).val := by
    by_contra h0; exact a.property (sub_eq_zero.mp (Fin.ext (by simp only [Fin.val_zero]; omega)))
  have hb_pos : 0 < (b.val - v).val := by
    by_contra h0; exact b.property (sub_eq_zero.mp (Fin.ext (by simp only [Fin.val_zero]; omega)))
  have hsub_iff : ∀ x y : Fin (m + 3), 0 < (x - v).val → 0 < (y - v).val →
      (x - y = 1 ↔ (y - v).val - 1 + 1 = (x - v).val - 1) := by
    intro x y hx hy
    have hxy : x - y = (x - v) - (y - v) := (sub_sub_sub_cancel_right x y v).symm
    rw [hxy, sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add]
    have h1val : (1 : Fin (m + 3)).val = 1 := by
      change 1 % (m + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1val]
    by_cases hlt : (y - v).val + 1 < m + 3
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : (y - v).val + 1 = m + 3 := by have := (y - v).isLt; omega
      rw [heq, Nat.mod_self]; omega
  rw [hsub_iff a.val b.val ha_pos hb_pos, hsub_iff b.val a.val hb_pos ha_pos, or_comm]

private lemma isAcyclic_induce_compl_cycleGraph (n : ℕ) (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).induce {y : Fin n | y ≠ v}).IsAcyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact (cycleGraphComplIsoPathGraph m v).isAcyclic_iff.mpr (isAcyclic_pathGraph (m + 2))

/-- Every finite cactus graph has the property that every `2`-vertex-connected induced subgraph
is a cycle `cycleGraph n` (`n ≥ 3`). -/
theorem IsCactus.isTwoConnectedCactus [Finite V] (hG : G.IsCactus) :
    G.IsTwoConnectedCactus := by
  intro S hS
  have hS_conn : (G.induce S).Connected := hS.connected (by decide)
  have hS_cut : ∀ v, ¬ (G.induce S).IsCutVertex v := (isVertexConnected_two_iff.mp hS).2.2
  obtain ⟨B, hB, hSB⟩ := G.exists_isBlock_superset hS_conn hS_cut
  have h3B : (3 : ℕ∞) ≤ B.encard := by
    rw [← ENat.card_coe_set_eq]
    refine hS.add_one_le_card.trans (ENat.card_le_card_of_injective
      (f := fun x : S ↦ (⟨x.val, hSB x.property⟩ : B)) ?_)
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : B → V) hxy)
  have hB_cyc : G.IsCycleBlock B := by
    rcases hG.2 B hB with hsub | hedge | hcyc
    · have h1 : B.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hsub
      exact absurd (h3B.trans h1) (by decide)
    · have h2 : B.encard = 2 := by
        have hfin : B.Finite := Set.toFinite B
        rw [← hfin.cast_ncard_eq, hedge.2]; rfl
      rw [h2] at h3B; exact absurd h3B (by decide)
    · exact hcyc
  obtain ⟨_, n, hn, ⟨e⟩⟩ := hB_cyc
  have hBS : B = S := by
    apply Set.Subset.antisymm _ hSB
    intro x hxB
    by_contra hxS
    let y₀ := e ⟨x, hxB⟩
    let emb : G.induce S ↪g (cycleGraph n).induce {y : Fin n | y ≠ y₀} :=
      { toFun z := ⟨e ⟨z.val, hSB z.property⟩, fun heq ↦ hxS (by
          have hzx : (⟨z.val, hSB z.property⟩ : B) = ⟨x, hxB⟩ := e.injective heq
          have hval : z.val = x := congrArg (Subtype.val : B → V) hzx
          exact hval ▸ z.property)⟩
        inj' z₁ z₂ heq := Subtype.ext (by
          have h1 : (⟨z₁.val, hSB z₁.property⟩ : B) = ⟨z₂.val, hSB z₂.property⟩ :=
            e.injective (congrArg (Subtype.val : {y : Fin n | y ≠ y₀} → Fin n) heq)
          exact congrArg (Subtype.val : B → V) h1)
        map_rel_iff' {z₁ z₂} := by
          change (cycleGraph n).Adj (e ⟨z₁.val, hSB z₁.property⟩)
              (e ⟨z₂.val, hSB z₂.property⟩) ↔ G.Adj z₁.val z₂.val
          exact e.map_adj_iff }
    have hS_acyc : (G.induce S).IsAcyclic :=
      (isAcyclic_induce_compl_cycleGraph n hn y₀).embedding emb
    have hnt : Nontrivial S :=
      (ENat.one_lt_card_iff_nontrivial S).mp (lt_of_lt_of_le (by decide) hS.add_one_le_card)
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    obtain ⟨c, hc, -⟩ := hS.exists_isCycle_mem_support hab
    exact hS_acyc c hc
  subst hBS
  exact ⟨n, hn, ⟨e⟩⟩

/-- For a finite connected graph, `IsCactus` is equivalent to `IsTwoConnectedCactus`. -/
theorem isCactus_iff_isTwoConnectedCactus [Finite V] (hconn : G.Connected) :
    G.IsCactus ↔ G.IsTwoConnectedCactus :=
  ⟨IsCactus.isTwoConnectedCactus, IsTwoConnectedCactus.isCactus hconn⟩

/-- For a finite connected graph, `IsCactus` is equivalent to excluding `diamondGraph` as a
topological minor. -/
theorem isCactus_iff_not_isTopologicalMinor_diamondGraph [Finite V] (hconn : G.Connected) :
    G.IsCactus ↔ ¬ diamondGraph.IsTopologicalMinor G :=
  (isCactus_iff_isTwoConnectedCactus hconn).trans
    not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus.symm

/-- For a finite connected graph, `IsCactus` is equivalent to `HasUniqueEdgeCycles`. -/
theorem isCactus_iff_hasUniqueEdgeCycles [Finite V] (hconn : G.Connected) :
    G.IsCactus ↔ G.HasUniqueEdgeCycles :=
  (isCactus_iff_isTwoConnectedCactus hconn).trans isTwoConnectedCactus_iff_hasUniqueEdgeCycles

/-- **Four-way characterization of finite cactus graphs**: for any finite connected simple graph
`G`, the following are equivalent:
1. `G.IsCactus` (every block is a singleton, edge, or cycle),
2. `¬ SimpleGraph.diamondGraph.IsTopologicalMinor G`,
3. `G.IsTwoConnectedCactus` (every `2`-vertex-connected induced subgraph is a cycle),
4. `G.HasUniqueEdgeCycles` (no edge belongs to two distinct simple cycle subgraphs). -/
theorem isCactus_tfae [Finite V] (hconn : G.Connected) :
    List.TFAE [G.IsCactus, ¬ diamondGraph.IsTopologicalMinor G,
      G.IsTwoConnectedCactus, G.HasUniqueEdgeCycles] := by
  tfae_have 1 ↔ 3 := isCactus_iff_isTwoConnectedCactus hconn
  tfae_have 2 ↔ 3 := not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus
  tfae_have 3 ↔ 4 := isTwoConnectedCactus_iff_hasUniqueEdgeCycles
  tfae_finish

/-- Every connected induced subgraph of a finite cactus graph is a cactus graph. -/
theorem IsCactus.induce_of_connected [Finite V] (hG : G.IsCactus) {S : Set V}
    (hS : (G.induce S).Connected) : (G.induce S).IsCactus :=
  (isCactus_iff_not_isTopologicalMinor_diamondGraph hS).mpr
    (not_isTopologicalMinor_induce
      ((isCactus_iff_not_isTopologicalMinor_diamondGraph hG.1).mp hG) S)

end EquivalenceProofs

section ConcreteWitnesses

/-! ### Concrete Negative and Positive Witnesses -/

/-- `diamondGraph` is a topological minor of itself. -/
theorem isTopologicalMinor_diamondGraph_self : diamondGraph.IsTopologicalMinor diamondGraph :=
  IsTopologicalMinor.refl diamondGraph

/-- `diamondGraph` is not a cactus graph. -/
theorem not_isCactus_diamondGraph : ¬ diamondGraph.IsCactus := fun h ↦
  ((isCactus_iff_not_isTopologicalMinor_diamondGraph h.1).mp h)
    isTopologicalMinor_diamondGraph_self

/-- `diamondGraph` is not a `2`-connected cactus graph. -/
theorem not_isTwoConnectedCactus_diamondGraph : ¬ diamondGraph.IsTwoConnectedCactus := fun h ↦
  h.not_isTopologicalMinor_diamondGraph isTopologicalMinor_diamondGraph_self

/-- `diamondGraph` does not have unique edge cycles. -/
theorem not_hasUniqueEdgeCycles_diamondGraph : ¬ diamondGraph.HasUniqueEdgeCycles := fun h ↦
  h.not_isTopologicalMinor_diamondGraph isTopologicalMinor_diamondGraph_self

/-- No cycle graph `cycleGraph n` (`n ∈ ℕ`) contains `diamondGraph` as a topological minor. -/
theorem not_isTopologicalMinor_diamondGraph_cycleGraph (n : ℕ) :
    ¬ diamondGraph.IsTopologicalMinor (cycleGraph n) := by
  rintro ⟨f, hf⟩
  have hle := hf.encard_neighborSet_le (1 : Fin 4)
  have h3 : (diamondGraph.neighborSet (1 : Fin 4)).encard = 3 := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]
    norm_cast
    rw [Set.ncard_eq_toFinset_card']
    decide
  have h2 : ((cycleGraph n).neighborSet (f 1)).encard ≤ 2 := by
    rcases n with _ | _ | _ | m
    · exact Fin.elim0 (f 1)
    · exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp)
    · exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp)
    · rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), Set.ncard_eq_toFinset_card',
        Set.toFinset_card, card_neighborSet_eq_degree, cycleGraph_degree_three_le]
      decide
  rw [h3] at hle
  exact absurd (hle.trans h2) (by decide)

/-- Every cycle graph `cycleGraph n` (`n ∈ ℕ`) is a `2`-connected cactus. -/
theorem isTwoConnectedCactus_cycleGraph (n : ℕ) : (cycleGraph n).IsTwoConnectedCactus :=
  not_isTopologicalMinor_diamondGraph_iff_isTwoConnectedCactus.mp
    (not_isTopologicalMinor_diamondGraph_cycleGraph n)

/-- Every cycle graph `cycleGraph n` (`n ∈ ℕ`) has unique edge cycles. -/
theorem hasUniqueEdgeCycles_cycleGraph (n : ℕ) : (cycleGraph n).HasUniqueEdgeCycles :=
  (isTwoConnectedCactus_cycleGraph n).hasUniqueEdgeCycles

/-- `cycleGraph 4` excludes `diamondGraph` as a topological minor. -/
theorem not_isTopologicalMinor_diamondGraph_cycleGraph_four :
    ¬ diamondGraph.IsTopologicalMinor (cycleGraph 4) :=
  not_isTopologicalMinor_diamondGraph_cycleGraph 4

/-- `cycleGraph 4` is a `2`-connected cactus. -/
theorem isTwoConnectedCactus_cycleGraph_four : (cycleGraph 4).IsTwoConnectedCactus :=
  isTwoConnectedCactus_cycleGraph 4

/-- `cycleGraph 4` has unique edge cycles. -/
theorem hasUniqueEdgeCycles_cycleGraph_four : (cycleGraph 4).HasUniqueEdgeCycles :=
  hasUniqueEdgeCycles_cycleGraph 4

/-- `twoTriangleCactus` excludes `diamondGraph` as a topological minor. -/
theorem not_isTopologicalMinor_diamondGraph_twoTriangleCactus :
    ¬ diamondGraph.IsTopologicalMinor twoTriangleCactus :=
  (isCactus_iff_not_isTopologicalMinor_diamondGraph isCactus_twoTriangleCactus.1).mp
    isCactus_twoTriangleCactus

/-- `twoTriangleCactus` is a `2`-connected cactus. -/
theorem isTwoConnectedCactus_twoTriangleCactus : twoTriangleCactus.IsTwoConnectedCactus :=
  (isCactus_iff_isTwoConnectedCactus isCactus_twoTriangleCactus.1).mp isCactus_twoTriangleCactus

/-- `twoTriangleCactus` has unique edge cycles. -/
theorem hasUniqueEdgeCycles_twoTriangleCactus : twoTriangleCactus.HasUniqueEdgeCycles :=
  (isCactus_iff_hasUniqueEdgeCycles isCactus_twoTriangleCactus.1).mp isCactus_twoTriangleCactus

end ConcreteWitnesses

end SimpleGraph

