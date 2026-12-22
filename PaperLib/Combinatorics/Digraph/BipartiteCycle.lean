module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Data.Rat.Cast.Order

/-!
# Dulmage–Mendelsohn Bipartite Cycle Correspondence and the Caccetta–Häggkvist Conjecture

This module develops the Dulmage–Mendelsohn bipartite graph construction associated to a directed
graph (`Digraph V`), its canonical perfect matching, the bijection between directed cycles in `D`
and matching-alternating even cycles in `D.bipartiteGraph`, and the canonical Layer 3 open
conjecture statement of the Caccetta–Häggkvist conjecture with unconditional base cases in Lean with
standard axioms
and sharpness witnesses:

1. **Dulmage–Mendelsohn bipartite graph and canonical perfect matching**: `Digraph.bipartiteGraph`,
   `Digraph.matchingEdge`, `Digraph.perfectMatching`, `Digraph.perfectMatchingSubgraph`,
   `Digraph.arcEdges`, bipartiteness, edge decomposition, disjointness for loopless digraphs,
   unique incident matching edge per vertex, and finite edge cardinalities.
2. **Indexed directed cycles and Dulmage–Mendelsohn cycle correspondence**: `Digraph.IndexedCycle`,
   minimal length `2 ≤ t` on loopless digraphs, acyclicity obstruction, isomorphism transport,
   automatic simplicity and directed-cycle extraction from any matching-alternating even circuit
   (`Digraph.isEvenCycle_and_nonempty_indexedCycle_of_matchingAlternating`), and the canonical
   bijection `Digraph.indexedCycleEquivBipartiteMatchingCycle` for `2 ≤ t`.
3. **Caccetta–Häggkvist conjecture (canonical (under standard Lean axioms) open `Prop`)**:
   division-free
   `Digraph.HasMinOutDegreeRatio`, bounded-length cycle predicate
   `Digraph.HasDirectedCycleOfLengthLe`, `Digraph.CaccettaHaggkvistConjectureAt`,
   `Digraph.CaccettaHaggkvistConjecture`, universe-polymorphic finite-carrier equivalence,
   unconditional proofs for `l = 1`, `l = 2`, and `n ≤ l`, and finite sharpness witnesses.

## Main declarations

- `Digraph.bipartiteGraph`, `Digraph.bipartiteGraph_isBipartite`, `Digraph.matchingEdge`,
  `Digraph.perfectMatching`, `Digraph.perfectMatchingSubgraph`, `Digraph.arcEdges`,
  `Digraph.edgeSet_bipartiteGraph`, `Digraph.IsLoopless.disjoint_perfectMatching_arcEdges`,
  `Digraph.existsUnique_mem_perfectMatching_incident`,
  `Digraph.IsLoopless.ncard_edgeSet_bipartiteGraph`
- `Digraph.IndexedCycle`, `Digraph.IsLoopless.two_le_of_indexedCycle`,
  `Digraph.IndexedCycle.not_isAcyclic`, `Digraph.IsBipartiteMatchingCycle`,
  `Digraph.isEvenCycle_and_nonempty_indexedCycle_of_matchingAlternating`,
  `Digraph.indexedCycleEquivBipartiteMatchingCycle`
- `Digraph.HasMinOutDegreeRatio`, `Digraph.hasMinOutDegreeRatio_iff_div_le`,
  `Digraph.HasDirectedCycleOfLengthLe`, `Digraph.CaccettaHaggkvistConjectureAt`,
  `Digraph.CaccettaHaggkvistConjecture`, `Digraph.caccettaHaggkvistConjectureAt_iff_fintype`,
  `Digraph.caccettaHaggkvistConjectureAt_one`, `Digraph.caccettaHaggkvistConjectureAt_two`,
  `Digraph.caccettaHaggkvistConjectureAt_of_le`,
  `Digraph.exists_fin_three_minOutDegreeRatio_three_not_cycle_le_two`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section BipartiteGraph
variable {V : Type*}

/-- The Dulmage–Mendelsohn bipartite simple graph associated to a digraph `D` on `V`:
its vertex set is `V ⊕ V`, with an undirected edge between `Sum.inl u` and `Sum.inr v`
whenever `u = v` or `D.Adj u v`. -/
def bipartiteGraph (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inr v => u = v ∨ D.Adj u v
    | .inr v, .inl u => u = v ∨ D.Adj u v
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Definitional characterization of adjacency in `D.bipartiteGraph`. -/
lemma bipartiteGraph_def (D : Digraph V) (x y : V ⊕ V) :
    D.bipartiteGraph.Adj x y ↔
      match x, y with
      | .inl u, .inr v => u = v ∨ D.Adj u v
      | .inr v, .inl u => u = v ∨ D.Adj u v
      | _, _ => False := .rfl

@[simp, grind =] theorem bipartiteGraph_adj_inl_inr (D : Digraph V) (u v : V) :
    D.bipartiteGraph.Adj (Sum.inl u) (Sum.inr v) ↔ u = v ∨ D.Adj u v := .rfl

@[simp, grind =] theorem bipartiteGraph_adj_inr_inl (D : Digraph V) (v u : V) :
    D.bipartiteGraph.Adj (Sum.inr v) (Sum.inl u) ↔ u = v ∨ D.Adj u v := .rfl

@[simp] theorem not_bipartiteGraph_adj_inl_inl (D : Digraph V) (u v : V) :
    ¬ D.bipartiteGraph.Adj (Sum.inl u) (Sum.inl v) := id

@[simp] theorem not_bipartiteGraph_adj_inr_inr (D : Digraph V) (u v : V) :
    ¬ D.bipartiteGraph.Adj (Sum.inr u) (Sum.inr v) := id

/-- Adjacency in `D.bipartiteGraph` is decidable when equality on `V` and `D.Adj` are decidable. -/
instance instDecidableRelBipartiteGraphAdj (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] :
    DecidableRel D.bipartiteGraph.Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v ∨ D.Adj u v))
  | .inr v, .inl u => inferInstanceAs (Decidable (u = v ∨ D.Adj u v))
  | .inl _, .inl _ | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The Dulmage–Mendelsohn graph `D.bipartiteGraph` is bipartite with respect to the left and right
summands of `V ⊕ V`. -/
theorem bipartiteGraph_isBipartiteWith (D : Digraph V) :
    D.bipartiteGraph.IsBipartiteWith {w | w.isLeft} {w | w.isRight} where
  disjoint := Set.disjoint_left.mpr fun w hwL hwR ↦ by cases w <;> simp at hwL hwR
  mem_of_adj := by rintro (u | u) (v | v) h <;> simp at h ⊢

/-- The Dulmage–Mendelsohn graph `D.bipartiteGraph` is bipartite (`Colorable 2`). -/
theorem bipartiteGraph_isBipartite (D : Digraph V) : D.bipartiteGraph.IsBipartite :=
  D.bipartiteGraph_isBipartiteWith.isBipartite

/-- The canonical matching edge `s(Sum.inl v, Sum.inr v)` associated to a vertex `v : V`. -/
def matchingEdge (v : V) : Sym2 (V ⊕ V) := s(Sum.inl v, Sum.inr v)

/-- Definitional unfolding of `Digraph.matchingEdge`. -/
lemma matchingEdge_def (v : V) : matchingEdge v = s(Sum.inl v, Sum.inr v) := rfl

/-- Distinct vertices yield distinct canonical matching edges. -/
theorem matchingEdge_injective : Injective (matchingEdge (V := V)) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Sum.inl.inj h1
  · exact (Sum.inl_ne_inr h1).elim

@[simp] theorem matchingEdge_inj {u v : V} : matchingEdge u = matchingEdge v ↔ u = v :=
  matchingEdge_injective.eq_iff

@[simp] theorem mem_matchingEdge_inl_iff {u v : V} : Sum.inl u ∈ matchingEdge v ↔ u = v := by
  simp [matchingEdge_def]

@[simp] theorem mem_matchingEdge_inr_iff {u v : V} : Sum.inr u ∈ matchingEdge v ↔ u = v := by
  simp [matchingEdge_def]

/-- The canonical perfect matching of `D.bipartiteGraph`, consisting of all matching edges
`s(Sum.inl v, Sum.inr v)` for `v : V`. -/
def perfectMatching (D : Digraph V) : Set (Sym2 (V ⊕ V)) :=
  {e ∈ D.bipartiteGraph.edgeSet | ∃ v : V, e = matchingEdge v}

/-- Definitional unfolding of `Digraph.perfectMatching`. -/
lemma perfectMatching_def (D : Digraph V) :
    D.perfectMatching = {e ∈ D.bipartiteGraph.edgeSet | ∃ v : V, e = matchingEdge v} := rfl

/-- Every canonical matching edge belongs to `D.bipartiteGraph.edgeSet`. -/
theorem matchingEdge_mem_bipartiteGraph_edgeSet (D : Digraph V) (v : V) :
    matchingEdge v ∈ D.bipartiteGraph.edgeSet :=
  (D.bipartiteGraph.mem_edgeSet).mpr (.inl rfl)

/-- `D.perfectMatching` equals `Set.range matchingEdge`. -/
theorem perfectMatching_eq_range (D : Digraph V) :
    D.perfectMatching = Set.range (matchingEdge (V := V)) := by
  ext e
  refine ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv.symm⟩, ?_⟩
  rintro ⟨v, rfl⟩
  exact ⟨D.matchingEdge_mem_bipartiteGraph_edgeSet v, v, rfl⟩

@[simp, grind =] theorem mem_perfectMatching_iff {D : Digraph V} {e : Sym2 (V ⊕ V)} :
    e ∈ D.perfectMatching ↔ ∃ v : V, e = matchingEdge v := by
  rw [perfectMatching_eq_range]; exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

/-- Every edge in `D.perfectMatching` is an edge of `D.bipartiteGraph`. -/
theorem perfectMatching_subset_bipartiteGraph_edgeSet (D : Digraph V) :
    D.perfectMatching ⊆ D.bipartiteGraph.edgeSet :=
  fun _ he ↦ he.1

/-- The canonical perfect matching of `D.bipartiteGraph` packaged as a `SimpleGraph.Subgraph`. -/
def perfectMatchingSubgraph (D : Digraph V) : D.bipartiteGraph.Subgraph where
  verts := Set.univ
  Adj
    | .inl u, .inr v => u = v
    | .inr v, .inl u => u = v
    | _, _ => False
  adj_sub := by rintro (u | u) (v | v) h <;> first | exact .inl h | exact h.elim
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩

/-- Definitional characterization of adjacency in `D.perfectMatchingSubgraph`. -/
lemma perfectMatchingSubgraph_def (D : Digraph V) (x y : V ⊕ V) :
    D.perfectMatchingSubgraph.Adj x y ↔
      match x, y with
      | .inl u, .inr v => u = v
      | .inr v, .inl u => u = v
      | _, _ => False := .rfl

/-- The subgraph `D.perfectMatchingSubgraph` is a `SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem isPerfectMatching_perfectMatchingSubgraph (D : Digraph V) :
    D.perfectMatchingSubgraph.IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  rintro (v | v)
  · refine ⟨Sum.inr v, rfl, fun w h ↦ ?_⟩
    cases w with | inl _ => exact h.elim | inr _ => exact congrArg Sum.inr (Eq.symm h)
  · refine ⟨Sum.inl v, rfl, fun w h ↦ ?_⟩
    cases w with | inl _ => exact congrArg Sum.inl h | inr _ => exact h.elim

/-- The edge set of `D.perfectMatchingSubgraph` coincides with `D.perfectMatching`. -/
theorem edgeSet_perfectMatchingSubgraph (D : Digraph V) :
    D.perfectMatchingSubgraph.edgeSet = D.perfectMatching := by
  ext e
  induction e with | mk x y =>
    rw [SimpleGraph.Subgraph.mem_edgeSet, mem_perfectMatching_iff]
    cases x <;> cases y <;> simp [perfectMatchingSubgraph_def, matchingEdge_def, eq_comm]

/-- The set of arc-induced edges `{s(Sum.inl u, Sum.inr v) | D.Adj u v}` in `D.bipartiteGraph`. -/
def arcEdges (D : Digraph V) : Set (Sym2 (V ⊕ V)) :=
  {e | ∃ u v, D.Adj u v ∧ e = s(Sum.inl u, Sum.inr v)}

/-- Definitional unfolding of `Digraph.arcEdges`. -/
lemma arcEdges_def (D : Digraph V) :
    D.arcEdges = {e | ∃ u v, D.Adj u v ∧ e = s(Sum.inl u, Sum.inr v)} := rfl

theorem mem_arcEdges_iff {D : Digraph V} {e : Sym2 (V ⊕ V)} :
    e ∈ D.arcEdges ↔ ∃ u v, D.Adj u v ∧ e = s(Sum.inl u, Sum.inr v) := .rfl

@[simp] theorem mem_arcEdges_pair_iff {D : Digraph V} {u v : V} :
    s(Sum.inl u, Sum.inr v) ∈ D.arcEdges ↔ D.Adj u v := by
  refine ⟨?_, fun hadj ↦ ⟨u, v, hadj, rfl⟩⟩
  rintro ⟨u', v', hadj, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [Sum.inl.inj h1, Sum.inr.inj h2]; exact hadj
  · exact (Sum.inl_ne_inr h1).elim

/-- Every arc-induced edge belongs to `D.bipartiteGraph.edgeSet`. -/
theorem arcEdges_subset_bipartiteGraph_edgeSet (D : Digraph V) :
    D.arcEdges ⊆ D.bipartiteGraph.edgeSet := by
  rintro _ ⟨u, v, hadj, rfl⟩; exact (D.bipartiteGraph.mem_edgeSet).mpr (.inr hadj)

/-- The edge set of `D.bipartiteGraph` is the union of `D.perfectMatching` and `D.arcEdges`. -/
theorem edgeSet_bipartiteGraph (D : Digraph V) :
    D.bipartiteGraph.edgeSet = D.perfectMatching ∪ D.arcEdges := by
  ext e
  refine ⟨fun he ↦ ?_, fun he ↦ he.elim
    (fun h ↦ D.perfectMatching_subset_bipartiteGraph_edgeSet h)
    (fun h ↦ D.arcEdges_subset_bipartiteGraph_edgeSet h)⟩
  induction e with | mk x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    cases x <;> cases y
    · exact he.elim
    · exact he.elim
        (fun h ↦ .inl (mem_perfectMatching_iff.mpr ⟨_, by rw [h, matchingEdge_def]⟩))
        (fun h ↦ .inr ⟨_, _, h, rfl⟩)
    · exact he.elim
        (fun h ↦ .inl (mem_perfectMatching_iff.mpr ⟨_, by rw [h, matchingEdge_def, Sym2.eq_swap]⟩))
        (fun h ↦ .inr ⟨_, _, h, Sym2.eq_swap⟩)
    · exact he.elim

/-- In a loopless digraph, the canonical matching edges and the arc edges are disjoint. -/
theorem IsLoopless.disjoint_perfectMatching_arcEdges {D : Digraph V} (hD : D.IsLoopless) :
    Disjoint D.perfectMatching D.arcEdges := by
  refine Set.disjoint_left.mpr fun e hM hA ↦ ?_
  obtain ⟨v, rfl⟩ := mem_perfectMatching_iff.mp hM
  obtain ⟨u, w, hadj, heq⟩ := mem_arcEdges_iff.mp hA
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact hD u (((Sum.inl.inj h1).symm.trans (Sum.inr.inj h2)) ▸ hadj)
  · exact Sum.inl_ne_inr h1

/-- Every vertex of `V ⊕ V` is incident to a unique edge of `D.perfectMatching`. -/
theorem existsUnique_mem_perfectMatching_incident (D : Digraph V) (w : V ⊕ V) :
    ∃! e ∈ D.perfectMatching, w ∈ e := by
  cases w with
  | inl v | inr v =>
    refine ⟨matchingEdge v, ⟨mem_perfectMatching_iff.mpr ⟨v, rfl⟩, by simp⟩, ?_⟩
    rintro e ⟨heM, hve⟩; obtain ⟨u, rfl⟩ := mem_perfectMatching_iff.mp heM
    simp only [mem_matchingEdge_inl_iff, mem_matchingEdge_inr_iff] at hve; subst hve; rfl

/-- The canonical perfect matching of `D.bipartiteGraph` has cardinality `Fintype.card V`. -/
theorem ncard_perfectMatching [Fintype V] (D : Digraph V) :
    D.perfectMatching.ncard = Fintype.card V := by
  rw [perfectMatching_eq_range, Set.ncard_range_of_injective matchingEdge_injective,
    Nat.card_eq_fintype_card]

/-- The arc-edge set `D.arcEdges` has cardinality `D.arcCount`. -/
theorem ncard_arcEdges [Fintype V] (D : Digraph V) :
    D.arcEdges.ncard = D.arcCount := by
  rw [arcCount_eq_ncard]
  have himg : D.arcEdges = (fun p : V × V ↦ s(Sum.inl p.1, Sum.inr p.2)) '' D.arcSet := by
    ext e
    exact ⟨fun ⟨u, v, h, eq⟩ ↦ ⟨(u, v), h, eq.symm⟩,
      fun ⟨⟨u, v⟩, h, eq⟩ ↦ ⟨u, v, h, eq.symm⟩⟩
  have hinj : Injective (fun p : V × V ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact (Sum.inl_ne_inr h1).elim
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- For a finite loopless digraph `D`, `D.bipartiteGraph` has `Fintype.card V + D.arcCount`
undirected edges. -/
theorem IsLoopless.ncard_edgeSet_bipartiteGraph [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.bipartiteGraph.edgeSet.ncard = Fintype.card V + D.arcCount := by
  rw [edgeSet_bipartiteGraph,
    Set.ncard_union_eq hD.disjoint_perfectMatching_arcEdges (Set.toFinite _) (Set.toFinite _),
    ncard_perfectMatching, ncard_arcEdges]

end BipartiteGraph

section IndexedCycles
variable {V : Type*}

private def finSuccMod {t : ℕ} (i : Fin t) : Fin t :=
  ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def finPredMod {t : ℕ} (i : Fin t) : Fin t :=
  ⟨(i.val + (t - 1)) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def finRev {t : ℕ} (i : Fin t) : Fin t := ⟨t - 1 - i.val, by omega⟩

private lemma finSuccMod_finPredMod {t : ℕ} (i : Fin t) : finSuccMod (finPredMod i) = i := by
  ext; change ((i.val + (t - 1)) % t + 1) % t = i.val; have hi := i.isLt
  rw [Nat.mod_add_mod, show i.val + (t - 1) + 1 = i.val + t by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

private lemma finPredMod_finSuccMod {t : ℕ} (i : Fin t) : finPredMod (finSuccMod i) = i := by
  ext; change ((i.val + 1) % t + (t - 1)) % t = i.val; have hi := i.isLt
  rw [Nat.mod_add_mod, show i.val + 1 + (t - 1) = i.val + t by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

private lemma finSuccMod_injective {t : ℕ} : Injective (finSuccMod (t := t)) :=
  LeftInverse.injective finPredMod_finSuccMod

private lemma finSuccMod_ne_self {t : ℕ} (ht : 2 ≤ t) (i : Fin t) : finSuccMod i ≠ i := by
  intro h; have hval : (i.val + 1) % t = i.val := congrArg Fin.val h; have hi := i.isLt
  by_cases hlast : i.val + 1 < t
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · rw [show i.val + 1 = t by omega, Nat.mod_self] at hval; omega

private lemma finRev_involutive {t : ℕ} : Involutive (finRev (t := t)) := by
  intro i; ext; change t - 1 - (t - 1 - i.val) = i.val; have := i.isLt; omega

private lemma finSuccMod_finRev_finSuccMod {t : ℕ} (i : Fin t) :
    finSuccMod (finRev (finSuccMod i)) = finRev i := by
  ext; change (t - 1 - (i.val + 1) % t + 1) % t = t - 1 - i.val; have hi := i.isLt
  by_cases hlast : i.val + 1 < t
  · rw [Nat.mod_eq_of_lt hlast, show t - 1 - (i.val + 1) + 1 = t - 1 - i.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = t by omega, Nat.mod_self, show t - 1 - 0 + 1 = t by omega,
      Nat.mod_self]; omega

/-- A simple directed cycle of length `t` in a digraph `D`, given by an injective cyclic sequence
of `t` vertices `vertex : Fin t → V` with a directed arc from `vertex i` to
`vertex ((i + 1) % t)` for every `i : Fin t`. -/
@[ext]
structure IndexedCycle (D : Digraph V) (t : ℕ) where
  /-- The ordered sequence of `t` vertices around the directed cycle. -/
  vertex : Fin t → V
  /-- All `t` vertices on the directed cycle are pairwise distinct. -/
  injective : Injective vertex
  /-- Each vertex has a directed arc to its cyclic successor. -/
  adj_step : ∀ i : Fin t,
    D.Adj (vertex i) (vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- A loopless digraph has no directed cycle of length `1`. -/
theorem IsLoopless.not_nonempty_indexedCycle_one {D : Digraph V} (hD : D.IsLoopless) :
    ¬ Nonempty (D.IndexedCycle 1) := by
  rintro ⟨C⟩; exact hD (C.vertex 0) (C.adj_step 0)

/-- Every positive-length directed cycle in a loopless digraph has length at least `2`. -/
theorem IsLoopless.two_le_of_indexedCycle {D : Digraph V} (hD : D.IsLoopless) {t : ℕ} (ht : 0 < t)
    (C : D.IndexedCycle t) : 2 ≤ t := by
  by_contra hlt; have h1 : t = 1 := by omega
  subst h1; exact hD.not_nonempty_indexedCycle_one ⟨C⟩

/-- On a positive-length `IndexedCycle`, the base vertex reaches itself in `TransGen D.Adj`. -/
theorem IndexedCycle.transGen_self {D : Digraph V} {t : ℕ} (ht : 0 < t) (C : D.IndexedCycle t) :
    TransGen D.Adj (C.vertex ⟨0, ht⟩) (C.vertex ⟨0, ht⟩) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      TransGen D.Adj (C.vertex ⟨0, ht⟩) (C.vertex ⟨k % t, Nat.mod_lt _ ht⟩) := by
    intro k hk1 hkt
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simpa using TransGen.single (C.adj_step ⟨0, ht⟩)
      · have hlt : m < t := by omega
        have hprev : TransGen D.Adj (C.vertex ⟨0, ht⟩) (C.vertex ⟨m, hlt⟩) := by
          simpa [Nat.mod_eq_of_lt hlt] using ih (by omega) (by omega)
        exact hprev.tail (C.adj_step ⟨m, hlt⟩)
  simpa [Nat.mod_self] using hstep t ht le_rfl

/-- A digraph admitting a positive-length `IndexedCycle` is not acyclic. -/
theorem IndexedCycle.not_isAcyclic {D : Digraph V} {t : ℕ} (ht : 0 < t) (C : D.IndexedCycle t) :
    ¬ D.IsAcyclic :=
  fun h ↦ h (C.vertex ⟨0, ht⟩) (C.transGen_self ht)

/-- Transporting an `IndexedCycle` along a digraph isomorphism `φ : D.Iso E`. -/
def Iso.indexedCycleEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (t : ℕ) :
    D.IndexedCycle t ≃ E.IndexedCycle t where
  toFun C := ⟨φ ∘ C.vertex, φ.injective.comp C.injective, fun i ↦ φ.map_rel_iff.mpr (C.adj_step i)⟩
  invFun C :=
    ⟨φ.symm ∘ C.vertex, φ.symm.injective.comp C.injective,
      fun i ↦ φ.symm.map_rel_iff.mpr (C.adj_step i)⟩
  left_inv C := by ext i; exact φ.symm_apply_apply (C.vertex i)
  right_inv C := by ext i; exact φ.apply_symm_apply (C.vertex i)

@[simp] theorem Iso.indexedCycleEquiv_apply_vertex {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {t : ℕ} (C : D.IndexedCycle t) (i : Fin t) :
    (φ.indexedCycleEquiv t C).vertex i = φ (C.vertex i) := rfl

@[simp] theorem Iso.indexedCycleEquiv_symm_apply_vertex {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {t : ℕ} (C : E.IndexedCycle t) (i : Fin t) :
    ((φ.indexedCycleEquiv t).symm C).vertex i = φ.symm (C.vertex i) := rfl

end IndexedCycles

section DulmageMendelsohnCorrespondence
variable {V : Type*}

/-- Canonical predicate for an even circuit `(x, y)` of length `2 * t` in `D.bipartiteGraph`
starting on the left bipartition class (`Sum.inl`) whose even-indexed edges
`s(y i, x ((i + 1) % t))` lie in `D.perfectMatching`. -/
def IsBipartiteMatchingCycle (D : Digraph V) {t : ℕ}
    (p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V)) : Prop :=
  (∀ i : Fin t, (p.1 i).isLeft) ∧
  (∀ i : Fin t, D.bipartiteGraph.Adj (p.1 i) (p.2 i)) ∧
  (∀ i : Fin t, D.bipartiteGraph.Adj (p.2 i)
    (p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
  (∀ i : Fin t, s(p.2 i,
    p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ D.perfectMatching) ∧
  Injective (Sum.elim (fun i : Fin t ↦ s(p.1 i, p.2 i))
    (fun i : Fin t ↦ s(p.2 i,
      p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)))

/-- Definitional unfolding of `Digraph.IsBipartiteMatchingCycle`. -/
lemma isBipartiteMatchingCycle_def (D : Digraph V) {t : ℕ}
    (p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V)) :
    D.IsBipartiteMatchingCycle p =
      ((∀ i : Fin t, (p.1 i).isLeft) ∧
      (∀ i : Fin t, D.bipartiteGraph.Adj (p.1 i) (p.2 i)) ∧
      (∀ i : Fin t, D.bipartiteGraph.Adj (p.2 i)
        (p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      (∀ i : Fin t, s(p.2 i,
        p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ D.perfectMatching) ∧
      Injective (Sum.elim (fun i : Fin t ↦ s(p.1 i, p.2 i))
        (fun i : Fin t ↦ s(p.2 i,
          p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)))) := rfl

@[grind =] theorem isBipartiteMatchingCycle_iff {D : Digraph V} {t : ℕ}
    {p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V)} :
    D.IsBipartiteMatchingCycle p ↔
      (∀ i : Fin t, (p.1 i).isLeft) ∧
      (∀ i : Fin t, D.bipartiteGraph.Adj (p.1 i) (p.2 i)) ∧
      (∀ i : Fin t, D.bipartiteGraph.Adj (p.2 i)
        (p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      (∀ i : Fin t, s(p.2 i,
        p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ D.perfectMatching) ∧
      Injective (Sum.elim (fun i : Fin t ↦ s(p.1 i, p.2 i))
        (fun i : Fin t ↦ s(p.2 i,
          p.1 ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) := .rfl

private lemma isLeft_ne_of_bipartiteGraph_adj {D : Digraph V} {a b : V ⊕ V}
    (h : D.bipartiteGraph.Adj a b) : a.isLeft = !b.isLeft := by
  cases a <;> cases b <;> simp at h ⊢

private lemma bipartite_even_circuit_sides {D : Digraph V} {t : ℕ} (ht : 0 < t)
    {x y : Fin t → V ⊕ V}
    (hadj₁ : ∀ i : Fin t, D.bipartiteGraph.Adj (x i) (y i))
    (hadj₂ : ∀ i : Fin t, D.bipartiteGraph.Adj (y i) (x (finSuccMod i))) :
    (∀ i : Fin t, (x i).isLeft = (x ⟨0, ht⟩).isLeft) ∧
      (∀ i : Fin t, (y i).isLeft = !(x ⟨0, ht⟩).isLeft) := by
  have hx : ∀ k : ℕ, (hk : k < t) → (x ⟨k, hk⟩).isLeft = (x ⟨0, ht⟩).isLeft := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hlt; have hm : m < t := by omega
      have h1 := isLeft_ne_of_bipartiteGraph_adj (hadj₁ ⟨m, hm⟩)
      have h2 := isLeft_ne_of_bipartiteGraph_adj (hadj₂ ⟨m, hm⟩)
      rw [show finSuccMod ⟨m, hm⟩ = ⟨m + 1, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)] at h2
      rw [← ih hm, h1, h2, Bool.not_not]
  refine ⟨fun i ↦ hx i.val i.isLt, fun i ↦ ?_⟩
  have h1 := isLeft_ne_of_bipartiteGraph_adj (hadj₁ i)
  rw [hx i.val i.isLt] at h1; rw [h1, Bool.not_not]

private lemma even_circuit_matching_even_edges_core {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    {x y : Fin t → V ⊕ V}
    (hadj₁ : ∀ i : Fin t, D.bipartiteGraph.Adj (x i) (y i))
    (hadj₂ : ∀ i : Fin t, D.bipartiteGraph.Adj (y i) (x (finSuccMod i)))
    (hedge : Injective (Sum.elim (fun i : Fin t ↦ s(x i, y i))
      (fun i : Fin t ↦ s(y i, x (finSuccMod i)))))
    (hmatch : ∀ i : Fin t, s(y i, x (finSuccMod i)) ∈ D.perfectMatching) :
    Injective x ∧ Injective y ∧ Disjoint (Set.range x) (Set.range y) ∧
      Nonempty (D.IndexedCycle t) := by
  have ht0 : 0 < t := by omega
  have hsides := bipartite_even_circuit_sides ht0 hadj₁ hadj₂
  have h_even_inj : Injective (fun i : Fin t ↦ s(y i, x (finSuccMod i))) :=
    fun _ _ hij ↦ Sum.inr.inj (hedge hij)
  have hx_inj : Injective x := by
    intro i j hij
    have hi : x i ∈ s(y (finPredMod i), x (finSuccMod (finPredMod i))) := by
      rw [finSuccMod_finPredMod]; exact Sym2.mem_mk_right _ _
    have hj : x j ∈ s(y (finPredMod j), x (finSuccMod (finPredMod j))) := by
      rw [finSuccMod_finPredMod]; exact Sym2.mem_mk_right _ _
    obtain ⟨_, _, huniq⟩ := D.existsUnique_mem_perfectMatching_incident (x i)
    have hpred := h_even_inj ((huniq _ ⟨hmatch _, hi⟩).trans (huniq _ ⟨hmatch _, hij ▸ hj⟩).symm)
    simpa [finSuccMod_finPredMod] using congrArg finSuccMod hpred
  have hy_inj : Injective y := by
    intro i j hij
    obtain ⟨_, _, huniq⟩ := D.existsUnique_mem_perfectMatching_incident (y i)
    exact h_even_inj ((huniq _ ⟨hmatch i, Sym2.mem_mk_left _ _⟩).trans
      (huniq _ ⟨hmatch j, hij ▸ Sym2.mem_mk_left _ _⟩).symm)
  have hdisj : Disjoint (Set.range x) (Set.range y) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have h2 := hsides.2 j; rw [hj, hsides.1 i] at h2
    cases h : (x ⟨0, ht0⟩).isLeft <;> simp [h] at h2
  refine ⟨hx_inj, hy_inj, hdisj, ?_⟩
  cases hx0 : x ⟨0, ht0⟩ with
  | inl u₀ =>
    have hxL : ∀ i : Fin t, (x i).isLeft = true := fun i ↦ by rw [hsides.1 i, hx0]; rfl
    let z : Fin t → V := fun i ↦ (x i).getLeft (hxL i)
    have hxz : ∀ i : Fin t, x i = Sum.inl (z i) := fun i ↦ (Sum.inl_getLeft _ _).symm
    have hyz : ∀ i : Fin t, y i = Sum.inr (z (finSuccMod i)) := fun i ↦ by
      obtain ⟨v, hv⟩ := mem_perfectMatching_iff.mp (hmatch i)
      rw [hxz (finSuccMod i), matchingEdge_def] at hv
      rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact (Sum.inl_ne_inr h2).elim
      · rw [Sum.inl.inj h2]; exact h1
    have hz_inj : Injective z := fun i j hij ↦ hx_inj (by rw [hxz i, hxz j, hij])
    refine ⟨⟨z, hz_inj, fun i ↦ ?_⟩⟩
    have hadj := hadj₁ i; rw [hxz i, hyz i, bipartiteGraph_adj_inl_inr] at hadj
    exact hadj.resolve_left fun heq ↦ (finSuccMod_ne_self ht i).symm (hz_inj heq)
  | inr u₀ =>
    have hxR : ∀ i : Fin t, (x i).isRight = true := fun i ↦ by
      have h := hsides.1 i; rw [hx0] at h; cases hxi : x i <;> simp_all
    let w : Fin t → V := fun i ↦ (x i).getRight (hxR i)
    have hxw : ∀ i : Fin t, x i = Sum.inr (w i) := fun i ↦ (Sum.inr_getRight _ _).symm
    have hyw : ∀ i : Fin t, y i = Sum.inl (w (finSuccMod i)) := fun i ↦ by
      obtain ⟨v, hv⟩ := mem_perfectMatching_iff.mp (hmatch i)
      rw [hxw (finSuccMod i), matchingEdge_def] at hv
      rcases Sym2.eq_iff.mp hv with ⟨h1, h2⟩ | ⟨_, h2⟩
      · rw [Sum.inr.inj h2]; exact h1
      · exact (Sum.inr_ne_inl h2).elim
    have hw_inj : Injective w := fun i j hij ↦ hx_inj (by rw [hxw i, hxw j, hij])
    have hback : ∀ i : Fin t, D.Adj (w (finSuccMod i)) (w i) := fun i ↦ by
      have hadj := hadj₁ i; rw [hxw i, hyw i, bipartiteGraph_adj_inr_inl] at hadj
      exact hadj.resolve_left fun heq ↦ finSuccMod_ne_self ht i (hw_inj heq)
    refine ⟨⟨w ∘ finRev, hw_inj.comp finRev_involutive.injective, fun i ↦ ?_⟩⟩
    change D.Adj (w (finRev i)) (w (finRev (finSuccMod i)))
    rw [← finSuccMod_finRev_finSuccMod i]; exact hback (finRev (finSuccMod i))

/-- **Dulmage–Mendelsohn converse (automatic simplicity and directed-cycle extraction)**:
for any `2 ≤ t`, any even circuit `(x, y)` of length `2 * t` in `D.bipartiteGraph` in which one
of the two collections of alternating edges is contained in `D.perfectMatching` is automatically
a vertex-simple even cycle (`Injective x ∧ Injective y ∧ Disjoint (range x) (range y)`) and
induces a directed `t`-cycle in `D`. -/
theorem isEvenCycle_and_nonempty_indexedCycle_of_matchingAlternating
    {D : Digraph V} {t : ℕ} (ht : 2 ≤ t) {x y : Fin t → V ⊕ V}
    (hadj₁ : ∀ i : Fin t, D.bipartiteGraph.Adj (x i) (y i))
    (hadj₂ : ∀ i : Fin t, D.bipartiteGraph.Adj (y i)
      (x ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
    (hedge : Injective (Sum.elim (fun i : Fin t ↦ s(x i, y i))
      (fun i : Fin t ↦ s(y i,
        x ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))))
    (hmatch : (∀ i : Fin t, s(x i, y i) ∈ D.perfectMatching) ∨
      (∀ i : Fin t, s(y i,
        x ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ D.perfectMatching)) :
    Injective x ∧ Injective y ∧ Disjoint (Set.range x) (Set.range y) ∧
      Nonempty (D.IndexedCycle t) := by
  rcases hmatch with hodd | heven
  · have hedge' : Injective (Sum.elim (fun i : Fin t ↦ s(y i, x (finSuccMod i)))
        (fun i : Fin t ↦ s(x (finSuccMod i), y (finSuccMod i)))) := by
      rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (Sum.inr.inj (hedge hij))
      · exact (Sum.inr_ne_inl (hedge hij)).elim
      · exact (Sum.inl_ne_inr (hedge hij)).elim
      · exact congrArg Sum.inr (finSuccMod_injective (Sum.inl.inj (hedge hij)))
    have hcore := even_circuit_matching_even_edges_core ht hadj₂ (fun i ↦ hadj₁ (finSuccMod i))
      hedge' (fun i ↦ hodd (finSuccMod i))
    refine ⟨fun i j hij ↦ ?_, hcore.1, ?_, hcore.2.2.2⟩
    · have hpred : finPredMod i = finPredMod j := by
        apply hcore.2.1; change x (finSuccMod (finPredMod i)) = x (finSuccMod (finPredMod j))
        rw [finSuccMod_finPredMod, finSuccMod_finPredMod]; exact hij
      simpa [finSuccMod_finPredMod] using congrArg finSuccMod hpred
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      refine Set.disjoint_left.mp hcore.2.2.1 ⟨j, hj⟩ ⟨finPredMod i, ?_⟩
      change x (finSuccMod (finPredMod i)) = x i; rw [finSuccMod_finPredMod]
  · exact even_circuit_matching_even_edges_core ht hadj₁ hadj₂ hedge heven

/-- Every `D.IsBipartiteMatchingCycle` of length `2 * t` (`2 ≤ t`) is vertex-simple. -/
theorem IsBipartiteMatchingCycle.isEvenCycle {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    {p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V)} (hp : D.IsBipartiteMatchingCycle p) :
    Injective p.1 ∧ Injective p.2 ∧ Disjoint (Set.range p.1) (Set.range p.2) := by
  have h := isEvenCycle_and_nonempty_indexedCycle_of_matchingAlternating ht hp.2.1 hp.2.2.1
    hp.2.2.2.2 (.inr hp.2.2.2.1)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Dulmage–Mendelsohn forward direction**: every directed `t`-cycle (`2 ≤ t`) produces a
canonical left-anchored `M_D`-alternating even cycle in `D.bipartiteGraph` whose odd edges lie in
`D.arcEdges` and whose even edges lie in `D.perfectMatching`. -/
theorem IndexedCycle.toBipartiteMatchingCycle {D : Digraph V} {t : ℕ} (ht : 2 ≤ t)
    (C : D.IndexedCycle t) :
    let x : Fin t → V ⊕ V := fun i ↦ Sum.inl (C.vertex i)
    let y : Fin t → V ⊕ V := fun i ↦
      Sum.inr (C.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    D.IsBipartiteMatchingCycle (x, y) ∧
      (∀ i : Fin t, s(x i, y i) ∈ D.arcEdges) ∧
      (∀ i : Fin t, s(y i,
        x ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ D.perfectMatching) ∧
      Injective x ∧ Injective y ∧ Disjoint (Set.range x) (Set.range y) := by
  dsimp only
  have hmatch : ∀ i : Fin t, s(Sum.inr (C.vertex (finSuccMod i)),
      Sum.inl (C.vertex (finSuccMod i))) ∈ D.perfectMatching := fun i ↦
    mem_perfectMatching_iff.mpr ⟨C.vertex (finSuccMod i), Sym2.eq_swap⟩
  have hedge : Injective (Sum.elim
      (fun i : Fin t ↦ s(Sum.inl (C.vertex i), Sum.inr (C.vertex (finSuccMod i))))
      (fun i : Fin t ↦ s(Sum.inr (C.vertex (finSuccMod i)),
        Sum.inl (C.vertex (finSuccMod i))))) := by
    rintro (i | i) (j | j) hij
    · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inl (C.injective (Sum.inl.inj h1))
      · exact (Sum.inl_ne_inr h1).elim
    · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (Sum.inl_ne_inr h1).elim
      · exact ((finSuccMod_ne_self ht i).symm
          (C.injective ((Sum.inl.inj h1).trans (Sum.inr.inj h2).symm))).elim
    · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (Sum.inr_ne_inl h1).elim
      · exact ((finSuccMod_ne_self ht j).symm
          (C.injective ((Sum.inl.inj h2).symm.trans (Sum.inr.inj h1)))).elim
    · rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inr (finSuccMod_injective (C.injective (Sum.inr.inj h1)))
      · exact (Sum.inr_ne_inl h1).elim
  refine ⟨⟨fun _ ↦ rfl, fun i ↦ .inr (C.adj_step i), fun _ ↦ .inl rfl, hmatch, hedge⟩,
    fun i ↦ mem_arcEdges_pair_iff.mpr (C.adj_step i), hmatch,
    Sum.inl_injective.comp C.injective,
    Sum.inr_injective.comp (C.injective.comp finSuccMod_injective),
    Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inr_ne_inl (hj.trans hi.symm)⟩

private lemma bipartiteMatchingCycle_snd_eq {D : Digraph V} {t : ℕ}
    {p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V)} (hp : D.IsBipartiteMatchingCycle p) (i : Fin t) :
    p.2 i = Sum.inr ((p.1 (finSuccMod i)).getLeft (hp.1 (finSuccMod i))) := by
  have hxs : p.1 (finSuccMod i) =
      Sum.inl ((p.1 (finSuccMod i)).getLeft (hp.1 (finSuccMod i))) := (Sum.inl_getLeft _ _).symm
  obtain ⟨v, hv⟩ := mem_perfectMatching_iff.mp (hp.2.2.2.1 i)
  change s(p.2 i, p.1 (finSuccMod i)) = matchingEdge v at hv
  rw [hxs, matchingEdge_def] at hv
  rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact (Sum.inl_ne_inr h2).elim
  · rw [Sum.inl.inj h2]; exact h1

/-- **Dulmage–Mendelsohn cycle bijection**: for every `2 ≤ t`, directed `t`-cycles in `D` are in
canonical bijection with left-anchored `M_D`-alternating even cycles of length `2 * t` in
`D.bipartiteGraph`. -/
def indexedCycleEquivBipartiteMatchingCycle (D : Digraph V) {t : ℕ} (ht : 2 ≤ t) :
    D.IndexedCycle t ≃ {p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V) // D.IsBipartiteMatchingCycle p} where
  toFun C :=
    ⟨(fun i ↦ Sum.inl (C.vertex i),
      fun i ↦ Sum.inr (C.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)),
      (C.toBipartiteMatchingCycle ht).1⟩
  invFun p :=
    { vertex := fun i ↦ (p.val.1 i).getLeft (p.property.1 i)
      injective := fun i j hij ↦ (p.property.isEvenCycle ht).1 <| by
        rw [← Sum.inl_getLeft (p.val.1 i) (p.property.1 i), ← Sum.inl_getLeft (p.val.1 j)
            (p.property.1 j)]
        exact congrArg Sum.inl hij
      adj_step := fun i ↦ by
        have hxi := (Sum.inl_getLeft (p.val.1 i) (p.property.1 i)).symm
        have hxs := (Sum.inl_getLeft (p.val.1 (finSuccMod i)) (p.property.1 (finSuccMod i))).symm
        have hadj := p.property.2.1 i
        rw [hxi, bipartiteMatchingCycle_snd_eq p.property i, bipartiteGraph_adj_inl_inr] at hadj
        exact hadj.resolve_left fun heq ↦
          finSuccMod_ne_self ht i ((p.property.isEvenCycle ht).1 (by rw [hxi, hxs, heq])) }
  left_inv C := by ext i; rfl
  right_inv p := by
    refine Subtype.ext (Prod.ext (funext fun i ↦ Sum.inl_getLeft (p.val.1 i) (p.property.1 i))
      (funext fun i ↦ (bipartiteMatchingCycle_snd_eq p.property i).symm))

@[simp] theorem indexedCycleEquivBipartiteMatchingCycle_apply_fst (D : Digraph V) {t : ℕ}
    (ht : 2 ≤ t) (C : D.IndexedCycle t) (i : Fin t) :
    (D.indexedCycleEquivBipartiteMatchingCycle ht C).val.1 i = Sum.inl (C.vertex i) := rfl

@[simp] theorem indexedCycleEquivBipartiteMatchingCycle_apply_snd (D : Digraph V) {t : ℕ}
    (ht : 2 ≤ t) (C : D.IndexedCycle t) (i : Fin t) :
    (D.indexedCycleEquivBipartiteMatchingCycle ht C).val.2 i =
      Sum.inr (C.vertex ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := rfl

@[simp] theorem indexedCycleEquivBipartiteMatchingCycle_symm_apply_vertex (D : Digraph V) {t : ℕ}
    (ht : 2 ≤ t) (p : {p : (Fin t → V ⊕ V) × (Fin t → V ⊕ V) // D.IsBipartiteMatchingCycle p})
    (i : Fin t) :
    ((D.indexedCycleEquivBipartiteMatchingCycle ht).symm p).vertex i =
      (p.val.1 i).getLeft (p.property.1 i) := rfl

end DulmageMendelsohnCorrespondence

section CaccettaHaggkvist
variable {V : Type*}

/-- A finite digraph `D` satisfies the minimum outdegree ratio condition for `l : ℕ` if
`Fintype.card V ≤ l * D.outDegree v` for every vertex `v : V`. For `1 ≤ l`, this is equivalent
to `Fintype.card V / l ≤ D.outDegree v` over `ℚ`, avoiding division by zero at `l = 0`. -/
def HasMinOutDegreeRatio [Fintype V] (D : Digraph V) (l : ℕ) : Prop :=
  ∀ v : V, Fintype.card V ≤ l * D.outDegree v

/-- Definitional unfolding of `Digraph.HasMinOutDegreeRatio`. -/
lemma hasMinOutDegreeRatio_def [Fintype V] (D : Digraph V) (l : ℕ) :
    D.HasMinOutDegreeRatio l = ∀ v : V, Fintype.card V ≤ l * D.outDegree v := rfl

@[grind =] theorem hasMinOutDegreeRatio_iff [Fintype V] {D : Digraph V} {l : ℕ} :
    D.HasMinOutDegreeRatio l ↔ ∀ v : V, Fintype.card V ≤ l * D.outDegree v := .rfl

/-- For `1 ≤ l`, `D.HasMinOutDegreeRatio l` is equivalent to the rational outdegree lower bound
`(Fintype.card V : ℚ) / (l : ℚ) ≤ (D.outDegree v : ℚ)` at every vertex `v`. -/
theorem hasMinOutDegreeRatio_iff_div_le [Fintype V] {D : Digraph V} {l : ℕ} (hl : 1 ≤ l) :
    D.HasMinOutDegreeRatio l ↔
      ∀ v : V, (Fintype.card V : ℚ) / (l : ℚ) ≤ (D.outDegree v : ℚ) := by
  have hlpos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine forall_congr' fun v ↦ ?_
  rw [div_le_iff₀ hlpos, mul_comm (D.outDegree v : ℚ) (l : ℚ)]
  exact_mod_cast Iff.rfl

/-- `HasMinOutDegreeRatio` is monotone in the parameter `l`. -/
theorem HasMinOutDegreeRatio.mono_right [Fintype V] {D : Digraph V} {l₁ l₂ : ℕ}
    (hle : l₁ ≤ l₂) (h : D.HasMinOutDegreeRatio l₁) : D.HasMinOutDegreeRatio l₂ :=
  fun v ↦ (h v).trans (Nat.mul_le_mul_right _ hle)

/-- Digraph isomorphisms preserve and reflect `HasMinOutDegreeRatio`. -/
theorem Iso.hasMinOutDegreeRatio_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {l : ℕ} :
    D.HasMinOutDegreeRatio l ↔ E.HasMinOutDegreeRatio l := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  refine ⟨fun h w ↦ ?_, fun h v ↦ by rw [hcard, ← φ.outDegree_eq v]; exact h (φ v)⟩
  obtain ⟨v, rfl⟩ := φ.surjective w; rw [← hcard, φ.outDegree_eq]; exact h v

/-- A digraph `D` contains a directed cycle of length at most `l` if there exists `1 ≤ t ≤ l`
admitting an `IndexedCycle` of length `t`. -/
def HasDirectedCycleOfLengthLe (D : Digraph V) (l : ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ l ∧ Nonempty (D.IndexedCycle t)

/-- Definitional unfolding of `Digraph.HasDirectedCycleOfLengthLe`. -/
lemma hasDirectedCycleOfLengthLe_def (D : Digraph V) (l : ℕ) :
    D.HasDirectedCycleOfLengthLe l = ∃ t : ℕ, 1 ≤ t ∧ t ≤ l ∧ Nonempty (D.IndexedCycle t) := rfl

@[grind =] theorem hasDirectedCycleOfLengthLe_iff {D : Digraph V} {l : ℕ} :
    D.HasDirectedCycleOfLengthLe l ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ l ∧ Nonempty (D.IndexedCycle t) := .rfl

/-- `HasDirectedCycleOfLengthLe` is monotone in the length bound `l`. -/
theorem HasDirectedCycleOfLengthLe.mono_right {D : Digraph V} {l₁ l₂ : ℕ}
    (hle : l₁ ≤ l₂) (h : D.HasDirectedCycleOfLengthLe l₁) : D.HasDirectedCycleOfLengthLe l₂ := by
  rcases h with ⟨t, h1, htl, hC⟩; exact ⟨t, h1, htl.trans hle, hC⟩

/-- Digraph isomorphisms preserve and reflect `HasDirectedCycleOfLengthLe`. -/
theorem Iso.hasDirectedCycleOfLengthLe_iff {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {l : ℕ} :
    D.HasDirectedCycleOfLengthLe l ↔ E.HasDirectedCycleOfLengthLe l := by
  constructor <;> rintro ⟨t, h1, htl, ⟨C⟩⟩
  · exact ⟨t, h1, htl, ⟨φ.indexedCycleEquiv t C⟩⟩
  · exact ⟨t, h1, htl, ⟨(φ.indexedCycleEquiv t).symm C⟩⟩

/-- Any digraph with a directed cycle of length at most `l` is not acyclic. -/
theorem HasDirectedCycleOfLengthLe.not_isAcyclic {D : Digraph V} {l : ℕ}
    (h : D.HasDirectedCycleOfLengthLe l) : ¬ D.IsAcyclic := by
  rcases h with ⟨t, h1, -, ⟨C⟩⟩; exact C.not_isAcyclic h1

/-- The empty digraph `⊥` contains no directed cycle of any length `l`. -/
theorem not_hasDirectedCycleOfLengthLe_bot (l : ℕ) :
    ¬ (⊥ : Digraph V).HasDirectedCycleOfLengthLe l :=
  fun h ↦ h.not_isAcyclic isAcyclic_bot

/-- The **Caccetta–Häggkvist conjecture** at parameters `(n, l)`: for `1 ≤ n` and `1 ≤ l`, every
loopless digraph `D` on `Fin n` with `n ≤ l * D.outDegree v` for all `v` contains a directed cycle
of length at most `l`. -/
def CaccettaHaggkvistConjectureAt (n l : ℕ) : Prop :=
  1 ≤ n → 1 ≤ l → ∀ (D : Digraph (Fin n)),
    D.IsLoopless → D.HasMinOutDegreeRatio l → D.HasDirectedCycleOfLengthLe l

/-- Definitional unfolding of `Digraph.CaccettaHaggkvistConjectureAt`. -/
lemma caccettaHaggkvistConjectureAt_def (n l : ℕ) :
    CaccettaHaggkvistConjectureAt n l =
      (1 ≤ n → 1 ≤ l → ∀ (D : Digraph (Fin n)),
        D.IsLoopless → D.HasMinOutDegreeRatio l → D.HasDirectedCycleOfLengthLe l) := rfl

theorem caccettaHaggkvistConjectureAt_iff {n l : ℕ} :
    CaccettaHaggkvistConjectureAt n l ↔
      (1 ≤ n → 1 ≤ l → ∀ (D : Digraph (Fin n)),
        D.IsLoopless → D.HasMinOutDegreeRatio l → D.HasDirectedCycleOfLengthLe l) := .rfl

/-- The **Caccetta–Häggkvist conjecture** (1978): for all `1 ≤ n` and `1 ≤ l`, every loopless
digraph on `n` vertices with minimum outdegree at least `n / l` contains a directed cycle of
length at most `l`. -/
def CaccettaHaggkvistConjecture : Prop := ∀ n l : ℕ, CaccettaHaggkvistConjectureAt n l

/-- Definitional unfolding of `Digraph.CaccettaHaggkvistConjecture`. -/
lemma caccettaHaggkvistConjecture_def :
    CaccettaHaggkvistConjecture = ∀ n l : ℕ, CaccettaHaggkvistConjectureAt n l := rfl

theorem caccettaHaggkvistConjecture_iff :
    CaccettaHaggkvistConjecture ↔ ∀ n l : ℕ, CaccettaHaggkvistConjectureAt n l := .rfl

/-- `CaccettaHaggkvistConjectureAt n l` is equivalent to the same statement quantified over
arbitrary finite vertex types `V` of cardinality `n` in any universe. -/
theorem caccettaHaggkvistConjectureAt_iff_fintype.{u} {n l : ℕ} :
    CaccettaHaggkvistConjectureAt n l ↔
      (1 ≤ n → 1 ≤ l → ∀ (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ (D : Digraph V), D.IsLoopless → D.HasMinOutDegreeRatio l →
          D.HasDirectedCycleOfLengthLe l) := by
  constructor
  · intro h hn hl V _ hcard D hloop hdeg
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let E : Digraph (Fin n) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
    let φ : D.Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
    exact φ.hasDirectedCycleOfLengthLe_iff.mpr
      (h hn hl E (φ.isLoopless_iff.mp hloop) (φ.hasMinOutDegreeRatio_iff.mp hdeg))
  · intro h hn hl D hloop hdeg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
    let φ : E.Iso D := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    exact φ.hasDirectedCycleOfLengthLe_iff.mp
      (h hn hl (ULift.{u} (Fin n)) (by simp) E (φ.isLoopless_iff.mpr hloop)
        (φ.hasMinOutDegreeRatio_iff.mpr hdeg))

private lemma outDegree_le_card_sub_one_of_isLoopless [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) : D.outDegree v ≤ Fintype.card V - 1 := by
  classical
  rw [outDegree_eq_card_filter]
  calc
    #(Finset.univ.filter (fun w ↦ D.Adj v w)) ≤ #(Finset.univ.erase v) := card_le_card fun w hw ↦
      mem_erase.mpr ⟨(hD.ne_of_adj (mem_filter.mp hw).2).symm, mem_univ w⟩
    _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ]

/-- **Unconditional base case `l = 1`** of the Caccetta–Häggkvist conjecture: no loopless digraph
on `n ≥ 1` vertices can have every outdegree at least `n`. -/
theorem caccettaHaggkvistConjectureAt_one (n : ℕ) : CaccettaHaggkvistConjectureAt n 1 := by
  intro hn _ D hD hdeg
  have hle := outDegree_le_card_sub_one_of_isLoopless hD ⟨0, hn⟩
  have hge := hdeg ⟨0, hn⟩
  simp only [Fintype.card_fin, one_mul] at hle hge; omega

/-- **Unconditional base case `l = 2`** of the Caccetta–Häggkvist conjecture: every loopless
digraph on `n ≥ 1` vertices with `n ≤ 2 * D.outDegree v` for all `v` contains a directed 2-cycle,
proved via directed handshaking and the orientation degree bound. -/
theorem caccettaHaggkvistConjectureAt_two (n : ℕ) : CaccettaHaggkvistConjectureAt n 2 := by
  classical
  intro hn _ D hD hdeg
  by_contra hno
  have hor : D.IsOriented := fun u v huv hvu ↦ by
    have hne : u ≠ v := hD.ne_of_adj huv
    refine hno ⟨2, by omega, le_rfl, ⟨⟨fun i ↦ if i.val = 0 then u else v, ?_, ?_⟩⟩⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> simpa using ‹_›
  have horG : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hor, rfl⟩
  have hupper : 2 * D.arcCount ≤ n * (n - 1) := by
    calc
      2 * D.arcCount = ∑ v : Fin n, D.outDegree v + ∑ v : Fin n, D.inDegree v := by
        rw [two_mul, sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount]
      _ = ∑ v : Fin n, D.toSimpleGraphInclusive.degree v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ horG.outDegree_add_inDegree v
      _ ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum fun v _ ↦ by
        have h := D.toSimpleGraphInclusive.degree_lt_card_verts v; rw [Fintype.card_fin] at h; omega
      _ = n * (n - 1) := by simp
  have hlower : n * n ≤ 2 * D.arcCount := by
    calc
      n * n = ∑ _v : Fin n, n := by simp
      _ ≤ ∑ v : Fin n, 2 * D.outDegree v :=
        Finset.sum_le_sum fun v _ ↦ by simpa [Fintype.card_fin] using hdeg v
      _ = 2 * D.arcCount := by rw [← Finset.mul_sum, sum_outDegree_eq_arcCount]
  have hlt : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) hn
  omega

/-- **Unconditional base case `n ≤ l`** of the Caccetta–Häggkvist conjecture: positive outdegrees
on a finite vertex set of size `n` force a directed cycle of length at most `n ≤ l` by pigeonhole
iteration. -/
theorem caccettaHaggkvistConjectureAt_of_le {n l : ℕ} (hnl : n ≤ l) :
    CaccettaHaggkvistConjectureAt n l := by
  classical
  intro hn _ D _ hdeg
  have hout : ∀ v : Fin n, ∃ w : Fin n, D.Adj v w := fun v ↦ by
    rw [← outDegree_pos_iff]
    have hv := hdeg v; rw [Fintype.card_fin] at hv
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hv; omega
  choose f hf using hout
  let v₀ : Fin n := ⟨0, hn⟩
  have hrep : ∃ b : ℕ, b ≤ n ∧ ∃ a < b, f^[a] v₀ = f^[b] v₀ := by
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ f^[k.val] v₀) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact ⟨j.val, Nat.lt_succ_iff.mp j.isLt, i.val, hlt, heq⟩
    · exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, j.val, hlt, heq.symm⟩
  have hex : ∃ b : ℕ, ∃ a < b, f^[a] v₀ = f^[b] v₀ := by rcases hrep with ⟨b, -, ha⟩; exact ⟨b, ha⟩
  let b := Nat.find hex
  have hb_le : b ≤ n := by rcases hrep with ⟨b₀, hb₀, ha₀⟩; exact (Nat.find_min' hex ha₀).trans hb₀
  obtain ⟨a, hab, hfab⟩ := Nat.find_spec hex
  let t := b - a
  refine ⟨t, by omega, by omega, ⟨⟨fun i ↦ f^[a + i.val] v₀, ?_, fun i ↦ ?_⟩⟩⟩
  · intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Nat.find_min hex (show a + j.val < b by omega) ⟨a + i.val, by omega, hij⟩
    · exact Nat.find_min hex (show a + i.val < b by omega) ⟨a + j.val, by omega, hij.symm⟩
  · have hstep : f (f^[a + i.val] v₀) = f^[a + (i.val + 1) % t] v₀ := by
      rw [← Function.iterate_succ_apply' f (a + i.val) v₀, Nat.succ_eq_add_one]
      by_cases hlast : i.val + 1 < t
      · rw [Nat.mod_eq_of_lt hlast, Nat.add_assoc]
      · rw [show i.val + 1 = t by omega, Nat.mod_self, add_zero, show a + i.val + 1 = b by omega,
          hfab]
    rw [← hstep]; exact hf (f^[a + i.val] v₀)

/-- **Sharpness and non-vacuity witness**: on `Fin 3`, the directed 3-cycle `0 → 1 → 2 → 0` is
loopless, satisfies `HasMinOutDegreeRatio 3` and `HasDirectedCycleOfLengthLe 3`, and fails
`HasDirectedCycleOfLengthLe 2` (and also carries a canonical `IsBipartiteMatchingCycle` of length
`3`), while `⊥` on `Fin 2` fails `HasMinOutDegreeRatio 2` and `HasDirectedCycleOfLengthLe 2`. -/
theorem exists_fin_three_minOutDegreeRatio_three_not_cycle_le_two :
    (∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.HasMinOutDegreeRatio 3 ∧
      D.HasDirectedCycleOfLengthLe 3 ∧ ¬ D.HasDirectedCycleOfLengthLe 2 ∧
      ∃ p : (Fin 3 → Fin 3 ⊕ Fin 3) × (Fin 3 → Fin 3 ⊕ Fin 3), D.IsBipartiteMatchingCycle p) ∧
    (¬ (⊥ : Digraph (Fin 2)).HasMinOutDegreeRatio 2 ∧
      ¬ (⊥ : Digraph (Fin 2)).HasDirectedCycleOfLengthLe 2) := by
  let D₃ : Digraph (Fin 3) := ⟨fun u v ↦ (u.val + 1) % 3 = v.val⟩
  have hloop : D₃.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D₃] at hv
  have hdeg : D₃.HasMinOutDegreeRatio 3 := fun v ↦ by
    have h1 : D₃.outDegree v = 1 := by rw [outDegree_eq_card_filter]; fin_cases v <;> decide
    rw [h1, Fintype.card_fin]
  let C₃ : D₃.IndexedCycle 3 := ⟨id, injective_id, fun _ ↦ rfl⟩
  have hnot2 : ¬ D₃.HasDirectedCycleOfLengthLe 2 := by
    rintro ⟨t, ht1, ht2, ⟨C⟩⟩
    have ht : t = 2 := by have := hloop.two_le_of_indexedCycle ht1 C; omega
    subst ht
    have h0 : ((C.vertex 0).val + 1) % 3 = (C.vertex 1).val := C.adj_step 0
    have h1 : ((C.vertex 1).val + 1) % 3 = (C.vertex 0).val := C.adj_step 1
    omega
  refine ⟨⟨D₃, hloop, hdeg, ⟨3, by omega, le_rfl, ⟨C₃⟩⟩, hnot2,
    ⟨_, (C₃.toBipartiteMatchingCycle (by omega)).1⟩⟩,
    fun hbot ↦ by have h0 := hbot 0; simp at h0, not_hasDirectedCycleOfLengthLe_bot 2⟩

end CaccettaHaggkvist

end Digraph
