module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Foundational Invariants, Associated Graphs, and Uniform Carrier Equivalence for Hypergraphs

This module develops foundational invariants, subhypergraph constructions, associated simple graphs,
proper vertex colorings, degree-rank handshaking identities, bipartite Levi girth criteria, and the
spanning uniform carrier equivalence for set-based undirected hypergraphs (`Hypergraph V`).

## Main declarations

- `Hypergraph.order`, `Hypergraph.size`, `Hypergraph.HasNonemptyEdges`, `Hypergraph.IsUniform`,
  `Hypergraph.maxRank`: vertex/hyperedge `ncard` invariants, nonemptiness of hyperedges,
  `r`-uniformity, and maximum hyperedge rank.
- `Hypergraph.neighborSet`, `Hypergraph.incEdges`, `Hypergraph.degree`, `Hypergraph.maxDegree`,
  `Hypergraph.minDegree`: open vertex neighborhoods, incident hyperedge sets, and vertex degree
  extrema.
- `Hypergraph.IsSubhypergraph`, `Hypergraph.spanningSub`, `Hypergraph.induce`, `Hypergraph.trace`:
  subhypergraph relation, spanning subhypergraphs, vertex-induced subhypergraphs, and nonempty
  trace restrictions.
- `Hypergraph.primalGraph`, `Hypergraph.lineGraph`, `Hypergraph.leviGraph`,
  `Hypergraph.leviGraphColoring`, `Hypergraph.IsProperColoring`: Gaifman primal `2`-section,
  hyperedge intersection line graph, bipartite Levi incidence graph on `V(H) ⊕ E(H)`, canonical
  `Bool`-bicoloring, and non-monochromatic proper vertex colorings.
- `Hypergraph.sum_degree_eq_sum_ncard`, `Hypergraph.finsum_degree_eq_finsum_ncard`,
  `Hypergraph.IsUniform.sum_degree_eq_mul_size`, `Hypergraph.isBipartite_leviGraph`,
  `Hypergraph.four_le_egirth_leviGraph`, `Hypergraph.six_le_egirth_leviGraph_iff_isLinear`:
  finite degree-rank handshaking and the girth-six characterization of linear hypergraphs.
- `TauCeti.UniformHypergraph.equivSpanningUniform`,
  `TauCeti.UniformHypergraph.isUniform_toHypergraph`,
  `TauCeti.UniformHypergraph.toHypergraph_size`,
  `TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter`: equivalence between
  `TauCeti.UniformHypergraph r V` on a finite type `V` and spanning `r`-uniform `Hypergraph V`
  together with size and degree preservation.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section Invariants

variable {V : Type*}

/-- The *order* of a hypergraph `H`: the natural cardinality `V(H).ncard` of its vertex set
(equal to `0` if `V(H)` is infinite). -/
noncomputable def order (H : Hypergraph V) : ℕ :=
  V(H).ncard

/-- Definitional unfolding of `Hypergraph.order`. -/
lemma order_def (H : Hypergraph V) : H.order = V(H).ncard := rfl

/-- The empty hypergraph `⊥` has order `0`. -/
@[simp]
theorem bot_order : (⊥ : Hypergraph V).order = 0 := by
  simp [order_def]

/-- The edgeless hypergraph `trivialOn s` has order `s.ncard`. -/
@[simp]
theorem trivialOn_order (s : Set V) : (trivialOn s).order = s.ncard := rfl

/-- The complete hypergraph `completeOn s` has order `s.ncard`. -/
@[simp]
theorem completeOn_order (s : Set V) : (completeOn s).order = s.ncard := rfl

/-- The *size* of a hypergraph `H`: the natural cardinality `E(H).ncard` of its hyperedge set
(equal to `0` if `E(H)` is infinite). -/
noncomputable def size (H : Hypergraph V) : ℕ :=
  E(H).ncard

/-- Definitional unfolding of `Hypergraph.size`. -/
lemma size_def (H : Hypergraph V) : H.size = E(H).ncard := rfl

/-- The empty hypergraph `⊥` has size `0`. -/
@[simp]
theorem bot_size : (⊥ : Hypergraph V).size = 0 := by
  simp [size_def]

/-- The edgeless hypergraph `trivialOn s` has size `0`. -/
@[simp]
theorem trivialOn_size (s : Set V) : (trivialOn s).size = 0 := by
  simp [size_def]

/-- A hypergraph `H` *has nonempty hyperedges* if every hyperedge `e ∈ E(H)` is nonempty. -/
def HasNonemptyEdges (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), e.Nonempty

/-- Definitional unfolding of `Hypergraph.HasNonemptyEdges`. -/
lemma hasNonemptyEdges_def (H : Hypergraph V) :
    H.HasNonemptyEdges ↔ ∀ e ∈ E(H), e.Nonempty := Iff.rfl

/-- A hypergraph `H` has nonempty hyperedges if and only if `∅ ∉ E(H)`. -/
@[simp, grind =]
theorem hasNonemptyEdges_iff_empty_notMem {H : Hypergraph V} :
    H.HasNonemptyEdges ↔ ∅ ∉ E(H) := by
  constructor
  · intro h hemp
    exact (h ∅ hemp).ne_empty rfl
  · intro h e he
    exact Set.ne_empty_iff_nonempty.mp fun h0 ↦ h (h0 ▸ he)

/-- A hypergraph `H` is *`r`-uniform* (`r : ℕ`) if every hyperedge `e ∈ E(H)` is finite of
cardinality `e.ncard = r`. -/
def IsUniform (H : Hypergraph V) (r : ℕ) : Prop :=
  ∀ e ∈ E(H), e.Finite ∧ e.ncard = r

/-- Definitional unfolding of `Hypergraph.IsUniform`. -/
lemma isUniform_def (H : Hypergraph V) (r : ℕ) :
    H.IsUniform r ↔ ∀ e ∈ E(H), e.Finite ∧ e.ncard = r := Iff.rfl

/-- Every hyperedge of an `r`-uniform hypergraph is finite. -/
theorem IsUniform.finite_of_mem {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    {e : Set V} (he : e ∈ E(H)) : e.Finite :=
  (hu e he).1

/-- Every hyperedge of an `r`-uniform hypergraph has natural cardinality `r`. -/
theorem IsUniform.ncard_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    {e : Set V} (he : e ∈ E(H)) : e.ncard = r :=
  (hu e he).2

/-- Every `r`-uniform hypergraph with `1 ≤ r` has nonempty hyperedges. -/
theorem IsUniform.hasNonemptyEdges {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hr : 1 ≤ r) : H.HasNonemptyEdges :=
  fun e he ↦ (Set.ncard_pos (hu.finite_of_mem he)).mp (by rw [hu.ncard_eq he]; omega)

/-- The empty hypergraph `⊥` is vacuously `r`-uniform for every `r : ℕ`. -/
@[simp]
theorem bot_isUniform (r : ℕ) : (⊥ : Hypergraph V).IsUniform r := by
  simp [isUniform_def]

/-- The edgeless hypergraph `trivialOn s` is vacuously `r`-uniform for every `r : ℕ`. -/
@[simp]
theorem trivialOn_isUniform (s : Set V) (r : ℕ) : (trivialOn s).IsUniform r := by
  simp [isUniform_def]

/-- The *maximum rank* of a hypergraph `H`: the supremum `sSup (Set.ncard '' E(H))` of the natural
cardinalities of its hyperedges (`0` when `E(H) = ∅` or when `Set.ncard '' E(H)` is unbounded). -/
noncomputable def maxRank (H : Hypergraph V) : ℕ :=
  sSup (Set.ncard '' E(H))

/-- Definitional unfolding of `Hypergraph.maxRank`. -/
lemma maxRank_def (H : Hypergraph V) : H.maxRank = sSup (Set.ncard '' E(H)) := rfl

/-- The empty hypergraph `⊥` has maximum rank `0`. -/
@[simp]
theorem bot_maxRank : (⊥ : Hypergraph V).maxRank = 0 := by
  simp [maxRank_def]

/-- The edgeless hypergraph `trivialOn s` has maximum rank `0`. -/
@[simp]
theorem trivialOn_maxRank (s : Set V) : (trivialOn s).maxRank = 0 := by
  simp [maxRank_def]

/-- In a hypergraph with finitely many hyperedges, every hyperedge has `ncard` at most
`H.maxRank`. -/
theorem le_maxRank_of_mem {H : Hypergraph V} (hE : E(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    e.ncard ≤ H.maxRank :=
  le_csSup (hE.image Set.ncard).bddAbove (Set.mem_image_of_mem Set.ncard he)

/-- Every nonempty `r`-uniform hypergraph has maximum rank `r`. -/
theorem IsUniform.maxRank_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : H.maxRank = r := by
  have himg : Set.ncard '' E(H) = {r} := by
    ext k
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, he, hk⟩ ↦ hk.symm.trans (hu.ncard_eq he), fun hk ↦ ?_⟩
    obtain ⟨e, he⟩ := hne
    exact ⟨e, he, (hu.ncard_eq he).trans hk.symm⟩
  rw [maxRank_def, himg, csSup_singleton]

end Invariants

section NeighborhoodsAndDegrees

variable {V : Type*}

/-- The *open neighborhood* of a vertex `v` in `H`: the set of vertices `w ≠ v` adjacent to `v` in
`H`. -/
def neighborSet (H : Hypergraph V) (v : V) : Set V :=
  {w : V | w ≠ v ∧ H.Adj v w}

/-- Definitional unfolding of `Hypergraph.neighborSet`. -/
lemma neighborSet_def (H : Hypergraph V) (v : V) :
    H.neighborSet v = {w : V | w ≠ v ∧ H.Adj v w} := rfl

/-- Membership characterization for the open neighborhood `H.neighborSet v`. -/
@[simp, grind =]
theorem mem_neighborSet_iff {H : Hypergraph V} {v w : V} :
    w ∈ H.neighborSet v ↔ w ≠ v ∧ H.Adj v w := Iff.rfl

/-- No vertex belongs to its own open neighborhood in `H`. -/
theorem notMem_neighborSet_self (H : Hypergraph V) (v : V) : v ∉ H.neighborSet v := by
  simp

/-- Every neighbor of `v` in `H` belongs to the vertex set `V(H)`. -/
theorem neighborSet_subset_vertexSet (H : Hypergraph V) (v : V) :
    H.neighborSet v ⊆ V(H) := by
  rintro w ⟨-, -, e, he, -, hw⟩
  exact H.mem_vertexSet_of_mem_edgeSet he hw

/-- The *incident-hyperedge set* at a vertex `v` in `H`: the set of hyperedges in `E(H)` containing
`v`. -/
def incEdges (H : Hypergraph V) (v : V) : Set (Set V) :=
  {e ∈ E(H) | v ∈ e}

/-- Definitional unfolding of `Hypergraph.incEdges`. -/
lemma incEdges_def (H : Hypergraph V) (v : V) :
    H.incEdges v = {e ∈ E(H) | v ∈ e} := rfl

/-- Membership characterization for the incident-hyperedge set `H.incEdges v`. -/
@[simp, grind =]
theorem mem_incEdges_iff {H : Hypergraph V} {v : V} {e : Set V} :
    e ∈ H.incEdges v ↔ e ∈ E(H) ∧ v ∈ e := Iff.rfl

/-- Every hyperedge incident to `v` belongs to `E(H)`. -/
theorem incEdges_subset_edgeSet (H : Hypergraph V) (v : V) : H.incEdges v ⊆ E(H) :=
  fun _ h ↦ h.1

/-- A vertex outside `V(H)` has no incident hyperedges. -/
theorem incEdges_eq_empty_of_notMem {H : Hypergraph V} {v : V} (hv : v ∉ V(H)) :
    H.incEdges v = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ he ↦ hv (H.mem_vertexSet_of_mem_edgeSet he.1 he.2)

/-- The *degree* of a vertex `v` in `H`: the natural cardinality `(H.incEdges v).ncard` of the set
of hyperedges incident to `v`. -/
noncomputable def degree (H : Hypergraph V) (v : V) : ℕ :=
  (H.incEdges v).ncard

/-- Definitional unfolding of `Hypergraph.degree`. -/
lemma degree_def (H : Hypergraph V) (v : V) : H.degree v = (H.incEdges v).ncard := rfl

/-- Every vertex has degree `0` in the empty hypergraph `⊥`. -/
@[simp]
theorem bot_degree (v : V) : (⊥ : Hypergraph V).degree v = 0 := by
  simp [degree_def, incEdges_def]

/-- Every vertex has degree `0` in the edgeless hypergraph `trivialOn s`. -/
@[simp]
theorem trivialOn_degree (s : Set V) (v : V) : (trivialOn s).degree v = 0 := by
  simp [degree_def, incEdges_def]

/-- Every vertex outside `V(H)` has degree `0` in `H`. -/
theorem degree_eq_zero_of_notMem {H : Hypergraph V} {v : V} (hv : v ∉ V(H)) :
    H.degree v = 0 := by
  rw [degree_def, H.incEdges_eq_empty_of_notMem hv, Set.ncard_empty]

/-- When `v` has finitely many incident hyperedges, `H.degree v = 0` if and only if `v` is isolated
in `H`. -/
theorem degree_eq_zero_iff_isIsolated {H : Hypergraph V} {v : V} (hf : (H.incEdges v).Finite) :
    H.degree v = 0 ↔ H.IsIsolated v := by
  rw [degree_def, Set.ncard_eq_zero hf, Set.eq_empty_iff_forall_notMem]
  simp [IsIsolated]

/-- The *maximum degree* of `H`: `sSup (H.degree '' V(H))` (`0` when `V(H) = ∅` or when degrees on
`V(H)` are unbounded). -/
noncomputable def maxDegree (H : Hypergraph V) : ℕ :=
  sSup (H.degree '' V(H))

/-- Definitional unfolding of `Hypergraph.maxDegree`. -/
lemma maxDegree_def (H : Hypergraph V) : H.maxDegree = sSup (H.degree '' V(H)) := rfl

/-- The *minimum degree* of `H`: `sInf (H.degree '' V(H))` (`0` when `V(H) = ∅`). -/
noncomputable def minDegree (H : Hypergraph V) : ℕ :=
  sInf (H.degree '' V(H))

/-- Definitional unfolding of `Hypergraph.minDegree`. -/
lemma minDegree_def (H : Hypergraph V) : H.minDegree = sInf (H.degree '' V(H)) := rfl

/-- The empty hypergraph `⊥` has maximum degree `0`. -/
@[simp]
theorem bot_maxDegree : (⊥ : Hypergraph V).maxDegree = 0 := by
  simp [maxDegree_def]

/-- The empty hypergraph `⊥` has minimum degree `0`. -/
@[simp]
theorem bot_minDegree : (⊥ : Hypergraph V).minDegree = 0 := by
  simp [minDegree_def]

/-- When `V(H)` is finite, the degree of every vertex `v ∈ V(H)` is at most `H.maxDegree`. -/
theorem degree_le_maxDegree {H : Hypergraph V} (hV : V(H).Finite) {v : V} (hv : v ∈ V(H)) :
    H.degree v ≤ H.maxDegree :=
  le_csSup (hV.image H.degree).bddAbove (Set.mem_image_of_mem H.degree hv)

/-- The minimum degree `H.minDegree` is at most `H.degree v` for every vertex `v ∈ V(H)`. -/
theorem minDegree_le_degree {H : Hypergraph V} {v : V} (hv : v ∈ V(H)) :
    H.minDegree ≤ H.degree v :=
  Nat.sInf_le (Set.mem_image_of_mem H.degree hv)

/-- In a hypergraph with a finite nonempty vertex set, `H.minDegree ≤ H.maxDegree`. -/
theorem minDegree_le_maxDegree {H : Hypergraph V} (hV : V(H).Finite) (hne : V(H).Nonempty) :
    H.minDegree ≤ H.maxDegree := by
  obtain ⟨v, hv⟩ := hne
  exact (H.minDegree_le_degree hv).trans (H.degree_le_maxDegree hV hv)

end NeighborhoodsAndDegrees

section Subhypergraphs

variable {V : Type*}

/-- `H'` is a *subhypergraph* of `H` if `V(H') ⊆ V(H)` and `E(H') ⊆ E(H)`. -/
def IsSubhypergraph (H' H : Hypergraph V) : Prop :=
  V(H') ⊆ V(H) ∧ E(H') ⊆ E(H)

/-- Characterization of `Hypergraph.IsSubhypergraph` via vertex and hyperedge inclusions. -/
@[simp, grind =]
theorem isSubhypergraph_iff {H' H : Hypergraph V} :
    H'.IsSubhypergraph H ↔ V(H') ⊆ V(H) ∧ E(H') ⊆ E(H) := Iff.rfl

/-- Every hypergraph is a subhypergraph of itself. -/
theorem IsSubhypergraph.refl (H : Hypergraph V) : H.IsSubhypergraph H :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- The subhypergraph relation is transitive. -/
theorem IsSubhypergraph.trans {H₁ H₂ H₃ : Hypergraph V} (h₁₂ : H₁.IsSubhypergraph H₂)
    (h₂₃ : H₂.IsSubhypergraph H₃) : H₁.IsSubhypergraph H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Mutual subhypergraphs on the same ground type are equal. -/
theorem IsSubhypergraph.antisymm {H₁ H₂ : Hypergraph V} (h₁₂ : H₁.IsSubhypergraph H₂)
    (h₂₁ : H₂.IsSubhypergraph H₁) : H₁ = H₂ :=
  Hypergraph.ext (Set.Subset.antisymm h₁₂.1 h₂₁.1) (Set.Subset.antisymm h₁₂.2 h₂₁.2)

/-- The *spanning subhypergraph* of `H` determined by a hyperedge family `S`: vertex set `V(H)` and
hyperedge set `S ∩ E(H)`. -/
def spanningSub (H : Hypergraph V) (S : Set (Set V)) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := S ∩ E(H)
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.2

/-- The vertex set of `H.spanningSub S` equals `V(H)`. -/
@[simp]
theorem spanningSub_vertexSet (H : Hypergraph V) (S : Set (Set V)) :
    V(H.spanningSub S) = V(H) := rfl

/-- The hyperedge set of `H.spanningSub S` equals `S ∩ E(H)`. -/
@[simp]
theorem spanningSub_edgeSet (H : Hypergraph V) (S : Set (Set V)) :
    E(H.spanningSub S) = S ∩ E(H) := rfl

/-- Membership characterization for the hyperedge set of `H.spanningSub S`. -/
@[grind =]
theorem mem_spanningSub_edgeSet_iff {H : Hypergraph V} {S : Set (Set V)} {e : Set V} :
    e ∈ E(H.spanningSub S) ↔ e ∈ S ∧ e ∈ E(H) := Iff.rfl

/-- Every spanning subhypergraph `H.spanningSub S` is a subhypergraph of `H`. -/
theorem isSubhypergraph_spanningSub (H : Hypergraph V) (S : Set (Set V)) :
    (H.spanningSub S).IsSubhypergraph H :=
  ⟨Set.Subset.rfl, Set.inter_subset_right⟩

/-- The spanning subhypergraph of `H` on `∅` is the edgeless hypergraph `trivialOn V(H)`. -/
@[simp]
theorem spanningSub_empty (H : Hypergraph V) : H.spanningSub ∅ = trivialOn V(H) := by
  ext <;> simp

/-- The spanning subhypergraph of `H` determined by `E(H)` equals `H`. -/
@[simp]
theorem spanningSub_edgeSet_self (H : Hypergraph V) : H.spanningSub E(H) = H := by
  ext <;> simp

/-- When `S ⊆ E(H)`, the hyperedge set of `H.spanningSub S` is `S`. -/
theorem spanningSub_eq_of_subset {H : Hypergraph V} {S : Set (Set V)} (hS : S ⊆ E(H)) :
    E(H.spanningSub S) = S :=
  Set.inter_eq_self_of_subset_left hS

/-- The *vertex-induced subhypergraph* `H.induce X` on `X : Set V`, with vertex set `V(H) ∩ X` and
hyperedges `{e ∈ E(H) | e ⊆ X}`. -/
def induce (H : Hypergraph V) (X : Set V) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := {e ∈ E(H) | e ⊆ X}
  subset_vertexSet_of_mem_edgeSet' _ he :=
    Set.subset_inter (H.subset_vertexSet_of_mem_edgeSet he.1) he.2

/-- The vertex set of `H.induce X` equals `V(H) ∩ X`. -/
@[simp]
theorem induce_vertexSet (H : Hypergraph V) (X : Set V) :
    V(H.induce X) = V(H) ∩ X := rfl

/-- The hyperedge set of `H.induce X` consists of all `e ∈ E(H)` contained in `X`. -/
theorem induce_edgeSet (H : Hypergraph V) (X : Set V) :
    E(H.induce X) = {e ∈ E(H) | e ⊆ X} := rfl

/-- Membership characterization for the hyperedge set of `H.induce X`. -/
@[simp, grind =]
theorem mem_induce_edgeSet_iff {H : Hypergraph V} {X : Set V} {e : Set V} :
    e ∈ E(H.induce X) ↔ e ∈ E(H) ∧ e ⊆ X := Iff.rfl

/-- Every vertex-induced subhypergraph `H.induce X` is a subhypergraph of `H`. -/
theorem isSubhypergraph_induce (H : Hypergraph V) (X : Set V) :
    (H.induce X).IsSubhypergraph H :=
  ⟨Set.inter_subset_left, fun _ h ↦ h.1⟩

/-- The *trace hypergraph* `H.trace X` on `X : Set V`, with vertex set `V(H) ∩ X` and nonempty
restricted hyperedges `{e ∩ X | e ∈ E(H), (e ∩ X).Nonempty}`. -/
def trace (H : Hypergraph V) (X : Set V) : Hypergraph V where
  vertexSet := V(H) ∩ X
  edgeSet := {f : Set V | ∃ e ∈ E(H), (e ∩ X).Nonempty ∧ e ∩ X = f}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, -, rfl⟩
    exact Set.inter_subset_inter_left X (H.subset_vertexSet_of_mem_edgeSet he)

/-- The vertex set of `H.trace X` equals `V(H) ∩ X`. -/
@[simp]
theorem trace_vertexSet (H : Hypergraph V) (X : Set V) :
    V(H.trace X) = V(H) ∩ X := rfl

/-- The hyperedge set of `H.trace X` consists of all nonempty intersections `e ∩ X` with
`e ∈ E(H)`. -/
theorem trace_edgeSet (H : Hypergraph V) (X : Set V) :
    E(H.trace X) = {f : Set V | ∃ e ∈ E(H), (e ∩ X).Nonempty ∧ e ∩ X = f} := rfl

/-- Membership characterization for the hyperedge set of `H.trace X`. -/
@[simp, grind =]
theorem mem_trace_edgeSet_iff {H : Hypergraph V} {X : Set V} {f : Set V} :
    f ∈ E(H.trace X) ↔ ∃ e ∈ E(H), (e ∩ X).Nonempty ∧ e ∩ X = f := Iff.rfl

/-- Every trace hypergraph `H.trace X` has nonempty hyperedges. -/
theorem hasNonemptyEdges_trace (H : Hypergraph V) (X : Set V) :
    (H.trace X).HasNonemptyEdges := by
  rintro _ ⟨_, -, hne, rfl⟩
  exact hne

end Subhypergraphs

section AssociatedGraphsAndColorings

variable {V : Type*}

/-- The *primal graph* (or Gaifman `2`-section) of `H`: the simple graph on `V` in which distinct
vertices `u ≠ v` are adjacent iff they share a hyperedge in `E(H)`. -/
def primalGraph (H : Hypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ H.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `H.primalGraph`. -/
lemma primalGraph_def (H : Hypergraph V) :
    H.primalGraph.Adj = fun u v ↦ u ≠ v ∧ H.Adj u v := rfl

/-- Two vertices are adjacent in `H.primalGraph` iff they are distinct and adjacent in `H`. -/
@[simp, grind =]
theorem primalGraph_adj {H : Hypergraph V} {u v : V} :
    H.primalGraph.Adj u v ↔ u ≠ v ∧ H.Adj u v := Iff.rfl

/-- The open neighborhood of `v` in `H.primalGraph` equals `H.neighborSet v`. -/
@[simp]
theorem primalGraph_neighborSet (H : Hypergraph V) (v : V) :
    H.primalGraph.neighborSet v = H.neighborSet v := by
  ext w
  simp [SimpleGraph.mem_neighborSet, ne_comm]

/-- The *line graph* of `H`: the simple graph on the hyperedge subtype `E(H)` in which distinct
hyperedges `e ≠ f` are adjacent iff their intersection is nonempty. -/
def lineGraph (H : Hypergraph V) : SimpleGraph E(H) where
  Adj e f := e ≠ f ∧ ((e : Set V) ∩ (f : Set V)).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `H.lineGraph`. -/
lemma lineGraph_def (H : Hypergraph V) :
    H.lineGraph.Adj = fun e f : E(H) ↦ e ≠ f ∧ ((e : Set V) ∩ (f : Set V)).Nonempty := rfl

/-- Two hyperedges are adjacent in `H.lineGraph` iff they are distinct and intersect. -/
@[simp, grind =]
theorem lineGraph_adj {H : Hypergraph V} {e f : E(H)} :
    H.lineGraph.Adj e f ↔ e ≠ f ∧ ((e : Set V) ∩ (f : Set V)).Nonempty := Iff.rfl

/-- The *Levi incidence graph* of `H`: the bipartite simple graph on `V(H) ⊕ E(H)` in which a
vertex `Sum.inl v` and a hyperedge `Sum.inr e` are adjacent iff `(v : V) ∈ (e : Set V)`. -/
def leviGraph (H : Hypergraph V) : SimpleGraph (V(H) ⊕ E(H)) where
  Adj
    | Sum.inl v, Sum.inr e => (v : V) ∈ (e : Set V)
    | Sum.inr e, Sum.inl v => (v : V) ∈ (e : Set V)
    | _, _ => False
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Definitional unfolding of adjacency in `H.leviGraph`. -/
lemma leviGraph_def (H : Hypergraph V) :
    H.leviGraph.Adj = fun x y ↦ match x, y with
      | Sum.inl v, Sum.inr e => (v : V) ∈ (e : Set V)
      | Sum.inr e, Sum.inl v => (v : V) ∈ (e : Set V)
      | _, _ => False := rfl

/-- A vertex `Sum.inl v` and hyperedge `Sum.inr e` are adjacent in `H.leviGraph` iff
`(v : V) ∈ (e : Set V)`. -/
@[simp, grind =]
theorem leviGraph_adj_inl_inr {H : Hypergraph V} {v : V(H)} {e : E(H)} :
    H.leviGraph.Adj (Sum.inl v) (Sum.inr e) ↔ (v : V) ∈ (e : Set V) := Iff.rfl

/-- A hyperedge `Sum.inr e` and vertex `Sum.inl v` are adjacent in `H.leviGraph` iff
`(v : V) ∈ (e : Set V)`. -/
@[simp, grind =]
theorem leviGraph_adj_inr_inl {H : Hypergraph V} {e : E(H)} {v : V(H)} :
    H.leviGraph.Adj (Sum.inr e) (Sum.inl v) ↔ (v : V) ∈ (e : Set V) := Iff.rfl

/-- No two vertex nodes `Sum.inl u` and `Sum.inl v` are adjacent in `H.leviGraph`. -/
@[simp]
theorem not_leviGraph_adj_inl_inl {H : Hypergraph V} {u v : V(H)} :
    ¬ H.leviGraph.Adj (Sum.inl u) (Sum.inl v) := id

/-- No two hyperedge nodes `Sum.inr e` and `Sum.inr f` are adjacent in `H.leviGraph`. -/
@[simp]
theorem not_leviGraph_adj_inr_inr {H : Hypergraph V} {e f : E(H)} :
    ¬ H.leviGraph.Adj (Sum.inr e) (Sum.inr f) := id

/-- Explicit characterization of adjacency in `H.leviGraph`. -/
theorem leviGraph_adj_iff {H : Hypergraph V} {x y : V(H) ⊕ E(H)} :
    H.leviGraph.Adj x y ↔
      (∃ (v : V(H)) (e : E(H)), x = Sum.inl v ∧ y = Sum.inr e ∧ (v : V) ∈ (e : Set V)) ∨
      (∃ (e : E(H)) (v : V(H)), x = Sum.inr e ∧ y = Sum.inl v ∧ (v : V) ∈ (e : Set V)) := by
  cases x <;> cases y <;> simp

/-- Canonical proper `Bool`-coloring of `H.leviGraph` mapping vertices `Sum.inl v` to `false` and
hyperedges `Sum.inr e` to `true`. -/
def leviGraphColoring (H : Hypergraph V) : H.leviGraph.Coloring Bool :=
  SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) fun {x y} hadj ↦ by
    cases x <;> cases y <;> simp_all

/-- Definitional unfolding of the underlying function of `H.leviGraphColoring`. -/
lemma leviGraphColoring_def (H : Hypergraph V) :
    (H.leviGraphColoring : V(H) ⊕ E(H) → Bool) = Sum.elim (fun _ ↦ false) (fun _ ↦ true) := rfl

/-- `H.leviGraphColoring` maps every vertex node `Sum.inl v` to `false`. -/
@[simp, grind =]
theorem leviGraphColoring_apply_inl (H : Hypergraph V) (v : V(H)) :
    H.leviGraphColoring (Sum.inl v) = false := rfl

/-- `H.leviGraphColoring` maps every hyperedge node `Sum.inr e` to `true`. -/
@[simp, grind =]
theorem leviGraphColoring_apply_inr (H : Hypergraph V) (e : E(H)) :
    H.leviGraphColoring (Sum.inr e) = true := rfl

/-- A vertex map `c : V → C` is a *proper vertex coloring* of `H` if every hyperedge `e ∈ E(H)` is
non-monochromatic under `c`, i.e., contains two vertices assigned distinct colors. -/
def IsProperColoring {C : Type*} (H : Hypergraph V) (c : V → C) : Prop :=
  ∀ e ∈ E(H), ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-- Definitional unfolding of `Hypergraph.IsProperColoring`. -/
lemma isProperColoring_def {C : Type*} (H : Hypergraph V) (c : V → C) :
    H.IsProperColoring c ↔ ∀ e ∈ E(H), ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := Iff.rfl

/-- Every vertex map `c` is vacuously a proper vertex coloring of the empty hypergraph `⊥`. -/
@[simp]
theorem bot_isProperColoring {C : Type*} (c : V → C) : (⊥ : Hypergraph V).IsProperColoring c := by
  simp [isProperColoring_def]

/-- Every vertex map `c` is vacuously a proper vertex coloring of `trivialOn s`. -/
@[simp]
theorem trivialOn_isProperColoring {C : Type*} (s : Set V) (c : V → C) :
    (trivialOn s).IsProperColoring c := by
  simp [isProperColoring_def]

/-- Any hypergraph admitting a proper vertex coloring has nonempty hyperedges. -/
theorem IsProperColoring.hasNonemptyEdges {C : Type*} {H : Hypergraph V} {c : V → C}
    (hc : H.IsProperColoring c) : H.HasNonemptyEdges :=
  fun e he ↦ let ⟨u, hu, _⟩ := hc e he; ⟨u, hu⟩

end AssociatedGraphsAndColorings

section HandshakingAndLeviGirth

variable {V : Type*}

/-- If `V(H)` is finite, then `E(H)` is finite. -/
theorem finite_edgeSet_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    E(H).Finite :=
  hV.powerset.subset H.edgeSet_subset_powerset_vertexSet

/-- If `V(H)` is finite, then every hyperedge `e ∈ E(H)` is finite. -/
theorem finite_of_mem_edgeSet {H : Hypergraph V} (hV : V(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    e.Finite :=
  hV.subset (H.subset_vertexSet_of_mem_edgeSet he)

/-- If `V(H)` is finite, then `H.incEdges v` is finite for every `v : V`. -/
theorem finite_incEdges {H : Hypergraph V} (hV : V(H).Finite) (v : V) :
    (H.incEdges v).Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).subset (H.incEdges_subset_edgeSet v)

/-- **Hypergraph handshaking identity (`Finset.sum`).** When `V(H)` is finite, the sum of vertex
degrees over `V(H)` equals the sum of hyperedge cardinalities over `E(H)`. -/
theorem sum_degree_eq_sum_ncard {H : Hypergraph V} (hV : V(H).Finite) :
    ∑ v ∈ hV.toFinset, H.degree v =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, e.ncard := by
  classical
  set V₀ := hV.toFinset
  set E₀ := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
  have hdeg : ∀ v ∈ V₀, H.degree v = ∑ e ∈ E₀, if v ∈ e then 1 else 0 := by
    intro v _
    rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v), ← Finset.card_filter]
    congr 1
    ext e
    simp [E₀]
  have hcard : ∀ e ∈ E₀, e.ncard = ∑ v ∈ V₀, if v ∈ e then 1 else 0 := by
    intro e he
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
    have hef : e.Finite := H.finite_of_mem_edgeSet hV heE
    rw [Set.ncard_eq_toFinset_card e hef, ← Finset.card_filter]
    congr 1
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, V₀]
    exact ⟨fun hv ↦ ⟨H.mem_vertexSet_of_mem_edgeSet heE hv, hv⟩, fun hv ↦ hv.2⟩
  rw [Finset.sum_congr rfl hdeg, Finset.sum_congr rfl hcard, Finset.sum_comm]

/-- **Hypergraph handshaking identity (`finsum`).** When `V(H)` is finite, the finite sum of vertex
degrees over `V(H)` equals the finite sum of hyperedge cardinalities over `E(H)`. -/
theorem finsum_degree_eq_finsum_ncard {H : Hypergraph V} (hV : V(H).Finite) :
    (∑ᶠ v ∈ V(H), H.degree v) = ∑ᶠ e ∈ E(H), e.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_eq_finite_toFinset_sum _ (H.finite_edgeSet_of_finite_vertexSet hV),
    H.sum_degree_eq_sum_ncard hV]

/-- In a hypergraph with finite vertex set `V(H)` that is `r`-uniform, the sum of vertex degrees
over `V(H)` equals `r * H.size`. -/
theorem IsUniform.sum_degree_eq_mul_size {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) : ∑ v ∈ hV.toFinset, H.degree v = r * H.size := by
  rw [H.sum_degree_eq_sum_ncard hV]
  have hcongr : ∀ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, e.ncard = r :=
    fun e he ↦ hu.ncard_eq ((Set.Finite.mem_toFinset _).mp he)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm, size_def,
    Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet hV)]

/-- `finsum` form of `Hypergraph.IsUniform.sum_degree_eq_mul_size`. -/
theorem IsUniform.finsum_degree_eq_mul_size {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) : (∑ᶠ v ∈ V(H), H.degree v) = r * H.size := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV, hu.sum_degree_eq_mul_size hV]

/-- The Levi incidence graph `H.leviGraph` of any hypergraph `H` is bipartite. -/
theorem isBipartite_leviGraph (H : Hypergraph V) : H.leviGraph.IsBipartite := by
  simpa using H.leviGraphColoring.colorable

private lemma even_length_walk_leviGraph_self {H : Hypergraph V} {x : V(H) ⊕ E(H)}
    (w : H.leviGraph.Walk x x) : Even w.length := by
  simpa using H.leviGraphColoring.even_length_iff_congr w

private lemma four_le_length_of_isCycle_leviGraph {H : Hypergraph V} {x : V(H) ⊕ E(H)}
    {w : H.leviGraph.Walk x x} (hw : w.IsCycle) : 4 ≤ w.length := by
  obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
  have h3 := hw.three_le_length
  omega

/-- The extended girth of the Levi incidence graph `H.leviGraph` is at least `4`. -/
theorem four_le_egirth_leviGraph (H : Hypergraph V) : 4 ≤ H.leviGraph.egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hw ↦ Nat.cast_le.mpr (four_le_length_of_isCycle_leviGraph hw)

private lemma not_isCycle_length_four_of_isLinear {H : Hypergraph V} (hlin : H.IsLinear)
    {x : V(H) ⊕ E(H)} {w : H.leviGraph.Walk x x} (hw : w.IsCycle) : w.length ≠ 4 := by
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩ <;> simp at hlen
  rename_i y₁ y₂ y₃
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, hy₁₃, _⟩, ⟨_, hy₂x⟩, _, _⟩ := hnd
  rcases x with v₁ | e₁
  · rcases y₁ with _ | e₁
    · exact ha
    · rcases y₂ with v₂ | _
      · rcases y₃ with _ | e₂
        · exact hc
        · have hene : (e₁ : Set V) ≠ (e₂ : Set V) :=
            Subtype.coe_ne_coe.mpr fun h ↦ hy₁₃ (congrArg Sum.inr h)
          have hv : (v₁ : V) = (v₂ : V) :=
            hlin.inter_subsingleton e₁.property e₂.property hene ⟨ha, hd⟩ ⟨hb, hc⟩
          exact hy₂x (congrArg Sum.inl (Subtype.ext hv.symm))
      · exact hb
  · rcases y₁ with v₁ | _
    · rcases y₂ with _ | e₂
      · exact hb
      · rcases y₃ with v₂ | _
        · have hene : (e₁ : Set V) ≠ (e₂ : Set V) :=
            Subtype.coe_ne_coe.mpr fun h ↦ hy₂x (congrArg Sum.inr h.symm)
          have hv : (v₁ : V) = (v₂ : V) :=
            hlin.inter_subsingleton e₁.property e₂.property hene ⟨ha, hb⟩ ⟨hd, hc⟩
          exact hy₁₃ (congrArg Sum.inl (Subtype.ext hv))
        · exact hc
    · exact ha

/-- **Girth-six criterion for hypergraph linearity.** For any hypergraph `H`, the Levi incidence
graph `H.leviGraph` has extended girth at least `6` if and only if `H` is linear. -/
theorem six_le_egirth_leviGraph_iff_isLinear (H : Hypergraph V) :
    6 ≤ H.leviGraph.egirth ↔ H.IsLinear := by
  rw [SimpleGraph.le_egirth]
  constructor
  · rw [isLinear_def]
    intro hg e he f hf hef u hu v hv
    by_contra huv
    let u' : V(H) := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu.1⟩
    let v' : V(H) := ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv.1⟩
    let e' : E(H) := ⟨e, he⟩
    let f' : E(H) := ⟨f, hf⟩
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
    have hef' : e' ≠ f' := fun h ↦ hef (congrArg Subtype.val h)
    let w : H.leviGraph.Walk (Sum.inl u') (Sum.inl u') :=
      .cons (leviGraph_adj_inl_inr (v := u') (e := e') |>.mpr hu.1)
        (.cons (leviGraph_adj_inr_inl (e := e') (v := v') |>.mpr hv.1)
          (.cons (leviGraph_adj_inl_inr (v := v') (e := f') |>.mpr hv.2)
            (.cons (leviGraph_adj_inr_inl (e := f') (v := u') |>.mpr hu.2) .nil)))
    have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, SimpleGraph.Walk.isPath_def, huv'.symm, hef'], by simp [w]⟩
    have h6 : ((6 : ℕ) : ℕ∞) ≤ (4 : ℕ) := hg (Sum.inl u') w hw
    exact absurd (Nat.cast_le.mp h6) (by decide)
  · intro hlin x w hw
    have h4 := four_le_length_of_isCycle_leviGraph hw
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
    have hne := not_isCycle_length_four_of_isLinear hlin hw
    change ((6 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

end HandshakingAndLeviGirth

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 3` for `HasNonemptyEdges`, `IsUniform 2`, `IsLinear`, and
`IsProperColoring` with a nonempty edge set. -/
theorem exists_nonempty_isUniform_isLinear_isProperColoring_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (c : Fin 3 → Bool),
      E(H).Nonempty ∧ H.HasNonemptyEdges ∧ H.IsUniform 2 ∧ H.IsLinear ∧ H.IsProperColoring c := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let c : Fin 3 → Bool := ![false, true, false]
  refine ⟨H, c, ⟨{0, 1}, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [hasNonemptyEdges_iff_empty_notMem]
    rintro (h | h) <;> exact Set.insert_nonempty _ _ |>.ne_empty h.symm
  · rintro e (rfl | rfl)
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
  · rw [isLinear_def]
    intro e₁ he₁ e₂ he₂ hne x hx y hy
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact (hne rfl).elim
    · fin_cases x <;> fin_cases y <;> simp_all
    · fin_cases x <;> fin_cases y <;> simp_all
    · exact (hne rfl).elim
  · rintro e (rfl | rfl)
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · exact ⟨1, by simp, 2, by simp, by decide⟩

/-- Negative non-vacuity witness on `Fin 3` for `HasNonemptyEdges`. -/
theorem exists_not_hasNonemptyEdges_fin_three :
    ∃ H : Hypergraph (Fin 3), ¬ H.HasNonemptyEdges := by
  refine ⟨{ vertexSet := Set.univ
            edgeSet := {∅, {0, 1}}
            subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }, ?_⟩
  simp

/-- Negative non-vacuity witness on `Fin 3` for `IsUniform 2` with nonempty hyperedges. -/
theorem exists_hasNonemptyEdges_not_isUniform_fin_three :
    ∃ H : Hypergraph (Fin 3), H.HasNonemptyEdges ∧ ¬ H.IsUniform 2 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {0, 1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, ?_, ?_⟩
  · rw [hasNonemptyEdges_iff_empty_notMem]
    rintro (h | h) <;> exact Set.insert_nonempty _ _ |>.ne_empty h.symm
  · intro hu
    have hc := hu.ncard_eq (e := {0, 1, 2}) (Or.inr rfl)
    have h3 : ({0, 1, 2} : Set (Fin 3)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    omega

/-- Negative non-vacuity witness on `Fin 4` for `IsLinear`: two `3`-edges sharing two vertices. -/
theorem exists_isUniform_not_isLinear_fin_four :
    ∃ H : Hypergraph (Fin 4), H.IsUniform 3 ∧ ¬ H.IsLinear := by
  let e₁ : Finset (Fin 4) := {0, 1, 2}
  let e₂ : Finset (Fin 4) := {0, 1, 3}
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {(e₁ : Set (Fin 4)), (e₂ : Set (Fin 4))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, ?_, ?_⟩
  · rintro e (rfl | rfl)
    · exact ⟨e₁.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
    · exact ⟨e₂.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · intro hlin
    have hne : (e₁ : Set (Fin 4)) ≠ (e₂ : Set (Fin 4)) := by
      intro h
      have h2 : (2 : Fin 4) ∈ (e₂ : Set (Fin 4)) := h ▸ (by simp [e₁] : (2 : Fin 4) ∈ (e₁ : Set _))
      simp [e₂] at h2
    have h01 : (0 : Fin 4) = 1 :=
      hlin.inter_subsingleton (Or.inl rfl) (Or.inr rfl) hne
        ⟨by simp [e₁], by simp [e₂]⟩ ⟨by simp [e₁], by simp [e₂]⟩
    exact absurd h01 (by decide)

/-- Negative non-vacuity witness on `Fin 3` for `IsProperColoring` on `Bool`: the complete
`2`-uniform hypergraph on `Fin 3` admits no proper `2`-coloring. -/
theorem exists_hasNonemptyEdges_forall_not_isProperColoring_bool_fin_three :
    ∃ H : Hypergraph (Fin 3),
      H.HasNonemptyEdges ∧ ∀ c : Fin 3 → Bool, ¬ H.IsProperColoring c := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2}, {0, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, ?_, ?_⟩
  · rw [hasNonemptyEdges_iff_empty_notMem]
    rintro (h | h | h) <;> exact Set.insert_nonempty _ _ |>.ne_empty h.symm
  · intro c hc
    obtain ⟨u₁, hu₁, v₁, hv₁, hne₁⟩ := hc {0, 1} (Or.inl rfl)
    obtain ⟨u₂, hu₂, v₂, hv₂, hne₂⟩ := hc {1, 2} (Or.inr (Or.inl rfl))
    obtain ⟨u₃, hu₃, v₃, hv₃, hne₃⟩ := hc {0, 2} (Or.inr (Or.inr rfl))
    have hc01 : c 0 ≠ c 1 := by
      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
      · exact (hne₁ rfl).elim
      · exact hne₁
      · exact hne₁.symm
      · exact (hne₁ rfl).elim
    have hc12 : c 1 ≠ c 2 := by
      rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact (hne₂ rfl).elim
      · exact hne₂
      · exact hne₂.symm
      · exact (hne₂ rfl).elim
    have hc02 : c 0 ≠ c 2 := by
      rcases hu₃ with rfl | rfl <;> rcases hv₃ with rfl | rfl
      · exact (hne₃ rfl).elim
      · exact hne₃
      · exact hne₃.symm
      · exact (hne₃ rfl).elim
    revert hc01 hc12 hc02
    cases c 0 <;> cases c 1 <;> cases c 2 <;> decide

/-- Positive and negative `[Nontrivial]` separation witnesses on `Fin 3` for `IsSubhypergraph`:
the single `2`-edge hypergraph `{{0, 1}}` is a proper subhypergraph of `{{0, 1}, {1, 2}}`. -/
theorem exists_isSubhypergraph_and_not_isSubhypergraph_fin_three :
    ∃ H₁ H₂ : Hypergraph (Fin 3),
      E(H₁).Nonempty ∧ H₁.IsSubhypergraph H₂ ∧ ¬ H₂.IsSubhypergraph H₁ := by
  let H₁ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let H₂ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H₁, H₂, ⟨{0, 1}, rfl⟩, ⟨Set.Subset.rfl, fun _ h ↦ Or.inl h⟩, ?_⟩
  rintro ⟨_, hE⟩
  have h12 : ({1, 2} : Set (Fin 3)) = {0, 1} := hE (Or.inr rfl)
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h12 ▸ (by simp : (2 : Fin 3) ∈ ({1, 2} : Set _))
  simp at h2

end NonVacuityWitnesses

end Hypergraph

namespace TauCeti.UniformHypergraph

section CarrierEquivalence

variable {r : ℕ} {V : Type*}

/-- The set-based bridge `H.toHypergraph` of any `TauCeti.UniformHypergraph r V` is `r`-uniform. -/
@[simp]
theorem isUniform_toHypergraph (H : UniformHypergraph r V) :
    H.toHypergraph.IsUniform r := by
  rw [Hypergraph.isUniform_def, toHypergraph_edgeSet]
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f.finite_toSet, by rw [Set.ncard_coe_finset, H.edge_card f hf]⟩

/-- The hyperedge count `H.toHypergraph.size` equals `#H.edges`. -/
@[simp]
theorem toHypergraph_size (H : UniformHypergraph r V) :
    H.toHypergraph.size = #H.edges := by
  have heq : H.toHypergraph.edgeSet =
      (fun f : Finset V ↦ (f : Set V)) '' (H.edges : Set (Finset V)) := by
    ext e
    simp [toHypergraph_edgeSet]
  rw [Hypergraph.size_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

/-- The vertex degree `H.toHypergraph.degree v` equals `#(H.edges.filter (v ∈ ·))`. -/
@[simp]
theorem toHypergraph_degree_eq_card_filter [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    H.toHypergraph.degree v = #(H.edges.filter (v ∈ ·)) := by
  have heq : H.toHypergraph.incEdges v =
      (fun f : Finset V ↦ (f : Set V)) ''
        ((H.edges.filter (v ∈ ·) : Finset (Finset V)) : Set (Finset V)) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, toHypergraph_edgeSet, Set.mem_ofPred_eq,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f, hf, rfl⟩, hv⟩
      exact ⟨f, ⟨hf, Finset.mem_coe.mp hv⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, Finset.mem_coe.mpr hv⟩
  rw [Hypergraph.degree_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

/-- **Equivalence between finite uniform set-system hypergraphs and spanning `r`-uniform simple
hypergraphs.** On a finite ground type `V`, `TauCeti.UniformHypergraph.toHypergraph` induces a
bijection onto `{H : Hypergraph V // H.vertexSet = Set.univ ∧ H.IsUniform r}`. -/
noncomputable def equivSpanningUniform [Fintype V] (r : ℕ) :
    UniformHypergraph r V ≃ {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.IsUniform r} where
  toFun H := ⟨H.toHypergraph, H.toHypergraph_vertexSet, H.isUniform_toHypergraph⟩
  invFun H :=
    { edges := @Finset.filter (Finset V) (fun e : Finset V ↦ (e : Set V) ∈ H.val.edgeSet)
        (Classical.decPred _) Finset.univ
      edge_card := fun e he ↦ by
        have heH : (e : Set V) ∈ H.val.edgeSet :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2
        rw [← Set.ncard_coe_finset, H.property.2.ncard_eq heH] }
  left_inv H := by
    ext e
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and,
      coe_mem_toHypergraph_edgeSet]
  right_inv := by
    rintro ⟨H, hV, hu⟩
    ext x
    · simp [hV]
    · simp only [toHypergraph_edgeSet, Set.mem_ofPred_eq,
        @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · have hxf : x.Finite := Set.toFinite x
        exact ⟨hxf.toFinset, by simpa using hx, Set.Finite.coe_toFinset hxf⟩

/-- Definitional unfolding of `TauCeti.UniformHypergraph.equivSpanningUniform`. -/
lemma equivSpanningUniform_def [Fintype V] (r : ℕ) (H : UniformHypergraph r V) :
    equivSpanningUniform r H =
      ⟨H.toHypergraph, H.toHypergraph_vertexSet, H.isUniform_toHypergraph⟩ := rfl

/-- The underlying hypergraph of `equivSpanningUniform r H` is `H.toHypergraph`. -/
@[simp, grind =]
theorem equivSpanningUniform_apply_coe [Fintype V] (r : ℕ) (H : UniformHypergraph r V) :
    (equivSpanningUniform r H : Hypergraph V) = H.toHypergraph := rfl

/-- Hyperedge membership characterization for the inverse of `equivSpanningUniform`. -/
@[simp, grind =]
theorem mem_edges_equivSpanningUniform_symm_iff [Fintype V] {r : ℕ}
    {H : {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.IsUniform r}} {e : Finset V} :
    e ∈ ((equivSpanningUniform r).symm H).edges ↔ (e : Set V) ∈ H.val.edgeSet := by
  simp [equivSpanningUniform, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The inverse of `equivSpanningUniform` preserves hyperedge counts identically. -/
@[simp]
theorem card_edges_equivSpanningUniform_symm [Fintype V] {r : ℕ}
    (H : {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.IsUniform r}) :
    #((equivSpanningUniform r).symm H).edges = H.val.size := by
  rw [← toHypergraph_size, ← equivSpanningUniform_apply_coe r, Equiv.apply_symm_apply]

/-- The inverse of `equivSpanningUniform` preserves vertex degrees identically. -/
@[simp]
theorem card_filter_edges_equivSpanningUniform_symm [Fintype V] [DecidableEq V] {r : ℕ}
    (H : {H : Hypergraph V // H.vertexSet = Set.univ ∧ H.IsUniform r}) (v : V) :
    #(((equivSpanningUniform r).symm H).edges.filter (v ∈ ·)) = H.val.degree v := by
  rw [← toHypergraph_degree_eq_card_filter, ← equivSpanningUniform_apply_coe r,
    Equiv.apply_symm_apply]

end CarrierEquivalence

end TauCeti.UniformHypergraph
