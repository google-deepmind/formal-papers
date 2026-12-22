module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Graph Degeneracy, Elimination Orderings, Acyclicity, and Greedy Colorings

This module develops graph degeneracy on simple graphs (`SimpleGraph V`), including earlier
neighborhoods `earlierNeighborFinset`, degeneracy orderings `IsDegeneracyOrdering` and
`IsDegenerate`, induced-subgraph degeneracy `IsSubgraphDegenerate` on arbitrary vertex types,
their equivalence on finite graphs, the parameter-free degeneracy invariant `degeneracy`, edge
bounds, acyclicity characterizations, greedy `(d + 1)`-colorings, and concrete `[Nontrivial]`
witnesses (`completeGraph (Fin 4)`, `pathGraph 4`, `cycleGraph 4`).

## Main declarations

- `SimpleGraph.earlierNeighborFinset`,
  `SimpleGraph.card_edgeFinset_eq_sum_card_earlierNeighborFinset`,
  `SimpleGraph.IsDegeneracyOrdering`,
  `SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le`,
  `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_one`,
  `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_le`
- `SimpleGraph.IsDegenerate`, `SimpleGraph.Iso.isDegenerate_iff`,
  `SimpleGraph.IsDegenerate.card_edgeFinset_le`
- `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.isSubgraphDegenerate_iff_forall_induce`,
  `SimpleGraph.IsSubgraphDegenerate.mono_graph`, `SimpleGraph.IsSubgraphDegenerate.of_embedding`,
  `SimpleGraph.IsSubgraphDegenerate.induce`, `SimpleGraph.Iso.isSubgraphDegenerate_iff`,
  `SimpleGraph.IsSubgraphDegenerate.card_edgeFinset_induce_le`,
  `SimpleGraph.isSubgraphDegenerate_iff_isDegenerate`
- `SimpleGraph.degeneracy`, `SimpleGraph.isSubgraphDegenerate_card_sub_one_of_finite`,
  `SimpleGraph.isSubgraphDegenerate_degeneracy_of_finite`,
  `SimpleGraph.isDegenerate_degeneracy_of_finite`, `SimpleGraph.degeneracy_le_iff_of_finite`,
  `SimpleGraph.IsSubgraphDegenerate.degeneracy_le`, `SimpleGraph.degeneracy_mono`,
  `SimpleGraph.degeneracy_le_of_embedding`, `SimpleGraph.Iso.degeneracy_eq`,
  `SimpleGraph.minDegree_le_degeneracy`, `SimpleGraph.degeneracy_le_maxDegree`
- `SimpleGraph.isSubgraphDegenerate_zero_iff_eq_bot`, `SimpleGraph.isDegenerate_zero_iff_eq_bot`,
  `SimpleGraph.IsAcyclic.isSubgraphDegenerate_one`,
  `SimpleGraph.isSubgraphDegenerate_one_iff_isAcyclic`, `SimpleGraph.IsAcyclic.isDegenerate_one`,
  `SimpleGraph.IsDegeneracyOrdering.colorable`,
  `SimpleGraph.IsSubgraphDegenerate.colorable_of_finite`,
  `SimpleGraph.IsDegenerate.colorable_of_finite`,
  `SimpleGraph.chromaticNumber_le_degeneracy_add_one`
- `SimpleGraph.degeneracy_witness_completeGraph_fin_four`,
  `SimpleGraph.degeneracy_witness_pathGraph_four`,
  `SimpleGraph.degeneracy_witness_cycleGraph_four`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Earlier Neighborhoods and Degeneracy Orderings -/

section EarlierNeighbors

variable {V W : Type*}

/-- The finset of indices `j < i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)

/-- Definitional expansion of `SimpleGraph.earlierNeighborFinset`. -/
theorem earlierNeighborFinset_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    G.earlierNeighborFinset ord i =
      Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i) := rfl

/-- Membership characterization of `SimpleGraph.earlierNeighborFinset`. -/
@[simp, grind =]
theorem mem_earlierNeighborFinset {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ G.earlierNeighborFinset ord i ↔ j < i ∧ G.Adj (ord j) (ord i) := by
  simp [earlierNeighborFinset]

/-- Coercion of `SimpleGraph.earlierNeighborFinset` to a subset of `Fin n`. -/
theorem coe_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    (G.earlierNeighborFinset ord i : Set (Fin n)) =
      {j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} := by ext j; simp

/-- The cardinality of `G.earlierNeighborFinset ord i` equals the `Set.ncard` of the
corresponding set of earlier adjacent indices. -/
theorem card_earlierNeighborFinset_eq_ncard {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) =
      ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard := by
  rw [← coe_earlierNeighborFinset, Set.ncard_coe_finset]

/-- Every index `i : Fin n` has at most `i.val` earlier neighbors in any ordering `ord`. -/
theorem card_earlierNeighborFinset_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : #(G.earlierNeighborFinset ord i) ≤ i.val := by
  simpa using Finset.card_le_card_of_injOn Fin.val
    (fun _ hj ↦ Finset.mem_range.mpr (mem_earlierNeighborFinset.mp hj).1)
    (fun _ _ _ _ h ↦ Fin.ext h)

/-- Every edge of `G` has a unique larger endpoint under any vertex ordering `ord : Fin n ≃ V`,
so `#G.edgeFinset` equals the sum of the earlier-neighbor counts over all `i : Fin n`. -/
theorem card_edgeFinset_eq_sum_card_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (ord : Fin n ≃ V) :
    #G.edgeFinset = ∑ i : Fin n, #(G.earlierNeighborFinset ord i) := by
  rw [← Finset.card_sigma]; symm
  refine Finset.card_bij (fun p _ ↦ s(ord p.2, ord p.1))
    (fun p hp ↦ mem_edgeFinset.mpr (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp).2).2)
    ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.2 < p₁.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₁).2).1
    have hlt₂ : p₂.2 < p₂.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₂).2).1
    rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h21, h12⟩
    · exact Sigma.ext (ord.injective h1) (heq_of_eq (ord.injective h2))
    · exact (lt_asymm (ord.injective h21 ▸ hlt₁) (ord.injective h12 ▸ hlt₂)).elim
  · intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | mk u v =>
      rw [mem_edgeSet] at he
      set a : Fin n := ord.symm u; set b : Fin n := ord.symm v
      rcases lt_or_gt_of_ne (fun h ↦ he.ne (ord.symm.injective h)) with hlt | hlt
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he⟩⟩, by simp [a, b]⟩
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he.symm⟩⟩,
          by simp [a, b, Sym2.eq_swap]⟩

/-- A vertex ordering `ord : Fin n ≃ V` is a *`d`-degeneracy ordering* of `G` if every vertex
`ord i` has at most `d` neighbors `ord j` with `j < i`. -/
def IsDegeneracyOrdering (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsDegeneracyOrdering`. -/
theorem isDegeneracyOrdering_def (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    G.IsDegeneracyOrdering d ord =
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsDegeneracyOrdering`. -/
@[simp, grind =]
theorem isDegeneracyOrdering_iff {G : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsDegeneracyOrdering` via `earlierNeighborFinset`. -/
theorem isDegeneracyOrdering_iff_card_earlierNeighborFinset_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔ ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d := by
  simp only [isDegeneracyOrdering_iff, card_earlierNeighborFinset_eq_ncard]

/-- Degeneracy orderings are monotone in the degeneracy bound `d`. -/
theorem IsDegeneracyOrdering.mono {G : SimpleGraph V} {d₁ d₂ n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d₁ ord) (hle : d₁ ≤ d₂) : G.IsDegeneracyOrdering d₂ ord :=
  fun i ↦ (h i).trans hle

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegeneracyOrdering`. -/
theorem IsDegeneracyOrdering.mono_graph {G H : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) (hHG : H ≤ G) : H.IsDegeneracyOrdering d ord := by
  intro i
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h i)
  exact fun _ hj ↦ ⟨hj.1, hHG hj.2⟩

/-- Graph isomorphisms transport degeneracy orderings. -/
theorem Iso.isDegeneracyOrdering_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d n : ℕ} {ord : Fin n ≃ V} :
    H.IsDegeneracyOrdering d (ord.trans e.toEquiv) ↔ G.IsDegeneracyOrdering d ord := by
  simp only [SimpleGraph.isDegeneracyOrdering_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    e.map_adj_iff]

/-- Every vertex ordering of the edgeless graph `⊥` is a `d`-degeneracy ordering. -/
theorem isDegeneracyOrdering_bot {n : ℕ} (d : ℕ) (ord : Fin n ≃ V) :
    (⊥ : SimpleGraph V).IsDegeneracyOrdering d ord := fun _ ↦ by simp

/-- Every vertex ordering on a subsingleton vertex type is a `d`-degeneracy ordering. -/
theorem IsDegeneracyOrdering.of_subsingleton [Subsingleton V] {G : SimpleGraph V} {n : ℕ}
    (d : ℕ) (ord : Fin n ≃ V) : G.IsDegeneracyOrdering d ord := by
  intro i
  have hempty : ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)) = ∅ := by
    ext j; simp [Subsingleton.elim (ord j) (ord i)]
  simp [hempty]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) := by
  classical
  have hcard : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Nat.eq_zero_of_le_zero (G.card_earlierNeighborFinset_le ord 0), zero_add]
    calc ∑ i : Fin m, #(G.earlierNeighborFinset ord i.succ)
        ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun i _ ↦ hord i.succ
      _ = d * m := by simp [mul_comm]
      _ = d * (Fintype.card V - 1) := by rw [← hcard, Nat.add_sub_cancel]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  h.card_edgeFinset_le_mul_sub_one.trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

/-- A simple graph `G` is *`d`-degenerate* if there exists a `d`-degeneracy ordering
`ord : Fin (Nat.card V) ≃ V` of its vertices. -/
def IsDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord

/-- Definitional expansion of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDegenerate d = ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := rfl

/-- Logical characterization of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := Iff.rfl

/-- `G.IsDegenerate d` holds if and only if there exist `n : ℕ` and a `d`-degeneracy ordering
`ord : Fin n ≃ V`. -/
theorem isDegenerate_iff_exists_equiv_fin {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsDegeneracyOrdering d ord := by
  refine ⟨fun ⟨ord, hord⟩ ↦ ⟨Nat.card V, ord, hord⟩, fun ⟨n, ord, hord⟩ ↦ ?_⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have heq : ({j : Fin (Nat.card V) | j < i ∧ G.Adj (e j) (e i)} : Set (Fin (Nat.card V))) =
      (Fin.castOrderIso hcard).symm '' ({j : Fin n | j < Fin.castOrderIso hcard i ∧
        G.Adj (ord j) (ord (Fin.castOrderIso hcard i))} : Set (Fin n)) := by
    ext j
    refine ⟨fun hj ↦ ⟨Fin.castOrderIso hcard j,
      ⟨(Fin.castOrderIso hcard).lt_iff_lt.mpr hj.1, hj.2⟩, by simp⟩, ?_⟩
    rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
    exact ⟨(Fin.castOrderIso hcard).lt_iff_lt.mp (by simpa using hklt), by simpa [e] using hkadj⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castOrderIso hcard).symm.injective]
  exact hord (Fin.castOrderIso hcard i)

/-- `SimpleGraph.IsDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsDegenerate d₂ :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono hle⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegenerate`. -/
theorem IsDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) (hHG : H ≤ G) : H.IsDegenerate d :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono_graph hHG⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsDegenerate`. -/
theorem Iso.isDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsDegenerate d ↔ H.IsDegenerate d := by
  rw [isDegenerate_iff_exists_equiv_fin, isDegenerate_iff_exists_equiv_fin]
  exact ⟨fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.toEquiv, e.isDegeneracyOrdering_iff.mpr hord⟩,
    fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.symm.toEquiv, e.symm.isDegeneracyOrdering_iff.mpr hord⟩⟩

/-- Every finite edgeless graph `⊥` is `d`-degenerate for every `d : ℕ`. -/
theorem isDegenerate_bot [Finite V] (d : ℕ) : (⊥ : SimpleGraph V).IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, isDegeneracyOrdering_bot d _⟩

/-- Every graph on a subsingleton vertex type is `d`-degenerate for every `d : ℕ`. -/
theorem IsDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, IsDegeneracyOrdering.of_subsingleton d _⟩

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegenerate.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le_mul_sub_one

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegenerate.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le

end EarlierNeighbors

/-! ### Subgraph Degeneracy and Equivalence on Finite Graphs -/

section SubgraphDegeneracy

variable {V W : Type*}

/-- A simple graph `G` on an arbitrary vertex type `V` is *`d`-subgraph-degenerate* if every
nonempty finite subset `S ⊆ V` contains a vertex with at most `d` neighbors in `S`. -/
def IsSubgraphDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsSubgraphDegenerate`. -/
theorem isSubgraphDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsSubgraphDegenerate d =
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphDegenerate`. -/
@[simp, grind =]
theorem isSubgraphDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := Iff.rfl

private lemma ncard_induce_neighborSet_eq (G : SimpleGraph V) (S : Set V) (v : S) :
    ((G.induce S).neighborSet v).ncard = {w ∈ S | G.Adj v.val w}.ncard := by
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.val w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via degrees in induced subgraphs on
nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ∃ v : (S : Set V), (G.induce (S : Set V)).degree v ≤ d := by
  constructor
  · intro h S hS
    obtain ⟨v, hv, hcard⟩ := h (S : Set V) S.finite_toSet hS
    exact ⟨⟨v, hv⟩, by rwa [← ncard_neighborSet, ncard_induce_neighborSet_eq]⟩
  · intro h S hSfin hSne
    classical
    obtain ⟨v, hv⟩ := h hSfin.toFinset (by simpa using hSne)
    rw [← ncard_neighborSet, ncard_induce_neighborSet_eq] at hv
    exact ⟨v.val, by simpa using v.property, by simpa using hv⟩

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via `SimpleGraph.minDegree` of induced
subgraphs on nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).minDegree ≤ d := by
  rw [isSubgraphDegenerate_iff_forall_induce]
  refine forall₂_congr fun S hS ↦ ?_
  have : Nonempty (S : Set V) := hS.coe_sort
  refine ⟨fun ⟨v, hv⟩ ↦ ((G.induce (S : Set V)).minDegree_le_degree v).trans hv, fun hmin ↦ ?_⟩
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  exact ⟨v, hv ▸ hmin⟩

/-- `SimpleGraph.IsSubgraphDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsSubgraphDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsSubgraphDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsSubgraphDegenerate d₂ := fun S hf hn ↦
  let ⟨v, hv, hc⟩ := h S hf hn; ⟨v, hv, hc.trans hle⟩

/-- Pulling back along any injective graph homomorphism preserves
`SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H →g G) (hf : Function.Injective f) :
    H.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  obtain ⟨_, ⟨v, hvS, rfl⟩, hcard⟩ := h (f '' S) (hSfin.image f) (hSne.image f)
  have hsub : f '' {w ∈ S | H.Adj v w} ⊆ {w ∈ f '' S | G.Adj (f v) w} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, f.map_adj hadj⟩
  refine ⟨v, hvS, ?_⟩
  calc {w ∈ S | H.Adj v w}.ncard
      = (f '' {w ∈ S | H.Adj v w}).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ {w ∈ f '' S | G.Adj (f v) w}.ncard :=
        Set.ncard_le_ncard hsub ((hSfin.image f).subset fun _ hw ↦ hw.1)
    _ ≤ d := hcard

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (hHG : H ≤ G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective (Hom.ofLE hHG) Function.injective_id

/-- Induced embeddings preserve `SimpleGraph.IsSubgraphDegenerate` contravariantly. -/
theorem IsSubgraphDegenerate.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H ↪g G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph of a `d`-subgraph-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.induce {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (T : Set V) : (G.induce T).IsSubgraphDegenerate d :=
  h.of_embedding (Embedding.induce T)

/-- Graph isomorphisms preserve `SimpleGraph.IsSubgraphDegenerate`. -/
theorem Iso.isSubgraphDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ H.IsSubgraphDegenerate d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The edgeless graph `⊥` is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem isSubgraphDegenerate_bot (d : ℕ) : (⊥ : SimpleGraph V).IsSubgraphDegenerate d :=
  fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv, by simp⟩

/-- Every graph on a subsingleton vertex type is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem IsSubgraphDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsSubgraphDegenerate d := by
  intro S _ ⟨v, hv⟩
  have hempty : {w ∈ S | G.Adj v w} = ∅ := by ext w; simp [Subsingleton.elim v w]
  exact ⟨v, hv, by simp [hempty]⟩

/-- Every finite graph is `G.maxDegree`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSubgraphDegenerate G.maxDegree := by
  intro S _ ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  calc {w ∈ S | G.Adj v w}.ncard
      ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
    _ = G.degree v := ncard_neighborSet G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- Any graph admitting a `d`-degeneracy ordering is `d`-subgraph-degenerate. -/
theorem IsDegeneracyOrdering.isSubgraphDegenerate {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) : G.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  classical
  let T : Finset (Fin n) := hSfin.toFinset.image ord.symm
  have hTne : T.Nonempty := (by simpa using hSne : hSfin.toFinset.Nonempty).image ord.symm
  let imax : Fin n := T.max' hTne
  obtain ⟨v, hvS', hv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
  have hord_imax : ord imax = v := by
    have : ord (ord.symm v) = v := ord.apply_symm_apply v
    rwa [hv_eq] at this
  refine ⟨v, hSfin.mem_toFinset.mp hvS', ?_⟩
  have hsub : ord.symm '' {w ∈ S | G.Adj v w} ⊆
      {j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    have hle : ord.symm w ≤ imax :=
      Finset.le_max' T _ (Finset.mem_image_of_mem ord.symm (hSfin.mem_toFinset.mpr hwS))
    have hne : ord.symm w ≠ imax := fun heq ↦ hadj.ne' (by simpa [hord_imax] using congrArg ord heq)
    exact ⟨lt_of_le_of_ne hle hne, by simpa [hord_imax] using hadj.symm⟩
  calc {w ∈ S | G.Adj v w}.ncard
      = (ord.symm '' {w ∈ S | G.Adj v w}).ncard :=
        (Set.ncard_image_of_injective _ ord.symm.injective).symm
    _ ≤ ({j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ d := h imax

/-- Every `d`-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsDegenerate.isSubgraphDegenerate {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.IsSubgraphDegenerate d :=
  let ⟨_, hord⟩ := h; hord.isSubgraphDegenerate

private lemma exists_isDegeneracyOrdering_induce_finset {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) _, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro S hS
    classical
    obtain ⟨v, hvS, hdeg⟩ := h (S : Set V) S.finite_toSet (Finset.card_pos.mp (by omega))
    have hvFin : v ∈ S := hvS
    let S' : Finset V := S.erase v
    obtain ⟨ord', hord'⟩ := ih S' (by rw [Finset.card_erase_of_mem hvFin, hS]; omega)
    let f : Fin (m + 1) → (S : Set V) :=
      Fin.lastCases ⟨v, hvFin⟩ fun k ↦ ⟨(ord' k).val, Finset.mem_of_mem_erase (ord' k).property⟩
    have hf_last : f (Fin.last m) = ⟨v, hvFin⟩ := Fin.lastCases_last
    have hf_cast : ∀ k : Fin m, (f k.castSucc).val = (ord' k).val := fun k ↦ by simp [f]
    have hf_inj : Function.Injective f := by
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
        exact ((Finset.mem_erase.mp (ord' k₂).property).1
          (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq.symm)).elim
      · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
        · exact ((Finset.mem_erase.mp (ord' k₁).property).1
            (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq)).elim
        · exact congrArg Fin.castSucc <| ord'.injective <|
            Subtype.ext (by simpa [hf_cast] using congrArg Subtype.val heq)
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hwS⟩
      by_cases hwv : w = v
      · exact ⟨Fin.last m, by rw [hf_last]; exact Subtype.ext hwv.symm⟩
      · have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hwS⟩
        refine ⟨Fin.castSucc (ord'.symm ⟨w, hwS'⟩), Subtype.ext ?_⟩
        rw [hf_cast]
        exact congrArg Subtype.val (ord'.apply_symm_apply ⟨w, hwS'⟩)
    let ord : Fin (m + 1) ≃ (S : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord_last : (ord (Fin.last m)).val = v := by change (f (Fin.last m)).val = v; rw [hf_last]
    have hord_cast : ∀ k : Fin m, (ord k.castSucc).val = (ord' k).val := hf_cast
    refine ⟨ord, Fin.lastCases ?_ (fun k ↦ ?_)⟩
    · have hsub :
          (fun j : Fin (m + 1) ↦ (ord j).val) ''
            ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))) ⊆
          {w ∈ (S : Set V) | G.Adj v w} := by
        rintro _ ⟨j, ⟨_, hadj⟩, rfl⟩
        exact ⟨(ord j).property, (hord_last ▸ hadj : G.Adj (ord j).val v).symm⟩
      calc ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))).ncard
          = ((fun j : Fin (m + 1) ↦ (ord j).val) ''
              ({j : Fin (m + 1) | j < Fin.last m ∧
                (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1)))).ncard
            := (Set.ncard_image_of_injective _ (Subtype.val_injective.comp ord.injective)).symm
        _ ≤ {w ∈ (S : Set V) | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ hw ↦ hw.1)
        _ ≤ d := hdeg
    · have heq :
          ({j : Fin (m + 1) | j < Fin.castSucc k ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.castSucc k))} : Set (Fin (m + 1))) =
            Fin.castSucc ''
              ({j : Fin m | j < k ∧
                (G.induce (S' : Set V)).Adj (ord' j) (ord' k)} : Set (Fin m)) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.castSucc_ne_last, and_false,
            exists_false, iff_false, not_and]
          exact fun hlt _ ↦ (not_lt_of_ge (Fin.le_last k.castSucc)) hlt
        · refine ⟨fun ⟨hjlt, hadj⟩ ↦ ⟨j', ⟨Fin.castSucc_lt_castSucc_iff.mp hjlt, ?_⟩, rfl⟩, ?_⟩
          · change G.Adj (ord' j').val (ord' k).val
            rw [← hord_cast j', ← hord_cast k]; exact hadj
          · rintro ⟨j'', ⟨hjlt, hadj⟩, heq'⟩
            obtain rfl : j'' = j' := Fin.castSucc_injective m heq'
            refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, ?_⟩
            change G.Adj (ord j''.castSucc).val (ord k.castSucc).val
            rw [hord_cast j'', hord_cast k]; exact hadj
      rw [heq, Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]
      exact hord' k

/-- On a finite vertex type, every `d`-subgraph-degenerate graph admits a `d`-degeneracy
ordering. -/
theorem IsSubgraphDegenerate.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ord, hord⟩ :=
    exists_isDegeneracyOrdering_induce_finset h (Fintype.card V) Finset.univ Finset.card_univ
  rw [isDegenerate_iff_exists_equiv_fin]
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]; exact G.induceUnivIso
  exact ⟨Fintype.card V, ord.trans hiso.toEquiv, hiso.isDegeneracyOrdering_iff.mpr hord⟩

/-- On a finite vertex type, `d`-subgraph-degeneracy is equivalent to `d`-degeneracy. -/
theorem isSubgraphDegenerate_iff_isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ G.IsDegenerate d :=
  ⟨IsSubgraphDegenerate.isDegenerate, IsDegenerate.isSubgraphDegenerate⟩

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * (S.card - 1)` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le_mul_sub_one {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * (S.card - 1) := by
  simpa [Fintype.card_coe] using (h.induce (S : Set V)).isDegenerate.card_edgeFinset_le_mul_sub_one

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * S.card` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * S.card :=
  (h.card_edgeFinset_induce_le_mul_sub_one S).trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

end SubgraphDegeneracy

/-! ### The Degeneracy Invariant -/

section DegeneracyInvariant

variable {V W : Type*}

/-- The *degeneracy* of a simple graph `G`, defined as the least `d : ℕ` such that `G` is
`d`-subgraph-degenerate (defaulting to `0` via `sInf ∅` only on infinite non-degenerate graphs). -/
noncomputable def degeneracy (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | G.IsSubgraphDegenerate d}

/-- Definitional expansion of `SimpleGraph.degeneracy`. -/
theorem degeneracy_def (G : SimpleGraph V) :
    G.degeneracy = sInf {d : ℕ | G.IsSubgraphDegenerate d} := rfl

/-- Every finite graph `G` on `V` is `(Nat.card V - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_card_sub_one_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsSubgraphDegenerate (Nat.card V - 1) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hle : G.maxDegree ≤ Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card]
    cases isEmpty_or_nonempty V
    · simp
    · exact Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
  exact G.isSubgraphDegenerate_maxDegree.mono hle

/-- If `G` is `d`-subgraph-degenerate, then `G.degeneracy ≤ d` (for arbitrary `V`). -/
theorem IsSubgraphDegenerate.degeneracy_le {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.degeneracy ≤ d :=
  Nat.sInf_le h

/-- On a finite vertex type, `G.degeneracy ≤ Nat.card V - 1`. -/
theorem degeneracy_le_card_sub_one_of_finite [Finite V] (G : SimpleGraph V) :
    G.degeneracy ≤ Nat.card V - 1 :=
  G.isSubgraphDegenerate_card_sub_one_of_finite.degeneracy_le

/-- Every finite graph `G` attains its degeneracy: `G` is `G.degeneracy`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_degeneracy_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsSubgraphDegenerate G.degeneracy :=
  Nat.sInf_mem (s := {d : ℕ | G.IsSubgraphDegenerate d})
    ⟨Nat.card V - 1, G.isSubgraphDegenerate_card_sub_one_of_finite⟩

/-- Every finite graph `G` admits a `G.degeneracy`-degeneracy ordering. -/
theorem isDegenerate_degeneracy_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsDegenerate G.degeneracy :=
  G.isSubgraphDegenerate_degeneracy_of_finite.isDegenerate

/-- On a finite vertex type, `G.degeneracy ≤ d` if and only if `G` is `d`-subgraph-degenerate. -/
theorem degeneracy_le_iff_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.degeneracy ≤ d ↔ G.IsSubgraphDegenerate d :=
  ⟨fun h ↦ G.isSubgraphDegenerate_degeneracy_of_finite.mono h, IsSubgraphDegenerate.degeneracy_le⟩

/-- On a finite vertex type, degeneracy is monotone under spanning subgraphs. -/
theorem degeneracy_mono [Finite V] {G H : SimpleGraph V} (h : H ≤ G) :
    H.degeneracy ≤ G.degeneracy :=
  (G.isSubgraphDegenerate_degeneracy_of_finite.mono_graph h).degeneracy_le

/-- If `f : G ↪g H` embeds `G` into a finite graph `H`, then `G.degeneracy ≤ H.degeneracy`. -/
theorem degeneracy_le_of_embedding [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.degeneracy ≤ H.degeneracy :=
  (H.isSubgraphDegenerate_degeneracy_of_finite.of_embedding f).degeneracy_le

/-- Graph isomorphisms preserve `SimpleGraph.degeneracy` on arbitrary vertex types. -/
theorem Iso.degeneracy_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.degeneracy = H.degeneracy := by
  simp only [degeneracy]
  congr 1; ext d; exact e.isSubgraphDegenerate_iff

/-- For every finite graph `G`, `G.minDegree ≤ G.degeneracy`. -/
theorem minDegree_le_degeneracy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.degeneracy := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨v, _, hcard⟩ :=
      G.isSubgraphDegenerate_degeneracy_of_finite Set.univ Set.finite_univ Set.univ_nonempty
    exact (G.minDegree_le_degree v).trans
      (by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard)

/-- For every finite graph `G`, `G.degeneracy ≤ G.maxDegree`. -/
theorem degeneracy_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degeneracy ≤ G.maxDegree :=
  G.isSubgraphDegenerate_maxDegree.degeneracy_le

/-- The edgeless graph `⊥` has degeneracy `0`. -/
@[simp]
theorem degeneracy_bot : (⊥ : SimpleGraph V).degeneracy = 0 :=
  Nat.eq_zero_of_le_zero (isSubgraphDegenerate_bot 0).degeneracy_le

/-- On a finite vertex type `V`, the complete graph `⊤` has degeneracy `Nat.card V - 1`. -/
theorem degeneracy_top_of_finite [Finite V] : (⊤ : SimpleGraph V).degeneracy = Nat.card V - 1 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  refine le_antisymm (degeneracy_le_card_sub_one_of_finite (⊤ : SimpleGraph V)) ?_
  rw [← Fintype.card_eq_nat_card, ← minDegree_top]
  exact minDegree_le_degeneracy (⊤ : SimpleGraph V)

end DegeneracyInvariant

/-! ### Structural Bridges: Edgelessness, Acyclicity, and Greedy Coloring -/

section StructuralBridges

variable {V : Type*}

/-- A graph `G` on an arbitrary vertex type is `0`-subgraph-degenerate if and only if `G = ⊥`. -/
theorem isSubgraphDegenerate_zero_iff_eq_bot {G : SimpleGraph V} :
    G.IsSubgraphDegenerate 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_,
    fun h ↦ h ▸ isSubgraphDegenerate_bot 0⟩
  obtain ⟨x, hx, hcard⟩ :=
    h {u, v} ((Set.finite_singleton v).insert u) (Set.insert_nonempty u {v})
  have hfin : ({w ∈ ({u, v} : Set V) | G.Adj x w}).Finite :=
    ((Set.finite_singleton v).insert u).subset fun _ hw ↦ hw.1
  have hpos : 0 < ({w ∈ ({u, v} : Set V) | G.Adj x w}).ncard := (Set.ncard_pos hfin).mpr <| by
    rcases Set.mem_insert_iff.mp hx with hxu | hxv
    · rw [hxu]; exact ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), hadj⟩
    · rw [Set.mem_singleton_iff.mp hxv]; exact ⟨u, Set.mem_insert u {v}, hadj.symm⟩
  omega

/-- On a finite vertex type, `G` is `0`-degenerate if and only if `G = ⊥`. -/
theorem isDegenerate_zero_iff_eq_bot [Finite V] {G : SimpleGraph V} :
    G.IsDegenerate 0 ↔ G = ⊥ :=
  isSubgraphDegenerate_iff_isDegenerate.symm.trans isSubgraphDegenerate_zero_iff_eq_bot

/-- On a finite vertex type, `G.degeneracy = 0` if and only if `G = ⊥`. -/
theorem degeneracy_eq_zero_iff_of_finite [Finite V] {G : SimpleGraph V} :
    G.degeneracy = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, degeneracy_le_iff_of_finite, isSubgraphDegenerate_zero_iff_eq_bot]

/-- Every acyclic graph (forest) on an arbitrary vertex type is `1`-subgraph-degenerate. -/
theorem IsAcyclic.isSubgraphDegenerate_one {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsSubgraphDegenerate 1 := by
  intro S hSfin hSne
  have : Fintype S := hSfin.fintype
  have : Nonempty S := hSne.to_subtype
  classical
  obtain ⟨v, hv⟩ := (hG.induce S).exists_degree_le_one
  rw [← ncard_neighborSet, ncard_induce_neighborSet_eq] at hv
  exact ⟨v.val, v.property, hv⟩

/-- A simple graph on an arbitrary vertex type is `1`-subgraph-degenerate if and only if it is
acyclic. -/
theorem isSubgraphDegenerate_one_iff_isAcyclic {G : SimpleGraph V} :
    G.IsSubgraphDegenerate 1 ↔ G.IsAcyclic := by
  refine ⟨fun h v c hc ↦ ?_, IsAcyclic.isSubgraphDegenerate_one⟩
  classical
  let S : Set V := {w | w ∈ c.support}
  have hSfin : S.Finite := c.support.finite_toSet
  obtain ⟨w, hw, hcard⟩ := h S hSfin ⟨v, c.start_mem_support⟩
  let c' : G.Walk w w := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hsub : ({c'.snd, c'.penultimate} : Set V) ⊆ {u ∈ S | G.Adj w u} := by
    intro u hu
    rcases hu with rfl | rfl
    · exact ⟨(c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1), c'.adj_snd hc'.not_nil⟩
    · exact ⟨(c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support (c'.length - 1)),
        (c'.adj_penultimate hc'.not_nil).symm⟩
  have htwo : 2 ≤ {u ∈ S | G.Adj w u}.ncard := by
    rw [← Set.ncard_pair hc'.snd_ne_penultimate]
    exact Set.ncard_le_ncard hsub (hSfin.subset fun _ hu ↦ hu.1)
  omega

/-- Every finite acyclic graph is `1`-degenerate. -/
theorem IsAcyclic.isDegenerate_one [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsDegenerate 1 :=
  hG.isSubgraphDegenerate_one.isDegenerate

/-- On a finite vertex type, `G` is `1`-degenerate if and only if `G` is acyclic. -/
theorem isDegenerate_one_iff_isAcyclic [Finite V] {G : SimpleGraph V} :
    G.IsDegenerate 1 ↔ G.IsAcyclic :=
  isSubgraphDegenerate_iff_isDegenerate.symm.trans isSubgraphDegenerate_one_iff_isAcyclic

/-- Every acyclic graph (on an arbitrary vertex type) has degeneracy at most `1`. -/
theorem IsAcyclic.degeneracy_le_one {G : SimpleGraph V} (hG : G.IsAcyclic) : G.degeneracy ≤ 1 :=
  hG.isSubgraphDegenerate_one.degeneracy_le

/-- On a finite vertex type, `G.degeneracy ≤ 1` if and only if `G` is acyclic. -/
theorem degeneracy_le_one_iff_isAcyclic [Finite V] {G : SimpleGraph V} :
    G.degeneracy ≤ 1 ↔ G.IsAcyclic :=
  degeneracy_le_iff_of_finite.trans isSubgraphDegenerate_one_iff_isAcyclic

/-- Greedy coloring along a `d`-degeneracy ordering: any graph admitting a `d`-degeneracy ordering
is `(d + 1)`-colorable. -/
theorem IsDegeneracyOrdering.colorable {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := ord.symm.isEmpty
    exact Colorable.of_isEmpty (d + 1)
  | succ m ih =>
    classical
    let v_last : V := ord (Fin.last m)
    let S : Set V := {w : V | w ≠ v_last}
    let f : Fin m → S := fun k ↦
      ⟨ord k.castSucc, fun heq ↦ Fin.castSucc_ne_last k (ord.injective heq)⟩
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.castSucc_injective m (ord.injective (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hne : ord.symm w ≠ Fin.last m := fun heq ↦ hw (by simp [v_last, ← heq])
      exact ⟨(ord.symm w).castPred hne, Subtype.ext (by simp [f])⟩
    let ord' : Fin m ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord'_val : ∀ k : Fin m, (ord' k).val = ord k.castSucc := fun _ ↦ rfl
    have hord' : (G.induce S).IsDegeneracyOrdering d ord' := by
      intro k
      have hsub :
          Fin.castSucc '' ({j : Fin m | j < k ∧
            (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)) ⊆
          {j : Fin (m + 1) | j < k.castSucc ∧ G.Adj (ord j) (ord k.castSucc)} := by
        rintro _ ⟨_, ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, hadj⟩
      calc ({j : Fin m | j < k ∧ (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)).ncard
          = (Fin.castSucc '' ({j : Fin m | j < k ∧
              (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m))).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ ({j : Fin (m + 1) | j < k.castSucc ∧
              G.Adj (ord j) (ord k.castSucc)} : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := h k.castSucc
    obtain ⟨C'⟩ := ih hord'
    let nbrs : Finset (Fin m) := Finset.univ.filter fun k ↦ G.Adj (ord k.castSucc) v_last
    have hnbrs_le : #nbrs ≤ d := by
      have hsub : nbrs.image Fin.castSucc ⊆ G.earlierNeighborFinset ord (Fin.last m) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact mem_earlierNeighborFinset.mpr ⟨Fin.castSucc_lt_last k, (Finset.mem_filter.mp hk).2⟩
      calc #nbrs = #(nbrs.image Fin.castSucc) :=
            (Finset.card_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ #(G.earlierNeighborFinset ord (Fin.last m)) := Finset.card_le_card hsub
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h (Fin.last m)
    let used : Finset (Fin (d + 1)) := nbrs.image fun k ↦ C' (ord' k)
    have hlt : #used < #(Finset.univ : Finset (Fin (d + 1))) := by
      calc #used ≤ #nbrs := Finset.card_image_le
        _ ≤ d := hnbrs_le
        _ < d + 1 := Nat.lt_succ_self d
        _ = #(Finset.univ : Finset (Fin (d + 1))) := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ {x : V} (hx : x ≠ v_last), G.Adj x v_last → C' ⟨x, hx⟩ ≠ c₀ := by
      intro x hx hadj hcol
      let k : Fin m := ord'.symm ⟨x, hx⟩
      have hxk : ord k.castSucc = x := by
        rw [← hord'_val k]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
      have hk_mem : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk.symm ▸ hadj⟩
      exact hc₀ (Finset.mem_image.mpr ⟨k, hk_mem, by simpa [k] using hcol⟩)
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v_last then c₀ else C' ⟨v, hv⟩) ?_⟩
    intro u w hadj
    by_cases hu : u = v_last <;> by_cases hw : w = v_last
    · subst hu; subst hw; exact (G.loopless.irrefl _ hadj).elim
    · simp only [hu, hw, ↓reduceDIte]; exact (havoid hw (hu ▸ hadj).symm).symm
    · simp only [hu, hw, ↓reduceDIte]; exact havoid hu (hw ▸ hadj)
    · simp only [hu, hw, ↓reduceDIte]; exact C'.valid hadj

/-- Every `d`-degenerate graph is `(d + 1)`-colorable. -/
theorem IsDegenerate.colorable_of_finite {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.Colorable (d + 1) :=
  let ⟨_, hord⟩ := h; hord.colorable

/-- Every finite `d`-subgraph-degenerate graph is `(d + 1)`-colorable. -/
theorem IsSubgraphDegenerate.colorable_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.Colorable (d + 1) :=
  h.isDegenerate.colorable_of_finite

/-- For every finite simple graph `G`, `G.chromaticNumber ≤ G.degeneracy + 1`. -/
theorem chromaticNumber_le_degeneracy_add_one [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.degeneracy + 1 := by
  simpa [Nat.cast_add] using
    G.isSubgraphDegenerate_degeneracy_of_finite.colorable_of_finite.chromaticNumber_le

end StructuralBridges

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Complete graph witness `completeGraph (Fin 4)` ($K_4$): degeneracy equals `3`, `K_4` is
`3`-degenerate but not `2`-degenerate, and the greedy coloring bound is tight (`χ(K_4) = 4`). -/
theorem degeneracy_witness_completeGraph_fin_four :
    (completeGraph (Fin 4)).degeneracy = 3 ∧
    (completeGraph (Fin 4)).IsDegenerate 3 ∧
    ¬ (completeGraph (Fin 4)).IsDegenerate 2 ∧
    (completeGraph (Fin 4)).chromaticNumber = (completeGraph (Fin 4)).degeneracy + 1 := by
  have hdeg : (completeGraph (Fin 4)).degeneracy = 3 := by
    simpa [completeGraph] using (degeneracy_top_of_finite (V := Fin 4))
  refine ⟨hdeg, hdeg ▸ (completeGraph (Fin 4)).isDegenerate_degeneracy_of_finite, fun h2 ↦ ?_, ?_⟩
  · have hle : (completeGraph (Fin 4)).degeneracy ≤ 2 := h2.isSubgraphDegenerate.degeneracy_le
    omega
  · rw [hdeg, chromaticNumber_top]; simp only [Fintype.card_fin, Nat.cast_ofNat]; rfl

/-- Path graph witness `pathGraph 4` ($P_4$): acyclic, degeneracy equals `1`, `1`-degenerate but
not `0`-degenerate, and the greedy coloring bound is tight (`χ(P_4) = 2`). -/
theorem degeneracy_witness_pathGraph_four :
    (pathGraph 4).IsAcyclic ∧
    (pathGraph 4).degeneracy = 1 ∧
    (pathGraph 4).IsDegenerate 1 ∧
    ¬ (pathGraph 4).IsDegenerate 0 ∧
    (pathGraph 4).chromaticNumber = (pathGraph 4).degeneracy + 1 := by
  have hacyc : (pathGraph 4).IsAcyclic := isAcyclic_pathGraph 4
  have hne : pathGraph 4 ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    rwa [hbot] at hadj
  have hdeg_le : (pathGraph 4).degeneracy ≤ 1 := hacyc.degeneracy_le_one
  have hdeg_ne : (pathGraph 4).degeneracy ≠ 0 := mt degeneracy_eq_zero_iff_of_finite.mp hne
  have hdeg : (pathGraph 4).degeneracy = 1 := by omega
  refine ⟨hacyc, hdeg, hacyc.isDegenerate_one, mt isDegenerate_zero_iff_eq_bot.mp hne, ?_⟩
  rw [hdeg, chromaticNumber_pathGraph 4 (by omega)]; rfl

/-- Cycle graph witness `cycleGraph 4` ($C_4$): non-acyclic, degeneracy equals `2`, `2`-degenerate
but not `1`-degenerate, and exhibits a strict gap in the greedy coloring bound
(`χ(C_4) = 2 < 3 = d(C_4) + 1`). -/
theorem degeneracy_witness_cycleGraph_four :
    ¬ (cycleGraph 4).IsAcyclic ∧
    (cycleGraph 4).degeneracy = 2 ∧
    (cycleGraph 4).IsDegenerate 2 ∧
    ¬ (cycleGraph 4).IsDegenerate 1 ∧
    (cycleGraph 4).chromaticNumber < (cycleGraph 4).degeneracy + 1 := by
  have hnot_acyc : ¬ (cycleGraph 4).IsAcyclic :=
    fun h ↦ h (cycleGraph.cycle 1) cycleGraph.isCycle_cycle
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hdeg : (cycleGraph 4).degeneracy = 2 := le_antisymm
    ((degeneracy_le_maxDegree (cycleGraph 4)).trans hreg.maxDegree_eq.le)
    (hreg.minDegree_eq.symm.le.trans (minDegree_le_degeneracy (cycleGraph 4)))
  refine ⟨hnot_acyc, hdeg, hdeg ▸ (cycleGraph 4).isDegenerate_degeneracy_of_finite,
    mt isDegenerate_one_iff_isAcyclic.mp hnot_acyc, ?_⟩
  rw [hdeg, chromaticNumber_cycleGraph_of_even 4 (by omega) ⟨2, rfl⟩]
  exact_mod_cast (by omega : 2 < 2 + 1)

/-- Non-vacuity witness on `Fin 4`: `pathGraph 4` is non-edgeless and admits a `1`-degeneracy
ordering (the identity ordering). -/
theorem exists_nontrivial_isDegeneracyOrdering :
    ∃ (G : SimpleGraph (Fin 4)) (ord : Fin 4 ≃ Fin 4),
      G.IsDegeneracyOrdering 1 ord ∧ G ≠ ⊥ := by
  refine ⟨pathGraph 4, Equiv.refl (Fin 4), ?_, fun hbot ↦ by
    have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    rwa [hbot] at hadj⟩
  rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  intro i; fin_cases i <;> decide

/-- Non-tautology witness on `Fin 4`: `cycleGraph 4` fails `IsDegeneracyOrdering 1` under the
identity ordering (vertex `3` has two earlier neighbors, `0` and `2`). -/
theorem exists_nontrivial_not_isDegeneracyOrdering :
    ∃ (G : SimpleGraph (Fin 4)) (ord : Fin 4 ≃ Fin 4), ¬ G.IsDegeneracyOrdering 1 ord := by
  refine ⟨cycleGraph 4, Equiv.refl (Fin 4), fun h ↦ ?_⟩
  have h3 := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h 3
  have hval : #((cycleGraph 4).earlierNeighborFinset (Equiv.refl (Fin 4)) 3) = 2 := by decide
  omega

end Witnesses

end SimpleGraph
