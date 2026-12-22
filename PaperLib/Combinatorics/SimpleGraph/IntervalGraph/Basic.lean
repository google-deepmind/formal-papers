module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Interval Graphs, Order-Connected Representations, and Asteroidal Triples

This module develops the foundational structural theory of interval representations and interval
graphs on canonical `SimpleGraph` carriers under standard Lean axioms, linking order-connected
intervals in arbitrary linear orders and closed real intervals to chordality, Berge perfection,
the one-dimensional Helly property, connected-component decompositions, universal-clique joins, and
asteroidal triples:

1. **Representations and Helly property (`def:ig_representations`, `prop:ig_closed_interval_api`,
   `thm:ig_finite_closed_interval_equiv`, `thm:ig_helly`)**:
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr`,
   `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr`,
   `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`,
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph`, endpoint criteria, order-embedding
   transport, finite closed-interval equivalence, and
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.biInter_nonempty_of_isClique`.
2. **Hereditary, disjoint-sum, join, and component closure (`prop:ig_hereditary_and_basic`,
   `thm:ig_sum_and_components`, `prop:ig_top_join`)**: induced embeddings/subgraphs, isomorphisms,
   `⊤` and countable `⊥`, unconditional `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.sum`,
   complete-join closure with a clique
   (`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.topJoin`,
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.joinTop`), and
   `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_forall_connectedComponent`.
3. **Chordality, perfection, and asteroidal triples (`thm:ig_chordal_and_perfect`,
   `def:ig_asteroidal_triple`, `prop:ig_asteroidal_basic`, `thm:ig_not_asteroidal_triple`)**:
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.isChordal`,
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isPerfect`,
   `PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`, path equivalence, embedding
   pushforward, and `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.not_isAsteroidalTriple`.
4. **Separation witnesses (`thm:ig_separation_witnesses`)**: `SimpleGraph.diamondGraph`,
   `cycleGraph 4`, and the `6`-vertex net graph `PaperLib.Combinatorics.IntervalGraph.netGraph`.

## Main definitions

- `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`,
  `PaperLib.Combinatorics.IntervalGraph.netGraph`

## Main results

- `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_exists_isClosedIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.biInter_nonempty_of_isClique`
- `PaperLib.Combinatorics.IntervalGraph.Embedding.isIntervalRepr`,
  `PaperLib.Combinatorics.IntervalGraph.Embedding.isIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.induce`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_top`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_bot`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.sum`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.topJoin`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.joinTop`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_forall_connectedComponent`
- `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.isChordal`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isChordal`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isPerfect`
- `PaperLib.Combinatorics.IntervalGraph.isAsteroidalTriple_iff_exists_isPath`,
  `PaperLib.Combinatorics.IntervalGraph.Embedding.isAsteroidalTriple`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.isAsteroidalTriple_iff`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.not_isAsteroidalTriple`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.not_isAsteroidalTriple`
- `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_diamondGraph`,
  `PaperLib.Combinatorics.IntervalGraph.not_isIntervalGraph_cycleGraph_four`,
  `PaperLib.Combinatorics.IntervalGraph.isChordal_netGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isAsteroidalTriple_netGraph`,
  `PaperLib.Combinatorics.IntervalGraph.not_isIntervalGraph_netGraph`

## References

* C. G. Lekkerkerker and J. Ch. Boland, "Representation of a finite graph by a set of intervals on
  the real line", *Fundamenta Mathematicae* **51** (1962), 45–64.
* P. C. Gilmore and A. J. Hoffman, "A characterization of comparability graphs and of interval
  graphs", *Canadian Journal of Mathematics* **16** (1964), 539–548.
* D. R. Fulkerson and O. A. Gross, "Incidence matrices and interval graphs", *Pacific Journal of
  Mathematics* **15** (1965), 835–855.
* M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 2nd ed., Annals of Discrete
  Mathematics **57**, Elsevier, 2004.
* Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang Cheon, Suh-Ryung Kim, Bumtle Kang, *Structural
  properties of Toeplitz graphs*, arXiv:2112.14371 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open SimpleGraph

section Representations

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V}

/-! ### Order-connected and closed-interval representations -/

/-- An order-connected interval representation of `G` in a linear order `α` assigns to each vertex
a nonempty order-connected set so distinct vertices are adjacent iff their intervals intersect. -/
@[expose]
def IsIntervalRepr (G : SimpleGraph V) (I : V → Set α) : Prop :=
  (∀ v, (I v).Nonempty ∧ (I v).OrdConnected) ∧
    ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)

lemma isIntervalRepr_def (G : SimpleGraph V) (I : V → Set α) :
    IsIntervalRepr G I = ((∀ v, (I v).Nonempty ∧ (I v).OrdConnected) ∧
      ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty)) := rfl

@[grind =]
theorem isIntervalRepr_iff {I : V → Set α} :
    IsIntervalRepr G I ↔ (∀ v, (I v).Nonempty ∧ (I v).OrdConnected) ∧
      ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty) := Iff.rfl

/-- Every vertex interval in an interval representation is nonempty. -/
theorem IsIntervalRepr.nonempty {I : V → Set α} (hI : IsIntervalRepr G I) (v : V) :
    (I v).Nonempty := (hI.1 v).1

/-- Every vertex interval in an interval representation is order-connected. -/
theorem IsIntervalRepr.ordConnected {I : V → Set α} (hI : IsIntervalRepr G I) (v : V) :
    (I v).OrdConnected := (hI.1 v).2

/-- Distinct vertices are adjacent iff their representing intervals intersect. -/
theorem IsIntervalRepr.adj_iff {I : V → Set α} (hI : IsIntervalRepr G I) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔ (I u ∩ I v).Nonempty := hI.2 hne

/-- Adjacent vertices have intersecting intervals in any interval representation. -/
theorem IsIntervalRepr.inter_nonempty_of_adj {I : V → Set α} (hI : IsIntervalRepr G I) {u v : V}
    (hadj : G.Adj u v) : (I u ∩ I v).Nonempty := (hI.adj_iff hadj.ne).mp hadj

/-- Pushing an interval representation along an order embedding with order-connected range. -/
theorem IsIntervalRepr.map_orderEmbedding {β : Type*} [LinearOrder β] {I : V → Set α}
    (hI : IsIntervalRepr G I) (e : α ↪o β) (he : (Set.range e).OrdConnected) :
    IsIntervalRepr G (fun v ↦ e '' I v) := by
  refine ⟨fun v ↦ ⟨(hI.nonempty v).image e, ⟨?_⟩⟩, fun u v hne ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    rcases (e.image_Icc he x y).symm ▸ hz with ⟨w, hw, rfl⟩
    exact ⟨w, (hI.ordConnected v).out hx hy hw, rfl⟩
  · rw [hI.adj_iff hne, ← Set.image_inter e.injective]
    exact ⟨fun hx ↦ hx.image e, fun hx ↦ hx.of_image⟩

/-- Pushing an interval representation forward along an order isomorphism. -/
theorem IsIntervalRepr.map_orderIso {β : Type*} [LinearOrder β] {I : V → Set α}
    (hI : IsIntervalRepr G I) (e : α ≃o β) : IsIntervalRepr G (fun v ↦ e '' I v) :=
  hI.map_orderEmbedding e.toOrderEmbedding (Set.ordConnected_range e)

/-- A closed-interval representation of `G` in `α` assigns `l v ≤ r v` so distinct vertices are
adjacent iff `Set.Icc (l u) (r u)` and `Set.Icc (l v) (r v)` intersect. -/
@[expose]
def IsClosedIntervalRepr (G : SimpleGraph V) (l r : V → α) : Prop :=
  (∀ v, l v ≤ r v) ∧
    ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

lemma isClosedIntervalRepr_def (G : SimpleGraph V) (l r : V → α) :
    IsClosedIntervalRepr G l r = ((∀ v, l v ≤ r v) ∧ ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) := rfl

@[grind =]
theorem isClosedIntervalRepr_iff {l r : V → α} :
    IsClosedIntervalRepr G l r ↔ (∀ v, l v ≤ r v) ∧ ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) := Iff.rfl

/-- In a closed-interval representation, `l v ≤ r v` for every vertex `v`. -/
theorem IsClosedIntervalRepr.le {l r : V → α} (hlr : IsClosedIntervalRepr G l r) (v : V) :
    l v ≤ r v := hlr.1 v

/-- Adjacency characterization for distinct vertices in a closed-interval representation. -/
theorem IsClosedIntervalRepr.adj_iff {l r : V → α} (hlr : IsClosedIntervalRepr G l r) {u v : V}
    (hne : u ≠ v) : G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty := hlr.2 hne

/-- Endpoint inequality characterization of
`PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr` via
`max (l u) (l v) ≤ min (r u) (r v)`. -/
theorem isClosedIntervalRepr_iff_max_le_min {l r : V → α} :
    IsClosedIntervalRepr G l r ↔
      (∀ v, l v ≤ r v) ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ max (l u) (l v) ≤ min (r u) (r v)) := by
  simp only [isClosedIntervalRepr_iff, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- In a closed-interval representation, distinct `u ≠ v` are adjacent iff
`max (l u) (l v) ≤ min (r u) (r v)`. -/
theorem IsClosedIntervalRepr.adj_iff_max_le_min {l r : V → α} (hlr : IsClosedIntervalRepr G l r)
    {u v : V} (hne : u ≠ v) : G.Adj u v ↔ max (l u) (l v) ≤ min (r u) (r v) := by
  rw [hlr.adj_iff hne, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- In a closed-interval representation, distinct `u ≠ v` are adjacent iff
`l u ≤ r v ∧ l v ≤ r u`. -/
theorem IsClosedIntervalRepr.adj_iff_le {l r : V → α} (hlr : IsClosedIntervalRepr G l r)
    {u v : V} (hne : u ≠ v) : G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u := by
  rw [hlr.adj_iff_max_le_min hne, le_min_iff, max_le_iff, max_le_iff]
  exact ⟨fun ⟨⟨_, h2⟩, ⟨h1, _⟩⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hlr.le u, h2⟩, ⟨h1, hlr.le v⟩⟩⟩

/-- Every closed-interval representation induces an order-connected interval representation
`v ↦ Set.Icc (l v) (r v)`. -/
theorem IsClosedIntervalRepr.isIntervalRepr {l r : V → α} (hlr : IsClosedIntervalRepr G l r) :
    IsIntervalRepr G (fun v ↦ Set.Icc (l v) (r v)) :=
  ⟨fun v ↦ ⟨Set.nonempty_Icc.mpr (hlr.le v), Set.ordConnected_Icc⟩, hlr.2⟩

/-- `v ↦ Set.Icc (l v) (r v)` is an interval representation of `G` iff `(l, r)` is a
closed-interval representation of `G`. -/
theorem isIntervalRepr_Icc_iff {l r : V → α} :
    IsIntervalRepr G (fun v ↦ Set.Icc (l v) (r v)) ↔ IsClosedIntervalRepr G l r :=
  ⟨fun h ↦ ⟨fun v ↦ Set.nonempty_Icc.mp (h.nonempty v), h.2⟩, IsClosedIntervalRepr.isIntervalRepr⟩

end Representations

section PreorderClosedIntervalGraph

variable {V α : Type*} [Preorder α]

/-- The intersection graph on `V` of the closed intervals `v ↦ Set.Icc (l v) (r v)` in a
preorder `α`. -/
@[expose]
def closedIntervalGraph (l r : V → α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty
  symm := ⟨fun _ _ ⟨hne, hx⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma closedIntervalGraph_def (l r : V → α) :
    closedIntervalGraph l r =
      { Adj := fun u v ↦ u ≠ v ∧ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty
        symm := ⟨fun _ _ ⟨hne, hx⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem closedIntervalGraph_adj {l r : V → α} {u v : V} :
    (closedIntervalGraph l r).Adj u v ↔
      u ≠ v ∧ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty := Iff.rfl

end PreorderClosedIntervalGraph

section Representations

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V}

/-- Endpoint inequality characterization of adjacency in
`PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`. -/
theorem closedIntervalGraph_adj_iff_max_le_min {l r : V → α} {u v : V} :
    (closedIntervalGraph l r).Adj u v ↔ u ≠ v ∧ max (l u) (l v) ≤ min (r u) (r v) := by
  rw [closedIntervalGraph_adj, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- Decidable adjacency instance for `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`. -/
instance instDecidableRelClosedIntervalGraph [DecidableEq V] (l r : V → α) :
    DecidableRel (closedIntervalGraph l r).Adj := fun _ _ ↦
  decidable_of_iff _ closedIntervalGraph_adj_iff_max_le_min.symm

/-- Whenever `l v ≤ r v` everywhere, `(l, r)` is a closed-interval representation of
`closedIntervalGraph l r`. -/
theorem isClosedIntervalRepr_closedIntervalGraph {l r : V → α} (hlr : ∀ v, l v ≤ r v) :
    IsClosedIntervalRepr (closedIntervalGraph l r) l r :=
  ⟨hlr, fun _ _ hne ↦ ⟨And.right, fun h ↦ ⟨hne, h⟩⟩⟩

/-- Any simple graph admitting `(l, r)` as a closed-interval representation equals
`closedIntervalGraph l r`. -/
theorem IsClosedIntervalRepr.eq_closedIntervalGraph {l r : V → α}
    (hlr : IsClosedIntervalRepr G l r) : G = closedIntervalGraph l r := by
  ext u v; by_cases hne : u = v
  · subst hne; simp
  · simp [hne, hlr.adj_iff hne]

/-- On a finite vertex type `V`, `G` admits a closed-interval representation in `α` iff it admits
an order-connected interval representation in `α`. -/
theorem exists_isClosedIntervalRepr_iff_exists_isIntervalRepr [Finite V] :
    (∃ l r : V → α, IsClosedIntervalRepr G l r) ↔ ∃ I : V → Set α, IsIntervalRepr G I := by
  refine ⟨fun ⟨l, r, hlr⟩ ↦ ⟨_, hlr.isIntervalRepr⟩, fun ⟨I, hI⟩ ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : Finset (V × V) := Finset.univ.filter fun p ↦ (I p.1 ∩ I p.2).Nonempty
  let S : Finset α := P.attach.image fun p ↦ (Finset.mem_filter.mp p.property).2.some
  have hmem_S {u v : V} (huv : (I u ∩ I v).Nonempty) : ∃ x ∈ S, x ∈ I u ∧ x ∈ I v := by
    have hp : (u, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    exact ⟨(Finset.mem_filter.mp hp).2.some,
      Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, rfl⟩,
      (Finset.mem_filter.mp hp).2.some_mem⟩
  let Sv : V → Finset α := fun v ↦ S.filter (· ∈ I v)
  have hSv (v : V) : (Sv v).Nonempty := by
    obtain ⟨x, hxS, hxv, -⟩ := hmem_S (by simpa using hI.nonempty v : (I v ∩ I v).Nonempty)
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxv⟩⟩
  let l : V → α := fun v ↦ (Sv v).min' (hSv v)
  let r : V → α := fun v ↦ (Sv v).max' (hSv v)
  have hsub (v : V) : Set.Icc (l v) (r v) ⊆ I v :=
    (hI.ordConnected v).out (Finset.mem_filter.mp ((Sv v).min'_mem (hSv v))).2
      (Finset.mem_filter.mp ((Sv v).max'_mem (hSv v))).2
  refine ⟨l, r, fun v ↦ (Sv v).min'_le _ ((Sv v).max'_mem (hSv v)), fun u v hne ↦ ⟨?_, ?_⟩⟩
  · intro hadj
    obtain ⟨x, hxS, hxu, hxv⟩ := hmem_S (hI.inter_nonempty_of_adj hadj)
    have hxu' : x ∈ Sv u := Finset.mem_filter.mpr ⟨hxS, hxu⟩
    have hxv' : x ∈ Sv v := Finset.mem_filter.mpr ⟨hxS, hxv⟩
    exact ⟨x, ⟨(Sv u).min'_le x hxu', (Sv u).le_max' x hxu'⟩,
      ⟨(Sv v).min'_le x hxv', (Sv v).le_max' x hxv'⟩⟩
  · rintro ⟨x, hxu, hxv⟩; exact (hI.adj_iff hne).mpr ⟨x, hsub u hxu, hsub v hxv⟩

private lemma inter_three_nonempty_of_ordConnected {A B C : Set α}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hC : C.OrdConnected)
    (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty) (hAC : (A ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  rcases hAB with ⟨x, hxA, hxB⟩; rcases hBC with ⟨y, hyB, hyC⟩; rcases hAC with ⟨z, hzA, hzC⟩
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  exacts [⟨y, ⟨hA.out hxA hzA ⟨hxy, hyz⟩, hyB⟩, hyC⟩, ⟨y, ⟨hA.out hxA hzA ⟨hxy, hyz⟩, hyB⟩, hyC⟩,
    ⟨z, ⟨hzA, hB.out hxB hyB ⟨hxz, hzy⟩⟩, hzC⟩, ⟨x, ⟨hxA, hxB⟩, hC.out hzC hyC ⟨hzx, hxy⟩⟩,
    ⟨x, ⟨hxA, hxB⟩, hC.out hyC hzC ⟨hyx, hxz⟩⟩, ⟨z, ⟨hzA, hB.out hyB hxB ⟨hyz, hzx⟩⟩, hzC⟩,
    ⟨y, ⟨hA.out hzA hxA ⟨hzy, hyx⟩, hyB⟩, hyC⟩, ⟨y, ⟨hA.out hzA hxA ⟨hzy, hyx⟩, hyB⟩, hyC⟩]

private lemma biInter_nonempty_of_ordConnected {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    ∀ {I : ι → Set α}, (∀ i ∈ s, (I i).OrdConnected) →
      (∀ i ∈ s, ∀ j ∈ s, (I i ∩ I j).Nonempty) → (⋂ i ∈ s, I i).Nonempty := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro I _ hpair
    obtain ⟨x, hx, -⟩ := hpair a (Finset.mem_singleton_self a) a (Finset.mem_singleton_self a)
    exact ⟨x, by simpa using hx⟩
  | cons a t hat ht ih =>
    intro I hord hpair
    have ha : a ∈ Finset.cons a t hat := Finset.mem_cons_self a t
    have hsub (i : ι) (hi : i ∈ t) : i ∈ Finset.cons a t hat := Finset.mem_cons.mpr (.inr hi)
    obtain ⟨x, hx⟩ := ih (I := fun i ↦ I a ∩ I i)
      (fun i hi ↦ (hord a ha).inter (hord i (hsub i hi))) fun i hi j hj ↦ by
        obtain ⟨x, ⟨⟨hxA, hxi⟩, hxj⟩⟩ := inter_three_nonempty_of_ordConnected
          (hord a ha) (hord i (hsub i hi)) (hord j (hsub j hj)) (hpair a ha i (hsub i hi))
          (hpair i (hsub i hi) j (hsub j hj)) (hpair a ha j (hsub j hj))
        exact ⟨x, ⟨hxA, hxi⟩, ⟨hxA, hxj⟩⟩
    obtain ⟨i₀, hi₀⟩ := ht
    have hmem_J {i : ι} (hi : i ∈ t) : x ∈ I a ∧ x ∈ I i := Set.mem_iInter₂.mp hx i hi
    exact ⟨x, Set.mem_iInter₂.mpr fun i hi ↦
      (Finset.mem_cons.mp hi).elim (fun h ↦ h ▸ (hmem_J hi₀).1) fun hit ↦ (hmem_J hit).2⟩

/-- **Clique-Helly Common-Point Theorem**: every nonempty finite clique `s` of `G` has a common
point in all intervals `I v` (`v ∈ s`) of any interval representation in `α`. -/
theorem IsIntervalRepr.biInter_nonempty_of_isClique {I : V → Set α} (hI : IsIntervalRepr G I)
    {s : Finset V} (hs : s.Nonempty) (hcl : G.IsClique (s : Set V)) :
    (⋂ v ∈ s, I v).Nonempty :=
  biInter_nonempty_of_ordConnected hs (fun v _ ↦ hI.ordConnected v) fun u hu v hv ↦ by
    by_cases hne : u = v
    · subst hne; simpa using hI.nonempty u
    · exact hI.inter_nonempty_of_adj (hcl hu hv hne)

/-- A simple graph `G` is an interval graph if it admits an interval representation in `ℝ`. -/
@[expose]
def IsIntervalGraph (G : SimpleGraph V) : Prop := ∃ I : V → Set ℝ, IsIntervalRepr G I

lemma isIntervalGraph_def (G : SimpleGraph V) :
    IsIntervalGraph G = ∃ I : V → Set ℝ, IsIntervalRepr G I := rfl

-- `@[simp]` omitted on `isIntervalGraph_iff` so `isIntervalGraph_top` stays in `simpNF`.
@[grind =]
theorem isIntervalGraph_iff : IsIntervalGraph G ↔ ∃ I : V → Set ℝ, IsIntervalRepr G I := Iff.rfl

/-- Any order-connected real interval representation witnesses `IsIntervalGraph G`. -/
theorem IsIntervalRepr.isIntervalGraph {I : V → Set ℝ} (hI : IsIntervalRepr G I) :
    IsIntervalGraph G := ⟨I, hI⟩

/-- Any closed real-interval representation witnesses `IsIntervalGraph G`. -/
theorem IsClosedIntervalRepr.isIntervalGraph {l r : V → ℝ} (hlr : IsClosedIntervalRepr G l r) :
    IsIntervalGraph G := hlr.isIntervalRepr.isIntervalGraph

/-- On a finite vertex type `V`, `G` is an interval graph iff it admits a closed real-interval
representation. -/
theorem isIntervalGraph_iff_exists_isClosedIntervalRepr [Finite V] :
    IsIntervalGraph G ↔ ∃ l r : V → ℝ, IsClosedIntervalRepr G l r :=
  exists_isClosedIntervalRepr_iff_exists_isIntervalRepr.symm

end Representations

section HereditaryAndClosure

variable {V W α : Type*} [LinearOrder α] {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Hereditary closure, disjoint sums, and connected components -/

/-- Pulling back an interval representation along `f : G ↪g H` gives one for `G`. -/
theorem Embedding.isIntervalRepr (f : G ↪g H) {I : W → Set α} (hI : IsIntervalRepr H I) :
    IsIntervalRepr G (I ∘ f) :=
  ⟨fun v ↦ hI.1 (f v), fun _ _ hne ↦ f.map_adj_iff.symm.trans (hI.adj_iff (f.injective.ne hne))⟩

/-- Pulling back a closed-interval representation along `f : G ↪g H` gives one for `G`. -/
theorem Embedding.isClosedIntervalRepr (f : G ↪g H) {l r : W → α}
    (hlr : IsClosedIntervalRepr H l r) : IsClosedIntervalRepr G (l ∘ f) (r ∘ f) :=
  ⟨fun v ↦ hlr.le (f v), fun _ _ hne ↦ f.map_adj_iff.symm.trans (hlr.adj_iff (f.injective.ne hne))⟩

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves `IsIntervalGraph`. -/
theorem Embedding.isIntervalGraph (f : G ↪g H) (hH : IsIntervalGraph H) : IsIntervalGraph G :=
  let ⟨I, hI⟩ := hH; ⟨I ∘ f, Embedding.isIntervalRepr f hI⟩

/-- Restricting an interval representation to `S ⊆ V` gives one for `G.induce S`. -/
theorem IsIntervalRepr.induce {I : V → Set α} (hI : IsIntervalRepr G I) (S : Set V) :
    IsIntervalRepr (G.induce S) (fun v : S ↦ I v.val) :=
  Embedding.isIntervalRepr (SimpleGraph.Embedding.induce S) hI

/-- Every induced subgraph `G.induce S` of an interval graph `G` is an interval graph. -/
theorem IsIntervalGraph.induce (hG : IsIntervalGraph G) (S : Set V) :
    IsIntervalGraph (G.induce S) :=
  Embedding.isIntervalGraph (SimpleGraph.Embedding.induce S) hG

/-- Being an interval graph is invariant under graph isomorphism. -/
theorem Iso.isIntervalGraph_iff (e : G ≃g H) : IsIntervalGraph G ↔ IsIntervalGraph H :=
  ⟨Embedding.isIntervalGraph e.symm.toEmbedding, Embedding.isIntervalGraph e.toEmbedding⟩

/-- The complete simple graph `⊤` on any vertex type is an interval graph. -/
@[simp]
theorem isIntervalGraph_top : IsIntervalGraph (⊤ : SimpleGraph V) :=
  IsClosedIntervalRepr.isIntervalGraph (l := fun _ ↦ (0 : ℝ)) (r := fun _ ↦ 0)
    ⟨fun _ ↦ le_rfl, fun _ _ hne ↦ by simp [hne]⟩

/-- The edgeless simple graph `⊥` on any countable vertex type is an interval graph. -/
theorem isIntervalGraph_bot [Countable V] : IsIntervalGraph (⊥ : SimpleGraph V) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  exact IsClosedIntervalRepr.isIntervalGraph (l := fun v ↦ (f v : ℝ)) (r := fun v ↦ (f v : ℝ))
    ⟨fun _ ↦ le_rfl, fun _ _ hne ↦ by simp [Set.Icc_self, hf.ne hne.symm]⟩

private noncomputable def shiftUnitIoo (n : ℕ) : ℝ ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun x ↦ (n : ℝ) + (x / (1 + |x|) + 1) / 2) fun x y hxy ↦ by
    have hxpos : 0 < 1 + |x| := by positivity
    have hypos : 0 < 1 + |y| := by positivity
    have hdiv : x / (1 + |x|) < y / (1 + |y|) := by
      rw [div_lt_div_iff₀ hxpos hypos]
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
      · linarith
      · rw [abs_of_nonpos hx, abs_of_nonneg hy]
        have := mul_nonpos_of_nonpos_of_nonneg hx hy; linarith
      · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith
    linarith

@[simp]
private lemma shiftUnitIoo_apply (n : ℕ) (x : ℝ) :
    shiftUnitIoo n x = (n : ℝ) + (x / (1 + |x|) + 1) / 2 := rfl

private lemma range_shiftUnitIoo (n : ℕ) :
    Set.range (shiftUnitIoo n) = Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
  ext z; simp only [Set.mem_range, shiftUnitIoo_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    have hxpos : 0 < 1 + |x| := by positivity
    have hlo : -1 < x / (1 + |x|) := by
      rw [lt_div_iff₀ hxpos, neg_one_mul]; have := neg_le_abs x; linarith
    have hhi : x / (1 + |x|) < 1 := by
      rw [div_lt_iff₀ hxpos, one_mul]; have := le_abs_self x; linarith
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    let y : ℝ := 2 * (z - (n : ℝ)) - 1
    have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hden : 0 < 1 - |y| := by linarith
    let x : ℝ := y / (1 - |y|)
    have hx_abs : |x| = |y| / (1 - |y|) := by rw [abs_div, abs_of_pos hden]
    have h1x : 1 + |x| = 1 / (1 - |y|) := by rw [hx_abs]; field_simp [hden.ne']; ring
    have hval : x / (1 + |x|) = y := by rw [h1x]; dsimp [x]; field_simp [hden.ne']
    exact ⟨x, by rw [hval]; dsimp [y]; ring⟩

private lemma ordConnected_range_shiftUnitIoo (n : ℕ) :
    (Set.range (shiftUnitIoo n)).OrdConnected := by
  rw [range_shiftUnitIoo]; exact Set.ordConnected_Ioo

private lemma disjoint_range_shiftUnitIoo {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Set.range (shiftUnitIoo m)) (Set.range (shiftUnitIoo n)) := by
  rw [range_shiftUnitIoo, range_shiftUnitIoo, Set.disjoint_iff_inter_eq_empty]
  ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩
  rcases hmn.lt_or_gt with hlt | hgt
  · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- The disjoint sum `G ⊕g H` of two interval graphs on arbitrary vertex types is an interval
graph. -/
theorem IsIntervalGraph.sum (hG : IsIntervalGraph G) (hH : IsIntervalGraph H) :
    IsIntervalGraph (G ⊕g H) := by
  rcases hG with ⟨IG, hIG⟩; rcases hH with ⟨IH, hIH⟩
  let hIG' := hIG.map_orderEmbedding (shiftUnitIoo 0) (ordConnected_range_shiftUnitIoo 0)
  let hIH' := hIH.map_orderEmbedding (shiftUnitIoo 1) (ordConnected_range_shiftUnitIoo 1)
  have hdisj := disjoint_range_shiftUnitIoo (by decide : 0 ≠ 1)
  refine ⟨Sum.elim (fun u ↦ shiftUnitIoo 0 '' IG u) (fun w ↦ shiftUnitIoo 1 '' IH w),
    ⟨fun x ↦ by cases x with | inl u => exact hIG'.1 u | inr w => exact hIH'.1 w,
      fun x y hne ↦ ?_⟩⟩
  rcases x with u | u <;> rcases y with v | v
  · exact hIG'.adj_iff (hne ∘ congrArg Sum.inl)
  · exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h).elim, fun ⟨_, hu, hv⟩ ↦ (Set.disjoint_left.mp hdisj
      (Set.mem_range_of_mem_image _ _ hu) (Set.mem_range_of_mem_image _ _ hv)).elim⟩
  · exact ⟨fun h ↦ (not_adj_sum_inl_inr _ _ h.symm).elim, fun ⟨_, hu, hv⟩ ↦ (Set.disjoint_left.mp
      hdisj (Set.mem_range_of_mem_image _ _ hv) (Set.mem_range_of_mem_image _ _ hu)).elim⟩
  · exact hIH'.adj_iff (hne ∘ congrArg Sum.inr)

/-- A disjoint sum `G ⊕g H` is an interval graph iff both `G` and `H` are interval graphs. -/
theorem isIntervalGraph_sum_iff :
    IsIntervalGraph (G ⊕g H) ↔ IsIntervalGraph G ∧ IsIntervalGraph H :=
  ⟨fun h ↦ ⟨Embedding.isIntervalGraph SimpleGraph.Embedding.sumInl h,
      Embedding.isIntervalGraph SimpleGraph.Embedding.sumInr h⟩,
    fun ⟨hG, hH⟩ ↦ hG.sum hH⟩

/-- When `G` has countably many connected components, `G` is an interval graph iff every connected
component `G.induce c.supp` is an interval graph. -/
theorem isIntervalGraph_iff_forall_connectedComponent_of_countable
    [Countable G.ConnectedComponent] :
    IsIntervalGraph G ↔ ∀ c : G.ConnectedComponent, IsIntervalGraph (G.induce c.supp) := by
  refine ⟨fun hG c ↦ hG.induce c.supp, fun hc ↦ ?_⟩
  classical
  obtain ⟨idx, hidx⟩ := exists_injective_nat G.ConnectedComponent
  choose Ic hIc using hc
  have hself (v : V) : v ∈ (G.connectedComponentMk v).supp :=
    ((G.connectedComponentMk v).mem_supp_iff v).mpr rfl
  let J : V → Set ℝ := fun v ↦
    shiftUnitIoo (idx (G.connectedComponentMk v)) '' Ic (G.connectedComponentMk v) ⟨v, hself v⟩
  have hJ_eq {c : G.ConnectedComponent} {x : V} (hx : x ∈ c.supp) :
      J x = shiftUnitIoo (idx c) '' Ic c ⟨x, hx⟩ := by
    have hxc : G.connectedComponentMk x = c := (c.mem_supp_iff x).mp hx
    subst hxc; rfl
  refine ⟨J, fun v ↦ ?_, fun u v hne ↦ ?_⟩
  · exact ((hIc (G.connectedComponentMk v)).map_orderEmbedding
      (shiftUnitIoo (idx (G.connectedComponentMk v)))
      (ordConnected_range_shiftUnitIoo _)).1 ⟨v, hself v⟩
  · by_cases hcomp : G.connectedComponentMk u = G.connectedComponentMk v
    · let c := G.connectedComponentMk u
      have hu : u ∈ c.supp := hself u
      have hv : v ∈ c.supp := (c.mem_supp_iff v).mpr hcomp.symm
      rw [hJ_eq hu, hJ_eq hv]
      have hIc' := (hIc c).map_orderEmbedding (shiftUnitIoo (idx c))
        (ordConnected_range_shiftUnitIoo (idx c))
      exact hIc'.adj_iff (fun h : (⟨u, hu⟩ : c.supp) = ⟨v, hv⟩ ↦ hne (congrArg Subtype.val h))
    · exact ⟨fun hadj ↦ (hcomp (ConnectedComponent.eq.mpr hadj.reachable)).elim,
        fun ⟨z, hzu, hzv⟩ ↦ (Set.disjoint_left.mp (disjoint_range_shiftUnitIoo (hidx.ne hcomp))
          (Set.mem_range_of_mem_image _ _ hzu) (Set.mem_range_of_mem_image _ _ hzv)).elim⟩

/-- On a finite vertex type `V`, `G` is an interval graph iff the induced subgraph on every
connected component of `G` is an interval graph. -/
theorem isIntervalGraph_iff_forall_connectedComponent [Finite V] :
    IsIntervalGraph G ↔ ∀ c : G.ConnectedComponent, IsIntervalGraph (G.induce c.supp) := by
  have : Finite G.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  exact isIntervalGraph_iff_forall_connectedComponent_of_countable

/-- Joining a complete graph `⊤` on `V` with a graph `H` admitting an interval representation in
a nonempty linear order `α` yields an interval representation of `(⊤ : SimpleGraph V).join H`
in `α` by assigning `Set.univ` to every vertex of `V`. -/
theorem IsIntervalRepr.topJoin [Nonempty α] {I : W → Set α} (hI : IsIntervalRepr H I) :
    IsIntervalRepr ((⊤ : SimpleGraph V).join H) (Sum.elim (fun _ ↦ Set.univ) I) := by
  have huniv : (Set.univ : Set α).Nonempty ∧ (Set.univ : Set α).OrdConnected :=
    ⟨Set.univ_nonempty, ⟨fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩⟩
  refine ⟨fun x ↦ match x with | .inl _ => huniv | .inr w => hI.1 w, fun x y hne ↦ ?_⟩
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
  · exact ⟨fun _ ↦ by simp,
      fun _ ↦ join_adj_inl.mpr fun h ↦ hne (congrArg Sum.inl h)⟩
  · simpa using hI.nonempty w₂
  · simpa using hI.nonempty w₁
  · simpa [join_adj_inr] using hI.adj_iff (fun h ↦ hne (congrArg Sum.inr h))

/-- Joining a graph `G` admitting an interval representation in a nonempty linear order `α` with
a complete graph `⊤` on `W` yields an interval representation of `G.join (⊤ : SimpleGraph W)`
in `α` by assigning `Set.univ` to every vertex of `W`. -/
theorem IsIntervalRepr.joinTop [Nonempty α] {I : V → Set α} (hI : IsIntervalRepr G I) :
    IsIntervalRepr (G.join (⊤ : SimpleGraph W)) (Sum.elim I (fun _ ↦ Set.univ)) := by
  have huniv : (Set.univ : Set α).Nonempty ∧ (Set.univ : Set α).OrdConnected :=
    ⟨Set.univ_nonempty, ⟨fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩⟩
  refine ⟨fun x ↦ match x with | .inl v => hI.1 v | .inr _ => huniv, fun x y hne ↦ ?_⟩
  rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
  · simpa [join_adj_inl] using hI.adj_iff (fun h ↦ hne (congrArg Sum.inl h))
  · simpa using hI.nonempty v₁
  · simp [hI.nonempty v₂]
  · exact ⟨fun _ ↦ by simp,
      fun _ ↦ join_adj_inr.mpr fun h ↦ hne (congrArg Sum.inr h)⟩

/-- Joining a complete graph `⊤` with a finite graph admitting a closed-interval representation
in a nonempty linear order `α` yields a closed-interval representation in `α`. -/
theorem IsClosedIntervalRepr.exists_topJoin [Finite W] [Nonempty α] {l₀ r₀ : W → α}
    (hlr : IsClosedIntervalRepr H l₀ r₀) :
    ∃ l r : V ⊕ W → α, IsClosedIntervalRepr ((⊤ : SimpleGraph V).join H) l r := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  by_cases hW : IsEmpty W
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨fun _ ↦ a₀, fun _ ↦ a₀, fun _ ↦ le_rfl, fun x y hxy ↦ ?_⟩
    rcases x with v₁ | w₁
    · rcases y with v₂ | w₂
      · exact ⟨fun _ ↦ ⟨a₀, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
          fun _ ↦ join_adj_inl.mpr fun h ↦ hxy (congrArg Sum.inl h)⟩
      · exact isEmptyElim w₂
    · exact isEmptyElim w₁
  · have hneW : (Finset.univ : Finset W).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hW)
    let lo : α := Finset.univ.inf' hneW l₀
    let hi : α := Finset.univ.sup' hneW r₀
    have hlo_hi : lo ≤ hi := by
      obtain ⟨w₀, hw₀⟩ := hneW
      exact (Finset.inf'_le l₀ hw₀).trans ((hlr.le w₀).trans (Finset.le_sup' r₀ hw₀))
    let l : V ⊕ W → α
      | .inl _ => lo
      | .inr w => l₀ w
    let r : V ⊕ W → α
      | .inl _ => hi
      | .inr w => r₀ w
    refine ⟨l, r, fun | .inl _ => hlo_hi | .inr w => hlr.le w, fun x y hxy ↦ ?_⟩
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact ⟨fun _ ↦ ⟨lo, ⟨le_rfl, hlo_hi⟩, ⟨le_rfl, hlo_hi⟩⟩,
        fun _ ↦ join_adj_inl.mpr fun h ↦ hxy (congrArg Sum.inl h)⟩
    · simp only [join_adj_inl_inr, true_iff]
      exact ⟨l₀ w₂, ⟨Finset.inf'_le l₀ (Finset.mem_univ w₂),
        (hlr.le w₂).trans (Finset.le_sup' r₀ (Finset.mem_univ w₂))⟩, ⟨le_rfl, hlr.le w₂⟩⟩
    · simp only [join_adj_inr_inl, true_iff]
      exact ⟨l₀ w₁, ⟨le_rfl, hlr.le w₁⟩, ⟨Finset.inf'_le l₀ (Finset.mem_univ w₁),
        (hlr.le w₁).trans (Finset.le_sup' r₀ (Finset.mem_univ w₁))⟩⟩
    · rw [join_adj_inr]
      exact hlr.adj_iff fun h ↦ hxy (congrArg Sum.inr h)

/-- Joining a complete graph `⊤` with an arbitrary interval graph yields an interval graph. -/
theorem IsIntervalGraph.topJoin (hH : IsIntervalGraph H) :
    IsIntervalGraph ((⊤ : SimpleGraph V).join H) :=
  let ⟨_, hI⟩ := hH; hI.topJoin.isIntervalGraph

/-- Joining an arbitrary interval graph with a complete graph `⊤` yields an interval graph. -/
theorem IsIntervalGraph.joinTop (hG : IsIntervalGraph G) :
    IsIntervalGraph (G.join (⊤ : SimpleGraph W)) :=
  let ⟨_, hI⟩ := hG; hI.joinTop.isIntervalGraph

/-- The complete join `(⊤ : SimpleGraph V).join H` is an interval graph iff `H` is an interval
graph. -/
theorem isIntervalGraph_topJoin_iff :
    IsIntervalGraph ((⊤ : SimpleGraph V).join H) ↔ IsIntervalGraph H :=
  ⟨fun h ↦ Embedding.isIntervalGraph SimpleGraph.Embedding.joinInr h, IsIntervalGraph.topJoin⟩

/-- The complete join `G.join (⊤ : SimpleGraph W)` is an interval graph iff `G` is an interval
graph. -/
theorem isIntervalGraph_joinTop_iff :
    IsIntervalGraph (G.join (⊤ : SimpleGraph W)) ↔ IsIntervalGraph G :=
  ⟨fun h ↦ Embedding.isIntervalGraph SimpleGraph.Embedding.joinInl h, IsIntervalGraph.joinTop⟩

end HereditaryAndClosure

section ChordalAndPerfect

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V}

/-! ### Chordality and Berge perfection of interval graphs -/

/-- Every simple graph admitting an order-connected interval representation in a linear order `α`
is chordal. -/
theorem IsIntervalRepr.isChordal {I : V → Set α} (hI : IsIntervalRepr G I) : G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩; classical
  have : NeZero m := ⟨by omega⟩
  have hinter (i : Fin m) : (I (f i) ∩ I (f (i + 1))).Nonempty :=
    hI.inter_nonempty_of_adj (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i))
  let p : Fin m → α := fun i ↦ (hinter i).some
  have hp_left (i : Fin m) : p i ∈ I (f i) := (hinter i).some_mem.1
  have hp_right (i : Fin m) : p i ∈ I (f (i + 1)) := (hinter i).some_mem.2
  have hp_prev (i : Fin m) : p (i - 1) ∈ I (f i) := by simpa [sub_add_cancel] using hp_right (i - 1)
  let r : Fin m → α := fun i ↦ max (p (i - 1)) (p i)
  obtain ⟨k, -, hk_min⟩ := Finset.exists_min_image Finset.univ r ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmem_prev : r k ∈ I (f (k - 1)) := by
    rcases le_max_iff.mp (hk_min (k - 1) (Finset.mem_univ _)) with hle | hle
    · exact (hI.ordConnected (f (k - 1))).out (hp_left (k - 1)) (hp_prev (k - 1))
        ⟨le_max_left _ _, hle⟩
    · exact le_antisymm hle (le_max_left _ _) ▸ hp_left (k - 1)
  have hmem_next : r k ∈ I (f (k + 1)) := by
    have hr_next : r k ≤ max (p k) (p (k + 1)) := by
      simpa [r, add_sub_cancel_right] using hk_min (k + 1) (Finset.mem_univ _)
    rcases le_max_iff.mp hr_next with hle | hle
    · exact le_antisymm hle (le_max_right _ _) ▸ hp_right k
    · exact (hI.ordConnected (f (k + 1))).out (hp_right k) (hp_left (k + 1))
        ⟨le_max_right _ _, hle⟩
  have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h2val : (1 + 1 : Fin m).val = 2 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have hne_idx : k - 1 ≠ k + 1 := fun heq ↦ by
    have h := congrArg (· + 1) heq
    rw [sub_add_cancel, add_assoc] at h
    have hval := congrArg Fin.val (add_left_cancel (by simpa using h : k + 0 = k + (1 + 1)))
    rw [Fin.val_zero, h2val] at hval; omega
  have hadj_cyc : (cycleGraph m).Adj (k - 1) (k + 1) :=
    f.map_adj_iff.mp ((hI.adj_iff (f.injective.ne hne_idx)).mpr ⟨r k, hmem_prev, hmem_next⟩)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_cyc with h1 | h2
  · rw [sub_add_cancel] at h1
    have hval := congrArg Fin.val (add_left_cancel (by simpa using h1 : k + 1 = k + 0))
    rw [h1val, Fin.val_zero] at hval; omega
  · have h := congrArg (· + 1) h2
    rw [sub_add_cancel, add_assoc, add_assoc] at h
    have hval := congrArg Fin.val (add_left_cancel (by simpa using h : k + 0 = k + (1 + (1 + 1))))
    have h3val : (1 + (1 + 1) : Fin m).val = 3 := by
      rw [Fin.val_add, h1val, h2val, Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_zero, h3val] at hval; omega

/-- Every interval graph on an arbitrary (possibly infinite) vertex type is chordal. -/
theorem IsIntervalGraph.isChordal (hG : IsIntervalGraph G) : G.IsChordal :=
  let ⟨_, hI⟩ := hG; hI.isChordal

/-- Every interval graph on an arbitrary (possibly infinite) vertex type is Berge-perfect. -/
theorem IsIntervalGraph.isPerfect (hG : IsIntervalGraph G) : G.IsPerfect := hG.isChordal.isPerfect

/-- On a finite vertex type, the chromatic number of an interval graph equals its clique number. -/
theorem IsIntervalGraph.chromaticNumber_eq_cliqueNum [Finite V] (hG : IsIntervalGraph G) :
    G.chromaticNumber = G.cliqueNum := hG.isChordal.chromaticNumber_eq_cliqueNum

end ChordalAndPerfect

section AsteroidalTriples

variable {V W α : Type*} [LinearOrder α] {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Asteroidal triples and necessity of asteroidal-triple-freeness -/

/-- Three vertices `u, v, w` of `G` form an asteroidal triple if they are pairwise distinct and
pairwise non-adjacent, and between each pair there is a walk avoiding the open neighborhood of the
third vertex. -/
@[expose]
def IsAsteroidalTriple (G : SimpleGraph V) (u v w : V) : Prop :=
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧
    (∃ p : G.Walk u v, ∀ x ∈ p.support, ¬ G.Adj x w) ∧
    (∃ p : G.Walk u w, ∀ x ∈ p.support, ¬ G.Adj x v) ∧
    (∃ p : G.Walk v w, ∀ x ∈ p.support, ¬ G.Adj x u)

lemma isAsteroidalTriple_def (G : SimpleGraph V) (u v w : V) :
    IsAsteroidalTriple G u v w = (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧
      (∃ p : G.Walk u v, ∀ x ∈ p.support, ¬ G.Adj x w) ∧
      (∃ p : G.Walk u w, ∀ x ∈ p.support, ¬ G.Adj x v) ∧
      (∃ p : G.Walk v w, ∀ x ∈ p.support, ¬ G.Adj x u)) := rfl

@[grind =]
theorem isAsteroidalTriple_iff {u v w : V} :
    IsAsteroidalTriple G u v w ↔ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧
      (∃ p : G.Walk u v, ∀ x ∈ p.support, ¬ G.Adj x w) ∧
      (∃ p : G.Walk u w, ∀ x ∈ p.support, ¬ G.Adj x v) ∧
      (∃ p : G.Walk v w, ∀ x ∈ p.support, ¬ G.Adj x u) := Iff.rfl

/-- Swapping the first two vertices preserves
`PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`. -/
theorem IsAsteroidalTriple.comm_left {u v w : V} (h : IsAsteroidalTriple G u v w) :
    IsAsteroidalTriple G v u w := by
  rcases h with ⟨huv, huw, hvw, hnuv, hnuw, hnvw, ⟨puv, hpuv⟩, ⟨puw, hpuw⟩, ⟨pvw, hpvw⟩⟩
  exact ⟨huv.symm, hvw, huw, mt Adj.symm hnuv, hnvw, hnuw,
    ⟨puv.reverse, fun x hx ↦ hpuv x (by simpa using hx)⟩, ⟨pvw, hpvw⟩, ⟨puw, hpuw⟩⟩

/-- Swapping the last two vertices preserves
`PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`. -/
theorem IsAsteroidalTriple.comm_right {u v w : V} (h : IsAsteroidalTriple G u v w) :
    IsAsteroidalTriple G u w v := by
  rcases h with ⟨huv, huw, hvw, hnuv, hnuw, hnvw, ⟨puv, hpuv⟩, ⟨puw, hpuw⟩, ⟨pvw, hpvw⟩⟩
  exact ⟨huw, huv, hvw.symm, hnuw, hnuv, mt Adj.symm hnvw, ⟨puw, hpuw⟩, ⟨puv, hpuv⟩,
    ⟨pvw.reverse, fun x hx ↦ hpvw x (by simpa using hx)⟩⟩

/-- Cyclic rotation of vertices preserves
`PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`. -/
theorem IsAsteroidalTriple.rotate {u v w : V} (h : IsAsteroidalTriple G u v w) :
    IsAsteroidalTriple G v w u := h.comm_left.comm_right

/-- Swapping the outer vertices preserves
`PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple`. -/
theorem IsAsteroidalTriple.comm_outer {u v w : V} (h : IsAsteroidalTriple G u v w) :
    IsAsteroidalTriple G w v u := h.rotate.comm_left

private lemma notMem_closed_nhd_of_walk_avoid {a b c : V} (hac : a ≠ c) {p : G.Walk a b}
    (hp : ∀ x ∈ p.support, ¬ G.Adj x c) {x : V} (hx : x ∈ p.support) :
    x ∉ insert c (G.neighborSet c) := by
  simp only [Set.mem_insert_iff, mem_neighborSet, not_or]
  refine ⟨?_, fun hcx ↦ hp x hx hcx.symm⟩
  rintro rfl; classical
  let q : G.Walk a x := p.takeUntil x hx
  exact hp q.penultimate (p.support_takeUntil_subset_support hx (q.getVert_mem_support _))
    (q.adj_penultimate (Walk.not_nil_of_ne hac))

/-- Characterization of `PaperLib.Combinatorics.IntervalGraph.IsAsteroidalTriple` via simple paths
avoiding the closed neighborhoods `insert z (G.neighborSet z)` of the opposite vertices. -/
theorem isAsteroidalTriple_iff_exists_isPath {u v w : V} :
    IsAsteroidalTriple G u v w ↔
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬ G.Adj u v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧
        (∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∉ insert w (G.neighborSet w)) ∧
        (∃ p : G.Walk u w, p.IsPath ∧ ∀ x ∈ p.support, x ∉ insert v (G.neighborSet v)) ∧
        (∃ p : G.Walk v w, p.IsPath ∧ ∀ x ∈ p.support, x ∉ insert u (G.neighborSet u)) := by
  classical
  have to_path {a b c : V} (hac : a ≠ c) (h : ∃ p : G.Walk a b, ∀ x ∈ p.support, ¬ G.Adj x c) :
      ∃ p : G.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∉ insert c (G.neighborSet c) := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.bypass, p.bypass_isPath, fun x hx ↦
      notMem_closed_nhd_of_walk_avoid hac (fun y hy ↦ hp y (p.support_bypass_subset_support hy)) hx⟩
  have of_path {a b c : V}
      (h : ∃ p : G.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∉ insert c (G.neighborSet c)) :
      ∃ p : G.Walk a b, ∀ x ∈ p.support, ¬ G.Adj x c := by
    obtain ⟨p, -, hp⟩ := h
    exact ⟨p, fun x hx hadj ↦ hp x hx (Set.mem_insert_of_mem _ hadj.symm)⟩
  exact ⟨fun ⟨huv, huw, hvw, h1, h2, h3, hp1, hp2, hp3⟩ ↦
      ⟨huv, huw, hvw, h1, h2, h3, to_path huw hp1, to_path huv hp2, to_path huv.symm hp3⟩,
    fun ⟨huv, huw, hvw, h1, h2, h3, hp1, hp2, hp3⟩ ↦
      ⟨huv, huw, hvw, h1, h2, h3, of_path hp1, of_path hp2, of_path hp3⟩⟩

/-- Asteroidal triples push forward along induced graph embeddings `f : G ↪g H`. -/
theorem Embedding.isAsteroidalTriple (f : G ↪g H) {u v w : V} (h : IsAsteroidalTriple G u v w) :
    IsAsteroidalTriple H (f u) (f v) (f w) := by
  rcases h with ⟨huv, huw, hvw, hnuv, hnuw, hnvw, ⟨puv, hpuv⟩, ⟨puw, hpuw⟩, ⟨pvw, hpvw⟩⟩
  have push {a b c : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, ¬ G.Adj x c) :
      ∃ q : H.Walk (f a) (f b), ∀ y ∈ q.support, ¬ H.Adj y (f c) := by
    refine ⟨p.map f.toHom, fun y hy hadj ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hp x hx (f.map_adj_iff.mp hadj)
  exact ⟨f.injective.ne huv, f.injective.ne huw, f.injective.ne hvw,
    mt f.map_adj_iff.mp hnuv, mt f.map_adj_iff.mp hnuw, mt f.map_adj_iff.mp hnvw,
    push puv hpuv, push puw hpuw, push pvw hpvw⟩

/-- Graph isomorphisms preserve and reflect asteroidal triples. -/
theorem Iso.isAsteroidalTriple_iff (e : G ≃g H) {u v w : V} :
    IsAsteroidalTriple H (e u) (e v) (e w) ↔ IsAsteroidalTriple G u v w :=
  ⟨fun h ↦ by simpa using Embedding.isAsteroidalTriple e.symm.toEmbedding h,
    Embedding.isAsteroidalTriple e.toEmbedding⟩

private def SetLt (A B : Set α) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

private lemma setLt_or_setLt_of_disjoint {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hoA : A.OrdConnected) (hoB : B.OrdConnected) (hdisj : Disjoint A B) :
    SetLt A B ∨ SetLt B A := by
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  have hne : a₀ ≠ b₀ := fun h ↦ Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
  rcases hne.lt_or_gt with hlt | hgt
  · refine .inl fun a ha b hb ↦ lt_of_not_ge fun hba ↦ ?_
    rcases le_total a₀ b with hab | hba₀
    · exact Set.disjoint_left.mp hdisj (hoA.out ha₀ ha ⟨hab, hba⟩) hb
    · exact Set.disjoint_left.mp hdisj ha₀ (hoB.out hb hb₀ ⟨hba₀, hlt.le⟩)
  · refine .inr fun b hb a ha ↦ lt_of_not_ge fun hab ↦ ?_
    rcases le_total b₀ a with hba | hab₀
    · exact Set.disjoint_left.mp hdisj ha (hoB.out hb₀ hb ⟨hba, hab⟩)
    · exact Set.disjoint_left.mp hdisj (hoA.out ha ha₀ ⟨hab₀, hgt.le⟩) hb₀

private lemma walk_setLt_of_avoid {I : V → Set α} (hI : IsIntervalRepr G I) {w : V} :
    ∀ {x y : V} (q : G.Walk x y),
      (∀ z ∈ q.support, ¬ G.Adj z w) → SetLt (I x) (I w) → SetLt (I y) (I w)
  | _, _, .nil, _, hlt => hlt
  | a, _, .cons (v := b) hadj r, hq, hlt => by
    obtain ⟨z₀, hz₀⟩ := hI.nonempty w
    have ha_not_adj : ¬ G.Adj a w := hq a (Walk.start_mem_support _)
    have hb_not_adj : ¬ G.Adj b w := hq b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    have hbw : b ≠ w := fun h ↦ ha_not_adj (h ▸ hadj)
    have hdisj : Disjoint (I b) (I w) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      exact mt (hI.adj_iff hbw).mpr hb_not_adj
    rcases setLt_or_setLt_of_disjoint (hI.nonempty b) (hI.nonempty w)
      (hI.ordConnected b) (hI.ordConnected w) hdisj with hbw_lt | hwb_lt
    · exact walk_setLt_of_avoid hI r (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hbw_lt
    · obtain ⟨t, hta, htb⟩ := hI.inter_nonempty_of_adj hadj
      exact (lt_asymm (hlt t hta z₀ hz₀) (hwb_lt z₀ hz₀ t htb)).elim

private lemma not_isAsteroidalTriple_of_setLt_between {I : V → Set α} (hI : IsIntervalRepr G I)
    {u v w : V} (huw : SetLt (I u) (I w)) (hwv : SetLt (I w) (I v)) :
    ¬ IsAsteroidalTriple G u v w := by
  rintro ⟨-, -, -, -, -, -, ⟨p, hp⟩, -, -⟩
  have hvw_lt : SetLt (I v) (I w) := walk_setLt_of_avoid hI p hp huw
  obtain ⟨b₀, hb₀⟩ := hI.nonempty v
  obtain ⟨z₀, hz₀⟩ := hI.nonempty w
  exact lt_asymm (hvw_lt b₀ hb₀ z₀ hz₀) (hwv z₀ hz₀ b₀ hb₀)

/-- No graph admitting an interval representation in `α` contains an asteroidal triple. -/
theorem IsIntervalRepr.not_isAsteroidalTriple {I : V → Set α} (hI : IsIntervalRepr G I)
    {u v w : V} : ¬ IsAsteroidalTriple G u v w := by
  intro hat
  have disj {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : Disjoint (I a) (I b) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact mt (hI.adj_iff hne).mpr hnadj
  rcases hat with ⟨huv, huw, hvw, hnuv, hnuw, hnvw, hpuv, hpuw, hpvw⟩
  have hat' : IsAsteroidalTriple G u v w := ⟨huv, huw, hvw, hnuv, hnuw, hnvw, hpuv, hpuw, hpvw⟩
  have cmp {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : SetLt (I a) (I b) ∨ SetLt (I b) (I a) :=
    setLt_or_setLt_of_disjoint (hI.nonempty a) (hI.nonempty b)
      (hI.ordConnected a) (hI.ordConnected b) (disj hne hnadj)
  obtain ⟨a, ha⟩ := hI.nonempty u; obtain ⟨b, hb⟩ := hI.nonempty v
  obtain ⟨c, hc⟩ := hI.nonempty w
  rcases cmp huv hnuv with huv_lt | hvu_lt <;>
    rcases cmp huw hnuw with huw_lt | hwu_lt <;>
      rcases cmp hvw hnvw with hvw_lt | hwv_lt
  · exact not_isAsteroidalTriple_of_setLt_between hI huv_lt hvw_lt hat'.comm_right
  · exact not_isAsteroidalTriple_of_setLt_between hI huw_lt hwv_lt hat'
  · exact lt_asymm (hwu_lt c hc a ha) (lt_trans (huv_lt a ha b hb) (hvw_lt b hb c hc))
  · exact not_isAsteroidalTriple_of_setLt_between hI hwu_lt huv_lt hat'.rotate.comm_left
  · exact not_isAsteroidalTriple_of_setLt_between hI hvu_lt huw_lt hat'.comm_left.comm_right
  · exact lt_asymm (hvu_lt b hb a ha) (lt_trans (huw_lt a ha c hc) (hwv_lt c hc b hb))
  · exact not_isAsteroidalTriple_of_setLt_between hI hvw_lt hwu_lt hat'.comm_left
  · exact not_isAsteroidalTriple_of_setLt_between hI hwv_lt hvu_lt hat'.comm_outer.comm_right

/-- No interval graph on an arbitrary vertex type contains an asteroidal triple. -/
theorem IsIntervalGraph.not_isAsteroidalTriple (hG : IsIntervalGraph G) {u v w : V} :
    ¬ IsAsteroidalTriple G u v w := let ⟨_, hI⟩ := hG; hI.not_isAsteroidalTriple

end AsteroidalTriples

section Witnesses

/-! ### Domain-authentic examples and strict separation witnesses -/

/-- `diamondGraph` is a cyclic, non-complete interval graph (`[0, 1], [0, 3], [0, 3], [2, 3]`). -/
theorem isIntervalGraph_diamondGraph : IsIntervalGraph diamondGraph := by
  let l : Fin 4 → ℝ := ![0, 0, 0, 2]; let r : Fin 4 → ℝ := ![1, 3, 3, 3]
  refine IsClosedIntervalRepr.isIntervalGraph (l := l) (r := r) ?_
  rw [isClosedIntervalRepr_iff_max_le_min]
  refine ⟨fun v ↦ by fin_cases v <;> norm_num [l, r], fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [l, r] <;> norm_num

/-- No cycle graph `cycleGraph m` of length `m ≥ 4` is an interval graph. -/
theorem not_isIntervalGraph_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    ¬ IsIntervalGraph (cycleGraph m) := fun hG ↦
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal m hm).false
    SimpleGraph.Embedding.refl

/-- The `4`-cycle `cycleGraph 4` (which is bipartite and Berge-perfect) is not an interval graph. -/
theorem not_isIntervalGraph_cycleGraph_four : ¬ IsIntervalGraph (cycleGraph 4) :=
  not_isIntervalGraph_cycleGraph le_rfl

/-- The `6`-vertex net (`3`-sunlet) graph on `Fin 6`: triangle `{0, 1, 2}` and leaves `3, 4, 5`. -/
@[expose]
def netGraph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `PaperLib.Combinatorics.IntervalGraph.netGraph`. -/
instance instDecidableRelNetGraph : DecidableRel netGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)))

lemma netGraph_def :
    netGraph = { Adj := fun (u v : Fin 6) ↦ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨
                   s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)
                 symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩, loopless := ⟨by decide⟩ } := rfl

@[simp, grind =]
theorem netGraph_adj {u v : Fin 6} :
    netGraph.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5) := Iff.rfl

/-- `Fin.revPerm` (`5, 4, 3, 2, 1, 0`) is a perfect elimination ordering of `netGraph`. -/
theorem isPerfectElimination_netGraph : netGraph.IsPerfectElimination Fin.revPerm := by
  intro i j k hij hik hjk hadj1 hadj2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> revert hij hik hjk hadj1 hadj2 <;> decide

/-- The `6`-vertex net graph `netGraph` is chordal. -/
theorem isChordal_netGraph : netGraph.IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr ⟨Fin.revPerm, isPerfectElimination_netGraph⟩

/-- The three pendant leaves `3`, `4`, `5` of `netGraph` form an asteroidal triple. -/
theorem isAsteroidalTriple_netGraph : IsAsteroidalTriple netGraph 3 4 5 := by
  have step3 {a b c d w : Fin 6} (h1 : netGraph.Adj a b) (h2 : netGraph.Adj b c)
      (h3 : netGraph.Adj c d) (hw : ¬ netGraph.Adj a w ∧ ¬ netGraph.Adj b w ∧
        ¬ netGraph.Adj c w ∧ ¬ netGraph.Adj d w) :
      ∃ p : netGraph.Walk a d, ∀ x ∈ p.support, ¬ netGraph.Adj x w := by
    refine ⟨.cons h1 (.cons h2 (.cons h3 .nil)), fun x hx ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl; exacts [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    step3 (b := 0) (c := 1) (by decide) (by decide) (by decide) (by decide),
    step3 (b := 0) (c := 2) (by decide) (by decide) (by decide) (by decide),
    step3 (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide)⟩

/-- Although `netGraph` is chordal, it is not an interval graph. -/
theorem not_isIntervalGraph_netGraph : ¬ IsIntervalGraph netGraph :=
  fun hG ↦ hG.not_isAsteroidalTriple isAsteroidalTriple_netGraph

end Witnesses

end PaperLib.Combinatorics.IntervalGraph
