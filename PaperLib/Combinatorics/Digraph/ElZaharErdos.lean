module

public import PaperLib.Combinatorics.Digraph.TournamentColoring

import Mathlib.Data.Fintype.Sort

/-!
# Anticomplete Pairs, Ordered Splitting, and the El-Zahar–Erdős and Nguyen–Scott–Seymour Conjectures

This module develops anticomplete and complete vertex pairs in simple graphs, induced chromatic and
clique-number utilities, an ordered subadditive splitting lemma on finite linearly ordered vertex
sets, backedge pair transfers between simple graphs and tournaments, canonical open-conjecture
predicates for the El-Zahar–Erdős and Nguyen–Scott–Seymour conjectures, unconditional base cases,
and the standard Lean axioms conditional reduction from the Nguyen–Scott–Seymour tournament
conjecture to the
El-Zahar–Erdős simple-graph conjecture (Nguyen–Scott–Seymour, 2023):

1. **Anticomplete and complete pairs in simple graphs, digraph bridges, clique-freeness, and
   induced chromatic bounds**:
   `SimpleGraph.IsAnticompletePair`, Mathlib's `SimpleGraph.IsCompleteBetween` (and the
   compatibility alias `SimpleGraph.IsCompletePair`), symmetry, subset monotonicity,
   induced-subgraph restriction (`SimpleGraph.IsCompleteBetween.induce`) and lift, isomorphism
   invariance, clique-number drop across nonempty complete pairs
   (`SimpleGraph.IsCompleteBetween.cliqueFree_induce`,
   `SimpleGraph.IsCompletePair.cliqueFree_induce`),
   the digraph bridges distinguishing undirected `SimpleGraph.IsCompleteBetween` / `IsCompletePair`
   from one-way asymmetric `Digraph.IsCompletePair`
   (`SimpleGraph.isCompleteBetween_iff_exists_digraph_isCompletePair`,
   `SimpleGraph.toDigraph_isCompletePair_iff`,
   `SimpleGraph.exists_fin_three_isCompleteBetween_and_not_toDigraph_isCompletePair`),
   `SimpleGraph.cliqueFree_iff_cliqueNum_lt` on finite vertex types, induced chromatic-number
   monotonicity, union subadditivity (`ℕ∞` and finite `toNat` forms), singleton and empty values,
   and isomorphism invariance; and nontrivial positive and negative witnesses on `Fin 3`.
2. **Ordered subadditive splitting and backedge pair transfers**:
   `Digraph.exists_ordered_split_of_subadditive` splits any two subsets `S₁, S₂` of value at least
   `2 * m` under a monotone subadditive vertex-set parameter `f: Set V → ℕ` (with `f ∅ = 0` and
   `f {v} ≤ 1`) along any linear order `l: LinearOrder V` into ordered subsets `A' ⊆ S₁` and
   `B' ⊆ S₂` of value at least `m` with either `A' < B'` or `B' < A'`; coupled with backedge pair
   transfers between `G.backedgeTournament l`, `T.backedgeGraph l`,
   `SimpleGraph.IsAnticompletePair`, `SimpleGraph.IsCompleteBetween` /
   `SimpleGraph.IsCompletePair`, and `Digraph.IsCompletePair`.
3. **Canonical open conjectures and unconditional base cases**:
   standard Lean axioms `Prop` statements `SimpleGraph.ElZaharErdosConjectureAt`,
   `SimpleGraph.ElZaharErdosConjecture`, `Digraph.NguyenScottSeymourConjectureAt`, and
   `Digraph.NguyenScottSeymourConjecture` (following the `RiemannHypothesis` pattern), their
   universe-polymorphic `Finite` and functional-threshold equivalences (`ℕ∞`/`CliqueFree` and
   `toNat`/`cliqueNum < t` forms), and unconditional base cases `t ≤ 2`, `c = 1` for
   El-Zahar–Erdős and `c = 0`, `c = 1` for Nguyen–Scott–Seymour.
4. **Conditional implication (`NguyenScottSeymourConjecture → ElZaharErdosConjecture`) (under
   standard Lean axioms)**:
   `Digraph.elZaharErdosConjecture_of_nguyenScottSeymourConjecture`, proved by induction on the
   forbidden clique size `t` using the backedge tournament chromatic–clique bound, ordered
   subadditive splitting for tournament chromatic number, and the forward/backward pair dichotomy.

### Boundary regimes
`SimpleGraph.IsAnticompletePair`, `SimpleGraph.IsCompleteBetween`, `SimpleGraph.IsCompletePair`,
`SimpleGraph.IsCompleteBetween.cliqueFree_induce`, the `ℕ∞`-valued induced chromatic bounds, and
the backedge pair transfers hold on arbitrary `V: Type*`. Since `SimpleGraph.cliqueNum` defaults
to `0` when cliques are unbounded and `ENat.toNat ⊤ = 0`, `SimpleGraph.cliqueFree_iff_cliqueNum_lt`
and `toNat` subadditivity carry explicit `[Finite V]` guards. In `ElZaharErdosConjectureAt t c`,
the parameters are explicitly guarded by `1 ≤ t` and `1 ≤ c`; the `t ≤ 2` and `c = 1` cases hold
unconditionally. Note also that `Digraph.IsCompletePair D A B` requires one-way asymmetric arcs
(`D.Adj x y ∧ ¬ D.Adj y x`), so `G.toDigraph.IsCompletePair A B` holds only when `A = ∅ ∨ B = ∅`,
whereas `G.IsCompleteBetween A B` corresponds to existence of a spanning subdigraph
`D ≤ G.toDigraph` with `D.IsCompletePair A B`.

## Main declarations

- `SimpleGraph.IsAnticompletePair`, `SimpleGraph.IsCompleteBetween` (Mathlib),
  `SimpleGraph.isCompleteBetween_iff_disjoint_and_adj`, `SimpleGraph.IsCompleteBetween.mono`,
  `SimpleGraph.IsCompleteBetween.induce_image`, `SimpleGraph.Iso.isCompleteBetween_iff`,
  `SimpleGraph.IsCompleteBetween.cliqueFree_induce`,
  `SimpleGraph.IsCompletePair` (compat shim), `SimpleGraph.isCompletePair_iff_isCompleteBetween`,
  `SimpleGraph.IsCompletePair.cliqueFree_induce`,
  `SimpleGraph.isCompleteBetween_iff_exists_digraph_isCompletePair`,
  `SimpleGraph.toDigraph_isCompletePair_iff`,
  `SimpleGraph.exists_fin_three_isCompleteBetween_and_not_toDigraph_isCompletePair`,
  `SimpleGraph.cliqueFree_iff_cliqueNum_lt`,
  `SimpleGraph.chromaticNumber_induce_le`, `SimpleGraph.chromaticNumber_induce_mono`,
  `SimpleGraph.chromaticNumber_induce_union_le`,
  `SimpleGraph.chromaticNumber_toNat_induce_union_le`,
  `SimpleGraph.chromaticNumber_induce_singleton_le_one`,
  `SimpleGraph.chromaticNumber_toNat_induce_empty`, `SimpleGraph.Iso.chromaticNumber_induce_eq`,
  `SimpleGraph.exists_fin_three_isAnticompletePair_and_isCompletePair`
- `Digraph.exists_ordered_split_of_subadditive`,
  `Digraph.IsTournament.isCompletePair_of_isAnticompletePair_backedgeGraph`,
  `SimpleGraph.isAnticompletePair_of_isCompletePair_backedgeTournament`,
  `SimpleGraph.isCompleteBetween_of_isCompletePair_backedgeTournament`,
  `SimpleGraph.isCompletePair_of_isCompletePair_backedgeTournament`
- `SimpleGraph.ElZaharErdosConjectureAt`, `SimpleGraph.ElZaharErdosConjecture`,
  `SimpleGraph.elZaharErdosConjectureAt_iff_finite`,
  `SimpleGraph.elZaharErdosConjecture_iff_exists_fun`,
  `SimpleGraph.elZaharErdosConjecture_iff_exists_fun_toNat`,
  `SimpleGraph.elZaharErdosConjectureAt_of_le_two`, `SimpleGraph.elZaharErdosConjectureAt_one`
- `Digraph.NguyenScottSeymourConjectureAt`, `Digraph.NguyenScottSeymourConjecture`,
  `Digraph.nguyenScottSeymourConjectureAt_iff_finite`,
  `Digraph.nguyenScottSeymourConjecture_iff_exists_fun`,
  `Digraph.nguyenScottSeymourConjectureAt_zero`, `Digraph.nguyenScottSeymourConjectureAt_one`
- `Digraph.elZaharErdosConjecture_of_nguyenScottSeymourConjecture`

## References

* Felix Klingelhoefer, Alantha Newman, *Bounding the chromatic number of dense digraphs by arc
  neighborhoods*, arXiv:2307.04446 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace SimpleGraph

/-! ### 1. Anticomplete and Complete Pairs, Clique-Freeness, and Induced Chromatic Utilities -/

section PairsAndChromatic
variable {V W : Type*}

/-- Two vertex subsets `A, B : Set V` form an anticomplete pair in a simple graph `G` if `A` and
`B` are disjoint and no edge of `G` joins a vertex of `A` to a vertex of `B`. -/
def IsAnticompletePair (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b

/-- Definitional unfolding of `SimpleGraph.IsAnticompletePair`. -/
lemma isAnticompletePair_def (G : SimpleGraph V) (A B : Set V) :
    G.IsAnticompletePair A B =
      (Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b) := rfl

@[grind =] theorem isAnticompletePair_iff {G : SimpleGraph V} {A B : Set V} :
    G.IsAnticompletePair A B ↔
      Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b := .rfl

@[simp] theorem isAnticompletePair_empty_left (G : SimpleGraph V) (B : Set V) :
    G.IsAnticompletePair ∅ B := ⟨Set.empty_disjoint _, fun _ ha ↦ ha.elim⟩

@[simp] theorem isAnticompletePair_empty_right (G : SimpleGraph V) (A : Set V) :
    G.IsAnticompletePair A ∅ := ⟨Set.disjoint_empty _, fun _ _ _ hb ↦ hb.elim⟩

/-- Anticomplete pairs are symmetric in their two vertex sets. -/
theorem IsAnticompletePair.symm {G : SimpleGraph V} {A B : Set V}
    (h : G.IsAnticompletePair A B) : G.IsAnticompletePair B A :=
  ⟨h.1.symm, fun _ hb _ ha hadj ↦ @h.2 _ ha _ hb hadj.symm⟩

/-- Anticomplete pairs are downward closed under passing to subsets of both sides. -/
theorem IsAnticompletePair.mono {G : SimpleGraph V} {A A' B B' : Set V}
    (h : G.IsAnticompletePair A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsAnticompletePair A' B' :=
  ⟨h.1.mono hA hB, fun _ ha _ hb ↦ @h.2 _ (hA ha) _ (hB hb)⟩

/-- An anticomplete pair in `G.induce S` lifts to an anticomplete pair of images in `G`. -/
theorem IsAnticompletePair.induce_image {G : SimpleGraph V} {S : Set V} {A' B' : Set S}
    (h : (G.induce S).IsAnticompletePair A' B') :
    G.IsAnticompletePair (Subtype.val '' A') (Subtype.val '' B') := by
  refine ⟨Set.disjoint_image_of_injective Subtype.val_injective h.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hadj
  exact @h.2 a ha b hb (induce_adj.mpr hadj)

/-- An anticomplete pair `(A, B)` in `G` restricts to an anticomplete pair of preimages in
`G.induce S`. -/
theorem IsAnticompletePair.induce {G : SimpleGraph V} {A B : Set V}
    (h : G.IsAnticompletePair A B) (S : Set V) :
    (G.induce S).IsAnticompletePair (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) :=
  ⟨h.1.preimage Subtype.val, fun a ha b hb hadj ↦ @h.2 a.val ha b.val hb (induce_adj.mp hadj)⟩

/-- Graph isomorphisms preserve and reflect anticomplete pairs. -/
theorem Iso.isAnticompletePair_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {A B : Set V} :
    H.IsAnticompletePair (φ '' A) (φ '' B) ↔ G.IsAnticompletePair A B := by
  constructor
  · rintro ⟨hdisj, hnadj⟩
    refine ⟨Set.disjoint_left.mpr fun a ha hb ↦
        Set.disjoint_left.mp hdisj ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩, fun a ha b hb hadj ↦ ?_⟩
    exact @hnadj (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩ (φ.map_rel_iff.mpr hadj)
  · rintro ⟨hdisj, hnadj⟩
    refine ⟨Set.disjoint_image_of_injective φ.injective hdisj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hadj
    exact @hnadj a ha b hb (φ.map_rel_iff.mp hadj)

/-- Characterization of Mathlib's `SimpleGraph.IsCompleteBetween G A B` in terms of
disjointness and pairwise adjacency between `A` and `B`. -/
theorem isCompleteBetween_iff_disjoint_and_adj {G : SimpleGraph V} {A B : Set V} :
    G.IsCompleteBetween A B ↔
      Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → G.Adj a b :=
  ⟨fun h ↦ ⟨h.disjoint, h⟩, fun h ↦ h.2⟩

/-- The empty set on the left is trivially complete to any `B` in `G`. -/
theorem isCompleteBetween_empty_left (G : SimpleGraph V) (B : Set V) :
    G.IsCompleteBetween ∅ B := fun _ ha ↦ ha.elim

/-- The empty set on the right is trivially complete from any `A` in `G`. -/
theorem isCompleteBetween_empty_right (G : SimpleGraph V) (A : Set V) :
    G.IsCompleteBetween A ∅ := fun _ _ _ hb ↦ hb.elim

/-- Complete vertex pairs under `SimpleGraph.IsCompleteBetween` are downward closed under passing
to subsets of both sides. -/
theorem IsCompleteBetween.mono {G : SimpleGraph V} {A A' B B' : Set V}
    (h : G.IsCompleteBetween A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsCompleteBetween A' B' :=
  fun _ ha _ hb ↦ @h _ (hA ha) _ (hB hb)

/-- Lifting completeness between subsets from `G.induce S` to image subsets in `G`. -/
theorem IsCompleteBetween.induce_image {G : SimpleGraph V} {S : Set V} {A' B' : Set S}
    (h : (G.induce S).IsCompleteBetween A' B') :
    G.IsCompleteBetween (Subtype.val '' A') (Subtype.val '' B') := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact induce_adj.mp (@h a ha b hb)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCompleteBetween`. -/
theorem Iso.isCompleteBetween_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {A B : Set V} :
    H.IsCompleteBetween (φ '' A) (φ '' B) ↔ G.IsCompleteBetween A B := by
  constructor
  · intro hadj a ha b hb
    exact φ.map_rel_iff.mp (@hadj (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩)
  · rintro hadj _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact φ.map_rel_iff.mpr (@hadj a ha b hb)

/-- If `(A, B)` satisfies `G.IsCompleteBetween A B` in a `(t + 1)`-clique-free simple graph `G`
and `B` is nonempty, then the induced subgraph `G.induce A` is `t`-clique-free. -/
theorem IsCompleteBetween.cliqueFree_induce {G : SimpleGraph V} {A B : Set V} {t : ℕ}
    (h : G.IsCompleteBetween A B) (hB : B.Nonempty) (hcf : G.CliqueFree (t + 1)) :
    (G.induce A).CliqueFree t := by
  classical
  obtain ⟨b, hb⟩ := hB
  intro s hs
  let s' : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hb_notMem : b ∉ s' := by
    intro hmem
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hmem
    exact Set.disjoint_left.mp h.disjoint a.property hb
  have hcl : G.IsClique (insert b s' : Finset V) := by
    rw [Finset.coe_insert]
    refine Set.Pairwise.insert ?_ fun x hx _ ↦ ?_
    · have hs_cl : G.IsClique (s' : Set V) :=
        ((isNClique_induce_iff A s t).mp hs).isClique
      exact hs_cl
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact ⟨(@h a.val a.property b hb).symm, @h a.val a.property b hb⟩
  have hcard : (insert b s').card = t + 1 := by
    rw [Finset.card_insert_of_notMem hb_notMem, Finset.card_map, hs.card_eq]
  exact hcf (insert b s') ⟨hcl, hcard⟩

/-- Compatibility forwarding alias for `SimpleGraph.IsCompleteBetween`: two vertex subsets
`A, B : Set V` form an undirected complete pair in a simple graph `G` if `A` and `B` are disjoint
and every vertex of `A` is adjacent to every vertex of `B` (distinct from the directed one-way
digraph complete pair `Digraph.IsCompletePair`). -/
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
abbrev IsCompletePair (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ G.IsCompleteBetween A B

/-- Two vertex subsets `A, B : Set V` form a `SimpleGraph.IsCompletePair` if and only if
Mathlib's `G.IsCompleteBetween A B` holds. -/
theorem isCompletePair_iff_isCompleteBetween {G : SimpleGraph V} {A B : Set V} :
    G.IsCompletePair A B ↔ G.IsCompleteBetween A B :=
  isCompleteBetween_iff_disjoint_and_adj.symm

/-- Definitional unfolding of `SimpleGraph.IsCompletePair`. -/
lemma isCompletePair_def (G : SimpleGraph V) (A B : Set V) :
    G.IsCompletePair A B =
      (Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → G.Adj a b) := rfl

/-- Characterization of `SimpleGraph.IsCompletePair` in terms of disjointness and pairwise
adjacency between `A` and `B`. -/
theorem isCompletePair_iff {G : SimpleGraph V} {A B : Set V} :
    G.IsCompletePair A B ↔
      Disjoint A B ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → G.Adj a b := .rfl

/-- The empty set on the left forms a trivial complete pair with any `B` in `G`. -/
theorem isCompletePair_empty_left (G : SimpleGraph V) (B : Set V) :
    G.IsCompletePair ∅ B := ⟨Set.empty_disjoint _, isCompleteBetween_empty_left G B⟩

/-- The empty set on the right forms a trivial complete pair with any `A` in `G`. -/
theorem isCompletePair_empty_right (G : SimpleGraph V) (A : Set V) :
    G.IsCompletePair A ∅ := ⟨Set.disjoint_empty _, isCompleteBetween_empty_right G A⟩

/-- Complete pairs in a simple graph are symmetric in their two vertex sets. -/
theorem IsCompletePair.symm {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCompletePair A B) : G.IsCompletePair B A :=
  ⟨h.1.symm, h.2.symm⟩

/-- Complete pairs are downward closed under passing to subsets of both sides. -/
theorem IsCompletePair.mono {G : SimpleGraph V} {A A' B B' : Set V}
    (h : G.IsCompletePair A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsCompletePair A' B' :=
  ⟨h.1.mono hA hB, h.2.mono hA hB⟩

/-- A complete pair in `G.induce S` lifts to a complete pair of images in `G`. -/
theorem IsCompletePair.induce_image {G : SimpleGraph V} {S : Set V} {A' B' : Set S}
    (h : (G.induce S).IsCompletePair A' B') :
    G.IsCompletePair (Subtype.val '' A') (Subtype.val '' B') :=
  ⟨Set.disjoint_image_of_injective Subtype.val_injective h.1, h.2.induce_image⟩

/-- A complete pair `(A, B)` in `G` restricts to a complete pair of preimages in `G.induce S`. -/
theorem IsCompletePair.induce {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCompletePair A B) (S : Set V) :
    (G.induce S).IsCompletePair (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) :=
  ⟨h.1.preimage Subtype.val, IsCompleteBetween.induce G h.2 S⟩

/-- Graph isomorphisms preserve and reflect complete pairs. -/
theorem Iso.isCompletePair_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {A B : Set V} :
    H.IsCompletePair (φ '' A) (φ '' B) ↔ G.IsCompletePair A B :=
  isCompletePair_iff_isCompleteBetween.trans
    (φ.isCompleteBetween_iff.trans isCompletePair_iff_isCompleteBetween.symm)

/-- If `(A, B)` is a complete pair in a `(t + 1)`-clique-free simple graph `G` and `B` is
nonempty, then the induced subgraph `G.induce A` is `t`-clique-free. -/
theorem IsCompletePair.cliqueFree_induce {G : SimpleGraph V} {A B : Set V} {t : ℕ}
    (h : G.IsCompletePair A B) (hB : B.Nonempty) (hcf : G.CliqueFree (t + 1)) :
    (G.induce A).CliqueFree t :=
  h.2.cliqueFree_induce hB hcf

/-- **Digraph bridge for undirected complete pairs**: `G.IsCompleteBetween A B` holds if and only
if there exists a spanning subdigraph `D ≤ G.toDigraph` (`∀ u v, D.Adj u v → G.Adj u v`) in which
`(A, B)` is a directed complete pair `D.IsCompletePair A B`. On a symmetric digraph such as
`G.toDigraph` itself, `G.toDigraph.IsCompletePair A B` holds only vacuously (never when `A` and
`B` are nonempty), demonstrating why undirected `SimpleGraph.IsCompleteBetween` / `IsCompletePair`
is distinct from `Digraph.IsCompletePair`. -/
theorem isCompleteBetween_iff_exists_digraph_isCompletePair {G : SimpleGraph V} {A B : Set V} :
    G.IsCompleteBetween A B ↔
      ∃ D : Digraph V, D ≤ G.toDigraph ∧ D.IsCompletePair A B := by
  constructor
  · intro h
    let D : Digraph V := ⟨fun u v ↦ u ∈ A ∧ v ∈ B ∧ G.Adj u v⟩
    refine ⟨D, fun _ _ huv ↦ huv.2.2, h.disjoint, fun a ha b hb ↦ ?_⟩
    refine ⟨⟨ha, hb, h ha hb⟩, fun hba ↦ ?_⟩
    exact Set.disjoint_left.mp h.disjoint hba.1 hb
  · rintro ⟨D, hle, _, hadj⟩ a ha b hb
    exact hle (@hadj a ha b hb).1

/-- For an arbitrary simple graph `G`, `G.toDigraph.IsCompletePair A B` holds if and only if `A`
and `B` are disjoint and at least one of `A` or `B` is empty — contrasting sharply with
`SimpleGraph.IsCompleteBetween` / `SimpleGraph.IsCompletePair`. -/
theorem toDigraph_isCompletePair_iff {G : SimpleGraph V} {A B : Set V} :
    G.toDigraph.IsCompletePair A B ↔ Disjoint A B ∧ (A = ∅ ∨ B = ∅) := by
  constructor
  · rintro ⟨hdisj, hadj⟩
    refine ⟨hdisj, ?_⟩
    by_contra hne
    rw [not_or] at hne
    obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hne.1
    obtain ⟨b, hb⟩ := Set.ne_empty_iff_nonempty.mp hne.2
    have hpair := @hadj a ha b hb
    exact hpair.2 ((G.toDigraph_adj b a).mpr ((G.toDigraph_adj a b).mp hpair.1).symm)
  · rintro ⟨hdisj, rfl | rfl⟩
    · exact ⟨hdisj, fun _ ha ↦ ha.elim⟩
    · exact ⟨hdisj, fun _ _ _ hb ↦ hb.elim⟩

/-- Witness on `Fin 3` showing the sharp mathematical distinction between
`SimpleGraph.IsCompleteBetween` / `SimpleGraph.IsCompletePair` and
`Digraph.IsCompletePair` on `G.toDigraph`: for the single-edge graph `0 ~ 1`, `G.IsCompletePair`
holds on `({0}, {1})` along with `G.IsCompleteBetween {0} {1}` while
`G.toDigraph.IsCompletePair {0} {1}` fails, whereas the oriented bipartite witness `D` satisfies
`D ≤ G.toDigraph` and `D.IsCompletePair {0} {1}`. -/
theorem exists_fin_three_isCompleteBetween_and_not_toDigraph_isCompletePair :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j : Fin 3 ↦ i = 0 ∧ j = 1)
    G.IsCompleteBetween {0} {1} ∧ G.IsCompletePair {0} {1} ∧
      ¬ G.toDigraph.IsCompletePair {0} {1} ∧
      ∃ D : Digraph (Fin 3), D ≤ G.toDigraph ∧ D.IsCompletePair {0} {1} := by
  intro G
  have hcb : G.IsCompleteBetween {0} {1} := by
    rintro a rfl b rfl
    simp [G]
  have hcp : G.IsCompletePair {0} {1} := isCompletePair_iff_isCompleteBetween.mpr hcb
  have hnot : ¬ G.toDigraph.IsCompletePair {0} {1} := by
    rw [toDigraph_isCompletePair_iff]
    simp
  exact ⟨hcb, hcp, hnot, isCompleteBetween_iff_exists_digraph_isCompletePair.mp hcb⟩

/-- On a finite vertex type `V`, a simple graph `G` is `t`-clique-free if and only if its clique
number `G.cliqueNum` is strictly less than `t`. -/
theorem cliqueFree_iff_cliqueNum_lt [Finite V] {G : SimpleGraph V} {t : ℕ} :
    G.CliqueFree t ↔ G.cliqueNum < t := by
  constructor
  · intro hcf
    by_contra hge
    have ht : t ≤ G.cliqueNum := Nat.le_of_not_lt hge
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq (hs.card_eq.symm ▸ ht)
    exact hcf s' ⟨hs.isClique.subset (Finset.coe_subset.mpr hs'_sub), hs'_card⟩
  · intro hlt s hs
    have hle : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
    have hcard := hs.card_eq
    omega

/-- Induced subgraph monotonicity of `SimpleGraph.chromaticNumber`. -/
theorem chromaticNumber_induce_le (G : SimpleGraph V) (S : Set V) :
    (G.induce S).chromaticNumber ≤ G.chromaticNumber :=
  chromaticNumber_mono_of_hom (Embedding.induce S).toHom

/-- Inclusion monotonicity of induced chromatic number: `S ⊆ T` implies
`(G.induce S).chromaticNumber ≤ (G.induce T).chromaticNumber`. -/
theorem chromaticNumber_induce_mono (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).chromaticNumber ≤ (G.induce T).chromaticNumber :=
  chromaticNumber_mono_of_hom ⟨fun x ↦ ⟨x.val, hST x.property⟩, fun h ↦ h⟩

/-- Union subadditivity of induced chromatic number (`ℕ∞` form):
`(G.induce (A ∪ B)).chromaticNumber ≤ (G.induce A).chromaticNumber + (G.induce B).chromaticNumber`.
-/
theorem chromaticNumber_induce_union_le (G : SimpleGraph V) (A B : Set V) :
    (G.induce (A ∪ B)).chromaticNumber ≤
      (G.induce A).chromaticNumber + (G.induce B).chromaticNumber := by
  classical
  by_cases hA : (G.induce A).chromaticNumber = ⊤
  · simp [hA]
  by_cases hB : (G.induce B).chromaticNumber = ⊤
  · simp [hB]
  obtain ⟨cA⟩ := colorable_of_chromaticNumber_ne_top hA
  obtain ⟨cB⟩ := colorable_of_chromaticNumber_ne_top hB
  let m := (G.induce A).chromaticNumber.toNat
  let n := (G.induce B).chromaticNumber.toNat
  have hcol : (G.induce (A ∪ B)).Colorable (m + n) := by
    let f : ↥(A ∪ B) → Fin (m + n) := fun x ↦
      if hx : x.val ∈ A then Fin.castAdd n (cA ⟨x.val, hx⟩)
      else Fin.natAdd m (cB ⟨x.val, x.property.resolve_left hx⟩)
    refine ⟨Coloring.mk f fun {x y} hxy hEq ↦ ?_⟩
    by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
    · simp only [f, hx, hy, ↓reduceDIte] at hEq
      have hG : G.Adj x.val y.val := induce_adj.mp hxy
      exact cA.valid (induce_adj.mpr hG) (Fin.castAdd_injective m n hEq)
    · simp only [f, hx, hy, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp only [f, hx, hy, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp only [f, hx, hy, ↓reduceDIte] at hEq
      have hG : G.Adj x.val y.val := induce_adj.mp hxy
      exact cB.valid (induce_adj.mpr hG) (Fin.natAdd_injective n m hEq)
  calc
    (G.induce (A ∪ B)).chromaticNumber ≤ ((m + n : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    _ = (m : ℕ∞) + (n : ℕ∞) := Nat.cast_add m n
    _ = (G.induce A).chromaticNumber + (G.induce B).chromaticNumber := by
      rw [ENat.natCast_toNat hA, ENat.natCast_toNat hB]

/-- Union subadditivity of finite induced chromatic number (`ℕ` form via `ENat.toNat`). -/
theorem chromaticNumber_toNat_induce_union_le [Finite V] (G : SimpleGraph V) (A B : Set V) :
    (G.induce (A ∪ B)).chromaticNumber.toNat ≤
      (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat := by
  have _ : Fintype ↥(A ∪ B) := Fintype.ofFinite _
  have _ : Fintype ↥A := Fintype.ofFinite _
  have _ : Fintype ↥B := Fintype.ofFinite _
  have hAB : (G.induce (A ∪ B)).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce (A ∪ B)).colorable_of_fintype⟩
  have hA : (G.induce A).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce A).colorable_of_fintype⟩
  have hB : (G.induce B).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce B).colorable_of_fintype⟩
  have hle := chromaticNumber_induce_union_le G A B
  rwa [← ENat.natCast_toNat hAB, ← ENat.natCast_toNat hA, ← ENat.natCast_toNat hB,
    ← Nat.cast_add, Nat.cast_le] at hle

/-- Every singleton induced subgraph has chromatic number at most `1`. -/
theorem chromaticNumber_induce_singleton_le_one (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).chromaticNumber ≤ 1 :=
  (G.induce ({v} : Set V)).chromaticNumber_le_one_of_subsingleton

/-- The empty induced subgraph has finite chromatic number `0`. -/
theorem chromaticNumber_toNat_induce_empty (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).chromaticNumber.toNat = 0 := by
  simp

/-- Graph isomorphisms preserve the chromatic number of induced subgraphs. -/
theorem Iso.chromaticNumber_induce_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (S : Set V) :
    (H.induce (φ '' S)).chromaticNumber = (G.induce S).chromaticNumber := by
  let ψ : G.induce S ≃g H.induce (φ '' S) :=
    { toEquiv := Equiv.Set.imageOfInjOn φ S φ.injective.injOn
      map_rel_iff' := by
        intro x y
        exact φ.map_rel_iff }
  exact (chromaticNumber_congr ψ).symm

/-- Positive and negative `[Nontrivial]` witnesses on `Fin 3` for `SimpleGraph.IsAnticompletePair`
and `SimpleGraph.IsCompletePair`. -/
theorem exists_fin_three_isAnticompletePair_and_isCompletePair :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j : Fin 3 ↦ i = 0 ∧ j = 1)
    G.IsAnticompletePair {0, 1} {2} ∧ ¬ G.IsAnticompletePair {0} {1, 2} ∧
      G.IsCompletePair {0} {1} ∧ ¬ G.IsCompletePair {0} {1, 2} := by
  intro G
  refine ⟨⟨by simp, ?_⟩, ?_, ⟨by simp, ?_⟩, ?_⟩
  · rintro a (rfl | rfl) b rfl <;> simp [G]
  · intro h
    exact @h.2 0 (Set.mem_singleton 0) 1 (by simp) (by simp [G])
  · rintro a rfl b rfl; simp [G]
  · intro h
    have h02 : G.Adj 0 2 := @h.2 0 (Set.mem_singleton 0) 2 (by simp)
    simp [G] at h02

end PairsAndChromatic
end SimpleGraph

/-! ### 2. Ordered Subadditive Splitting and Backedge Pair Transfers -/

namespace Digraph
section OrderedSplit
variable {V : Type*}

/-- **Ordered subadditive splitting lemma**: on a finite linearly ordered vertex set `(V, l)`, let
`f : Set V → ℕ` satisfy `f ∅ = 0`, monotonicity, union subadditivity, and `f {v} ≤ 1` for every
`v : V`. For any `m ≥ 1` and subsets `S₁, S₂ ⊆ V` with `2 * m ≤ f S₁` and `2 * m ≤ f S₂`, there
exist subsets `A' ⊆ S₁` and `B' ⊆ S₂` with `m ≤ f A'`, `m ≤ f B'`, and either every vertex of `A'`
strictly precedes every vertex of `B'` under `l` or every vertex of `B'` strictly precedes every
vertex of `A'` under `l`. -/
theorem exists_ordered_split_of_subadditive [Finite V] (l : LinearOrder V)
    {f : Set V → ℕ} (h0 : f ∅ = 0) (hmono : ∀ ⦃S T : Set V⦄, S ⊆ T → f S ≤ f T)
    (hadd : ∀ S T : Set V, f (S ∪ T) ≤ f S + f T) (hsing : ∀ v : V, f {v} ≤ 1)
    {S₁ S₂ : Set V} {m : ℕ} (hm : 1 ≤ m) (h1 : 2 * m ≤ f S₁) (h2 : 2 * m ≤ f S₂) :
    ∃ A' B' : Set V, A' ⊆ S₁ ∧ B' ⊆ S₂ ∧ m ≤ f A' ∧ m ≤ f B' ∧
      ((∀ x ∈ A', ∀ y ∈ B', @LT.lt V l.toLT x y) ∨
        (∀ y ∈ B', ∀ x ∈ A', @LT.lt V l.toLT y x)) := by
  classical
  let _ : LinearOrder V := l
  have _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Fintype.card V
  let e : Fin n ≃o V := monoEquivOfFin V rfl
  let pref : Set V → Fin n → Set V := fun S i ↦ S ∩ {x : V | x ≤ e i}
  let suff : Set V → Fin n → Set V := fun S i ↦ S ∩ {x : V | e i < x}
  have hcut : ∀ (S : Set V), 2 * m ≤ f S →
      ∃ i : Fin n, m ≤ f (pref S i) ∧ m ≤ f (suff S i) := by
    intro S hS
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, h0] at hS
      omega
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨hS_ne.some⟩
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    have hex : ∃ k : ℕ, ∃ hk : k < n, m ≤ f (pref S ⟨k, hk⟩) := by
      refine ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos, ?_⟩
      have hfull : pref S last = S := by
        ext x
        simp only [pref, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro _
        have hle : e.symm x ≤ last := Nat.le_sub_one_of_lt (e.symm x).isLt
        simpa using e.monotone hle
      rw [hfull]; omega
    let k : ℕ := Nat.find hex
    obtain ⟨hk, hge⟩ := Nat.find_spec hex
    let i : Fin n := ⟨k, hk⟩
    have hle_m : f (pref S i) ≤ m := by
      by_cases hk0 : k = 0
      · have hsub : pref S i ⊆ {e i} := by
          intro x hx
          have hle : e.symm x ≤ i := by
            rw [← e.le_iff_le]
            simpa using hx.2
          have hval_le : (e.symm x).val ≤ k := hle
          have hval : (e.symm x).val = 0 := by omega
          have heq : e.symm x = i := Fin.ext (by simp [i, hk0, hval])
          simpa using congrArg e heq
        exact (hmono hsub).trans ((hsing (e i)).trans hm)
      · have hprev_lt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
        have hprev_lt_n : k - 1 < n := hprev_lt.trans hk
        have hnot := Nat.find_min hex hprev_lt
        push Not at hnot
        have hlt_m : f (pref S ⟨k - 1, hprev_lt_n⟩) < m := hnot hprev_lt_n
        have hsub : pref S i ⊆ pref S ⟨k - 1, hprev_lt_n⟩ ∪ {e i} := by
          intro x hx
          by_cases hxeq : x = e i
          · exact Or.inr hxeq
          · refine Or.inl ⟨hx.1, ?_⟩
            have hlt : x < e i := lt_of_le_of_ne hx.2 hxeq
            have hlt' : e.symm x < i := by
              rw [← e.lt_iff_lt]; simpa using hlt
            have hle_prev : e.symm x ≤ ⟨k - 1, hprev_lt_n⟩ := by
              change (e.symm x).val ≤ k - 1
              have : (e.symm x).val < k := hlt'
              omega
            simpa using e.monotone hle_prev
        have hstep : f (pref S i) ≤ f (pref S ⟨k - 1, hprev_lt_n⟩) + 1 :=
          (hmono hsub).trans ((hadd _ _).trans (Nat.add_le_add_left (hsing (e i)) _))
        omega
    have hunion : S ⊆ pref S i ∪ suff S i := by
      intro x hx
      rcases le_or_gt x (e i) with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hgt⟩
    have hsplit : 2 * m ≤ f (pref S i) + f (suff S i) :=
      hS.trans ((hmono hunion).trans (hadd _ _))
    exact ⟨i, hge, by omega⟩
  obtain ⟨a, ha_pref, ha_suff⟩ := hcut S₁ h1
  obtain ⟨b, hb_pref, hb_suff⟩ := hcut S₂ h2
  rcases le_or_gt a b with hab | hba
  · refine ⟨pref S₁ a, suff S₂ b, Set.inter_subset_left, Set.inter_subset_left, ha_pref, hb_suff,
      Or.inl fun x hx y hy ↦ ?_⟩
    exact lt_of_le_of_lt (hx.2.trans (e.monotone hab)) hy.2
  · refine ⟨suff S₁ a, pref S₂ b, Set.inter_subset_left, Set.inter_subset_left, ha_suff, hb_pref,
      Or.inr fun y hy x hx ↦ ?_⟩
    exact lt_of_le_of_lt (hy.2.trans (e.monotone (le_of_lt hba))) hx.2

/-- If `T` is a tournament, `(A, B)` is an anticomplete pair in the backedge graph
`T.backedgeGraph l`, and every vertex of `A` strictly precedes every vertex of `B` under `l`, then
`(A, B)` is a complete pair in `T`. -/
theorem IsTournament.isCompletePair_of_isAnticompletePair_backedgeGraph {T : Digraph V}
    (hT : T.IsTournament) (l : LinearOrder V) {A B : Set V}
    (hanti : (T.backedgeGraph l).IsAnticompletePair A B)
    (hord : ∀ x ∈ A, ∀ y ∈ B, @LT.lt V l.toLT x y) : T.IsCompletePair A B := by
  rw [hT.isCompletePair_iff]
  refine ⟨hanti.1, fun x hx y hy ↦ ?_⟩
  have hlt : @LT.lt V l.toLT x y := hord x hx y hy
  have hne : x ≠ y := @ne_of_lt V l.toPreorder x y hlt
  have hno_back : ¬ T.Adj y x := fun hyx ↦ @hanti.2 x hx y hy (.inl ⟨hlt, hyx⟩)
  exact (hT.adj_iff_not_adj hne).mpr hno_back

end OrderedSplit
end Digraph

namespace SimpleGraph
section BackedgePairTransfers
variable {V : Type*}

/-- If `(A, B)` is a complete pair in `G.backedgeTournament l` and every vertex of `A` strictly
precedes every vertex of `B` under `l`, then `(A, B)` is an anticomplete pair in `G`. -/
theorem isAnticompletePair_of_isCompletePair_backedgeTournament {G : SimpleGraph V}
    (l : LinearOrder V) {A B : Set V}
    (hcomp : (G.backedgeTournament l).IsCompletePair A B)
    (hord : ∀ x ∈ A, ∀ y ∈ B, @LT.lt V l.toLT x y) : G.IsAnticompletePair A B := by
  refine ⟨hcomp.1, fun x hx y hy hG ↦ ?_⟩
  have hlt : @LT.lt V l.toLT x y := hord x hx y hy
  have hadj : (G.backedgeTournament l).Adj x y := (@hcomp.2 x hx y hy).1
  rw [backedgeTournament_adj] at hadj
  exact hadj.elim (fun h1 ↦ h1.2 hG) (fun h2 ↦ @lt_asymm V l.toPreorder x y hlt h2.1)

/-- If `(A, B)` is a complete pair in `G.backedgeTournament l` and every vertex of `B` strictly
precedes every vertex of `A` under `l`, then `G.IsCompleteBetween A B` holds. -/
theorem isCompleteBetween_of_isCompletePair_backedgeTournament {G : SimpleGraph V}
    (l : LinearOrder V) {A B : Set V}
    (hcomp : (G.backedgeTournament l).IsCompletePair A B)
    (hord : ∀ y ∈ B, ∀ x ∈ A, @LT.lt V l.toLT y x) : G.IsCompleteBetween A B := by
  intro x hx y hy
  have hlt : @LT.lt V l.toLT y x := hord y hy x hx
  have hadj : (G.backedgeTournament l).Adj x y := (@hcomp.2 x hx y hy).1
  rw [backedgeTournament_adj] at hadj
  exact hadj.elim (fun h1 ↦ (@lt_asymm V l.toPreorder y x hlt h1.1).elim) And.right

/-- If `(A, B)` is a complete pair in `G.backedgeTournament l` and every vertex of `B` strictly
precedes every vertex of `A` under `l`, then `(A, B)` is a complete pair in `G`. -/
theorem isCompletePair_of_isCompletePair_backedgeTournament {G : SimpleGraph V}
    (l : LinearOrder V) {A B : Set V}
    (hcomp : (G.backedgeTournament l).IsCompletePair A B)
    (hord : ∀ y ∈ B, ∀ x ∈ A, @LT.lt V l.toLT y x) : G.IsCompletePair A B :=
  ⟨hcomp.1, isCompleteBetween_of_isCompletePair_backedgeTournament l hcomp hord⟩

end BackedgePairTransfers
end SimpleGraph

/-! ### 3. Canonical Open Conjectures and Unconditional Base Cases -/

namespace SimpleGraph
section ElZaharErdosConjecture

/-- The **El-Zahar–Erdős conjecture** at parameters `(t, c)`: for `1 ≤ t` and `1 ≤ c`, there
exists `d ≥ 1` such that every `t`-clique-free simple graph `G` on `Fin n` with chromatic number
at least `d` contains an anticomplete pair `(A, B)` whose induced subgraphs both have chromatic
number at least `c`. -/
def ElZaharErdosConjectureAt (t c : ℕ) : Prop :=
  1 ≤ t → 1 ≤ c →
    ∃ d : ℕ, 1 ≤ d ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
        ∃ A B : Set (Fin n), G.IsAnticompletePair A B ∧
          (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧ (c : ℕ∞) ≤ (G.induce B).chromaticNumber

/-- Definitional unfolding of `SimpleGraph.ElZaharErdosConjectureAt`. -/
lemma elZaharErdosConjectureAt_def (t c : ℕ) :
    ElZaharErdosConjectureAt t c =
      (1 ≤ t → 1 ≤ c →
        ∃ d : ℕ, 1 ≤ d ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
            ∃ A B : Set (Fin n), G.IsAnticompletePair A B ∧
              (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
              (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := rfl

theorem elZaharErdosConjectureAt_iff {t c : ℕ} :
    ElZaharErdosConjectureAt t c ↔
      (1 ≤ t → 1 ≤ c →
        ∃ d : ℕ, 1 ≤ d ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
            ∃ A B : Set (Fin n), G.IsAnticompletePair A B ∧
              (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
              (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := .rfl

/-- The **El-Zahar–Erdős conjecture** (1985): for all `1 ≤ t` and `1 ≤ c`, there exists `d ≥ 1`
such that every `t`-clique-free finite simple graph with chromatic number at least `d` contains an
anticomplete pair `(A, B)` with `χ(G[A]), χ(G[B]) ≥ c`. -/
def ElZaharErdosConjecture : Prop := ∀ t c : ℕ, ElZaharErdosConjectureAt t c

/-- Definitional unfolding of `SimpleGraph.ElZaharErdosConjecture`. -/
lemma elZaharErdosConjecture_def :
    ElZaharErdosConjecture = ∀ t c : ℕ, ElZaharErdosConjectureAt t c := rfl

theorem elZaharErdosConjecture_iff :
    ElZaharErdosConjecture ↔ ∀ t c : ℕ, ElZaharErdosConjectureAt t c := .rfl

private lemma cliqueFree_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {t : ℕ} : G.CliqueFree t ↔ H.CliqueFree t :=
  ⟨fun h ↦ h.comap φ.symm.toEmbedding.isContained, fun h ↦ h.comap φ.toEmbedding.isContained⟩

/-- `ElZaharErdosConjectureAt t c` is equivalent to the same statement quantified over arbitrary
finite vertex types `V` in any universe. -/
theorem elZaharErdosConjectureAt_iff_finite.{u} {t c : ℕ} :
    ElZaharErdosConjectureAt t c ↔
      (1 ≤ t → 1 ≤ c →
        ∃ d : ℕ, 1 ≤ d ∧
          ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
            (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
              ∃ A B : Set V, G.IsAnticompletePair A B ∧
                (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
                (c : ℕ∞) ≤ (G.induce B).chromaticNumber) := by
  constructor
  · intro h ht hc
    obtain ⟨d, hd, hfin⟩ := h ht hc
    refine ⟨d, hd, fun V _ G hchi hcf ↦ ?_⟩
    cases nonempty_fintype V
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let H : SimpleGraph (Fin n) := G.comap e.symm
    let φ : G ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          simp [H] }
    have hchiH : (d : ℕ∞) ≤ H.chromaticNumber := (chromaticNumber_congr φ) ▸ hchi
    have hcfH : H.CliqueFree t := (cliqueFree_congr φ).mp hcf
    obtain ⟨A', B', hanti', hA', hB'⟩ := hfin n H hchiH hcfH
    refine ⟨φ.symm '' A', φ.symm '' B', (φ.symm.isAnticompletePair_iff).mpr hanti', ?_, ?_⟩
    · rwa [φ.symm.chromaticNumber_induce_eq A']
    · rwa [φ.symm.chromaticNumber_induce_eq B']
  · intro h ht hc
    obtain ⟨d, hd, hV⟩ := h ht hc
    refine ⟨d, hd, fun n G hchi hcf ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let H : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    let φ : H ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hchiH : (d : ℕ∞) ≤ H.chromaticNumber := (chromaticNumber_congr φ).symm ▸ hchi
    have hcfH : H.CliqueFree t := (cliqueFree_congr φ).mpr hcf
    obtain ⟨A', B', hanti', hA', hB'⟩ := hV (ULift.{u} (Fin n)) H hchiH hcfH
    refine ⟨φ '' A', φ '' B', (φ.isAnticompletePair_iff).mpr hanti', ?_, ?_⟩
    · rwa [φ.chromaticNumber_induce_eq A']
    · rwa [φ.chromaticNumber_induce_eq B']

/-- Functional-threshold form (`ℕ∞` / `CliqueFree`) of `ElZaharErdosConjecture` over arbitrary
finite vertex types in any universe. -/
theorem elZaharErdosConjecture_iff_exists_fun.{u} :
    ElZaharErdosConjecture ↔
      ∃ f : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        1 ≤ f t c ∧
        ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
          (f t c : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
            ∃ A B : Set V, G.IsAnticompletePair A B ∧
              (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
              (c : ℕ∞) ≤ (G.induce B).chromaticNumber := by
  classical
  constructor
  · intro h
    have h' : ∀ t c : ℕ, ∃ d : ℕ, 1 ≤ t → 1 ≤ c → 1 ≤ d ∧
        ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
          (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
            ∃ A B : Set V, G.IsAnticompletePair A B ∧
              (c : ℕ∞) ≤ (G.induce A).chromaticNumber ∧
              (c : ℕ∞) ≤ (G.induce B).chromaticNumber := by
      intro t c
      by_cases htc : 1 ≤ t ∧ 1 ≤ c
      · obtain ⟨d, hd, hV⟩ := (elZaharErdosConjectureAt_iff_finite.{u}.mp (h t c)) htc.1 htc.2
        exact ⟨d, fun _ _ ↦ ⟨hd, hV⟩⟩
      · exact ⟨1, fun ht hc ↦ (htc ⟨ht, hc⟩).elim⟩
    choose f hf using h'
    exact ⟨f, fun t c ht hc ↦ hf t c ht hc⟩
  · rintro ⟨f, hf⟩ t c
    exact elZaharErdosConjectureAt_iff_finite.{u}.mpr fun ht hc ↦ ⟨f t c, hf t c ht hc⟩

/-- Functional-threshold form (`ℕ` via `ENat.toNat` and `cliqueNum < t`) of
`ElZaharErdosConjecture` over arbitrary finite vertex types in any universe. -/
theorem elZaharErdosConjecture_iff_exists_fun_toNat.{u} :
    ElZaharErdosConjecture ↔
      ∃ f : ℕ → ℕ → ℕ, ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
        1 ≤ f t c ∧
        ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
          f t c ≤ G.chromaticNumber.toNat → G.cliqueNum < t →
            ∃ A B : Set V, G.IsAnticompletePair A B ∧
              c ≤ (G.induce A).chromaticNumber.toNat ∧
              c ≤ (G.induce B).chromaticNumber.toNat := by
  have hcast : ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ),
      (k : ℕ∞) ≤ G.chromaticNumber ↔ k ≤ G.chromaticNumber.toNat := by
    intro V _ G k
    have _ : Fintype V := Fintype.ofFinite V
    have hne : G.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
    conv_lhs => rw [← ENat.natCast_toNat hne]
    exact Nat.cast_le
  rw [elZaharErdosConjecture_iff_exists_fun.{u}]
  refine exists_congr fun f ↦ forall_congr' fun t ↦ forall_congr' fun c ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦ ?_
  simp only [hcast, cliqueFree_iff_cliqueNum_lt]

/-- **Unconditional base case `t ≤ 2`** of the El-Zahar–Erdős conjecture: every `t`-clique-free
graph with `t ≤ 2` has chromatic number at most `1`, so taking `d = 2` holds vacuously. -/
theorem elZaharErdosConjectureAt_of_le_two {t c : ℕ} (ht : t ≤ 2) :
    ElZaharErdosConjectureAt t c := by
  intro _ _
  refine ⟨2, by omega, fun n G hchi hcf ↦ ?_⟩
  have hcf2 : G.CliqueFree 2 := hcf.mono ht
  have hbot : G = ⊥ := cliqueFree_two.mp hcf2
  have hne : G ≠ ⊥ := two_le_chromaticNumber_iff_ne_bot.mp (by exact_mod_cast hchi)
  exact (hne hbot).elim

/-- **Unconditional base case `c = 1`** of the El-Zahar–Erdős conjecture: for `t ≥ 1`, any
`t`-clique-free finite graph `G` with `χ(G) ≥ max 1 t` is not complete, hence admits two distinct
nonadjacent vertices forming an anticomplete pair of singletons. -/
theorem elZaharErdosConjectureAt_one (t : ℕ) : ElZaharErdosConjectureAt t 1 := by
  intro ht _
  refine ⟨max 1 t, le_max_left 1 t, fun n G hchi hcf ↦ ?_⟩
  by_cases ht1 : t = 1
  · subst ht1
    have _ : IsEmpty (Fin n) := cliqueFree_one.mp hcf
    simp only [max_self, Nat.cast_one, chromaticNumber_eq_zero_of_isEmpty] at hchi
    exact (by simp at hchi)
  · have ht2 : 2 ≤ t := by omega
    have hnot_top : G ≠ ⊤ := by
      intro htop
      subst htop
      have hcard_le : (t : ℕ∞) ≤ Fintype.card (Fin n) := by
        calc
          (t : ℕ∞) ≤ (max 1 t : ℕ) := by exact_mod_cast le_max_right 1 t
          _ ≤ (⊤ : SimpleGraph (Fin n)).chromaticNumber := hchi
          _ = Fintype.card (Fin n) := chromaticNumber_top
      have ht_le : t ≤ n := by simpa using hcard_le
      have hcf_card : (⊤ : SimpleGraph (Fin n)).CliqueFree n := hcf.mono ht_le
      exact hcf_card Finset.univ ⟨by simp [IsClique], by simp⟩
    have hex : ∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall
      push Not at hall
      exact hnot_top (by ext u v; simp only [top_adj]; exact ⟨fun h ↦ h.ne, hall u v⟩)
    obtain ⟨u, v, huv, hnadj⟩ := hex
    refine ⟨{u}, {v}, ⟨Set.disjoint_singleton.mpr huv, ?_⟩, ?_, ?_⟩
    · rintro a rfl b rfl; exact hnadj
    · have _ : Nonempty ({u} : Set (Fin n)) := ⟨⟨u, rfl⟩⟩
      have hne0 : (G.induce ({u} : Set (Fin n))).chromaticNumber ≠ 0 :=
        mt chromaticNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty _)
      exact Order.one_le_iff_ne_zero.mpr hne0
    · have _ : Nonempty ({v} : Set (Fin n)) := ⟨⟨v, rfl⟩⟩
      have hne0 : (G.induce ({v} : Set (Fin n))).chromaticNumber ≠ 0 :=
        mt chromaticNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty _)
      exact Order.one_le_iff_ne_zero.mpr hne0

end ElZaharErdosConjecture
end SimpleGraph

namespace Digraph
section NguyenScottSeymourConjecture

/-- The **Nguyen–Scott–Seymour tournament conjecture** at parameter `c`: there exists `d : ℕ` such
that every tournament `T` on `Fin n` with `d ≤ T.chromaticNumber` contains a complete pair `(A, B)`
with `c ≤ (T.induce A).chromaticNumber` and `c ≤ (T.induce B).chromaticNumber`. -/
def NguyenScottSeymourConjectureAt (c : ℕ) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament → d ≤ T.chromaticNumber →
    ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
      c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber

/-- Definitional unfolding of `Digraph.NguyenScottSeymourConjectureAt`. -/
lemma nguyenScottSeymourConjectureAt_def (c : ℕ) :
    NguyenScottSeymourConjectureAt c =
      (∃ d : ℕ, ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament → d ≤ T.chromaticNumber →
        ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
          c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) := rfl

theorem nguyenScottSeymourConjectureAt_iff {c : ℕ} :
    NguyenScottSeymourConjectureAt c ↔
      (∃ d : ℕ, ∀ (n : ℕ) (T : Digraph (Fin n)), T.IsTournament → d ≤ T.chromaticNumber →
        ∃ A B : Set (Fin n), T.IsCompletePair A B ∧
          c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber) := .rfl

/-- The **Nguyen–Scott–Seymour tournament conjecture** (2023): for every `c : ℕ`, there exists
`d : ℕ` such that every finite tournament `T` with `χ(T) ≥ d` contains a complete pair `(A, B)`
with `χ(T[A]), χ(T[B]) ≥ c`. -/
def NguyenScottSeymourConjecture : Prop := ∀ c : ℕ, NguyenScottSeymourConjectureAt c

/-- Definitional unfolding of `Digraph.NguyenScottSeymourConjecture`. -/
lemma nguyenScottSeymourConjecture_def :
    NguyenScottSeymourConjecture = ∀ c : ℕ, NguyenScottSeymourConjectureAt c := rfl

theorem nguyenScottSeymourConjecture_iff :
    NguyenScottSeymourConjecture ↔ ∀ c : ℕ, NguyenScottSeymourConjectureAt c := .rfl

private lemma iso_chromaticNumber_induce_eq {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) :
    (E.induce (φ '' S)).chromaticNumber = (D.induce S).chromaticNumber := by
  let ψ : (D.induce S).Iso (E.induce (φ '' S)) :=
    { toEquiv := Equiv.Set.imageOfInjOn φ S φ.injective.injOn
      map_rel_iff' := by
        intro x y
        rw [induce_adj, induce_adj]
        exact φ.map_rel_iff }
  exact ψ.chromaticNumber_eq.symm

/-- `NguyenScottSeymourConjectureAt c` is equivalent to the same statement quantified over
arbitrary finite vertex types `V` in any universe. -/
theorem nguyenScottSeymourConjectureAt_iff_finite.{u} {c : ℕ} :
    NguyenScottSeymourConjectureAt c ↔
      ∃ d : ℕ, ∀ (V : Type u) [Finite V] (T : Digraph V), T.IsTournament → d ≤ T.chromaticNumber →
        ∃ A B : Set V, T.IsCompletePair A B ∧
          c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber := by
  constructor
  · rintro ⟨d, hfin⟩
    refine ⟨d, fun V _ T hT hchi ↦ ?_⟩
    cases nonempty_fintype V
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let E : Digraph (Fin n) := ⟨fun i j ↦ T.Adj (e.symm i) (e.symm j)⟩
    let φ : T.Iso E := ⟨e, fun {x y} ↦ by simp [E]⟩
    have hE : E.IsTournament := φ.isTournament_iff.mp hT
    have hchiE : d ≤ E.chromaticNumber := φ.chromaticNumber_eq ▸ hchi
    obtain ⟨A', B', hcomp', hA', hB'⟩ := hfin n E hE hchiE
    let φs : E.Iso T := φ.symm
    refine ⟨φs '' A', φs '' B', (Iso.isCompletePair_iff φs).mpr hcomp', ?_, ?_⟩
    · rwa [iso_chromaticNumber_induce_eq φs A']
    · rwa [iso_chromaticNumber_induce_eq φs B']
  · rintro ⟨d, hV⟩
    refine ⟨d, fun n T hT hchi ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ T.Adj (e i) (e j)⟩
    let φ : E.Iso T := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    have hE : E.IsTournament := φ.isTournament_iff.mpr hT
    have hchiE : d ≤ E.chromaticNumber := φ.chromaticNumber_eq.symm ▸ hchi
    obtain ⟨A', B', hcomp', hA', hB'⟩ := hV (ULift.{u} (Fin n)) E hE hchiE
    refine ⟨φ '' A', φ '' B', (φ.isCompletePair_iff).mpr hcomp', ?_, ?_⟩
    · rwa [iso_chromaticNumber_induce_eq φ A']
    · rwa [iso_chromaticNumber_induce_eq φ B']

/-- Functional-threshold form of `NguyenScottSeymourConjecture` over arbitrary finite vertex types
in any universe. -/
theorem nguyenScottSeymourConjecture_iff_exists_fun.{u} :
    NguyenScottSeymourConjecture ↔
      ∃ f : ℕ → ℕ, ∀ c : ℕ,
        ∀ (V : Type u) [Finite V] (T : Digraph V), T.IsTournament → f c ≤ T.chromaticNumber →
          ∃ A B : Set V, T.IsCompletePair A B ∧
            c ≤ (T.induce A).chromaticNumber ∧ c ≤ (T.induce B).chromaticNumber := by
  constructor
  · intro h
    choose f hf using fun c ↦ nguyenScottSeymourConjectureAt_iff_finite.{u}.mp (h c)
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩ c
    exact nguyenScottSeymourConjectureAt_iff_finite.{u}.mpr ⟨f c, hf c⟩

/-- **Unconditional base case `c = 0`** of the Nguyen–Scott–Seymour conjecture: `d = 0` and
`A = B = ∅` work for every tournament. -/
theorem nguyenScottSeymourConjectureAt_zero : NguyenScottSeymourConjectureAt 0 := by
  refine ⟨0, fun n T _ _ ↦ ⟨∅, ∅, ?_, Nat.zero_le _, Nat.zero_le _⟩⟩
  rw [isCompletePair_iff]
  exact ⟨disjoint_bot_left, fun _ ha ↦ ha.elim⟩

/-- **Unconditional base case `c = 1`** of the Nguyen–Scott–Seymour conjecture: every tournament
with chromatic number at least `2` has at least two distinct vertices, hence contains an arc
`u → v` giving the singleton complete pair `({u}, {v})`. -/
theorem nguyenScottSeymourConjectureAt_one : NguyenScottSeymourConjectureAt 1 := by
  refine ⟨2, fun n T hT hchi ↦ ?_⟩
  have hnontriv : Nontrivial (Fin n) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have htrans : IsTrans (Fin n) T.Adj :=
      ⟨fun u v w huv _ ↦ (hT.isLoopless.ne_of_adj huv (Subsingleton.elim u v)).elim⟩
    have hle1 : T.chromaticNumber ≤ 1 :=
      hT.chromaticNumber_le_iff_acyclicColorable.mpr
        (acyclicColorable_one_iff.mpr (hT.isTrans_iff_isAcyclic.mp htrans))
    omega
  obtain ⟨u, v, huv⟩ := exists_pair_ne (Fin n)
  have harc : ∃ x y : Fin n, T.Adj x y :=
    (hT.adj_or_adj huv).elim (fun h ↦ ⟨u, v, h⟩) (fun h ↦ ⟨v, u, h⟩)
  obtain ⟨x, y, hxy⟩ := harc
  have hxy_ne : x ≠ y := hT.isLoopless.ne_of_adj hxy
  refine ⟨{x}, {y}, ?_, ?_, ?_⟩
  · rw [hT.isCompletePair_iff]
    exact ⟨Set.disjoint_singleton.mpr hxy_ne, by rintro a rfl b rfl; exact hxy⟩
  · have _ : Nonempty ({x} : Set (Fin n)) := ⟨⟨x, rfl⟩⟩
    have htr : IsTrans ({x} : Set (Fin n)) (T.induce {x}).Adj :=
      ⟨fun a b c hab _ ↦ ((hT.induce {x}).isLoopless.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
    rw [(hT.induce {x}).chromaticNumber_eq_one_of_isTrans htr]
  · have _ : Nonempty ({y} : Set (Fin n)) := ⟨⟨y, rfl⟩⟩
    have htr : IsTrans ({y} : Set (Fin n)) (T.induce {y}).Adj :=
      ⟨fun a b c hab _ ↦ ((hT.induce {y}).isLoopless.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
    rw [(hT.induce {y}).chromaticNumber_eq_one_of_isTrans htr]

end NguyenScottSeymourConjecture

/-! ### 4. Conditional Reduction: Nguyen–Scott–Seymour Implies El-Zahar–Erdős -/

section ConditionalReduction

private lemma chromaticNumber_induce_mono_of_isTournament {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) :
    (T.induce S₁).chromaticNumber ≤ (T.induce S₂).chromaticNumber := by
  have hle : (T.induce S₁).echromaticNumber ≤ (T.induce S₂).echromaticNumber :=
    le_echromaticNumber_iff_acyclicColorable.mpr fun n ⟨c, hc⟩ ↦
      echromaticNumber_le_iff_acyclicColorable.mpr
        ⟨fun x ↦ c ⟨x.val, hsub x.property⟩, fun a ↦ by
          let φ : ((T.induce S₁).induce ((fun x : S₁ ↦ c ⟨x.val, hsub x.property⟩) ⁻¹' {a})).Hom
              ((T.induce S₂).induce (c ⁻¹' {a})) :=
            ⟨fun x ↦ ⟨⟨x.val.val, hsub x.val.property⟩, x.property⟩, fun {x y} h ↦ by
              have h1 : (T.induce S₁).Adj x.val y.val := induce_adj.mp h
              have h2 : T.Adj x.val.val y.val.val := induce_adj.mp h1
              exact induce_adj.mpr (induce_adj.mpr h2)⟩
          exact φ.isAcyclic_of_codomain (hc a)⟩
  rwa [← (hT.induce S₁).natCast_chromaticNumber_eq_echromaticNumber,
    ← (hT.induce S₂).natCast_chromaticNumber_eq_echromaticNumber, Nat.cast_le] at hle

private lemma chromaticNumber_induce_union_le_of_isTournament {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (A B : Set V) :
    (T.induce (A ∪ B)).chromaticNumber ≤
      (T.induce A).chromaticNumber + (T.induce B).chromaticNumber := by
  classical
  obtain ⟨cA, hcA⟩ :=
    acyclicColorable_chromaticNumber_of_ne_top (hT.induce A).echromaticNumber_ne_top
  obtain ⟨cB, hcB⟩ :=
    acyclicColorable_chromaticNumber_of_ne_top (hT.induce B).echromaticNumber_ne_top
  let m := (T.induce A).chromaticNumber
  let n := (T.induce B).chromaticNumber
  refine (hT.induce (A ∪ B)).chromaticNumber_le_iff_acyclicColorable.mpr ?_
  let f : ↥(A ∪ B) → Fin (m + n) := fun x ↦
    if hx : x.val ∈ A then Fin.castAdd n (cA ⟨x.val, hx⟩)
    else Fin.natAdd m (cB ⟨x.val, x.property.resolve_left hx⟩)
  refine ⟨f, fun col ↦ ?_⟩
  by_cases hlt : col.val < m
  · let a : Fin m := ⟨col.val, hlt⟩
    have hxA : ∀ x : ↥(f ⁻¹' {col}), x.val.val ∈ A := fun x ↦ by
      by_contra hnot
      have hval := congrArg Fin.val (x.property : f x.val = col)
      simp only [f, hnot, ↓reduceDIte, Fin.val_natAdd] at hval; omega
    have hca : ∀ x : ↥(f ⁻¹' {col}), cA ⟨x.val.val, hxA x⟩ = a := fun x ↦ Fin.ext <| by
      have hval := congrArg Fin.val (x.property : f x.val = col)
      simpa [f, hxA x, a] using hval
    let φ : ((T.induce (A ∪ B)).induce (f ⁻¹' {col})).Hom
        ((T.induce A).induce (cA ⁻¹' {a})) :=
      ⟨fun x ↦ ⟨⟨x.val.val, hxA x⟩, hca x⟩, fun {x y} h ↦
        induce_adj.mpr (induce_adj.mpr (induce_adj.mp
            (induce_adj.mp h) : T.Adj x.val.val y.val.val))⟩
    exact φ.isAcyclic_of_codomain (hcA a)
  · have hge : m ≤ col.val := Nat.le_of_not_lt hlt
    let b : Fin n := ⟨col.val - m, by omega⟩
    have hxnotA : ∀ x : ↥(f ⁻¹' {col}), x.val.val ∉ A := fun x hxA ↦ by
      have hval := congrArg Fin.val (x.property : f x.val = col)
      simp only [f, hxA, ↓reduceDIte, Fin.val_castAdd] at hval
      have := (cA ⟨x.val.val, hxA⟩).isLt; omega
    have hcb : ∀ x : ↥(f ⁻¹' {col}), cB ⟨x.val.val, x.val.property.resolve_left (hxnotA x)⟩ =
        b := fun x ↦
      Fin.ext <| by
        have hval := congrArg Fin.val (x.property : f x.val = col)
        simp only [f, hxnotA x, ↓reduceDIte, Fin.val_natAdd] at hval
        change (cB ⟨x.val.val, x.val.property.resolve_left (hxnotA x)⟩).val = col.val - m; omega
    let φ : ((T.induce (A ∪ B)).induce (f ⁻¹' {col})).Hom
        ((T.induce B).induce (cB ⁻¹' {b})) :=
      ⟨fun x ↦ ⟨⟨x.val.val, x.val.property.resolve_left (hxnotA x)⟩, hcb x⟩, fun {x y} h ↦
        induce_adj.mpr (induce_adj.mpr (induce_adj.mp
            (induce_adj.mp h) : T.Adj x.val.val y.val.val))⟩
    exact φ.isAcyclic_of_codomain (hcB b)

private lemma chromaticNumber_induce_singleton_le_one_of_isTournament {V : Type*}
    {T : Digraph V} (hT : T.IsTournament) (v : V) :
    (T.induce ({v} : Set V)).chromaticNumber ≤ 1 := by
  have _ : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  have htr : IsTrans ({v} : Set V) (T.induce {v}).Adj :=
    ⟨fun a b c hab _ ↦ ((hT.induce {v}).isLoopless.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
  rw [(hT.induce {v}).chromaticNumber_eq_one_of_isTrans htr]

private lemma induce_backedgeTournament_eq {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (S : Set V) :
    (G.backedgeTournament ‹LinearOrder V›).induce S =
      (G.induce S).backedgeTournament inferInstance := by
  ext x y
  simp [induce_adj, SimpleGraph.backedgeTournament_adj]

/-- **Nguyen–Scott–Seymour implies El-Zahar–Erdős (standard Lean axioms conditional theorem)**:
  assuming the
Nguyen–Scott–Seymour conjecture for finite tournaments, the El-Zahar–Erdős conjecture holds for
all finite simple graphs. -/
theorem elZaharErdosConjecture_of_nguyenScottSeymourConjecture
    (h : NguyenScottSeymourConjecture) : SimpleGraph.ElZaharErdosConjecture := by
  intro t
  induction t with
  | zero =>
    intro c
    exact SimpleGraph.elZaharErdosConjectureAt_of_le_two (by omega)
  | succ t ih =>
    by_cases ht : t + 1 ≤ 2
    · intro c
      exact SimpleGraph.elZaharErdosConjectureAt_of_le_two ht
    · have ht2 : 2 ≤ t := by omega
      have ht1 : 1 ≤ t := by omega
      intro c _ hc
      obtain ⟨d_prev, hd_prev, hIH⟩ :=
        SimpleGraph.elZaharErdosConjectureAt_iff_finite.{0}.mp (ih c) ht1 hc
      let c' : ℕ := max c d_prev
      have hc'_pos : 1 ≤ c' := hc.trans (le_max_left c d_prev)
      obtain ⟨d₀, hNSS⟩ := h (2 * c')
      refine ⟨max 1 (t * d₀), le_max_left 1 (t * d₀), fun n G hchi hcf ↦ ?_⟩
      let l : LinearOrder (Fin n) := inferInstance
      let T : Digraph (Fin n) := G.backedgeTournament l
      have hT : T.IsTournament := G.isTournament_backedgeTournament l
      have hne_G : G.chromaticNumber ≠ ⊤ :=
        SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
      have hchi_nat : t * d₀ ≤ G.chromaticNumber.toNat := by
        have h0 : ((t * d₀ : ℕ) : ℕ∞) ≤ (max 1 (t * d₀) : ℕ) := by
          exact_mod_cast le_max_right 1 (t * d₀)
        have h1 : ((t * d₀ : ℕ) : ℕ∞) ≤ G.chromaticNumber := h0.trans hchi
        rwa [← ENat.natCast_toNat hne_G, Nat.cast_le] at h1
      have hcl_le : G.cliqueNum ≤ t :=
        Nat.lt_succ_iff.mp (SimpleGraph.cliqueFree_iff_cliqueNum_lt.mp hcf)
      have hmul_le : t * d₀ ≤ t * T.chromaticNumber :=
        hchi_nat.trans
          ((G.chromaticNumber_toNat_le_cliqueNum_mul_backedgeTournament l).trans
            (Nat.mul_le_mul_right T.chromaticNumber hcl_le))
      have hTchi : d₀ ≤ T.chromaticNumber := Nat.le_of_mul_le_mul_left hmul_le (by omega)
      obtain ⟨A, B, hcompT, hA, hB⟩ := hNSS n T hT hTchi
      obtain ⟨A', B', hA'_sub, hB'_sub, hA'_chi, hB'_chi, hord⟩ :=
        exists_ordered_split_of_subadditive l
          (f := fun S ↦ (T.induce S).chromaticNumber)
          (chromaticNumber_of_isEmpty _)
          (fun _ _ hsub ↦ chromaticNumber_induce_mono_of_isTournament hT hsub)
          (fun S₁ S₂ ↦ chromaticNumber_induce_union_le_of_isTournament hT S₁ S₂)
          (fun v ↦ chromaticNumber_induce_singleton_le_one_of_isTournament hT v)
          hc'_pos hA hB
      have hcompT' : T.IsCompletePair A' B' := hcompT.mono hA'_sub hB'_sub
      have hchi_le_G : ∀ S : Set (Fin n),
          ((T.induce S).chromaticNumber : ℕ∞) ≤ (G.induce S).chromaticNumber := by
        intro S
        have _ : Fintype ↥S := Fintype.ofFinite _
        have hneS : (G.induce S).chromaticNumber ≠ ⊤ :=
          SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce S).colorable_of_fintype⟩
        have hleS : (T.induce S).chromaticNumber ≤ (G.induce S).chromaticNumber.toNat := by
          rw [induce_backedgeTournament_eq G S]
          exact (G.induce S).chromaticNumber_backedgeTournament_le_toNat inferInstance
        rw [← ENat.natCast_toNat hneS, Nat.cast_le]
        exact hleS
      rcases hord with hAB | hBA
      · refine ⟨A', B',
          SimpleGraph.isAnticompletePair_of_isCompletePair_backedgeTournament l hcompT' hAB,
          ?_, ?_⟩
        · exact ((by exact_mod_cast (le_max_left c d_prev).trans hA'_chi) :
            (c : ℕ∞) ≤ ((T.induce A').chromaticNumber : ℕ∞)).trans (hchi_le_G A')
        · exact ((by exact_mod_cast (le_max_left c d_prev).trans hB'_chi) :
            (c : ℕ∞) ≤ ((T.induce B').chromaticNumber : ℕ∞)).trans (hchi_le_G B')
      · have hcompG' : G.IsCompleteBetween A' B' :=
          SimpleGraph.isCompleteBetween_of_isCompletePair_backedgeTournament l hcompT' hBA
        have hB'_ne : B'.Nonempty := by
          by_contra hempty
          have hB'_eq : B' = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
          rw [hB'_eq, chromaticNumber_of_isEmpty] at hB'_chi
          omega
        have hcfA' : (G.induce A').CliqueFree t := hcompG'.cliqueFree_induce hB'_ne hcf
        have hchiA' : (d_prev : ℕ∞) ≤ (G.induce A').chromaticNumber :=
          ((by exact_mod_cast (le_max_right c d_prev).trans hA'_chi) :
            (d_prev : ℕ∞) ≤ ((T.induce A').chromaticNumber : ℕ∞)).trans (hchi_le_G A')
        obtain ⟨X, Y, hantiXY, hX, hY⟩ := hIH (↥A') (G.induce A') hchiA' hcfA'
        have hind_iso : ∀ Z : Set A',
            (G.induce (Subtype.val '' Z)).chromaticNumber =
              ((G.induce A').induce Z).chromaticNumber := by
          intro Z
          let ψ : ((G.induce A').induce Z) ≃g G.induce (Subtype.val '' Z) :=
            { toEquiv := Equiv.Set.imageOfInjOn Subtype.val Z Subtype.val_injective.injOn
              map_rel_iff' := fun {_ _} ↦ Iff.rfl }
          exact (SimpleGraph.chromaticNumber_congr ψ).symm
        refine ⟨Subtype.val '' X, Subtype.val '' Y, hantiXY.induce_image, ?_, ?_⟩
        · rwa [hind_iso X]
        · rwa [hind_iso Y]

end ConditionalReduction
end Digraph
