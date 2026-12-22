module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

import Mathlib.Data.Finset.Card

/-!
# Digraph Clique Covers, Maximum Acyclic Induced Subdigraphs, and Greedy Peeling

Reusable Layer-3 foundations for directed clique covers, maximum acyclic induced subdigraphs
(`MAIS`), hereditary digraph classes, and the iterative clique-peeling lemma from Chawin–Haviv
(`arXiv:2408.08382`, Section 2):

1. **Directed cliques and directed clique number (`Digraph.IsClique`, `Digraph.cliqueNum`)**:
   a vertex subset `C ⊆ V` is a clique of a digraph `D` if every pair of distinct vertices in `C`
   is joined by arcs in both directions, equivalently a clique of `D.toSimpleGraphStrict`. We
   develop the full API for `Digraph.IsClique` and `Digraph.cliqueNum` (monotonicity, induced
   subdigraphs, arc reversal, loopless truncation, isomorphism invariance, `SimpleGraph.toDigraph`
   bridges, and `cliqueNum ≤ 1` for oriented digraphs and tournaments).
2. **Acyclic induced subdigraphs and MAIS (`Digraph.mais`)**:
   the maximum size `Digraph.mais D` of a finite vertex subset `S` whose induced subdigraph
   `D.induce S` is acyclic, together with sink/source insertion laws, induced-subdigraph
   monotonicity, `SimpleGraph.toDigraph` identification `G.toDigraph.mais = G.indepNum`, the
   loopless non-degeneracy bound `1 ≤ D.mais`, and the intersection bound `|I ∩ C| ≤ 1`.
3. **Directed clique partitions and clique cover number (`Digraph.IsCliquePartition`,
   `Digraph.IsCliqueCoverable`, `Digraph.cliqueCoverNumber`)**:
   partitions of `V` into directed cliques, equivalence with `D.toSimpleGraphStrict` clique
   covers, finite-to-`ℕ` coverability, the fundamental sandwich inequality
   `D.mais ≤ D.cliqueCoverNumber`, and exact evaluation on oriented digraphs.
4. **Hereditary digraph classes (`Digraph.DigraphClass`, `Digraph.IsDigraphClass`,
   `Digraph.IsHereditaryDigraphClass`)** and `SimpleGraph.Iso.toDigraph` /
   `SimpleGraph.toDigraph_induce` bridges.
5. **Iterative clique peeling (`Lemma 2.1`) and boundary/non-loopless witnesses**:
   constructive list-based greedy clique peeling `Digraph.peelCliqueCover` and
   `Digraph.iterativeCliqueCover`, the harmonic-style length bound
   `|(iterativeCliqueCover)| ≤ (∑ i ∈ Icc 1 n, (f i)⁻¹) * M`, the existential hereditary
   corollary in both multiplicative (`f n ≤ |C| * MAIS`) and loopless division (`f n / MAIS ≤ |C|`)
   forms, the `(⊤: Digraph Unit)` non-loopless `/ 0` guard witness, and exact invariants on
   `Digraph.cycTournamentFinThree`.

## Main declarations

- `Digraph.IsClique`, `Digraph.cliqueNum`, `Digraph.IsOriented.cliqueNum_le_one`
- `Digraph.mais`, `Digraph.mais_toDigraph`, `Digraph.IsLoopless.one_le_mais`,
  `Digraph.IsAcyclic.induce_insert_of_isSink`, `Digraph.IsAcyclic.induce_insert_of_isSource`
- `Digraph.IsCliquePartition`, `Digraph.IsCliqueCoverable`, `Digraph.cliqueCoverNumber`,
  `Digraph.mais_le_cliqueCoverNumber`, `Digraph.mais_le_toNat_cliqueCoverNumber`
- `Digraph.DigraphClass`, `Digraph.IsDigraphClass`, `Digraph.IsHereditaryDigraphClass`,
  `SimpleGraph.Iso.toDigraph`, `SimpleGraph.toDigraph_induce`
- `Digraph.peelCliqueCover`, `Digraph.iterativeCliqueCover`,
  `Digraph.iterativeCliqueCover_isCliqueCoverable`, `Digraph.iterativeCliqueCover_length_le`,
  `Digraph.cliqueCoverNumber_toNat_le_of_forall_clique_mul_mais`,
  `Digraph.cliqueCoverNumber_toNat_le_of_forall_clique_div_mais`
- `Digraph.not_cliqueCoverNumber_le_of_not_isLoopless_top_unit`,
  `Digraph.cliqueCoverNumber_cycTournamentFinThree`, `Digraph.mais_cycTournamentFinThree`

-:
  - `Digraph.IsClique`, `Digraph.cliqueNum`,
    `Digraph.mais`.
  - Section 1 & Section 2 APIs, `mais_toDigraph`,
    `IsLoopless.one_le_mais`, `IsAcyclic.induce_insert_of_isSink`,
    `IsAcyclic.induce_insert_of_isSource`.
  - `Digraph.IsCliquePartition`, `Digraph.IsCliqueCoverable`,
    `Digraph.cliqueCoverNumber`, `Digraph.DigraphClass`, `Digraph.IsDigraphClass`,
    `Digraph.IsHereditaryDigraphClass`.
  - Section 3 & Section 4 APIs,
    `Digraph.mais_le_cliqueCoverNumber`, `Digraph.IsOriented.cliqueCoverNumber_eq_natCard`.
  - (also `lemma:IterativeCC` in
    `arXiv:2408.08382`): `Digraph.peelCliqueCover`, `Digraph.iterativeCliqueCover`,
    `Digraph.iterativeCliqueCover_isCliqueCoverable`, `Digraph.iterativeCliqueCover_length_le`,
    `Digraph.cliqueCoverNumber_toNat_le_of_forall_clique_mul_mais`,
    `Digraph.cliqueCoverNumber_toNat_le_of_forall_clique_div_mais`.
  -
    `Digraph.not_cliqueCoverNumber_le_of_not_isLoopless_top_unit`,
    `Digraph.cliqueNum_cycTournamentFinThree`, `Digraph.mais_cycTournamentFinThree`,
    `Digraph.cliqueCoverNumber_cycTournamentFinThree`.
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Directed Cliques and Directed Clique Number -/

section DirectedCliques

variable {V W : Type*}

private lemma toSimpleGraphStrict_adj_iff (D : Digraph V) (u v : V) :
    D.toSimpleGraphStrict.Adj u v ↔ u ≠ v ∧ D.Adj u v ∧ D.Adj v u := Iff.rfl

/-- Strict underlying simple graph commutes with vertex induction. -/
@[simp]
theorem toSimpleGraphStrict_induce (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphStrict = D.toSimpleGraphStrict.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [toSimpleGraphStrict_adj_iff, SimpleGraph.induce_adj, induce_adj, ne_eq,
    Subtype.mk.injEq]

/-- A digraph isomorphism induces an isomorphism between strict underlying simple graphs. -/
def Iso.toSimpleGraphStrict {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.toSimpleGraphStrict ≃g E.toSimpleGraphStrict where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [toSimpleGraphStrict_adj_iff, RelIso.coe_fn_toEquiv, ne_eq, φ.injective.eq_iff,
      φ.map_rel_iff]

/-- Evaluation of `φ.toSimpleGraphStrict` agrees with `φ`. -/
@[simp]
theorem Iso.toSimpleGraphStrict_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.toSimpleGraphStrict v = φ v := rfl

/-- Evaluation of `φ.toSimpleGraphStrict.symm` agrees with `φ.symm`. -/
@[simp]
theorem Iso.toSimpleGraphStrict_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.toSimpleGraphStrict.symm w = φ.symm w := rfl

/-- A digraph embedding induces a simple-graph embedding between strict underlying graphs. -/
def Embedding.toSimpleGraphStrict {D : Digraph V} {E : Digraph W} (f : D.Embedding E) :
    D.toSimpleGraphStrict ↪g E.toSimpleGraphStrict where
  toEmbedding := f.toEmbedding
  map_rel_iff' {u v} := by
    simp only [toSimpleGraphStrict_adj_iff, RelEmbedding.coe_toEmbedding, ne_eq,
      f.injective.eq_iff, f.map_rel_iff]

/-- Evaluation of `f.toSimpleGraphStrict` agrees with `f`. -/
@[simp]
theorem Embedding.toSimpleGraphStrict_apply {D : Digraph V} {E : Digraph W} (f : D.Embedding E)
    (v : V) : f.toSimpleGraphStrict v = f v := rfl

/-- A set `C ⊆ V` is a **directed clique** of a digraph `D` if every pair of distinct vertices
in `C` is joined by directed arcs in both directions. -/
def IsClique (D : Digraph V) (C : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → D.Adj u v ∧ D.Adj v u

/-- Definitional expansion of `Digraph.IsClique`. -/
lemma isClique_def (D : Digraph V) (C : Set V) :
    D.IsClique C = ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → D.Adj u v ∧ D.Adj v u := rfl

/-- Logical characterization of `Digraph.IsClique`. -/
theorem isClique_iff {D : Digraph V} {C : Set V} :
    D.IsClique C ↔ ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → D.Adj u v ∧ D.Adj v u := Iff.rfl

/-- Unidirectional characterization of `Digraph.IsClique`: every ordered pair of distinct
vertices in `C` is joined by a directed arc. -/
theorem isClique_iff_forall_adj {D : Digraph V} {C : Set V} :
    D.IsClique C ↔ ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → D.Adj u v :=
  ⟨fun h _ hu _ hv hne ↦ (h hu hv hne).1, fun h _ hu _ hv hne ↦ ⟨h hu hv hne, h hv hu hne.symm⟩⟩

/-- A vertex subset is a directed clique of `D` if and only if it is a clique of
`D.toSimpleGraphStrict`. -/
@[grind =]
theorem isClique_iff_toSimpleGraphStrict {D : Digraph V} {C : Set V} :
    D.IsClique C ↔ D.toSimpleGraphStrict.IsClique C := by
  rw [isClique_iff, SimpleGraph.isClique_iff]
  refine ⟨fun h u hu v hv hne ↦ ⟨hne, h hu hv hne⟩, fun h u hu v hv hne ↦ (h hu hv hne).2⟩

/-- The empty set is a clique of every digraph. -/
@[simp]
theorem isClique_empty (D : Digraph V) : D.IsClique ∅ := fun _ h ↦ False.elim h

/-- Every singleton set is a clique of every digraph. -/
@[simp]
theorem isClique_singleton (D : Digraph V) (v : V) : D.IsClique {v} := by
  intro _ hu _ hv hne
  simp only [Set.mem_singleton_iff] at hu hv
  exact absurd (hu.trans hv.symm) hne

/-- Every subsingleton vertex set is a directed clique. -/
theorem IsClique.of_subsingleton {D : Digraph V} {C : Set V} (hC : C.Subsingleton) :
    D.IsClique C := fun _ hu _ hv hne ↦ absurd (hC hu hv) hne

/-- Subsets of a directed clique are directed cliques. -/
theorem IsClique.subset {D : Digraph V} {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂) (h : D.IsClique C₂) :
    D.IsClique C₁ := fun _ hu _ hv hne ↦ h (hsub hu) (hsub hv) hne

/-- Directed cliques are upward monotone under spanning subdigraph inclusion. -/
theorem IsClique.mono {D₁ D₂ : Digraph V} {C : Set V} (hle : D₁ ≤ D₂) (h : D₁.IsClique C) :
    D₂.IsClique C := fun _ hu _ hv hne ↦ ⟨hle (h hu hv hne).1, hle (h hu hv hne).2⟩

/-- Inserting a vertex joined in both directions to every member of a clique yields a clique. -/
theorem IsClique.insert {D : Digraph V} {u : V} {C : Set V} (hC : D.IsClique C)
    (hu : ∀ v ∈ C, u ≠ v → D.Adj u v ∧ D.Adj v u) : D.IsClique (insert u C) := by
  intro x hx y hy hxy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hu y hy hxy
  · exact (hu x hx hxy.symm).symm
  · exact hC hx hy hxy

/-- Every vertex subset is a directed clique in `⊤ : Digraph V`. -/
@[simp]
theorem isClique_top (C : Set V) : (⊤ : Digraph V).IsClique C := fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- Only subsingletons are directed cliques in `⊥ : Digraph V`. -/
@[simp]
theorem isClique_bot_iff {C : Set V} : (⊥ : Digraph V).IsClique C ↔ C.Subsingleton := by
  rw [isClique_iff_toSimpleGraphStrict, toSimpleGraphStrict_bot, SimpleGraph.isClique_bot_iff]

/-- Arc reversal preserves and reflects directed cliques. -/
@[simp]
theorem isClique_reverse_iff {D : Digraph V} {C : Set V} : D.reverse.IsClique C ↔ D.IsClique C := by
  rw [isClique_iff_toSimpleGraphStrict, isClique_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_reverse]

/-- Loopless truncation preserves and reflects directed cliques. -/
@[simp]
theorem isClique_loopless_iff {D : Digraph V} {C : Set V} :
    D.loopless.IsClique C ↔ D.IsClique C := by
  rw [isClique_iff_toSimpleGraphStrict, isClique_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_loopless]

/-- Directed cliques in `G.toDigraph` coincide with cliques in `G`. -/
@[simp]
theorem isClique_toDigraph_iff (G : SimpleGraph V) (C : Set V) :
    G.toDigraph.IsClique C ↔ G.IsClique C := by
  rw [isClique_iff_toSimpleGraphStrict, G.toSimpleGraphStrict_toDigraph]

/-- A subset of `S` is a clique of `D.induce S` if and only if its image in `V` is a clique
of `D`. -/
@[simp]
theorem isClique_induce_iff {D : Digraph V} {S : Set V} {T : Set S} :
    (D.induce S).IsClique T ↔ D.IsClique (Subtype.val '' T) := by
  rw [isClique_iff_toSimpleGraphStrict, isClique_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_induce, SimpleGraph.isClique_induce_iff]

/-- Digraph isomorphisms map directed cliques to directed cliques. -/
theorem Iso.isClique_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {C : Set V} :
    E.IsClique (φ '' C) ↔ D.IsClique C := by
  rw [isClique_iff_toSimpleGraphStrict, isClique_iff_toSimpleGraphStrict]
  constructor
  · intro h u hu v hv hne
    have hmu : φ u ∈ φ '' C := ⟨u, hu, rfl⟩
    have hmv : φ v ∈ φ '' C := ⟨v, hv, rfl⟩
    exact (φ.toSimpleGraphStrict.map_adj_iff).mp (h hmu hmv (φ.injective.ne hne))
  · intro h x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact (φ.toSimpleGraphStrict.map_adj_iff).mpr (h hu hv fun heq ↦ hne (congrArg φ heq))

/-- The **directed clique number** `ω(D)` of a digraph `D`, defined as the maximum cardinality of a
directed clique of `D` (equivalently `D.toSimpleGraphStrict.cliqueNum`). -/
noncomputable def cliqueNum (D : Digraph V) : ℕ := D.toSimpleGraphStrict.cliqueNum

/-- Definitional expansion of `Digraph.cliqueNum`. -/
lemma cliqueNum_def (D : Digraph V) : D.cliqueNum = D.toSimpleGraphStrict.cliqueNum := rfl

/-- `sSup` characterization of `Digraph.cliqueNum` directly over directed cliques. -/
theorem cliqueNum_eq_sSup (D : Digraph V) :
    D.cliqueNum = sSup {n : ℕ | ∃ s : Finset V, D.IsClique (s : Set V) ∧ s.card = n} := by
  rw [cliqueNum_def, SimpleGraph.cliqueNum]
  congr 1; ext n
  simp only [Set.mem_ofPred_eq, SimpleGraph.isNClique_iff, isClique_iff_toSimpleGraphStrict]

/-- Every finite directed clique has cardinality at most `D.cliqueNum`. -/
theorem IsClique.card_le_cliqueNum [Finite V] {D : Digraph V} {s : Finset V}
    (hs : D.IsClique (s : Set V)) : s.card ≤ D.cliqueNum :=
  (isClique_iff_toSimpleGraphStrict.mp hs).card_le_cliqueNum

/-- Every finite directed clique `C : Set V` satisfies `C.ncard ≤ D.cliqueNum`. -/
theorem IsClique.ncard_le_cliqueNum [Finite V] {D : Digraph V} {C : Set V} (hC : D.IsClique C) :
    C.ncard ≤ D.cliqueNum := by
  have := Set.toFinite C
  rw [Set.ncard_eq_toFinset_card C this]
  exact IsClique.card_le_cliqueNum (s := this.toFinset) (by simpa using hC)

/-- Attainment of `D.cliqueNum` by a finite directed clique. -/
theorem exists_finset_isClique_card_eq_cliqueNum (D : Digraph V) :
    ∃ s : Finset V, D.IsClique (s : Set V) ∧ s.card = D.cliqueNum := by
  obtain ⟨s, hs⟩ := D.toSimpleGraphStrict.exists_isNClique_cliqueNum
  exact ⟨s, isClique_iff_toSimpleGraphStrict.mpr hs.isClique, hs.card_eq⟩

/-- The directed clique number never exceeds `Nat.card V` on a finite vertex type. -/
theorem cliqueNum_le_natCard [Finite V] (D : Digraph V) : D.cliqueNum ≤ Nat.card V :=
  D.toSimpleGraphStrict.cliqueNum_le_natCard

/-- On a nonempty finite vertex type, every digraph has directed clique number at least `1`. -/
theorem one_le_cliqueNum [Finite V] [Nonempty V] (D : Digraph V) : 1 ≤ D.cliqueNum :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero D.toSimpleGraphStrict.cliqueNum_ne_zero_of_finite)

/-- On an empty vertex type, `D.cliqueNum = 0`. -/
@[simp]
theorem cliqueNum_of_isEmpty [IsEmpty V] (D : Digraph V) : D.cliqueNum = 0 :=
  D.toSimpleGraphStrict.cliqueNum_of_isEmpty

/-- The complete digraph on `V` has directed clique number `Nat.card V`. -/
@[simp]
theorem cliqueNum_top (V : Type*) : (⊤ : Digraph V).cliqueNum = Nat.card V := by
  rw [cliqueNum_def, toSimpleGraphStrict_top, SimpleGraph.cliqueNum_top]

/-- The empty digraph on a nonempty finite vertex type has directed clique number `1`. -/
@[simp]
theorem cliqueNum_bot [Nonempty V] [Finite V] : (⊥ : Digraph V).cliqueNum = 1 := by
  rw [cliqueNum_def, toSimpleGraphStrict_bot, SimpleGraph.cliqueNum_bot]

/-- Arc reversal preserves the directed clique number. -/
@[simp]
theorem cliqueNum_reverse (D : Digraph V) : D.reverse.cliqueNum = D.cliqueNum := by
  rw [cliqueNum_def, cliqueNum_def, toSimpleGraphStrict_reverse]

/-- Loopless truncation preserves the directed clique number. -/
@[simp]
theorem cliqueNum_loopless (D : Digraph V) : D.loopless.cliqueNum = D.cliqueNum := by
  rw [cliqueNum_def, cliqueNum_def, toSimpleGraphStrict_loopless]

/-- The bidirected digraph `G.toDigraph` has the same clique number as `G`. -/
@[simp]
theorem cliqueNum_toDigraph (G : SimpleGraph V) : G.toDigraph.cliqueNum = G.cliqueNum := by
  rw [cliqueNum_def, G.toSimpleGraphStrict_toDigraph]

/-- Inducing on a vertex subset cannot increase the directed clique number. -/
theorem cliqueNum_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).cliqueNum ≤ D.cliqueNum := by
  rw [cliqueNum_def, cliqueNum_def, toSimpleGraphStrict_induce]
  exact D.toSimpleGraphStrict.cliqueNum_induce_le S

/-- Adding arcs cannot decrease the directed clique number. -/
theorem cliqueNum_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.cliqueNum ≤ D₂.cliqueNum := by
  obtain ⟨s, hs, hcard⟩ := D₁.exists_finset_isClique_card_eq_cliqueNum
  exact hcard ▸ (hs.mono h).card_le_cliqueNum

private lemma map_isNClique_strict {A B : Type*} {G : Digraph A} {H : Digraph B} (ψ : G.Iso H)
    {n : ℕ} {s : Finset A} (hs : G.toSimpleGraphStrict.IsNClique n s) :
    H.toSimpleGraphStrict.IsNClique n (s.map ψ.toSimpleGraphStrict.toEquiv.toEmbedding) := by
  rw [SimpleGraph.isNClique_iff, Finset.card_map, Finset.coe_map]
  refine ⟨fun x hx y hy hxy ↦ ?_, hs.card_eq⟩
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  exact ψ.toSimpleGraphStrict.map_adj_iff.mpr
    (hs.isClique ha hb fun hab ↦ hxy (congrArg ψ.toSimpleGraphStrict hab))

/-- Digraph isomorphisms preserve the directed clique number. -/
theorem Iso.cliqueNum_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.cliqueNum = E.cliqueNum := by
  have heq : {n | ∃ s, D.toSimpleGraphStrict.IsNClique n s} =
      {n | ∃ t, E.toSimpleGraphStrict.IsNClique n t} := Set.ext fun n ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨_, map_isNClique_strict φ hs⟩,
      fun ⟨t, ht⟩ ↦ ⟨_, map_isNClique_strict (φ.symm : E.Iso D) ht⟩⟩
  simp only [cliqueNum_def, SimpleGraph.cliqueNum, heq]

/-- Every oriented (asymmetric) digraph has directed clique number at most `1`. -/
theorem IsOriented.cliqueNum_le_one {D : Digraph V} (hD : D.IsOriented) :
    D.cliqueNum ≤ 1 := by
  obtain ⟨s, hs, hcard⟩ := D.exists_finset_isClique_card_eq_cliqueNum
  rw [← hcard, Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  exact hD.not_adj_symm (hs ha hb hne).1 (hs ha hb hne).2

/-- Every oriented digraph on a nonempty finite vertex type has directed clique number `1`. -/
theorem IsOriented.cliqueNum_eq_one [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented) :
    D.cliqueNum = 1 :=
  le_antisymm hD.cliqueNum_le_one D.one_le_cliqueNum

end DirectedCliques

/-! ### 2. Acyclic Induced Subdigraphs and MAIS -/

section AcyclicAndMais

variable {V W : Type*}

/-- Any loopless digraph on a subsingleton vertex type is acyclic. -/
theorem isAcyclic_of_subsingleton_of_isLoopless [Subsingleton V] {D : Digraph V}
    (hloop : D.IsLoopless) : D.IsAcyclic := by
  rw [isAcyclic_iff]
  intro v hv
  obtain ⟨u, huv, -⟩ := TransGen.head'_iff.mp hv
  exact hloop.ne_of_adj huv (Subsingleton.elim v u)

/-- Extending an acyclic induced subdigraph by a vertex `u` with no self-loop and no outgoing arcs
into `S` (so `u` is a sink in `insert u S`) preserves acyclicity. -/
theorem IsAcyclic.induce_insert_of_isSink {D : Digraph V} {S : Set V} {u : V}
    (hS : (D.induce S).IsAcyclic) (hloop : ¬ D.Adj u u) (hout : ∀ v ∈ S, ¬ D.Adj u v) :
    (D.induce (insert u S)).IsAcyclic := by
  have no_out : ∀ {x y : (insert u S : Set V)},
      TransGen (D.induce (insert u S)).Adj x y → x.val ≠ u := by
    intro x y hxy
    induction hxy with
    | @single b hadj =>
      intro hxu
      have hadj0 : D.Adj x.val b.val := induce_adj.mp hadj
      rw [hxu] at hadj0
      rcases b.property with hyu | hy
      · rw [hyu] at hadj0; exact hloop hadj0
      · exact hout b.val hy hadj0
    | tail _ _ ih => exact ih
  have lift_S : ∀ {x y : (insert u S : Set V)} (hx : x.val ∈ S) (hy : y.val ∈ S),
      TransGen (D.induce (insert u S)).Adj x y →
        TransGen (D.induce S).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
    intro x y hx hy hxy
    induction hxy with
    | single hadj =>
      have hadj0 : D.Adj x.val _ := induce_adj.mp hadj
      exact .single (induce_adj.mpr hadj0)
    | @tail b c _ hbc ih =>
      have hb_ne : b.val ≠ u := by
        intro hbu
        have hadj0 : D.Adj b.val c.val := induce_adj.mp hbc
        rw [hbu] at hadj0
        rcases c.property with hcu | hcS
        · rw [hcu] at hadj0; exact hloop hadj0
        · exact hout c.val hcS hadj0
      have hbS : b.val ∈ S := b.property.resolve_left hb_ne
      have hbc0 : D.Adj b.val c.val := induce_adj.mp hbc
      exact (ih hbS).tail (induce_adj.mpr hbc0)
  rw [isAcyclic_iff]
  rintro ⟨x, hx⟩ hxx
  rcases hx with rfl | hxS
  · exact no_out hxx rfl
  · exact hS ⟨x, hxS⟩ (lift_S hxS hxS hxx)

/-- Extending an acyclic induced subdigraph by a vertex `u` with no self-loop and no incoming arcs
from `S` (so `u` is a source in `insert u S`) preserves acyclicity. -/
theorem IsAcyclic.induce_insert_of_isSource {D : Digraph V} {S : Set V} {u : V}
    (hS : (D.induce S).IsAcyclic) (hloop : ¬ D.Adj u u) (hin : ∀ v ∈ S, ¬ D.Adj v u) :
    (D.induce (insert u S)).IsAcyclic := by
  have heq1 : D.reverse.induce S = (D.induce S).reverse := by ext; simp [induce_adj]
  have heq2 : D.reverse.induce (insert u S) = (D.induce (insert u S)).reverse := by
    ext; simp [induce_adj]
  have hrev : (D.reverse.induce S).IsAcyclic := by rw [heq1, isAcyclic_reverse_iff]; exact hS
  have hins := hrev.induce_insert_of_isSink hloop fun v hv ↦ hin v hv
  rwa [heq2, isAcyclic_reverse_iff] at hins

/-- An induced subdigraph `G.toDigraph.induce S` is acyclic if and only if `S` is an independent
set of the simple graph `G`. -/
theorem isAcyclic_induce_toDigraph_iff (G : SimpleGraph V) (S : Set V) :
    (G.toDigraph.induce S).IsAcyclic ↔ G.IsIndepSet S := by
  constructor
  · intro h u hu v hv _ hadj
    have h1 : (G.toDigraph.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := induce_adj.mpr hadj
    have h2 : (G.toDigraph.induce S).Adj ⟨v, hv⟩ ⟨u, hu⟩ := induce_adj.mpr hadj.symm
    exact h.isOriented.not_adj_symm h1 h2
  · intro h
    have hbot : G.toDigraph.induce S = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, SimpleGraph.toDigraph_adj, bot_adj, iff_false]
      intro hadj
      exact h hu hv (G.ne_of_adj hadj) hadj
    rw [hbot]; exact isAcyclic_bot

/-- The **maximum acyclic induced subdigraph size** `MAIS(D)` of a digraph `D`, defined as the
supremum of cardinalities of finite vertex subsets inducing an acyclic subdigraph. -/
noncomputable def mais (D : Digraph V) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n}

/-- Definitional expansion of `Digraph.mais`. -/
lemma mais_def (D : Digraph V) :
    D.mais = sSup {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n} := rfl

private lemma mais_bddAbove [Finite V] (D : Digraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n} :=
  ⟨Nat.card V, fun _ ⟨S, _, hcard⟩ ↦ hcard ▸ S.card_le_natCard⟩

/-- Every finite acyclic induced subset has cardinality at most `D.mais`. -/
theorem IsAcyclic.card_le_mais [Finite V] {D : Digraph V} {S : Finset V}
    (hS : (D.induce (S : Set V)).IsAcyclic) : S.card ≤ D.mais :=
  le_csSup (mais_bddAbove D) ⟨S, hS, rfl⟩

/-- Every vertex subset inducing an acyclic subdigraph of a finite digraph satisfies
`S.ncard ≤ D.mais`. -/
theorem IsAcyclic.ncard_le_mais [Finite V] {D : Digraph V} {S : Set V}
    (hS : (D.induce S).IsAcyclic) : S.ncard ≤ D.mais := by
  have hfin := Set.toFinite S
  rw [Set.ncard_eq_toFinset_card S hfin]
  have hS' : (D.induce (hfin.toFinset : Set V)).IsAcyclic := by
    rwa [Set.Finite.coe_toFinset]
  exact hS'.card_le_mais

/-- Attainment of `D.mais` by a finite acyclic induced subset. -/
theorem exists_finset_isAcyclic_induce_card_eq_mais (D : Digraph V) :
    ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = D.mais := by
  have h0 : (D.induce ((∅ : Finset V) : Set V)).IsAcyclic := by
    rw [isAcyclic_iff]; rintro ⟨x, hx⟩ _; simp at hx
  by_cases h : BddAbove {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n}
  · have hne : {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n}.Nonempty :=
      ⟨0, ∅, h0, Finset.card_empty⟩
    exact Nat.sSup_mem hne h
  · rw [mais_def, Nat.sSup_of_not_bddAbove h]
    exact ⟨∅, h0, Finset.card_empty⟩

/-- On a finite vertex type, `D.mais ≤ Nat.card V`. -/
theorem mais_le_natCard [Finite V] (D : Digraph V) : D.mais ≤ Nat.card V :=
  csSup_le' fun _ ⟨S, _, hcard⟩ ↦ hcard ▸ S.card_le_natCard

/-- A finite digraph is acyclic if and only if `D.mais = Nat.card V`. -/
theorem mais_eq_natCard_iff_isAcyclic [Finite V] (D : Digraph V) :
    D.mais = Nat.card V ↔ D.IsAcyclic := by
  have := Fintype.ofFinite V
  constructor
  · intro h
    obtain ⟨S, hS, hcard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
      rw [hcard, h, Nat.card_eq_fintype_card])
    let e : D.Iso (D.induce (S : Set V)) :=
      { toFun := fun v ↦ ⟨v, hSuniv ▸ Finset.mem_univ v⟩
        invFun := fun v ↦ v.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro _ _; simp [induce_adj] }
    exact (Iso.isAcyclic_iff e).mpr hS
  · intro h
    refine le_antisymm D.mais_le_natCard ?_
    have hcard : (Finset.univ : Finset V).card = Nat.card V := by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
    exact hcard ▸ (h.induce _).card_le_mais

/-- On an empty vertex type, `D.mais = 0`. -/
@[simp]
theorem mais_of_isEmpty [IsEmpty V] (D : Digraph V) : D.mais = 0 :=
  Nat.le_zero.mp <| csSup_le' fun _ ⟨S, _, hcard⟩ ↦ by simp [S.eq_empty_of_isEmpty, ← hcard]

/-- The empty digraph on a finite vertex type has `MAIS` equal to `Nat.card V`. -/
@[simp]
theorem mais_bot [Finite V] : (⊥ : Digraph V).mais = Nat.card V :=
  (mais_eq_natCard_iff_isAcyclic ⊥).mpr isAcyclic_bot

/-- The complete digraph `⊤` (with self-loops at every vertex) has `MAIS` equal to `0`. -/
@[simp]
theorem mais_top (V : Type*) : (⊤ : Digraph V).mais = 0 := by
  rw [mais_def]
  have hsub : {n : ℕ | ∃ S : Finset V, ((⊤ : Digraph V).induce (S : Set V)).IsAcyclic ∧
      S.card = n} ⊆ {0} := by
    rintro n ⟨S, hS, rfl⟩
    by_cases hSne : S.Nonempty
    · obtain ⟨v, hv⟩ := hSne
      exact False.elim (hS ⟨v, hv⟩ (TransGen.single (induce_adj.mpr trivial)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
  exact Nat.le_zero.mp (csSup_le' fun n hn ↦ Set.mem_singleton_iff.mp (hsub hn) ▸ le_rfl)

/-- Arc reversal preserves `MAIS`. -/
@[simp]
theorem mais_reverse (D : Digraph V) : D.reverse.mais = D.mais := by
  simp only [mais_def]
  congr 1; ext n
  refine exists_congr fun S ↦ and_congr_left' ?_
  have heq : D.reverse.induce (S : Set V) = (D.induce (S : Set V)).reverse := by
    ext; simp [induce_adj]
  rw [heq, isAcyclic_reverse_iff]

/-- For every simple graph `G`, `G.toDigraph.mais = G.indepNum`. -/
@[simp]
theorem mais_toDigraph (G : SimpleGraph V) : G.toDigraph.mais = G.indepNum := by
  rw [mais_def, SimpleGraph.indepNum]
  congr 1; ext n
  refine exists_congr fun S ↦ ?_
  rw [SimpleGraph.isNIndepSet_iff, isAcyclic_induce_toDigraph_iff]

/-- Inducing on a vertex subset cannot increase `MAIS`. -/
theorem mais_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).mais ≤ D.mais := by
  classical
  obtain ⟨T, hT, hcard⟩ := (D.induce S).exists_finset_isAcyclic_induce_card_eq_mais
  let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'_card : T'.card = (D.induce S).mais := by rw [Finset.card_map, hcard]
  let e : (D.induce S).induce (T : Set S) |>.Iso (D.induce (T' : Set V)) :=
    { toFun := fun x ↦ ⟨x.val.val, by simp [T']⟩
      invFun := fun y ↦ ⟨⟨y.val, by
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.property; exact hx ▸ x.property⟩, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
        exact (Subtype.ext hxy : x = ⟨y.val, _⟩) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp [induce_adj] }
  exact hT'_card ▸ ((Iso.isAcyclic_iff e).mp hT).card_le_mais

/-- Adding arcs cannot increase `MAIS`. -/
theorem mais_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : D₂.mais ≤ D₁.mais := by
  obtain ⟨S, hS, hcard⟩ := D₂.exists_finset_isAcyclic_induce_card_eq_mais
  have hle : D₁.induce (S : Set V) ≤ D₂.induce (S : Set V) := fun _ _ hadj ↦
    induce_adj.mpr (h (induce_adj.mp hadj))
  exact hcard ▸ (hS.anti hle).card_le_mais

private lemma map_isAcyclic_induce {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ}
    {S : Finset V} (h : (D.induce (S : Set V)).IsAcyclic ∧ S.card = n) :
    ∃ T : Finset W, (E.induce (T : Set W)).IsAcyclic ∧ T.card = n := by
  refine ⟨S.map φ.toEquiv.toEmbedding, ?_, by simp [h.2]⟩
  have hST : φ '' (S : Set V) = ((S.map φ.toEquiv.toEmbedding : Finset W) : Set W) := by
    ext w; simp
  exact (Iso.isAcyclic_iff (φ.induce hST)).mp h.1

/-- Digraph isomorphisms preserve `MAIS`. -/
theorem Iso.mais_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.mais = E.mais := by
  have heq : {n : ℕ | ∃ S : Finset V, (D.induce (S : Set V)).IsAcyclic ∧ S.card = n} =
      {n : ℕ | ∃ T : Finset W, (E.induce (T : Set W)).IsAcyclic ∧ T.card = n} := Set.ext fun n ↦
    ⟨fun ⟨S, hS⟩ ↦ map_isAcyclic_induce φ hS, fun ⟨T, hT⟩ ↦ map_isAcyclic_induce φ.symm hT⟩
  simp only [mais_def, heq]

/-- Every nonempty finite loopless digraph has `1 ≤ D.mais`. -/
theorem IsLoopless.one_le_mais [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    1 ≤ D.mais := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Subsingleton (({v} : Finset V) : Set V) := ⟨fun a b ↦ by
    have ha := a.property; have hb :=
        b.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact Subtype.ext (ha.trans hb.symm)⟩
  have hacyc : (D.induce (({v} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_of_subsingleton_of_isLoopless (hD.induce _)
  exact (Finset.card_singleton v).symm.le.trans hacyc.card_le_mais

/-- Every nonempty finite loopless digraph has positive `MAIS`. -/
theorem IsLoopless.mais_pos [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    0 < D.mais :=
  hD.one_le_mais

/-- An acyclic induced subset `I` and a directed clique `C` overlap in at most one vertex. -/
theorem ncard_inter_le_one_of_isAcyclic_of_isClique {D : Digraph V} {I C : Set V}
    (hI : (D.induce I).IsAcyclic) (hC : D.IsClique C) : (I ∩ C).ncard ≤ 1 := by
  have hsub : (I ∩ C).Subsingleton := fun u hu v hv ↦ by
    by_contra hne
    have huv := hC hu.2 hv.2 hne
    exact hI.isOriented.not_adj_symm
      (induce_adj.mpr huv.1 : (D.induce I).Adj ⟨u, hu.1⟩ ⟨v, hv.1⟩) (induce_adj.mpr huv.2)
  by_cases hne : (I ∩ C).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have heq : I ∩ C = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsub hy hx⟩
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact zero_le_one

/-- Every acyclic induced subdigraph's vertex set is an independent set of
`D.toSimpleGraphStrict`, whence `D.mais ≤ D.toSimpleGraphStrict.indepNum`. -/
theorem mais_le_toSimpleGraphStrict_indepNum [Finite V] (D : Digraph V) :
    D.mais ≤ D.toSimpleGraphStrict.indepNum := by
  obtain ⟨S, hS, hcard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
  have hind : D.toSimpleGraphStrict.IsIndepSet (S : Set V) := by
    intro u hu v hv hne ⟨_, huv, hvu⟩
    exact hS.isOriented.not_adj_symm (induce_adj.mpr huv : (D.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩)
      (induce_adj.mpr hvu)
  exact hcard ▸ hind.card_le_indepNum

end AcyclicAndMais

/-! ### 3. Directed Clique Partitions, Coverability, and Clique Cover Number -/

section DirectedCliqueCovers

variable {V W : Type*}

/-- An indexed family `P : Fin k → Set V` is a **directed clique partition** of `D` if every part
`P i` is a directed clique of `D`, distinct parts are pairwise disjoint, and `⋃ i, P i = univ`. -/
def IsCliquePartition (D : Digraph V) {k : ℕ} (P : Fin k → Set V) : Prop :=
  (∀ i : Fin k, D.IsClique (P i)) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
    ⋃ i : Fin k, P i = Set.univ

/-- Definitional expansion of `Digraph.IsCliquePartition`. -/
lemma isCliquePartition_def (D : Digraph V) {k : ℕ} (P : Fin k → Set V) :
    D.IsCliquePartition P =
      ((∀ i : Fin k, D.IsClique (P i)) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
        ⋃ i : Fin k, P i = Set.univ) := rfl

/-- Logical characterization of `Digraph.IsCliquePartition`. -/
@[grind =]
theorem isCliquePartition_iff (D : Digraph V) {k : ℕ} (P : Fin k → Set V) :
    D.IsCliquePartition P ↔
      (∀ i : Fin k, D.IsClique (P i)) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
        ⋃ i : Fin k, P i = Set.univ := Iff.rfl

/-- `P` is a directed clique partition of `D` if and only if it is a clique partition of
`D.toSimpleGraphStrict`. -/
theorem isCliquePartition_iff_toSimpleGraphStrict (D : Digraph V) {k : ℕ} (P : Fin k → Set V) :
    D.IsCliquePartition P ↔ PaperLib.SimpleGraph.IsCliquePartition D.toSimpleGraphStrict P := by
  rw [isCliquePartition_iff, PaperLib.SimpleGraph.isCliquePartition_iff]
  simp_rw [isClique_iff_toSimpleGraphStrict]

/-- Directed clique partitions of `G.toDigraph` coincide with clique partitions of `G`. -/
@[simp]
theorem isCliquePartition_toDigraph_iff (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) :
    G.toDigraph.IsCliquePartition P ↔ PaperLib.SimpleGraph.IsCliquePartition G P := by
  rw [isCliquePartition_iff_toSimpleGraphStrict, G.toSimpleGraphStrict_toDigraph]

/-- Arc reversal preserves and reflects directed clique partitions. -/
@[simp]
theorem isCliquePartition_reverse_iff (D : Digraph V) {k : ℕ} (P : Fin k → Set V) :
    D.reverse.IsCliquePartition P ↔ D.IsCliquePartition P := by
  rw [isCliquePartition_iff_toSimpleGraphStrict, isCliquePartition_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_reverse]

/-- Any covering of `V` by `k` directed cliques can be refined into a `k`-part directed clique
partition by removing earlier parts. -/
theorem exists_isCliquePartition_of_iUnion_eq_univ {D : Digraph V} {k : ℕ} (C : Fin k → Set V)
    (hcl : ∀ i : Fin k, D.IsClique (C i)) (hcov : ⋃ i : Fin k, C i = Set.univ) :
    ∃ P : Fin k → Set V, D.IsCliquePartition P := by
  let P : Fin k → Set V := fun i ↦ C i \ ⋃ (j : Fin k) (_ : j < i), C j
  refine ⟨P, fun i ↦ (hcl i).subset Set.sdiff_subset, fun i j hij ↦ ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hvj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hvi.1⟩)
    · exact hvi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hvj.1⟩)
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    have hex : ∃ i : Fin k, v ∈ C i := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)
    have hex' : ∃ i : ℕ, ∃ hi : i < k, v ∈ C ⟨i, hi⟩ :=
      let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩
    classical
    let i₀ : Fin k := ⟨Nat.find hex', (Nat.find_spec hex').1⟩
    have hi₀ : v ∈ C i₀ := (Nat.find_spec hex').2
    have hmin : ∀ j : Fin k, j < i₀ → v ∉ C j := fun j hj hvj ↦ Nat.find_min hex' hj ⟨j.isLt, hvj⟩
    refine Set.mem_iUnion.mpr ⟨i₀, hi₀, fun hmem ↦ ?_⟩
    obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.mp hmem
    exact hmin j hj hvj

/-- A digraph `D` is **`k`-clique-coverable** if `V` admits a partition into `k` directed
cliques. -/
def IsCliqueCoverable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V, D.IsCliquePartition P

/-- Definitional expansion of `Digraph.IsCliqueCoverable`. -/
lemma isCliqueCoverable_def (D : Digraph V) (k : ℕ) :
    D.IsCliqueCoverable k = ∃ P : Fin k → Set V, D.IsCliquePartition P := rfl

/-- Logical characterization of `Digraph.IsCliqueCoverable`. -/
theorem isCliqueCoverable_iff {D : Digraph V} {k : ℕ} :
    D.IsCliqueCoverable k ↔ ∃ P : Fin k → Set V, D.IsCliquePartition P := Iff.rfl

/-- `D` is `k`-clique-coverable if and only if `D.toSimpleGraphStrict` is `k`-clique-coverable. -/
theorem isCliqueCoverable_iff_toSimpleGraphStrict (D : Digraph V) (k : ℕ) :
    D.IsCliqueCoverable k ↔ PaperLib.SimpleGraph.IsCliqueCoverable D.toSimpleGraphStrict k := by
  rw [isCliqueCoverable_iff, PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition]
  exact exists_congr fun P ↦ isCliquePartition_iff_toSimpleGraphStrict D P

/-- Directed `k`-clique-coverability of `G.toDigraph` agrees with
`PaperLib.SimpleGraph.IsCliqueCoverable G k`. -/
@[simp]
theorem isCliqueCoverable_toDigraph_iff (G : SimpleGraph V) (k : ℕ) :
    G.toDigraph.IsCliqueCoverable k ↔ PaperLib.SimpleGraph.IsCliqueCoverable G k := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict, G.toSimpleGraphStrict_toDigraph]

/-- Arc reversal preserves and reflects `k`-clique-coverability. -/
@[simp]
theorem isCliqueCoverable_reverse_iff (D : Digraph V) (k : ℕ) :
    D.reverse.IsCliqueCoverable k ↔ D.IsCliqueCoverable k := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict, isCliqueCoverable_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_reverse]

/-- Loopless truncation preserves and reflects `k`-clique-coverability. -/
@[simp]
theorem isCliqueCoverable_loopless_iff (D : Digraph V) (k : ℕ) :
    D.loopless.IsCliqueCoverable k ↔ D.IsCliqueCoverable k := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict, isCliqueCoverable_iff_toSimpleGraphStrict,
    toSimpleGraphStrict_loopless]

/-- Clique-coverability is upward monotone in the number of cliques. -/
theorem IsCliqueCoverable.mono {D : Digraph V} {k l : ℕ} (h : D.IsCliqueCoverable k)
    (hkl : k ≤ l) : D.IsCliqueCoverable l := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict] at h ⊢
  exact h.mono hkl

/-- Adding arcs preserves `k`-clique-coverability. -/
theorem IsCliqueCoverable.anti {D₁ D₂ : Digraph V} {k : ℕ} (hle : D₁ ≤ D₂)
    (h : D₁.IsCliqueCoverable k) : D₂.IsCliqueCoverable k := by
  obtain ⟨P, hcl, hdisj, huniv⟩ := h
  exact ⟨P, fun i ↦ (hcl i).mono hle, hdisj, huniv⟩

/-- Digraph isomorphisms preserve `k`-clique-coverability. -/
theorem Iso.isCliqueCoverable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    D.IsCliqueCoverable k ↔ E.IsCliqueCoverable k := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict, isCliqueCoverable_iff_toSimpleGraphStrict]
  exact PaperLib.SimpleGraph.Iso.isCliqueCoverable_iff φ.toSimpleGraphStrict

/-- Any `k`-clique-coverable finite digraph satisfies `D.mais ≤ k`. -/
theorem IsCliqueCoverable.mais_le [Finite V] {D : Digraph V} {k : ℕ}
    (h : D.IsCliqueCoverable k) : D.mais ≤ k := by
  rw [isCliqueCoverable_iff_toSimpleGraphStrict] at h
  exact D.mais_le_toSimpleGraphStrict_indepNum.trans h.indepNum_le

/-- Any `List` of directed cliques covering `V` witnesses `L.length`-clique-coverability. -/
theorem isCliqueCoverable_of_list_cover {D : Digraph V} (L : List (Set V))
    (hcl : ∀ C ∈ L, D.IsClique C) (hcov : ∀ v : V, ∃ C ∈ L, v ∈ C) :
    D.IsCliqueCoverable L.length := by
  refine exists_isCliquePartition_of_iUnion_eq_univ (fun i : Fin L.length ↦ L[i]) ?_ ?_
  · intro i; exact hcl L[i] (List.getElem_mem _)
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    obtain ⟨C, hCL, hvC⟩ := hcov v
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hCL
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hvC⟩

/-- The **directed clique cover number** `CC(D) : ℕ∞` of a digraph `D`, defined as
`PaperLib.SimpleGraph.cliqueCoverNumber D.toSimpleGraphStrict`. -/
noncomputable def cliqueCoverNumber (D : Digraph V) : ℕ∞ :=
  PaperLib.SimpleGraph.cliqueCoverNumber D.toSimpleGraphStrict

/-- Definitional expansion of `Digraph.cliqueCoverNumber`. -/
lemma cliqueCoverNumber_def (D : Digraph V) :
    D.cliqueCoverNumber = PaperLib.SimpleGraph.cliqueCoverNumber D.toSimpleGraphStrict := rfl

/-- `D.cliqueCoverNumber ≤ k` if and only if `D` is `k`-clique-coverable. -/
theorem cliqueCoverNumber_le_iff_isCliqueCoverable {D : Digraph V} {k : ℕ} :
    D.cliqueCoverNumber ≤ k ↔ D.IsCliqueCoverable k := by
  rw [cliqueCoverNumber_def, isCliqueCoverable_iff_toSimpleGraphStrict,
    PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable]

/-- A directed clique partition into `k` cliques witnesses `D.cliqueCoverNumber ≤ k`. -/
theorem cliqueCoverNumber_le_of_isCliquePartition {D : Digraph V} {k : ℕ} {P : Fin k → Set V}
    (hP : D.IsCliquePartition P) : D.cliqueCoverNumber ≤ k :=
  cliqueCoverNumber_le_iff_isCliqueCoverable.mpr ⟨P, hP⟩

/-- Every finite digraph has finite clique cover number (`≠ ⊤`). -/
theorem cliqueCoverNumber_ne_top_of_finite [Finite V] (D : Digraph V) :
    D.cliqueCoverNumber ≠ ⊤ :=
  PaperLib.SimpleGraph.cliqueCoverNumber_ne_top_of_finite D.toSimpleGraphStrict

/-- On a finite vertex type, `D.cliqueCoverNumber ≤ Nat.card V`. -/
theorem cliqueCoverNumber_le_natCard [Finite V] (D : Digraph V) :
    D.cliqueCoverNumber ≤ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, cliqueCoverNumber_le_iff_isCliqueCoverable]
  let e := Fintype.equivFin V
  refine ⟨fun i ↦ {e.symm i}, fun i ↦ isClique_singleton D _, fun _ _ hij ↦ ?_, ?_⟩
  · exact Set.disjoint_singleton.mpr (e.symm.injective.ne hij)
  · ext v; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨e v, (e.symm_apply_apply v).symm⟩

/-- Every finite digraph is clique-coverable by `D.cliqueCoverNumber.toNat` cliques. -/
theorem isCliqueCoverable_toNat_cliqueCoverNumber [Finite V] (D : Digraph V) :
    D.IsCliqueCoverable D.cliqueCoverNumber.toNat := by
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable,
    ENat.natCast_toNat D.cliqueCoverNumber_ne_top_of_finite]

/-- For every simple graph `G`,
`G.toDigraph.cliqueCoverNumber = PaperLib.SimpleGraph.cliqueCoverNumber G`. -/
@[simp]
theorem cliqueCoverNumber_toDigraph (G : SimpleGraph V) :
    G.toDigraph.cliqueCoverNumber = PaperLib.SimpleGraph.cliqueCoverNumber G := by
  rw [cliqueCoverNumber_def, G.toSimpleGraphStrict_toDigraph]

/-- Arc reversal preserves the directed clique cover number. -/
@[simp]
theorem cliqueCoverNumber_reverse (D : Digraph V) :
    D.reverse.cliqueCoverNumber = D.cliqueCoverNumber := by
  rw [cliqueCoverNumber_def, cliqueCoverNumber_def, toSimpleGraphStrict_reverse]

/-- Loopless truncation preserves the directed clique cover number. -/
@[simp]
theorem cliqueCoverNumber_loopless (D : Digraph V) :
    D.loopless.cliqueCoverNumber = D.cliqueCoverNumber := by
  rw [cliqueCoverNumber_def, cliqueCoverNumber_def, toSimpleGraphStrict_loopless]

/-- Adding arcs cannot increase the directed clique cover number. -/
theorem cliqueCoverNumber_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₂.cliqueCoverNumber ≤ D₁.cliqueCoverNumber := by
  rw [← ENat.natCast_toNat D₂.cliqueCoverNumber_ne_top_of_finite,
    ← ENat.natCast_toNat D₁.cliqueCoverNumber_ne_top_of_finite, Nat.cast_le,
    ← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat D₂.cliqueCoverNumber_ne_top_of_finite,
    cliqueCoverNumber_le_iff_isCliqueCoverable]
  exact D₁.isCliqueCoverable_toNat_cliqueCoverNumber.anti h

/-- Inducing on a subset cannot increase the directed clique cover number. -/
theorem cliqueCoverNumber_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).cliqueCoverNumber ≤ D.cliqueCoverNumber := by
  have hcov : D.IsCliqueCoverable D.cliqueCoverNumber.toNat :=
    D.isCliqueCoverable_toNat_cliqueCoverNumber
  obtain ⟨P, hcl, hdisj, huniv⟩ := hcov
  rw [← ENat.natCast_toNat D.cliqueCoverNumber_ne_top_of_finite,
    cliqueCoverNumber_le_iff_isCliqueCoverable]
  refine ⟨fun i ↦ {x : S | x.val ∈ P i}, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [isClique_induce_iff]
    exact (hcl i).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · rw [Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj i j hij) hxi hxj
  · ext ⟨x, _⟩
    have hx : x ∈ ⋃ i, P i := huniv ▸ Set.mem_univ x
    simpa using hx

/-- Digraph isomorphisms preserve the directed clique cover number. -/
theorem Iso.cliqueCoverNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.cliqueCoverNumber = E.cliqueCoverNumber :=
  PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq φ.toSimpleGraphStrict

/-- Subadditivity of the directed clique cover number under vertex unions. -/
theorem cliqueCoverNumber_induce_union_le [Finite V] (D : Digraph V) (S T : Set V) :
    (D.induce (S ∪ T)).cliqueCoverNumber ≤
      (D.induce S).cliqueCoverNumber + (D.induce T).cliqueCoverNumber := by
  obtain ⟨P₁, hcl₁, -, huniv₁⟩ := (D.induce S).isCliqueCoverable_toNat_cliqueCoverNumber
  obtain ⟨P₂, hcl₂, -, huniv₂⟩ := (D.induce T).isCliqueCoverable_toNat_cliqueCoverNumber
  rw [← ENat.natCast_toNat (D.induce S).cliqueCoverNumber_ne_top_of_finite,
    ← ENat.natCast_toNat (D.induce T).cliqueCoverNumber_ne_top_of_finite,
    ← Nat.cast_add, cliqueCoverNumber_le_iff_isCliqueCoverable]
  let Q : Fin ((D.induce S).cliqueCoverNumber.toNat + (D.induce T).cliqueCoverNumber.toNat) →
      Set (S ∪ T : Set V) :=
    Fin.addCases (fun i ↦ {x : (S ∪ T : Set V) | ∃ h : x.val ∈ S, (⟨x.val, h⟩ : S) ∈ P₁ i})
      (fun j ↦ {x : (S ∪ T : Set V) | ∃ h : x.val ∈ T, (⟨x.val, h⟩ : T) ∈ P₂ j})
  refine exists_isCliquePartition_of_iUnion_eq_univ Q (fun idx ↦ ?_) ?_
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [isClique_induce_iff]
      refine (isClique_induce_iff.mp (hcl₁ i)).subset ?_
      rintro _ ⟨x, hmem, rfl⟩
      dsimp only [Q] at hmem
      rw [Fin.addCases_left] at hmem
      exact ⟨_, hmem.2, rfl⟩
    · rw [isClique_induce_iff]
      refine (isClique_induce_iff.mp (hcl₂ j)).subset ?_
      rintro _ ⟨x, hmem, rfl⟩
      dsimp only [Q] at hmem
      rw [Fin.addCases_right] at hmem
      exact ⟨_, hmem.2, rfl⟩
  · ext ⟨x, hxST⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hxST with hxS | hxT
    · have hmem : (⟨x, hxS⟩ : S) ∈ ⋃ i, P₁ i := huniv₁ ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact ⟨Fin.castAdd _ i, by simpa [Q] using ⟨hxS, hi⟩⟩
    · have hmem : (⟨x, hxT⟩ : T) ∈ ⋃ j, P₂ j := huniv₂ ▸ Set.mem_univ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact ⟨Fin.natAdd _ j, by simpa [Q] using ⟨hxT, hj⟩⟩

/-- **Fundamental sandwich bound**: for every finite digraph `D`, `D.mais ≤ D.cliqueCoverNumber`. -/
theorem mais_le_cliqueCoverNumber [Finite V] (D : Digraph V) :
    (D.mais : ℕ∞) ≤ D.cliqueCoverNumber :=
  (Nat.cast_le.mpr D.mais_le_toSimpleGraphStrict_indepNum).trans
    (PaperLib.SimpleGraph.indepNum_le_cliqueCoverNumber D.toSimpleGraphStrict)

/-- Natural-number form of `D.mais ≤ D.cliqueCoverNumber.toNat` on a finite vertex type. -/
theorem mais_le_toNat_cliqueCoverNumber [Finite V] (D : Digraph V) :
    D.mais ≤ D.cliqueCoverNumber.toNat :=
  D.isCliqueCoverable_toNat_cliqueCoverNumber.mais_le

/-- Every finite oriented (asymmetric) digraph has directed clique cover number equal to
`Nat.card V`. -/
theorem IsOriented.cliqueCoverNumber_eq_natCard [Finite V] {D : Digraph V} (hD : D.IsOriented) :
    D.cliqueCoverNumber = Nat.card V := by
  refine le_antisymm D.cliqueCoverNumber_le_natCard ?_
  rw [← ENat.natCast_toNat D.cliqueCoverNumber_ne_top_of_finite, Nat.cast_le]
  have hcov : D.IsCliqueCoverable D.cliqueCoverNumber.toNat :=
    D.isCliqueCoverable_toNat_cliqueCoverNumber
  obtain ⟨P, hcl, -, huniv⟩ := hcov
  have hsub : ∀ i, (P i).Subsingleton := fun i u hu v hv ↦ by
    by_contra hne
    exact hD.not_adj_symm (hcl i hu hv hne).1 (hcl i hu hv hne).2
  have hmem : ∀ v : V, ∃ i, v ∈ P i := fun v ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
  choose f hf using hmem
  have hinj : Function.Injective f := fun u v heq ↦
    hsub (f u) (hf u) (heq ▸ hf v)
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin D.cliqueCoverNumber.toNat]
  exact Fintype.card_le_of_injective f hinj

/-- The empty digraph on a finite vertex type has `cliqueCoverNumber = Nat.card V`. -/
@[simp]
theorem cliqueCoverNumber_bot [Finite V] : (⊥ : Digraph V).cliqueCoverNumber = Nat.card V :=
  isOriented_bot.cliqueCoverNumber_eq_natCard

/-- The complete digraph on a nonempty vertex type has `cliqueCoverNumber = 1`. -/
@[simp]
theorem cliqueCoverNumber_top [Nonempty V] : (⊤ : Digraph V).cliqueCoverNumber = 1 := by
  rw [cliqueCoverNumber_def, toSimpleGraphStrict_top, PaperLib.SimpleGraph.cliqueCoverNumber_def,
    compl_top, SimpleGraph.chromaticNumber_bot]

end DirectedCliqueCovers

/-! ### 4. Digraph Classes and Hereditary Digraph Classes -/

section DigraphClasses

/-- A predicate on digraphs over `Type`-level vertex sets. -/
abbrev DigraphClass := ∀ ⦃V : Type⦄, Digraph V → Prop

/-- A digraph predicate `𝒢` is a **digraph class** if it is closed under digraph isomorphism. -/
def IsDigraphClass (𝒢 : DigraphClass) : Prop :=
  ∀ ⦃V W : Type⦄ {D : Digraph V} {E : Digraph W}, D.Iso E → 𝒢 D → 𝒢 E

/-- Definitional expansion of `Digraph.IsDigraphClass`. -/
lemma isDigraphClass_def (𝒢 : DigraphClass) :
    IsDigraphClass 𝒢 ↔
      ∀ ⦃V W : Type⦄ {D : Digraph V} {E : Digraph W}, D.Iso E → 𝒢 D → 𝒢 E := Iff.rfl

/-- Isomorphism transport for `Digraph.IsDigraphClass`. -/
lemma IsDigraphClass.of_iso {𝒢 : DigraphClass} (h𝒢 : IsDigraphClass 𝒢) {V W : Type}
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : 𝒢 D) : 𝒢 E := h𝒢 φ hD

/-- An isomorphism-closed digraph class agrees on isomorphic digraphs. -/
lemma IsDigraphClass.of_iso_iff {𝒢 : DigraphClass} (h𝒢 : IsDigraphClass 𝒢) {V W : Type}
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : 𝒢 D ↔ 𝒢 E := ⟨h𝒢 φ, h𝒢 φ.symm⟩

/-- A digraph class `𝒢` is **hereditary** if it is closed under isomorphism and under taking
induced subdigraphs. -/
def IsHereditaryDigraphClass (𝒢 : DigraphClass) : Prop :=
  IsDigraphClass 𝒢 ∧ ∀ ⦃V : Type⦄ (D : Digraph V) (S : Set V), 𝒢 D → 𝒢 (D.induce S)

/-- Definitional expansion of `Digraph.IsHereditaryDigraphClass`. -/
lemma isHereditaryDigraphClass_def (𝒢 : DigraphClass) :
    IsHereditaryDigraphClass 𝒢 ↔
      IsDigraphClass 𝒢 ∧ ∀ ⦃V : Type⦄ (D : Digraph V) (S : Set V), 𝒢 D → 𝒢 (D.induce S) :=
  Iff.rfl

/-- A hereditary digraph class is isomorphism-closed. -/
lemma IsHereditaryDigraphClass.isDigraphClass {𝒢 : DigraphClass}
    (h𝒢 : IsHereditaryDigraphClass 𝒢) : IsDigraphClass 𝒢 := h𝒢.1

/-- A hereditary digraph class is closed under induced subdigraphs. -/
lemma IsHereditaryDigraphClass.induce {𝒢 : DigraphClass} (h𝒢 : IsHereditaryDigraphClass 𝒢)
    {V : Type} (D : Digraph V) (S : Set V) (hD : 𝒢 D) : 𝒢 (D.induce S) := h𝒢.2 D S hD

/-- A hereditary digraph class is closed downward under digraph embeddings. -/
lemma IsHereditaryDigraphClass.of_embedding {𝒢 : DigraphClass} (h𝒢 : IsHereditaryDigraphClass 𝒢)
    {V W : Type} {D : Digraph V} {E : Digraph W} (f : E.Embedding D) (hD : 𝒢 D) : 𝒢 E := by
  let φ : E.Iso (D.induce (Set.range f)) :=
    { toEquiv := Equiv.ofInjective f f.injective
      map_rel_iff' := by intro a b; rw [induce_adj]; exact f.map_rel_iff }
  exact h𝒢.1 φ.symm (h𝒢.2 D (Set.range f) hD)

/-- The universal class of all digraphs is hereditary. -/
theorem isHereditaryDigraphClass_univ :
    IsHereditaryDigraphClass (fun ⦃_⦄ _ ↦ True) :=
  ⟨fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The class of all loopless digraphs is hereditary. -/
theorem isHereditaryDigraphClass_isLoopless :
    IsHereditaryDigraphClass (fun ⦃_⦄ D ↦ D.IsLoopless) :=
  ⟨fun _ _ _ _ φ h ↦ φ.isLoopless_iff.mp h, fun _ _ S h ↦ h.induce S⟩

end DigraphClasses

end Digraph

namespace SimpleGraph

/-- A simple-graph isomorphism `G ≃g H` induces a digraph isomorphism
`G.toDigraph.Iso H.toDigraph`. -/
def Iso.toDigraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.toDigraph.Iso H.toDigraph where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_rel_iff'

/-- Evaluation of `e.toDigraph` agrees with `e`. -/
@[simp]
theorem Iso.toDigraph_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : e.toDigraph v = e v := rfl

/-- Evaluation of `e.toDigraph.symm` agrees with `e.symm`. -/
@[simp]
theorem Iso.toDigraph_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) : e.toDigraph.symm w = e.symm w := rfl

/-- `G.toDigraph` commutes with vertex induction. -/
@[simp]
theorem toDigraph_induce {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).toDigraph = G.toDigraph.induce S := by
  ext; simp [Digraph.induce_adj]

end SimpleGraph

/-! ### 5. Iterative Clique Covering and Witnesses -/

namespace Digraph

section IterativeCliqueCover

variable {V : Type*}

/-- Greedy iterative clique peeling on a finite vertex subset `S : Finset V`: given a choice
function `pick S hS` returning a nonempty subset of `S`, repeatedly remove `pick S hS` until
empty, yielding the list of chosen subsets. -/
noncomputable def peelCliqueCover [DecidableEq V]
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S)
    (S : Finset V) : List (Finset V) :=
  if hS : S.Nonempty then
    let C := pick S hS
    C :: peelCliqueCover pick hpick (S \ C)
  else
    []
termination_by S.card
decreasing_by
  have hsub : pick S hS ⊆ S := (hpick S hS).2
  have hpos : 0 < (pick S hS).card := Finset.card_pos.mpr (hpick S hS).1
  have hle : (pick S hS).card ≤ S.card := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_lt (hpos.trans_le hle) hpos

/-- Definitional unfolding of `Digraph.peelCliqueCover`. -/
lemma peelCliqueCover_def [DecidableEq V]
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S)
    (S : Finset V) :
    peelCliqueCover pick hpick S =
      if hS : S.Nonempty then
        let C := pick S hS
        C :: peelCliqueCover pick hpick (S \ C)
      else [] := by
  conv_lhs => rw [peelCliqueCover]

/-- Full clique-peeling algorithm on a finite digraph `D`: applies `peelCliqueCover` starting from
`Finset.univ`. -/
noncomputable def iterativeCliqueCover [Fintype V] [DecidableEq V]
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S) :
    List (Finset V) :=
  peelCliqueCover pick hpick Finset.univ

/-- Definitional unfolding of `Digraph.iterativeCliqueCover`. -/
lemma iterativeCliqueCover_def [Fintype V] [DecidableEq V]
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S) :
    iterativeCliqueCover pick hpick = peelCliqueCover pick hpick Finset.univ := rfl

/-- On an empty vertex type, `iterativeCliqueCover` returns the empty list `[]`. -/
@[simp]
theorem iterativeCliqueCover_of_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V]
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S) :
    iterativeCliqueCover pick hpick = [] := by
  rw [iterativeCliqueCover_def, peelCliqueCover_def]
  split_ifs with h
  · exact absurd h (by simp)
  · rfl

private lemma sum_Icc_inv_ge_card_mul_inv {f : ℕ → ℝ} (hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b) {a b : ℕ} (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) * (f b)⁻¹ ≤
      ∑ i ∈ Finset.Icc 1 b, (f i)⁻¹ - ∑ i ∈ Finset.Icc 1 a, (f i)⁻¹ := by
  have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hle : ∀ i ∈ Finset.Icc (a + 1) b, (f b)⁻¹ ≤ (f i)⁻¹ := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    have h1i : 1 ≤ i := by omega
    rw [inv_le_inv₀ (hf_pos b (by omega)) (hf_pos i h1i)]
    exact hf_mono h1i hi.2
  calc
    ((b - a : ℕ) : ℝ) * (f b)⁻¹
        = ((Finset.Icc (a + 1) b).card : ℝ) * (f b)⁻¹ := by rw [Nat.card_Icc]; congr 2; omega
    _ = ∑ _ ∈ Finset.Icc (a + 1) b, (f b)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Icc (a + 1) b, (f i)⁻¹ := Finset.sum_le_sum hle

private lemma peelCliqueCover_spec [DecidableEq V] (D : Digraph V)
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty),
      (pick S hS).Nonempty ∧ pick S hS ⊆ S ∧ D.IsClique (pick S hS : Set V))
    (f : ℕ → ℝ) (hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b) (M : ℕ)
    (hsize : ∀ (S : Finset V) (hS : S.Nonempty), f S.card ≤ ((pick S hS).card : ℝ) * (M : ℝ))
    (S : Finset V) :
    let L := peelCliqueCover pick (fun T hT ↦ ⟨(hpick T hT).1, (hpick T hT).2.1⟩) S
    (∀ C ∈ L, D.IsClique (C : Set V)) ∧
      (∀ v : V, v ∈ S → ∃ C ∈ L, v ∈ C) ∧
      (L.length : ℝ) ≤ (∑ i ∈ Finset.Icc 1 S.card, (f i)⁻¹) * (M : ℝ) := by
  have hpick0 : ∀ (T : Finset V) (hT : T.Nonempty),
      (pick T hT).Nonempty ∧ pick T hT ⊆ T := fun T hT ↦ ⟨(hpick T hT).1, (hpick T hT).2.1⟩
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      let L := peelCliqueCover pick hpick0 S
      (∀ C ∈ L, D.IsClique (C : Set V)) ∧
        (∀ v : V, v ∈ S → ∃ C ∈ L, v ∈ C) ∧
        (L.length : ℝ) ≤ (∑ i ∈ Finset.Icc 1 S.card, (f i)⁻¹) * (M : ℝ) from
    h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    rw [peelCliqueCover_def]
    split_ifs with hS
    · set C := pick S hS
      have hC_ne : C.Nonempty := (hpick S hS).1
      have hC_sub : C ⊆ S := (hpick S hS).2.1
      have hC_cl : D.IsClique (C : Set V) := (hpick S hS).2.2
      have hC_pos : 0 < C.card := Finset.card_pos.mpr hC_ne
      have hS'_lt : (S \ C).card < n := by
        rw [Finset.card_sdiff_of_subset hC_sub, ← hScard]
        exact Nat.sub_lt (Finset.card_pos.mpr hS) hC_pos
      obtain ⟨ih_cl, ih_cov, ih_len⟩ := ih (S \ C).card hS'_lt (S \ C) rfl
      refine ⟨?_, ?_, ?_⟩
      · intro C' hC'
        rcases List.mem_cons.mp hC' with rfl | hC'
        · exact hC_cl
        · exact ih_cl C' hC'
      · intro v hv
        by_cases hvC : v ∈ C
        · exact ⟨C, List.mem_cons_self, hvC⟩
        · obtain ⟨C', hC'L, hvC'⟩ := ih_cov v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
          exact ⟨C', List.mem_cons_of_mem C hC'L, hvC'⟩
      · have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
        have hS'_le : (S \ C).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
        have hdiff_card : S.card - (S \ C).card = C.card := by
          rw [Finset.card_sdiff_of_subset hC_sub]
          exact Nat.sub_sub_self (Finset.card_le_card hC_sub)
        have hinv := sum_Icc_inv_ge_card_mul_inv hf_pos hf_mono hS'_le
        rw [hdiff_card] at hinv
        have hstep : (1 : ℝ) ≤ ((C.card : ℝ) * (f S.card)⁻¹) * (M : ℝ) := by
          have hfS_pos : 0 < f S.card := hf_pos S.card hS_pos
          calc
            (1 : ℝ) = f S.card * (f S.card)⁻¹ := (mul_inv_cancel₀ hfS_pos.ne').symm
            _ ≤ ((C.card : ℝ) * (M : ℝ)) * (f S.card)⁻¹ :=
              mul_le_mul_of_nonneg_right (hsize S hS) (inv_nonneg.mpr hfS_pos.le)
            _ = ((C.card : ℝ) * (f S.card)⁻¹) * (M : ℝ) := by ring
        have hblock : (1 : ℝ) ≤ (∑ i ∈ Finset.Icc 1 S.card, (f i)⁻¹ -
            ∑ i ∈ Finset.Icc 1 (S \ C).card, (f i)⁻¹) * (M : ℝ) :=
          hstep.trans (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg M))
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp

/-- **Constructive clique-cover validity**: `iterativeCliqueCover` yields a valid clique cover
of `D` of size `L.length`. -/
theorem iterativeCliqueCover_isCliqueCoverable [Fintype V] [DecidableEq V] (D : Digraph V)
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty),
      (pick S hS).Nonempty ∧ pick S hS ⊆ S ∧ D.IsClique (pick S hS : Set V)) :
    let L := iterativeCliqueCover pick (fun S hS ↦ ⟨(hpick S hS).1, (hpick S hS).2.1⟩)
    D.IsCliqueCoverable L.length := by
  have hspec := peelCliqueCover_spec D pick hpick (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun _ _ _ _ ↦ le_rfl) 1 (fun S hS ↦ by
      have h1 : (1 : ℝ) ≤ ((pick S hS).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hpick S hS).1
      simpa using h1) Finset.univ
  refine isCliqueCoverable_of_list_cover
    (List.map (fun s : Finset V ↦ (s : Set V))
      (iterativeCliqueCover pick (fun S hS ↦ ⟨(hpick S hS).1, (hpick S hS).2.1⟩))) ?_ ?_
    |>.mono (by simp)
  · rintro C hCL
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hCL
    exact hspec.1 s hs
  · intro v
    obtain ⟨s, hs, hvs⟩ := hspec.2.1 v (Finset.mem_univ v)
    exact ⟨(s : Set V), List.mem_map.mpr ⟨s, hs, rfl⟩, hvs⟩

/-- **Constructive clique-cover length bound**: if every nonempty step returns a clique `C ⊆ S`
with `f(|S|) ≤ |C| · M`, then `iterativeCliqueCover` produces at most
`(∑ i ∈ Icc 1 |V|, 1 / f(i)) · M` cliques. -/
theorem iterativeCliqueCover_length_le [Fintype V] [DecidableEq V] (D : Digraph V)
    (pick : ∀ S : Finset V, S.Nonempty → Finset V)
    (hpick : ∀ (S : Finset V) (hS : S.Nonempty),
      (pick S hS).Nonempty ∧ pick S hS ⊆ S ∧ D.IsClique (pick S hS : Set V))
    (f : ℕ → ℝ) (hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b) (M : ℕ)
    (hsize : ∀ (S : Finset V) (hS : S.Nonempty), f S.card ≤ ((pick S hS).card : ℝ) * (M : ℝ)) :
    ((iterativeCliqueCover pick (fun S hS ↦ ⟨(hpick S hS).1, (hpick S hS).2.1⟩)).length : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (Fintype.card V), (f i)⁻¹) * (M : ℝ) := by
  have hspec := peelCliqueCover_spec D pick hpick f hf_pos hf_mono M hsize Finset.univ
  simpa [iterativeCliqueCover, Finset.card_univ] using hspec.2.2

/-- **Existential iterative clique-covering lemma (multiplicative form)**: let `𝒢` be a hereditary
digraph class and `f : ℕ → ℝ` positive and monotone on `[1, ∞)`. If every nonempty digraph `H ∈ 𝒢`
on `W : Type` has a directed clique `C` satisfying `f(|W|) ≤ |C| · MAIS(H)`, then every finite
`D ∈ 𝒢` on `n` vertices satisfies `CC(D) ≤ (∑_{i=1}^n 1/f(i)) · MAIS(D)`. -/
theorem cliqueCoverNumber_toNat_le_of_forall_clique_mul_mais
    {𝒢 : DigraphClass} (h𝒢 : IsHereditaryDigraphClass 𝒢)
    (f : ℕ → ℝ) (hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b)
    (hcl : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), 𝒢 H →
      ∃ C : Finset W, H.IsClique (C : Set W) ∧ C.Nonempty ∧
        f (Nat.card W) ≤ (C.card : ℝ) * (H.mais : ℝ))
    {V : Type} [Finite V] {D : Digraph V} (hD : 𝒢 D) :
    (D.cliqueCoverNumber.toNat : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (Nat.card V), (f i)⁻¹) * (D.mais : ℝ) := by
  classical
  have := Fintype.ofFinite V
  have hex : ∀ (S : Finset V), S.Nonempty →
      ∃ C : Finset V, C.Nonempty ∧ C ⊆ S ∧ D.IsClique (C : Set V) ∧
        f S.card ≤ (C.card : ℝ) * (D.mais : ℝ) := by
    intro S hS
    have : Nonempty (S : Set V) := hS.to_subtype
    obtain ⟨C₀, hC₀_cl, hC₀_ne, hC₀_size⟩ := hcl (D.induce (S : Set V)) (h𝒢.induce D S hD)
    let C : Finset V := C₀.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨C, hC₀_ne.map, fun _ hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.property, ?_, ?_⟩
    · rw [Finset.coe_map, Embedding.coeFn_mk, ← isClique_induce_iff]; exact hC₀_cl
    · have hcardS : Nat.card (S : Set V) = S.card := Nat.card_coe_set_eq _ |>.trans (by simp)
      have hcardC : C.card = C₀.card := Finset.card_map _
      have hmais : ((D.induce (S : Set V)).mais : ℝ) ≤ (D.mais : ℝ) :=
        Nat.cast_le.mpr (D.mais_induce_le (S : Set V))
      rw [hcardS] at hC₀_size
      rw [hcardC]
      exact hC₀_size.trans (mul_le_mul_of_nonneg_left hmais (Nat.cast_nonneg _))
  let pick : ∀ S : Finset V, S.Nonempty → Finset V := fun S hS ↦ Classical.choose (hex S hS)
  have hpick : ∀ (S : Finset V) (hS : S.Nonempty),
      (pick S hS).Nonempty ∧ pick S hS ⊆ S ∧ D.IsClique (pick S hS : Set V) := fun S hS ↦
    ⟨(Classical.choose_spec (hex S hS)).1, (Classical.choose_spec (hex S hS)).2.1,
      (Classical.choose_spec (hex S hS)).2.2.1⟩
  have hcov := iterativeCliqueCover_isCliqueCoverable D pick hpick
  have hlen := iterativeCliqueCover_length_le D pick hpick f hf_pos hf_mono D.mais
    fun S hS ↦ (Classical.choose_spec (hex S hS)).2.2.2
  have hcc_le : D.cliqueCoverNumber.toNat ≤
      (iterativeCliqueCover pick (fun S hS ↦ ⟨(hpick S hS).1, (hpick S hS).2.1⟩)).length := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat D.cliqueCoverNumber_ne_top_of_finite,
      cliqueCoverNumber_le_iff_isCliqueCoverable]
    exact hcov
  rw [Nat.card_eq_fintype_card]
  exact (Nat.cast_le.mpr hcc_le).trans hlen

/-- **Iterative clique-covering lemma (division form for loopless digraphs)**: under
`D.IsLoopless`, `f(|W|) / MAIS(H) ≤ |C|` is equivalent to the division-free multiplicative bound,
yielding `CC(D) ≤ (∑_{i=1}^n 1/f(i)) · MAIS(D)`. -/
theorem cliqueCoverNumber_toNat_le_of_forall_clique_div_mais
    {𝒢 : DigraphClass} (h𝒢 : IsHereditaryDigraphClass 𝒢)
    (f : ℕ → ℝ) (hf_pos : ∀ i : ℕ, 1 ≤ i → 0 < f i)
    (hf_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b)
    (hcl : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), 𝒢 H → H.IsLoopless →
      ∃ C : Finset W, H.IsClique (C : Set W) ∧
        f (Nat.card W) / (H.mais : ℝ) ≤ (C.card : ℝ))
    {V : Type} [Finite V] {D : Digraph V} (hD : 𝒢 D) (hloop : D.IsLoopless) :
    (D.cliqueCoverNumber.toNat : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (Nat.card V), (f i)⁻¹) * (D.mais : ℝ) := by
  let 𝒢' : DigraphClass := fun ⦃_⦄ H ↦ 𝒢 H ∧ H.IsLoopless
  have h𝒢' : IsHereditaryDigraphClass 𝒢' :=
    ⟨fun _ _ _ _ φ ⟨h1, h2⟩ ↦ ⟨h𝒢.1 φ h1, φ.isLoopless_iff.mp h2⟩,
      fun _ H S ⟨h1, h2⟩ ↦ ⟨h𝒢.2 H S h1, h2.induce S⟩⟩
  refine cliqueCoverNumber_toNat_le_of_forall_clique_mul_mais h𝒢' f hf_pos hf_mono ?_ ⟨hD, hloop⟩
  intro W _ _ H ⟨hH, hHloop⟩
  obtain ⟨C, hC_cl, hC_div⟩ := hcl H hH hHloop
  have hmais_pos : (0 : ℝ) < (H.mais : ℝ) := by exact_mod_cast hHloop.mais_pos
  have hf_mul : f (Nat.card W) ≤ (C.card : ℝ) * (H.mais : ℝ) := (div_le_iff₀ hmais_pos).mp hC_div
  have hC_ne : C.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hC0
    have hfp := hf_pos (Nat.card W) Nat.card_pos
    rw [hC0, Finset.card_empty, Nat.cast_zero, zero_mul] at hf_mul
    linarith
  exact ⟨C, hC_cl, hC_ne, hf_mul⟩

end IterativeCliqueCover

section Witnesses

/-- **Non-loopless `/ 0` guard witness**: on the complete `1`-vertex digraph `(⊤ : Digraph Unit)`
(which has a self-loop), `mais = 0` and `cliqueCoverNumber = 1`, so `f(1) / MAIS = 0 ≤ 1` holds
vacuously by totalized `/ 0` while `CC = 1 > (1 / f(1)) * MAIS = 0`. -/
theorem not_cliqueCoverNumber_le_of_not_isLoopless_top_unit :
    (⊤ : Digraph Unit).mais = 0 ∧ (⊤ : Digraph Unit).cliqueCoverNumber = 1 ∧
      ¬ (⊤ : Digraph Unit).IsLoopless ∧
      (1 : ℝ) / ((⊤ : Digraph Unit).mais : ℝ) ≤ (({()} : Finset Unit).card : ℝ) ∧
      ¬ (((⊤ : Digraph Unit).cliqueCoverNumber.toNat : ℝ) ≤
        (1 : ℝ) * ((⊤ : Digraph Unit).mais : ℝ)) := by
  refine ⟨mais_top Unit, cliqueCoverNumber_top, fun h ↦ h () trivial, ?_, ?_⟩
  · simp
  · simp [cliqueCoverNumber_top, mais_top]

/-- Concrete directed invariants on `cycTournamentFinThree`: `cliqueNum = 1`, `mais = 2`,
and `cliqueCoverNumber = 3`. -/
theorem cliqueNum_cycTournamentFinThree : cycTournamentFinThree.cliqueNum = 1 :=
  isTournament_cycTournamentFinThree.isOriented.cliqueNum_eq_one

/-- `cycTournamentFinThree.mais = 2`: any two vertices are acyclic, whereas all three vertices form
a directed 3-cycle. -/
theorem mais_cycTournamentFinThree : cycTournamentFinThree.mais = 2 := by
  refine le_antisymm ?_ ?_
  · rw [mais_def]
    refine csSup_le' fun n ⟨S, hS, hcard⟩ ↦ ?_
    by_contra! hgt
    have hScard : S.card = 3 := by
      have hle : S.card ≤ 3 := (S.card_le_univ).trans_eq (Fintype.card_fin 3)
      omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    have h0 : (0 : Fin 3) ∈ (S : Set (Fin 3)) := hSuniv ▸ Finset.mem_univ 0
    have h1 : (1 : Fin 3) ∈ (S : Set (Fin 3)) := hSuniv ▸ Finset.mem_univ 1
    have h2 : (2 : Fin 3) ∈ (S : Set (Fin 3)) := hSuniv ▸ Finset.mem_univ 2
    have h01 : (cycTournamentFinThree.induce S).Adj ⟨0, h0⟩ ⟨1, h1⟩ := by simp [induce_adj]
    have h12 : (cycTournamentFinThree.induce S).Adj ⟨1, h1⟩ ⟨2, h2⟩ := by simp [induce_adj]
    have h20 : (cycTournamentFinThree.induce S).Adj ⟨2, h2⟩ ⟨0, h0⟩ := by simp [induce_adj]
    exact hS ⟨0, h0⟩ (((TransGen.single h01).tail h12).tail h20)
  · have hacyc :
        (cycTournamentFinThree.induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).IsAcyclic := by
      rw [isAcyclic_iff]
      rintro ⟨x, hx⟩ hxx
      have hsub : ∀ {a b : (({0, 1} : Finset (Fin 3)) : Set (Fin 3))},
          TransGen (cycTournamentFinThree.induce
            (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).Adj a b →
            a.val = 0 ∧ b.val = 1 := by
        intro a b hab
        induction hab with
        | @single b hadj =>
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            simp_all [induce_adj, cycTournamentFinThree_adj]
        | @tail b c _ hbc ih =>
          rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hb hc
          have hb1 : b = 1 := ih.2
          subst hb1
          rcases hc with rfl | rfl <;> simp_all [induce_adj, cycTournamentFinThree_adj]
      have h01 := hsub hxx
      exact absurd (h01.1.symm.trans h01.2) (by decide)
    exact (show ({0, 1} : Finset (Fin 3)).card = 2 by decide) ▸ hacyc.card_le_mais

/-- `cycTournamentFinThree.cliqueCoverNumber = 3`. -/
theorem cliqueCoverNumber_cycTournamentFinThree : cycTournamentFinThree.cliqueCoverNumber = 3 := by
  simpa using isTournament_cycTournamentFinThree.isOriented.cliqueCoverNumber_eq_natCard

/-- Non-vacuity witness for `Digraph.IsCliqueCoverable` on a nontrivial vertex type. -/
theorem exists_nontrivial_isCliqueCoverable :
    ∃ (V : Type) (_ : Nontrivial V) (D : Digraph V), D.IsCliqueCoverable 1 := by
  refine ⟨Fin 2, inferInstance, ⊤, ?_⟩
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable, cliqueCoverNumber_top]
  exact le_rfl

/-- Non-tautology witness for `Digraph.IsCliqueCoverable` on a nontrivial vertex type. -/
theorem exists_nontrivial_not_isCliqueCoverable :
    ∃ (V : Type) (_ : Nontrivial V) (D : Digraph V), ¬ D.IsCliqueCoverable 1 := by
  refine ⟨Fin 2, inferInstance, ⊥, ?_⟩
  rw [← cliqueCoverNumber_le_iff_isCliqueCoverable, cliqueCoverNumber_bot]; simp

end Witnesses

end Digraph
