module

public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Digraph Independence, Stability Between Vertex Sets, and Shortest-Cycle Bounds

This module develops simple independent sets (`Digraph.IsSimpleIndepSet`,
`Digraph.IsSimpleNIndepSet`), extends the independence number API for `Digraph.indepNum` (imported
from `PaperLib.Combinatorics.Digraph.Domination`), bridges simple independence to stable sets
(`Digraph.IsStableSet` from `PaperLib.Combinatorics.Digraph.Kernel`), and establishes
bidirectional stability between vertex subsets (`Digraph.IsStableBetween`), tournament
characterizations, and the extremal shortest-cycle upper bound `D.egirth ≤ 2 * D.indepNum + 1`
for directed graphs (`Digraph V`, permitting self-loops unless excluded explicitly) across arbitrary
and finite vertex types:

1. **Simple independent sets, `n`-independent sets, stable-set bridge, and independence number**:
   `Digraph.IsSimpleIndepSet` and `Digraph.IsSimpleNIndepSet` via
   `Digraph.toSimpleGraphInclusive`, pairwise non-adjacency characterizations, bridge equivalences
   with `Digraph.IsStableSet` (`isStableSet_iff_isSimpleIndepSet_and_not_adj_self`,
   `isSimpleIndepSet_iff_isStableSet_loopless`, `IsLoopless.isStableSet_iff_isSimpleIndepSet`),
   invariance under `Digraph.reverse`, `Digraph.loopless`, and `SimpleGraph.toDigraph`,
   induced-subdigraph and morphism transport (`Digraph.Hom`, `Digraph.Embedding`, `Digraph.Iso`),
   and finite cardinality, attainment, and order characterizations for `Digraph.indepNum`.
2. **Stability between vertex subsets (`Digraph.IsStableBetween`)**:
   symmetry, subset monotonicity, empty/converse/loopless invariance, union of simple independent
   sets (`IsStableBetween.isSimpleIndepSet_union`), and superadditivity of induced independence
   numbers on finite vertex types (`IsStableBetween.indepNum_induce_add_indepNum_induce_le`,
   `IsStableBetween.ncard_add_indepNum_induce_le`, `IsStableBetween.indepNum_induce_le_sub`).
3. **Tournament bridge, cycle distances, and shortest-cycle bound**:
   characterization of finite tournaments as oriented digraphs with `indepNum ≤ 1`
   (`isTournament_iff_isOriented_and_indepNum_le_one`,
   `IsOriented.isTournament_induce_of_indepNum_le_one`), digirth lower bound `3 ≤ D.egirth` on
   oriented digraphs (`IsOriented.three_le_egirth`), transitivity and acyclicity of tournaments
   with `4 ≤ D.egirth` (`isTrans_of_isTournament_of_four_le_egirth`,
   `IsTournament.isAcyclic_of_four_le_egirth`), walk/cycle distance upper bounds
   (`edist_vertices_le`, `IndexedCycle.edist_le`), and the shortest-cycle bound
   `egirth_le_two_mul_indepNum_add_one`.
4. **Non-vacuity and sharpness witnesses**:
   explicit calculations on the cyclic `3`-tournament on `Fin 3`, the empty digraph `⊥` on `Fin 3`,
   the directed `5`-cycle on `Fin 5` witnessing equality `egirth = 2 * indepNum + 1 = 5`, and a
   tight stability witness on `Fin 4`.

### Boundary regimes
Two notions of vertex independence arise on general digraphs with possible self-loops:
`Digraph.IsSimpleIndepSet` (and `Digraph.indepNum`) quantifies pairwise non-adjacency over
distinct vertices `u ≠ v`, so self-loops do not affect `IsSimpleIndepSet` or `indepNum`
(equivalently, `D.IsSimpleIndepSet s ↔ D.loopless.IsStableSet s`); by contrast,
`Digraph.IsStableSet` (and its finite finset collection `Digraph.indepFinsets`) forbids *all* arcs
inside `s`, including self-loops `D.Adj v v`, so
`D.IsStableSet s ↔ D.IsSimpleIndepSet s ∧ ∀ v ∈ s, ¬ D.Adj v v` and the two notions coincide on
loopless digraphs. Moreover, pulling back simple independent sets along non-injective
homomorphisms `φ : D.Hom E` requires `E.IsLoopless`. Because `SimpleGraph.indepNum`
takes `sSup` in `ℕ` (which defaults to `0` on unbounded sets), cardinality/monotonicity bounds on
`indepNum` carry `[Finite V]` (or `[Finite W]` on embedding targets), while
`exists_isSimpleNIndepSet_indepNum` and `Iso.indepNum_eq` hold unconditionally on arbitrary
universe-polymorphic types.

## Main declarations

- `Digraph.IsSimpleIndepSet`, `Digraph.isSimpleIndepSet_iff`,
  `Digraph.isSimpleIndepSet_iff_pairwise_not_adj_and`,
  `Digraph.isStableSet_iff_isSimpleIndepSet_and_not_adj_self`,
  `Digraph.IsStableSet.isSimpleIndepSet`, `Digraph.isSimpleIndepSet_iff_isStableSet_loopless`,
  `Digraph.IsLoopless.isStableSet_iff_isSimpleIndepSet`,
  `Digraph.isSimpleIndepSet_induce_iff`, `Digraph.Hom.isSimpleIndepSet_preimage`,
  `Digraph.Embedding.isSimpleIndepSet_image`, `Digraph.Iso.isSimpleIndepSet_image_iff`
- `Digraph.IsSimpleNIndepSet`, `Digraph.isSimpleNIndepSet_iff`,
  `Digraph.isSimpleNIndepSet_induce_iff`
- `Digraph.IsSimpleIndepSet.card_le_indepNum`, `Digraph.IsSimpleIndepSet.ncard_le_indepNum`,
  `Digraph.IsStableSet.card_le_indepNum`, `Digraph.IsStableSet.ncard_le_indepNum`,
  `Digraph.exists_isSimpleNIndepSet_indepNum`, `Digraph.le_indepNum_iff`,
  `Digraph.indepNum_le_iff`, `Digraph.Iso.indepNum_eq`, `Digraph.Embedding.indepNum_le`,
  `Digraph.indepNum_induce_of_isSimpleIndepSet`
- `Digraph.IsStableBetween`, `Digraph.IsStableBetween.isSimpleIndepSet_union`,
  `Digraph.IsStableBetween.indepNum_induce_add_indepNum_induce_le`,
  `Digraph.IsStableBetween.ncard_add_indepNum_induce_le`,
  `Digraph.IsStableBetween.indepNum_induce_le_sub`
- `Digraph.isTournament_iff_isOriented_and_indepNum_le_one`,
  `Digraph.IsOriented.isTournament_induce_of_indepNum_le_one`,
  `Digraph.IsOriented.three_le_egirth`,
  `Digraph.isTrans_of_isTournament_of_four_le_egirth`,
  `Digraph.IsTournament.isAcyclic_of_four_le_egirth`, `Digraph.edist_vertices_le`,
  `Digraph.IndexedCycle.edist_le`, `Digraph.egirth_le_two_mul_indepNum_add_one`
- `Digraph.exists_fin_three_isTournament_indepNum_one_egirth_three`,
  `Digraph.indepNum_bot_fin_three_and_egirth_bot_fin_three`,
  `Digraph.exists_fin_five_isOriented_indepNum_two_egirth_five`,
  `Digraph.exists_fin_four_isStableBetween_indepNum_eq`

## References

* Patrick Hompe, *Proof of the Caccetta–Häggkvist conjecture for digraphs with small
  independence number*, arXiv:1908.02902 (2019) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Independent Sets, `n`-Independent Sets, and Independence Number -/

section SimpleIndepSet
variable {V : Type*}

/-- A subset `s : Set V` is a simple independent set in a digraph `D` if it is an independent set
in the inclusive underlying simple graph `D.toSimpleGraphInclusive` (equivalently, no two distinct
vertices of `s` have an arc between them in either direction, ignoring self-loops; compare
`Digraph.IsStableSet`, which forbids self-loops `D.Adj v v` as well). -/
@[expose] def IsSimpleIndepSet (D : Digraph V) (s : Set V) : Prop :=
  D.toSimpleGraphInclusive.IsIndepSet s

/-- Definitional unfolding of `Digraph.IsSimpleIndepSet`. -/
lemma isSimpleIndepSet_def (D : Digraph V) (s : Set V) :
    D.IsSimpleIndepSet s = D.toSimpleGraphInclusive.IsIndepSet s := rfl

/-- Pairwise non-adjacency characterization of `Digraph.IsSimpleIndepSet`:
`D.IsSimpleIndepSet s` holds if and only if no arc of `D` joins two distinct vertices of `s`. -/
@[grind =] theorem isSimpleIndepSet_iff {D : Digraph V} {s : Set V} :
    D.IsSimpleIndepSet s ↔ s.Pairwise fun u v ↦ ¬ D.Adj u v := by
  rw [isSimpleIndepSet_def, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv hne huv ↦ h hu hv hne ⟨hne, .inl huv⟩,
    fun h u hu v hv hne ⟨_, hadj⟩ ↦ hadj.elim (h hu hv hne) (h hv hu hne.symm)⟩

/-- Bidirectional pairwise non-adjacency characterization of `Digraph.IsSimpleIndepSet`. -/
theorem isSimpleIndepSet_iff_pairwise_not_adj_and {D : Digraph V} {s : Set V} :
    D.IsSimpleIndepSet s ↔ s.Pairwise fun u v ↦ ¬ D.Adj u v ∧ ¬ D.Adj v u := by
  rw [isSimpleIndepSet_iff]
  exact ⟨fun h u hu v hv hne ↦ ⟨h hu hv hne, h hv hu hne.symm⟩,
    fun h u hu v hv hne ↦ (h hu hv hne).1⟩

/-- `s` is independent in `D.toSimpleGraphInclusive` iff `s` is simple-independent in `D`. -/
theorem isSimpleIndepSet_toSimpleGraphInclusive_iff {D : Digraph V} {s : Set V} :
    D.toSimpleGraphInclusive.IsIndepSet s ↔ D.IsSimpleIndepSet s := .rfl

/-- `s : Set V` is stable in `D` iff it is simple-independent in `D` and free of self-loops. -/
theorem isStableSet_iff_isSimpleIndepSet_and_not_adj_self {D : Digraph V} {s : Set V} :
    D.IsStableSet s ↔ D.IsSimpleIndepSet s ∧ ∀ v ∈ s, ¬ D.Adj v v := by
  rw [isStableSet_iff, isSimpleIndepSet_iff]
  refine ⟨fun h ↦ ⟨fun u hu v hv _ ↦ h hu hv, fun v hv ↦ h hv hv⟩,
    fun ⟨hs, hloop⟩ u hu v hv ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact hloop u hu
  · exact hs hu hv hne

/-- Every stable set of `D` is simple-independent in `D`. -/
theorem IsStableSet.isSimpleIndepSet {D : Digraph V} {s : Set V}
    (h : D.IsStableSet s) : D.IsSimpleIndepSet s :=
  (isStableSet_iff_isSimpleIndepSet_and_not_adj_self.mp h).1

/-- Simple independent sets of `D` are precisely stable sets of its loopless truncation
`D.loopless`. -/
theorem isSimpleIndepSet_iff_isStableSet_loopless {D : Digraph V} {s : Set V} :
    D.IsSimpleIndepSet s ↔ D.loopless.IsStableSet s := by
  rw [isSimpleIndepSet_iff, isStableSet_iff]
  exact ⟨fun h u hu v hv ⟨hadj, hne⟩ ↦ h hu hv hne hadj,
    fun h u hu v hv hne hadj ↦ h hu hv ⟨hadj, hne⟩⟩

/-- In a loopless digraph `D`, stable sets coincide with simple independent sets. -/
theorem IsLoopless.isStableSet_iff_isSimpleIndepSet {D : Digraph V} (hD : D.IsLoopless)
    {s : Set V} : D.IsStableSet s ↔ D.IsSimpleIndepSet s :=
  hD.isStableSet_iff_isIndepSet_toSimpleGraphInclusive

/-- The empty vertex set is simple-independent in every digraph. -/
@[simp] theorem isSimpleIndepSet_empty (D : Digraph V) : D.IsSimpleIndepSet ∅ := by
  rw [isSimpleIndepSet_iff]
  exact Set.pairwise_empty _

/-- Every singleton vertex set is simple-independent in any digraph (even if looped). -/
@[simp] theorem isSimpleIndepSet_singleton (D : Digraph V) (v : V) : D.IsSimpleIndepSet {v} := by
  rw [isSimpleIndepSet_iff]
  exact Set.pairwise_singleton _ _

/-- A pair `{u, v}` is simple-independent in `D` if and only if `u ≠ v` implies
`¬ D.Adj u v ∧ ¬ D.Adj v u`. -/
theorem isSimpleIndepSet_pair {D : Digraph V} {u v : V} :
    D.IsSimpleIndepSet {u, v} ↔ (u ≠ v → ¬ D.Adj u v ∧ ¬ D.Adj v u) := by
  rw [isSimpleIndepSet_iff]
  refine ⟨fun h hne ↦ ⟨h (Set.mem_insert u _) (Set.mem_insert_of_mem _ rfl) hne,
    h (Set.mem_insert_of_mem _ rfl) (Set.mem_insert u _) hne.symm⟩, ?_⟩
  rintro h x (rfl | rfl) y (rfl | rfl) hne
  · exact (hne rfl).elim
  · exact (h hne).1
  · exact (h hne.symm).2
  · exact (hne rfl).elim

/-- Every vertex subset is simple-independent in the empty digraph `⊥`. -/
@[simp] theorem isSimpleIndepSet_bot (s : Set V) : (⊥ : Digraph V).IsSimpleIndepSet s := by
  rw [isSimpleIndepSet_iff]
  exact fun _ _ _ _ _ h ↦ h

/-- Arc reversal preserves and reflects simple independent sets. -/
@[simp] theorem isSimpleIndepSet_reverse_iff {D : Digraph V} {s : Set V} :
    D.reverse.IsSimpleIndepSet s ↔ D.IsSimpleIndepSet s := by
  rw [isSimpleIndepSet_def, isSimpleIndepSet_def, toSimpleGraphInclusive_reverse]

/-- Loopless truncation preserves and reflects simple independent sets. -/
@[simp] theorem isSimpleIndepSet_loopless_iff {D : Digraph V} {s : Set V} :
    D.loopless.IsSimpleIndepSet s ↔ D.IsSimpleIndepSet s := by
  rw [isSimpleIndepSet_def, isSimpleIndepSet_def, toSimpleGraphInclusive_loopless]

/-- A subset is simple-independent in `G.toDigraph` if and only if it is independent in `G`. -/
@[simp] theorem isSimpleIndepSet_toDigraph_iff {G : SimpleGraph V} {s : Set V} :
    G.toDigraph.IsSimpleIndepSet s ↔ G.IsIndepSet s := by
  rw [isSimpleIndepSet_def, SimpleGraph.toSimpleGraphInclusive_toDigraph]

/-- Subsets of a simple independent set are simple-independent. -/
theorem IsSimpleIndepSet.subset {D : Digraph V} {s t : Set V}
    (hs : D.IsSimpleIndepSet s) (hts : t ⊆ s) : D.IsSimpleIndepSet t := by
  rw [isSimpleIndepSet_iff] at hs ⊢
  exact hs.mono hts

/-- Simple independence is downward closed under spanning subdigraph inclusion. -/
theorem IsSimpleIndepSet.anti {D₁ D₂ : Digraph V} {s : Set V}
    (hle : D₁ ≤ D₂) (hs : D₂.IsSimpleIndepSet s) : D₁.IsSimpleIndepSet s := by
  rw [isSimpleIndepSet_iff] at hs ⊢
  exact fun u hu v hv hne huv ↦ hs hu hv hne (hle huv)

/-- A subset `t : Set S` is simple-independent in `D.induce S` if and only if `Subtype.val '' t` is
simple-independent in `D`. -/
@[simp] theorem isSimpleIndepSet_induce_iff {D : Digraph V} {S : Set V} {t : Set S} :
    (D.induce S).IsSimpleIndepSet t ↔ D.IsSimpleIndepSet (Subtype.val '' t) := by
  rw [isSimpleIndepSet_iff, isSimpleIndepSet_iff]
  constructor
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne huv
    exact h hu hv (fun heq ↦ hne (congrArg Subtype.val heq)) (induce_adj.mpr huv)
  · intro h u hu v hv hne huv
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (Subtype.val_injective.ne hne) (induce_adj.mp huv)

/-- Pushing a simple independent set of `D.induce S` into `V` yields a simple independent set of
`D`. -/
theorem IsSimpleIndepSet.of_induce {D : Digraph V} {S : Set V} {t : Set S}
    (ht : (D.induce S).IsSimpleIndepSet t) : D.IsSimpleIndepSet (Subtype.val '' t) :=
  isSimpleIndepSet_induce_iff.mp ht

/-- Pulling back a simple independent set of a loopless digraph `E` along any homomorphism
`φ : D.Hom E` yields a simple independent set of `D`. -/
theorem Hom.isSimpleIndepSet_preimage {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hE : E.IsLoopless) {t : Set W} (ht : E.IsSimpleIndepSet t) :
    D.IsSimpleIndepSet (φ ⁻¹' t) := by
  rw [isSimpleIndepSet_iff] at ht ⊢
  intro u hu v hv _ huv
  have hadj : E.Adj (φ u) (φ v) := φ.map_rel huv
  by_cases heq : φ u = φ v
  · exact hE.not_adj_self (φ u) (heq ▸ hadj)
  · exact ht hu hv heq hadj

/-- Pulling back a simple independent set along an injective homomorphism `φ : D.Hom E` yields a
simple independent set of `D` (even if `E` has self-loops). -/
theorem Hom.isSimpleIndepSet_preimage_of_injective {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Hom E) (hinj : Injective φ) {t : Set W} (ht : E.IsSimpleIndepSet t) :
    D.IsSimpleIndepSet (φ ⁻¹' t) := by
  rw [isSimpleIndepSet_iff] at ht ⊢
  exact fun _ hu _ hv hne huv ↦ ht hu hv (hinj.ne hne) (φ.map_rel huv)

/-- Digraph embeddings preserve and reflect simple independent sets under direct image. -/
theorem Embedding.isSimpleIndepSet_image_iff {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Embedding E) {s : Set V} : E.IsSimpleIndepSet (φ '' s) ↔ D.IsSimpleIndepSet s := by
  rw [isSimpleIndepSet_iff, isSimpleIndepSet_iff]
  constructor
  · intro h u hu v hv hne huv
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.injective.ne hne) (φ.map_rel_iff.mpr huv)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne huv
    exact h hu hv (fun heq ↦ hne (congrArg φ heq)) (φ.map_rel_iff.mp huv)

/-- Direct image of a simple independent set along a digraph embedding is simple-independent. -/
theorem Embedding.isSimpleIndepSet_image {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Embedding E) {s : Set V} (hs : D.IsSimpleIndepSet s) :
    E.IsSimpleIndepSet (φ '' s) :=
  φ.isSimpleIndepSet_image_iff.mpr hs

/-- Digraph isomorphisms preserve and reflect simple independent sets under direct image. -/
theorem Iso.isSimpleIndepSet_image_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {s : Set V} : E.IsSimpleIndepSet (φ '' s) ↔ D.IsSimpleIndepSet s :=
  Embedding.isSimpleIndepSet_image_iff φ.toRelEmbedding

/-- A finite set `s : Finset V` is a simple `n`-independent set in `D` if it is an `n`-independent
set in `D.toSimpleGraphInclusive` (that is, `D.IsSimpleIndepSet s` and `#s = n`). -/
@[expose] def IsSimpleNIndepSet (D : Digraph V) (n : ℕ) (s : Finset V) : Prop :=
  D.toSimpleGraphInclusive.IsNIndepSet n s

/-- Definitional unfolding of `Digraph.IsSimpleNIndepSet`. -/
lemma isSimpleNIndepSet_def (D : Digraph V) (n : ℕ) (s : Finset V) :
    D.IsSimpleNIndepSet n s = D.toSimpleGraphInclusive.IsNIndepSet n s := rfl

/-- `D.IsSimpleNIndepSet n s` holds if and only if `D.IsSimpleIndepSet s` and `#s = n`. -/
@[grind =] theorem isSimpleNIndepSet_iff {D : Digraph V} {n : ℕ} {s : Finset V} :
    D.IsSimpleNIndepSet n s ↔ D.IsSimpleIndepSet s ∧ #s = n := by
  rw [isSimpleNIndepSet_def, SimpleGraph.isNIndepSet_iff, isSimpleIndepSet_def]

/-- Characterization of simple `n`-independent sets in an induced subdigraph `D.induce S`. -/
theorem isSimpleNIndepSet_induce_iff {D : Digraph V} {S : Set V} {n : ℕ} {s : Finset S} :
    (D.induce S).IsSimpleNIndepSet n s ↔
      D.IsSimpleNIndepSet n (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [isSimpleNIndepSet_iff, isSimpleNIndepSet_iff, isSimpleIndepSet_induce_iff, Finset.coe_map,
    Finset.card_map]
  rfl

/-- Arc reversal preserves and reflects simple `n`-independent sets. -/
@[simp] theorem isSimpleNIndepSet_reverse_iff {D : Digraph V} {n : ℕ} {s : Finset V} :
    D.reverse.IsSimpleNIndepSet n s ↔ D.IsSimpleNIndepSet n s := by
  rw [isSimpleNIndepSet_def, isSimpleNIndepSet_def, toSimpleGraphInclusive_reverse]

/-- Loopless truncation preserves and reflects simple `n`-independent sets. -/
@[simp] theorem isSimpleNIndepSet_loopless_iff {D : Digraph V} {n : ℕ} {s : Finset V} :
    D.loopless.IsSimpleNIndepSet n s ↔ D.IsSimpleNIndepSet n s := by
  rw [isSimpleNIndepSet_def, isSimpleNIndepSet_def, toSimpleGraphInclusive_loopless]

/-- Supremum characterization of `Digraph.indepNum` over finite simple `n`-independent sets. -/
theorem indepNum_eq_sSup (D : Digraph V) :
    D.indepNum = sSup {n : ℕ | ∃ s : Finset V, D.IsSimpleNIndepSet n s} := rfl

/-- On a finite vertex type, every finite simple independent set has cardinality at most
`D.indepNum`. -/
theorem IsSimpleIndepSet.card_le_indepNum [Finite V] {D : Digraph V} {s : Finset V}
    (hs : D.IsSimpleIndepSet s) : #s ≤ D.indepNum :=
  SimpleGraph.IsIndepSet.card_le_indepNum hs

/-- On a finite vertex type, every simple independent set `s : Set V` satisfies
`s.ncard ≤ D.indepNum`. -/
theorem IsSimpleIndepSet.ncard_le_indepNum [Finite V] {D : Digraph V} {s : Set V}
    (hs : D.IsSimpleIndepSet s) : s.ncard ≤ D.indepNum := by
  obtain ⟨t, rfl⟩ := s.toFinite.exists_finset_coe
  simpa only [Set.ncard_coe_finset] using hs.card_le_indepNum

/-- On a finite vertex type, every finite stable set has cardinality at most `D.indepNum`. -/
theorem IsStableSet.card_le_indepNum [Finite V] {D : Digraph V} {s : Finset V}
    (hs : D.IsStableSet (s : Set V)) : #s ≤ D.indepNum :=
  hs.isSimpleIndepSet.card_le_indepNum

/-- On a finite vertex type, every stable set `s : Set V` satisfies `s.ncard ≤ D.indepNum`. -/
theorem IsStableSet.ncard_le_indepNum [Finite V] {D : Digraph V} {s : Set V}
    (hs : D.IsStableSet s) : s.ncard ≤ D.indepNum :=
  hs.isSimpleIndepSet.ncard_le_indepNum

/-- Every digraph `D` possesses a finite simple `D.indepNum`-independent set. -/
theorem exists_isSimpleNIndepSet_indepNum (D : Digraph V) :
    ∃ s : Finset V, D.IsSimpleNIndepSet D.indepNum s :=
  D.toSimpleGraphInclusive.exists_isNIndepSet_indepNum

/-- Every digraph on an empty vertex type has independence number `0`. -/
@[simp, grind =] theorem indepNum_of_isEmpty [IsEmpty V] (D : Digraph V) : D.indepNum = 0 := by
  rw [indepNum_def, ← SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_of_isEmpty]

/-- Every digraph on a finite nonempty vertex type has independence number at least `1`. -/
theorem one_le_indepNum [Finite V] [Nonempty V] (D : Digraph V) : 1 ≤ D.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : D.IsSimpleIndepSet (({v} : Finset V) : Set V) := by
    rw [Finset.coe_singleton]
    exact D.isSimpleIndepSet_singleton v
  simpa using hv.card_le_indepNum

/-- Every digraph on a finite nonempty vertex type has positive independence number. -/
theorem indepNum_pos [Finite V] [Nonempty V] (D : Digraph V) : 0 < D.indepNum :=
  D.one_le_indepNum

/-- On a finite vertex type, `D.indepNum = 0` if and only if `V` is empty. -/
@[grind =] theorem indepNum_eq_zero_iff [Finite V] {D : Digraph V} :
    D.indepNum = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ D.indepNum_of_isEmpty⟩
  by_contra hne
  have : Nonempty V := not_isEmpty_iff.mp hne
  exact (D.indepNum_pos).ne' h

/-- On a finite vertex type, `D.indepNum ≤ Nat.card V`. -/
theorem indepNum_le_natCard [Finite V] (D : Digraph V) : D.indepNum ≤ Nat.card V := by
  rw [indepNum_def, ← SimpleGraph.cliqueNum_compl]
  exact SimpleGraph.cliqueNum_le_natCard _

/-- On a `[Fintype V]` vertex type, `D.indepNum ≤ Fintype.card V`. -/
theorem indepNum_le_card [Fintype V] (D : Digraph V) : D.indepNum ≤ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using D.indepNum_le_natCard

/-- On a finite vertex type, `n ≤ D.indepNum` if and only if `D` admits a simple `n`-independent
set. -/
theorem le_indepNum_iff [Finite V] {D : Digraph V} {n : ℕ} :
    n ≤ D.indepNum ↔ ∃ s : Finset V, D.IsSimpleNIndepSet n s := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := D.exists_isSimpleNIndepSet_indepNum
    obtain ⟨ht_ind, ht_card⟩ := isSimpleNIndepSet_iff.mp ht
    obtain ⟨s, hst, hs_card⟩ := Finset.exists_subset_card_eq (h.trans_eq ht_card.symm)
    exact ⟨s, isSimpleNIndepSet_iff.mpr ⟨ht_ind.subset (Finset.coe_subset.mpr hst), hs_card⟩⟩
  · obtain ⟨hs_ind, hs_card⟩ := isSimpleNIndepSet_iff.mp hs
    exact hs_card ▸ hs_ind.card_le_indepNum

/-- On a finite vertex type, `D.indepNum ≤ n` if and only if every finite simple independent set in
`D` has cardinality at most `n`. -/
theorem indepNum_le_iff [Finite V] {D : Digraph V} {n : ℕ} :
    D.indepNum ≤ n ↔ ∀ s : Finset V, D.IsSimpleIndepSet s → #s ≤ n := by
  refine ⟨fun h s hs ↦ hs.card_le_indepNum.trans h, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := D.exists_isSimpleNIndepSet_indepNum
  obtain ⟨hs_ind, hs_card⟩ := isSimpleNIndepSet_iff.mp hs
  exact hs_card ▸ h s hs_ind

/-- The empty digraph `⊥` on `V` has independence number `Nat.card V`. -/
@[simp] theorem indepNum_bot : (⊥ : Digraph V).indepNum = Nat.card V := by
  rw [indepNum_def, toSimpleGraphInclusive_bot, ← SimpleGraph.cliqueNum_compl, compl_bot,
    SimpleGraph.cliqueNum_top]

/-- Loopless truncation preserves the independence number. -/
@[simp, grind =] theorem indepNum_loopless (D : Digraph V) : D.loopless.indepNum = D.indepNum := by
  rw [indepNum_def, indepNum_def, toSimpleGraphInclusive_loopless]

/-- The independence number of a bidirected simple graph `G.toDigraph` equals `G.indepNum`. -/
@[simp] theorem indepNum_toDigraph (G : SimpleGraph V) : G.toDigraph.indepNum = G.indepNum := by
  rw [indepNum_def, SimpleGraph.toSimpleGraphInclusive_toDigraph]

/-- Digraph isomorphisms preserve the independence number on arbitrary vertex types. -/
theorem Iso.indepNum_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.indepNum = D.indepNum := by
  rw [indepNum_eq_sSup, indepNum_eq_sSup]
  congr 1
  ext n
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨ht_ind, ht_card⟩ := isSimpleNIndepSet_iff.mp ht
    refine ⟨t.map φ.symm.toEquiv.toEmbedding, isSimpleNIndepSet_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.coe_map]
      exact (Iso.isSimpleIndepSet_image_iff φ.symm).mpr ht_ind
    · rw [Finset.card_map, ht_card]
  · rintro ⟨s, hs⟩
    obtain ⟨hs_ind, hs_card⟩ := isSimpleNIndepSet_iff.mp hs
    refine ⟨s.map φ.toEquiv.toEmbedding, isSimpleNIndepSet_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.coe_map]
      exact (Iso.isSimpleIndepSet_image_iff φ).mpr hs_ind
    · rw [Finset.card_map, hs_card]

/-- A digraph embedding into a finite target digraph does not decrease the independence number. -/
theorem Embedding.indepNum_le {W : Type*} [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Embedding E) : D.indepNum ≤ E.indepNum := by
  obtain ⟨s, hs⟩ := D.exists_isSimpleNIndepSet_indepNum
  obtain ⟨hs_ind, hs_card⟩ := isSimpleNIndepSet_iff.mp hs
  have himg : E.IsSimpleIndepSet ((s.map φ.toEmbedding : Finset W) : Set W) := by
    rw [Finset.coe_map]
    exact φ.isSimpleIndepSet_image hs_ind
  simpa only [Finset.card_map, hs_card] using himg.card_le_indepNum

/-- On any simple independent set `S : Set V`, the induced subdigraph `D.induce S` has
independence number `S.ncard`. -/
theorem indepNum_induce_of_isSimpleIndepSet {D : Digraph V} {S : Set V}
    (hS : D.IsSimpleIndepSet S) : (D.induce S).indepNum = S.ncard := by
  have hbot : (D.induce S).toSimpleGraphInclusive = ⊥ := by
    ext u v
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, induce_adj, SimpleGraph.bot_adj,
      iff_false, not_and, not_or]
    intro hne
    have hne' : (u : V) ≠ (v : V) := Subtype.val_injective.ne hne
    exact isSimpleIndepSet_iff_pairwise_not_adj_and.mp hS u.property v.property hne'
  rw [indepNum_def, hbot, ← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top,
    Nat.card_coe_set_eq]

end SimpleIndepSet

/-! ### 2. Stability Between Vertex Sets -/

section StableBetween
variable {V : Type*}

/-- Two vertex subsets `S₁` and `S₂` are stable (completely non-adjacent) in `D` if they are
disjoint and no arc of `D` runs between `S₁` and `S₂` in either direction. -/
@[expose] def IsStableBetween (D : Digraph V) (S₁ S₂ : Set V) : Prop :=
  Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ D.Adj u v ∧ ¬ D.Adj v u

/-- Definitional unfolding of `Digraph.IsStableBetween`. -/
lemma isStableBetween_def (D : Digraph V) (S₁ S₂ : Set V) :
    D.IsStableBetween S₁ S₂ =
      (Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ D.Adj u v ∧ ¬ D.Adj v u) := rfl

/-- Explicit disjointness and bidirectional non-adjacency characterization of `IsStableBetween`. -/
@[grind =] theorem isStableBetween_iff {D : Digraph V} {S₁ S₂ : Set V} :
    D.IsStableBetween S₁ S₂ ↔
      Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ D.Adj u v ∧ ¬ D.Adj v u := .rfl

/-- `Digraph.IsStableBetween` is symmetric in the two vertex sets. -/
theorem IsStableBetween.symm {D : Digraph V} {S₁ S₂ : Set V} (h : D.IsStableBetween S₁ S₂) :
    D.IsStableBetween S₂ S₁ :=
  ⟨h.1.symm, fun u hu v hv ↦ (h.2 v hv u hu).symm⟩

/-- Symmetry equivalence for `Digraph.IsStableBetween`. -/
theorem isStableBetween_comm {D : Digraph V} {S₁ S₂ : Set V} :
    D.IsStableBetween S₁ S₂ ↔ D.IsStableBetween S₂ S₁ :=
  ⟨IsStableBetween.symm, IsStableBetween.symm⟩

/-- `Digraph.IsStableBetween` is downward closed in its left set argument. -/
theorem IsStableBetween.subset_left {D : Digraph V} {S₁ S₁' S₂ : Set V}
    (h : D.IsStableBetween S₁ S₂) (hsub : S₁' ⊆ S₁) : D.IsStableBetween S₁' S₂ :=
  ⟨h.1.mono_left hsub, fun u hu v hv ↦ h.2 u (hsub hu) v hv⟩

/-- `Digraph.IsStableBetween` is downward closed in its right set argument. -/
theorem IsStableBetween.subset_right {D : Digraph V} {S₁ S₂ S₂' : Set V}
    (h : D.IsStableBetween S₁ S₂) (hsub : S₂' ⊆ S₂) : D.IsStableBetween S₁ S₂' :=
  ⟨h.1.mono_right hsub, fun u hu v hv ↦ h.2 u hu v (hsub hv)⟩

/-- The empty set is stable with every vertex set on the left. -/
@[simp] theorem isStableBetween_empty_left (D : Digraph V) (S : Set V) :
    D.IsStableBetween ∅ S :=
  ⟨disjoint_bot_left, fun _ h ↦ h.elim⟩

/-- The empty set is stable with every vertex set on the right. -/
@[simp] theorem isStableBetween_empty_right (D : Digraph V) (S : Set V) :
    D.IsStableBetween S ∅ :=
  (D.isStableBetween_empty_left S).symm

/-- Arc reversal preserves and reflects `Digraph.IsStableBetween`. -/
@[simp] theorem isStableBetween_reverse_iff {D : Digraph V} {S₁ S₂ : Set V} :
    D.reverse.IsStableBetween S₁ S₂ ↔ D.IsStableBetween S₁ S₂ := by
  rw [isStableBetween_iff, isStableBetween_iff]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ and_comm)

/-- Loopless truncation preserves and reflects `Digraph.IsStableBetween`. -/
@[simp] theorem isStableBetween_loopless_iff {D : Digraph V} {S₁ S₂ : Set V} :
    D.loopless.IsStableBetween S₁ S₂ ↔ D.IsStableBetween S₁ S₂ := by
  rw [isStableBetween_iff, isStableBetween_iff]
  refine and_congr_right fun hdisj ↦ forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
  have hne : u ≠ v := hdisj.ne_of_mem hu hv
  simp only [loopless_adj, ne_eq, hne, hne.symm, not_false_eq_true, and_true]

/-- The union of two simple independent sets that are stable with each other is a simple
independent set. -/
theorem IsStableBetween.isSimpleIndepSet_union {D : Digraph V} {S₁ S₂ : Set V}
    (h : D.IsStableBetween S₁ S₂) (h₁ : D.IsSimpleIndepSet S₁) (h₂ : D.IsSimpleIndepSet S₂) :
    D.IsSimpleIndepSet (S₁ ∪ S₂) := by
  rw [isSimpleIndepSet_iff] at h₁ h₂ ⊢
  rintro u (hu | hu) v (hv | hv) hne
  · exact h₁ hu hv hne
  · exact (h.2 u hu v hv).1
  · exact (h.2 v hv u hu).2
  · exact h₂ hu hv hne

/-- **Superadditivity of induced independence numbers under stability**: on a finite vertex type,
if `S₁` and `S₂` are stable in `D`, then `(D.induce S₁).indepNum + (D.induce S₂).indepNum` is at
most `D.indepNum`. -/
theorem IsStableBetween.indepNum_induce_add_indepNum_induce_le [Finite V] {D : Digraph V}
    {S₁ S₂ : Set V} (h : D.IsStableBetween S₁ S₂) :
    (D.induce S₁).indepNum + (D.induce S₂).indepNum ≤ D.indepNum := by
  classical
  obtain ⟨t₁, ht₁⟩ := (D.induce S₁).exists_isSimpleNIndepSet_indepNum
  obtain ⟨t₂, ht₂⟩ := (D.induce S₂).exists_isSimpleNIndepSet_indepNum
  let s₁ : Finset V := t₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let s₂ : Finset V := t₂.map ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨hs₁_ind, hs₁_card⟩ := isSimpleNIndepSet_iff.mp (isSimpleNIndepSet_induce_iff.mp ht₁)
  obtain ⟨hs₂_ind, hs₂_card⟩ := isSimpleNIndepSet_iff.mp (isSimpleNIndepSet_induce_iff.mp ht₂)
  have hs₁_sub : (s₁ : Set V) ⊆ S₁ := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact x.property
  have hs₂_sub : (s₂ : Set V) ⊆ S₂ := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact x.property
  have hstab : D.IsStableBetween (s₁ : Set V) (s₂ : Set V) :=
    (h.subset_left hs₁_sub).subset_right hs₂_sub
  have hunion : D.IsSimpleIndepSet ((s₁ ∪ s₂ : Finset V) : Set V) := by
    rw [Finset.coe_union]
    exact hstab.isSimpleIndepSet_union hs₁_ind hs₂_ind
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_coe.mp hstab.1
  calc
    (D.induce S₁).indepNum + (D.induce S₂).indepNum
        = #s₁ + #s₂ := by rw [hs₁_card, hs₂_card]
      _ = #(s₁ ∪ s₂) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ D.indepNum := hunion.card_le_indepNum

/-- On a finite vertex type, if `S₁` and `S₂` are stable in `D` and `S₁` is a simple independent
set, then `S₁.ncard + (D.induce S₂).indepNum ≤ D.indepNum`. -/
theorem IsStableBetween.ncard_add_indepNum_induce_le [Finite V] {D : Digraph V} {S₁ S₂ : Set V}
    (h : D.IsStableBetween S₁ S₂) (h₁ : D.IsSimpleIndepSet S₁) :
    S₁.ncard + (D.induce S₂).indepNum ≤ D.indepNum := by
  rw [← indepNum_induce_of_isSimpleIndepSet h₁]
  exact h.indepNum_induce_add_indepNum_induce_le

/-- On a finite vertex type, if `S₁` and `S₂` are stable in `D` and `S₁` is a simple independent
set (so `S₁.ncard ≤ D.indepNum`), then `(D.induce S₂).indepNum ≤ D.indepNum - S₁.ncard`. -/
theorem IsStableBetween.indepNum_induce_le_sub [Finite V] {D : Digraph V} {S₁ S₂ : Set V}
    (h : D.IsStableBetween S₁ S₂) (h₁ : D.IsSimpleIndepSet S₁) :
    (D.induce S₂).indepNum ≤ D.indepNum - S₁.ncard :=
  Nat.le_sub_of_add_le' (h.ncard_add_indepNum_induce_le h₁)

end StableBetween

/-! ### 3. Tournament Bridge, Cycle Distances, and Shortest-Cycle Bound -/

section TournamentAndEgirth
variable {V : Type*}

/-- **Independence characterization of finite tournaments**: on a finite vertex type `V`, a digraph
`D` is a tournament if and only if `D` is oriented (asymmetric) and `D.indepNum ≤ 1`. -/
theorem isTournament_iff_isOriented_and_indepNum_le_one [Finite V] {D : Digraph V} :
    D.IsTournament ↔ D.IsOriented ∧ D.indepNum ≤ 1 := by
  constructor
  · intro hT
    refine ⟨hT.isOriented, indepNum_le_iff.mpr fun s hs ↦ Finset.card_le_one.mpr fun u hu v hv ↦ ?_⟩
    by_contra hne
    have hno := isSimpleIndepSet_iff_pairwise_not_adj_and.mp hs hu hv hne
    exact (hT.adj_or_adj hne).elim hno.1 hno.2
  · rintro ⟨hor, hind⟩
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hor.isLoopless, fun u v hne ↦ ⟨hor.not_adj_symm, fun hnvu ↦ ?_⟩⟩
    classical
    by_contra hnuv
    have hpair : D.IsSimpleIndepSet (({u, v} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact isSimpleIndepSet_pair.mpr fun _ ↦ ⟨hnuv, hnvu⟩
    have hle : #({u, v} : Finset V) ≤ 1 := hpair.card_le_indepNum.trans hind
    rw [Finset.card_pair hne] at hle
    omega

/-- On a finite vertex type, if `D` is oriented and `(D.induce S).indepNum ≤ 1`, then the induced
subdigraph `D.induce S` is a tournament. -/
theorem IsOriented.isTournament_induce_of_indepNum_le_one [Finite V] {D : Digraph V}
    (hor : D.IsOriented) {S : Set V} (hS : (D.induce S).indepNum ≤ 1) :
    (D.induce S).IsTournament :=
  isTournament_iff_isOriented_and_indepNum_le_one.mpr ⟨hor.induce S, hS⟩

/-- Every directed cycle in an oriented digraph has length at least `3`. -/
theorem IsOriented.three_le_length_of_isCycle {D : Digraph V} (hD : D.IsOriented) {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  have h2 : 2 ≤ c.length := hD.isLoopless.two_le_length_of_isCycle hc
  by_contra hlt
  have hlen : c.length = 2 := by omega
  cases c with
  | nil => simp at hlen
  | @cons x _ p e =>
    cases p with
    | nil => simp at hlen
    | @cons y _ q e' =>
      have hq : TauCeti.ArrowWalk.length q = 0 := by
        change TauCeti.ArrowWalk.length q + 1 + 1 = 2 at hlen
        omega
      have hvy : v = y := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v y q hq
      exact hD.not_adj_symm (hvy ▸ e'.down) e.down

/-- Every oriented digraph has extended digirth at least `3`. -/
theorem IsOriented.three_le_egirth {D : Digraph V} (hD : D.IsOriented) : 3 ≤ D.egirth :=
  le_egirth_iff.mpr fun _ _ hc ↦ by exact_mod_cast hD.three_le_length_of_isCycle hc

/-- Any tournament `D` (on an arbitrary vertex type `V`) satisfying `4 ≤ D.egirth` has transitive
adjacency. -/
theorem isTrans_of_isTournament_of_four_le_egirth {D : Digraph V} (hT : D.IsTournament)
    (hg : 4 ≤ D.egirth) : IsTrans V D.Adj := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  have hne : u ≠ w := fun heq ↦ hT.isOriented.not_adj_symm huv (heq ▸ hvw)
  by_contra hnuw
  have hwu : D.Adj w u := (hT.adj_or_adj hne).resolve_left hnuw
  let p : TauCeti.ArrowWalk D.AdjHom u u :=
    (((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩).cons ⟨hvw⟩).cons ⟨hwu⟩
  have hle : D.egirth ≤ 3 := egirth_le_length_of_closed_walk p (Nat.succ_pos 2)
  exact absurd (hg.trans hle) (by decide)

/-- Any tournament `D` (on an arbitrary vertex type `V`) satisfying `4 ≤ D.egirth` is acyclic. -/
theorem IsTournament.isAcyclic_of_four_le_egirth {D : Digraph V} (hT : D.IsTournament)
    (hg : 4 ≤ D.egirth) : D.IsAcyclic :=
  isAcyclic_iff_quiverIsAcyclic.mpr
    (hT.isTrans_iff_quiverIsAcyclic.mp (isTrans_of_isTournament_of_four_le_egirth hT hg))

/-- Along any directed walk `p`, the extended directed distance from the `i`-th vertex to the
`j`-th vertex (`i ≤ j ≤ p.length`) is at most `j - i`. -/
theorem edist_vertices_le {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    D.edist
      (p.vertices[i]'
        ((show p.vertices.length = p.length + 1 from
          @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p).symm ▸ by omega))
      (p.vertices[j]'
        ((show p.vertices.length = p.length + 1 from
          @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p).symm ▸ by omega)) ≤
      (j - i : ℕ) := by
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have hchain := List.isChain_iff_getElem.mp (isChain_vertices p)
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · have hk1 : k + 1 < p.vertices.length := by omega
      have hadj : D.Adj (p.vertices[k]'(by omega)) (p.vertices[k + 1]'hk1) := hchain k hk1
      calc
        D.edist (p.vertices[i]'_) (p.vertices[k + 1]'_)
            ≤ D.edist (p.vertices[i]'(by omega)) (p.vertices[k]'(by omega)) +
                D.edist (p.vertices[k]'(by omega)) (p.vertices[k + 1]'hk1) :=
          D.edist_triangle _ _ _
        _ ≤ (k - i : ℕ) + 1 := add_le_add (ih hik (by omega)) (edist_le_of_adj hadj)
        _ = (k + 1 - i : ℕ) := by exact_mod_cast (Nat.succ_sub hik).symm
    · simp

private lemma IndexedCycle.edist_add_mod_le {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    (C : D.IndexedCycle m) (i : Fin m) (d : ℕ) :
    D.edist (C.vertex i) (C.vertex ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩) ≤ d := by
  induction d with
  | zero =>
    have h0 : (⟨(i.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [h0]
    simp
  | succ k ih =>
    let x : Fin m := ⟨(i.val + k) % m, Nat.mod_lt _ hm⟩
    have hstep_eq :
        (⟨(x.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩ : Fin m) =
          ⟨(i.val + (k + 1)) % m, Nat.mod_lt _ hm⟩ := by
      ext
      change ((i.val + k) % m + 1) % m = (i.val + (k + 1)) % m
      rw [Nat.mod_add_mod, Nat.add_assoc]
    calc
      D.edist (C.vertex i) (C.vertex ⟨(i.val + (k + 1)) % m, Nat.mod_lt _ hm⟩)
          ≤ D.edist (C.vertex i) (C.vertex x) +
              D.edist (C.vertex x) (C.vertex ⟨(i.val + (k + 1)) % m, Nat.mod_lt _ hm⟩) :=
        D.edist_triangle _ _ _
      _ ≤ (k : ℕ∞) + 1 := add_le_add ih (edist_le_of_adj (hstep_eq ▸ C.adj_step x))
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Along any `IndexedCycle` `C` of length `m`, the extended directed distance from `C.vertex i` to
`C.vertex j` is at most `(j.val + m - i.val) % m`. -/
theorem IndexedCycle.edist_le {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (i j : Fin m) :
    D.edist (C.vertex i) (C.vertex j) ≤ ((j.val + m - i.val) % m : ℕ) := by
  have hm : 1 ≤ m := Nat.zero_lt_of_lt i.isLt
  let d : ℕ := (j.val + m - i.val) % m
  have hj_eq : (⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := by
    ext
    have hi := i.isLt
    have hj := j.isLt
    calc
      (i.val + (j.val + m - i.val) % m) % m
          = (i.val + (j.val + m - i.val)) % m := Nat.add_mod_mod _ _ _
      _ = (j.val + m) % m := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa only [hj_eq] using C.edist_add_mod_le hm i d

/-- **Shortest-cycle bound via independence number**: every non-acyclic digraph `D` on a finite
vertex type `V` satisfies `D.egirth ≤ 2 * D.indepNum + 1`. -/
theorem egirth_le_two_mul_indepNum_add_one [Finite V] {D : Digraph V} (h : ¬ D.IsAcyclic) :
    D.egirth ≤ 2 * D.indepNum + 1 := by
  obtain ⟨v, c, hc, hlen⟩ :=
    exists_isCycle_length_eq_egirth_of_ne_top (egirth_ne_top_iff_not_isAcyclic.mpr h)
  set m : ℕ := c.length
  have hm1 : 1 ≤ m := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  suffices hm_le : m ≤ 2 * D.indepNum + 1 by
    rw [← hlen]
    exact_mod_cast hm_le
  by_contra hlt
  have hm_ge : 2 * D.indepNum + 2 ≤ m := by omega
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hm1).mp ⟨v, c, hc, rfl⟩
  let idx : Fin (D.indepNum + 1) → Fin m := fun a ↦ ⟨2 * a.val, by omega⟩
  have hidx_inj : Injective idx := fun a b hab ↦ by
    have hval : 2 * a.val = 2 * b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  let emb : Fin (D.indepNum + 1) ↪ V := ⟨C.vertex ∘ idx, C.injective.comp hidx_inj⟩
  let s : Finset V := Finset.univ.map emb
  have hs_ind : D.IsSimpleIndepSet (s : Set V) := by
    rw [isSimpleIndepSet_iff]
    intro x hx y hy hne hxy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    have hab : a.val ≠ b.val := fun heq ↦ hne (congrArg emb (Fin.ext heq))
    have hbound : m ≤ 1 + (2 * a.val + m - 2 * b.val) % m := by
      have heg : (m : ℕ∞) ≤ 1 + (((2 * a.val + m - 2 * b.val) % m : ℕ) : ℕ∞) := calc
        (m : ℕ∞) = D.egirth := hlen
        _ ≤ 1 + D.edist (C.vertex (idx b)) (C.vertex (idx a)) := egirth_le_one_add_edist_of_adj hxy
        _ ≤ 1 + ((2 * a.val + m - 2 * b.val) % m : ℕ) :=
            add_le_add_right (C.edist_le (idx b) (idx a)) 1
      exact_mod_cast heg
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
    · have hmod_lt : 2 * a.val + m - 2 * b.val < m := by omega
      rw [Nat.mod_eq_of_lt hmod_lt] at hbound
      omega
    · have hdiff_lt : 2 * a.val - 2 * b.val < m := by omega
      have hsub_eq : 2 * a.val + m - 2 * b.val = (2 * a.val - 2 * b.val) + m := by omega
      rw [hsub_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt] at hbound
      omega
  have hcard : D.indepNum + 1 ≤ D.indepNum := by
    simpa [s] using hs_ind.card_le_indepNum
  omega

end TournamentAndEgirth

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial witness on `Fin 3`: `cycTournamentFinThree` (`0 → 1 → 2 → 0`) is loopless, is a
tournament, is not acyclic, and satisfies `indepNum = 1` and `egirth = 3 = 2 * 1 + 1` (witnessing
sharpness of both `egirth_le_two_mul_indepNum_add_one` at `indepNum = 1` and `4 ≤ D.egirth` in
`IsTournament.isAcyclic_of_four_le_egirth`). -/
theorem exists_fin_three_isTournament_indepNum_one_egirth_three :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsTournament ∧ ¬ D.IsAcyclic ∧
      D.indepNum = 1 ∧ D.egirth = 3 := by
  let D := cycTournamentFinThree
  have hT : D.IsTournament := isTournament_cycTournamentFinThree
  have hnot_acyc : ¬ D.IsAcyclic := fun hacyc ↦
    not_isTrans_cycTournamentFinThree
      (hT.isTrans_iff_quiverIsAcyclic.mpr (isAcyclic_iff_quiverIsAcyclic.mp hacyc))
  have hind : D.indepNum = 1 :=
    le_antisymm (isTournament_iff_isOriented_and_indepNum_le_one.mp hT).2 D.one_le_indepNum
  have heg : D.egirth = 3 := by
    refine le_antisymm ?_ hT.isOriented.three_le_egirth
    have hle := egirth_le_two_mul_indepNum_add_one hnot_acyc
    rw [hind] at hle
    exact hle
  exact ⟨D, hT.isLoopless, hT, hnot_acyc, hind, heg⟩

/-- On `Fin 3`, the empty digraph `⊥` satisfies `indepNum = 3` and `egirth = ⊤`, witnessing
necessity of `¬ D.IsAcyclic` in `egirth_le_two_mul_indepNum_add_one`. -/
theorem indepNum_bot_fin_three_and_egirth_bot_fin_three :
    (⊥ : Digraph (Fin 3)).indepNum = 3 ∧ (⊥ : Digraph (Fin 3)).egirth = ⊤ :=
  ⟨by simp, egirth_bot⟩

/-- Sharpness witness on `Fin 5`: the directed `5`-cycle `u → u + 1` is loopless, oriented, and not
acyclic, with `indepNum = 2` and `egirth = 5 = 2 * 2 + 1`, demonstrating sharpness of
`egirth_le_two_mul_indepNum_add_one` at `indepNum = 2`. -/
theorem exists_fin_five_isOriented_indepNum_two_egirth_five :
    ∃ D : Digraph (Fin 5), D.IsLoopless ∧ D.IsOriented ∧ ¬ D.IsAcyclic ∧
      D.indepNum = 2 ∧ D.egirth = 5 := by
  let D : Digraph (Fin 5) := ⟨fun u v ↦ v = u + 1⟩
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    change v = u + 1 → ¬ u = v + 1
    fin_cases u <;> fin_cases v <;> decide
  have hnot_acyc : ¬ D.IsAcyclic := by
    intro hacyc
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h23 : D.Adj 2 3 := rfl
    have h34 : D.Adj 3 4 := rfl
    have h40 : D.Adj 4 0 := rfl
    exact hacyc 0 (((((TransGen.single h01).tail h12).tail h23).tail h34).tail h40)
  have hind : D.indepNum = 2 := by
    refine le_antisymm (indepNum_le_iff.mpr fun s hs ↦ ?_) ?_
    · rw [isSimpleIndepSet_iff] at hs
      have hstep : ∀ i : Fin 5, (if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0) ≤ 1 := by
        intro i
        by_cases hi : i ∈ s <;> by_cases hi1 : i + 1 ∈ s
        · have hne : i ≠ i + 1 := by fin_cases i <;> decide
          exact (hs hi hi1 hne rfl).elim
        · simp [hi, hi1]
        · simp [hi, hi1]
        · simp [hi, hi1]
      have hsum : ∑ i : Fin 5, ((if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0)) ≤ 5 :=
        (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq (by decide)
      have htwice :
          ∑ i : Fin 5, ((if i ∈ s then 1 else 0) + (if i + 1 ∈ s then 1 else 0)) = 2 * #s := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : Fin 5, if i ∈ s then 1 else 0) = #s := by simp
        have h2 : (∑ i : Fin 5, if i + 1 ∈ s then 1 else 0) = #s :=
          (Fintype.sum_equiv (Equiv.addRight (1 : Fin 5))
            (fun i ↦ if i + 1 ∈ s then 1 else 0)
            (fun i ↦ if i ∈ s then 1 else 0) fun _ ↦ rfl).trans h1
        rw [h1, h2, two_mul]
      omega
    · have h02 : D.IsSimpleIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        rw [Finset.coe_insert, Finset.coe_singleton, isSimpleIndepSet_pair]
        intro _
        exact ⟨by decide, by decide⟩
      simpa using h02.card_le_indepNum
  have hwalk_end : ∀ {u w : Fin 5} (p : TauCeti.ArrowWalk D.AdjHom u w),
      w.val = (u.val + p.length) % 5 := by
    intro u w p
    induction p with
    | nil =>
      change u.val = (u.val + 0) % 5
      exact (Nat.mod_eq_of_lt u.isLt).symm
    | @cons x y q e ih =>
      have hy : y = x + 1 := e.down
      have hy_val : y.val = (x.val + 1) % 5 := by
        rw [hy]
        exact Fin.val_add x 1
      change y.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % 5
      rw [hy_val, ih, Nat.mod_add_mod, Nat.add_assoc]
  have heg : D.egirth = 5 := by
    refine le_antisymm ?_ (le_egirth_iff.mpr fun v c hc ↦ ?_)
    · have hle := egirth_le_two_mul_indepNum_add_one hnot_acyc
      rw [hind] at hle
      exact hle
    · have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
      have hv_lt := v.isLt
      have hmod := hwalk_end c
      exact_mod_cast show 5 ≤ c.length by omega
  exact ⟨D, hor.isLoopless, hor, hnot_acyc, hind, heg⟩

/-- Nontrivial stability witness on `Fin 4`: on the oriented digraph with sole arc `2 → 3`, the
subsets `S₁ = {0, 1}` and `S₂ = {2, 3}` satisfy `D.IsStableBetween S₁ S₂`, `S₁` is
simple-independent of cardinality `2`, `D.induce S₂` is a `2`-vertex tournament of independence
number `1`, and `D.indepNum = 3 = S₁.ncard + (D.induce S₂).indepNum`. -/
theorem exists_fin_four_isStableBetween_indepNum_eq :
    ∃ (D : Digraph (Fin 4)) (S₁ S₂ : Set (Fin 4)),
      D ≠ ⊥ ∧ D.IsOriented ∧ D.IsStableBetween S₁ S₂ ∧
      D.IsSimpleIndepSet S₁ ∧ S₁.ncard = 2 ∧
      ¬ D.IsSimpleIndepSet S₂ ∧ (D.induce S₂).IsTournament ∧ (D.induce S₂).indepNum = 1 ∧
      D.indepNum = 3 := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ u = 2 ∧ v = 3⟩
  let S₁ : Set (Fin 4) := ({0, 1} : Finset (Fin 4))
  let S₂ : Set (Fin 4) := ({2, 3} : Finset (Fin 4))
  have hne_bot : D ≠ ⊥ := by
    intro h
    have hadj : D.Adj 2 3 := ⟨rfl, rfl⟩
    rw [h] at hadj
    exact hadj
  have hor : D.IsOriented := by
    rw [isOriented_iff]
    rintro u v ⟨rfl, rfl⟩ ⟨h32, -⟩
    exact absurd h32 (by decide)
  have hstab : D.IsStableBetween S₁ S₂ := by
    refine ⟨?_, ?_⟩
    · exact Finset.disjoint_coe.mpr (by decide)
    · intro u hu v hv
      simp only [S₁, S₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hS₁_ind : D.IsSimpleIndepSet S₁ := by
    simp only [S₁, Finset.coe_insert, Finset.coe_singleton]
    exact isSimpleIndepSet_pair.mpr fun _ ↦ ⟨by decide, by decide⟩
  have hS₁_card : S₁.ncard = 2 := by
    rw [Set.ncard_coe_finset]
    decide
  have hS₂_not_ind : ¬ D.IsSimpleIndepSet S₂ := by
    intro h
    simp only [S₂, Finset.coe_insert, Finset.coe_singleton] at h
    exact (isSimpleIndepSet_pair.mp h (by decide)).1 ⟨rfl, rfl⟩
  have hS₂_indepNum : (D.induce S₂).indepNum = 1 := by
    have hneS₂ : Nonempty S₂ := ⟨⟨2, by simp [S₂]⟩⟩
    refine le_antisymm (indepNum_le_iff.mpr fun t ht ↦ ?_) (D.induce S₂).one_le_indepNum
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    have hno := isSimpleIndepSet_iff_pairwise_not_adj_and.mp ht ha hb hab
    rcases a with ⟨a, haS⟩
    rcases b with ⟨b, hbS⟩
    simp only [S₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at haS hbS
    rcases haS with rfl | rfl <;> rcases hbS with rfl | rfl
    · exact hab rfl
    · exact hno.1 (induce_adj.mpr ⟨rfl, rfl⟩)
    · exact hno.2 (induce_adj.mpr ⟨rfl, rfl⟩)
    · exact hab rfl
  have hS₂_tourn : (D.induce S₂).IsTournament :=
    hor.isTournament_induce_of_indepNum_le_one hS₂_indepNum.le
  have hD_indepNum : D.indepNum = 3 := by
    refine le_antisymm ?_ ?_
    · refine indepNum_le_iff.mpr fun t ht ↦ ?_
      by_contra hgt
      have h4 : #t = 4 := by
        have hle := Finset.card_le_univ t
        rw [Fintype.card_fin] at hle
        omega
      have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t h4
      subst ht_univ
      exact (isSimpleIndepSet_iff.mp ht)
        (Finset.mem_coe.mpr (Finset.mem_univ (2 : Fin 4)))
        (Finset.mem_coe.mpr (Finset.mem_univ (3 : Fin 4)))
        (by decide) ⟨rfl, rfl⟩
    · have hge := hstab.ncard_add_indepNum_induce_le hS₁_ind
      rw [hS₁_card, hS₂_indepNum] at hge
      exact hge
  exact ⟨D, S₁, S₂, hne_bot, hor, hstab, hS₁_ind, hS₁_card, hS₂_not_ind, hS₂_tourn,
    hS₂_indepNum, hD_indepNum⟩

end Witnesses

end Digraph
