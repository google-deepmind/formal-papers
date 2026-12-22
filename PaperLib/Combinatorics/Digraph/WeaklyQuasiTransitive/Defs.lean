module

public import PaperLib.Combinatorics.Digraph.LocalSemicomplete.Defs
public import PaperLib.Combinatorics.Digraph.QuasiTransitive.Defs

import Mathlib.Tactic.FinCases

/-!
# Weakly Quasi-Transitive and Extended Semicomplete Digraphs: Definitions and Basic Algebra

This module introduces *asynchronous neighbors* (`Digraph.AreAsyncNeighbors`), *weakly
quasi-transitive digraphs* (`Digraph.IsWeaklyQuasiTransitive`), and *extended semicomplete
digraphs* (`Digraph.IsExtendedSemicomplete`), establishing their basic closure laws and inclusion
hierarchy relative to quasi-transitive, transitive oriented, semicomplete, and symmetric digraphs:

1. **Asynchronous neighbors (`Digraph.AreAsyncNeighbors`)**:
   pairs of neighbors of `v` in `D.toSimpleGraphInclusive` that are not `Digraph.AreSyncNeighbors`
   of `v`; symmetry, distinctness of endpoints, converse invariance, isomorphism and induced
   subdigraph functoriality, and explicit adjacency characterization.
2. **Weakly quasi-transitive digraphs (`Digraph.IsWeaklyQuasiTransitive`)**:
   digraphs in which every pair of asynchronous neighbors of any vertex is adjacent in
   `D.toSimpleGraphInclusive`; `Decidable` instance, closure under converse, embeddings, induced
   subdigraphs, isomorphisms, loopless truncation, and unconditional generalized substitution
   `D.subst H` (without single-vertex restrictions at symmetric arcs).
3. **Extended semicomplete digraphs (`Digraph.IsExtendedSemicomplete`)**:
   digraphs isomorphic to a substitution `S.subst (fun _ ↦ ⊥)` of independent sets into a
   semicomplete digraph `S`; universe-polymorphic substitution constructor, non-adjacency
   equivalence characterization, `Decidable` instance, converse/induced/isomorphism closure, and
   inclusion into `IsWeaklyQuasiTransitive`.
4. **Containment hierarchy and basic separations**:
   inclusion of `IsQuasiTransitive`, `IsTransitiveOriented`, `IsSemicomplete`, `IsSymmetric`, and
   `IsExtendedSemicomplete` inside `IsWeaklyQuasiTransitive`, together with finite separation
   witnesses showing non-quasi-transitive symmetric and extended semicomplete digraphs.

## Main declarations

- `Digraph.AreAsyncNeighbors`, `Digraph.areAsyncNeighbors_iff`, `Digraph.AreAsyncNeighbors.symm`,
  `Digraph.AreAsyncNeighbors.ne`, `Digraph.Iso.areAsyncNeighbors_iff`
- `Digraph.IsWeaklyQuasiTransitive`, `Digraph.isWeaklyQuasiTransitive_iff`,
  `Digraph.IsWeaklyQuasiTransitive.reverse`, `Digraph.IsWeaklyQuasiTransitive.induce`,
  `Digraph.Iso.isWeaklyQuasiTransitive_iff`, `Digraph.IsWeaklyQuasiTransitive.loopless`,
  `Digraph.subst_isWeaklyQuasiTransitive`, `Digraph.isWeaklyQuasiTransitive_subst_iff`
- `Digraph.IsExtendedSemicomplete`, `Digraph.isExtendedSemicomplete_of_iso_subst`,
  `Digraph.isExtendedSemicomplete_iff_isLoopless_and_nonAdj`,
  `Digraph.IsExtendedSemicomplete.isLoopless`, `Digraph.IsExtendedSemicomplete.reverse`,
  `Digraph.IsExtendedSemicomplete.induce`, `Digraph.Iso.isExtendedSemicomplete_iff`,
  `Digraph.IsSemicomplete.isExtendedSemicomplete`
- `Digraph.IsQuasiTransitive.isWeaklyQuasiTransitive`,
  `Digraph.IsTransitiveOriented.isWeaklyQuasiTransitive`,
  `Digraph.IsSemicomplete.isWeaklyQuasiTransitive`,
  `Digraph.IsSymmetric.isWeaklyQuasiTransitive`,
  `Digraph.IsExtendedSemicomplete.isWeaklyQuasiTransitive`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

public section

open Function Relation
open scoped Digraph

namespace Digraph

/-! ### 1. Asynchronous Neighbors -/

section AsyncNeighbors
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- Two distinct neighbors `u` and `w` of `v` in `D.toSimpleGraphInclusive` are *asynchronous*
neighbors of `v` if they are not `Digraph.AreSyncNeighbors` of `v` (i.e., they do not simultaneously
lie in `N⁻(v) \ N⁺(v)`, or in `N⁺(v) \ N⁻(v)`, or in `N⁻(v) ∩ N⁺(v)`). -/
@[expose] def AreAsyncNeighbors (D : Digraph V) (v u w : V) : Prop :=
  D.toSimpleGraphInclusive.Adj v u ∧ D.toSimpleGraphInclusive.Adj v w ∧
    ¬ D.AreSyncNeighbors v u w

/-- Definitional unfolding of `Digraph.AreAsyncNeighbors`. -/
lemma areAsyncNeighbors_def (D : Digraph V) (v u w : V) :
    D.AreAsyncNeighbors v u w =
      (D.toSimpleGraphInclusive.Adj v u ∧ D.toSimpleGraphInclusive.Adj v w ∧
        ¬ D.AreSyncNeighbors v u w) := rfl

/-- Characterization of `Digraph.AreAsyncNeighbors`. -/
@[grind =] theorem areAsyncNeighbors_iff {D : Digraph V} {v u w : V} :
    D.AreAsyncNeighbors v u w ↔
      D.toSimpleGraphInclusive.Adj v u ∧ D.toSimpleGraphInclusive.Adj v w ∧
        ¬ D.AreSyncNeighbors v u w := .rfl

/-- Explicit directional characterization of asynchronous neighbors of `v`. -/
theorem areAsyncNeighbors_iff_adj {D : Digraph V} {v u w : V} :
    D.AreAsyncNeighbors v u w ↔
      v ≠ u ∧ v ≠ w ∧ (D.Adj u v ∨ D.Adj v u) ∧ (D.Adj w v ∨ D.Adj v w) ∧
        (¬ (D.Adj u v ↔ D.Adj w v) ∨ ¬ (D.Adj v u ↔ D.Adj v w)) := by
  rw [areAsyncNeighbors_iff, toSimpleGraphInclusive_adj, toSimpleGraphInclusive_adj,
    areSyncNeighbors_iff_adj]
  tauto

/-- Decidability of `Digraph.AreAsyncNeighbors` on decidable adjacency relations. -/
instance instDecidableAreAsyncNeighbors [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v u w : V) : Decidable (D.AreAsyncNeighbors v u w) :=
  decidable_of_iff' _ areAsyncNeighbors_iff_adj

/-- Asynchronous neighbor relation is symmetric in `u` and `w`. -/
@[symm] theorem AreAsyncNeighbors.symm {v u w : V} (h : D.AreAsyncNeighbors v u w) :
    D.AreAsyncNeighbors v w u :=
  ⟨h.2.1, h.1, fun hs ↦ h.2.2 hs.symm⟩

/-- Asynchronous neighbors of `v` are necessarily distinct from each other and from `v`. -/
theorem AreAsyncNeighbors.ne {v u w : V} (h : D.AreAsyncNeighbors v u w) :
    u ≠ w ∧ v ≠ u ∧ v ≠ w := by
  have h1 := h.1.ne
  have h2 := h.2.1.ne
  refine ⟨fun heq ↦ h.2.2 ?_, h1, h2⟩
  subst heq
  rw [areSyncNeighbors_iff_adj]
  exact ⟨((toSimpleGraphInclusive_adj D v u).mp h.1).2.symm, Iff.rfl, Iff.rfl⟩

/-- Asynchronous neighbors of `v` either send an arc in opposite directions through `v` or have
one symmetric and one non-symmetric connection with `v`. -/
theorem AreAsyncNeighbors.mem_cases {v u w : V} (h : D.AreAsyncNeighbors v u w) :
    (D.Adj u v ∧ D.Adj v w) ∨ (D.Adj w v ∧ D.Adj v u) := by
  rw [areAsyncNeighbors_iff_adj] at h
  rcases h.2.2 with ⟨hu, hw, hne⟩
  rcases hu with huv | hvu <;> rcases hw with hwv | hvw
  · by_cases hvu : D.Adj v u
    · exact .inr ⟨hwv, hvu⟩
    · by_cases hvw : D.Adj v w
      · exact .inl ⟨huv, hvw⟩
      · exact (hne.elim (fun hc ↦ hc ⟨fun _ ↦ hwv, fun _ ↦ huv⟩)
          (fun hc ↦ hc ⟨fun h ↦ (hvu h).elim, fun h ↦ (hvw h).elim⟩)).elim
  · exact .inl ⟨huv, hvw⟩
  · exact .inr ⟨hwv, hvu⟩
  · by_cases huv : D.Adj u v
    · exact .inl ⟨huv, hvw⟩
    · by_cases hwv : D.Adj w v
      · exact .inr ⟨hwv, hvu⟩
      · exact (hne.elim (fun hc ↦ hc ⟨fun h ↦ (huv h).elim, fun h ↦ (hwv h).elim⟩)
          (fun hc ↦ hc ⟨fun _ ↦ hvw, fun _ ↦ hvu⟩)).elim

/-- Arc reversal preserves and reflects `AreAsyncNeighbors`. -/
@[simp] theorem areAsyncNeighbors_reverse_iff {D : Digraph V} {v u w : V} :
    D.reverse.AreAsyncNeighbors v u w ↔ D.AreAsyncNeighbors v u w := by
  simp only [areAsyncNeighbors_iff, toSimpleGraphInclusive_reverse, areSyncNeighbors_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `AreAsyncNeighbors`. -/
theorem Iso.areAsyncNeighbors_iff (φ : D.Iso E) {v u w : V} :
    E.AreAsyncNeighbors (φ v) (φ u) (φ w) ↔ D.AreAsyncNeighbors v u w := by
  simp only [Digraph.areAsyncNeighbors_iff, toSimpleGraphInclusive_adj, φ.areSyncNeighbors_iff,
    φ.map_rel_iff, φ.injective.ne_iff]

/-- Induced subdigraphs preserve and reflect `AreAsyncNeighbors`. -/
@[simp] theorem areAsyncNeighbors_induce_iff {D : Digraph V} {S : Set V} {v u w : S} :
    (D.induce S).AreAsyncNeighbors v u w ↔ D.AreAsyncNeighbors v.val u.val w.val := by
  simp only [areAsyncNeighbors_iff, toSimpleGraphInclusive_induce, SimpleGraph.induce_adj,
    areSyncNeighbors_induce_iff]

end AsyncNeighbors

/-! ### 2. Weakly Quasi-Transitive Digraphs -/

section WeaklyQuasiTransitive
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph `D` is *weakly quasi-transitive* if for every vertex `v`, any two asynchronous
neighbors `u` and `w` of `v` are adjacent in `D.toSimpleGraphInclusive`. -/
@[expose] def IsWeaklyQuasiTransitive (D : Digraph V) : Prop :=
  ∀ ⦃v u w : V⦄, D.AreAsyncNeighbors v u w → D.toSimpleGraphInclusive.Adj u w

/-- Definitional unfolding of `Digraph.IsWeaklyQuasiTransitive`. -/
lemma isWeaklyQuasiTransitive_def (D : Digraph V) :
    D.IsWeaklyQuasiTransitive =
      ∀ ⦃v u w : V⦄, D.AreAsyncNeighbors v u w → D.toSimpleGraphInclusive.Adj u w := rfl

/-- Characterization of `Digraph.IsWeaklyQuasiTransitive`. -/
@[grind =] theorem isWeaklyQuasiTransitive_iff {D : Digraph V} :
    D.IsWeaklyQuasiTransitive ↔
      ∀ ⦃v u w : V⦄, D.AreAsyncNeighbors v u w → D.toSimpleGraphInclusive.Adj u w := .rfl

/-- Adjacency form of `Digraph.IsWeaklyQuasiTransitive`. -/
theorem isWeaklyQuasiTransitive_iff_adj {D : Digraph V} :
    D.IsWeaklyQuasiTransitive ↔
      ∀ ⦃v u w : V⦄, D.AreAsyncNeighbors v u w → D.Adj u w ∨ D.Adj w u :=
  ⟨fun h _ _ _ ha ↦ ((toSimpleGraphInclusive_adj D _ _).mp (h ha)).2,
   fun h _ _ _ ha ↦ (toSimpleGraphInclusive_adj D _ _).mpr ⟨ha.ne.1, h ha⟩⟩

/-- Decidability of `Digraph.IsWeaklyQuasiTransitive` on finite digraphs. -/
instance instDecidableIsWeaklyQuasiTransitive [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable (D.IsWeaklyQuasiTransitive) :=
  decidable_of_iff' _ isWeaklyQuasiTransitive_iff_adj

/-- The empty digraph is weakly quasi-transitive. -/
@[simp] theorem isWeaklyQuasiTransitive_bot : (⊥ : Digraph V).IsWeaklyQuasiTransitive :=
  fun _ _ _ h ↦ False.elim (by simp [areAsyncNeighbors_iff] at h)

/-- The complete digraph is weakly quasi-transitive. -/
@[simp] theorem isWeaklyQuasiTransitive_top : (⊤ : Digraph V).IsWeaklyQuasiTransitive :=
  fun _ _ _ h ↦ (toSimpleGraphInclusive_adj _ _ _).mpr ⟨h.ne.1, .inl trivial⟩

/-- Every digraph on a subsingleton type is weakly quasi-transitive. -/
theorem isWeaklyQuasiTransitive_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.IsWeaklyQuasiTransitive :=
  fun _ _ _ h ↦ (h.ne.2.1 (Subsingleton.elim _ _)).elim

/-- Arc reversal preserves `IsWeaklyQuasiTransitive`. -/
theorem IsWeaklyQuasiTransitive.reverse (hD : D.IsWeaklyQuasiTransitive) :
    D.reverse.IsWeaklyQuasiTransitive := fun _ _ _ h ↦ by
  simpa [toSimpleGraphInclusive_reverse] using hD (areAsyncNeighbors_reverse_iff.mp h)

/-- Arc reversal preserves and reflects `IsWeaklyQuasiTransitive`. -/
@[simp] theorem isWeaklyQuasiTransitive_reverse_iff :
    D.reverse.IsWeaklyQuasiTransitive ↔ D.IsWeaklyQuasiTransitive :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsWeaklyQuasiTransitive.reverse⟩

/-- Digraph embeddings inherit `IsWeaklyQuasiTransitive` downward. -/
theorem Embedding.isWeaklyQuasiTransitive (f : D.Embedding E)
    (hE : E.IsWeaklyQuasiTransitive) : D.IsWeaklyQuasiTransitive := by
  rw [isWeaklyQuasiTransitive_iff_adj]
  intro v u w h
  have hf : E.AreAsyncNeighbors (f v) (f u) (f w) := by
    rw [areAsyncNeighbors_iff_adj] at h ⊢
    refine ⟨f.injective.ne h.1, f.injective.ne h.2.1, ?_, ?_, ?_⟩
    · simpa only [f.map_rel_iff] using h.2.2.1
    · simpa only [f.map_rel_iff] using h.2.2.2.1
    · simpa only [f.map_rel_iff] using h.2.2.2.2
  have hadj := (isWeaklyQuasiTransitive_iff_adj.mp hE) hf
  simpa only [f.map_rel_iff] using hadj

/-- Induced subdigraphs of weakly quasi-transitive digraphs are weakly quasi-transitive. -/
theorem IsWeaklyQuasiTransitive.induce (hD : D.IsWeaklyQuasiTransitive) (S : Set V) :
    (D.induce S).IsWeaklyQuasiTransitive :=
  (D.induceEmbedding S).isWeaklyQuasiTransitive hD

/-- Digraph isomorphisms preserve and reflect `IsWeaklyQuasiTransitive`. -/
theorem Iso.isWeaklyQuasiTransitive_iff (φ : D.Iso E) :
    D.IsWeaklyQuasiTransitive ↔ E.IsWeaklyQuasiTransitive :=
  ⟨Embedding.isWeaklyQuasiTransitive φ.symm.toRelEmbedding,
   Embedding.isWeaklyQuasiTransitive φ.toRelEmbedding⟩

/-- Loopless truncation preserves and reflects `IsWeaklyQuasiTransitive`. -/
@[simp] theorem isWeaklyQuasiTransitive_loopless_iff (D : Digraph V) :
    D.loopless.IsWeaklyQuasiTransitive ↔ D.IsWeaklyQuasiTransitive := by
  have hsg : D.loopless.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
    ext u v; simp [toSimpleGraphInclusive_adj]
  have hsync : ∀ v u w : V, v ≠ u → v ≠ w →
      (D.loopless.AreSyncNeighbors v u w ↔ D.AreSyncNeighbors v u w) := fun v u w hvu hvw ↦ by
    simp [areSyncNeighbors_iff_adj, loopless_adj, hvu, hvu.symm, hvw, hvw.symm]
  refine ⟨fun h v u w ha ↦ ?_, fun h v u w ha ↦ ?_⟩
  · have ha' : D.loopless.AreAsyncNeighbors v u w := by
      rw [areAsyncNeighbors_iff, hsg, hsync v u w ha.ne.2.1 ha.ne.2.2]
      exact ha
    simpa only [hsg] using h ha'
  · have ha' : D.AreAsyncNeighbors v u w := by
      have hvu := ha.ne.2.1
      have hvw := ha.ne.2.2
      rw [areAsyncNeighbors_iff, hsg] at ha
      exact ⟨ha.1, ha.2.1, fun hs ↦ ha.2.2 ((hsync v u w hvu hvw).mpr hs)⟩
    simpa only [hsg] using h ha'

/-- Loopless truncation preserves `IsWeaklyQuasiTransitive`. -/
theorem IsWeaklyQuasiTransitive.loopless (hD : D.IsWeaklyQuasiTransitive) :
    D.loopless.IsWeaklyQuasiTransitive :=
  (isWeaklyQuasiTransitive_loopless_iff D).mpr hD

/-- Generalized substitution unconditionally preserves `IsWeaklyQuasiTransitive`. -/
theorem subst_isWeaklyQuasiTransitive {I : Type*} {W : I → Type*} {D : Digraph I}
    {H : ∀ i : I, Digraph (W i)} (hD : D.IsWeaklyQuasiTransitive)
    (hH : ∀ i, (H i).IsWeaklyQuasiTransitive) :
    (D.subst H).IsWeaklyQuasiTransitive := by
  rintro ⟨j, y⟩ ⟨i, x⟩ ⟨k, z⟩ ha
  by_cases hij : i = j <;> by_cases hkj : k = j
  · subst i; subst k
    have ha' : (H j).AreAsyncNeighbors y x z := by
      rw [areAsyncNeighbors_iff_adj] at ha ⊢
      rw [subst_adj_same, subst_adj_same, subst_adj_same, subst_adj_same] at ha
      exact ⟨fun h ↦ ha.1 (congrArg (Sigma.mk j) h),
        fun h ↦ ha.2.1 (congrArg (Sigma.mk j) h), ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
    have hadj := hH j ha'
    rw [toSimpleGraphInclusive_adj] at hadj ⊢
    rw [subst_adj_same, subst_adj_same]
    exact ⟨fun h ↦ hadj.1 (eq_of_heq (Sigma.ext_iff.mp h).2), hadj.2⟩
  · subst i
    have hadj := ((toSimpleGraphInclusive_adj _ _ _).mp ha.2.1).2
    rw [subst_adj_of_ne D H (Ne.symm hkj), subst_adj_of_ne D H hkj] at hadj
    rw [toSimpleGraphInclusive_adj, subst_adj_of_ne D H (Ne.symm hkj),
      subst_adj_of_ne D H hkj]
    exact ⟨fun h ↦ hkj (congrArg Sigma.fst h).symm, hadj⟩
  · subst k
    have hadj := ((toSimpleGraphInclusive_adj _ _ _).mp ha.1).2
    rw [subst_adj_of_ne D H (Ne.symm hij), subst_adj_of_ne D H hij] at hadj
    rw [toSimpleGraphInclusive_adj, subst_adj_of_ne D H hij,
      subst_adj_of_ne D H (Ne.symm hij)]
    exact ⟨fun h ↦ hij (congrArg Sigma.fst h), hadj.symm⟩
  · by_cases hik : i = k
    · subst k
      exfalso
      apply ha.2.2
      rw [areSyncNeighbors_iff_adj]
      have hadj := ((toSimpleGraphInclusive_adj _ _ _).mp ha.1).2
      rw [subst_adj_of_ne D H (Ne.symm hij), subst_adj_of_ne D H hij] at hadj
      rw [subst_adj_of_ne D H (p := ⟨i, x⟩) (q := ⟨j, y⟩) hij,
        subst_adj_of_ne D H (p := ⟨i, z⟩) (q := ⟨j, y⟩) hij,
        subst_adj_of_ne D H (p := ⟨j, y⟩) (q := ⟨i, x⟩) (Ne.symm hij),
        subst_adj_of_ne D H (p := ⟨j, y⟩) (q := ⟨i, z⟩) (Ne.symm hij)]
      exact ⟨hadj.symm, Iff.rfl, Iff.rfl⟩
    · have haD : D.AreAsyncNeighbors j i k := by
        rw [areAsyncNeighbors_iff_adj] at ha ⊢
        rw [subst_adj_of_ne D H hij, subst_adj_of_ne D H (Ne.symm hij),
          subst_adj_of_ne D H hkj, subst_adj_of_ne D H (Ne.symm hkj)] at ha
        exact ⟨Ne.symm hij, Ne.symm hkj, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
      have hadj := ((toSimpleGraphInclusive_adj D i k).mp (hD haD)).2
      rw [toSimpleGraphInclusive_adj, subst_adj_of_ne D H hik,
        subst_adj_of_ne D H (Ne.symm hik)]
      exact ⟨fun h ↦ hik (congrArg Sigma.fst h), hadj⟩

/-- Exact characterization of `IsWeaklyQuasiTransitive` for generalized substitution `D.subst H`
with nonempty fibers. -/
theorem isWeaklyQuasiTransitive_subst_iff {I : Type*} {W : I → Type*} [∀ i, Nonempty (W i)]
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)} :
    (D.subst H).IsWeaklyQuasiTransitive ↔
      D.IsWeaklyQuasiTransitive ∧ ∀ i, (H i).IsWeaklyQuasiTransitive := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ (D.fiberEmbedding H i).isWeaklyQuasiTransitive h⟩,
    fun ⟨hD, hH⟩ ↦ subst_isWeaklyQuasiTransitive hD hH⟩
  rw [isWeaklyQuasiTransitive_iff_adj]
  intro j i k ha
  have hjne := ha.ne
  let f : ∀ m : I, W m := fun m ↦ Classical.arbitrary (W m)
  have ha' : (D.subst H).AreAsyncNeighbors ⟨j, f j⟩ ⟨i, f i⟩ ⟨k, f k⟩ := by
    rw [areAsyncNeighbors_iff_adj] at ha ⊢
    rw [subst_adj_of_ne D H hjne.2.1.symm, subst_adj_of_ne D H hjne.2.1,
      subst_adj_of_ne D H hjne.2.2.symm, subst_adj_of_ne D H hjne.2.2]
    exact ⟨fun heq ↦ hjne.2.1 (congrArg Sigma.fst heq),
      fun heq ↦ hjne.2.2 (congrArg Sigma.fst heq), ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩
  have hadj := (isWeaklyQuasiTransitive_iff_adj.mp h) ha'
  rw [subst_adj_of_ne D H hjne.1, subst_adj_of_ne D H hjne.1.symm] at hadj
  exact hadj

end WeaklyQuasiTransitive

/-! ### 3. Extended Semicomplete Digraphs -/

section ExtendedSemicomplete
universe u
variable {V : Type u} {D : Digraph V}

/-- A digraph `D` on `V : Type u` is *extended semicomplete* if it is isomorphic to a generalized
substitution `S.subst (fun _ ↦ ⊥)` of independent sets into a semicomplete digraph `S`. -/
@[expose] def IsExtendedSemicomplete (D : Digraph V) : Prop :=
  ∃ (I : Type u) (W : I → Type u) (S : Digraph I),
    S.IsSemicomplete ∧ Nonempty (D.Iso (S.subst fun i ↦ (⊥ : Digraph (W i))))

/-- Definitional unfolding of `Digraph.IsExtendedSemicomplete`. -/
lemma isExtendedSemicomplete_def (D : Digraph V) : D.IsExtendedSemicomplete =
    ∃ (I : Type u) (W : I → Type u) (S : Digraph I),
      S.IsSemicomplete ∧ Nonempty (D.Iso (S.subst fun i ↦ (⊥ : Digraph (W i)))) := rfl

private lemma subst_bot_adj {I : Type*} {W : I → Type*} (S : Digraph I)
    (p q : Σ i : I, W i) :
    (S.subst fun i ↦ (⊥ : Digraph (W i))).Adj p q ↔ p.1 ≠ q.1 ∧ S.Adj p.1 q.1 := by
  simp [subst_adj]

/-- Universe-polymorphic constructor for `Digraph.IsExtendedSemicomplete` from any isomorphism
with a substitution of independent sets into a semicomplete digraph. -/
theorem isExtendedSemicomplete_of_iso_subst {I : Type*} {W : I → Type*} {S : Digraph I}
    (hS : S.IsSemicomplete) (φ : D.Iso (S.subst fun i ↦ (⊥ : Digraph (W i)))) :
    D.IsExtendedSemicomplete := by
  let s : Setoid V :=
    { r := fun a b ↦ (φ a).1 = (φ b).1
      iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩ }
  let I' : Type u := Quotient s
  let W' : I' → Type u := fun q ↦ {v : V // Quotient.mk s v = q}
  let S' : Digraph I' :=
    ⟨Quotient.lift₂ (fun a b ↦ S.Adj (φ a).1 (φ b).1) fun a₁ b₁ a₂ b₂ ha hb ↦ by
      change (φ a₁).1 = (φ a₂).1 at ha
      change (φ b₁).1 = (φ b₂).1 at hb
      simp only [ha, hb]⟩
  have hS' : S'.IsSemicomplete := by
    refine ⟨Quotient.ind fun a hadj ↦ hS.isLoopless (φ a).1 hadj, Quotient.ind₂ fun a b hne ↦ ?_⟩
    have hne' : (φ a).1 ≠ (φ b).1 := fun h ↦ hne (Quotient.sound h)
    exact hS.adj_or_adj hne'
  let φ' : D.Iso (S'.subst fun i ↦ (⊥ : Digraph (W' i))) :=
    { toFun := fun v ↦ ⟨Quotient.mk s v, ⟨v, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨q, ⟨v, hv⟩⟩ ↦ by subst hv; rfl
      map_rel_iff' := fun {a b} ↦ by
        change (S'.subst fun i ↦ (⊥ : Digraph (W' i))).Adj
          ⟨Quotient.mk s a, ⟨a, rfl⟩⟩ ⟨Quotient.mk s b, ⟨b, rfl⟩⟩ ↔ D.Adj a b
        rw [subst_bot_adj]
        constructor
        · rintro ⟨hne, hadj⟩
          have hne' : (φ a).1 ≠ (φ b).1 := fun h ↦ hne (Quotient.sound h)
          exact φ.map_rel_iff.mp ((subst_bot_adj S _ _).mpr ⟨hne', hadj⟩)
        · intro hab
          obtain ⟨hne', hadj⟩ := (subst_bot_adj S _ _).mp (φ.map_rel_iff.mpr hab)
          exact ⟨fun h ↦ hne' (Quotient.exact h), hadj⟩ }
  exact ⟨I', W', S', hS', ⟨φ'⟩⟩

/-- Every extended semicomplete digraph is loopless. -/
theorem IsExtendedSemicomplete.isLoopless (hD : D.IsExtendedSemicomplete) : D.IsLoopless := by
  obtain ⟨I, W, S, _, ⟨φ⟩⟩ := hD
  exact φ.isLoopless_iff.mpr
    ((subst_isLoopless S fun i ↦ (⊥ : Digraph (W i))).mpr fun _ _ h ↦ h.elim)

/-- Every semicomplete digraph is extended semicomplete (via singleton fibers). -/
theorem IsSemicomplete.isExtendedSemicomplete (hS : D.IsSemicomplete) :
    D.IsExtendedSemicomplete := by
  refine ⟨V, fun _ ↦ PUnit.{u + 1}, D, hS, ⟨?_⟩⟩
  refine
    { toFun := fun v ↦ ⟨v, PUnit.unit⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, PUnit.unit⟩ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ?_ }
  change (D.subst fun _ ↦ (⊥ : Digraph PUnit.{u + 1})).Adj ⟨a, PUnit.unit⟩ ⟨b, PUnit.unit⟩ ↔
    D.Adj a b
  rw [subst_bot_adj]
  exact ⟨fun ⟨_, hab⟩ ↦ hab, fun hab ↦ ⟨hS.isLoopless.ne_of_adj hab, hab⟩⟩

/-- Intrinsic characterization of `Digraph.IsExtendedSemicomplete`: `D` is loopless and any two
non-adjacent vertices in `D.toSimpleGraphInclusive` have identical incoming and outgoing
neighborhoods. -/
theorem isExtendedSemicomplete_iff_isLoopless_and_nonAdj {D : Digraph V} :
    D.IsExtendedSemicomplete ↔
      D.IsLoopless ∧ ∀ ⦃u v w : V⦄, ¬ D.toSimpleGraphInclusive.Adj u v →
        (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v) := by
  constructor
  · rintro ⟨I, W, S, hS, ⟨φ⟩⟩
    refine ⟨φ.isLoopless_iff.mpr
      ((subst_isLoopless S fun i ↦ (⊥ : Digraph (W i))).mpr fun _ _ h ↦ h.elim),
      fun u v w hnadj ↦ ?_⟩
    have hfst : (φ u).1 = (φ v).1 := by
      by_contra hne
      apply hnadj
      rw [toSimpleGraphInclusive_adj]
      refine ⟨fun heq ↦ hne (congrArg (fun x ↦ (φ x).1) heq), ?_⟩
      rcases hS.adj_or_adj hne with h | h
      · exact .inl (φ.map_rel_iff.mp ((subst_bot_adj S _ _).mpr ⟨hne, h⟩))
      · exact .inr (φ.map_rel_iff.mp ((subst_bot_adj S _ _).mpr ⟨Ne.symm hne, h⟩))
    have hbot : ∀ a b : V, D.Adj a b ↔ (φ a).1 ≠ (φ b).1 ∧ S.Adj (φ a).1 (φ b).1 := fun a b ↦
      (φ.map_rel_iff).symm.trans (subst_bot_adj S _ _)
    simp only [hbot, hfst, and_self]
  · rintro ⟨hL, hnon⟩
    let s : Setoid V :=
      { r := fun u v ↦ ¬ D.toSimpleGraphInclusive.Adj u v
        iseqv :=
          { refl := fun u ↦ D.toSimpleGraphInclusive.loopless.irrefl u
            symm := fun h hadj ↦ h hadj.symm
            trans := fun {u v w} huv hvw huw ↦ by
              have huw' : D.Adj v w ∨ D.Adj w v := by
                rcases ((toSimpleGraphInclusive_adj D u w).mp huw).2 with h | h
                · exact .inl ((hnon huv).1.mp h)
                · exact .inr ((hnon huv).2.mp h)
              have hvw_ne : v ≠ w := by
                rintro rfl
                rcases huw' with h | h <;> exact hL.ne_of_adj h rfl
              exact hvw ((toSimpleGraphInclusive_adj D v w).mpr ⟨hvw_ne, huw'⟩) } }
    let I : Type u := Quotient s
    let W : I → Type u := fun q ↦ {v : V // Quotient.mk s v = q}
    let S : Digraph I :=
      ⟨Quotient.lift₂ D.Adj fun a₁ b₁ a₂ b₂ ha hb ↦
        propext ((hnon ha).1.trans (hnon hb).2)⟩
    have hS : S.IsSemicomplete := by
      refine ⟨Quotient.ind fun u huu ↦ hL u huu, Quotient.ind₂ fun u v hne ↦ ?_⟩
      have hadj : D.toSimpleGraphInclusive.Adj u v := by
        by_contra hn; exact hne (Quotient.sound hn)
      exact ((toSimpleGraphInclusive_adj D u v).mp hadj).2
    let φ : D.Iso (S.subst fun i ↦ (⊥ : Digraph (W i))) :=
      { toFun := fun v ↦ ⟨Quotient.mk s v, ⟨v, rfl⟩⟩
        invFun := fun p ↦ p.2.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨q, ⟨v, hv⟩⟩ ↦ by subst hv; rfl
        map_rel_iff' := fun {a b} ↦ by
          rw [subst_bot_adj]
          constructor
          · rintro ⟨_, hab⟩; exact hab
          · intro hab
            refine ⟨fun heq ↦ ?_, hab⟩
            have hn : ¬ D.toSimpleGraphInclusive.Adj a b := Quotient.exact heq
            exact hn ((toSimpleGraphInclusive_adj D a b).mpr ⟨hL.ne_of_adj hab, .inl hab⟩) }
    exact ⟨I, W, S, hS, ⟨φ⟩⟩

/-- Adjacency-clause characterization of `Digraph.IsExtendedSemicomplete`. -/
theorem isExtendedSemicomplete_iff_isLoopless_and_forall_adj {D : Digraph V} :
    D.IsExtendedSemicomplete ↔
      D.IsLoopless ∧ ∀ ⦃u v w : V⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
        (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v) := by
  rw [isExtendedSemicomplete_iff_isLoopless_and_nonAdj]
  refine and_congr_right fun _ ↦ ⟨fun h u v w hne h1 h2 ↦ ?_, fun h u v w hn ↦ ?_⟩
  · exact h fun hadj ↦ ((toSimpleGraphInclusive_adj D u v).mp hadj).2.elim h1 h2
  · by_cases hne : u = v
    · subst hne; simp
    · rw [toSimpleGraphInclusive_adj] at hn
      push Not at hn
      exact h hne (hn hne).1 (hn hne).2

/-- Decidability of `Digraph.IsExtendedSemicomplete` on finite digraphs. -/
instance instDecidableIsExtendedSemicomplete [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable D.IsExtendedSemicomplete :=
  decidable_of_iff' _ isExtendedSemicomplete_iff_isLoopless_and_forall_adj

/-- Arc reversal preserves and reflects `IsExtendedSemicomplete`. -/
@[simp] theorem isExtendedSemicomplete_reverse_iff :
    D.reverse.IsExtendedSemicomplete ↔ D.IsExtendedSemicomplete := by
  simp only [isExtendedSemicomplete_iff_isLoopless_and_nonAdj, isLoopless_reverse_iff,
    toSimpleGraphInclusive_reverse, reverse_adj, and_comm]

/-- Arc reversal preserves `IsExtendedSemicomplete`. -/
theorem IsExtendedSemicomplete.reverse (hD : D.IsExtendedSemicomplete) :
    D.reverse.IsExtendedSemicomplete :=
  isExtendedSemicomplete_reverse_iff.mpr hD

/-- Induced subdigraphs of extended semicomplete digraphs are extended semicomplete. -/
theorem IsExtendedSemicomplete.induce (hD : D.IsExtendedSemicomplete) (S : Set V) :
    (D.induce S).IsExtendedSemicomplete := by
  rw [isExtendedSemicomplete_iff_isLoopless_and_nonAdj] at hD ⊢
  refine ⟨hD.1.induce S, fun u v w hn ↦ ?_⟩
  rw [toSimpleGraphInclusive_induce, SimpleGraph.induce_adj] at hn
  simpa only [induce_adj] using hD.2 hn

/-- Digraph isomorphisms preserve and reflect `IsExtendedSemicomplete`. -/
theorem Iso.isExtendedSemicomplete_iff {V₂ : Type*} {E : Digraph V₂} (φ : D.Iso E) :
    D.IsExtendedSemicomplete ↔ E.IsExtendedSemicomplete := by
  rw [isExtendedSemicomplete_iff_isLoopless_and_nonAdj,
    isExtendedSemicomplete_iff_isLoopless_and_nonAdj, φ.isLoopless_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y z hn ↦ ?_, fun h u v w hn ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    have hn' : ¬ D.toSimpleGraphInclusive.Adj u v := fun hadj ↦
      hn ((φ.toSimpleGraphInclusive).map_rel_iff.mpr hadj)
    simpa only [φ.map_rel_iff] using h hn'
  · have hn' : ¬ E.toSimpleGraphInclusive.Adj (φ u) (φ v) := fun hadj ↦
      hn ((φ.toSimpleGraphInclusive).map_rel_iff.mp hadj)
    simpa only [φ.map_rel_iff] using
      (h hn' (w := φ w) : (E.Adj (φ u) (φ w) ↔ E.Adj (φ v) (φ w)) ∧
        (E.Adj (φ w) (φ u) ↔ E.Adj (φ w) (φ v)))

end ExtendedSemicomplete

/-! ### 4. Containment Hierarchy and Witnesses -/

section Hierarchy
variable {V : Type*} {D : Digraph V}

/-- Every quasi-transitive digraph is weakly quasi-transitive. -/
theorem IsQuasiTransitive.isWeaklyQuasiTransitive (hD : D.IsQuasiTransitive) :
    D.IsWeaklyQuasiTransitive := fun _ _ _ ha ↦ by
  rcases ha.mem_cases with ⟨huv, hvw⟩ | ⟨hwv, hvu⟩
  · exact hD.toSimpleGraphInclusive_adj_of_two_step huv hvw ha.ne.1
  · exact (hD.toSimpleGraphInclusive_adj_of_two_step hwv hvu ha.ne.1.symm).symm

/-- Every transitive oriented graph is weakly quasi-transitive. -/
theorem IsTransitiveOriented.isWeaklyQuasiTransitive (hD : D.IsTransitiveOriented) :
    D.IsWeaklyQuasiTransitive :=
  hD.isQuasiTransitive.isWeaklyQuasiTransitive

/-- Every semicomplete digraph is weakly quasi-transitive. -/
theorem IsSemicomplete.isWeaklyQuasiTransitive (hD : D.IsSemicomplete) :
    D.IsWeaklyQuasiTransitive :=
  hD.isQuasiTransitive.isWeaklyQuasiTransitive

/-- Every symmetric digraph has no asynchronous neighbors and is therefore weakly
quasi-transitive. -/
theorem IsSymmetric.isWeaklyQuasiTransitive (hsymm : D.IsSymmetric) :
    D.IsWeaklyQuasiTransitive := fun v u w ha ↦ by
  exfalso
  apply ha.2.2
  rw [areSyncNeighbors_iff_adj]
  have hu := ((toSimpleGraphInclusive_adj D v u).mp ha.1).2
  have hw := ((toSimpleGraphInclusive_adj D v w).mp ha.2.1).2
  have h1 : D.Adj u v ↔ D.Adj w v :=
    ⟨fun _ ↦ hw.elim (@hsymm v w) id, fun _ ↦ hu.elim (@hsymm v u) id⟩
  have h2 : D.Adj v u ↔ D.Adj v w :=
    ⟨fun _ ↦ hw.elim id (@hsymm w v), fun _ ↦ hu.elim id (@hsymm u v)⟩
  exact ⟨hu.symm, h1, h2⟩

/-- Every extended semicomplete digraph is weakly quasi-transitive. -/
theorem IsExtendedSemicomplete.isWeaklyQuasiTransitive (hD : D.IsExtendedSemicomplete) :
    D.IsWeaklyQuasiTransitive := by
  obtain ⟨I, W, S, hS, ⟨φ⟩⟩ := hD
  exact (φ.isWeaklyQuasiTransitive_iff).mpr
    (subst_isWeaklyQuasiTransitive hS.isWeaklyQuasiTransitive fun _ ↦ isWeaklyQuasiTransitive_bot)

/-- Concrete `Fin 5` digraph `0 ↔ 1 ↔ 2 ↔ 3` with `0, 1, 2, 3 → 4` separating weakly
quasi-transitive digraphs from symmetric, quasi-transitive, extended semicomplete, and locally
semicomplete digraphs. -/
@[expose] def wqtStrictFinFive : Digraph (Fin 5) :=
  ofArcSet {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (0, 4), (1, 4), (2, 4), (3, 4)}

lemma wqtStrictFinFive_def :
    wqtStrictFinFive =
      ofArcSet {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
        (0, 4), (1, 4), (2, 4), (3, 4)} := rfl

@[simp, grind =] theorem wqtStrictFinFive_adj (u v : Fin 5) :
    wqtStrictFinFive.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u ≠ 4 ∧ v = 4) := by
  simp only [wqtStrictFinFive_def, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  fin_cases u <;> fin_cases v <;> decide

instance instDecidableRelWqtStrictFinFiveAdj : DecidableRel wqtStrictFinFive.Adj :=
  fun u v ↦ decidable_of_iff' _ (wqtStrictFinFive_adj u v)

/-- Finite separation witnesses for the weakly quasi-transitive hierarchy:
- `wqtStrictFinFive` is loopless and weakly quasi-transitive, yet neither quasi-transitive, nor
  symmetric, nor extended semicomplete, nor locally semicomplete;
- `(SimpleGraph.cycleGraph 5).toDigraph` is loopless, symmetric, and weakly quasi-transitive, yet
  neither quasi-transitive, nor extended semicomplete;
- `directedCycle 4` is locally semicomplete yet not weakly quasi-transitive. -/
theorem exists_wqt_hierarchy_witnesses :
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsQuasiTransitive ∧ ¬ wqtStrictFinFive.IsSymmetric ∧
      ¬ wqtStrictFinFive.IsExtendedSemicomplete ∧ ¬ wqtStrictFinFive.IsLocallySemicomplete) ∧
    ((SimpleGraph.cycleGraph 5).toDigraph.IsSymmetric ∧
      (SimpleGraph.cycleGraph 5).toDigraph.IsWeaklyQuasiTransitive ∧
      ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsQuasiTransitive ∧
      ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsExtendedSemicomplete) ∧
    ((directedCycle 4).IsLocallySemicomplete ∧ ¬ (directedCycle 4).IsWeaklyQuasiTransitive) := by
  have hc5_nqt : ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsQuasiTransitive := by
    rw [isQuasiTransitive_iff]
    simp only [SimpleGraph.toDigraph_adj]
    decide
  have hc5_nes : ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsExtendedSemicomplete := by
    rw [isExtendedSemicomplete_iff_isLoopless_and_forall_adj]
    simp only [isLoopless_iff, SimpleGraph.toDigraph_adj]
    decide
  have hdc4_nwqt : ¬ (directedCycle 4).IsWeaklyQuasiTransitive := by
    intro h
    have ha : (directedCycle 4).AreAsyncNeighbors 1 0 2 := by
      rw [areAsyncNeighbors_iff_adj, directedCycle_adj, directedCycle_adj, directedCycle_adj,
        directedCycle_adj]
      decide
    have hadj := (isWeaklyQuasiTransitive_iff_adj.mp h) ha
    rw [directedCycle_adj, directedCycle_adj] at hadj
    exact absurd hadj (by decide)
  refine ⟨⟨by decide, by decide, by decide, ?_, by decide, ?_⟩,
    ⟨(SimpleGraph.cycleGraph 5).isSymmetric_toDigraph,
     (SimpleGraph.cycleGraph 5).isSymmetric_toDigraph.isWeaklyQuasiTransitive,
     hc5_nqt, hc5_nes⟩,
    ⟨(isLocallySemicomplete_iff.mpr ⟨isLoopless_directedCycle (by decide),
        fun _ _ _ hne hu hw ↦ by
          rw [directedCycle_adj] at hu hw; exact (hne (Fin.ext (by omega))).elim,
        fun _ _ _ hne hu hw ↦ by
          rw [directedCycle_adj] at hu hw; exact (hne (Fin.ext (by omega))).elim⟩),
      hdc4_nwqt⟩⟩
  · rw [isSymmetric_iff]; decide
  · intro hlsc
    have := hlsc.adj_of_mem_inNeighbor (v := 4) (u := 0) (w := 2) (by decide)
      (by simp [wqtStrictFinFive_adj]) (by simp [wqtStrictFinFive_adj])
    exact absurd this (by decide)

end Hierarchy

end Digraph
