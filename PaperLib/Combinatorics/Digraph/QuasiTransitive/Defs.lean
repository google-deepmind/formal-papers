module

public import PaperLib.Combinatorics.Digraph.Chordal
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Substitution

/-!
# Quasi-Transitive Digraphs and Transitive Oriented Graphs

This module introduces quasi-transitive digraphs (`Digraph.IsQuasiTransitive`) and transitive
oriented graphs (`Digraph.IsTransitiveOriented`) on arbitrary (possibly looped, empty, or infinite)
vertex types, developing their basic characterizations, closure laws, and generalized substitution
behavior:

1. **Quasi-transitive digraphs (`Digraph.IsQuasiTransitive`)**:
   characterization via `D.toSimpleGraphInclusive`, decidability, closure under converse, induced
   subdigraphs, embeddings, isomorphisms, and loopless truncation, containment of semicomplete
   digraphs, characterization of symmetric quasi-transitive digraphs, and generalized digraph
   substitution `D.subst H` (with semicomplete or single-vertex fibers at symmetric non-loop
   vertices of `D`).
2. **Transitive oriented graphs (`Digraph.IsTransitiveOriented`)**:
   oriented digraphs with transitive adjacency relation, decidability, equivalence with oriented
   digraphs whose vertices are all di-simplicial, directed acyclicity, chordality,
   quasi-transitivity, linear-order tournaments, converse/embedding/induced/isomorphism invariance,
   and unconditional closure under generalized substitution.

## Main declarations

- `Digraph.IsQuasiTransitive`, `Digraph.isQuasiTransitive_iff`,
  `Digraph.isQuasiTransitive_iff_toSimpleGraphInclusive`,
  `Digraph.IsQuasiTransitive.toSimpleGraphInclusive_adj_of_two_step`,
  `Digraph.IsQuasiTransitive.reverse`, `Digraph.IsQuasiTransitive.induce`,
  `Digraph.Iso.isQuasiTransitive_iff`, `Digraph.IsQuasiTransitive.loopless`,
  `Digraph.IsSemicomplete.isQuasiTransitive`, `Digraph.IsSymmetric.isQuasiTransitive_iff`,
  `Digraph.subst_isQuasiTransitive`, `Digraph.subst_isQuasiTransitive_of_subsingleton`,
  `Digraph.isQuasiTransitive_subst_iff`
- `Digraph.IsTransitiveOriented`, `Digraph.isTransitiveOriented_iff`,
  `Digraph.isTransitiveOriented_iff_isOriented_and_forall_isDiSimplicial`,
  `Digraph.IsTransitiveOriented.isAcyclic`, `Digraph.IsTransitiveOriented.isQuasiTransitive`,
  `Digraph.IsTransitiveOriented.isChordal`, `Digraph.isTransitiveOriented_ofLinearOrder`,
  `Digraph.subst_isTransitiveOriented`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation
open scoped Digraph

namespace Digraph

/-! ### 1. Quasi-Transitive Digraphs -/

section QuasiTransitive
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph `D` is *quasi-transitive* if whenever `D.Adj u v`, `D.Adj v w`, and `u ≠ w`,
at least one of `D.Adj u w` or `D.Adj w u` holds. -/
@[expose] def IsQuasiTransitive (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w ∨ D.Adj w u

/-- Definitional unfolding of `Digraph.IsQuasiTransitive`. -/
lemma isQuasiTransitive_def (D : Digraph V) :
    D.IsQuasiTransitive =
      ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w ∨ D.Adj w u := rfl

/-- Characterization of `Digraph.IsQuasiTransitive` via endpoint adjacency on two-step walks. -/
@[grind =] theorem isQuasiTransitive_iff :
    D.IsQuasiTransitive ↔
      ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w ∨ D.Adj w u := .rfl

/-- Decidability of `Digraph.IsQuasiTransitive` on finite digraphs with decidable adjacency. -/
instance instDecidableIsQuasiTransitive [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable D.IsQuasiTransitive :=
  decidable_of_iff' _ isQuasiTransitive_iff

/-- Characterization of `Digraph.IsQuasiTransitive` via adjacency in `D.toSimpleGraphInclusive`. -/
theorem isQuasiTransitive_iff_toSimpleGraphInclusive :
    D.IsQuasiTransitive ↔
      ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.toSimpleGraphInclusive.Adj u w := by
  simp only [isQuasiTransitive_iff, toSimpleGraphInclusive_adj]
  exact ⟨fun h u v w huv hvw hne ↦ ⟨hne, h huv hvw hne⟩,
    fun h u v w huv hvw hne ↦ (h huv hvw hne).2⟩

/-- Two-step directed walks between distinct vertices in a quasi-transitive digraph induce edges in
`D.toSimpleGraphInclusive`. -/
theorem IsQuasiTransitive.toSimpleGraphInclusive_adj_of_two_step (hD : D.IsQuasiTransitive)
    {u v w : V} (huv : D.Adj u v) (hvw : D.Adj v w) (hne : u ≠ w) :
    D.toSimpleGraphInclusive.Adj u w :=
  isQuasiTransitive_iff_toSimpleGraphInclusive.mp hD huv hvw hne

@[simp] theorem isQuasiTransitive_bot : (⊥ : Digraph V).IsQuasiTransitive :=
  fun _ _ _ h ↦ h.elim

@[simp] theorem isQuasiTransitive_top : (⊤ : Digraph V).IsQuasiTransitive :=
  fun _ _ _ _ _ _ ↦ .inl trivial

/-- Every digraph on a subsingleton vertex type is quasi-transitive. -/
theorem isQuasiTransitive_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.IsQuasiTransitive :=
  fun u _ w _ _ hne ↦ (hne (Subsingleton.elim u w)).elim

/-- Arc reversal preserves quasi-transitivity. -/
theorem IsQuasiTransitive.reverse (hD : D.IsQuasiTransitive) : D.reverse.IsQuasiTransitive := by
  intro u v w huv hvw hne
  simp only [reverse_adj] at huv hvw ⊢
  exact hD hvw huv hne.symm

@[simp] theorem isQuasiTransitive_reverse_iff : D.reverse.IsQuasiTransitive ↔ D.IsQuasiTransitive :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsQuasiTransitive.reverse⟩

/-- Pulling back along a digraph embedding preserves quasi-transitivity. -/
theorem Embedding.isQuasiTransitive (f : D.Embedding E) (hE : E.IsQuasiTransitive) :
    D.IsQuasiTransitive := fun _ _ _ huv hvw hne ↦
  (hE (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr hvw) (f.injective.ne hne)).imp
    f.map_rel_iff.mp f.map_rel_iff.mp

/-- Quasi-transitivity is hereditary under taking induced subdigraphs. -/
theorem IsQuasiTransitive.induce (hD : D.IsQuasiTransitive) (S : Set V) :
    (D.induce S).IsQuasiTransitive :=
  (D.induceEmbedding S).isQuasiTransitive hD

/-- Digraph isomorphisms preserve and reflect quasi-transitivity. -/
theorem Iso.isQuasiTransitive_iff (φ : D.Iso E) : D.IsQuasiTransitive ↔ E.IsQuasiTransitive :=
  ⟨Embedding.isQuasiTransitive φ.symm.toRelEmbedding,
    Embedding.isQuasiTransitive φ.toRelEmbedding⟩

/-- Loopless truncation preserves quasi-transitivity. -/
theorem IsQuasiTransitive.loopless (hD : D.IsQuasiTransitive) : D.loopless.IsQuasiTransitive :=
  fun _ _ _ huv hvw hne ↦ (hD huv.1 hvw.1 hne).imp (fun h ↦ ⟨h, hne⟩) (fun h ↦ ⟨h, hne.symm⟩)

/-- Every semicomplete digraph is quasi-transitive. -/
theorem IsSemicomplete.isQuasiTransitive (hD : D.IsSemicomplete) : D.IsQuasiTransitive :=
  fun _ _ _ _ _ hne ↦ hD.adj_or_adj hne

/-- A symmetric digraph is quasi-transitive if and only if its inclusive underlying simple graph has
transitive adjacency on distinct vertices (each component is a clique). -/
theorem IsSymmetric.isQuasiTransitive_iff (hsymm : D.IsSymmetric) :
    D.IsQuasiTransitive ↔
      ∀ ⦃u v w : V⦄, D.toSimpleGraphInclusive.Adj u v → D.toSimpleGraphInclusive.Adj v w →
        u ≠ w → D.toSimpleGraphInclusive.Adj u w := by
  refine ⟨fun h u v w huv hvw hne ↦ ?_, fun h u v w huv hvw hne ↦ ?_⟩
  · exact h.toSimpleGraphInclusive_adj_of_two_step
      ((Digraph.toSimpleGraphInclusive_adj D u v).mp huv |>.2.elim id (@hsymm _ _))
      ((Digraph.toSimpleGraphInclusive_adj D v w).mp hvw |>.2.elim id (@hsymm _ _)) hne
  · by_cases huv_eq : u = v
    · exact .inl (huv_eq ▸ hvw)
    by_cases hvw_eq : v = w
    · exact .inl (hvw_eq ▸ huv)
    have hsg := h ((Digraph.toSimpleGraphInclusive_adj D u v).mpr ⟨huv_eq, .inl huv⟩)
      ((Digraph.toSimpleGraphInclusive_adj D v w).mpr ⟨hvw_eq, .inl hvw⟩) hne
    exact ((Digraph.toSimpleGraphInclusive_adj D u w).mp hsg).2

private theorem subst_isQuasiTransitive_aux {I : Type*} {W : I → Type*} {D : Digraph I}
    {H : ∀ i : I, Digraph (W i)} (hD : D.IsQuasiTransitive)
    (hH : ∀ i, (H i).IsQuasiTransitive)
    (hsymm : ∀ i j : I, i ≠ j → D.Adj i j → D.Adj j i →
      ∀ ⦃x z : W i⦄, x ≠ z → (H i).Adj x z ∨ (H i).Adj z x) :
    (D.subst H).IsQuasiTransitive := by
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hpq hqr hpr
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij; subst hjk
    have hxz : x ≠ z := fun heq ↦ hpr (congrArg (Sigma.mk i) heq)
    rw [subst_adj_same] at hpq hqr
    simpa only [subst_adj_same] using hH i hpq hqr hxz
  · subst hij
    rw [subst_adj_of_ne D H hjk] at hqr
    exact .inl ((subst_adj_of_ne D H hjk).mpr hqr)
  · subst hjk
    rw [subst_adj_of_ne D H hij] at hpq
    exact .inl ((subst_adj_of_ne D H hij).mpr hpq)
  · rw [subst_adj_of_ne D H hij] at hpq
    rw [subst_adj_of_ne D H hjk] at hqr
    by_cases hik : i = k
    · subst hik
      have hxz : x ≠ z := fun heq ↦ hpr (congrArg (Sigma.mk i) heq)
      rw [subst_adj_same, subst_adj_same]
      exact hsymm i j hij hpq hqr hxz
    · rw [subst_adj_of_ne D H hik, subst_adj_of_ne D H (Ne.symm hik)]
      exact hD hpq hqr hik

/-- Generalized digraph substitution `D.subst H` is quasi-transitive when `D` and every `H i`
are quasi-transitive and every vertex `i` incident with a symmetric non-loop arc of `D` receives a
semicomplete fiber `H i`. -/
theorem subst_isQuasiTransitive {I : Type*} {W : I → Type*} {D : Digraph I}
    {H : ∀ i : I, Digraph (W i)} (hD : D.IsQuasiTransitive)
    (hH : ∀ i, (H i).IsQuasiTransitive)
    (hsymm : ∀ i j : I, i ≠ j → D.Adj i j → D.Adj j i → (H i).IsSemicomplete) :
    (D.subst H).IsQuasiTransitive :=
  subst_isQuasiTransitive_aux hD hH fun i j hij h1 h2 _ _ ↦ (hsymm i j hij h1 h2).adj_or_adj

/-- Substitution corollary when symmetric non-loop vertices of `D` receive subsingleton fibers. -/
theorem subst_isQuasiTransitive_of_subsingleton {I : Type*} {W : I → Type*} {D : Digraph I}
    {H : ∀ i : I, Digraph (W i)} (hD : D.IsQuasiTransitive)
    (hH : ∀ i, (H i).IsQuasiTransitive)
    (hsymm : ∀ i j : I, i ≠ j → D.Adj i j → D.Adj j i → Subsingleton (W i)) :
    (D.subst H).IsQuasiTransitive :=
  subst_isQuasiTransitive_aux hD hH fun i j hij h1 h2 x z hxz ↦
    (hxz ((hsymm i j hij h1 h2).elim x z)).elim

/-- Exact characterization of quasi-transitivity for `D.subst H` when all fibers are nonempty and
loopless. -/
theorem isQuasiTransitive_subst_iff {I : Type*} {W : I → Type*} [∀ i, Nonempty (W i)]
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)} (hHL : ∀ i, (H i).IsLoopless) :
    (D.subst H).IsQuasiTransitive ↔
      D.IsQuasiTransitive ∧ (∀ i, (H i).IsQuasiTransitive) ∧
        (∀ i j : I, i ≠ j → D.Adj i j → D.Adj j i → (H i).IsSemicomplete) := by
  refine ⟨fun h ↦ ⟨fun i j k hij hjk hik ↦ ?_, fun i ↦ ?_,
      fun i j hij h1 h2 ↦ ⟨hHL i, fun x z hxz ↦ ?_⟩⟩,
      fun ⟨hD, hH, hsymm⟩ ↦ subst_isQuasiTransitive hD hH hsymm⟩
  · by_cases hij_eq : i = j
    · subst hij_eq; exact .inl hjk
    by_cases hjk_eq : j = k
    · subst hjk_eq; exact .inl hij
    obtain ⟨x⟩ := ‹∀ m, Nonempty (W m)› i
    obtain ⟨y⟩ := ‹∀ m, Nonempty (W m)› j
    obtain ⟨z⟩ := ‹∀ m, Nonempty (W m)› k
    have hne : (⟨i, x⟩ : Σ m, W m) ≠ ⟨k, z⟩ := fun heq ↦ hik (congrArg Sigma.fst heq)
    have hres := h ((subst_adj_of_ne D H hij_eq).mpr hij : (D.subst H).Adj ⟨i, x⟩ ⟨j, y⟩)
      ((subst_adj_of_ne D H hjk_eq).mpr hjk) hne
    rwa [subst_adj_of_ne D H hik, subst_adj_of_ne D H hik.symm] at hres
  · exact (D.fiberEmbedding H i).isQuasiTransitive h
  · obtain ⟨y⟩ := ‹∀ m, Nonempty (W m)› j
    have hne : (⟨i, x⟩ : Σ m, W m) ≠ ⟨i, z⟩ := fun heq ↦ hxz (by
      have h' := Sigma.ext_iff.mp heq
      exact eq_of_heq h'.2)
    have hres := h ((subst_adj_of_ne D H hij).mpr h1 : (D.subst H).Adj ⟨i, x⟩ ⟨j, y⟩)
      ((subst_adj_of_ne D H hij.symm).mpr h2) hne
    rwa [subst_adj_same, subst_adj_same] at hres

end QuasiTransitive

/-! ### 2. Transitive Oriented Graphs -/

section TransitiveOriented
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph `D` is a *transitive oriented graph* if it is oriented (`D.IsOriented`) and its
adjacency relation is transitive (`IsTrans V D.Adj`). -/
@[expose] def IsTransitiveOriented (D : Digraph V) : Prop := D.IsOriented ∧ IsTrans V D.Adj

/-- Definitional unfolding of `Digraph.IsTransitiveOriented`. -/
lemma isTransitiveOriented_def (D : Digraph V) :
    D.IsTransitiveOriented = (D.IsOriented ∧ IsTrans V D.Adj) := rfl

/-- Characterization of `Digraph.IsTransitiveOriented`. -/
@[grind =] theorem isTransitiveOriented_iff :
    D.IsTransitiveOriented ↔ D.IsOriented ∧ IsTrans V D.Adj := .rfl

/-- Explicit universally quantified adjacency characterization of `Digraph.IsTransitiveOriented`. -/
theorem isTransitiveOriented_iff_forall_adj :
    D.IsTransitiveOriented ↔
      D.IsOriented ∧ ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → D.Adj u w :=
  ⟨fun ⟨hor, htr⟩ ↦ ⟨hor, fun _ _ _ ↦ htr.trans _ _ _⟩,
    fun ⟨hor, htr⟩ ↦ ⟨hor, ⟨fun _ _ _ h₁ h₂ ↦ htr h₁ h₂⟩⟩⟩

/-- Decidability of `Digraph.IsTransitiveOriented` on finite digraphs. -/
instance instDecidableIsTransitiveOriented [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Decidable D.IsTransitiveOriented :=
  decidable_of_iff'
    ((∀ u v : V, D.Adj u v → ¬ D.Adj v u) ∧
      ∀ u v w : V, D.Adj u v → D.Adj v w → D.Adj u w)
    ⟨fun h ↦ ⟨isOriented_iff.mp h.1, fun _ _ _ ↦ h.2.trans _ _ _⟩,
      fun h ↦ ⟨isOriented_iff.mpr h.1, ⟨fun _ _ _ ↦ h.2 _ _ _⟩⟩⟩

/-- An oriented digraph is transitive oriented if and only if every vertex is di-simplicial. -/
theorem isTransitiveOriented_iff_isOriented_and_forall_isDiSimplicial :
    D.IsTransitiveOriented ↔ D.IsOriented ∧ ∀ v : V, D.IsDiSimplicial v :=
  ⟨fun ⟨hor, htr⟩ ↦ ⟨hor, (hor.isTrans_iff_forall_isDiSimplicial).mp htr⟩,
    fun ⟨hor, hds⟩ ↦ ⟨hor, (hor.isTrans_iff_forall_isDiSimplicial).mpr hds⟩⟩

theorem IsTransitiveOriented.isOriented (hD : D.IsTransitiveOriented) : D.IsOriented := hD.1

theorem IsTransitiveOriented.isLoopless (hD : D.IsTransitiveOriented) : D.IsLoopless :=
  hD.1.isLoopless

theorem IsTransitiveOriented.isTrans (hD : D.IsTransitiveOriented) : IsTrans V D.Adj := hD.2

/-- Every transitive oriented graph is acyclic. -/
theorem IsTransitiveOriented.isAcyclic (hD : D.IsTransitiveOriented) : D.IsAcyclic := by
  intro v hv
  have htr : ∀ {u w : V}, TransGen D.Adj u w → D.Adj u w := fun ht ↦ by
    induction ht with
    | single hadj => exact hadj
    | tail _ hadj ih => exact hD.2.trans _ _ _ ih hadj
  exact hD.isLoopless v (htr hv)

/-- Every transitive oriented graph is quasi-transitive. -/
theorem IsTransitiveOriented.isQuasiTransitive (hD : D.IsTransitiveOriented) :
    D.IsQuasiTransitive :=
  fun _ _ _ huv hvw _ ↦ .inl (hD.2.trans _ _ _ huv hvw)

/-- Every transitive oriented graph is chordal. -/
theorem IsTransitiveOriented.isChordal (hD : D.IsTransitiveOriented) : D.IsChordal :=
  isChordal_of_isTrans hD.2

@[simp] theorem isTransitiveOriented_bot : (⊥ : Digraph V).IsTransitiveOriented :=
  ⟨isOriented_bot, ⟨fun _ _ _ h ↦ h.elim⟩⟩

/-- Arc reversal preserves transitive orientation. -/
theorem IsTransitiveOriented.reverse (hD : D.IsTransitiveOriented) :
    D.reverse.IsTransitiveOriented :=
  ⟨fun _ _ huv hvu ↦ hD.1 hvu huv, ⟨fun _ _ _ huv hvw ↦ hD.2.trans _ _ _ hvw huv⟩⟩

@[simp] theorem isTransitiveOriented_reverse_iff :
    D.reverse.IsTransitiveOriented ↔ D.IsTransitiveOriented :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsTransitiveOriented.reverse⟩

/-- Pulling back along a digraph embedding preserves transitive orientation. -/
theorem Embedding.isTransitiveOriented (f : D.Embedding E) (hE : E.IsTransitiveOriented) :
    D.IsTransitiveOriented :=
  ⟨fun _ _ huv hvu ↦ hE.1 (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr hvu),
    ⟨fun _ _ _ huv hvw ↦ f.map_rel_iff.mp (hE.2.trans _ _ _
      (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr hvw))⟩⟩

/-- Transitive orientation is hereditary under taking induced subdigraphs. -/
theorem IsTransitiveOriented.induce (hD : D.IsTransitiveOriented) (S : Set V) :
    (D.induce S).IsTransitiveOriented :=
  (D.induceEmbedding S).isTransitiveOriented hD

/-- Digraph isomorphisms preserve and reflect transitive orientation. -/
theorem Iso.isTransitiveOriented_iff (φ : D.Iso E) :
    D.IsTransitiveOriented ↔ E.IsTransitiveOriented :=
  ⟨Embedding.isTransitiveOriented φ.symm.toRelEmbedding,
    Embedding.isTransitiveOriented φ.toRelEmbedding⟩

/-- Every linear-order tournament `ofLinearOrder l` is transitive oriented. -/
theorem isTransitiveOriented_ofLinearOrder (l : LinearOrder V) :
    (ofLinearOrder l).IsTransitiveOriented :=
  ⟨(isTournament_ofLinearOrder l).isOriented, isTrans_ofLinearOrder l⟩

/-- Generalized substitution of transitive oriented graphs is transitive oriented. -/
theorem subst_isTransitiveOriented {I : Type*} {W : I → Type*} {D : Digraph I}
    {H : ∀ i : I, Digraph (W i)} (hD : D.IsTransitiveOriented)
    (hH : ∀ i, (H i).IsTransitiveOriented) : (D.subst H).IsTransitiveOriented := by
  refine ⟨subst_isOriented hD.1 (fun i ↦ (hH i).1), ⟨?_⟩⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hpq hqr
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij; subst hjk; rw [subst_adj_same] at hpq hqr ⊢; exact (hH i).2.trans _ _ _ hpq hqr
  · subst hij; rw [subst_adj_of_ne D H hjk] at hqr ⊢; exact hqr
  · subst hjk; rw [subst_adj_of_ne D H hij] at hpq ⊢; exact hpq
  · rw [subst_adj_of_ne D H hij] at hpq
    rw [subst_adj_of_ne D H hjk] at hqr
    have hik : i ≠ k := fun heq ↦ hD.1 hpq (heq ▸ hqr)
    rw [subst_adj_of_ne D H hik]
    exact hD.2.trans _ _ _ hpq hqr

end TransitiveOriented

end Digraph
