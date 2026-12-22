module

public import PaperLib.Combinatorics.GraphConvexity.Monophonic
public import PaperLib.Combinatorics.SimpleGraph.ComplementaryPrism
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths

/-!
# Monophonic Convexity Number, Monophonic Number, and Monophonic Hull Number

This module develops the three foundational cardinality invariants associated with monophonic
(induced-path) convexity on canonical `SimpleGraph V` carriers following Jamison (1982),
Duchet (1988), Dourado, Protti, and Szwarcfiter (2010), and Pelayo (2013), building on
`PaperLib.Combinatorics.GraphConvexity.Monophonic` and
`PaperLib.Combinatorics.SimpleGraph.ComplementaryPrism`:

1. **Proper monophonically convex sets, monophonic sets, and monophonic hull sets
   (`def:mp_monophonic_parameters`)**:
   `SimpleGraph.IsProperMonophonicConvex`, `SimpleGraph.IsMonophonicSet`,
   `SimpleGraph.IsMonophonicHullSet`, definitional and `@[simp, grind =]` characterizations,
   empty/universal/simplicial-deletion witnesses, and the `ℕ`-valued invariants
   `SimpleGraph.monophonicConvexityNum`, `SimpleGraph.monophonicNum`, and
   `SimpleGraph.monophonicHullNum`.
2. **Attainment, isomorphism invariance, and clique/independence bounds (`prop:mp_basic_bounds`)**:
   finite attainment and extremal inequalities, graph-isomorphism invariance
   (`SimpleGraph.Iso.monophonicConvexityNum_eq`, `SimpleGraph.Iso.monophonicNum_eq`,
   `SimpleGraph.Iso.monophonicHullNum_eq`), the clique lower bound
   `SimpleGraph.cliqueNum_le_monophonicConvexityNum` (`G ≠ ⊤`), complementary-prism lower bounds
   `SimpleGraph.cliqueNum_le_monophonicConvexityNum_complementaryPrism` and
   `SimpleGraph.indepNum_le_monophonicConvexityNum_complementaryPrism`, the `P₃`-free independence
   lower bound `SimpleGraph.indepNum_le_monophonicConvexityNum_of_forall_not_adj_or_adj`
   (`G ≠ ⊥`), and the six-cycle sharpness witness
   `SimpleGraph.monophonicConvexityNum_lt_indepNum_cycleGraph_six` (`c_m(C₆) = 2 < 3 = α(C₆)`).
3. **Dourado–Protti–Szwarcfiter simplicial and hull bounds
   (`thm:mp_dourado_simplicial_and_hull_bounds`)**:
   `SimpleGraph.IsSimplicial.monophonicConvexityNum_eq`,
   `SimpleGraph.IsMonophonicHullSet.mem_of_isSimplicial`,
   `SimpleGraph.IsMonophonicSet.mem_of_isSimplicial`,
   `SimpleGraph.monophonicHullNum_le_monophonicNum`,
   `SimpleGraph.monophonicHullNum_le_monophonicConvexityNum_add_one`,
   `SimpleGraph.two_le_monophonicHullNum`, `SimpleGraph.two_le_monophonicNum`, and exact
   evaluations on `diamondGraph` and `cycleGraph 4`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.IsProperMonophonicConvex`, `SimpleGraph.IsMonophonicSet`,
  `SimpleGraph.IsMonophonicHullSet`, `SimpleGraph.IsMonophonicSet.isMonophonicHullSet`,
  `SimpleGraph.isMonophonicSet_univ`, `SimpleGraph.isMonophonicHullSet_univ`,
  `SimpleGraph.isProperMonophonicConvex_empty`,
  `SimpleGraph.IsProperMonophonicConvex.of_isSimplicial`
- `SimpleGraph.monophonicConvexityNum`, `SimpleGraph.monophonicNum`, `SimpleGraph.monophonicHullNum`
- `SimpleGraph.IsProperMonophonicConvex.card_le_monophonicConvexityNum`,
  `SimpleGraph.exists_finset_isProperMonophonicConvex_card_eq`,
  `SimpleGraph.monophonicConvexityNum_le_natCard_sub_one`,
  `SimpleGraph.IsMonophonicSet.monophonicNum_le_card`,
  `SimpleGraph.exists_finset_isMonophonicSet_card_eq`,
  `SimpleGraph.IsMonophonicHullSet.monophonicHullNum_le_card`,
  `SimpleGraph.exists_finset_isMonophonicHullSet_card_eq`
- `SimpleGraph.Iso.monophonicConvexityNum_eq`, `SimpleGraph.Iso.monophonicNum_eq`,
  `SimpleGraph.Iso.monophonicHullNum_eq`, `SimpleGraph.cliqueNum_le_monophonicConvexityNum`,
  `SimpleGraph.cliqueNum_le_monophonicConvexityNum_complementaryPrism`,
  `SimpleGraph.indepNum_le_monophonicConvexityNum_complementaryPrism`,
  `SimpleGraph.IsIndepSet.isMonophonicConvex_of_forall_not_adj_or_adj`,
  `SimpleGraph.indepNum_le_monophonicConvexityNum_of_forall_not_adj_or_adj`,
  `SimpleGraph.monophonicConvexityNum_cycleGraph_six`,
  `SimpleGraph.monophonicConvexityNum_lt_indepNum_cycleGraph_six`
- `SimpleGraph.IsSimplicial.monophonicConvexityNum_eq`,
  `SimpleGraph.IsMonophonicHullSet.mem_of_isSimplicial`,
  `SimpleGraph.IsMonophonicSet.mem_of_isSimplicial`,
  `SimpleGraph.monophonicHullNum_le_monophonicNum`,
  `SimpleGraph.monophonicHullNum_le_monophonicConvexityNum_add_one`,
  `SimpleGraph.two_le_monophonicHullNum`, `SimpleGraph.two_le_monophonicNum`,
  `SimpleGraph.monophonicConvexityNum_diamondGraph`, `SimpleGraph.monophonicNum_diamondGraph`,
  `SimpleGraph.monophonicHullNum_diamondGraph`,
  `SimpleGraph.monophonicConvexityNum_cycleGraph_four`,
  `SimpleGraph.monophonicNum_cycleGraph_four`, `SimpleGraph.monophonicHullNum_cycleGraph_four`

## References

* Neethu P. K., Ullas Chandran S. V., Julliano R. Nascimento, *On the monophonic convexity in
  complementary prisms*, arXiv:2208.10215 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Monophonic Set Predicates and Cardinality Invariants -/

section PredicatesAndDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `S : Set V` is *properly monophonically convex* in `G` if `S` is monophonically convex
in `G` and `S ≠ Set.univ`. -/
def IsProperMonophonicConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsMonophonicConvex S ∧ S ≠ Set.univ

/-- Definitional equality for `SimpleGraph.IsProperMonophonicConvex`. -/
theorem isProperMonophonicConvex_def (G : SimpleGraph V) (S : Set V) :
    G.IsProperMonophonicConvex S = (G.IsMonophonicConvex S ∧ S ≠ Set.univ) := by rfl

@[simp, grind =]
theorem isProperMonophonicConvex_iff {S : Set V} :
    G.IsProperMonophonicConvex S ↔ G.IsMonophonicConvex S ∧ S ≠ Set.univ := by rfl

/-- A subset `S : Set V` is a *monophonic set* of `G` if its one-step monophonic interval closure
`G.monophonicStep S` equals `Set.univ`. -/
def IsMonophonicSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.monophonicStep S = Set.univ

/-- Definitional equality for `SimpleGraph.IsMonophonicSet`. -/
theorem isMonophonicSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMonophonicSet S = (G.monophonicStep S = Set.univ) := by rfl

@[simp, grind =]
theorem isMonophonicSet_iff {S : Set V} :
    G.IsMonophonicSet S ↔ G.monophonicStep S = Set.univ := by rfl

/-- A subset `S : Set V` is a *monophonic hull set* (or *$m$-hull set*) of `G` if its monophonic
convex hull `G.monophonicHull S` equals `Set.univ`. -/
def IsMonophonicHullSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.monophonicHull S = Set.univ

/-- Definitional equality for `SimpleGraph.IsMonophonicHullSet`. -/
theorem isMonophonicHullSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMonophonicHullSet S = (G.monophonicHull S = Set.univ) := by rfl

@[simp, grind =]
theorem isMonophonicHullSet_iff {S : Set V} :
    G.IsMonophonicHullSet S ↔ G.monophonicHull S = Set.univ := by rfl

/-- Every monophonic set of `G` is a monophonic hull set of `G`. -/
theorem IsMonophonicSet.isMonophonicHullSet {S : Set V} (hS : G.IsMonophonicSet S) :
    G.IsMonophonicHullSet S := by
  rw [isMonophonicHullSet_iff]
  exact Set.eq_univ_of_univ_subset
    ((isMonophonicSet_iff.mp hS).symm ▸ G.monophonicStep_subset_monophonicHull S)

/-- The full vertex set `Set.univ` is a monophonic set of `G`. -/
theorem isMonophonicSet_univ (G : SimpleGraph V) : G.IsMonophonicSet Set.univ := by
  rw [isMonophonicSet_iff, monophonicStep_univ]

/-- The full vertex set `Set.univ` is a monophonic hull set of `G`. -/
theorem isMonophonicHullSet_univ (G : SimpleGraph V) : G.IsMonophonicHullSet Set.univ := by
  rw [isMonophonicHullSet_iff, monophonicHull_univ]

/-- On a nonempty vertex type `V`, the empty set `∅` is properly monophonically convex in `G`. -/
theorem isProperMonophonicConvex_empty [Nonempty V] (G : SimpleGraph V) :
    G.IsProperMonophonicConvex ∅ :=
  isProperMonophonicConvex_iff.mpr ⟨G.isMonophonicConvex_empty, Set.empty_ne_univ⟩

/-- Deleting any simplicial vertex `v` from `Set.univ` yields a proper monophonically convex set
`Set.univ \ {v}`. -/
theorem IsProperMonophonicConvex.of_isSimplicial {v : V} (hv : G.IsSimplicial v) :
    G.IsProperMonophonicConvex (Set.univ \ {v}) := by
  have hext : v ∈ G.monophonicExt Set.univ := mem_monophonicExt_univ_iff_isSimplicial.mpr hv
  rw [mem_monophonicExt_iff] at hext
  exact isProperMonophonicConvex_iff.mpr ⟨hext.2, fun h ↦
    ((h.symm ▸ Set.mem_univ v : v ∈ (Set.univ : Set V) \ {v})).2 rfl⟩

/-- The *monophonic convexity number* `G.monophonicConvexityNum` of a simple graph `G`, defined as
the supremum of cardinalities of finite proper monophonically convex subsets of `G`. -/
noncomputable def monophonicConvexityNum (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, G.IsProperMonophonicConvex (S : Set V) ∧ S.card = n}

/-- Definitional equality for `SimpleGraph.monophonicConvexityNum`. -/
theorem monophonicConvexityNum_def (G : SimpleGraph V) :
    G.monophonicConvexityNum =
      sSup {n | ∃ S : Finset V, G.IsProperMonophonicConvex (S : Set V) ∧ S.card = n} := by rfl

/-- The *monophonic number* `G.monophonicNum` of a simple graph `G`, defined as the infimum of
cardinalities of finite monophonic sets of `G`. -/
noncomputable def monophonicNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, G.IsMonophonicSet (S : Set V) ∧ S.card = n}

/-- Definitional equality for `SimpleGraph.monophonicNum`. -/
theorem monophonicNum_def (G : SimpleGraph V) :
    G.monophonicNum = sInf {n | ∃ S : Finset V, G.IsMonophonicSet (S : Set V) ∧ S.card = n} := by
  rfl

/-- The *monophonic hull number* `G.monophonicHullNum` of a simple graph `G`, defined as the
infimum of cardinalities of finite monophonic hull sets of `G`. -/
noncomputable def monophonicHullNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, G.IsMonophonicHullSet (S : Set V) ∧ S.card = n}

/-- Definitional equality for `SimpleGraph.monophonicHullNum`. -/
theorem monophonicHullNum_def (G : SimpleGraph V) :
    G.monophonicHullNum =
      sInf {n | ∃ S : Finset V, G.IsMonophonicHullSet (S : Set V) ∧ S.card = n} := by rfl

end PredicatesAndDefs

/-! ### 2. Attainment, Isomorphism Invariance, and Basic Bounds -/

section BasicBoundsAndIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma card_le_natCard_sub_one_of_coe_ne_univ [Finite V] {S : Finset V}
    (hne : (S : Set V) ≠ Set.univ) : S.card ≤ Nat.card V - 1 := by
  classical
  let _ := Fintype.ofFinite V
  have hne_fin : S ≠ Finset.univ := fun h ↦ hne (by simp [h])
  have hlt : S.card < Fintype.card V :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne_fin⟩)
  rw [Nat.card_eq_fintype_card]
  omega

private lemma finite_monophonicConvexityNum_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ S : Finset V, G.IsProperMonophonicConvex (S : Set V) ∧ S.card = n} :=
  ⟨Nat.card V - 1, fun _ ⟨_, hS, hcard⟩ ↦
    hcard ▸ card_le_natCard_sub_one_of_coe_ne_univ (isProperMonophonicConvex_iff.mp hS).2⟩

/-- On a finite vertex type `V`, every finite proper monophonically convex subset of `G` has
cardinality at most `G.monophonicConvexityNum`. -/
theorem IsProperMonophonicConvex.card_le_monophonicConvexityNum [Finite V] {S : Finset V}
    (hS : G.IsProperMonophonicConvex (S : Set V)) : S.card ≤ G.monophonicConvexityNum := by
  rw [monophonicConvexityNum_def]
  exact le_csSup (finite_monophonicConvexityNum_bddAbove G) ⟨S, hS, rfl⟩

/-- On a finite nonempty vertex type `V`, there exists a finite proper monophonically convex subset
`S : Finset V` attaining `S.card = G.monophonicConvexityNum`. -/
theorem exists_finset_isProperMonophonicConvex_card_eq [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsProperMonophonicConvex (S : Set V) ∧ S.card = G.monophonicConvexityNum := by
  have hne : {n | ∃ S : Finset V, G.IsProperMonophonicConvex (S : Set V) ∧ S.card = n}.Nonempty :=
    ⟨0, ∅, by simp, Finset.card_empty⟩
  rw [monophonicConvexityNum_def]
  exact Nat.sSup_mem hne (finite_monophonicConvexityNum_bddAbove G)

/-- On a finite vertex type `V`, the monophonic convexity number of `G` is at most
`Nat.card V - 1`. -/
theorem monophonicConvexityNum_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    G.monophonicConvexityNum ≤ Nat.card V - 1 := by
  rw [monophonicConvexityNum_def]
  exact csSup_le' fun _ ⟨_, hS, hcard⟩ ↦
    hcard ▸ card_le_natCard_sub_one_of_coe_ne_univ (isProperMonophonicConvex_iff.mp hS).2

/-- Every finite monophonic set of `G` has cardinality at least `G.monophonicNum`. -/
theorem IsMonophonicSet.monophonicNum_le_card {S : Finset V}
    (hS : G.IsMonophonicSet (S : Set V)) : G.monophonicNum ≤ S.card := by
  rw [monophonicNum_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite vertex type `V`, there exists a finite monophonic set `S : Finset V` attaining
`S.card = G.monophonicNum`. -/
theorem exists_finset_isMonophonicSet_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsMonophonicSet (S : Set V) ∧ S.card = G.monophonicNum := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {n | ∃ S : Finset V, G.IsMonophonicSet (S : Set V) ∧ S.card = n}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩
  rw [monophonicNum_def]
  exact Nat.sInf_mem hne

/-- Every finite monophonic hull set of `G` has cardinality at least `G.monophonicHullNum`. -/
theorem IsMonophonicHullSet.monophonicHullNum_le_card {S : Finset V}
    (hS : G.IsMonophonicHullSet (S : Set V)) : G.monophonicHullNum ≤ S.card := by
  rw [monophonicHullNum_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- On a finite vertex type `V`, there exists a finite monophonic hull set `S : Finset V` attaining
`S.card = G.monophonicHullNum`. -/
theorem exists_finset_isMonophonicHullSet_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsMonophonicHullSet (S : Set V) ∧ S.card = G.monophonicHullNum := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {n | ∃ S : Finset V, G.IsMonophonicHullSet (S : Set V) ∧ S.card = n}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩
  rw [monophonicHullNum_def]
  exact Nat.sInf_mem hne

private lemma iso_image_monophonicInterval (e : G ≃g H) (u v : V) :
    e '' G.monophonicInterval u v = H.monophonicInterval (e u) (e v) := by
  ext w
  simp only [Set.mem_image, mem_monophonicInterval_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨p, hp, hzp⟩, rfl⟩
    exact ⟨p.map e.toHom, hp.map_embedding e.toEmbedding,
      by rw [Walk.support_map, List.mem_map]; exact ⟨z, hzp, rfl⟩⟩
  · rintro ⟨q, hq, hwq⟩
    let p : G.Walk u v := (q.map e.symm.toHom).copy (by simp) (by simp)
    have hp : p.IsInducedPath :=
      (Walk.isInducedPath_copy _ _ _).mpr (hq.map_embedding e.symm.toEmbedding)
    have hmem : e.symm w ∈ p.support := by
      rw [Walk.support_copy, Walk.support_map, List.mem_map]
      exact ⟨w, hwq, rfl⟩
    exact ⟨e.symm w, ⟨p, hp, hmem⟩, by simp⟩

private lemma iso_image_monophonicStep (e : G ≃g H) (S : Set V) :
    e '' G.monophonicStep S = H.monophonicStep (e '' S) := by
  ext w
  simp only [Set.mem_image, mem_monophonicStep_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨u, hu, v, hv, hzu⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩,
      iso_image_monophonicInterval e u v ▸ ⟨z, hzu, rfl⟩⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hw⟩
    obtain ⟨z, hz, rfl⟩ := iso_image_monophonicInterval e u v ▸ hw
    exact ⟨z, ⟨u, hu, v, hv, hz⟩, rfl⟩

private lemma iso_isMonophonicConvex_iff (e : G ≃g H) {S : Set V} :
    H.IsMonophonicConvex (e '' S) ↔ G.IsMonophonicConvex S := by
  rw [isMonophonicConvex_iff_monophonicStep_eq, isMonophonicConvex_iff_monophonicStep_eq,
    ← iso_image_monophonicStep e S]
  exact ⟨fun h ↦ e.injective.image_injective h, fun h ↦ congrArg (e '' ·) h⟩

private lemma iso_image_monophonicHull (e : G ≃g H) (S : Set V) :
    e '' G.monophonicHull S = H.monophonicHull (e '' S) := by
  apply Set.Subset.antisymm
  · rw [Set.image_subset_iff]
    refine G.monophonicHull_min
      ((Set.subset_preimage_image e S).trans (Set.preimage_mono (H.subset_monophonicHull _))) ?_
    have hpre : e ⁻¹' H.monophonicHull (e '' S) = e.symm '' H.monophonicHull (e '' S) := by
      ext x; simp [e.symm_apply_eq]
    rw [hpre]
    exact (iso_isMonophonicConvex_iff e.symm).mpr (H.isMonophonicConvex_monophonicHull _)
  · exact H.monophonicHull_min (Set.image_mono (G.subset_monophonicHull S))
      ((iso_isMonophonicConvex_iff e).mpr (G.isMonophonicConvex_monophonicHull S))

private lemma iso_image_univ (e : G ≃g H) : (e '' (Set.univ : Set V)) = Set.univ :=
  Set.image_univ.trans e.surjective.range_eq

private lemma finset_card_set_congr (e : V ≃ W) {P : Set V → Prop} {Q : Set W → Prop}
    (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) :
    {n | ∃ S : Finset V, P (S : Set V) ∧ S.card = n} =
      {n | ∃ T : Finset W, Q (T : Set W) ∧ T.card = n} := by
  ext n
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEmbedding, ?_, Finset.card_map _⟩
    have himg : ((S.map e.toEmbedding : Finset W) : Set W) = e '' (S : Set V) := by ext; simp
    exact himg ▸ (hPQ _).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.symm.toEmbedding, ?_, Finset.card_map _⟩
    have himg : (e '' ((T.map e.symm.toEmbedding : Finset V) : Set V)) = (T : Set W) := by
      ext w; simp
    exact (hPQ _).mp (himg.symm ▸ hT)

/-- Graph isomorphisms preserve the monophonic convexity number. -/
theorem Iso.monophonicConvexityNum_eq (e : G ≃g H) :
    G.monophonicConvexityNum = H.monophonicConvexityNum := by
  rw [monophonicConvexityNum_def, monophonicConvexityNum_def,
    finset_card_set_congr e.toEquiv (Q := H.IsProperMonophonicConvex) fun S ↦ by
      change H.IsProperMonophonicConvex (e '' S) ↔ G.IsProperMonophonicConvex S
      rw [isProperMonophonicConvex_iff, isProperMonophonicConvex_iff, iso_isMonophonicConvex_iff e]
      refine and_congr_right' (not_congr ⟨fun h ↦ e.injective.image_injective ?_, fun h ↦ ?_⟩) <;>
        rw [h, iso_image_univ e]]

/-- Graph isomorphisms preserve the monophonic number. -/
theorem Iso.monophonicNum_eq (e : G ≃g H) :
    G.monophonicNum = H.monophonicNum := by
  rw [monophonicNum_def, monophonicNum_def,
    finset_card_set_congr e.toEquiv (Q := H.IsMonophonicSet) fun S ↦ by
      change H.IsMonophonicSet (e '' S) ↔ G.IsMonophonicSet S
      rw [isMonophonicSet_iff, isMonophonicSet_iff, ← iso_image_monophonicStep e S]
      exact ⟨fun h ↦ e.injective.image_injective (by rw [h, iso_image_univ e]),
        fun h ↦ by rw [h, iso_image_univ e]⟩]

/-- Graph isomorphisms preserve the monophonic hull number. -/
theorem Iso.monophonicHullNum_eq (e : G ≃g H) :
    G.monophonicHullNum = H.monophonicHullNum := by
  rw [monophonicHullNum_def, monophonicHullNum_def,
    finset_card_set_congr e.toEquiv (Q := H.IsMonophonicHullSet) fun S ↦ by
      change H.IsMonophonicHullSet (e '' S) ↔ G.IsMonophonicHullSet S
      rw [isMonophonicHullSet_iff, isMonophonicHullSet_iff, ← iso_image_monophonicHull e S]
      exact ⟨fun h ↦ e.injective.image_injective (by rw [h, iso_image_univ e]),
        fun h ↦ by rw [h, iso_image_univ e]⟩]

/-- For every non-complete simple graph `G ≠ ⊤` on a finite vertex type `V`, the clique number is a
lower bound on the monophonic convexity number: `G.cliqueNum ≤ G.monophonicConvexityNum`. -/
theorem cliqueNum_le_monophonicConvexityNum [Finite V] (h : G ≠ ⊤) :
    G.cliqueNum ≤ G.monophonicConvexityNum := by
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have hprop : G.IsProperMonophonicConvex (S : Set V) :=
    isProperMonophonicConvex_iff.mpr ⟨hS.isClique.isMonophonicConvex, fun huniv ↦
      h (isClique_univ.mp (huniv ▸ hS.isClique))⟩
  exact hS.card_eq ▸ hprop.card_le_monophonicConvexityNum

/-- On any finite vertex type `V`, the clique number of `G` is a lower bound on the monophonic
convexity number of its complementary prism `G.complementaryPrism`. -/
theorem cliqueNum_le_monophonicConvexityNum_complementaryPrism [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.complementaryPrism.monophonicConvexityNum := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    let T : Finset (V ⊕ V) := S.map ⟨Sum.inl, Sum.inl_injective⟩
    have hTcoe : (T : Set (V ⊕ V)) = Sum.inl '' (S : Set V) := by ext; simp [T]
    have hTclique : G.complementaryPrism.IsClique (T : Set (V ⊕ V)) := by
      rw [hTcoe, isClique_complementaryPrism_inl_image_iff]
      exact hS.isClique
    have hTne : (T : Set (V ⊕ V)) ≠ Set.univ := fun huniv ↦ by
      obtain ⟨v⟩ := hne
      rcases (hTcoe ▸ huniv ▸ Set.mem_univ (Sum.inr v) : Sum.inr v ∈ Sum.inl '' (S : Set V))
        with ⟨_, -, hcontra⟩
      exact Sum.inl_ne_inr hcontra
    have hTprop : G.complementaryPrism.IsProperMonophonicConvex (T : Set (V ⊕ V)) :=
      isProperMonophonicConvex_iff.mpr ⟨hTclique.isMonophonicConvex, hTne⟩
    have hcard : T.card = G.cliqueNum := (Finset.card_map _).trans hS.card_eq
    exact hcard ▸ hTprop.card_le_monophonicConvexityNum
  · rw [not_nonempty_iff] at hne
    rw [G.cliqueNum_of_isEmpty]
    exact Nat.zero_le _

/-- On any finite vertex type `V`, the independence number of `G` is a lower bound on the
monophonic convexity number of its complementary prism `G.complementaryPrism`. -/
theorem indepNum_le_monophonicConvexityNum_complementaryPrism [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ G.complementaryPrism.monophonicConvexityNum := by
  rw [← G.cliqueNum_compl, (complementaryPrismComplEquiv G).monophonicConvexityNum_eq]
  exact Gᶜ.cliqueNum_le_monophonicConvexityNum_complementaryPrism

/-- In a `P₃`-free simple graph `G` (satisfying `G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c`),
every independent set `S` is monophonically convex. -/
theorem IsIndepSet.isMonophonicConvex_of_forall_not_adj_or_adj
    (hP3 : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c)
    {S : Set V} (hS : G.IsIndepSet S) :
    G.IsMonophonicConvex S := by
  rw [isMonophonicConvex_iff_forall_isInducedPath]
  intro u v hu hv p hp z hz
  cases p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons hadj q =>
    cases q with
    | nil => exact (hS hu hv hadj.ne hadj).elim
    | cons hadj' r =>
      let p₀ := Walk.cons hadj (Walk.cons hadj' r)
      have hlen : 2 ≤ p₀.length := by simp [p₀]
      have hne02 : p₀.getVert 0 ≠ p₀.getVert 2 := fun heq ↦ by
        have := (Walk.IsInducedPath.isPath hp).getVert_injOn
          (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by simp)) heq
        omega
      have hadj02 := hP3 (p₀.adj_getVert_succ (by omega)) (p₀.adj_getVert_succ (by omega)) hne02
      have hcons := (hp.adj_getVert_iff (i := 0) (j := 2) (by omega) hlen).mp hadj02
      omega

/-- For every non-edgeless `P₃`-free simple graph `G ≠ ⊥` on a finite vertex type `V`, the
independence number is a lower bound on the monophonic convexity number:
`G.indepNum ≤ G.monophonicConvexityNum`. -/
theorem indepNum_le_monophonicConvexityNum_of_forall_not_adj_or_adj [Finite V] (h : G ≠ ⊥)
    (hP3 : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) :
    G.indepNum ≤ G.monophonicConvexityNum := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hnotUniv : (S : Set V) ≠ Set.univ := fun huniv ↦ h <| by
    ext x y
    simp only [bot_adj, iff_false]
    exact fun hadj ↦ hS.isIndepSet (huniv ▸ Set.mem_univ x) (huniv ▸ Set.mem_univ y) hadj.ne hadj
  have hprop : G.IsProperMonophonicConvex (S : Set V) :=
    isProperMonophonicConvex_iff.mpr
      ⟨hS.isIndepSet.isMonophonicConvex_of_forall_not_adj_or_adj hP3, hnotUniv⟩
  exact hS.card_eq ▸ hprop.card_le_monophonicConvexityNum

end BasicBoundsAndIso

/-! ### 3. Dourado–Protti–Szwarcfiter Simplicial and Hull Bounds -/

section DouradoBounds

variable {V : Type*} {G : SimpleGraph V}

/-- **Dourado–Protti–Szwarcfiter Simplicial Convexity Formula** (2010): if `G` is a simple graph on
a finite vertex type `V` possessing at least one simplicial vertex `v : V`, then
`G.monophonicConvexityNum = Nat.card V - 1`. -/
theorem IsSimplicial.monophonicConvexityNum_eq [Finite V] {v : V} (hv : G.IsSimplicial v) :
    G.monophonicConvexityNum = Nat.card V - 1 := by
  classical
  let _ := Fintype.ofFinite V
  apply le_antisymm G.monophonicConvexityNum_le_natCard_sub_one
  let S : Finset V := Finset.univ.erase v
  have hcoe : (S : Set V) = Set.univ \ {v} := by ext; simp [S]
  have hprop : G.IsProperMonophonicConvex (S : Set V) :=
    hcoe ▸ IsProperMonophonicConvex.of_isSimplicial hv
  have hcard : S.card = Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_erase_of_mem (Finset.mem_univ v)
  exact hcard ▸ hprop.card_le_monophonicConvexityNum

/-- **Dourado–Protti–Szwarcfiter Simplicial Hull Membership** (2010): every monophonic hull set `S`
of `G` contains every simplicial vertex `v` of `G`. -/
theorem IsMonophonicHullSet.mem_of_isSimplicial {S : Set V} (hS : G.IsMonophonicHullSet S) {v : V}
    (hv : G.IsSimplicial v) : v ∈ S := by
  refine G.monophonicExt_monophonicHull_subset S ?_
  rwa [isMonophonicHullSet_iff.mp hS, mem_monophonicExt_univ_iff_isSimplicial]

/-- **Dourado–Protti–Szwarcfiter Simplicial Monophonic-Set Membership** (2010): every monophonic
set `S` of `G` contains every simplicial vertex `v` of `G`. -/
theorem IsMonophonicSet.mem_of_isSimplicial {S : Set V} (hS : G.IsMonophonicSet S) {v : V}
    (hv : G.IsSimplicial v) : v ∈ S :=
  hS.isMonophonicHullSet.mem_of_isSimplicial hv

/-- **Dourado–Protti–Szwarcfiter Hull–Monophonic Inequality** (2010): on any finite vertex type
`V`, `G.monophonicHullNum ≤ G.monophonicNum`. -/
theorem monophonicHullNum_le_monophonicNum [Finite V] (G : SimpleGraph V) :
    G.monophonicHullNum ≤ G.monophonicNum := by
  obtain ⟨S, hS, hcard⟩ := G.exists_finset_isMonophonicSet_card_eq
  exact hcard ▸ hS.isMonophonicHullSet.monophonicHullNum_le_card

/-- **Dourado–Protti–Szwarcfiter Hull–Convexity Inequality** (2010): on any finite vertex type `V`,
`G.monophonicHullNum ≤ G.monophonicConvexityNum + 1`. -/
theorem monophonicHullNum_le_monophonicConvexityNum_add_one [Finite V] (G : SimpleGraph V) :
    G.monophonicHullNum ≤ G.monophonicConvexityNum + 1 := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · obtain ⟨S, hS, hcard⟩ := G.exists_finset_isProperMonophonicConvex_card_eq
    obtain ⟨_, hnotUniv⟩ := isProperMonophonicConvex_iff.mp hS
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ (S : Set V) := by
      by_contra! hall
      exact hnotUniv (Set.eq_univ_of_forall hall)
    have hxfin : x ∉ S := by simpa using hx
    have hhull : G.IsMonophonicHullSet ((insert x S : Finset V) : Set V) := by
      rw [isMonophonicHullSet_iff]
      by_contra hne_univ
      let Hset : Set V := G.monophonicHull ((insert x S : Finset V) : Set V)
      let T : Finset V := Hset.toFinset
      have hTcoe : (T : Set V) = Hset := Set.coe_toFinset Hset
      have hTprop : G.IsProperMonophonicConvex (T : Set V) :=
        hTcoe ▸ isProperMonophonicConvex_iff.mpr ⟨G.isMonophonicConvex_monophonicHull _, hne_univ⟩
      have hsub : insert x S ⊆ T := fun y hy ↦ by
        rw [← Finset.mem_coe, hTcoe]
        exact G.subset_monophonicHull _ hy
      have hle1 : (insert x S).card ≤ T.card := Finset.card_le_card hsub
      have hle2 : T.card ≤ G.monophonicConvexityNum := hTprop.card_le_monophonicConvexityNum
      rw [Finset.card_insert_of_notMem hxfin, hcard] at hle1
      omega
    exact hhull.monophonicHullNum_le_card.trans_eq
      ((Finset.card_insert_of_notMem hxfin).trans (congrArg (· + 1) hcard))
  · rw [not_nonempty_iff] at hne
    have h0 : G.monophonicHullNum ≤ (∅ : Finset V).card :=
      IsMonophonicHullSet.monophonicHullNum_le_card
        (isMonophonicHullSet_iff.mpr (Set.eq_univ_of_forall fun v ↦ (hne.false v).elim))
    rw [Finset.card_empty] at h0
    omega

/-- On any finite vertex type `V` with `2 ≤ Nat.card V`, every simple graph `G` satisfies
`2 ≤ G.monophonicHullNum`. -/
theorem two_le_monophonicHullNum [Finite V] (hV : 2 ≤ Nat.card V) (G : SimpleGraph V) :
    2 ≤ G.monophonicHullNum := by
  obtain ⟨S, hS, hcard⟩ := G.exists_finset_isMonophonicHullSet_card_eq
  rw [← hcard]
  by_contra! hlt
  have hsub : (S : Set V).Subsingleton := Finset.card_le_one_iff_subsingleton.mp (by omega)
  have hconv : G.IsMonophonicConvex (S : Set V) := by
    rcases (S : Set V).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
    · exact hemp ▸ G.isMonophonicConvex_empty
    · have hsing : (S : Set V) = {u} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx hu) (Set.singleton_subset_iff.mpr hu)
      exact hsing ▸ G.isMonophonicConvex_singleton u
  have huniv : (S : Set V) = Set.univ :=
    (G.monophonicHull_eq_self hconv).symm.trans (isMonophonicHullSet_iff.mp hS)
  classical
  let _ := Fintype.ofFinite V
  have hScard : S.card = Nat.card V := by
    have hfin : S = Finset.univ := Finset.coe_injective (by simpa using huniv)
    rw [hfin, Finset.card_univ, Nat.card_eq_fintype_card]
  omega

/-- On any finite vertex type `V` with `2 ≤ Nat.card V`, every simple graph `G` satisfies
`2 ≤ G.monophonicNum`. -/
theorem two_le_monophonicNum [Finite V] (hV : 2 ≤ Nat.card V) (G : SimpleGraph V) :
    2 ≤ G.monophonicNum :=
  (G.two_le_monophonicHullNum hV).trans G.monophonicHullNum_le_monophonicNum

end DouradoBounds

/-! ### 4. Concrete Evaluations and Sharpness Witnesses -/

section ConcreteWitnesses

/-- The monophonic convexity number of `diamondGraph` is `3`. -/
theorem monophonicConvexityNum_diamondGraph :
    diamondGraph.monophonicConvexityNum = 3 := by
  rw [isSimplicial_diamondGraph_zero.monophonicConvexityNum_eq]
  simp

/-- The monophonic number of `diamondGraph` is `2`. -/
theorem monophonicNum_diamondGraph :
    diamondGraph.monophonicNum = 2 := by
  refine le_antisymm ?_ (diamondGraph.two_le_monophonicNum (by simp))
  let S : Finset (Fin 4) := {0, 3}
  have hcoe : (S : Set (Fin 4)) = {0, 3} := by ext; simp [S]
  have hS : diamondGraph.IsMonophonicSet (S : Set (Fin 4)) := by
    rw [isMonophonicSet_iff, hcoe]
    exact monophonicStep_diamondGraph_zero_three
  exact hS.monophonicNum_le_card.trans (by decide : S.card ≤ 2)

/-- The monophonic hull number of `diamondGraph` is `2`. -/
theorem monophonicHullNum_diamondGraph :
    diamondGraph.monophonicHullNum = 2 :=
  le_antisymm (diamondGraph.monophonicHullNum_le_monophonicNum.trans_eq monophonicNum_diamondGraph)
    (diamondGraph.two_le_monophonicHullNum (by simp))

private lemma mem_monophonicStep_cycleGraph_four_pair (i x : Fin 4) :
    x ∈ (cycleGraph 4).monophonicStep ({i, i + 2} : Set (Fin 4)) := by
  have h1 : (cycleGraph 4).Adj i (i + 1) := by fin_cases i <;> decide
  have h2 : (cycleGraph 4).Adj (i + 1) (i + 2) := by fin_cases i <;> decide
  have h3 : (cycleGraph 4).Adj i (i + 3) := by fin_cases i <;> decide
  have h4 : (cycleGraph 4).Adj (i + 3) (i + 2) := by fin_cases i <;> decide
  let p₁ : (cycleGraph 4).Walk i (i + 2) := Walk.cons h1 (Walk.cons h2 .nil)
  let p₂ : (cycleGraph 4).Walk i (i + 2) := Walk.cons h3 (Walk.cons h4 .nil)
  have hp₁ : p₁.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff h1 h2).mpr
    ⟨by fin_cases i <;> decide, by fin_cases i <;> decide⟩
  have hp₂ : p₂.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff h3 h4).mpr
    ⟨by fin_cases i <;> decide, by fin_cases i <;> decide⟩
  refine mem_monophonicStep_iff.mpr ⟨i, by simp, i + 2, by simp, ?_⟩
  have hcases : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = i + 3 := by
    fin_cases i <;> fin_cases x <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩

/-- The monophonic number of `cycleGraph 4` is `2` (attained by `{0, 2}`). -/
theorem monophonicNum_cycleGraph_four :
    (cycleGraph 4).monophonicNum = 2 := by
  refine le_antisymm ?_ ((cycleGraph 4).two_le_monophonicNum (by simp))
  let S : Finset (Fin 4) := {0, 2}
  have hcoe : (S : Set (Fin 4)) = {0, 0 + 2} := by ext; simp [S]
  have hS : (cycleGraph 4).IsMonophonicSet (S : Set (Fin 4)) := by
    rw [isMonophonicSet_iff, hcoe]
    exact Set.eq_univ_of_forall (mem_monophonicStep_cycleGraph_four_pair 0)
  exact hS.monophonicNum_le_card.trans (by decide : S.card ≤ 2)

/-- The monophonic hull number of `cycleGraph 4` is `2`. -/
theorem monophonicHullNum_cycleGraph_four :
    (cycleGraph 4).monophonicHullNum = 2 :=
  le_antisymm
    ((cycleGraph 4).monophonicHullNum_le_monophonicNum.trans_eq monophonicNum_cycleGraph_four)
    ((cycleGraph 4).two_le_monophonicHullNum (by simp))

/-- The monophonic convexity number of `cycleGraph 4` is `2` (strictly less than `|V| - 1 = 3`,
reflecting the absence of simplicial vertices in `cycleGraph 4`). -/
theorem monophonicConvexityNum_cycleGraph_four :
    (cycleGraph 4).monophonicConvexityNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 4).exists_finset_isProperMonophonicConvex_card_eq
    rw [← hcard]
    obtain ⟨hconv, hne_univ⟩ := isProperMonophonicConvex_iff.mp hS
    by_contra! hgt
    have hle3 : S.card ≤ 3 := by simpa using card_le_natCard_sub_one_of_coe_ne_univ hne_univ
    obtain ⟨v, hv⟩ : ∃ v : Fin 4, v ∉ S := by
      by_contra! hall
      exact hne_univ (Set.eq_univ_of_forall fun v ↦ Finset.mem_coe.mpr (hall v))
    have heq_erase : S = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le
        (fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyv ↦ hv (hyv ▸ hy), Finset.mem_univ y⟩)
        (by rw [show S.card = 3 by omega, Finset.card_erase_of_mem (Finset.mem_univ v)]; rfl)
    have hex_pair : ∃ i : Fin 4, ({i, i + 2} : Set (Fin 4)) ⊆ (S : Set (Fin 4)) := by
      rw [heq_erase]
      fin_cases v
      · exact ⟨1, fun x hx ↦ by rcases hx with rfl | rfl <;> decide⟩
      · exact ⟨0, fun x hx ↦ by rcases hx with rfl | rfl <;> decide⟩
      · exact ⟨1, fun x hx ↦ by rcases hx with rfl | rfl <;> decide⟩
      · exact ⟨0, fun x hx ↦ by rcases hx with rfl | rfl <;> decide⟩
    obtain ⟨i, hi⟩ := hex_pair
    exact hne_univ <| (isMonophonicConvex_iff_monophonicStep_eq.mp hconv).symm.trans <|
      Set.eq_univ_of_forall fun x ↦
        (cycleGraph 4).monophonicStep_mono hi (mem_monophonicStep_cycleGraph_four_pair i x)
  · let S : Finset (Fin 4) := {0, 1}
    have hcoe : (S : Set (Fin 4)) = {0, 1} := by ext; simp [S]
    have hprop : (cycleGraph 4).IsProperMonophonicConvex (S : Set (Fin 4)) := by
      rw [isProperMonophonicConvex_iff, hcoe]
      exact ⟨isMonophonicConvex_cycleGraph_four_zero_one, fun huniv ↦ by
        have hmem : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := huniv ▸ Set.mem_univ 2
        simp at hmem⟩
    exact (by decide : 2 ≤ S.card).trans hprop.card_le_monophonicConvexityNum

private lemma mem_monophonicInterval_cycleGraph_six_step2 (i : Fin 6) :
    i + 1 ∈ (cycleGraph 6).monophonicInterval i (i + 2) := by
  have hadj1 : (cycleGraph 6).Adj i (i + 1) := by fin_cases i <;> decide
  have hadj2 : (cycleGraph 6).Adj (i + 1) (i + 2) := by fin_cases i <;> decide
  let p : (cycleGraph 6).Walk i (i + 2) := Walk.cons hadj1 (Walk.cons hadj2 .nil)
  have hp : p.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff hadj1 hadj2).mpr
    ⟨by fin_cases i <;> decide, by fin_cases i <;> decide⟩
  exact mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩

private lemma isInducedPath_cycleGraph_six_three {a b c d : Fin 6}
    (h1 : (cycleGraph 6).Adj a b) (h2 : (cycleGraph 6).Adj b c) (h3 : (cycleGraph 6).Adj c d)
    (hnodup : ([a, b, c, d] : List (Fin 6)).Nodup)
    (hnac : ¬ (cycleGraph 6).Adj a c) (hnad : ¬ (cycleGraph 6).Adj a d)
    (hnbd : ¬ (cycleGraph 6).Adj b d) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))).IsInducedPath := by
  rw [Walk.isInducedPath_iff]
  refine ⟨Walk.IsPath.mk' hnodup, fun x hx y hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact (hadj.ne rfl).elim
  · exact .inl rfl
  · exact (hnac hadj).elim
  · exact (hnad hadj).elim
  · exact .inl Sym2.eq_swap
  · exact (hadj.ne rfl).elim
  · exact .inr (.inl rfl)
  · exact (hnbd hadj).elim
  · exact (hnac hadj.symm).elim
  · exact .inr (.inl Sym2.eq_swap)
  · exact (hadj.ne rfl).elim
  · exact .inr (.inr rfl)
  · exact (hnad hadj.symm).elim
  · exact (hnbd hadj.symm).elim
  · exact .inr (.inr Sym2.eq_swap)
  · exact (hadj.ne rfl).elim

private lemma mem_monophonicStep_cycleGraph_six_antipodal (i x : Fin 6) :
    x ∈ (cycleGraph 6).monophonicStep ({i, i + 3} : Set (Fin 6)) := by
  have h1 : (cycleGraph 6).Adj i (i + 1) := by fin_cases i <;> decide
  have h2 : (cycleGraph 6).Adj (i + 1) (i + 2) := by fin_cases i <;> decide
  have h3 : (cycleGraph 6).Adj (i + 2) (i + 3) := by fin_cases i <;> decide
  have h4 : (cycleGraph 6).Adj i (i + 5) := by fin_cases i <;> decide
  have h5 : (cycleGraph 6).Adj (i + 5) (i + 4) := by fin_cases i <;> decide
  have h6 : (cycleGraph 6).Adj (i + 4) (i + 3) := by fin_cases i <;> decide
  let p₁ : (cycleGraph 6).Walk i (i + 3) := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
  let p₂ : (cycleGraph 6).Walk i (i + 3) := Walk.cons h4 (Walk.cons h5 (Walk.cons h6 .nil))
  have hp₁ := isInducedPath_cycleGraph_six_three h1 h2 h3 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hp₂ := isInducedPath_cycleGraph_six_three h4 h5 h6 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  refine mem_monophonicStep_iff.mpr ⟨i, by simp, i + 3, by simp, ?_⟩
  have hcases : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = i + 3 ∨ x = i + 4 ∨ x = i + 5 := by
    fin_cases i <;> fin_cases x <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] (S : Finset α) (a b : α)
    (hab : a ∈ S → b ∉ S) : (S ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ S
  · have hsub : S ∩ {a, b} ⊆ {a} := fun x hx ↦ by
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.2.elim (· ▸ Finset.mem_singleton_self x) fun hxb ↦ (hab ha (hxb ▸ hx.1)).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : S ∩ {a, b} ⊆ {b} := fun x hx ↦ by
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.2.elim (fun hxa ↦ (ha (hxa ▸ hx.1)).elim) (· ▸ Finset.mem_singleton_self x)
    exact (Finset.card_le_card hsub).trans (by simp)

/-- The monophonic convexity number of the six-cycle `cycleGraph 6` is `2`. -/
theorem monophonicConvexityNum_cycleGraph_six :
    (cycleGraph 6).monophonicConvexityNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 6).exists_finset_isProperMonophonicConvex_card_eq
    rw [← hcard]
    obtain ⟨hconv, hne_univ⟩ := isProperMonophonicConvex_iff.mp hS
    have hno_anti : ∀ i : Fin 6, i ∈ S → i + 3 ∉ S := fun i hi hi3 ↦
      hne_univ <| (isMonophonicConvex_iff_monophonicStep_eq.mp hconv).symm.trans <|
        Set.eq_univ_of_forall fun x ↦ (cycleGraph 6).monophonicStep_mono
          (fun z hz ↦ by rcases hz with rfl | rfl <;> simpa)
          (mem_monophonicStep_cycleGraph_six_antipodal i x)
    have hstep2 : ∀ i : Fin 6, i ∈ S → i + 2 ∈ S → i + 1 ∈ S := fun i hi hi2 ↦
      hconv hi hi2 (mem_monophonicInterval_cycleGraph_six_step2 i)
    have hno_three : ∀ i : Fin 6, ¬ (i ∈ S ∧ i + 1 ∈ S ∧ i + 2 ∈ S) := by
      rintro i ⟨hi, _, hi2⟩
      have h1 : (cycleGraph 6).Adj i (i + 5) := by fin_cases i <;> decide
      have h2 : (cycleGraph 6).Adj (i + 5) (i + 4) := by fin_cases i <;> decide
      have h3 : (cycleGraph 6).Adj (i + 4) (i + 3) := by fin_cases i <;> decide
      have h4 : (cycleGraph 6).Adj (i + 3) (i + 2) := by fin_cases i <;> decide
      let q : (cycleGraph 6).Walk i (i + 2) :=
        Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))
      have hnodup : ([i, i + 5, i + 4, i + 3, i + 2] : List (Fin 6)).Nodup := by
        fin_cases i <;> decide
      have hq : q.IsInducedPath := by
        rw [Walk.isInducedPath_iff]
        refine ⟨Walk.IsPath.mk' hnodup, fun a ha b hb hadj ↦ ?_⟩
        simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at ha hb
        simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        fin_cases i <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hadj (by decide) | decide
      exact hno_anti i hi (hconv hi hi2 (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩))
    by_contra! hgt
    have hc03 := card_inter_pair_le_one S 0 3 (hno_anti 0)
    have hc14 := card_inter_pair_le_one S 1 4 (hno_anti 1)
    have hc25 := card_inter_pair_le_one S 2 5 (hno_anti 2)
    have hS_union : S = (S ∩ {0, 3}) ∪ (S ∩ {1, 4}) ∪ (S ∩ {2, 5}) := by
      ext x; fin_cases x <;> simp
    have hcard_le3 : S.card ≤ (S ∩ {0, 3}).card + (S ∩ {1, 4}).card + (S ∩ {2, 5}).card := by
      have h1 := Finset.card_union_le ((S ∩ {0, 3}) ∪ (S ∩ {1, 4})) (S ∩ {2, 5})
      have h2 := Finset.card_union_le (S ∩ {0, 3}) (S ∩ {1, 4})
      rw [← hS_union] at h1; omega
    have mem_pair {a b : Fin 6} (hpos : 0 < (S ∩ {a, b}).card) : a ∈ S ∨ b ∈ S := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.2.elim (· ▸ .inl hx.1) (· ▸ .inr hx.1)
    rcases mem_pair (a := 0) (b := 3) (by omega) with h0 | h3 <;>
      rcases mem_pair (a := 1) (b := 4) (by omega) with h1 | h4 <;>
      rcases mem_pair (a := 2) (b := 5) (by omega) with h2 | h5
    · exact hno_three 0 ⟨h0, h1, h2⟩
    · exact hno_three 5 ⟨h5, h0, h1⟩
    · exact hno_anti 1 (hstep2 0 h0 h2) h4
    · exact hno_three 4 ⟨h4, h5, h0⟩
    · exact hno_three 1 ⟨h1, h2, h3⟩
    · exact hno_anti 0 (hstep2 5 h5 h1) h3
    · exact hno_three 2 ⟨h2, h3, h4⟩
    · exact hno_three 3 ⟨h3, h4, h5⟩
  · let S : Finset (Fin 6) := {0, 1}
    have hcoe : (S : Set (Fin 6)) = {0, 1} := by ext; simp [S]
    have hclique : (cycleGraph 6).IsClique ({0, 1} : Set (Fin 6)) := fun x hx y hy hne ↦ by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    have hprop : (cycleGraph 6).IsProperMonophonicConvex (S : Set (Fin 6)) := by
      rw [isProperMonophonicConvex_iff, hcoe]
      exact ⟨hclique.isMonophonicConvex, fun huniv ↦ by
        have hmem : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := huniv ▸ Set.mem_univ 2
        simp at hmem⟩
    exact (by decide : 2 ≤ S.card).trans hprop.card_le_monophonicConvexityNum

private lemma indepNum_cycleGraph_six_eq :
    (cycleGraph 6).indepNum = 3 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (cycleGraph 6).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hle_adj : ∀ a b : Fin 6, (cycleGraph 6).Adj a b → (S ∩ {a, b}).card ≤ 1 :=
      fun a b hadj ↦ card_inter_pair_le_one S a b fun ha hb ↦ hS.isIndepSet ha hb hadj.ne hadj
    have hc01 := hle_adj 0 1 (by decide)
    have hc23 := hle_adj 2 3 (by decide)
    have hc45 := hle_adj 4 5 (by decide)
    have hS_union : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) := by
      ext x; fin_cases x <;> simp
    have h1 := Finset.card_union_le ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})) (S ∩ {4, 5})
    have h2 := Finset.card_union_le (S ∩ {0, 1}) (S ∩ {2, 3})
    rw [← hS_union] at h1; omega
  · let S : Finset (Fin 6) := {0, 2, 4}
    have hind : (cycleGraph 6).IsIndepSet (S : Set (Fin 6)) := by
      intro x hx y hy hne
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    exact (by decide : 3 ≤ S.card).trans hind.card_le_indepNum

/-- **Sharpness of `P₃`-freeness for the independence lower bound**: on the connected non-edgeless
graph `cycleGraph 6`, the monophonic convexity number (`2`) is strictly smaller than the
independence number (`3`). -/
theorem monophonicConvexityNum_lt_indepNum_cycleGraph_six :
    (cycleGraph 6).monophonicConvexityNum < (cycleGraph 6).indepNum := by
  rw [monophonicConvexityNum_cycleGraph_six, indepNum_cycleGraph_six_eq]
  omega

end ConcreteWitnesses

end SimpleGraph
