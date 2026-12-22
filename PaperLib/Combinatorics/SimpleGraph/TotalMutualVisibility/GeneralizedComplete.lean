/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Stars, Generalized Complete Graphs, and Constructive Join Realization

This module develops star graphs, generalized complete graphs, and non-trivial generalized complete
graphs on canonical `SimpleGraph` carriers over arbitrary vertex types, together with their
constructive realization via `SimpleGraph.join` under standard Lean axioms:

1. **Star graphs (`PaperLib.SimpleGraph.IsStarGraph`)**:
   Characterization `∃ r : V, G = starGraph r`, isomorphism invariance, equivalence with
   `G ≃g starGraph r`, and `IsStarGraph.isTree`.
2. **Generalized complete graphs (`PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`) and
   non-trivial generalized complete graphs
   (`PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph`)**:
   Universal vertex `u` with transitive adjacency on `{u}ᶜ` (and at least one non-`u` vertex,
   resp. two non-adjacent non-`u` vertices), isomorphism invariance, connectedness, `G ≠ ⊤`,
   `3 ≤ Nat.card V`, uniqueness of `u` (`existsUnique_isUniversal`), star/triangle dichotomy
   (`isStarGraph_iff_forall_not_adj`, `not_isStarGraph_iff_exists_clique_fin3`,
   `isTree_iff_isStarGraph`), and non-triviality of stars on at least `3` vertices.
3. **Constructive join realization (`PaperLib.SimpleGraph.generalizedCompleteGraph`)**:
   `(⊤ : SimpleGraph Unit).join (sigmaDisjointCliques sizes)` (using canonical
   `SimpleGraph.sigmaDisjointCliques` from `PaperLib.Combinatorics.SimpleGraph.DisjointCliques`)
   and exact finite-graph classifications
   (`isGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph`,
   `isNontrivialGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph`).
4. **Concrete witnesses**: Positive witnesses on `starGraph (0 : Fin 3)` and
   `generalizedCompleteGraph ![2, 1]` (non-star), and a negative witness on
   `(⊤ : SimpleGraph (Fin 4)) \ edge 2 3` (universal vertices `0`, `1` yet non-transitive).

## Main declarations

All declarations below live in `namespace PaperLib.SimpleGraph`:

- `PaperLib.SimpleGraph.IsStarGraph`, `PaperLib.SimpleGraph.isStarGraph_def`,
  `PaperLib.SimpleGraph.isStarGraph_iff`, `PaperLib.SimpleGraph.isStarGraph_starGraph`,
  `PaperLib.SimpleGraph.Iso.isStarGraph_iff`,
  `PaperLib.SimpleGraph.isStarGraph_iff_exists_iso_starGraph`,
  `PaperLib.SimpleGraph.IsStarGraph.isTree`, `PaperLib.SimpleGraph.IsStarGraph.connected`
- `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`,
  `PaperLib.SimpleGraph.isGeneralizedCompleteGraph_def`,
  `PaperLib.SimpleGraph.isGeneralizedCompleteGraph_iff`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph`,
  `PaperLib.SimpleGraph.isNontrivialGeneralizedCompleteGraph_def`,
  `PaperLib.SimpleGraph.isNontrivialGeneralizedCompleteGraph_iff`,
  `PaperLib.SimpleGraph.Iso.isGeneralizedCompleteGraph_iff`,
  `PaperLib.SimpleGraph.Iso.isNontrivialGeneralizedCompleteGraph_iff`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.isGeneralizedCompleteGraph`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.ne_top`,
  `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph.connected`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.connected`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.three_le_ncard`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.three_le_ncard_univ`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.existsUnique_isUniversal`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.isStarGraph_iff_forall_not_adj`,
  `IsNontrivialGeneralizedCompleteGraph.not_isStarGraph_iff_exists_clique_fin3`,
  `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.isTree_iff_isStarGraph`,
  `PaperLib.SimpleGraph.IsStarGraph.isNontrivialGeneralizedCompleteGraph_of_exists_ne`,
  `PaperLib.SimpleGraph.IsStarGraph.isNontrivialGeneralizedCompleteGraph_of_three_le_ncard`
- `PaperLib.SimpleGraph.generalizedCompleteGraph`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_def`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_adj_inl_inl`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_adj_inl_inr`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_adj_inr_inl`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_adj_inr_inr`,
  `PaperLib.SimpleGraph.generalizedCompleteGraph_adj`,
  `PaperLib.SimpleGraph.instDecidableRelGeneralizedCompleteGraphAdj`,
  `PaperLib.SimpleGraph.isUniversal_generalizedCompleteGraph_inl`,
  `PaperLib.SimpleGraph.isGeneralizedCompleteGraph_generalizedCompleteGraph`,
  `PaperLib.SimpleGraph.isNontrivialGeneralizedCompleteGraph_generalizedCompleteGraph`,
  `PaperLib.SimpleGraph.isGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph`,
  `isNontrivialGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph`
- `PaperLib.SimpleGraph.isNontrivialGeneralizedCompleteGraph_starGraph_fin3`,
  `PaperLib.SimpleGraph.isNontrivialGeneralizedCompleteGraph_two_one`,
  `PaperLib.SimpleGraph.not_isStarGraph_generalizedCompleteGraph_two_one`,
  `PaperLib.SimpleGraph.isUniversal_top_sdiff_edge_zero`,
  `PaperLib.SimpleGraph.isUniversal_top_sdiff_edge_one`,
  `PaperLib.SimpleGraph.not_isGeneralizedCompleteGraph_top_sdiff_edge`

## References

* Jing Tian, Sandi Klavžar, *Graphs with total mutual-visibility number zero and total
  mutual-visibility in Cartesian products*, arXiv:2212.07193 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Star graphs -/

section StarGraph

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` is a *star graph* if it equals `SimpleGraph.starGraph r`
for some center vertex `r : V`. -/
@[expose]
def IsStarGraph (G : SimpleGraph V) : Prop :=
  ∃ r : V, G = starGraph r

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsStarGraph`. -/
theorem isStarGraph_def (G : SimpleGraph V) :
    IsStarGraph G = (∃ r : V, G = starGraph r) := rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsStarGraph`. -/
@[grind =]
theorem isStarGraph_iff {G : SimpleGraph V} :
    IsStarGraph G ↔ ∃ r : V, G = starGraph r := Iff.rfl

/-- Every canonical star graph `SimpleGraph.starGraph r` satisfies
`PaperLib.SimpleGraph.IsStarGraph`. -/
theorem isStarGraph_starGraph (r : V) : IsStarGraph (starGraph r) :=
  ⟨r, rfl⟩

private lemma isStarGraph_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) (h : IsStarGraph GA) : IsStarGraph GB := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨f r, ?_⟩
  ext x y
  rw [← f.symm.map_adj_iff, starGraph_adj, f.symm.injective.ne_iff]
  simp [f.symm_apply_eq]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsStarGraph`. -/
theorem Iso.isStarGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStarGraph G ↔ IsStarGraph H :=
  ⟨isStarGraph_of_iso e, isStarGraph_of_iso e.symm⟩

/-- A simple graph is a star graph if and only if it is isomorphic to `SimpleGraph.starGraph r`
for some vertex `r`. -/
theorem isStarGraph_iff_exists_iso_starGraph {G : SimpleGraph V} :
    IsStarGraph G ↔ ∃ r : V, Nonempty (G ≃g starGraph r) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩,
    fun ⟨r, ⟨e⟩⟩ ↦ (Iso.isStarGraph_iff e).mpr (isStarGraph_starGraph r)⟩
  subst hr
  exact ⟨Iso.refl⟩

/-- Every star graph is a tree. -/
theorem IsStarGraph.isTree {G : SimpleGraph V} (h : IsStarGraph G) : G.IsTree := by
  rcases h with ⟨r, rfl⟩
  exact isTree_starGraph r

/-- Every star graph is connected. -/
theorem IsStarGraph.connected {G : SimpleGraph V} (h : IsStarGraph G) : G.Connected :=
  h.isTree.connected

end StarGraph

/-! ### 2. Generalized complete graphs and non-trivial generalized complete graphs -/

section GeneralizedComplete

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` is a *generalized complete graph* if it admits a universal
vertex `u`, at least one vertex `v ≠ u`, and transitive adjacency on distinct vertices of `{u}ᶜ`.
For finite graphs this coincides with the join of `K_1` and a disjoint union of `k ≥ 1` nonempty
complete graphs. -/
@[expose]
def IsGeneralizedCompleteGraph (G : SimpleGraph V) : Prop :=
  ∃ u : V, G.IsUniversal u ∧ (∃ v : V, v ≠ u) ∧
    ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`. -/
theorem isGeneralizedCompleteGraph_def (G : SimpleGraph V) :
    IsGeneralizedCompleteGraph G =
      (∃ u : V, G.IsUniversal u ∧ (∃ v : V, v ≠ u) ∧
        ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) :=
  rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`. -/
@[grind =]
theorem isGeneralizedCompleteGraph_iff {G : SimpleGraph V} :
    IsGeneralizedCompleteGraph G ↔
      ∃ u : V, G.IsUniversal u ∧ (∃ v : V, v ≠ u) ∧
        ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z :=
  Iff.rfl

/-- A simple graph `G : SimpleGraph V` is a *non-trivial generalized complete graph* if it admits a
universal vertex `u`, two distinct non-adjacent vertices `x, y ≠ u`, and transitive adjacency on
distinct vertices of `{u}ᶜ`. For finite graphs this coincides with the join of `K_1` and a disjoint
union of `k ≥ 2` nonempty complete graphs. -/
@[expose]
def IsNontrivialGeneralizedCompleteGraph (G : SimpleGraph V) : Prop :=
  ∃ u : V, G.IsUniversal u ∧ (∃ x y : V, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ ¬ G.Adj x y) ∧
    ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph`. -/
theorem isNontrivialGeneralizedCompleteGraph_def (G : SimpleGraph V) :
    IsNontrivialGeneralizedCompleteGraph G =
      (∃ u : V, G.IsUniversal u ∧ (∃ x y : V, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ ¬ G.Adj x y) ∧
        ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) :=
  rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph`. -/
@[grind =]
theorem isNontrivialGeneralizedCompleteGraph_iff {G : SimpleGraph V} :
    IsNontrivialGeneralizedCompleteGraph G ↔
      ∃ u : V, G.IsUniversal u ∧ (∃ x y : V, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ ¬ G.Adj x y) ∧
        ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z :=
  Iff.rfl

private lemma iso_isUniversal_of {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {u : A} (hu : GA.IsUniversal u) : GB.IsUniversal (f u) := by
  intro w hw
  obtain ⟨v, rfl⟩ := f.surjective w
  exact f.map_adj_iff.mpr (hu (fun hvu ↦ hw (congrArg f hvu)))

private lemma iso_trans_compl {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {u : A}
    (htrans : ∀ ⦃x y z : A⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z →
      GA.Adj x y → GA.Adj y z → GA.Adj x z) :
    ∀ ⦃x y z : B⦄, x ≠ f u → y ≠ f u → z ≠ f u → x ≠ z →
      GB.Adj x y → GB.Adj y z → GB.Adj x z := by
  intro x y z hx hy hz hxz hxy hyz
  obtain ⟨x', rfl⟩ := f.surjective x
  obtain ⟨y', rfl⟩ := f.surjective y
  obtain ⟨z', rfl⟩ := f.surjective z
  exact f.map_adj_iff.mpr (htrans (f.injective.ne_iff.mp hx) (f.injective.ne_iff.mp hy)
    (f.injective.ne_iff.mp hz) (f.injective.ne_iff.mp hxz)
    (f.map_adj_iff.mp hxy) (f.map_adj_iff.mp hyz))

private lemma isGeneralizedCompleteGraph_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (f : GA ≃g GB) (h : IsGeneralizedCompleteGraph GA) :
    IsGeneralizedCompleteGraph GB := by
  obtain ⟨u, hu, ⟨v, hvu⟩, htrans⟩ := h
  exact ⟨f u, iso_isUniversal_of f hu, ⟨f v, f.injective.ne hvu⟩, iso_trans_compl f htrans⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`. -/
theorem Iso.isGeneralizedCompleteGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsGeneralizedCompleteGraph G ↔ IsGeneralizedCompleteGraph H :=
  ⟨isGeneralizedCompleteGraph_of_iso e, isGeneralizedCompleteGraph_of_iso e.symm⟩

private lemma isNontrivialGeneralizedCompleteGraph_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (f : GA ≃g GB) (h : IsNontrivialGeneralizedCompleteGraph GA) :
    IsNontrivialGeneralizedCompleteGraph GB := by
  obtain ⟨u, hu, ⟨x, y, hxu, hyu, hxy, hnadj⟩, htrans⟩ := h
  refine ⟨f u, iso_isUniversal_of f hu,
    ⟨f x, f y, f.injective.ne hxu, f.injective.ne hyu, f.injective.ne hxy, ?_⟩,
    iso_trans_compl f htrans⟩
  rwa [f.map_adj_iff]

/-- Graph isomorphisms preserve and reflect
`PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph`. -/
theorem Iso.isNontrivialGeneralizedCompleteGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsNontrivialGeneralizedCompleteGraph G ↔ IsNontrivialGeneralizedCompleteGraph H :=
  ⟨isNontrivialGeneralizedCompleteGraph_of_iso e,
    isNontrivialGeneralizedCompleteGraph_of_iso e.symm⟩

/-- Every non-trivial generalized complete graph is a generalized complete graph. -/
theorem IsNontrivialGeneralizedCompleteGraph.isGeneralizedCompleteGraph {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : IsGeneralizedCompleteGraph G := by
  obtain ⟨u, hu, ⟨x, _, hxu, _, _, _⟩, htrans⟩ := h
  exact ⟨u, hu, ⟨x, hxu⟩, htrans⟩

/-- Every non-trivial generalized complete graph is incomplete (`G ≠ ⊤`). -/
theorem IsNontrivialGeneralizedCompleteGraph.ne_top {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : G ≠ ⊤ := by
  obtain ⟨_, _, ⟨x, y, _, _, hxy, hnadj⟩, _⟩ := h
  intro htop
  exact hnadj (htop ▸ hxy)

/-- Every generalized complete graph is connected. -/
theorem IsGeneralizedCompleteGraph.connected {G : SimpleGraph V}
    (h : IsGeneralizedCompleteGraph G) : G.Connected := by
  obtain ⟨_, hu, _⟩ := h
  exact .of_isUniversal hu

/-- Every non-trivial generalized complete graph is connected. -/
theorem IsNontrivialGeneralizedCompleteGraph.connected {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : G.Connected :=
  h.isGeneralizedCompleteGraph.connected

/-- Every finite non-trivial generalized complete graph has at least `3` vertices. -/
theorem IsNontrivialGeneralizedCompleteGraph.three_le_ncard [Finite V] {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : 3 ≤ Nat.card V := by
  obtain ⟨u, _, ⟨x, y, hxu, hyu, hxy, _⟩, _⟩ := h
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hcard : ({u, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxu.symm, hyu.symm]), Finset.card_pair hxy]
  exact hcard ▸ Finset.card_le_univ _

/-- `Set.ncard` form of `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph.three_le_ncard`.
-/
theorem IsNontrivialGeneralizedCompleteGraph.three_le_ncard_univ [Finite V] {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : 3 ≤ (Set.univ : Set V).ncard := by
  simpa [Set.ncard_univ] using h.three_le_ncard

/-- A non-trivial generalized complete graph has a unique universal vertex. -/
theorem IsNontrivialGeneralizedCompleteGraph.existsUnique_isUniversal {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : ∃! u : V, G.IsUniversal u := by
  obtain ⟨u, hu, ⟨x, y, hxu, hyu, hxy, hnadj⟩, htrans⟩ := h
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  by_contra hvu
  have hxv : x ≠ v := fun heq ↦ hnadj (heq ▸ hv (heq ▸ hxy))
  have hyv : y ≠ v := fun heq ↦ hnadj (heq ▸ (hv (heq ▸ hxy.symm)).symm)
  exact hnadj (htrans hxu hvu hyu hxy (hv hxv.symm).symm (hv hyv.symm))

/-- A non-trivial generalized complete graph `G` with universal vertex `u` is a star graph if and
only if no two vertices outside `{u}` are adjacent in `G`. -/
theorem IsNontrivialGeneralizedCompleteGraph.isStarGraph_iff_forall_not_adj {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) {u : V} (hu : G.IsUniversal u) :
    IsStarGraph G ↔ ∀ x y : V, x ≠ u → y ≠ u → ¬ G.Adj x y := by
  refine ⟨fun ⟨r, hr⟩ x y hxu hyu ↦ ?_, fun hno ↦ ?_⟩
  · have hru : r = u := h.existsUnique_isUniversal.unique (hr ▸ isUniversal_starGraph_self) hu
    subst hru
    rw [hr, starGraph_adj]
    simp [hxu, hyu]
  · refine ⟨u, ?_⟩
    ext x y
    rw [starGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, hxy⟩ ↦ ?_⟩
    · by_contra hnor
      push Not at hnor
      exact hno x y hnor.1 hnor.2 hadj
    · rcases hxy with rfl | rfl <;> [exact hu hne; exact (hu hne.symm).symm]

/-- A non-trivial generalized complete graph `G` with universal vertex `u` fails to be a star graph
if and only if there exist adjacent vertices `g₂, g₃ ≠ u` forming a triangle `{u, g₂, g₃}`. -/
theorem IsNontrivialGeneralizedCompleteGraph.not_isStarGraph_iff_exists_clique_fin3
    {G : SimpleGraph V} (h : IsNontrivialGeneralizedCompleteGraph G) {u : V}
    (hu : G.IsUniversal u) :
    ¬ IsStarGraph G ↔
      ∃ g₂ g₃ : V, g₂ ≠ u ∧ g₃ ≠ u ∧ g₂ ≠ g₃ ∧ G.Adj g₂ g₃ ∧ G.IsClique ({u, g₂, g₃} : Set V) := by
  rw [h.isStarGraph_iff_forall_not_adj hu]
  push Not
  refine ⟨fun ⟨g₂, g₃, h2, h3, hadj⟩ ↦ ⟨g₂, g₃, h2, h3, hadj.ne, hadj, ?_⟩,
    fun ⟨g₂, g₃, h2, h3, _, hadj, _⟩ ↦ ⟨g₂, g₃, h2, h3, hadj⟩⟩
  intro a ha b hb hab
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [hu h2.symm, hu h3.symm, (hu h2.symm).symm, (hu h3.symm).symm, hadj.symm]

/-- A non-trivial generalized complete graph is a tree if and only if it is a star graph. -/
theorem IsNontrivialGeneralizedCompleteGraph.isTree_iff_isStarGraph {G : SimpleGraph V}
    (h : IsNontrivialGeneralizedCompleteGraph G) : G.IsTree ↔ IsStarGraph G := by
  refine ⟨fun hT ↦ ?_, IsStarGraph.isTree⟩
  obtain ⟨u, hu, _⟩ := h
  exact ⟨u, eq_starGraph_of_isUniversal_of_cliqueFree_three hu hT.isAcyclic.cliqueFree_three⟩

/-- Any star graph on a vertex type containing at least three pairwise distinct vertices is a
non-trivial generalized complete graph. -/
theorem IsStarGraph.isNontrivialGeneralizedCompleteGraph_of_exists_ne {G : SimpleGraph V}
    (h : IsStarGraph G) (h3 : ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z) :
    IsNontrivialGeneralizedCompleteGraph G := by
  rcases h with ⟨r, rfl⟩
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h3
  have hpair : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ a ≠ b := by
    by_cases hxr : x = r
    · exact ⟨y, z, hxr ▸ hxy.symm, hxr ▸ hxz.symm, hyz⟩
    · by_cases hyr : y = r
      · exact ⟨x, z, hxr, hyr ▸ hyz.symm, hxz⟩
      · exact ⟨x, y, hxr, hyr, hxy⟩
  obtain ⟨a, b, har, hbr, hab⟩ := hpair
  refine ⟨r, isUniversal_starGraph_self, ⟨a, b, har, hbr, hab, ?_⟩, ?_⟩
  · simp [starGraph_adj, har, hbr]
  · intro p q s hp hq _ _ hpq _
    simp only [starGraph_adj, hp, hq, or_self, and_false] at hpq

/-- Any star graph on at least `3` vertices (measured by `Nat.card V`) is a non-trivial generalized
complete graph. -/
theorem IsStarGraph.isNontrivialGeneralizedCompleteGraph_of_three_le_ncard {G : SimpleGraph V}
    (h : IsStarGraph G) (hcard : 3 ≤ Nat.card V) :
    IsNontrivialGeneralizedCompleteGraph G := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  have hne {i j : Fin (Nat.card V)} (hij : i.val ≠ j.val) : e.symm i ≠ e.symm j :=
    fun heq ↦ hij (congrArg Fin.val (e.symm.injective heq))
  exact h.isNontrivialGeneralizedCompleteGraph_of_exists_ne
    ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩,
      hne (by simp), hne (by simp), hne (by simp)⟩

end GeneralizedComplete

/-! ### 3. Constructive realization via `SimpleGraph.join` -/

section ConstructiveJoin

/-- Constructive generalized complete graph obtained by joining a single vertex `Unit` to the
disjoint union of complete graphs `SimpleGraph.sigmaDisjointCliques sizes`. -/
@[expose]
def generalizedCompleteGraph {k : ℕ} (sizes : Fin k → ℕ) :
    SimpleGraph (Unit ⊕ Σ i : Fin k, Fin (sizes i)) :=
  (⊤ : SimpleGraph Unit).join (sigmaDisjointCliques sizes)

/-- Definitional unfolding of `PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
theorem generalizedCompleteGraph_def {k : ℕ} (sizes : Fin k → ℕ) :
    generalizedCompleteGraph sizes = (⊤ : SimpleGraph Unit).join (sigmaDisjointCliques sizes) :=
  rfl

/-- No two `Sum.inl` vertices are adjacent in `PaperLib.SimpleGraph.generalizedCompleteGraph`
since `Unit` has a single vertex. -/
@[grind =]
theorem generalizedCompleteGraph_adj_inl_inl {k : ℕ} (sizes : Fin k → ℕ) (u v : Unit) :
    (generalizedCompleteGraph sizes).Adj (.inl u) (.inl v) ↔ False := by
  simp [generalizedCompleteGraph_def]

/-- Every `Sum.inl` vertex is adjacent to every `Sum.inr` vertex in
`PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
@[simp, grind .]
theorem generalizedCompleteGraph_adj_inl_inr {k : ℕ} (sizes : Fin k → ℕ) (u : Unit)
    (x : Σ i : Fin k, Fin (sizes i)) :
    (generalizedCompleteGraph sizes).Adj (.inl u) (.inr x) :=
  trivial

/-- Every `Sum.inr` vertex is adjacent to every `Sum.inl` vertex in
`PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
@[simp, grind .]
theorem generalizedCompleteGraph_adj_inr_inl {k : ℕ} (sizes : Fin k → ℕ)
    (x : Σ i : Fin k, Fin (sizes i)) (u : Unit) :
    (generalizedCompleteGraph sizes).Adj (.inr x) (.inl u) :=
  trivial

/-- Adjacency between two `Sum.inr` vertices in
`PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
@[simp, grind =]
theorem generalizedCompleteGraph_adj_inr_inr {k : ℕ} (sizes : Fin k → ℕ)
    (x y : Σ i : Fin k, Fin (sizes i)) :
    (generalizedCompleteGraph sizes).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2.val ≠ y.2.val :=
  sigmaDisjointCliques_adj sizes

/-- Full case-split adjacency characterization in
`PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
theorem generalizedCompleteGraph_adj {k : ℕ} {sizes : Fin k → ℕ}
    {x y : Unit ⊕ Σ i : Fin k, Fin (sizes i)} :
    (generalizedCompleteGraph sizes).Adj x y ↔
      (∃ u : Unit, ∃ b : Σ i : Fin k, Fin (sizes i), x = .inl u ∧ y = .inr b) ∨
      (∃ a : Σ i : Fin k, Fin (sizes i), ∃ u : Unit, x = .inr a ∧ y = .inl u) ∨
      (∃ a b : Σ i : Fin k, Fin (sizes i),
        x = .inr a ∧ y = .inr b ∧ a.1 = b.1 ∧ a.2.val ≠ b.2.val) := by
  rcases x with u | a <;> rcases y with v | b <;> simp

/-- Decidability of adjacency in `PaperLib.SimpleGraph.generalizedCompleteGraph`. -/
instance instDecidableRelGeneralizedCompleteGraphAdj {k : ℕ} (sizes : Fin k → ℕ) :
    DecidableRel (generalizedCompleteGraph sizes).Adj :=
  inferInstanceAs (DecidableRel ((⊤ : SimpleGraph Unit).join (sigmaDisjointCliques sizes)).Adj)

/-- Every `Sum.inl u` vertex is universal in
`PaperLib.SimpleGraph.generalizedCompleteGraph sizes`. -/
theorem isUniversal_generalizedCompleteGraph_inl {k : ℕ} (sizes : Fin k → ℕ) (u : Unit) :
    (generalizedCompleteGraph sizes).IsUniversal (.inl u) := by
  intro w hw
  rcases w with v | x
  · exact absurd (Subsingleton.elim u v ▸ rfl) hw
  · exact generalizedCompleteGraph_adj_inl_inr sizes u x

private lemma generalizedCompleteGraph_trans_compl {k : ℕ} (sizes : Fin k → ℕ) :
    ∀ ⦃x y z : Unit ⊕ Σ i : Fin k, Fin (sizes i)⦄,
      x ≠ .inl () → y ≠ .inl () → z ≠ .inl () → x ≠ z →
      (generalizedCompleteGraph sizes).Adj x y →
      (generalizedCompleteGraph sizes).Adj y z →
      (generalizedCompleteGraph sizes).Adj x z := by
  intro x y z hx hy hz hxz hxy hyz
  rcases x with u | a; · cases u; exact absurd rfl hx
  rcases y with v | b; · cases v; exact absurd rfl hy
  rcases z with w | c; · cases w; exact absurd rfl hz
  rw [generalizedCompleteGraph_adj_inr_inr] at hxy hyz
  rw [generalizedCompleteGraph_adj_inr_inr, ← sigmaDisjointCliques_adj,
    sigmaDisjointCliques_adj_iff_fst_eq_and_ne]
  exact ⟨hxy.1.trans hyz.1, fun hac ↦ hxz (congrArg Sum.inr hac)⟩

/-- When `1 ≤ k` and every clique has positive size (`∀ i, 1 ≤ sizes i`),
`PaperLib.SimpleGraph.generalizedCompleteGraph sizes` is a generalized complete graph. -/
theorem isGeneralizedCompleteGraph_generalizedCompleteGraph {k : ℕ} {sizes : Fin k → ℕ}
    (hk : 1 ≤ k) (hsizes : ∀ i : Fin k, 1 ≤ sizes i) :
    IsGeneralizedCompleteGraph (generalizedCompleteGraph sizes) := by
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨.inl (), isUniversal_generalizedCompleteGraph_inl sizes (),
    ⟨.inr ⟨i₀, ⟨0, hsizes i₀⟩⟩, by simp⟩, generalizedCompleteGraph_trans_compl sizes⟩

/-- When `2 ≤ k` and every clique has positive size (`∀ i, 1 ≤ sizes i`),
`PaperLib.SimpleGraph.generalizedCompleteGraph sizes` is a non-trivial generalized complete graph.
-/
theorem isNontrivialGeneralizedCompleteGraph_generalizedCompleteGraph {k : ℕ} {sizes : Fin k → ℕ}
    (hk : 2 ≤ k) (hsizes : ∀ i : Fin k, 1 ≤ sizes i) :
    IsNontrivialGeneralizedCompleteGraph (generalizedCompleteGraph sizes) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  refine ⟨.inl (), isUniversal_generalizedCompleteGraph_inl sizes (),
    ⟨.inr ⟨i₀, ⟨0, hsizes i₀⟩⟩, .inr ⟨i₁, ⟨0, hsizes i₁⟩⟩, by simp, by simp, ?_, ?_⟩,
    generalizedCompleteGraph_trans_compl sizes⟩
  · intro heq
    have hv := congrArg (fun z : Fin k ↦ z.val) (congrArg Sigma.fst (Sum.inr.inj heq))
    simp [i₀, i₁] at hv
  · simp [i₀, i₁]

private lemma reachable_adj_of_trans {W : Type*} {H : SimpleGraph W}
    (htrans : ∀ ⦃a b c : W⦄, a ≠ c → H.Adj a b → H.Adj b c → H.Adj a c)
    {a b : W} (hreach : H.Reachable a b) (hne : a ≠ b) : H.Adj a b := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u m w hum _ ih =>
    by_cases hmw : m = w
    · exact hmw ▸ hum
    · exact htrans hne hum (ih hmw)

private lemma exists_iso_generalizedCompleteGraph_of_universal_trans {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u)
    (htrans : ∀ ⦃x y z : V⦄, x ≠ u → y ≠ u → z ≠ u → x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ),
      (Nat.card (G.induce {v : V | v ≠ u}).ConnectedComponent = k) ∧
      (∀ i : Fin k, 1 ≤ sizes i) ∧
      Nonempty (G ≃g generalizedCompleteGraph sizes) := by
  classical
  let V' := {v : V // v ≠ u}
  let H : SimpleGraph V' := G.induce {v : V | v ≠ u}
  have htransH : ∀ ⦃a b c : V'⦄, a ≠ c → H.Adj a b → H.Adj b c → H.Adj a c :=
    fun a b c hac hab hbc ↦ htrans a.property b.property c.property (fun h ↦ hac
        (Subtype.ext h)) hab hbc
  let k : ℕ := Nat.card H.ConnectedComponent
  let eComp : H.ConnectedComponent ≃ Fin k := Finite.equivFin H.ConnectedComponent
  let sizes : Fin k → ℕ := fun i ↦ Nat.card (eComp.symm i).supp
  have hsizes : ∀ i : Fin k, 1 ≤ sizes i := fun i ↦ by
    obtain ⟨v, hv⟩ := (eComp.symm i).nonempty_supp
    have : Nonempty (eComp.symm i).supp := ⟨⟨v, hv⟩⟩
    exact Finite.card_pos
  let ePart (i : Fin k) : (eComp.symm i).supp ≃ Fin (sizes i) :=
    Finite.equivFin (eComp.symm i).supp
  let eU : V ≃ Unit ⊕ V' :=
    { toFun := fun v ↦ if hv : v = u then .inl () else .inr ⟨v, hv⟩
      invFun := fun s ↦ match s with | .inl () => u | .inr v => v.val
      left_inv := fun v ↦ by by_cases hv : v = u <;> simp [hv]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨v, hv⟩
        · simp
        · simp [hv] }
  let eSigma : V' ≃ Σ i : Fin k, (eComp.symm i).supp :=
    { toFun := fun v ↦ ⟨eComp (H.connectedComponentMk v),
        ⟨v, by rw [ConnectedComponent.mem_supp_iff, eComp.symm_apply_apply]⟩⟩
      invFun := fun ⟨_, v⟩ ↦ v.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by
        have hi : eComp (H.connectedComponentMk v) = i := by
          rw [(ConnectedComponent.mem_supp_iff _ _).mp hv, eComp.apply_symm_apply]
        cases hi; rfl }
  let eFin : (Σ i : Fin k, (eComp.symm i).supp) ≃ (Σ i : Fin k, Fin (sizes i)) :=
    Equiv.sigmaCongrRight ePart
  let eV : V ≃ Unit ⊕ Σ i : Fin k, Fin (sizes i) :=
    eU.trans (Equiv.sumCongr (Equiv.refl Unit) (eSigma.trans eFin))
  refine ⟨k, sizes, rfl, hsizes, ⟨⟨eV, fun {a b} ↦ ?_⟩⟩⟩
  by_cases ha : a = u <;> by_cases hb : b = u
  · have heVa : eV a = .inl () := by simp [eV, eU, ha]
    have heVb : eV b = .inl () := by simp [eV, eU, hb]
    rw [heVa, heVb]; simp [ha, hb]
  · have heVa : eV a = .inl () := by simp [eV, eU, ha]
    have heVb : eV b = .inr (eFin (eSigma ⟨b, hb⟩)) := by simp [eV, eU, hb]
    rw [heVa, heVb]; simp [ha, hu (Ne.symm hb)]
  · have heVa : eV a = .inr (eFin (eSigma ⟨a, ha⟩)) := by simp [eV, eU, ha]
    have heVb : eV b = .inl () := by simp [eV, eU, hb]
    rw [heVa, heVb]; simp [hb, (hu (Ne.symm ha)).symm]
  · have heVa : eV a = .inr (eFin (eSigma ⟨a, ha⟩)) := by simp [eV, eU, ha]
    have heVb : eV b = .inr (eFin (eSigma ⟨b, hb⟩)) := by simp [eV, eU, hb]
    rw [heVa, heVb, generalizedCompleteGraph_adj_inr_inr, ← sigmaDisjointCliques_adj,
      sigmaDisjointCliques_adj_iff_fst_eq_and_ne]
    have hfst : (eFin (eSigma ⟨a, ha⟩)).1 = (eFin (eSigma ⟨b, hb⟩)).1 ↔
        H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp only [eFin, Equiv.sigmaCongrRight_apply, eSigma, Equiv.coe_fn_mk,
        eComp.apply_eq_iff_eq, ConnectedComponent.eq]
    have hne : eFin (eSigma ⟨a, ha⟩) ≠ eFin (eSigma ⟨b, hb⟩) ↔
        (⟨a, ha⟩ : V') ≠ ⟨b, hb⟩ := by simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [hfst, hne]
    refine ⟨fun ⟨hreach, hne'⟩ ↦ reachable_adj_of_trans htransH hreach hne',
      fun hadj ↦ ⟨(show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj).reachable,
        fun heq ↦ hadj.ne (congrArg Subtype.val heq)⟩⟩

/-- Constructive characterization of finite generalized complete graphs: a finite graph `G`
satisfies `PaperLib.SimpleGraph.IsGeneralizedCompleteGraph` if and only if it is isomorphic to
`PaperLib.SimpleGraph.generalizedCompleteGraph sizes` for some `k ≥ 1` and positive clique sizes
`sizes : Fin k → ℕ`. -/
theorem isGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    IsGeneralizedCompleteGraph G ↔
      ∃ (k : ℕ) (sizes : Fin k → ℕ),
        1 ≤ k ∧ (∀ i : Fin k, 1 ≤ sizes i) ∧ Nonempty (G ≃g generalizedCompleteGraph sizes) := by
  refine ⟨fun ⟨u, hu, ⟨v, hvu⟩, htrans⟩ ↦ ?_,
    fun ⟨k, sizes, hk, hsizes, ⟨e⟩⟩ ↦
      (Iso.isGeneralizedCompleteGraph_iff e).mpr
        (isGeneralizedCompleteGraph_generalizedCompleteGraph hk hsizes)⟩
  obtain ⟨k, sizes, hk_card, hsizes, he⟩ :=
    exists_iso_generalizedCompleteGraph_of_universal_trans hu htrans
  have hne : Nonempty (G.induce {w : V | w ≠ u}).ConnectedComponent :=
    ⟨(G.induce {w : V | w ≠ u}).connectedComponentMk ⟨v, hvu⟩⟩
  exact ⟨k, sizes, hk_card ▸ Nat.succ_le_of_lt Finite.card_pos, hsizes, he⟩

/-- Constructive characterization of finite non-trivial generalized complete graphs: a finite graph
`G` satisfies `PaperLib.SimpleGraph.IsNontrivialGeneralizedCompleteGraph` if and only if it is
isomorphic to `PaperLib.SimpleGraph.generalizedCompleteGraph sizes` for some `k ≥ 2` and positive
clique sizes `sizes : Fin k → ℕ`. -/
theorem isNontrivialGeneralizedCompleteGraph_iff_exists_iso_generalizedCompleteGraph {V : Type*}
    [Finite V] {G : SimpleGraph V} :
    IsNontrivialGeneralizedCompleteGraph G ↔
      ∃ (k : ℕ) (sizes : Fin k → ℕ),
        2 ≤ k ∧ (∀ i : Fin k, 1 ≤ sizes i) ∧ Nonempty (G ≃g generalizedCompleteGraph sizes) := by
  refine ⟨fun ⟨u, hu, ⟨x, y, hxu, hyu, hxy, hnadj⟩, htrans⟩ ↦ ?_,
    fun ⟨k, sizes, hk, hsizes, ⟨e⟩⟩ ↦
      (Iso.isNontrivialGeneralizedCompleteGraph_iff e).mpr
        (isNontrivialGeneralizedCompleteGraph_generalizedCompleteGraph hk hsizes)⟩
  obtain ⟨k, sizes, hk_card, hsizes, he⟩ :=
    exists_iso_generalizedCompleteGraph_of_universal_trans hu htrans
  let H : SimpleGraph {w : V // w ≠ u} := G.induce {w : V | w ≠ u}
  have hcomp_ne : H.connectedComponentMk ⟨x, hxu⟩ ≠ H.connectedComponentMk ⟨y, hyu⟩ := by
    intro hreach
    have hadj : H.Adj ⟨x, hxu⟩ ⟨y, hyu⟩ :=
      reachable_adj_of_trans (H := H)
        (fun a b c hac hab hbc ↦ htrans a.property b.property c.property (fun h ↦ hac
            (Subtype.ext h)) hab hbc)
        ((ConnectedComponent.eq (G := H)).mp hreach) (fun h ↦ hxy (congrArg Subtype.val h))
    exact hnadj hadj
  have hnontriv : Nontrivial H.ConnectedComponent := ⟨⟨_, _, hcomp_ne⟩⟩
  exact ⟨k, sizes, hk_card ▸ Finite.one_lt_card, hsizes, he⟩

end ConstructiveJoin

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- The `3`-vertex star graph `starGraph (0 : Fin 3)` is a non-trivial generalized complete
graph. -/
theorem isNontrivialGeneralizedCompleteGraph_starGraph_fin3 :
    IsNontrivialGeneralizedCompleteGraph (starGraph (0 : Fin 3)) :=
  (isStarGraph_starGraph (0 : Fin 3)).isNontrivialGeneralizedCompleteGraph_of_three_le_ncard
    (by simp)

/-- The `4`-vertex generalized complete graph `K_1 ∨ (K_2 + K_1)`, constructed as
`generalizedCompleteGraph ![2, 1]`, is a non-trivial generalized complete graph. -/
theorem isNontrivialGeneralizedCompleteGraph_two_one :
    IsNontrivialGeneralizedCompleteGraph (generalizedCompleteGraph ![2, 1]) :=
  isNontrivialGeneralizedCompleteGraph_generalizedCompleteGraph (by omega) fun i ↦ by
    fin_cases i <;> decide

/-- The non-trivial generalized complete graph `generalizedCompleteGraph ![2, 1]` is not a star
graph. -/
theorem not_isStarGraph_generalizedCompleteGraph_two_one :
    ¬ IsStarGraph (generalizedCompleteGraph ![2, 1]) := by
  rw [isNontrivialGeneralizedCompleteGraph_two_one.isStarGraph_iff_forall_not_adj
    (isUniversal_generalizedCompleteGraph_inl ![2, 1] ())]
  push Not
  exact ⟨.inr ⟨0, (0 : Fin 2)⟩, .inr ⟨0, (1 : Fin 2)⟩, by simp, by simp, by simp⟩

/-- In `K_4 - edge 2 3`, vertex `0` is universal. -/
theorem isUniversal_top_sdiff_edge_zero :
    ((⊤ : SimpleGraph (Fin 4)) \ edge (2 : Fin 4) 3).IsUniversal 0 := by
  intro w hw
  simp only [sdiff_adj, top_adj, edge_adj]
  fin_cases w <;> simp_all

/-- In `K_4 - edge 2 3`, vertex `1` is universal. -/
theorem isUniversal_top_sdiff_edge_one :
    ((⊤ : SimpleGraph (Fin 4)) \ edge (2 : Fin 4) 3).IsUniversal 1 := by
  intro w hw
  simp only [sdiff_adj, top_adj, edge_adj]
  fin_cases w <;> simp_all

/-- `K_4 - edge 2 3` has universal vertices (`0` and `1`) yet fails
`PaperLib.SimpleGraph.IsGeneralizedCompleteGraph`. -/
theorem not_isGeneralizedCompleteGraph_top_sdiff_edge :
    ¬ IsGeneralizedCompleteGraph ((⊤ : SimpleGraph (Fin 4)) \ edge (2 : Fin 4) 3) := by
  rintro ⟨u, hu, _, htrans⟩
  have h23 : ¬ ((⊤ : SimpleGraph (Fin 4)) \ edge (2 : Fin 4) 3).Adj 2 3 := by simp [edge_adj]
  fin_cases u
  · exact h23 (htrans (y := 1) (by decide) (by decide) (by decide) (by decide)
      (by simp [edge_adj]) (by simp [edge_adj]))
  · exact h23 (htrans (y := 0) (by decide) (by decide) (by decide) (by decide)
      (by simp [edge_adj]) (by simp [edge_adj]))
  · exact h23 (hu (by decide))
  · exact h23 (hu (by decide)).symm

end Witnesses

end PaperLib.SimpleGraph
