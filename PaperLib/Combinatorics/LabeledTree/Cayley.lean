module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Multinomial


/-!
# Leaf Contraction, Moon's Degree Formula, and Cayley's Labeled Tree Theorem

This module develops the leaf deletion and attachment bijection for combinatorial trees on
`SimpleGraph V`, proves Moon's multinomial formula enumerating labeled trees with prescribed
vertex degrees, and deduces Cayley's `n ^ (n - 2)` labeled tree enumeration theorem:

1. **Leaf attachment and deletion bijection**: `SimpleGraph.attachLeaf` adjoins an edge `{u₀, w}`
   to a graph on `{x : V // x ≠ u₀}`. Together with induced restriction `G.induce {u₀}ᶜ`, this
   furnishes the explicit equivalence `SimpleGraph.attachLeafTreeEquiv` between trees `T` on `V`
   satisfying `T.neighborSet u₀ = {w}` and trees `T'` on `{x : V // x ≠ u₀}`, with exact
   neighborhood-cardinality (`ncard`) tracking and the neighbor lower bound
   `SimpleGraph.IsTree.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one` for `3 ≤ Nat.card V`.
2. **Moon's multinomial degree-sequence formula**: on a finite vertex type `V` with
   `2 ≤ Fintype.card V`, every tree has positive neighborhood cardinalities
   (`SimpleGraph.IsTree.pos_ncard_neighborSet`) summing after subtracting `1` to
   `Fintype.card V - 2` (`SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one`), and the number of
   labeled trees with `(T.neighborSet v).ncard = f v + 1` equals `Nat.multinomial Finset.univ f`
   when `∑ v, f v = Fintype.card V - 2` and `0` otherwise
   (`SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ`,
   `SimpleGraph.ncard_setOf_isTree_ncard_neighborSet_eq`).
3. **Cayley's labeled tree formula**: for any finite nonempty vertex type `V`,
   `Nat.card {T : SimpleGraph V // T.IsTree} = (Nat.card V) ^ (Nat.card V - 2)`
   (`SimpleGraph.natCard_isTree`, `SimpleGraph.ncard_setOf_isTree`,
   `SimpleGraph.fintypeCard_isTree`), whereas empty vertex types carry `0` trees
   (`SimpleGraph.natCard_isTree_of_isEmpty`, `SimpleGraph.ncard_setOf_isTree_of_isEmpty`).
4. **Concrete separation and sharpness witnesses**: small-vertex evaluations on `Fin 2`, `Fin 3`,
   and `Fin 4` (including path and star degree sequences) together with non-vacuity and connected
   non-tree witnesses on `Fin 3`.

All public degree statements are phrased via `(T.neighborSet v).ncard` so that no
`[DecidableRel T.Adj]` or `[DecidableEq V]` assumptions leak into theorem signatures.

## Main declarations

- `SimpleGraph.attachLeaf`, `SimpleGraph.attachLeaf_def`, `SimpleGraph.attachLeaf_adj`,
  `SimpleGraph.induce_compl_singleton_attachLeaf`, `SimpleGraph.attachLeaf_induce_compl_singleton`
- `SimpleGraph.neighborSet_attachLeaf_self`, `SimpleGraph.neighborSet_attachLeaf_target`,
  `SimpleGraph.neighborSet_attachLeaf_of_ne`, `SimpleGraph.ncard_neighborSet_attachLeaf_self`,
  `SimpleGraph.ncard_neighborSet_attachLeaf_target`,
  `SimpleGraph.ncard_neighborSet_attachLeaf_of_ne`,
  `SimpleGraph.ncard_neighborSet_induce_compl_singleton_target`,
  `SimpleGraph.ncard_neighborSet_induce_compl_singleton_of_ne`
- `SimpleGraph.IsTree.attachLeaf`,
  `SimpleGraph.IsTree.induce_compl_singleton_of_neighborSet_eq_singleton`,
  `SimpleGraph.IsTree.induce_compl_singleton_of_ncard_neighborSet_eq_one`,
  `SimpleGraph.attachLeafTreeEquiv`, `SimpleGraph.IsTree.pos_ncard_neighborSet`,
  `SimpleGraph.IsTree.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one`
- `SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one`,
  `SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ`,
  `SimpleGraph.ncard_setOf_isTree_ncard_neighborSet_eq_succ`,
  `SimpleGraph.natCard_isTree_ncard_neighborSet_eq`,
  `SimpleGraph.ncard_setOf_isTree_ncard_neighborSet_eq`
- `SimpleGraph.natCard_isTree_of_isEmpty`, `SimpleGraph.ncard_setOf_isTree_of_isEmpty`,
  `SimpleGraph.natCard_isTree`, `SimpleGraph.ncard_setOf_isTree`,
  `SimpleGraph.fintypeCard_isTree`
- `SimpleGraph.ncard_setOf_isTree_fin_two`, `SimpleGraph.ncard_setOf_isTree_fin_three`,
  `SimpleGraph.ncard_setOf_isTree_fin_four`,
  `SimpleGraph.ncard_setOf_isTree_fin_four_path_degrees`,
  `SimpleGraph.ncard_setOf_isTree_fin_four_star_degrees`,
  `SimpleGraph.exists_isTree_fin_three`,
  `SimpleGraph.exists_connected_and_not_isTree_fin_three`
-/

@[expose] public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Leaf Attachment, Leaf Deletion, and the Tree Bijection -/

section LeafBijection

variable {V : Type*}

/-- Attach a vertex `u₀ : V` by a single edge `{u₀, w}` to a simple graph `G'` on the complement
`{x : V // x ≠ u₀}`, embedding `G'` via `Function.Embedding.subtype (· ≠ u₀)` and adjoining
`SimpleGraph.edge u₀ w`. -/
def attachLeaf (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) : SimpleGraph V :=
  G'.map (Function.Embedding.subtype (· ≠ u₀)) ⊔ SimpleGraph.edge u₀ w

/-- Definitional unfolding of `SimpleGraph.attachLeaf`. -/
theorem attachLeaf_def (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) :
    attachLeaf u₀ w G' = G'.map (Function.Embedding.subtype (· ≠ u₀)) ⊔ SimpleGraph.edge u₀ w :=
  rfl

@[simp, grind =]
theorem attachLeaf_adj (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) (x y : V) :
    (attachLeaf u₀ w G').Adj x y ↔
      (∃ (hx : x ≠ u₀) (hy : y ≠ u₀), G'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (s(x, y) = s(u₀, w) ∧ x ≠ y) := by
  rw [attachLeaf_def, sup_adj, map_adj, edge_adj, Sym2.eq_iff]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨a.property, b.property, hab⟩
  · rintro ⟨hx, hy, hab⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hab, rfl, rfl⟩

/-- Adjacency from the attached vertex `u₀` in `SimpleGraph.attachLeaf u₀ w G'`. -/
theorem attachLeaf_adj_left (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) (y : V) :
    (attachLeaf u₀ w G').Adj u₀ y ↔ y = w ∧ u₀ ≠ w := by
  rw [attachLeaf_adj]
  constructor
  · rintro (⟨hu, _, _⟩ | ⟨hs, hne⟩)
    · exact (hu rfl).elim
    · rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hne⟩
      · exact (hne rfl).elim
  · rintro ⟨rfl, hne⟩
    exact Or.inr ⟨rfl, hne⟩

/-- Adjacency into the attached vertex `u₀` in `SimpleGraph.attachLeaf u₀ w G'`. -/
theorem attachLeaf_adj_right (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) (x : V) :
    (attachLeaf u₀ w G').Adj x u₀ ↔ x = w ∧ x ≠ u₀ := by
  rw [adj_comm, attachLeaf_adj_left]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (h1 ▸ h2).symm⟩⟩

/-- Between two vertices of `{x : V // x ≠ u₀}`, `SimpleGraph.attachLeaf u₀ w G'` agrees with
`G'`. -/
theorem attachLeaf_adj_coe (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀})
    (x y : {x : V // x ≠ u₀}) :
    (attachLeaf u₀ w G').Adj x y ↔ G'.Adj x y := by
  rw [attachLeaf_adj]
  constructor
  · rintro (⟨_, _, hab⟩ | ⟨hs, _⟩)
    · exact hab
    · rcases Sym2.eq_iff.mp hs with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact (x.property hx).elim
      · exact (y.property hy).elim
  · intro hab
    exact Or.inl ⟨x.property, y.property, hab⟩

/-- Inducing `SimpleGraph.attachLeaf u₀ w G'` on `{u₀}ᶜ` recovers `G'`. -/
@[simp, grind =]
theorem induce_compl_singleton_attachLeaf (u₀ w : V) (G' : SimpleGraph {x : V // x ≠ u₀}) :
    (attachLeaf u₀ w G').induce {u₀}ᶜ = G' := by
  ext x y
  exact attachLeaf_adj_coe u₀ w G' x y

/-- Reattaching a vertex `u₀` whose open neighborhood in `G` is `{w}` to `G.induce {u₀}ᶜ`
recovers `G`. -/
theorem attachLeaf_induce_compl_singleton {u₀ w : V} {G : SimpleGraph V}
    (hu : G.neighborSet u₀ = {w}) :
    attachLeaf u₀ w (G.induce {u₀}ᶜ) = G := by
  let G' : SimpleGraph {z : V // z ≠ u₀} := G.induce {u₀}ᶜ
  change attachLeaf u₀ w G' = G
  have hadj_uw : G.Adj u₀ w := by
    rw [← mem_neighborSet, hu]
    exact Set.mem_singleton w
  have huw : u₀ ≠ w := hadj_uw.ne
  ext x y
  by_cases hx : x = u₀
  · rw [hx, attachLeaf_adj_left u₀ w G' y, ← mem_neighborSet, hu, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, huw⟩⟩
  · by_cases hy : y = u₀
    · rw [hy, attachLeaf_adj_right u₀ w G' x, adj_comm, ← mem_neighborSet, hu,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
    · exact attachLeaf_adj_coe u₀ w G' ⟨x, hx⟩ ⟨y, hy⟩

/-- When `w ≠ u₀`, the open neighborhood of `u₀` in `SimpleGraph.attachLeaf u₀ w G'` is `{w}`. -/
@[simp, grind =]
theorem neighborSet_attachLeaf_self {u₀ w : V} (hw : w ≠ u₀)
    (G' : SimpleGraph {x : V // x ≠ u₀}) :
    (attachLeaf u₀ w G').neighborSet u₀ = {w} := by
  ext y
  rw [mem_neighborSet, attachLeaf_adj_left, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hw.symm⟩⟩

/-- When `w ≠ u₀`, the open neighborhood of `w` in `SimpleGraph.attachLeaf u₀ w G'` adds `u₀` to
the image of `G'.neighborSet ⟨w, hw⟩`. -/
theorem neighborSet_attachLeaf_target {u₀ w : V} (hw : w ≠ u₀)
    (G' : SimpleGraph {x : V // x ≠ u₀}) :
    (attachLeaf u₀ w G').neighborSet w = Subtype.val '' G'.neighborSet ⟨w, hw⟩ ∪ {u₀} := by
  ext y
  rw [mem_neighborSet, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  by_cases hy : y = u₀
  · subst hy
    rw [attachLeaf_adj_right]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨rfl, hw⟩⟩
  · have hcoe := attachLeaf_adj_coe u₀ w G' ⟨w, hw⟩ ⟨y, hy⟩
    dsimp only at hcoe
    rw [hcoe]
    constructor
    · intro hadj
      exact Or.inl ⟨⟨y, hy⟩, hadj, rfl⟩
    · rintro (⟨z, hz, hzy⟩ | h)
      · exact (Subtype.ext hzy : z = ⟨y, hy⟩) ▸ hz
      · exact (hy h).elim

/-- At any vertex `x` distinct from `u₀` and `w`, `SimpleGraph.attachLeaf u₀ w G'` has the same
open neighborhood as `G'`. -/
theorem neighborSet_attachLeaf_of_ne {u₀ w : V} (G' : SimpleGraph {x : V // x ≠ u₀})
    {x : V} (hx₀ : x ≠ u₀) (hxw : x ≠ w) :
    (attachLeaf u₀ w G').neighborSet x = Subtype.val '' G'.neighborSet ⟨x, hx₀⟩ := by
  ext y
  rw [mem_neighborSet, Set.mem_image]
  by_cases hy : y = u₀
  · subst hy
    rw [attachLeaf_adj_right]
    exact ⟨fun h ↦ (hxw h.1).elim, fun ⟨z, _, hzy⟩ ↦ (z.property hzy).elim⟩
  · have hcoe := attachLeaf_adj_coe u₀ w G' ⟨x, hx₀⟩ ⟨y, hy⟩
    dsimp only at hcoe
    rw [hcoe]
    constructor
    · intro hadj
      exact ⟨⟨y, hy⟩, hadj, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact (Subtype.ext hzy : z = ⟨y, hy⟩) ▸ hz

/-- When `w ≠ u₀`, the attached leaf `u₀` has neighborhood cardinality `1`. -/
theorem ncard_neighborSet_attachLeaf_self {u₀ w : V} (hw : w ≠ u₀)
    (G' : SimpleGraph {x : V // x ≠ u₀}) :
    ((attachLeaf u₀ w G').neighborSet u₀).ncard = 1 := by
  rw [neighborSet_attachLeaf_self hw, Set.ncard_singleton]

/-- On a finite vertex type `V`, attaching leaf `u₀` to `w ≠ u₀` increases the neighborhood
cardinality of `w` by `1`. -/
theorem ncard_neighborSet_attachLeaf_target [Finite V] {u₀ w : V} (hw : w ≠ u₀)
    (G' : SimpleGraph {x : V // x ≠ u₀}) :
    ((attachLeaf u₀ w G').neighborSet w).ncard = (G'.neighborSet ⟨w, hw⟩).ncard + 1 := by
  rw [neighborSet_attachLeaf_target hw, Set.union_singleton,
    Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ Subtype.coe_injective]
  rintro ⟨z, _, hzu⟩
  exact z.property hzu

/-- Attaching leaf `u₀` to `w` leaves the neighborhood cardinality of every `x ∉ {u₀, w}`
unchanged. -/
theorem ncard_neighborSet_attachLeaf_of_ne {u₀ w : V} (G' : SimpleGraph {x : V // x ≠ u₀})
    {x : V} (hx₀ : x ≠ u₀) (hxw : x ≠ w) :
    ((attachLeaf u₀ w G').neighborSet x).ncard = (G'.neighborSet ⟨x, hx₀⟩).ncard := by
  rw [neighborSet_attachLeaf_of_ne G' hx₀ hxw,
    Set.ncard_image_of_injective _ Subtype.coe_injective]

/-- On a finite vertex type `V`, deleting a vertex `u₀` with `G.neighborSet u₀ = {w}` decreases
the neighborhood cardinality of `w` by `1`. -/
theorem ncard_neighborSet_induce_compl_singleton_target [Finite V] {u₀ w : V} {G : SimpleGraph V}
    (hw : w ≠ u₀) (hu : G.neighborSet u₀ = {w}) :
    ((G.induce {u₀}ᶜ).neighborSet ⟨w, hw⟩).ncard = (G.neighborSet w).ncard - 1 := by
  let G' : SimpleGraph {z : V // z ≠ u₀} := G.induce {u₀}ᶜ
  have hG : attachLeaf u₀ w G' = G := attachLeaf_induce_compl_singleton hu
  have hnc := ncard_neighborSet_attachLeaf_target hw G'
  rw [hG] at hnc
  exact (hnc ▸ Nat.add_sub_cancel _ 1).symm

/-- Deleting a vertex `u₀` with `G.neighborSet u₀ = {w}` leaves the neighborhood cardinality of
every `x : {x : V // x ≠ u₀}` with `(x : V) ≠ w` unchanged. -/
theorem ncard_neighborSet_induce_compl_singleton_of_ne {u₀ w : V} {G : SimpleGraph V}
    (hu : G.neighborSet u₀ = {w}) {x : {x : V // x ≠ u₀}} (hxw : (x : V) ≠ w) :
    ((G.induce {u₀}ᶜ).neighborSet x).ncard = (G.neighborSet x).ncard := by
  let G' : SimpleGraph {z : V // z ≠ u₀} := G.induce {u₀}ᶜ
  have hG : attachLeaf u₀ w G' = G := attachLeaf_induce_compl_singleton hu
  have hnc := ncard_neighborSet_attachLeaf_of_ne G' x.property hxw
  rw [hG] at hnc
  exact hnc.symm

private lemma isAcyclic_map_subtype_compl_singleton (u₀ : V)
    {G' : SimpleGraph {x : V // x ≠ u₀}} (hG' : G'.IsAcyclic) :
    (G'.map (Function.Embedding.subtype (· ≠ u₀))).IsAcyclic := by
  let f := Function.Embedding.subtype (fun x : V ↦ x ≠ u₀)
  have hnot_adj : ∀ y : V, ¬ (G'.map f).Adj u₀ y := by
    intro y hy
    rw [map_adj] at hy
    obtain ⟨a, _, _, hau, _⟩ := hy
    exact a.property hau
  have hsupp : ∀ {x y : V} (p : (G'.map f).Walk x y),
      x ≠ u₀ → ∀ z ∈ p.support, z ∈ ({u₀}ᶜ : Set V) := by
    intro x y p hx
    induction p with
    | nil =>
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hx
    | @cons a b c hab rest ih =>
      rw [map_adj] at hab
      obtain ⟨_, b', _, _, rfl⟩ := hab
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact ih b'.property z hz
  intro v c hc
  have hv : v ≠ u₀ := by
    intro hvu
    subst hvu
    exact hnot_adj _ (c.adj_snd hc.not_nil)
  have hc_ind : (c.induce {u₀}ᶜ (hsupp c hv)).IsCycle := by
    rw [← Walk.isCycle_map_iff_of_injective
      (f := (Embedding.induce (G := G'.map f) {u₀}ᶜ).toHom)
      (Embedding.induce (G := G'.map f) {u₀}ᶜ).injective, Walk.map_induce]
    exact hc
  have hind_eq : (G'.map f).induce {u₀}ᶜ = G' := by
    ext x y
    change (G'.map f).Adj x.val y.val ↔ G'.Adj x y
    rw [map_adj]
    exact ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ (Subtype.ext hax) ▸ (Subtype.ext hby) ▸ hab,
      fun hab ↦ ⟨x, y, hab, rfl, rfl⟩⟩
  have hacyc_ind : ((G'.map f).induce {u₀}ᶜ).IsAcyclic := hind_eq.symm ▸ hG'
  exact hacyc_ind (c.induce {u₀}ᶜ (hsupp c hv)) hc_ind

/-- Attaching a vertex `u₀` by a single edge `{u₀, w}` (`w ≠ u₀`) to a tree `T'` on
`{x : V // x ≠ u₀}` yields a tree on `V`. -/
theorem IsTree.attachLeaf {u₀ w : V} (hw : w ≠ u₀)
    {T' : SimpleGraph {x : V // x ≠ u₀}} (hT' : T'.IsTree) :
    (SimpleGraph.attachLeaf u₀ w T').IsTree := by
  let _ : Nonempty V := ⟨u₀⟩
  let hom : T' →g SimpleGraph.attachLeaf u₀ w T' :=
    { toFun := Subtype.val
      map_rel' := fun {_ _} h ↦ (attachLeaf_adj_coe u₀ w T' _ _).mpr h }
  have hadj_uw : (SimpleGraph.attachLeaf u₀ w T').Adj u₀ w :=
    (attachLeaf_adj_left u₀ w T' w).mpr ⟨rfl, hw.symm⟩
  have hreach_u₀ : ∀ x : V, (SimpleGraph.attachLeaf u₀ w T').Reachable u₀ x := by
    intro x
    rcases eq_or_ne x u₀ with rfl | hx
    · exact Reachable.refl x
    · exact hadj_uw.reachable.trans ((hT'.connected ⟨w, hw⟩ ⟨x, hx⟩).map hom)
  refine ⟨Connected.mk fun x y ↦ (hreach_u₀ x).symm.trans (hreach_u₀ y), ?_⟩
  rw [attachLeaf_def]
  refine (isAcyclic_map_subtype_compl_singleton u₀ hT'.isAcyclic).sup_edge_of_not_reachable ?_
  rintro ⟨p⟩
  cases p with
  | nil => exact hw rfl
  | cons hab _ =>
    rw [map_adj] at hab
    obtain ⟨a, _, _, hau, _⟩ := hab
    exact a.property hau

/-- Deleting a vertex `u` whose open neighborhood in a tree `T` is a singleton `{w}` yields a tree
on `{u}ᶜ`. -/
theorem IsTree.induce_compl_singleton_of_neighborSet_eq_singleton {T : SimpleGraph V}
    (hT : T.IsTree) {u w : V} (hu : T.neighborSet u = {w}) :
    (T.induce {u}ᶜ).IsTree := by
  have hfin : (T.neighborSet u).Finite := by
    rw [hu]
    exact Set.finite_singleton w
  let _ : Fintype (T.neighborSet u) := hfin.fintype
  have hdeg : T.degree u = 1 := by
    rw [← T.ncard_neighborSet u, hu, Set.ncard_singleton]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce {u}ᶜ⟩

/-- Deleting any vertex `u` of neighborhood cardinality `1` from a tree `T` yields a tree on
`{u}ᶜ`. -/
theorem IsTree.induce_compl_singleton_of_ncard_neighborSet_eq_one {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} (hu : (T.neighborSet u).ncard = 1) :
    (T.induce {u}ᶜ).IsTree := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hu
  exact hT.induce_compl_singleton_of_neighborSet_eq_singleton hw

/-- Explicit bijection between trees `T` on `V` in which `u₀` has unique neighbor `w` (`w ≠ u₀`)
and all trees `T'` on `{x : V // x ≠ u₀}`, given by `T ↦ T.induce {u₀}ᶜ` and
`T' ↦ SimpleGraph.attachLeaf u₀ w T'`. -/
def attachLeafTreeEquiv {u₀ w : V} (hw : w ≠ u₀) :
    {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w}} ≃
      {T' : SimpleGraph {x : V // x ≠ u₀} // T'.IsTree} where
  toFun T := ⟨T.val.induce {u₀}ᶜ,
    T.property.1.induce_compl_singleton_of_neighborSet_eq_singleton T.property.2⟩
  invFun T' := ⟨attachLeaf u₀ w T'.val, T'.property.attachLeaf hw,
    neighborSet_attachLeaf_self hw T'.val⟩
  left_inv T := Subtype.ext (attachLeaf_induce_compl_singleton T.property.2)
  right_inv T' := Subtype.ext (induce_compl_singleton_attachLeaf u₀ w T'.val)

/-- Definitional characterization of `SimpleGraph.attachLeafTreeEquiv`. -/
theorem attachLeafTreeEquiv_def {u₀ w : V} (hw : w ≠ u₀)
    (T : {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w}}) :
    attachLeafTreeEquiv hw T =
      ⟨T.val.induce {u₀}ᶜ,
        T.property.1.induce_compl_singleton_of_neighborSet_eq_singleton T.property.2⟩ :=
  rfl

@[simp, grind =]
theorem attachLeafTreeEquiv_apply_coe {u₀ w : V} (hw : w ≠ u₀)
    (T : {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w}}) :
    (attachLeafTreeEquiv hw T : SimpleGraph {x : V // x ≠ u₀}) = T.val.induce {u₀}ᶜ :=
  rfl

@[simp, grind =]
theorem attachLeafTreeEquiv_symm_apply_coe {u₀ w : V} (hw : w ≠ u₀)
    (T' : {T' : SimpleGraph {x : V // x ≠ u₀} // T'.IsTree}) :
    ((attachLeafTreeEquiv hw).symm T' : SimpleGraph V) = attachLeaf u₀ w T'.val :=
  rfl

/-- Every vertex of a tree on a finite nontrivial vertex type has positive neighborhood
cardinality. -/
theorem IsTree.pos_ncard_neighborSet [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    0 < (T.neighborSet v).ncard := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hadj⟩

/-- On a vertex type `V` with `3 ≤ Nat.card V`, the unique neighbor `w` of any leaf `u` in a tree
`T` satisfies `2 ≤ (T.neighborSet w).ncard`. -/
theorem IsTree.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Nat.card V) {u w : V}
    (hu : (T.neighborSet u).ncard = 1) (hadj : T.Adj u w) :
    2 ≤ (T.neighborSet w).ncard := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hu
  have hzw : w = z := by
    have hmem : w ∈ T.neighborSet u := hadj
    rw [hz, Set.mem_singleton_iff] at hmem
    exact hmem
  subst hzw
  have hwu : w ≠ u := hadj.ne'
  have hT' : (T.induce {u}ᶜ).IsTree :=
    hT.induce_compl_singleton_of_neighborSet_eq_singleton hz
  let _ : Unique {x : V // x = u} :=
    { default := ⟨u, rfl⟩
      uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
  have hcard_compl : 1 < Fintype.card ({u}ᶜ : Set V) := by
    change 1 < Fintype.card {x : V // x ≠ u}
    rw [Fintype.card_subtype_compl, @Fintype.card_unique {x : V // x = u} _ _,
      ← Nat.card_eq_fintype_card]
    omega
  have _ : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp hcard_compl
  have hpos := hT'.pos_ncard_neighborSet ⟨w, hwu⟩
  have hdec := ncard_neighborSet_induce_compl_singleton_target hwu hz
  omega

end LeafBijection

/-! ### 2. Moon's Multinomial Degree-Sequence Formula -/

section MoonFormula

/-- In any tree `T` on a finite nontrivial vertex type `V`, summing `(T.neighborSet v).ncard - 1`
over all `v : V` yields `Fintype.card V - 2`. -/
theorem IsTree.sum_ncard_neighborSet_sub_one {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∑ v : V, ((T.neighborSet v).ncard - 1) = Fintype.card V - 2 := by
  classical
  have hpos : ∀ v ∈ (Finset.univ : Finset V), 1 ≤ (T.neighborSet v).ncard :=
    fun v _ ↦ hT.pos_ncard_neighborSet v
  rw [Finset.sum_tsub_distrib Finset.univ hpos]
  have hsum_deg : ∑ v : V, (T.neighborSet v).ncard = 2 * T.edgeFinset.card := by
    simp_rw [T.ncard_neighborSet]
    exact T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  rw [hsum_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

private lemma natCard_isTree_ncard_neighborSet_eq_succ_base {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (f : V → ℕ) (hsum : ∑ v, f v = 0) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} =
      Nat.multinomial Finset.univ f := by
  classical
  have hf0 : ∀ v : V, f v = 0 := fun v ↦
    Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
  have hmult : Nat.multinomial Finset.univ f = 1 := by
    simp [Nat.multinomial, hf0]
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htop_tree : (⊤ : SimpleGraph V).IsTree := by
    refine ⟨connected_top, IsAcyclic.of_card_le_two ?_⟩
    rw [ENat.card_eq_coe_fintype_card, hcard]
    norm_num
  have htop_deg : ∀ v : V, ((⊤ : SimpleGraph V).neighborSet v).ncard = f v + 1 := by
    intro v
    rw [(⊤ : SimpleGraph V).ncard_neighborSet v, degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, hcard, hf0 v]
  have hunique : ∀ T : SimpleGraph V,
      T.IsTree → (∀ v, (T.neighborSet v).ncard = f v + 1) → T = ⊤ := by
    intro T hT _
    ext x y
    rw [top_adj]
    refine ⟨Adj.ne, fun hxy ↦ ?_⟩
    obtain ⟨z, hz⟩ : (T.neighborSet x).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (hT.pos_ncard_neighborSet x)
    have hzx : z ≠ x := (mem_neighborSet T x z).mp hz |>.ne'
    have huniv : ({x, y} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, hcard])
    have hzmem : z ∈ ({x, y} : Finset V) := huniv.symm ▸ Finset.mem_univ z
    rcases Finset.mem_insert.mp hzmem with rfl | hzy
    · exact (hzx rfl).elim
    · exact (Finset.mem_singleton.mp hzy) ▸ hz
  let instUnique :
      Unique {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} :=
    { default := ⟨⊤, htop_tree, htop_deg⟩
      uniq := fun ⟨T, hT, hf⟩ ↦ Subtype.ext (hunique T hT hf) }
  rw [Nat.card_unique, hmult]

private def attachLeafDegreeFiberEquiv {V : Type*} [Finite V]
    {u₀ : V} (f : V → ℕ) (hu₀ : f u₀ = 0) (w : {w : V // w ≠ u₀ ∧ 0 < f w})
    [DecidableEq {x : V // x ≠ u₀}] :
    {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w.val} ∧
      ∀ v, (T.neighborSet v).ncard = f v + 1} ≃
      {T' : SimpleGraph {x : V // x ≠ u₀} // T'.IsTree ∧
        ∀ x, (T'.neighborSet x).ncard =
          Function.update (fun x : {x : V // x ≠
            u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1) x + 1} := by
  let w' : {x : V // x ≠ u₀} := ⟨w.val, w.property.1⟩
  let fw := Function.update (fun x : {x : V // x ≠ u₀} ↦ f x.val) w' (f w.val - 1)
  have hfw_self : fw w' + 1 = f w.val := by
    dsimp only [fw]
    rw [Function.update_self]
    exact Nat.sub_add_cancel w.property.2
  have hdeg_iff : ∀ T' : SimpleGraph {x : V // x ≠ u₀},
      (∀ v : V, ((attachLeaf u₀ w.val T').neighborSet v).ncard = f v + 1) ↔
        ∀ x : {x : V // x ≠ u₀}, (T'.neighborSet x).ncard = fw x + 1 := by
    intro T'
    constructor
    · intro h x
      by_cases hxw : x = w'
      · subst hxw
        have hw1 := h w.val
        rw [ncard_neighborSet_attachLeaf_target w.property.1 T'] at hw1
        dsimp only [w'] at hfw_self ⊢
        omega
      · have hx1 := h x.val
        have hne_val : (x : V) ≠ w.val := fun heq ↦ hxw (Subtype.ext heq)
        rw [ncard_neighborSet_attachLeaf_of_ne T' x.property hne_val] at hx1
        have hupd : fw x = f x.val := Function.update_of_ne hxw _ _
        rw [hupd]
        exact hx1
    · intro h v
      by_cases hvu : v = u₀
      · subst hvu
        rw [ncard_neighborSet_attachLeaf_self w.property.1 T', hu₀]
      · by_cases hvw : v = w.val
        · subst hvw
          rw [ncard_neighborSet_attachLeaf_target w.property.1 T', h w', hfw_self]
        · rw [ncard_neighborSet_attachLeaf_of_ne T' hvu hvw, h ⟨v, hvu⟩]
          have hne_sub : (⟨v, hvu⟩ : {x : V // x ≠ u₀}) ≠ w' :=
            fun heq ↦ hvw (congrArg Subtype.val heq)
          have hupd : fw ⟨v, hvu⟩ = f v := Function.update_of_ne hne_sub _ _
          rw [hupd]
  exact
    { toFun := fun ⟨T, hT, hN, hf⟩ ↦
        ⟨T.induce {u₀}ᶜ, hT.induce_compl_singleton_of_neighborSet_eq_singleton hN,
          (hdeg_iff (T.induce {u₀}ᶜ)).mp (by
            have hG := attachLeaf_induce_compl_singleton hN
            intro v
            rw [hG]
            exact hf v)⟩
      invFun := fun ⟨T', hT', hf'⟩ ↦
        ⟨attachLeaf u₀ w.val T', hT'.attachLeaf w.property.1,
          neighborSet_attachLeaf_self w.property.1 T', (hdeg_iff T').mpr hf'⟩
      left_inv := fun ⟨T, _, hN, _⟩ ↦ Subtype.ext (attachLeaf_induce_compl_singleton hN)
      right_inv := fun ⟨T', _, _⟩ ↦ Subtype.ext (induce_compl_singleton_attachLeaf u₀ w.val T') }

private lemma sum_update_compl_singleton_pred {V : Type*} [Fintype V] [DecidableEq V]
    {u₀ : V} {f : V → ℕ} (hu₀ : f u₀ = 0) {m : ℕ} (hsum : ∑ v, f v = m + 1 - 2)
    (w : {w : V // w ≠ u₀ ∧ 0 < f w}) :
    ∑ x : {x : V // x ≠ u₀},
      Function.update (fun x : {x : V // x ≠ u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1) x =
        m - 2 := by
  let fw := Function.update (fun x : {x : V // x ≠
    u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1)
  have hsum_compl : ∑ x : {x : V // x ≠ u₀}, f x.val = m - 1 := by
    have htot : f u₀ + ∑ x ∈ Finset.univ.erase u₀, f x = ∑ v : V, f v :=
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ u₀)
    have hbij : ∑ x : {x : V // x ≠ u₀}, f x.val = ∑ x ∈ Finset.univ.erase u₀, f x :=
      Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, hu₀, zero_add, hsum] at htot
    omega
  let w' : {x : V // x ≠ u₀} := ⟨w.val, w.property.1⟩
  have hupd : fw w' + ∑ x ∈ Finset.univ.erase w', fw x = ∑ x, fw x :=
    Finset.add_sum_erase Finset.univ fw (Finset.mem_univ w')
  have horig : f w.val + ∑ x ∈ Finset.univ.erase w', f x.val = ∑ x : {x : V // x ≠ u₀}, f x.val :=
    Finset.add_sum_erase Finset.univ (fun x : {x : V // x ≠ u₀} ↦ f x.val) (Finset.mem_univ w')
  have herase_eq : ∑ x ∈ Finset.univ.erase w', fw x = ∑ x ∈ Finset.univ.erase w', f x.val :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
  have hfw_self : fw w' + 1 = f w.val := by
    dsimp only [fw]
    rw [Function.update_self]
    exact Nat.sub_add_cancel w.property.2
  change ∑ x, fw x = m - 2
  omega

private lemma prod_factorial_mul_sum_multinomial_update {V : Type*} [Fintype V] [DecidableEq V]
    {u₀ : V} {f : V → ℕ} (hu₀ : f u₀ = 0) {m : ℕ} (hm : 2 ≤ m)
    (hsum : ∑ v, f v = m + 1 - 2) :
    (∏ v : V, (f v)!) *
      ∑ w : {w : V // w ≠ u₀ ∧ 0 < f w},
        Nat.multinomial Finset.univ
          (Function.update (fun x : {x : V // x ≠
            u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1)) =
      (∏ v : V, (f v)!) * Nat.multinomial Finset.univ f := by
  let fw (w : {w : V // w ≠ u₀ ∧ 0 < f w}) :=
    Function.update (fun x : {x : V // x ≠ u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1)
  rw [Finset.mul_sum, Nat.multinomial_spec Finset.univ f, hsum]
  have hprod_compl : ∏ v : V, (f v)! = ∏ x : {x : V // x ≠ u₀}, (f x.val)! := by
    have h1 : (f u₀)! * ∏ v ∈ Finset.univ.erase u₀, (f v)! = ∏ v : V, (f v)! :=
      Finset.mul_prod_erase Finset.univ (fun v ↦ (f v)!) (Finset.mem_univ u₀)
    rw [hu₀, Nat.factorial_zero, one_mul] at h1
    rw [← h1]
    exact Finset.prod_bij (fun (x : {x : V // x ≠ u₀}) _ ↦ x.val)
      (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl) |>.symm
  have hterm : ∀ w : {w : V // w ≠ u₀ ∧ 0 < f w},
      (∏ v : V, (f v)!) * Nat.multinomial Finset.univ (fw w) = f w.val * (m - 2)! := by
    intro w
    let w' : {x : V // x ≠ u₀} := ⟨w.val, w.property.1⟩
    have hfac_split : ∏ x : {x : V // x ≠ u₀}, (f x.val)! =
        f w.val * ∏ x : {x : V // x ≠ u₀}, (fw w x)! := by
      have hp1 : (f w'.val)! * ∏ x ∈ Finset.univ.erase w', (f x.val)! =
          ∏ x : {x : V // x ≠ u₀}, (f x.val)! :=
        Finset.mul_prod_erase Finset.univ (fun x : {x : V // x ≠ u₀} ↦ (f x.val)!)
          (Finset.mem_univ w')
      have hp2 : (fw w w')! * ∏ x ∈ Finset.univ.erase w', (fw w x)! =
          ∏ x : {x : V // x ≠ u₀}, (fw w x)! :=
        Finset.mul_prod_erase Finset.univ (fun x : {x : V // x ≠ u₀} ↦ (fw w x)!)
          (Finset.mem_univ w')
      have herase : ∏ x ∈ Finset.univ.erase w', (fw w x)! =
          ∏ x ∈ Finset.univ.erase w', (f x.val)! :=
        Finset.prod_congr rfl fun x hx ↦
          congrArg Nat.factorial (Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _)
      have hfw_fac : (f w.val)! = f w.val * (fw w w')! := by
        have hupd : fw w w' = f w.val - 1 := Function.update_self w' _ _
        have hw_eq : f w.val = (f w.val - 1) + 1 := (Nat.sub_add_cancel w.property.2).symm
        rw [hupd]
        conv_lhs => rw [hw_eq, Nat.factorial_succ, ← hw_eq]
      rw [← hp1, ← hp2, herase, show f w'.val = f w.val from rfl, hfw_fac, mul_assoc]
    rw [hprod_compl, hfac_split, mul_assoc,
      Nat.multinomial_spec Finset.univ (fw w), sum_update_compl_singleton_pred hu₀ hsum w]
  change ∑ w : {w : V // w ≠ u₀ ∧ 0 < f w},
      (∏ v : V, (f v)!) * Nat.multinomial Finset.univ (fw w) = _
  simp_rw [hterm]
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : V ↦ w ≠ u₀ ∧ 0 < f w)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun w ↦ f w * (m - 2)!)]
  have hsub : ∑ v ∈ Finset.univ.filter (fun w : V ↦ w ≠ u₀ ∧ 0 < f w), f v * (m - 2)! =
      ∑ v : V, f v * (m - 2)! := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
    rw [Finset.mem_filter] at hv
    have hfv0 : f v = 0 := by
      by_cases hvu : v = u₀
      · exact hvu ▸ hu₀
      · have : ¬ (0 < f v) := fun hp ↦ hv ⟨Finset.mem_univ v, hvu, hp⟩
        omega
    rw [hfv0, zero_mul]
  rw [hsub, ← Finset.sum_mul, hsum, show m + 1 - 2 = (m - 2) + 1 by omega, Nat.factorial_succ]

private lemma natCard_isTree_ncard_neighborSet_eq_succ_of_sum :
    ∀ (n : ℕ) (_ : 2 ≤ n) {V : Type*} [Fintype V] (_ : Fintype.card V = n)
      (f : V → ℕ) (_ : ∑ v, f v = n - 2),
      Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} =
        Nat.multinomial Finset.univ f := by
  refine Nat.le_induction ?_ ?_
  · intro V _ hcard f hsum
    exact natCard_isTree_ncard_neighborSet_eq_succ_base hcard f hsum
  · intro m hm ih V _ hcard f hsum
    classical
    have hex_zero : ∃ u₀ : V, f u₀ = 0 := by
      by_contra! hpos
      have hle : ∑ _v : V, 1 ≤ ∑ v : V, f v :=
        Finset.sum_le_sum fun v _ ↦ Nat.pos_of_ne_zero (hpos v)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard, hsum] at hle
      omega
    obtain ⟨u₀, hu₀⟩ := hex_zero
    let Cand := {w : V // w ≠ u₀ ∧ 0 < f w}
    let Target := {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1}
    let Fiber (w : Cand) :=
      {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w.val} ∧
        ∀ v, (T.neighborSet v).ncard = f v + 1}
    have hsplit : (Σ w : Cand, Fiber w) ≃ Target := by
      refine Equiv.ofBijective (fun p ↦ ⟨p.2.val, p.2.property.1, p.2.property.2.2⟩) ⟨?_, ?_⟩
      · rintro ⟨w₁, T₁, _, hN₁, _⟩ ⟨w₂, T₂, _, hN₂, _⟩ heq
        have hTeq : T₁ = T₂ := congrArg Subtype.val heq
        subst hTeq
        have hweq : w₁ = w₂ := Subtype.ext (Set.singleton_eq_singleton_iff.mp (hN₁.symm.trans hN₂))
        subst hweq
        rfl
      · rintro ⟨T, hT, hf⟩
        have hnc1 : (T.neighborSet u₀).ncard = 1 := by rw [hf u₀, hu₀]
        obtain ⟨w, hNw⟩ := Set.ncard_eq_one.mp hnc1
        have hadj : T.Adj u₀ w := by
          rw [← mem_neighborSet, hNw]
          exact Set.mem_singleton w
        have hcard3 : 3 ≤ Nat.card V := by
          rw [Nat.card_eq_fintype_card, hcard]
          omega
        have h2le := hT.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one hcard3 hnc1 hadj
        have hfw : 0 < f w := by
          have := hf w
          omega
        exact ⟨⟨⟨w, hadj.ne', hfw⟩, ⟨T, hT, hNw, hf⟩⟩, rfl⟩
    let _ : Unique {x : V // x = u₀} :=
      { default := ⟨u₀, rfl⟩
        uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
    have hcard_compl : Fintype.card {x : V // x ≠ u₀} = m := by
      rw [Fintype.card_subtype_compl, @Fintype.card_unique {x : V // x = u₀} _ _, hcard]
      omega
    have htot_card : Nat.card Target =
        ∑ w : Cand, Nat.multinomial Finset.univ
          (Function.update (fun x : {x : V // x ≠
            u₀} ↦ f x.val) ⟨w.val, w.property.1⟩ (f w.val - 1)) := by
      rw [← Nat.card_congr hsplit, Nat.card_sigma]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Nat.card_congr (attachLeafDegreeFiberEquiv f hu₀ w),
        ih hcard_compl _ (sum_update_compl_singleton_pred hu₀ hsum w)]
    have hprod_pos : 0 < ∏ v : V, (f v)! :=
      Finset.prod_pos fun v _ ↦ Nat.factorial_pos (f v)
    refine Nat.eq_of_mul_eq_mul_left hprod_pos ?_
    rw [htot_card]
    exact prod_factorial_mul_sum_multinomial_update hu₀ hm hsum

/-- **Moon's multinomial degree-sequence formula (`Nat.card` form).** On a finite vertex type `V`
with `2 ≤ Fintype.card V`, for any `f : V → ℕ`, the number of labeled trees `T` on `V` satisfying
`(T.neighborSet v).ncard = f v + 1` for all `v : V` equals `Nat.multinomial Finset.univ f` when
`∑ v, f v = Fintype.card V - 2`, and `0` otherwise. -/
theorem natCard_isTree_ncard_neighborSet_eq_succ {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (f : V → ℕ) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} =
      if ∑ v, f v = Fintype.card V - 2 then Nat.multinomial Finset.univ f else 0 := by
  split_ifs with hsum
  · exact natCard_isTree_ncard_neighborSet_eq_succ_of_sum (Fintype.card V) hV rfl f hsum
  · have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have _ : IsEmpty {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} :=
      ⟨fun ⟨T, hT, hf⟩ ↦ hsum <| by
        have htree_sum := hT.sum_ncard_neighborSet_sub_one
        have hcongr : ∑ v : V, ((T.neighborSet v).ncard - 1) = ∑ v : V, f v :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hf v]; rfl
        exact hcongr ▸ htree_sum⟩
    exact Nat.card_of_isEmpty

/-- **Moon's multinomial degree-sequence formula (`Set.ncard` shifted form).** -/
theorem ncard_setOf_isTree_ncard_neighborSet_eq_succ {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (f : V → ℕ) :
    {T : SimpleGraph V | T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1}.ncard =
      if ∑ v, f v = Fintype.card V - 2 then Nat.multinomial Finset.univ f else 0 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_ncard_neighborSet_eq_succ hV f

/-- **Moon's multinomial degree-sequence formula (`Nat.card` prescribed-degree form).** On a finite
vertex type `V` with `2 ≤ Fintype.card V`, for any degree assignment `d : V → ℕ`, the number of
labeled trees `T` on `V` with `(T.neighborSet v).ncard = d v` for all `v : V` equals
`Nat.multinomial Finset.univ (fun v ↦ d v - 1)` when `1 ≤ d v` for all `v` and
`∑ v, (d v - 1) = Fintype.card V - 2`, and `0` otherwise. -/
theorem natCard_isTree_ncard_neighborSet_eq {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (d : V → ℕ) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} =
      if (∀ v, 1 ≤ d v) ∧ ∑ v, (d v - 1) = Fintype.card V - 2 then
        Nat.multinomial Finset.univ (fun v ↦ d v - 1)
      else 0 := by
  by_cases hd : ∀ v, 1 ≤ d v
  · have heq : {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} ≃
        {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = (d v - 1) + 1} :=
      Equiv.subtypeEquivRight fun T ↦ and_congr_right fun _ ↦
        forall_congr' fun v ↦ by rw [Nat.sub_add_cancel (hd v)]
    rw [Nat.card_congr heq, natCard_isTree_ncard_neighborSet_eq_succ hV (fun v ↦ d v - 1)]
    simp [hd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hd h.1).elim)]
    push Not at hd
    obtain ⟨v₀, hv₀⟩ := hd
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have _ : IsEmpty {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} :=
      ⟨fun ⟨T, hT, hTd⟩ ↦ by
        have hpos := hT.pos_ncard_neighborSet v₀
        have h0 := hTd v₀
        omega⟩
    exact Nat.card_of_isEmpty

/-- **Moon's multinomial degree-sequence formula (`Set.ncard` prescribed-degree form).** On a
finite vertex type `V` with `2 ≤ Fintype.card V`, for any `d : V → ℕ`, the set of labeled trees
`T` on `V` satisfying `(T.neighborSet v).ncard = d v` for all `v : V` has cardinality
`Nat.multinomial Finset.univ (fun v ↦ d v - 1)` when `∀ v, 1 ≤ d v` and
`∑ v, (d v - 1) = Fintype.card V - 2`, and `0` otherwise. -/
theorem ncard_setOf_isTree_ncard_neighborSet_eq {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (d : V → ℕ) :
    {T : SimpleGraph V | T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v}.ncard =
      if (∀ v, 1 ≤ d v) ∧ ∑ v, (d v - 1) = Fintype.card V - 2 then
        Nat.multinomial Finset.univ (fun v ↦ d v - 1)
      else 0 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_ncard_neighborSet_eq hV d

end MoonFormula

/-! ### 3. Cayley's Labeled Tree Formula -/

section CayleyFormula

/-- On an empty vertex type `V`, there are `0` trees (`Nat.card` form). -/
@[simp]
theorem natCard_isTree_of_isEmpty (V : Type*) [IsEmpty V] :
    Nat.card {T : SimpleGraph V // T.IsTree} = 0 := by
  have _ : IsEmpty {T : SimpleGraph V // T.IsTree} :=
    ⟨fun ⟨_, hT⟩ ↦ isEmpty_iff.mp ‹IsEmpty V› hT.connected.nonempty.some⟩
  exact Nat.card_of_isEmpty

/-- On an empty vertex type `V`, there are `0` trees (`Set.ncard` form). -/
@[simp]
theorem ncard_setOf_isTree_of_isEmpty (V : Type*) [IsEmpty V] :
    {T : SimpleGraph V | T.IsTree}.ncard = 0 := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree_of_isEmpty V

/-- **Cayley's labeled tree formula (`Nat.card` form).** For every finite nonempty vertex type `V`
of cardinality `n = Nat.card V`, the number of labeled trees on `V` is `n ^ (n - 2)`. -/
theorem natCard_isTree (V : Type*) [Finite V] [Nonempty V] :
    Nat.card {T : SimpleGraph V // T.IsTree} = (Nat.card V) ^ (Nat.card V - 2) := by
  let _ := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card (α := V)]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  by_cases h1 : Fintype.card V = 1
  · have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let instUnique : Unique {T : SimpleGraph V // T.IsTree} :=
      { default := ⟨⊥, IsTree.of_subsingleton⟩
        uniq := fun ⟨T, _⟩ ↦ Subtype.ext <| by
          ext x y
          simp [Subsingleton.elim x y] }
    rw [Nat.card_unique, h1]
    rfl
  · have hV2 : 2 ≤ Fintype.card V := by omega
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let Anti := ↥(Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2))
    let degMap : {T : SimpleGraph V // T.IsTree} → Anti :=
      fun ⟨T, hT⟩ ↦ ⟨fun v ↦ (T.neighborSet v).ncard - 1,
        Finset.mem_piAntidiag.mpr ⟨hT.sum_ncard_neighborSet_sub_one,
          fun v _ ↦ Finset.mem_univ v⟩⟩
    have hfib : ∀ f : Anti,
        {T : {T : SimpleGraph V // T.IsTree} // degMap T = f} ≃
          {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f.val v + 1} := by
      intro f
      exact
        { toFun := fun ⟨⟨T, hT⟩, hmap⟩ ↦ ⟨T, hT, fun v ↦ by
            have hv : (T.neighborSet v).ncard - 1 = f.val v :=
              congrFun (congrArg Subtype.val hmap) v
            have hpos_v := hT.pos_ncard_neighborSet v
            omega⟩
          invFun := fun ⟨T, hT, hf⟩ ↦ ⟨⟨T, hT⟩, Subtype.ext <| funext fun v ↦ by
            dsimp only [degMap]
            rw [hf v]
            rfl⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv degMap), Nat.card_sigma]
    have hfib_card : ∀ f : Anti,
        Nat.card {T : {T : SimpleGraph V // T.IsTree} // degMap T = f} =
          Nat.multinomial Finset.univ f.val := by
      intro f
      rw [Nat.card_congr (hfib f), natCard_isTree_ncard_neighborSet_eq_succ hV2 f.val,
        ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_piAntidiag.mp f.property).1).elim)]
    simp_rw [hfib_card]
    rw [Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2))
      (fun f ↦ Nat.multinomial Finset.univ f)]
    have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset V)
      (fun _ : V ↦ (1 : ℕ)) (Fintype.card V - 2)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_pow,
      Finset.prod_const_one] at hmult
    exact hmult.symm

/-- **Cayley's labeled tree formula (`Set.ncard` form).** For every finite nonempty vertex type `V`
of cardinality `n = Nat.card V`, `{T : SimpleGraph V | T.IsTree}.ncard = n ^ (n - 2)`. -/
theorem ncard_setOf_isTree (V : Type*) [Finite V] [Nonempty V] :
    {T : SimpleGraph V | T.IsTree}.ncard = (Nat.card V) ^ (Nat.card V - 2) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_isTree V

/-- **Cayley's labeled tree formula (`Fintype.card` form).** -/
theorem fintypeCard_isTree (V : Type*) [Fintype V] [Nonempty V]
    [Fintype {T : SimpleGraph V // T.IsTree}] :
    Fintype.card {T : SimpleGraph V // T.IsTree} = (Fintype.card V) ^ (Fintype.card V - 2) := by
  rw [← Nat.card_eq_fintype_card (α := {T : SimpleGraph V // T.IsTree}), natCard_isTree V,
    Nat.card_eq_fintype_card]

end CayleyFormula

/-! ### 4. Concrete Separation and Sharpness Witnesses -/

section Witnesses

/-- On `Fin 2`, there is `2 ^ 0 = 1` labeled tree (`K₂`). -/
theorem ncard_setOf_isTree_fin_two : {T : SimpleGraph (Fin 2) | T.IsTree}.ncard = 1 := by
  rw [ncard_setOf_isTree, Nat.card_fin]
  norm_num

/-- On `Fin 3`, there are `3 ^ 1 = 3` labeled trees (the three labeled `3`-vertex paths). -/
theorem ncard_setOf_isTree_fin_three : {T : SimpleGraph (Fin 3) | T.IsTree}.ncard = 3 := by
  rw [ncard_setOf_isTree, Nat.card_fin]
  norm_num

/-- On `Fin 4`, there are `4 ^ 2 = 16` labeled trees (`12` labeled paths and `4` labeled stars). -/
theorem ncard_setOf_isTree_fin_four : {T : SimpleGraph (Fin 4) | T.IsTree}.ncard = 16 := by
  rw [ncard_setOf_isTree, Nat.card_fin]
  norm_num

/-- Moon's formula on `Fin 4` for the path degree tuple `![1, 1, 2, 2]` gives
`2! / (0! 0! 1! 1!) = 2` labeled trees. -/
theorem ncard_setOf_isTree_fin_four_path_degrees :
    {T : SimpleGraph (Fin 4) | T.IsTree ∧
      ∀ v, (T.neighborSet v).ncard = ![1, 1, 2, 2] v}.ncard = 2 := by
  rw [ncard_setOf_isTree_ncard_neighborSet_eq (by simp)]
  have hcond : (∀ v : Fin 4, 1 ≤ ![1, 1, 2, 2] v) ∧
      ∑ v : Fin 4, (![1, 1, 2, 2] v - 1) = Fintype.card (Fin 4) - 2 := by
    refine ⟨fun v ↦ by fin_cases v <;> decide, ?_⟩
    rw [Fin.sum_univ_four, Fintype.card_fin]
    decide
  split_ifs
  rw [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four]
  decide

/-- Moon's formula on `Fin 4` for the star degree tuple `![1, 1, 1, 3]` gives
`2! / (0! 0! 0! 2!) = 1` labeled tree. -/
theorem ncard_setOf_isTree_fin_four_star_degrees :
    {T : SimpleGraph (Fin 4) | T.IsTree ∧
      ∀ v, (T.neighborSet v).ncard = ![1, 1, 1, 3] v}.ncard = 1 := by
  rw [ncard_setOf_isTree_ncard_neighborSet_eq (by simp)]
  have hcond : (∀ v : Fin 4, 1 ≤ ![1, 1, 1, 3] v) ∧
      ∑ v : Fin 4, (![1, 1, 1, 3] v - 1) = Fintype.card (Fin 4) - 2 := by
    refine ⟨fun v ↦ by fin_cases v <;> decide, ?_⟩
    rw [Fin.sum_univ_four, Fintype.card_fin]
    decide
  split_ifs
  rw [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four]
  decide

/-- Non-vacuity witness on `[Nontrivial (Fin 3)]`: `pathGraph 3` is a tree on `Fin 3`. -/
theorem exists_isTree_fin_three : ∃ T : SimpleGraph (Fin 3), T.IsTree :=
  ⟨pathGraph 3, isTree_pathGraph_add_one 2⟩

/-- Separation witness on `[Nontrivial (Fin 3)]`: the complete graph `K₃` (`⊤`) on `Fin 3` is
connected yet fails to be a tree. -/
theorem exists_connected_and_not_isTree_fin_three :
    ∃ G : SimpleGraph (Fin 3), G.Connected ∧ ¬ G.IsTree := by
  refine ⟨⊤, connected_top, fun hT ↦ ?_⟩
  have hedge := hT.card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hedge
  norm_num at hedge

end Witnesses

end SimpleGraph
