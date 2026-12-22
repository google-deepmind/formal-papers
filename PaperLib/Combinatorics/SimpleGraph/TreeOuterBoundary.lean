module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.GraphMinor.PlanarAccessBond
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Percolation.Isoperimetry
public import PaperLib.Probability.RandomWalk.TreeRegeneration.RegularTree

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer Vertex Boundaries, Subtree Embeddings, and Regular-Tree Balls

Paper-independent theory of outer vertex boundaries of subsets and finite connected domains in
simple graphs and trees, finite tree embeddings into locally finite `d`-regular trees, leaf
deletion characterizations, the regular-tree outer-boundary cardinality identity, and exact
sphere and ball cardinalities for regular trees on canonical `SimpleGraph` carriers.

## Main declarations

- **Outer and inner vertex boundaries**: `SimpleGraph.outerBoundary`,
  `SimpleGraph.outerBoundary_def`, `SimpleGraph.mem_outerBoundary_iff`,
  `SimpleGraph.disjoint_outerBoundary`, `SimpleGraph.outerBoundary_empty`,
  `SimpleGraph.Iso.image_outerBoundary`, `SimpleGraph.finite_outerBoundary_of_finite`,
  `SimpleGraph.mem_innerBoundary_iff`, `SimpleGraph.innerBoundary_subset`,
  `SimpleGraph.finite_innerBoundary_of_finite`,
  `SimpleGraph.mem_innerBoundary_iff_induce_degree_lt`,
  `SimpleGraph.Iso.image_innerBoundary`.
- **Tree outer-boundary properties**: `SimpleGraph.IsTree.outerBoundary_existsUnique_adj`,
  `SimpleGraph.IsTree.isIndepSet_outerBoundary`,
  `SimpleGraph.IsTree.edgeBoundarySetEquivOuterBoundary`,
  `SimpleGraph.IsTree.ncard_edgeBoundarySet_eq_ncard_outerBoundary`.
- **Leaves and leaf deletion in induced subtrees**:
  `SimpleGraph.IsTree.two_le_ncard_leafSet_of_induce`,
  `SimpleGraph.IsTree.isLeaf_induce_iff_connected_sdiff`.
- **Finite tree embeddings and outer-boundary identity**:
  `SimpleGraph.IsTree.exists_embedding_of_degree_le`,
  `SimpleGraph.IsTree.exists_embedding_regularTree`,
  `SimpleGraph.IsTree.infinite_of_isRegularOfDegree`,
  `SimpleGraph.IsTree.ncard_outerBoundary_eq_sum_sub_degree`,
  `SimpleGraph.IsTree.ncard_outerBoundary_of_isRegularOfDegree`.
- **Regular-tree metric balls and spheres**:
  `SimpleGraph.IsTree.connected_induce_metricBall`,
  `SimpleGraph.IsTree.innerBoundary_metricBall_eq_metricSphere`,
  `SimpleGraph.IsTree.ncard_metricSphere_of_isRegularOfDegree`,
  `SimpleGraph.IsTree.ncard_metricBall_of_isRegularOfDegree`.

## References

* Marc Troyanov, *The Isoperimetric Problem in Regular Trees*, arXiv:2604.18769 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Outer and Inner Vertex Boundaries -/

section VertexBoundaries

variable {V W : Type*}

/-- The **outer vertex boundary** of a vertex subset `A : Set V` in `G : SimpleGraph V`:
vertices outside `A` adjacent in `G` to at least one vertex in `A`. -/
@[expose] def outerBoundary (G : SimpleGraph V) (A : Set V) : Set V :=
  {y ∈ Aᶜ | ∃ x ∈ A, G.Adj x y}

/-- Definitional expansion of `SimpleGraph.outerBoundary`. -/
theorem outerBoundary_def (G : SimpleGraph V) (A : Set V) :
    G.outerBoundary A = {y ∈ Aᶜ | ∃ x ∈ A, G.Adj x y} := rfl

/-- Membership characterization for `SimpleGraph.outerBoundary`. -/
@[simp, grind =]
theorem mem_outerBoundary_iff {G : SimpleGraph V} {A : Set V} {y : V} :
    y ∈ G.outerBoundary A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := Iff.rfl

/-- A vertex subset and its outer boundary are disjoint. -/
theorem disjoint_outerBoundary (G : SimpleGraph V) (A : Set V) :
    Disjoint A (G.outerBoundary A) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hy.1 hx

/-- The outer boundary of the empty set is empty. -/
@[simp]
theorem outerBoundary_empty (G : SimpleGraph V) : G.outerBoundary ∅ = ∅ := by
  ext y; simp

/-- Graph isomorphisms commute with `SimpleGraph.outerBoundary`. -/
theorem Iso.image_outerBoundary {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Set V) : e '' G.outerBoundary A = H.outerBoundary (e '' A) := by
  ext w
  simp only [Set.mem_image, mem_outerBoundary_iff]
  constructor
  · rintro ⟨y, ⟨hyA, x, hxA, hxy⟩, rfl⟩
    exact ⟨fun ⟨z, hzA, hze⟩ ↦ hyA (e.injective hze ▸ hzA),
      e x, ⟨x, hxA, rfl⟩, e.map_adj_iff.mpr hxy⟩
  · rintro ⟨hw, u, ⟨x, hxA, rfl⟩, hxu⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩,
      x, hxA, ?_⟩, e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using hxu)

/-- In a locally finite graph, the outer boundary of a finite set is finite. -/
theorem finite_outerBoundary_of_finite (G : SimpleGraph V) [G.LocallyFinite] {A : Set V}
    (hA : A.Finite) : (G.outerBoundary A).Finite := by
  refine (hA.biUnion fun x _ ↦ Set.toFinite (G.neighborSet x)).subset ?_
  rintro y ⟨_, x, hxA, hxy⟩
  exact Set.mem_biUnion hxA hxy

/-- Membership characterization for `SimpleGraph.innerBoundary`. -/
theorem mem_innerBoundary_iff {G : SimpleGraph V} {A : Set V} {x : V} :
    x ∈ G.innerBoundary A ↔ x ∈ A ∧ ∃ y ∉ A, G.Adj x y := Iff.rfl

/-- The inner boundary of `A` is a subset of `A`. -/
theorem innerBoundary_subset (G : SimpleGraph V) (A : Set V) : G.innerBoundary A ⊆ A :=
  fun _ hx ↦ hx.1

/-- The inner boundary of a finite set is finite. -/
theorem finite_innerBoundary_of_finite (G : SimpleGraph V) {A : Set V} (hA : A.Finite) :
    (G.innerBoundary A).Finite :=
  hA.subset (G.innerBoundary_subset A)

/-- Graph isomorphisms commute with `SimpleGraph.innerBoundary`. -/
theorem Iso.image_innerBoundary {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Set V) : e '' G.innerBoundary A = H.innerBoundary (e '' A) := by
  ext w
  simp only [Set.mem_image, mem_innerBoundary_iff]
  constructor
  · rintro ⟨x, ⟨hxA, y, hyA, hxy⟩, rfl⟩
    exact ⟨⟨x, hxA, rfl⟩, e y, fun ⟨z, hzA, hze⟩ ↦ hyA (e.injective hze ▸ hzA),
      e.map_adj_iff.mpr hxy⟩
  · rintro ⟨⟨x, hxA, rfl⟩, v, hvA, hxv⟩
    refine ⟨x, ⟨hxA, e.symm v, fun hmem ↦ hvA ⟨e.symm v, hmem, e.apply_symm_apply v⟩, ?_⟩, rfl⟩
    exact e.map_adj_iff.mp (by simpa using hxv)

/-- In a locally finite graph, `x ∈ A` lies in `G.innerBoundary A` if and only if its degree in
`G.induce A` is strictly less than its degree in `G`. -/
theorem mem_innerBoundary_iff_induce_degree_lt (G : SimpleGraph V) [G.LocallyFinite]
    {A : Set V} {x : V} (hx : x ∈ A) [Fintype ((G.induce A).neighborSet ⟨x, hx⟩)] :
    x ∈ G.innerBoundary A ↔ (G.induce A).degree ⟨x, hx⟩ < G.degree x := by
  classical
  have hinj : Function.Injective (fun u : (G.induce A).neighborSet ⟨x, hx⟩ ↦
      (⟨u.val.val, u.property⟩ : G.neighborSet x)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet x ↦ (z : V)) h))
  rw [mem_innerBoundary_iff]
  constructor
  · rintro ⟨_, y, hyA, hxy⟩
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    refine Fintype.card_lt_of_injective_of_notMem _ hinj (b := ⟨y, hxy⟩) ?_
    rintro ⟨u, hu⟩
    have hu' : u.val.val = y := congrArg (fun z : G.neighborSet x ↦ (z : V)) hu
    exact hyA (hu' ▸ u.val.property)
  · intro hlt
    refine ⟨hx, ?_⟩
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective (fun u : (G.induce A).neighborSet ⟨x, hx⟩ ↦
        (⟨u.val.val, u.property⟩ : G.neighborSet x)) := by
      rintro ⟨y, hxy⟩
      have hyA : y ∈ A := by
        by_contra hyAc
        exact hno y hyAc hxy
      exact ⟨⟨⟨y, hyA⟩, hxy⟩, rfl⟩
    have heq : (G.induce A).degree ⟨x, hx⟩ = G.degree x := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      exact Fintype.card_of_bijective ⟨hinj, hsurj⟩
    omega

end VertexBoundaries

/-! ### 2. Outer Boundary and Leaf Deletion in Trees -/

section TreeDomains

variable {V W : Type*}

private theorem induce_walk_to_ambient {T : SimpleGraph V} {D : Set V} {u v : D}
    (p : (T.induce D).Walk u v) :
    ∃ q : T.Walk u.val v.val, q.length = p.length ∧ (p.IsPath → q.IsPath) ∧
      ∀ w ∈ q.support, w ∈ D := by
  let f : T.induce D ↪g T := Embedding.induce D
  have hmem : ∀ w ∈ (p.map f.toHom).support, w ∈ D := fun w hw ↦ by
    rw [Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨a, _, rfl⟩
    exact a.property
  exact ⟨p.map f.toHom, p.length_map f.toHom, fun hp ↦ hp.map f.injective, hmem⟩

/-- In a tree `T`, every vertex in the outer boundary of a connected subset `D` has a unique
neighbor in `D`. -/
theorem IsTree.outerBoundary_existsUnique_adj {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hconn : (T.induce D).Connected) {x : V} (hx : x ∈ T.outerBoundary D) :
    ∃! y : V, y ∈ D ∧ T.Adj x y := by
  rcases hx with ⟨hxD, y, hyD, hyx⟩
  refine ⟨y, ⟨hyD, hyx.symm⟩, fun z ⟨hzD, hxz⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hconn ⟨y, hyD⟩ ⟨z, hzD⟩).exists_isPath
  obtain ⟨q, _, hq_path, hq_supp⟩ := induce_walk_to_ambient p
  have hpath1 : (Walk.cons hxz .nil : T.Walk x z).IsPath := by
    simp only [Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_nil, List.mem_singleton,
      true_and]
    exact T.ne_of_adj hxz
  have hpath2 : (Walk.cons hyx.symm q : T.Walk x z).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq_path hp, fun hmem ↦ hxD (hq_supp x hmem)⟩
  have heq : (⟨_, hpath1⟩ : T.Path x z) = ⟨_, hpath2⟩ :=
    (hT.isAcyclic.subsingleton_path x z).elim _ _
  have hlen_eq := congrArg (fun r : T.Path x z ↦ r.val.length) heq
  simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
  have hq0 : q.length = 0 := by omega
  exact (Walk.eq_of_length_eq_zero hq0).symm

/-- In a tree `T`, the outer boundary of a connected subset `D` is an independent set. -/
theorem IsTree.isIndepSet_outerBoundary {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hconn : (T.induce D).Connected) : T.IsIndepSet (T.outerBoundary D) := by
  intro x hx y hy hne hxy
  rcases hx with ⟨hxD, u, huD, hux⟩
  rcases hy with ⟨hyD, v, hvD, hvy⟩
  obtain ⟨p, hp⟩ := (hconn ⟨u, huD⟩ ⟨v, hvD⟩).exists_isPath
  obtain ⟨q, _, hq_path, hq_supp⟩ := induce_walk_to_ambient p
  have hpath1 : (Walk.cons hux.symm q : T.Walk x v).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hq_path hp, fun hmem ↦ hxD (hq_supp x hmem)⟩
  have hpath2 : (Walk.cons hxy (Walk.cons hvy.symm .nil) : T.Walk x v).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton]
      exact fun h ↦ hyD (h ▸ hvD)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false, not_or]
      exact ⟨hne, fun h ↦ hxD (h ▸ hvD)⟩
  have heq : (⟨_, hpath1⟩ : T.Path x v) = ⟨_, hpath2⟩ :=
    (hT.isAcyclic.subsingleton_path x v).elim _ _
  have hget := congrArg (fun r : T.Path x v ↦ r.val.getVert 1) heq
  have hu_eq_y : u = y := by simpa using hget
  exact hyD (hu_eq_y ▸ huD)

/-- In a tree `T`, the edge boundary of a connected subset `D` is in canonical bijection with its
outer vertex boundary `T.outerBoundary D`. -/
noncomputable def IsTree.edgeBoundarySetEquivOuterBoundary {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hconn : (T.induce D).Connected) :
    T.edgeBoundarySet D ≃ T.outerBoundary D :=
  (Equiv.ofBijective
    (fun y : T.outerBoundary D ↦
      let huniq := hT.outerBoundary_existsUnique_adj hconn y.property
      let u : V := Classical.choose huniq.exists
      let hu : u ∈ D ∧ T.Adj y.val u := Classical.choose_spec huniq.exists
      ⟨s(u, y.val), (mem_edgeBoundarySet_mk T D u y.val).mpr
        ⟨hu.2.symm, Or.inl ⟨hu.1, y.property.1⟩⟩⟩)
    ⟨by
      intro y₁ y₂ heq
      have hs := congrArg Subtype.val heq
      dsimp only at hs
      rcases Sym2.eq_iff.mp hs with ⟨_, hy⟩ | ⟨h1, _⟩
      · exact Subtype.ext hy
      · exfalso
        have huniq₁ := hT.outerBoundary_existsUnique_adj hconn y₁.property
        exact y₂.property.1 (h1 ▸ (Classical.choose_spec huniq₁.exists).1),
    by
      intro e
      obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep e.val
      have hab' : s(a, b) = e.val := hab
      have he := (mem_edgeBoundarySet_mk T D a b).mp (hab' ▸ e.property)
      rcases he with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · refine ⟨⟨b, hb, a, ha, hadj⟩, Subtype.ext ?_⟩
        dsimp only
        have huniq := hT.outerBoundary_existsUnique_adj hconn ⟨hb, a, ha, hadj⟩
        have hu_eq : Classical.choose huniq.exists = a :=
          huniq.unique (Classical.choose_spec huniq.exists) ⟨ha, hadj.symm⟩
        rw [hu_eq, hab']
      · refine ⟨⟨a, ha, b, hb, hadj.symm⟩, Subtype.ext ?_⟩
        dsimp only
        have huniq := hT.outerBoundary_existsUnique_adj hconn ⟨ha, b, hb, hadj.symm⟩
        have hu_eq : Classical.choose huniq.exists = b :=
          huniq.unique (Classical.choose_spec huniq.exists) ⟨hb, hadj⟩
        rw [hu_eq, Sym2.eq_swap, hab']⟩).symm

/-- In a tree `T`, the cardinality of the edge boundary of a connected set `D` equals that of its
outer vertex boundary. -/
theorem IsTree.ncard_edgeBoundarySet_eq_ncard_outerBoundary {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hconn : (T.induce D).Connected) :
    (T.edgeBoundarySet D).ncard = (T.outerBoundary D).ncard :=
  Nat.card_congr (hT.edgeBoundarySetEquivOuterBoundary hconn)

/-- Every finite connected subset `D` of a tree `T` with `|D| ≥ 2` has at least two leaves in
`T.induce D`. -/
theorem IsTree.two_le_ncard_leafSet_of_induce {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : D.Finite) (hconn : (T.induce D).Connected) (h2 : 2 ≤ D.ncard) :
    2 ≤ (T.induce D).leafSet.ncard := by
  classical
  have hfinD : Finite D := hD.to_subtype
  let _ : (T.induce D).LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hnt : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    (by rwa [Nat.card_coe_set_eq])
  have htree : (T.induce D).IsTree := ⟨hconn, hT.isAcyclic.induce D⟩
  obtain ⟨u, v, huv, hu, hv⟩ := htree.exists_ne_and_degree_eq_one
  have huL : u ∈ (T.induce D).leafSet := (isLeaf_iff_degree_eq_one).mpr hu
  have hvL : v ∈ (T.induce D).leafSet := (isLeaf_iff_degree_eq_one).mpr hv
  have hsub : ({u, v} : Set D) ⊆ (T.induce D).leafSet := by
    rintro w (rfl | rfl) <;> assumption
  have hfinL : (T.induce D).leafSet.Finite := Set.toFinite _
  have hle := Set.ncard_le_ncard hsub hfinL
  rwa [Set.ncard_pair huv] at hle

/-- In a finite connected subset `D` (`|D| ≥ 2`) of a tree `T`, a vertex `x ∈ D` is a leaf of
`T.induce D` if and only if `T.induce (D \ {x})` is connected. -/
theorem IsTree.isLeaf_induce_iff_connected_sdiff {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : D.Finite) (hconn : (T.induce D).Connected) (h2 : 2 ≤ D.ncard) {x : V} (hx : x ∈ D) :
    (T.induce D).IsLeaf ⟨x, hx⟩ ↔ (T.induce (D \ {x})).Connected := by
  classical
  have hfinD : Finite D := hD.to_subtype
  let _ : Fintype D := Fintype.ofFinite D
  have hnt : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    (by rwa [Nat.card_coe_set_eq])
  let e : (T.induce D).induce ({⟨x, hx⟩}ᶜ : Set D) ≃g T.induce (D \ {x}) :=
    { toEquiv :=
        { toFun := fun u ↦ ⟨u.val.val, u.val.property, fun h ↦ u.property (Subtype.ext h)⟩
          invFun := fun u ↦ ⟨⟨u.val, u.property.1⟩, fun h ↦ u.property.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  constructor
  · intro hleaf
    have hdeg : (T.induce D).degree ⟨x, hx⟩ = 1 := (isLeaf_iff_degree_eq_one).mp hleaf
    have hcomp := hconn.induce_compl_singleton_of_degree_eq_one hdeg
    exact e.connected_iff.mp hcomp
  · intro hcomp
    have hne_sdiff : (D \ {x}).Nonempty := Set.nonempty_coe_sort.mp hcomp.nonempty
    have htreeD : (T.induce D).IsTree := ⟨hconn, hT.isAcyclic.induce D⟩
    have hdeg_pos : 0 < (T.induce D).degree ⟨x, hx⟩ := by
      obtain ⟨y, hy⟩ := hne_sdiff
      obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy.1⟩
      cases p with
      | nil => exact absurd rfl hy.2
      | @cons _ w _ hxw _ => exact Adj.degree_pos_left hxw
    have hdeg_le : (T.induce D).degree ⟨x, hx⟩ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
        (by rw [card_neighborFinset_eq_degree]; omega :
          1 < ((T.induce D).neighborFinset ⟨x, hx⟩).card)
      rw [mem_neighborFinset] at hu hv
      have hu' : u.val ∈ D \ {x} := ⟨u.property, fun h ↦ (T.ne_of_adj hu) h.symm⟩
      have hv' : v.val ∈ D \ {x} := ⟨v.property, fun h ↦ (T.ne_of_adj hv) h.symm⟩
      obtain ⟨p, hp⟩ := (hcomp ⟨u.val, hu'⟩ ⟨v.val, hv'⟩).exists_isPath
      let emb : T.induce (D \ {x}) ↪g T.induce D :=
        ⟨⟨fun a ↦ ⟨a.val, a.property.1⟩, fun _ _ h ↦ Subtype.ext (congrArg
            (fun z : D ↦ z.val) h)⟩, Iff.rfl⟩
      let q : (T.induce D).Walk u v := p.map emb.toHom
      have hq_path : q.IsPath := hp.map emb.injective
      have hx_nmem : (⟨x, hx⟩ : D) ∉ q.support := by
        rw [Walk.support_map, List.mem_map]
        rintro ⟨a, _, ha⟩
        exact a.property.2 (congrArg Subtype.val ha)
      have hpath1 : (Walk.cons hu q : (T.induce D).Walk ⟨x, hx⟩ v).IsPath :=
        (Walk.cons_isPath_iff hu q).mpr ⟨hq_path, hx_nmem⟩
      have hpath2 : (Walk.cons hv (Walk.nil) : (T.induce D).Walk ⟨x, hx⟩ v).IsPath := by
        simp only [Walk.cons_isPath_iff, Walk.IsPath.nil, Walk.support_nil, List.mem_singleton,
          true_and]
        exact (T.induce D).ne_of_adj hv
      have heq : (⟨_, hpath1⟩ : (T.induce D).Path ⟨x, hx⟩ v) = ⟨_, hpath2⟩ :=
        (htreeD.isAcyclic.subsingleton_path ⟨x, hx⟩ v).elim _ _
      have hlen := congrArg (fun r : (T.induce D).Path ⟨x, hx⟩ v ↦ r.val.length) heq
      simp only [Walk.length_cons, Walk.length_nil] at hlen
      have hq0 : q.length = 0 := by omega
      exact huv (Walk.eq_of_length_eq_zero hq0)
    exact (isLeaf_iff_degree_eq_one).mpr (by omega)

end TreeDomains

/-! ### 3. Finite Tree Embeddings into Regular Trees -/

section TreeEmbedding

variable {V W : Type*}

private theorem exists_embedding_aux :
    ∀ (n : ℕ) {W V : Type*} {G : SimpleGraph W} [Finite W] [G.LocallyFinite],
      G.IsTree → ∀ {d : ℕ}, (∀ w, G.degree w ≤ d) →
      ∀ {T : SimpleGraph V} [T.LocallyFinite], T.IsTree → T.IsRegularOfDegree d →
      Nat.card W = n → ∀ (w₀ : W) (v₀ : V),
      ∃ φ : G ↪g T, φ w₀ = v₀
  | 0, W, _, G, _, _, hG, _, _, _, _, _, _, hcard, _, _ => by
      exfalso
      have : Nonempty W := hG.connected.nonempty
      have hpos : 0 < Nat.card W := Nat.card_pos
      omega
  | 1, W, V, G, _, _, _hG, _, _, _, _, _, _, hcard, w₀, v₀ => by
      have hss : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⟨⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ ?_⟩, rfl⟩
      simp [Subsingleton.elim a b]
  | n + 2, W, V, G, _, _, hG, d, hdeg, T, _, hT, hreg, hcard, w₀, v₀ => by
      classical
      let _ : Fintype W := Fintype.ofFinite W
      have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u₁, u₂, hu₁₂, hdu₁, hdu₂⟩ := hG.exists_ne_and_degree_eq_one
      obtain ⟨ℓ, hℓw₀, hdℓ⟩ : ∃ ℓ : W, ℓ ≠ w₀ ∧ G.degree ℓ = 1 := by
        by_cases h1 : u₁ = w₀
        · exact ⟨u₂, h1 ▸ hu₁₂.symm, hdu₂⟩
        · exact ⟨u₁, h1, hdu₁⟩
      obtain ⟨p, hℓp, hp_uniq⟩ := (degree_eq_one_iff_existsUnique_adj).mp hdℓ
      have hp_ne : p ≠ ℓ := (G.ne_of_adj hℓp).symm
      let W' : Type _ := ({ℓ}ᶜ : Set W)
      let G' : SimpleGraph W' := G.induce ({ℓ}ᶜ : Set W)
      have hG'_conn : G'.Connected := hG.connected.induce_compl_singleton_of_degree_eq_one hdℓ
      have hG'_tree : G'.IsTree := ⟨hG'_conn, hG.isAcyclic.induce _⟩
      have hcard' : Nat.card W' = n + 1 := by
        have hsum := Set.ncard_add_ncard_compl ({ℓ} : Set W)
        rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hsum
        change Nat.card (({ℓ}ᶜ : Set W)) = n + 1
        omega
      have hG'_deg : ∀ w' : W', G'.degree w' ≤ d := fun w' ↦ by
        have hinj : Function.Injective (fun u : G'.neighborSet w' ↦
            (⟨u.val.val, u.property⟩ : G.neighborSet w'.val)) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet w'.val ↦
              (z : W)) h))
        have hle : G'.degree w' ≤ G.degree w'.val := by
          rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
          exact Fintype.card_le_of_injective _ hinj
        exact hle.trans (hdeg w'.val)
      have hw₀' : w₀ ∈ ({ℓ}ᶜ : Set W) := hℓw₀.symm
      obtain ⟨φ', hφ'_base⟩ :=
        exists_embedding_aux (n + 1) hG'_tree hG'_deg hT hreg hcard' ⟨w₀, hw₀'⟩ v₀
      let p' : W' := ⟨p, hp_ne⟩
      have hp_deg_lt : G'.degree p' < d := by
        have hinj : Function.Injective (fun u : G'.neighborSet p' ↦
            (⟨u.val.val, u.property⟩ : G.neighborSet p)) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet p ↦ (z : W)) h))
        have hlt : G'.degree p' < G.degree p := by
          rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
          refine Fintype.card_lt_of_injective_of_notMem _ hinj (b := ⟨ℓ, hℓp.symm⟩) ?_
          rintro ⟨u, hu⟩
          exact u.val.property (congrArg (fun z : G.neighborSet p ↦ (z : W)) hu)
        exact lt_of_lt_of_le hlt (hdeg p)
      let vp : V := φ' p'
      let used : Finset V := (T.neighborFinset vp).filter (fun z ↦ z ∈ Set.range φ')
      have hused_sub : used ⊆ (G'.neighborFinset p').image φ' := by
        intro z hz
        simp only [used, Finset.mem_filter, mem_neighborFinset, Set.mem_range] at hz
        rcases hz with ⟨hadj, u, rfl⟩
        refine Finset.mem_image.mpr ⟨u, (mem_neighborFinset G' p' u).mpr ?_, rfl⟩
        exact φ'.map_rel_iff'.mp hadj
      have hused_card : used.card < (T.neighborFinset vp).card := by
        have h1 : used.card ≤ ((G'.neighborFinset p').image φ').card :=
          Finset.card_le_card hused_sub
        have h2 : ((G'.neighborFinset p').image φ').card ≤ (G'.neighborFinset p').card :=
          Finset.card_image_le
        rw [card_neighborFinset_eq_degree] at h2
        rw [card_neighborFinset_eq_degree, hreg vp]
        exact lt_of_le_of_lt (h1.trans h2) hp_deg_lt
      obtain ⟨vℓ, hvℓ_mem, hvℓ_nused⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_card
      have hvp_vℓ : T.Adj vp vℓ := (mem_neighborFinset T vp vℓ).mp hvℓ_mem
      have hvℓ_nrange : vℓ ∉ Set.range φ' := fun hr ↦
        hvℓ_nused (Finset.mem_filter.mpr ⟨hvℓ_mem, hr⟩)
      let φfun : W → V := fun w ↦ if h : w = ℓ then vℓ else φ' ⟨w, h⟩
      have hφ_inj : Function.Injective φfun := by
        intro a b hab
        by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
        · exact ha.trans hb.symm
        · exfalso
          simp only [φfun, dite_eq_left_of_eq_true (eq_true ha),
            dite_eq_right_of_eq_false (eq_false hb)] at hab
          exact hvℓ_nrange ⟨⟨b, hb⟩, hab.symm⟩
        · exfalso
          simp only [φfun, dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_left_of_eq_true (eq_true hb)] at hab
          exact hvℓ_nrange ⟨⟨a, ha⟩, hab⟩
        · simp only [φfun, dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_right_of_eq_false (eq_false hb)] at hab
          exact congrArg Subtype.val (φ'.injective hab)
      have hrange_conn : (T.induce (Set.range φ')).Connected :=
        (φ'.isoInduceRange).connected_iff.mp hG'_conn
      have hvℓ_outer : vℓ ∈ T.outerBoundary (Set.range φ') :=
        ⟨hvℓ_nrange, vp, ⟨p', rfl⟩, hvp_vℓ⟩
      have hφ_adj : ∀ {a b : W}, T.Adj (φfun a) (φfun b) ↔ G.Adj a b := by
        intro a b
        by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
        · subst ha hb; simp [φfun]
        · simp only [φfun, dite_eq_left_of_eq_true (eq_true ha),
            dite_eq_right_of_eq_false (eq_false hb)]
          subst ha
          constructor
          · intro hadj
            have huniq := hT.outerBoundary_existsUnique_adj hrange_conn hvℓ_outer
            have h1 : φ' ⟨b, hb⟩ = vp :=
              huniq.unique ⟨⟨⟨b, hb⟩, rfl⟩, hadj⟩ ⟨⟨p', rfl⟩, hvp_vℓ.symm⟩
            have h2 : b = p := congrArg Subtype.val (φ'.injective h1)
            exact h2 ▸ hℓp
          · intro hadj
            have hbp : b = p := hp_uniq b hadj
            subst hbp
            exact hvp_vℓ.symm
        · simp only [φfun, dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_left_of_eq_true (eq_true hb)]
          subst hb
          constructor
          · intro hadj
            have huniq := hT.outerBoundary_existsUnique_adj hrange_conn hvℓ_outer
            have h1 : φ' ⟨a, ha⟩ = vp :=
              huniq.unique ⟨⟨⟨a, ha⟩, rfl⟩, hadj.symm⟩ ⟨⟨p', rfl⟩, hvp_vℓ.symm⟩
            have h2 : a = p := congrArg Subtype.val (φ'.injective h1)
            exact (h2 ▸ hℓp).symm
          · intro hadj
            have hap : a = p := hp_uniq a hadj.symm
            subst hap
            exact hvp_vℓ
        · simp only [φfun, dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_right_of_eq_false (eq_false hb)]
          exact φ'.map_rel_iff'
      refine ⟨⟨⟨φfun, hφ_inj⟩, hφ_adj⟩, ?_⟩
      simp [φfun, dite_eq_right_of_eq_false (eq_false hℓw₀.symm), hφ'_base]

/-- Every finite tree `G` of maximum degree at most `d` embeds as an induced subgraph into any
locally finite `d`-regular tree `T`, sending a chosen base vertex `w₀` to `v₀`. -/
theorem IsTree.exists_embedding_of_degree_le {G : SimpleGraph W} [Finite W] [G.LocallyFinite]
    (hG : G.IsTree) {d : ℕ} (hdeg : ∀ w, G.degree w ≤ d) {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hreg : T.IsRegularOfDegree d) (w₀ : W) (v₀ : V) :
    ∃ φ : G ↪g T, φ w₀ = v₀ :=
  exists_embedding_aux (Nat.card W) hG hdeg hT hreg rfl w₀ v₀

/-- Every finite tree `G` of maximum degree at most `d` embeds as an induced subgraph into
`SimpleGraph.regularTree d`. -/
theorem IsTree.exists_embedding_regularTree {G : SimpleGraph W} [Finite W] [G.LocallyFinite]
    (hG : G.IsTree) {d : ℕ} (hdeg : ∀ w, G.degree w ≤ d) (w₀ : W) :
    ∃ φ : G ↪g regularTree d, φ w₀ = reducedTreeRoot d :=
  hG.exists_embedding_of_degree_le hdeg (isTree_regularTree d) (isRegularOfDegree_regularTree d)
    w₀ (reducedTreeRoot d)

end TreeEmbedding

/-! ### 4. Infinite Regular Trees and the Outer-Boundary Cardinality Formula -/

section OuterBoundaryFormula

variable {V : Type*}

/-- Every locally finite `d`-regular tree with `2 ≤ d` has an infinite vertex set. -/
theorem IsTree.infinite_of_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) : Infinite V := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := hT.connected.nonempty
  have htree_fin : ∃ u : V, T.degree u ≤ 1 := by
    by_cases hnt : Nontrivial V
    · obtain ⟨u, _, _, hu, _⟩ := hT.exists_ne_and_degree_eq_one
      exact ⟨u, le_of_eq hu⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u, by rw [degree_eq_zero_of_subsingleton]; omega⟩
  obtain ⟨u, hu⟩ := htree_fin
  have := hreg u
  omega

/-- For any finite connected subset `D` of a locally finite `d`-regular tree `T`, the cardinality of
`T.outerBoundary D` equals `∑ x : D, (d - (T.induce D).degree x)`. -/
theorem IsTree.ncard_outerBoundary_eq_sum_sub_degree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) {D : Set V}
    [Fintype D] [∀ x : D, Fintype ((T.induce D).neighborSet x)]
    (hconn : (T.induce D).Connected) :
    (T.outerBoundary D).ncard = ∑ x : D, (d - (T.induce D).degree x) := by
  classical
  have hD : D.Finite := Set.toFinite D
  have hfinOut : (T.outerBoundary D).Finite := T.finite_outerBoundary_of_finite hD
  let fib : D → Finset V := fun x ↦ (T.neighborFinset x.val).filter (· ∉ D)
  have hdisj : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint fib := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [fib, Finset.mem_filter, mem_neighborFinset] at hy₁ hy₂
    have hy_out : y ∈ T.outerBoundary D := ⟨hy₁.2, x₁.val, x₁.property, hy₁.1⟩
    have huniq := hT.outerBoundary_existsUnique_adj hconn hy_out
    exact hne (Subtype.ext (huniq.unique ⟨x₁.property, hy₁.1.symm⟩ ⟨x₂.property, hy₂.1.symm⟩))
  have hbi : hfinOut.toFinset = Finset.univ.biUnion fib := by
    ext y
    simp only [Set.Finite.mem_toFinset, mem_outerBoundary_iff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, fib, Finset.mem_filter, mem_neighborFinset, Subtype.exists]
    constructor
    · rintro ⟨hyD, x, hxD, hxy⟩
      exact ⟨x, hxD, hxy, hyD⟩
    · rintro ⟨x, hxD, hxy, hyD⟩
      exact ⟨hyD, x, hxD, hxy⟩
  have hcard_fib : ∀ x : D, (fib x).card = d - (T.induce D).degree x := fun x ↦ by
    let g : ((T.neighborFinset x.val).filter (· ∈ D)) ≃ (T.induce D).neighborSet x :=
      { toFun := fun ⟨y, hy⟩ ↦
          ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
            (mem_neighborFinset T x.val y).mp (Finset.mem_filter.mp hy).1⟩
        invFun := fun ⟨y, hy⟩ ↦
          ⟨y.val, Finset.mem_filter.mpr ⟨(mem_neighborFinset T x.val y.val).mpr hy, y.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpart := Finset.card_filter_add_card_filter_not
      (s := T.neighborFinset x.val) (p := (· ∈ D))
    have hcard_in : ((T.neighborFinset x.val).filter (· ∈ D)).card = (T.induce D).degree x := by
      rw [← card_neighborSet_eq_degree, ← Fintype.card_coe]
      exact Fintype.card_congr g
    rw [card_neighborFinset_eq_degree, hreg x.val, hcard_in] at hpart
    change ((T.neighborFinset x.val).filter (· ∉ D)).card = d - (T.induce D).degree x
    omega
  rw [Set.ncard_eq_toFinset_card _ hfinOut, hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun x _ ↦ hcard_fib x

/-- **Outer boundary identity in `d`-regular trees**: for every finite connected subset `D` of a
locally finite `d`-regular tree `T` (`2 ≤ d`),
`|(T.outerBoundary D)| = (d - 2) * |D| + 2`. -/
theorem IsTree.ncard_outerBoundary_of_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) {D : Set V}
    (hD : D.Finite) (hconn : (T.induce D).Connected) :
    (T.outerBoundary D).ncard = (d - 2) * D.ncard + 2 := by
  classical
  let _ : Fintype D := hD.fintype
  have htreeD : (T.induce D).IsTree := ⟨hconn, hT.isAcyclic.induce D⟩
  have hdeg_le : ∀ x : D, (T.induce D).degree x ≤ d := fun x ↦ by
    have hinj : Function.Injective (fun u : (T.induce D).neighborSet x ↦
        (⟨u.val.val, u.property⟩ : T.neighborSet x.val)) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : T.neighborSet x.val ↦ (z : V)) h))
    have hle : (T.induce D).degree x ≤ T.degree x.val := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      exact Fintype.card_le_of_injective _ hinj
    rwa [hreg x.val] at hle
  have hsum_deg : ∑ x : D, (T.induce D).degree x = 2 * (Fintype.card D - 1) := by
    rw [sum_degrees_eq_twice_card_edges]
    have hcard_e := htreeD.card_edgeFinset
    omega
  have hsum_sub : ∑ x : D, (d - (T.induce D).degree x) +
      ∑ x : D, (T.induce D).degree x = Fintype.card D * d := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x : D, ((d - (T.induce D).degree x) + (T.induce D).degree x)
          = ∑ _x : D, d := Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hdeg_le x)
      _ = Fintype.card D * d := by simp
  have hcardD : Fintype.card D = D.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hposF : 1 ≤ Fintype.card D := Fintype.card_pos_iff.mpr hconn.nonempty
  have hposD : 1 ≤ D.ncard := hcardD ▸ hposF
  rw [hT.ncard_outerBoundary_eq_sum_sub_degree hreg hconn]
  zify [hd, hposD, hposF] at hsum_sub hsum_deg hcardD ⊢
  nlinarith

end OuterBoundaryFormula

/-! ### 5. Metric Balls and Spheres in Regular Trees -/

section RegularTreeBalls

variable {V : Type*}

/-- Every metric ball `T.metricBall x r` in a tree `T` induces a connected subgraph. -/
theorem IsTree.connected_induce_metricBall {T : SimpleGraph V} (hT : T.IsTree) (x : V) (r : ℕ) :
    (T.induce (T.metricBall x r)).Connected := by
  have _ : Nonempty (T.metricBall x r) := ⟨⟨x, T.self_mem_metricBall x r⟩⟩
  refine Connected.mk fun u v ↦ ?_
  suffices h : ∀ y : T.metricBall x r, (T.induce (T.metricBall x r)).Reachable
      ⟨x, T.self_mem_metricBall x r⟩ y from (h u).symm.trans (h v)
  intro y
  have hy_dist : T.dist x y.val ≤ r := by
    have he := mem_metricBall_iff.mp y.property
    rwa [← (hT.connected x y.val).coe_dist_eq_edist, Nat.cast_le] at he
  let p := hT.uniquePath x y.val
  have hlen : p.length ≤ r := by rwa [hT.uniquePath_length_eq_dist]
  have hsupp : ∀ z ∈ p.support, z ∈ T.metricBall x r := fun z hz ↦ by
    rw [mem_metricBall_iff, ← (hT.connected x z).coe_dist_eq_edist, Nat.cast_le]
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    omega
  exact ⟨Walk.induce (T.metricBall x r) p hsupp⟩

/-- In a locally finite `d`-regular tree (`2 ≤ d`), the inner boundary of `T.metricBall x r`
coincides with `T.metricSphere x r`. -/
theorem IsTree.innerBoundary_metricBall_eq_metricSphere {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (x : V) (r : ℕ) :
    T.innerBoundary (T.metricBall x r) = T.metricSphere x r := by
  ext y
  rw [mem_innerBoundary_iff, mem_metricBall_iff, mem_metricSphere_iff]
  constructor
  · rintro ⟨hy, z, hz, hyz⟩
    rw [mem_metricBall_iff, not_le] at hz
    have he1 : T.edist x z ≤ T.edist x y + 1 :=
      (SimpleGraph.edist_triangle (v := y)).trans
        (add_le_add le_rfl (edist_eq_one_iff_adj.mpr hyz).le)
    have he2 : ((r : ℕ∞) + 1) ≤ T.edist x y + 1 := by
      have : (r : ℕ∞) + 1 ≤ T.edist x z := Order.add_one_le_of_lt hz
      exact this.trans he1
    have hr_le : (r : ℕ∞) ≤ T.edist x y := (ENat.add_le_add_iff_right (by simp)).mp he2
    exact le_antisymm hy hr_le
  · intro hy
    refine ⟨le_of_eq hy, ?_⟩
    by_cases hyx : y = x
    · subst hyx
      have h0 : r = 0 := by
        simpa [edist_self] using hy.symm
      subst h0
      have hpos : 0 < T.degree y := by rw [hreg y]; omega
      obtain ⟨z, hyz⟩ := (T.degree_pos_iff_exists_adj y).mp hpos
      refine ⟨z, ?_, hyz⟩
      rw [mem_metricBall_iff, not_le, edist_eq_one_iff_adj.mpr hyz]
      norm_cast
    · have hlt : 1 < T.degree y := by rw [hreg y]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (by rw [card_neighborFinset_eq_degree]; exact hlt : 1 < (T.neighborFinset y).card)
      rw [mem_neighborFinset] at ha hb
      obtain ⟨z, hyz, hzn⟩ : ∃ z, T.Adj y z ∧ z ≠ hT.treeParent x y := by
        by_cases h1 : a = hT.treeParent x y
        · exact ⟨b, hb, fun h ↦ hab (h1.trans h.symm)⟩
        · exact ⟨a, ha, h1⟩
      have hchild : hT.IsChild x y z := by
        rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hyz with hc | hp
        · exact hc
        · exact absurd (hT.isAncestor_treeParent_of_isChild hp).symm hzn
      have hz_dist : T.dist x z = T.dist x y + 1 :=
        ((hT.isChild_iff_adj_and_dist_eq).mp hchild).2
      have hyd_eq : T.dist x y = r := by
        rw [← Nat.cast_inj (R := ℕ∞), (hT.connected x y).coe_dist_eq_edist, hy]
      refine ⟨z, ?_, hyz⟩
      rw [mem_metricBall_iff, not_le, ← (hT.connected x z).coe_dist_eq_edist, hz_dist, hyd_eq]
      norm_cast
      omega

/-- Exact cardinality of the metric sphere of radius `r` in a locally finite `d`-regular tree. -/
theorem IsTree.ncard_metricSphere_of_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (x : V) (r : ℕ) :
    (T.metricSphere x r).ncard = if r = 0 then 1 else d * (d - 1) ^ (r - 1) := by
  classical
  have hchild_card : ∀ y : V, y ≠ x → (hT.children x y).ncard = d - 1 := fun y hyx ↦ by
    have hpar_mem : hT.treeParent x y ∈ T.neighborFinset y :=
      (mem_neighborFinset T y _).mpr (hT.adj_treeParent hyx).symm
    have heq : hT.childrenFinset x y = (T.neighborFinset y).erase (hT.treeParent x y) := by
      ext z
      rw [hT.mem_childrenFinset_iff, Finset.mem_erase, mem_neighborFinset]
      constructor
      · intro hcz
        refine ⟨fun h ↦ ?_, hcz.adj⟩
        have hpar : hT.treeParent x y = z := h.symm
        exact absurd (hpar ▸ hcz.isAncestor)
          (fun ha ↦ absurd (hT.isAncestor_antisymm (hT.treeParent_isAncestor hyx) ha)
            (hT.adj_treeParent hyx).ne)
      · rintro ⟨hz_ne, hyz⟩
        rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hyz with hc | hp
        · exact hc
        · exact absurd (hT.isAncestor_treeParent_of_isChild hp).symm hz_ne
    rw [← hT.coe_childrenFinset x y, Set.ncard_coe_finset, heq, Finset.card_erase_of_mem hpar_mem,
      card_neighborFinset_eq_degree, hreg y]
  have hsphere_zero : T.metricSphere x 0 = {x} := metricSphere_zero T x
  induction r with
  | zero => simp [hsphere_zero]
  | succ r ih =>
    have hfin_r : (T.metricSphere x r).Finite := T.finite_metricSphere x r
    have hbi : hfin_r.toFinset.biUnion (fun y ↦ hT.childrenFinset x y) =
        (T.finite_metricSphere x (r + 1)).toFinset := by
      ext z
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_metricSphere_iff,
        hT.mem_childrenFinset_iff]
      constructor
      · rintro ⟨y, hy, hcyz⟩
        have hyd : T.dist x y = r := by
          rw [← Nat.cast_inj (R := ℕ∞), (hT.connected x y).coe_dist_eq_edist, hy]
        have hzd : T.dist x z = r + 1 := by
          rw [((hT.isChild_iff_adj_and_dist_eq).mp hcyz).2, hyd]
        rw [← (hT.connected x z).coe_dist_eq_edist, hzd]
      · intro hz
        have hzd : T.dist x z = r + 1 := by
          rw [← Nat.cast_inj (R := ℕ∞), (hT.connected x z).coe_dist_eq_edist, hz]
        have hzx : z ≠ x := by
          intro h; subst h; simp at hzd
        refine ⟨hT.treeParent x z, ?_, hT.isChild_treeParent hzx⟩
        have hpar_d : T.dist x (hT.treeParent x z) + 1 = T.dist x z :=
          hT.vertexLength_treeParent_add_one hzx
        rw [← (hT.connected x _).coe_dist_eq_edist]
        norm_cast
        omega
    have hdisj : (hfin_r.toFinset : Set V).PairwiseDisjoint (fun y ↦ hT.childrenFinset x y) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [hT.mem_childrenFinset_iff] at hz₁ hz₂
      exact hne (hz₁.unique_parent hz₂)
    rw [Set.ncard_eq_toFinset_card _ (T.finite_metricSphere x (r + 1)), ← hbi,
      Finset.card_biUnion hdisj]
    cases r with
    | zero =>
      have hx_set : hfin_r.toFinset = {x} := by
        ext y; simp [hsphere_zero]
      rw [hx_set, Finset.sum_singleton]
      have hroot : hT.childrenFinset x x = T.neighborFinset x := by
        ext z
        rw [hT.mem_childrenFinset_iff, mem_neighborFinset]
        exact ⟨IsChild.adj, fun hxz ↦ ⟨hxz, hT.isAncestor_root x z⟩⟩
      rw [hroot, card_neighborFinset_eq_degree, hreg x]
      simp
    | succ r' =>
      have hsum_eq : ∑ y ∈ hfin_r.toFinset, (hT.childrenFinset x y).card =
          ∑ _y ∈ hfin_r.toFinset, (d - 1) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_sp : y ∈ T.metricSphere x (r' + 1) := hfin_r.mem_toFinset.mp hy
        have hyx : y ≠ x := by
          intro h; subst h
          rw [mem_metricSphere_iff, edist_self] at hy_sp
          norm_cast at hy_sp
        rw [← Set.ncard_coe_finset, hT.coe_childrenFinset x y]
        exact hchild_card y hyx
      rw [hsum_eq, Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin_r, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring

/-- Exact cardinality of the metric ball of radius `r` in a locally finite `d`-regular tree as a
geometric sum. -/
theorem IsTree.ncard_metricBall_of_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (x : V) (r : ℕ) :
    (T.metricBall x r).ncard = 1 + d * ∑ j ∈ Finset.range r, (d - 1) ^ j := by
  classical
  induction r with
  | zero => simp [metricBall_zero]
  | succ r ih =>
    have hfin_r : (T.metricBall x r).Finite := T.finite_metricBall x r
    have hfin_s : (T.metricSphere x (r + 1)).Finite := T.finite_metricSphere x (r + 1)
    have hdisj : Disjoint (T.metricBall x r) (T.metricSphere x (r + 1)) := by
      rw [Set.disjoint_left]
      intro y hyb hys
      rw [mem_metricBall_iff] at hyb
      rw [mem_metricSphere_iff] at hys
      rw [hys] at hyb
      norm_cast at hyb
      omega
    have hunion : T.metricBall x (r + 1) = T.metricBall x r ∪ T.metricSphere x (r + 1) := by
      ext y
      simp only [mem_metricBall_iff, Set.mem_union, mem_metricSphere_iff]
      constructor
      · intro hy
        rw [← (hT.connected x y).coe_dist_eq_edist] at hy ⊢
        norm_cast at hy ⊢
        omega
      · rintro (hy | hy)
        · exact hy.trans (by norm_cast; omega)
        · exact le_of_eq hy
    rw [hunion, Set.ncard_union_eq hdisj hfin_r hfin_s, ih,
      hT.ncard_metricSphere_of_isRegularOfDegree hreg x (r + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Finset.sum_range_succ]
    ring

end RegularTreeBalls

end SimpleGraph
