module

public import PaperLib.Combinatorics.UnrootedPhylogeny.Defs

/-!
# Unrooted Quartets, Quartet Display, and Distinguished Internal Edges

This module develops unrooted quartets (`SimpleGraph.Quartet`), quartet display on phylogenetic
`X`-trees (`SimpleGraph.DisplaysQuartet`), and quartet-edge separation
(`SimpleGraph.DistinguishesEdge`) on top of `PaperLib.Combinatorics.UnrootedPhylogeny.Defs`:

1. **Quartets (`SimpleGraph.Quartet`)**:
   4-taxon splits `ab | cd` represented as unordered pairs of disjoint non-diagonal pairs in
   `Sym2 (Sym2 X)`, with `Quartet.ofFour`, symmetry identities (`ofFour_swap_left`,
   `ofFour_swap_right`, `ofFour_symm`), and the 4-element taxon finset `Quartet.labels`.
2. **Quartet display (`SimpleGraph.DisplaysQuartet`)**:
   disjointness of subtree hulls of opposite quartet pairs, `XTreeIso` invariance, equivalence with
   edge-disjoint leaf paths in binary phylogenetic `X`-trees
   (`displaysQuartet_iff_edgeDisjoint_of_isBinary`), and display from separating convex characters
   (`displaysQuartet_of_isConvexCharacter`).
3. **Distinguished internal edges (`SimpleGraph.DistinguishesEdge`)**:
   edges whose deletion preserves same-side reachability and separates opposite sides of a quartet,
   implying quartet display (`DistinguishesEdge.displaysQuartet`), internal-edge membership
   (`DistinguishesEdge.mem_internalEdgeSet`), and quartet display via `edgeCutCharacter`
   (`displaysQuartet_of_isConvexCharacter_edgeCutCharacter`).
4. **Concrete quartet witnesses**:
   `quartetTree` as a binary phylogenetic `Fin 4`-tree displaying `01 | 23` and not displaying
   `02 | 13`.

## Main declarations

* `SimpleGraph.Quartet`, `SimpleGraph.Quartet.ofFour`, `SimpleGraph.Quartet.toSym2_ofFour`,
  `SimpleGraph.Quartet.ofFour_swap_left`, `SimpleGraph.Quartet.ofFour_swap_right`,
  `SimpleGraph.Quartet.ofFour_symm`, `SimpleGraph.Quartet.exists_ofFour`,
  `SimpleGraph.Quartet.labels`, `SimpleGraph.Quartet.mem_labels_iff`,
  `SimpleGraph.Quartet.labels_ofFour`, `SimpleGraph.Quartet.card_labels`
* `SimpleGraph.DisplaysQuartet`, `SimpleGraph.displaysQuartet_def`,
  `SimpleGraph.XTreeIso.displaysQuartet_iff`,
  `SimpleGraph.displaysQuartet_iff_edgeDisjoint_of_isBinary`,
  `SimpleGraph.displaysQuartet_of_isConvexCharacter`
* `SimpleGraph.DistinguishesEdge`, `SimpleGraph.distinguishesEdge_def`,
  `SimpleGraph.XTreeIso.distinguishesEdge_iff`, `SimpleGraph.DistinguishesEdge.displaysQuartet`,
  `SimpleGraph.DistinguishesEdge.mem_internalEdgeSet`,
  `SimpleGraph.part_edgeCutCharacter_of_distinguishesEdge`,
  `SimpleGraph.displaysQuartet_of_isConvexCharacter_edgeCutCharacter`
* `SimpleGraph.quartetLeaf`, `SimpleGraph.isBinaryPhylogeneticXTree_quartetTree`,
  `SimpleGraph.displaysQuartet_quartetTree`, `SimpleGraph.not_displaysQuartet_quartetTree`

## Source correspondence

Unrooted quartet and edge-distinguishing APIs for `PaperLib.Combinatorics.UnrootedPhylogeny`,
building on `PaperLib.Combinatorics.UnrootedPhylogeny.Defs`.

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Quartets -/

section Quartets

/-- An unrooted quartet `ab | cd` on a label type `X`, represented as an unordered pair of
disjoint non-diagonal unordered pairs of `X`. -/
@[ext]
structure Quartet (X : Type*) where
  /-- The underlying unordered pair of unordered pairs `s(s(a, b), s(c, d))`. -/
  toSym2 : Sym2 (Sym2 X)
  /-- Neither side of the quartet is a diagonal pair. -/
  not_isDiag_mem : ∀ p ∈ toSym2, ¬p.IsDiag
  /-- The two sides of the quartet share no common label. -/
  disjoint_sides : ∀ p₁ p₂, toSym2 = s(p₁, p₂) → ∀ x, x ∈ p₁ → x ∉ p₂
  deriving DecidableEq

namespace Quartet

noncomputable instance instFintype {X : Type*} [Fintype X] : Fintype (Quartet X) := by
  classical
  exact Fintype.ofEquiv
    { z : Sym2 (Sym2 X) //
      (∀ p ∈ z, ¬p.IsDiag) ∧ ∀ p₁ p₂, z = s(p₁, p₂) → ∀ x, x ∈ p₁ → x ∉ p₂ }
    { toFun := fun z ↦ ⟨z.val, z.property.1, z.property.2⟩
      invFun := fun q ↦ ⟨q.toSym2, q.not_isDiag_mem, q.disjoint_sides⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Construct the quartet `ab | cd` from four pairwise distinct labels `a, b, c, d : X`. -/
def ofFour {X : Type*} (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Quartet X where
  toSym2 := s(s(a, b), s(c, d))
  not_isDiag_mem p hp := by
    rcases Sym2.mem_iff.mp hp with rfl | rfl <;> simp [Sym2.mk_isDiag_iff, hab, hcd]
  disjoint_sides p₁ p₂ h x hx₁ hx₂ := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hx₂ with h1 | h2 <;> simp_all
    · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hx₂ with h1 | h2 <;> simp_all [eq_comm]

@[simp]
theorem toSym2_ofFour {X : Type*} (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (ofFour a b c d hab hcd hac had hbc hbd).toSym2 = s(s(a, b), s(c, d)) := rfl

/-- Swapping the two labels on the left side of `Quartet.ofFour` preserves the quartet. -/
theorem ofFour_swap_left {X : Type*} (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ofFour a b c d hab hcd hac had hbc hbd =
      ofFour b a c d hab.symm hcd hbc hbd hac had := by
  ext1
  simp [Sym2.eq_swap]

/-- Swapping the two labels on the right side of `Quartet.ofFour` preserves the quartet. -/
theorem ofFour_swap_right {X : Type*} (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ofFour a b c d hab hcd hac had hbc hbd =
      ofFour a b d c hab hcd.symm had hac hbd hbc := by
  ext1
  simp [Sym2.eq_swap]

/-- Swapping the two sides of `Quartet.ofFour` preserves the quartet. -/
theorem ofFour_symm {X : Type*} (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ofFour a b c d hab hcd hac had hbc hbd =
      ofFour c d a b hcd hab hac.symm hbc.symm had.symm hbd.symm := by
  ext1
  simp [Sym2.eq_swap]

private theorem exists_endpoints_of_eq {X : Type*} (q : Quartet X) {p₁ p₂ : Sym2 X}
    (hq : q.toSym2 = s(p₁, p₂)) :
    ∃ a b c d : X, p₁ = s(a, b) ∧ p₂ = s(c, d) ∧
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hp₁_nd : ¬p₁.IsDiag := q.not_isDiag_mem p₁ (hq ▸ Sym2.mem_mk_left p₁ p₂)
  have hp₂_nd : ¬p₂.IsDiag := q.not_isDiag_mem p₂ (hq ▸ Sym2.mem_mk_right p₁ p₂)
  let a := p₁.out.1
  let b := p₁.out.2
  let c := p₂.out.1
  let d := p₂.out.2
  have hp₁ : p₁ = s(a, b) := p₁.out_eq.symm
  have hp₂ : p₂ = s(c, d) := p₂.out_eq.symm
  have hab : a ≠ b := by rwa [hp₁, Sym2.mk_isDiag_iff] at hp₁_nd
  have hcd : c ≠ d := by rwa [hp₂, Sym2.mk_isDiag_iff] at hp₂_nd
  have hdisj := q.disjoint_sides p₁ p₂ hq
  refine ⟨a, b, c, d, hp₁, hp₂, hab, hcd, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hdisj a (hp₁ ▸ Sym2.mem_mk_left a b) (h ▸ hp₂ ▸ Sym2.mem_mk_left c d)
  · exact fun h ↦ hdisj a (hp₁ ▸ Sym2.mem_mk_left a b) (h ▸ hp₂ ▸ Sym2.mem_mk_right c d)
  · exact fun h ↦ hdisj b (hp₁ ▸ Sym2.mem_mk_right a b) (h ▸ hp₂ ▸ Sym2.mem_mk_left c d)
  · exact fun h ↦ hdisj b (hp₁ ▸ Sym2.mem_mk_right a b) (h ▸ hp₂ ▸ Sym2.mem_mk_right c d)

/-- Every quartet `q` is of the form `Quartet.ofFour a b c d ...`. -/
theorem exists_ofFour {X : Type*} (q : Quartet X) :
    ∃ (a b c d : X) (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d), q = ofFour a b c d hab hcd hac had hbc hbd := by
  obtain ⟨a, b, c, d, hp₁, hp₂, hab, hcd, hac, had, hbc, hbd⟩ :=
    q.exists_endpoints_of_eq q.toSym2.out_eq.symm
  refine ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, ?_⟩
  ext1
  rw [toSym2_ofFour, ← hp₁, ← hp₂]
  exact q.toSym2.out_eq.symm

/-- The 4-element finset of taxon labels appearing in a quartet `q`. -/
def labels {X : Type*} [DecidableEq X] (q : Quartet X) : Finset X :=
  Sym2.lift ⟨fun p₁ p₂ ↦ p₁.toFinset ∪ p₂.toFinset, fun _ _ ↦ Finset.union_comm _ _⟩ q.toSym2

@[simp]
theorem mem_labels_iff {X : Type*} [DecidableEq X] (q : Quartet X) (x : X) :
    x ∈ q.labels ↔ ∃ p ∈ q.toSym2, x ∈ p := by
  let p₁ := q.toSym2.out.1
  let p₂ := q.toSym2.out.2
  have hq : q.toSym2 = s(p₁, p₂) := q.toSym2.out_eq.symm
  simp only [labels, hq, Sym2.lift_mk, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact ⟨p₁, Or.inl rfl, h⟩
    · exact ⟨p₂, Or.inr rfl, h⟩
  · rintro ⟨p, rfl | rfl, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx

@[simp]
theorem labels_ofFour {X : Type*} [DecidableEq X] (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (ofFour a b c d hab hcd hac had hbc hbd).labels = {a, b, c, d} := by
  ext x
  simp [mem_labels_iff, Sym2.mem_iff, or_assoc]

/-- Every quartet has exactly `4` distinct labels. -/
@[simp]
theorem card_labels {X : Type*} [DecidableEq X] (q : Quartet X) : q.labels.card = 4 := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl⟩ := q.exists_ofFour
  rw [labels_ofFour, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

end Quartet

/-! ### 2. Quartet Display and Distinguished Internal Edges -/

section DisplayAndEdge

variable {V X : Type*}

/-- A tree `(T, leaf)` *displays* a quartet `q = ab | cd` if the subtree hulls of `{leaf a, leaf b}`
and `{leaf c, leaf d}` are vertex-disjoint. -/
def DisplaysQuartet (T : SimpleGraph V) (leaf : X ↪ V) (q : Quartet X) : Prop :=
  ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
    Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).verts
      (T.subtreeHull (leaf '' (p₂ : Set X))).verts

theorem displaysQuartet_def (T : SimpleGraph V) (leaf : X ↪ V) (q : Quartet X) :
    T.DisplaysQuartet leaf q ↔
      ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
        Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).verts
          (T.subtreeHull (leaf '' (p₂ : Set X))).verts :=
  Iff.rfl

theorem displaysQuartet_iff_of_eq {T : SimpleGraph V} {leaf : X ↪ V} {q : Quartet X}
    {p₁ p₂ : Sym2 X} (hq : q.toSym2 = s(p₁, p₂)) :
    T.DisplaysQuartet leaf q ↔
      Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).verts
        (T.subtreeHull (leaf '' (p₂ : Set X))).verts := by
  refine ⟨fun h ↦ h p₁ p₂ hq, fun h q₁ q₂ hq' ↦ ?_⟩
  rw [hq] at hq'
  rcases Sym2.eq_iff.mp hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- `XTreeIso` preserves `DisplaysQuartet`. -/
theorem XTreeIso.displaysQuartet_iff {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {q : Quartet X} :
    T₁.DisplaysQuartet leaf₁ q ↔ T₂.DisplaysQuartet leaf₂ q := by
  simp only [displaysQuartet_def]
  refine forall₃_congr fun p₁ p₂ _ ↦ ?_
  rw [e.verts_subtreeHull_image_leaf, e.verts_subtreeHull_image_leaf,
    Set.disjoint_image_iff (EquivLike.injective e)]

private theorem IsTree.subtreeHull_pair_eq_pathSubgraph {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) : T.subtreeHull {u, v} = hT.pathSubgraph u v := by
  have hnt : ({u, v} : Set V).Nontrivial := ⟨u, Set.mem_insert u _, v, by simp, huv⟩
  rw [hT.subtreeHull_eq_biSup_diff_pathSubgraph hnt (Set.mem_insert u _)]
  have hdiff : ({u, v} : Set V) \ {u} = {v} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzu⟩ ↦ hz.elim (fun h ↦ (hzu h).elim) id,
      fun hz ↦ ⟨Or.inr hz, hz ▸ huv.symm⟩⟩
  rw [hdiff, iSup_singleton]

private theorem IsTree.subtreeHull_pair_mem_image_eq {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {a b : X} (hab : a ≠ b) :
    T.subtreeHull (leaf '' (s(a, b) : Set X)) = hT.pathSubgraph (leaf a) (leaf b) := by
  have himg : leaf '' (s(a, b) : Set X) = {leaf a, leaf b} := by
    ext v
    simp [Sym2.coe_mk]
  rw [himg]
  exact hT.subtreeHull_pair_eq_pathSubgraph (fun h ↦ hab (leaf.injective h))

private theorem Walk.IsPath.two_neighbors_of_mem_interior {T : SimpleGraph V}
    {x y w : V} {p : T.Walk x y} (hp : p.IsPath) (hw : w ∈ p.support)
    (hwx : w ≠ x) (hwy : w ≠ y) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ T.Adj w u₁ ∧ T.Adj w u₂ ∧
      s(w, u₁) ∈ p.edges ∧ s(w, u₂) ∈ p.edges := by
  classical
  let p₁ := p.takeUntil w hw
  let p₂ := p.dropUntil w hw
  have hp₁_ne : ¬p₁.Nil := Walk.not_nil_of_ne hwx.symm
  have hp₂_ne : ¬p₂.Nil := Walk.not_nil_of_ne hwy
  let u₁ := p₁.penultimate
  let u₂ := p₂.snd
  have hadj₁ : T.Adj w u₁ := (p₁.adj_penultimate hp₁_ne).symm
  have hadj₂ : T.Adj w u₂ := p₂.adj_snd hp₂_ne
  have he₁ : s(w, u₁) ∈ (p.takeUntil w hw).edges := by
    rw [Sym2.eq_swap, ← List.mem_reverse, ← Walk.edges_reverse]
    have hrev_ne : ¬p₁.reverse.Nil := by simpa using hp₁_ne
    rw [← Walk.cons_tail_eq p₁.reverse hrev_ne, Walk.edges_cons]
    simp [u₁, p₁]
  have he₂ : s(w, u₂) ∈ (p.dropUntil w hw).edges := by
    change s(w, p₂.snd) ∈ p₂.edges
    rw [← Walk.cons_tail_eq p₂ hp₂_ne, Walk.edges_cons]
    simp
  have hdisj : List.Disjoint (p.takeUntil w hw).edges (p.dropUntil w hw).edges := by
    have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
    rw [← Walk.take_spec p hw, Walk.edges_append] at hnodup
    exact List.disjoint_of_nodup_append hnodup
  have hne : u₁ ≠ u₂ := fun heq ↦ hdisj he₁ (heq ▸ he₂)
  exact ⟨u₁, u₂, hne, hadj₁, hadj₂,
    Walk.edges_takeUntil_subset_edges p hw he₁,
    Walk.edges_dropUntil_subset_edges p hw he₂⟩

/-- In a binary phylogenetic `X`-tree, a quartet is displayed iff the subtree hulls (unique paths)
connecting the two sides are edge-disjoint. -/
theorem displaysQuartet_iff_edgeDisjoint_of_isBinary {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (q : Quartet X) :
    T.DisplaysQuartet leaf q ↔
      ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
        Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet
          (T.subtreeHull (leaf '' (p₂ : Set X))).edgeSet := by
  constructor
  · intro h p₁ p₂ hq
    have hv := h p₁ p₂ hq
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    exact Set.disjoint_left.mp hv ((T.subtreeHull _).edge_vert he₁)
      ((T.subtreeHull _).edge_vert he₂)
  · intro hedge p₁ p₂ hq
    have hdisjE := hedge p₁ p₂ hq
    obtain ⟨a, b, c, d, hp₁, hp₂, hab, hcd, hac, had, hbc, hbd⟩ := q.exists_endpoints_of_eq hq
    have hhull₁ : T.subtreeHull (leaf '' (p₁ : Set X)) =
        hT.isTree.pathSubgraph (leaf a) (leaf b) := by
      rw [hp₁]
      exact hT.isTree.subtreeHull_pair_mem_image_eq hab
    have hhull₂ : T.subtreeHull (leaf '' (p₂ : Set X)) =
        hT.isTree.pathSubgraph (leaf c) (leaf d) := by
      rw [hp₂]
      exact hT.isTree.subtreeHull_pair_mem_image_eq hcd
    rw [hhull₁, hhull₂] at hdisjE ⊢
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    let path₁ := hT.isTree.uniquePath (leaf a) (leaf b)
    let path₂ := hT.isTree.uniquePath (leaf c) (leaf d)
    have hp₁_path := hT.isTree.uniquePath_isPath (leaf a) (leaf b)
    have hp₂_path := hT.isTree.uniquePath_isPath (leaf c) (leaf d)
    have hw₁' : w ∈ path₁.support := (hT.isTree.mem_verts_pathSubgraph_iff).mp hw₁
    have hw₂' : w ∈ path₂.support := (hT.isTree.mem_verts_pathSubgraph_iff).mp hw₂
    have hwa : w ≠ leaf a := by
      rintro rfl
      exact hp₂_path.isTrail.notMem_support_of_subsingleton_neighborSet
        (fun h ↦ hac (leaf.injective h)) (fun h ↦ had (leaf.injective h))
        (hT.isTerminalVertex_leaf a).subsingleton_neighborSet hw₂'
    have hwb : w ≠ leaf b := by
      rintro rfl
      exact hp₂_path.isTrail.notMem_support_of_subsingleton_neighborSet
        (fun h ↦ hbc (leaf.injective h)) (fun h ↦ hbd (leaf.injective h))
        (hT.isTerminalVertex_leaf b).subsingleton_neighborSet hw₂'
    have hwc : w ≠ leaf c := by
      rintro rfl
      exact hp₁_path.isTrail.notMem_support_of_subsingleton_neighborSet
        (fun h ↦ hac.symm (leaf.injective h)) (fun h ↦ hbc.symm (leaf.injective h))
        (hT.isTerminalVertex_leaf c).subsingleton_neighborSet hw₁'
    have hwd : w ≠ leaf d := by
      rintro rfl
      exact hp₁_path.isTrail.notMem_support_of_subsingleton_neighborSet
        (fun h ↦ had.symm (leaf.injective h)) (fun h ↦ hbd.symm (leaf.injective h))
        (hT.isTerminalVertex_leaf d).subsingleton_neighborSet hw₁'
    obtain ⟨u₁, u₂, hu₁₂, hwu₁, hwu₂, heu₁, heu₂⟩ :=
      hp₁_path.two_neighbors_of_mem_interior hw₁' hwa hwb
    obtain ⟨v₁, v₂, hv₁₂, hwv₁, hwv₂, hev₁, hev₂⟩ :=
      hp₂_path.two_neighbors_of_mem_interior hw₂' hwc hwd
    have hw_nt : ¬T.IsTerminalVertex w := fun hterm ↦
      hu₁₂ ((hterm.subsingleton_neighborSet) hwu₁ hwu₂)
    have hdeg3 : (T.neighborSet w).ncard = 3 :=
      hT.ncard_neighborSet_eq_three_of_not_terminal w hw_nt
    have hedge₁ : path₁.edgeSet = (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet := by
      rw [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph]
    have hedge₂ : path₂.edgeSet = (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet := by
      rw [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph]
    have hnot_eq : ∀ u ∈ ({u₁, u₂} : Set V), ∀ v ∈ ({v₁, v₂} : Set V), u ≠ v := by
      intro u hu v hv huv
      subst huv
      have he₁ : s(w, u) ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet := by
        rw [← hedge₁, Walk.mem_edgeSet]
        rcases hu with rfl | rfl <;> assumption
      have he₂ : s(w, u) ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet := by
        rw [← hedge₂, Walk.mem_edgeSet]
        rcases hv with rfl | rfl <;> assumption
      exact Set.disjoint_left.mp hdisjE he₁ he₂
    have h11 : u₁ ≠ v₁ := hnot_eq u₁ (by simp) v₁ (by simp)
    have h12 : u₁ ≠ v₂ := hnot_eq u₁ (by simp) v₂ (by simp)
    have h21 : u₂ ≠ v₁ := hnot_eq u₂ (by simp) v₁ (by simp)
    have h22 : u₂ ≠ v₂ := hnot_eq u₂ (by simp) v₂ (by simp)
    have hsubN : ({u₁, u₂, v₁, v₂} : Set V) ⊆ T.neighborSet w := fun z hz ↦ by
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hfinN : (T.neighborSet w).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have h4 : ({u₁, u₂, v₁, v₂} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hu₁₂, h11, h12]),
        Set.ncard_insert_of_notMem (by simp [h21, h22]), Set.ncard_pair hv₁₂]
    have hle := Set.ncard_le_ncard hsubN hfinN
    omega

/-- If a convex character `χ` places `a, b` in one part and `c, d` in a distinct part, then `T`
displays the quartet `ab | cd`. -/
theorem displaysQuartet_of_isConvexCharacter [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} {χ : Finpartition (Finset.univ : Finset X)}
    (hχ : T.IsConvexCharacter leaf χ) {q : Quartet X} {a b c d : X}
    (hq : q.toSym2 = s(s(a, b), s(c, d)))
    (hab : χ.part a = χ.part b) (hcd : χ.part c = χ.part d) (hac : χ.part a ≠ χ.part c) :
    T.DisplaysQuartet leaf q := by
  rw [displaysQuartet_iff_of_eq hq]
  have hA : χ.part a ∈ χ.parts := χ.part_mem.mpr (Finset.mem_univ a)
  have hC : χ.part c ∈ χ.parts := χ.part_mem.mpr (Finset.mem_univ c)
  have hdisj := hχ hA hC hac
  have hsub₁ : leaf '' (s(a, b) : Set X) ⊆ leaf '' ((χ.part a : Finset X) : Set X) := by
    refine Set.image_mono fun x hx ↦ ?_
    rcases Sym2.mem_iff.mp hx with hxa | hxb
    · rw [hxa]; exact χ.mem_part (Finset.mem_univ a)
    · rw [hxb, hab]; exact χ.mem_part (Finset.mem_univ b)
  have hsub₂ : leaf '' (s(c, d) : Set X) ⊆ leaf '' ((χ.part c : Finset X) : Set X) := by
    refine Set.image_mono fun x hx ↦ ?_
    rcases Sym2.mem_iff.mp hx with hxc | hxd
    · rw [hxc]; exact χ.mem_part (Finset.mem_univ c)
    · rw [hxd, hcd]; exact χ.mem_part (Finset.mem_univ d)
  exact hdisj.mono (subtreeHull_mono hsub₁).1 (subtreeHull_mono hsub₂).1

/-- A quartet `q = ab | cd` *distinguishes* an edge `e` of `T` if `e ∈ T.edgeSet` and deleting
`e` keeps `leaf a` reachable from `leaf b` and `leaf c` reachable from `leaf d`, while
separating `{leaf a, leaf b}` from `{leaf c, leaf d}`. -/
def DistinguishesEdge (T : SimpleGraph V) (leaf : X ↪ V) (q : Quartet X) (e : Sym2 V) : Prop :=
  e ∈ T.edgeSet ∧
    ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
      (∀ a ∈ p₁, ∀ b ∈ p₁, (T.deleteEdges {e}).Reachable (leaf a) (leaf b)) ∧
        (∀ c ∈ p₂, ∀ d ∈ p₂, (T.deleteEdges {e}).Reachable (leaf c) (leaf d)) ∧
        (∀ a ∈ p₁, ∀ c ∈ p₂, ¬(T.deleteEdges {e}).Reachable (leaf a) (leaf c))

theorem distinguishesEdge_def (T : SimpleGraph V) (leaf : X ↪ V) (q : Quartet X) (e : Sym2 V) :
    T.DistinguishesEdge leaf q e ↔
      e ∈ T.edgeSet ∧
        ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
          (∀ a ∈ p₁, ∀ b ∈ p₁, (T.deleteEdges {e}).Reachable (leaf a) (leaf b)) ∧
            (∀ c ∈ p₂, ∀ d ∈ p₂, (T.deleteEdges {e}).Reachable (leaf c) (leaf d)) ∧
            (∀ a ∈ p₁, ∀ c ∈ p₂, ¬(T.deleteEdges {e}).Reachable (leaf a) (leaf c)) :=
  Iff.rfl

private theorem XTreeIso.reachable_deleteEdges_singleton_iff {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {edge : Sym2 V₁} {u v : V₁} :
    (T₂.deleteEdges {edge.map e}).Reachable (e u) (e v) ↔
      (T₁.deleteEdges {edge}).Reachable u v := by
  let hiso : T₁.deleteEdges {edge} ≃g T₂.deleteEdges {edge.map e} :=
    { toEquiv := e.toRelIso.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv,
          XTreeIso.coe_toRelIso, e.map_adj_iff]
        refine and_congr_right fun _ ↦ not_congr ?_
        exact ⟨fun h ↦ Sym2.map.injective (EquivLike.injective e) (by simpa [Sym2.map_mk] using h),
          fun h ↦ by rw [← h, Sym2.map_mk]⟩ }
  refine ⟨fun h ↦ ?_, fun h ↦ h.map hiso.toHom⟩
  have hu : hiso.symm.toHom (e u) = u := e.symm_apply_apply u
  have hv : hiso.symm.toHom (e v) = v := e.symm_apply_apply v
  rw [← hu, ← hv]
  exact h.map hiso.symm.toHom

/-- `XTreeIso` preserves `DistinguishesEdge`. -/
theorem XTreeIso.distinguishesEdge_iff {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {q : Quartet X} {edge : Sym2 V₁} :
    T₁.DistinguishesEdge leaf₁ q edge ↔ T₂.DistinguishesEdge leaf₂ q (edge.map e) := by
  rw [distinguishesEdge_def, distinguishesEdge_def, ← e.coe_toRelIso,
    Iso.map_mem_edgeSet_iff e.toRelIso]
  refine and_congr_right fun _ ↦ forall₃_congr fun p₁ p₂ _ ↦ ?_
  simp only [← e.apply_leaf, e.coe_toRelIso, XTreeIso.reachable_deleteEdges_singleton_iff e]

/-- Any quartet distinguishing an edge of a tree `T` is displayed by `T`. -/
theorem DistinguishesEdge.displaysQuartet {T : SimpleGraph V} {leaf : X ↪ V} {q : Quartet X}
    {e : Sym2 V} (h : T.DistinguishesEdge leaf q e) (hT : T.IsTree) :
    T.DisplaysQuartet leaf q := by
  intro p₁ p₂ hq
  obtain ⟨h₁, h₂, h₁₂⟩ := h.2 p₁ p₂ hq
  let a₀ := p₁.out.1
  let c₀ := p₂.out.1
  have ha₀ : a₀ ∈ p₁ := Sym2.out_fst_mem p₁
  have hc₀ : c₀ ∈ p₂ := Sym2.out_fst_mem p₂
  have hcomp_ne : (T.deleteEdges {e}).connectedComponentMk (leaf a₀) ≠
      (T.deleteEdges {e}).connectedComponentMk (leaf c₀) := fun heq ↦
    h₁₂ a₀ ha₀ c₀ hc₀ (ConnectedComponent.exact heq)
  have hv₁ := hT.verts_subtreeHull_subset_connectedComponent_deleteEdges {e} (u := leaf a₀)
    (S := leaf '' (p₁ : Set X)) (by rintro _ ⟨a, ha, rfl⟩; exact h₁ a₀ ha₀ a ha)
  have hv₂ := hT.verts_subtreeHull_subset_connectedComponent_deleteEdges {e} (u := leaf c₀)
    (S := leaf '' (p₂ : Set X)) (by rintro _ ⟨c, hc, rfl⟩; exact h₂ c₀ hc₀ c hc)
  exact Set.disjoint_of_subset hv₁ hv₂
    ((T.deleteEdges {e}).pairwise_disjoint_supp_connectedComponent hcomp_ne)

private theorem eq_of_reachable_deleteEdges_of_isTerminalVertex {T : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ T.edgeSet) {w z : V} (hw : w ∈ e)
    (hterm : T.IsTerminalVertex w) (hreach : (T.deleteEdges {e}).Reachable w z) : z = w := by
  have hadj : T.Adj w (Sym2.Mem.other hw) := T.mem_edgeSet.mp ((Sym2.other_spec hw).symm ▸ he)
  obtain ⟨walk⟩ := hreach
  cases walk with
  | nil => rfl
  | @cons _ y _ hadj_del _ =>
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
    obtain ⟨_, -, huniq⟩ := hterm
    have hy : y = Sym2.Mem.other hw :=
      (huniq y hadj_del.1).trans (huniq (Sym2.Mem.other hw) hadj).symm
    rw [hy, Sym2.other_spec hw] at hadj_del
    exact (hadj_del.2 rfl).elim

/-- Any edge of a tree distinguished by a quartet is an internal edge of `T`. -/
theorem DistinguishesEdge.mem_internalEdgeSet {T : SimpleGraph V} {leaf : X ↪ V} {q : Quartet X}
    {e : Sym2 V} (h : T.DistinguishesEdge leaf q e) (hT : T.IsTree) :
    e ∈ T.internalEdgeSet := by
  refine (mem_internalEdgeSet_iff).mpr ⟨h.1, fun w hw hterm ↦ ?_⟩
  let p₁ := q.toSym2.out.1
  let p₂ := q.toSym2.out.2
  have hq : q.toSym2 = s(p₁, p₂) := q.toSym2.out_eq.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := h.2 p₁ p₂ hq
  obtain ⟨a, b, c, d, hp₁, hp₂, hab, hcd, -⟩ := q.exists_endpoints_of_eq hq
  have hwa : w ≠ leaf a := fun heqw ↦ hab (leaf.injective
    (eq_of_reachable_deleteEdges_of_isTerminalVertex h.1 (heqw ▸ hw) (heqw ▸ hterm)
      (h₁ a (hp₁ ▸ Sym2.mem_mk_left a b) b (hp₁ ▸ Sym2.mem_mk_right a b))).symm)
  have hwc : w ≠ leaf c := fun heqw ↦ hcd (leaf.injective
    (eq_of_reachable_deleteEdges_of_isTerminalVertex h.1 (heqw ▸ hw) (heqw ▸ hterm)
      (h₂ c (hp₂ ▸ Sym2.mem_mk_left c d) d (hp₂ ▸ Sym2.mem_mk_right c d))).symm)
  let path := hT.uniquePath (leaf a) (leaf c)
  have hpath := hT.uniquePath_isPath (leaf a) (leaf c)
  have he_mem : e ∈ path.edges := path.mem_edges_of_not_reachable_deleteEdges
    (h₁₂ a (hp₁ ▸ Sym2.mem_mk_left a b) c (hp₂ ▸ Sym2.mem_mk_left c d))
  have hw_supp : w ∈ path.support :=
    Walk.fst_mem_support_of_mem_edges path ((Sym2.other_spec hw).symm ▸ he_mem)
  exact hpath.isTrail.notMem_support_of_subsingleton_neighborSet hwa hwc
    hterm.subsingleton_neighborSet hw_supp

private theorem reachable_deleteEdges_of_disjoint_subtreeHull {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {B : Set (Sym2 V)} {a b : X} (hab : a ≠ b)
    (hdisj : Disjoint (T.subtreeHull (leaf '' (s(a, b) : Set X))).edgeSet B) :
    (T.deleteEdges B).Reachable (leaf a) (leaf b) := by
  let p := hT.uniquePath (leaf a) (leaf b)
  refine ⟨p.toDeleteEdges B fun e he heB ↦ ?_⟩
  have he' : e ∈ (T.subtreeHull (leaf '' (s(a, b) : Set X))).edgeSet := by
    rw [hT.subtreeHull_pair_mem_image_eq hab, IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph]
    exact he
  exact Set.disjoint_left.mp hdisj he' heB

/-- If `e ∈ B` is distinguished by `q = ab | cd` and `B` avoids the edges on the `ab`- and
`cd`-paths, then `edgeCutCharacter T leaf B` separates `{a, b}` from `{c, d}`. -/
theorem part_edgeCutCharacter_of_distinguishesEdge [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V} {q : Quartet X} {e : Sym2 V}
    {B : Set (Sym2 V)} (hdist : T.DistinguishesEdge leaf q e) (heB : e ∈ B)
    (havoid : ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
      Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet B)
    {a b c d : X} (hq : q.toSym2 = s(s(a, b), s(c, d))) :
    (edgeCutCharacter T leaf B).part a = (edgeCutCharacter T leaf B).part b ∧
      (edgeCutCharacter T leaf B).part c = (edgeCutCharacter T leaf B).part d ∧
      (edgeCutCharacter T leaf B).part a ≠ (edgeCutCharacter T leaf B).part c := by
  have hp₁_nd : ¬s(a, b).IsDiag := q.not_isDiag_mem s(a, b) (hq ▸ Sym2.mem_mk_left _ _)
  have hp₂_nd : ¬s(c, d).IsDiag := q.not_isDiag_mem s(c, d) (hq ▸ Sym2.mem_mk_right _ _)
  have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hp₁_nd
  have hcd : c ≠ d := by rwa [Sym2.mk_isDiag_iff] at hp₂_nd
  have hr_ab := reachable_deleteEdges_of_disjoint_subtreeHull hT hab (havoid s(a, b) s(c, d) hq)
  have hr_cd := reachable_deleteEdges_of_disjoint_subtreeHull hT hcd
    (havoid s(c, d) s(a, b) (hq.trans Sym2.eq_swap))
  have hnot_ac : ¬(T.deleteEdges B).Reachable (leaf a) (leaf c) := fun hr ↦
    (hdist.2 s(a, b) s(c, d) hq).2.2 a (Sym2.mem_mk_left a b) c (Sym2.mem_mk_left c d)
      (hr.mono (deleteEdges_anti (Set.singleton_subset_iff.mpr heB)))
  exact ⟨part_edgeCutCharacter_eq_part_iff.mpr hr_ab,
    part_edgeCutCharacter_eq_part_iff.mpr hr_cd,
    fun heq ↦ hnot_ac (part_edgeCutCharacter_eq_part_iff.mp heq)⟩

/-- If `e ∈ B` is distinguished by `q` in `T`, `B` avoids the same-side paths of `q`, and
`edgeCutCharacter T leaf B` is convex on `(T', leaf')`, then `T'` displays `q`. -/
theorem displaysQuartet_of_isConvexCharacter_edgeCutCharacter [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V} {q : Quartet X} {e : Sym2 V}
    {B : Set (Sym2 V)} (hdist : T.DistinguishesEdge leaf q e) (heB : e ∈ B)
    (havoid : ∀ p₁ p₂ : Sym2 X, q.toSym2 = s(p₁, p₂) →
      Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet B)
    {V' : Type*} {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hχ' : T'.IsConvexCharacter leaf' (edgeCutCharacter T leaf B)) :
    T'.DisplaysQuartet leaf' q := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hq_eq⟩ := q.exists_ofFour
  have hq : q.toSym2 = s(s(a, b), s(c, d)) := by rw [hq_eq, Quartet.toSym2_ofFour]
  obtain ⟨p1, p2, p3⟩ := part_edgeCutCharacter_of_distinguishesEdge hT hdist heB havoid hq
  exact displaysQuartet_of_isConvexCharacter hχ' hq p1 p2 p3

end DisplayAndEdge

end Quartets

/-! ### 3. Concrete Quartet Witnesses -/

section QuartetWitnesses

/-- Leaf embedding `Fin 4 ↪ Fin 6` into `quartetTree` sending `0, 1, 2, 3` to `2, 3, 4, 5`. -/
def quartetLeaf : Fin 4 ↪ Fin 6 where
  toFun i := ⟨i.val + 2, by omega⟩
  inj' i j h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

@[simp]
theorem quartetLeaf_apply (i : Fin 4) : quartetLeaf i = ⟨i.val + 2, by omega⟩ := rfl

private theorem quartetTree_isTerminalVertex_iff (v : Fin 6) :
    quartetTree.IsTerminalVertex v ↔ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
  fin_cases v
  · refine ⟨fun ⟨u, _, hu⟩ ↦ ?_, by simp⟩
    exact absurd ((hu 1 (by decide)).trans (hu 2 (by decide)).symm) (by decide)
  · refine ⟨fun ⟨u, _, hu⟩ ↦ ?_, by simp⟩
    exact absurd ((hu 0 (by decide)).trans (hu 4 (by decide)).symm) (by decide)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ degree_eq_one_iff_existsUnique_adj.mp (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun _ ↦ degree_eq_one_iff_existsUnique_adj.mp (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)),
      fun _ ↦ degree_eq_one_iff_existsUnique_adj.mp (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)),
      fun _ ↦ degree_eq_one_iff_existsUnique_adj.mp (by decide)⟩

private theorem ncard_neighborSet_quartetTree (v : Fin 6) :
    (quartetTree.neighborSet v).ncard = quartetTree.degree v := by
  have h := Set.ncard_coe_finset (quartetTree.neighborFinset v)
  rw [quartetTree.coe_neighborFinset v, card_neighborFinset_eq_degree] at h
  exact h

/-- Positive witness: `quartetTree` is a binary phylogenetic `Fin 4`-tree. -/
theorem isBinaryPhylogeneticXTree_quartetTree :
    quartetTree.IsBinaryPhylogeneticXTree quartetLeaf := by
  refine ⟨⟨isTree_quartetTree, fun v ↦ ?_, fun v hv ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [quartetTree_isTerminalVertex_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
  · rw [ncard_neighborSet_quartetTree]
    rw [quartetTree_isTerminalVertex_iff] at hv
    revert hv; fin_cases v <;> decide
  · rw [ncard_neighborSet_quartetTree]
    rw [quartetTree_isTerminalVertex_iff] at hv
    revert hv; fin_cases v <;> decide

private theorem quartetTree_distinguishesEdge_witness :
    quartetTree.DistinguishesEdge quartetLeaf
      (Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) := by
  refine ⟨by decide, fun p₁ p₂ hq ↦ ?_⟩
  let side : Fin 6 → Bool := fun v ↦ v == 0 || v == 2 || v == 3
  have hstep : ∀ {x y : Fin 6}, (quartetTree.deleteEdges {s(0, 1)}).Adj x y →
      side x = side y := by
    intro x y hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    fin_cases x <;> fin_cases y <;> revert hadj <;> decide
  have hwalk : ∀ {x y : Fin 6}, (quartetTree.deleteEdges {s(0, 1)}).Reachable x y →
      side x = side y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v _ huv _ ih => exact (hstep huv).trans ih
  have hr23 : (quartetTree.deleteEdges {s(0, 1)}).Reachable 2 3 :=
    (by decide : (quartetTree.deleteEdges {s(0, 1)}).Adj 2 0).reachable.trans
      (by decide : (quartetTree.deleteEdges {s(0, 1)}).Adj 0 3).reachable
  have hr45 : (quartetTree.deleteEdges {s(0, 1)}).Reachable 4 5 :=
    (by decide : (quartetTree.deleteEdges {s(0, 1)}).Adj 4 1).reachable.trans
      (by decide : (quartetTree.deleteEdges {s(0, 1)}).Adj 1 5).reachable
  have hp_left : ∀ a ∈ s((0 : Fin 4), 1), ∀ b ∈ s((0 : Fin 4), 1),
      (quartetTree.deleteEdges {s(0, 1)}).Reachable (quartetLeaf a) (quartetLeaf b) := by
    intro a ha b hb
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact Reachable.rfl
    · exact hr23
    · exact hr23.symm
    · exact Reachable.rfl
  have hp_right : ∀ c ∈ s((2 : Fin 4), 3), ∀ d ∈ s((2 : Fin 4), 3),
      (quartetTree.deleteEdges {s(0, 1)}).Reachable (quartetLeaf c) (quartetLeaf d) := by
    intro c hc d hd
    rcases Sym2.mem_iff.mp hc with rfl | rfl <;> rcases Sym2.mem_iff.mp hd with rfl | rfl
    · exact Reachable.rfl
    · exact hr45
    · exact hr45.symm
    · exact Reachable.rfl
  have hp_sep : ∀ a ∈ s((0 : Fin 4), 1), ∀ c ∈ s((2 : Fin 4), 3),
      ¬(quartetTree.deleteEdges {s(0, 1)}).Reachable (quartetLeaf a) (quartetLeaf c) := by
    intro a ha c hc hr
    have hs := hwalk hr
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hc with rfl | rfl <;>
      simp_all [side]
  rw [Quartet.toSym2_ofFour] at hq
  rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hp_left, hp_right, hp_sep⟩
  · exact ⟨hp_right, hp_left, fun c hc a ha hr ↦ hp_sep a ha c hc hr.symm⟩

/-- Positive witness: `quartetTree` displays the quartet `01 | 23` (and `s(0, 1)` distinguishes
it). -/
theorem displaysQuartet_quartetTree :
    quartetTree.DisplaysQuartet quartetLeaf
      (Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) :=
  quartetTree_distinguishesEdge_witness.displaysQuartet isTree_quartetTree

/-- Negative witness: `quartetTree` does not display the incompatible quartet `02 | 13`. -/
theorem not_displaysQuartet_quartetTree :
    ¬quartetTree.DisplaysQuartet quartetLeaf
      (Quartet.ofFour (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
  intro hdisp
  have hdisj := hdisp s(0, 2) s(1, 3) rfl
  have hp24 : (Walk.cons (by decide : quartetTree.Adj 2 0)
      (Walk.cons (by decide : quartetTree.Adj 0 1)
        (Walk.cons (by decide : quartetTree.Adj 1 4) Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    decide
  have hp35 : (Walk.cons (by decide : quartetTree.Adj 3 0)
      (Walk.cons (by decide : quartetTree.Adj 0 1)
        (Walk.cons (by decide : quartetTree.Adj 1 5) Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    decide
  have h0_left : (0 : Fin 6) ∈
      (quartetTree.subtreeHull (quartetLeaf '' (s((0 : Fin 4), 2) : Set (Fin 4)))).verts := by
    rw [isTree_quartetTree.subtreeHull_pair_mem_image_eq (by decide)]
    simp only [quartetLeaf_apply, IsTree.mem_verts_pathSubgraph_iff]
    change (0 : Fin 6) ∈ (isTree_quartetTree.uniquePath (2 : Fin 6) (4 : Fin 6)).support
    rw [← isTree_quartetTree.uniquePath_eq_of_isPath hp24]
    simp
  have h0_right : (0 : Fin 6) ∈
      (quartetTree.subtreeHull (quartetLeaf '' (s((1 : Fin 4), 3) : Set (Fin 4)))).verts := by
    rw [isTree_quartetTree.subtreeHull_pair_mem_image_eq (by decide)]
    simp only [quartetLeaf_apply, IsTree.mem_verts_pathSubgraph_iff]
    change (0 : Fin 6) ∈ (isTree_quartetTree.uniquePath (3 : Fin 6) (5 : Fin 6)).support
    rw [← isTree_quartetTree.uniquePath_eq_of_isPath hp35]
    simp
  exact Set.disjoint_left.mp hdisj h0_left h0_right

end QuartetWitnesses

end SimpleGraph
