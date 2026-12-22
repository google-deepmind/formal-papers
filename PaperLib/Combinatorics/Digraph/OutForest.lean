module

public import PaperLib.Combinatorics.Digraph.Components

/-!
# Out-Forests, Antichains, Vertex Height, and Antichain Height Bounds

This module develops the structural and extremal theory of out-forests (acyclic digraphs in which
every vertex has at most one in-neighbor, equivalently disjoint unions of out-arborescences whose
arcs are directed away from their roots) on arbitrary and finite vertex types, reusing
`PaperLib.Combinatorics.Digraph.Basic`, `PaperLib.Combinatorics.Digraph.Acyclic`,
`PaperLib.Combinatorics.Digraph.Connectivity`, and
`PaperLib.Combinatorics.Digraph.Components`:

1. **Out-forests, ancestor order, unique directed walks, and underlying forests**:
   the predicate `Digraph.IsOutForest`, indegree characterization
   `Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one`, closure under spanning subdigraphs,
   induced subdigraphs, and isomorphisms (`Digraph.IsOutForest.anti`,
   `Digraph.IsOutForest.induce`, `Digraph.Iso.isOutForest_iff`), ancestor-of-child equivalence
   `Digraph.IsOutForest.reflTransGen_iff_of_adj`, comparable-ancestors tree order
   `Digraph.IsOutForest.comparable_of_reflTransGen_right`, directed-walk uniqueness
   `Digraph.IsOutForest.eq_of_arrowWalk` / `Digraph.IsOutForest.arrowWalk_subsingleton`, and
   acyclicity of the inclusive underlying simple graph
   `Digraph.IsOutForest.isAcyclic_toSimpleGraphInclusive` on arbitrary vertex types.
2. **Roots, leaves, and component-root uniqueness**:
   `Digraph.rootSet`, `Digraph.leafSet`, and finite `Digraph.leafCount`; finite reachability to
   sinks and sources in acyclic digraphs (`Digraph.IsAcyclic.exists_isSink_reflTransGen`,
   `Digraph.IsAcyclic.exists_isSource_reflTransGen`); unique reaching root
   `Digraph.IsOutForest.existsUnique_root_reflTransGen`; and unique roots of weakly connected
   components (`Digraph.IsOutForest.toWCC_eq_iff_of_mem_rootSet`,
   `Digraph.IsOutForest.existsUnique_root_in_wcc`).
3. **Reachability antichains, child replacement, and leaf bounds**:
   `Digraph.IsAntichain` (reusing `_root_.IsAntichain (Relation.ReflTransGen F.Adj)`), antichain
   properties of roots, leaves, and out-neighborhoods, child-replacement preservation
   `Digraph.IsOutForest.disjoint_outNeighborSet_of_isAntichain` and
   `Digraph.IsOutForest.isAntichain_replace_children`, and the leaf cardinality upper bound
   `Digraph.IsOutForest.ncard_le_leafCount_of_isAntichain` /
   `Digraph.IsOutForest.card_le_leafCount_of_isAntichain`.
4. **Vertex height and antichain height bounds**:
   `Digraph.vertexHeight` and `Digraph.antichainHeightBound` with attainment, monotonicity along
   arcs, isomorphism invariance, and the out-forest internal-vertex packing inequality
   `Digraph.IsOutForest.antichainHeightBound_add_leafCount_le_card` and
   `Digraph.IsOutForest.antichainHeightBound_le_card_sub_leafCount`, together with explicit
   non-vacuity and sharpness witnesses on `Fin 3` (`Digraph.outStarFinThree`,
   `Digraph.cycleFinThree`, and `Digraph.outStarFinThree.reverse`).

### Boundary regimes
Core structural properties (`IsOutForest`, `comparable_of_reflTransGen_right`, `eq_of_arrowWalk`,
`isAcyclic_toSimpleGraphInclusive`, `isAntichain_replace_children`, and isomorphism invariance of
`IsOutForest`, `IsAntichain`, and `vertexHeight`) require no finiteness hypothesis. On an empty
vertex type, every digraph is vacuously an out-forest with `leafCount = 0` and
`antichainHeightBound = 0`. In `outStarFinThree` on `Fin 3`, `leafCount = 2` and
`antichainHeightBound = 1`, attaining equality in `antichainHeightBound + leafCount ≤ card V`,
while `cycleFinThree` (in-degree `1` everywhere, not acyclic) and `outStarFinThree.reverse`
(acyclic, vertex `0` has two in-neighbors) witness independence of the two defining axioms.

## Main declarations

- `Digraph.IsOutForest`, `Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one`,
  `Digraph.IsOutForest.reflTransGen_iff_of_adj`,
  `Digraph.IsOutForest.comparable_of_reflTransGen_right`,
  `Digraph.IsOutForest.eq_of_arrowWalk`, `Digraph.IsOutForest.arrowWalk_subsingleton`,
  `Digraph.IsOutForest.isAcyclic_toSimpleGraphInclusive`, `Digraph.Iso.isOutForest_iff`
- `Digraph.rootSet`, `Digraph.leafSet`, `Digraph.leafCount`, `Digraph.Iso.leafCount_eq`,
  `Digraph.IsAcyclic.exists_isSink_reflTransGen`,
  `Digraph.IsAcyclic.exists_isSource_reflTransGen`,
  `Digraph.IsOutForest.existsUnique_root_reflTransGen`,
  `Digraph.IsOutForest.exists_isSink_reflTransGen`,
  `Digraph.IsOutForest.toWCC_eq_iff_of_mem_rootSet`,
  `Digraph.IsOutForest.existsUnique_root_in_wcc`
- `Digraph.IsAntichain`, `Digraph.isAntichain_rootSet`, `Digraph.isAntichain_leafSet`,
  `Digraph.Iso.isAntichain_image_iff`,
  `Digraph.IsOutForest.disjoint_outNeighborSet_of_isAntichain`,
  `Digraph.IsOutForest.isAntichain_replace_children`,
  `Digraph.IsOutForest.ncard_le_leafCount_of_isAntichain`,
  `Digraph.IsOutForest.card_le_leafCount_of_isAntichain`
- `Digraph.vertexHeight`, `Digraph.vertexHeight_eq_zero_iff_isSink`,
  `Digraph.succ_vertexHeight_le_of_adj`,
  `Digraph.exists_isSink_arrowWalk_length_eq_vertexHeight`,
  `Digraph.length_le_vertexHeight_of_isSink`, `Digraph.Iso.vertexHeight_eq`
- `Digraph.antichainHeightBound`, `Digraph.sum_vertexHeight_le_antichainHeightBound`,
  `Digraph.exists_isAntichain_sum_vertexHeight_eq`,
  `Digraph.vertexHeight_le_antichainHeightBound`, `Digraph.antichainHeightBound_le_iff`,
  `Digraph.Iso.antichainHeightBound_eq`,
  `Digraph.IsOutForest.antichainHeightBound_add_leafCount_le_card`,
  `Digraph.IsOutForest.antichainHeightBound_le_card_sub_leafCount`
- `Digraph.isOutForest_outStarFinThree`, `Digraph.not_isOutForest_cycleFinThree`,
  `Digraph.not_isOutForest_reverse_outStarFinThree`

## References

* Pierre J. Clavier, Dorian Perrot, *Generalisations of multiple zeta values to rooted forests*,
  arXiv:2202.00611 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section OutForest
variable {V : Type*}

/-- A digraph `F` is an out-forest if it is acyclic and every vertex has at most one in-neighbor
(equivalently, a disjoint union of out-arborescences whose arcs are directed away from roots). -/
def IsOutForest (F : Digraph V) : Prop :=
  F.IsAcyclic ∧ ∀ u₁ u₂ v : V, F.Adj u₁ v → F.Adj u₂ v → u₁ = u₂

/-- Definitional unfolding of `Digraph.IsOutForest`. -/
lemma isOutForest_def (F : Digraph V) :
    F.IsOutForest = (F.IsAcyclic ∧ ∀ u₁ u₂ v : V, F.Adj u₁ v → F.Adj u₂ v → u₁ = u₂) := rfl

/-- Characterization of `Digraph.IsOutForest` via acyclicity and uniqueness of in-neighbors. -/
@[grind =] theorem isOutForest_iff {F : Digraph V} :
    F.IsOutForest ↔ F.IsAcyclic ∧ ∀ u₁ u₂ v : V, F.Adj u₁ v → F.Adj u₂ v → u₁ = u₂ := .rfl

/-- Every out-forest is acyclic. -/
theorem IsOutForest.isAcyclic {F : Digraph V} (h : F.IsOutForest) : F.IsAcyclic := h.1

/-- In an out-forest, every vertex has at most one in-neighbor (unique parent). -/
theorem IsOutForest.eq_of_adj_right {F : Digraph V} (h : F.IsOutForest) {u₁ u₂ v : V}
    (h₁ : F.Adj u₁ v) (h₂ : F.Adj u₂ v) : u₁ = u₂ := h.2 u₁ u₂ v h₁ h₂

/-- Every out-forest is oriented (asymmetric). -/
theorem IsOutForest.isOriented {F : Digraph V} (h : F.IsOutForest) : F.IsOriented :=
  h.isAcyclic.isOriented

/-- Every out-forest is loopless. -/
theorem IsOutForest.isLoopless {F : Digraph V} (h : F.IsOutForest) : F.IsLoopless :=
  h.isAcyclic.isLoopless

/-- In an out-forest, the in-neighborhood of every vertex is a subsingleton. -/
theorem IsOutForest.inNeighborSet_subsingleton {F : Digraph V} (h : F.IsOutForest) (v : V) :
    (F.inNeighborSet v).Subsingleton := fun _ h₁ _ h₂ ↦ h.eq_of_adj_right h₁ h₂

/-- In a finite out-forest, every vertex has indegree at most `1`. -/
theorem IsOutForest.inDegree_le_one [Fintype V] {F : Digraph V} (h : F.IsOutForest) (v : V) :
    F.inDegree v ≤ 1 := by
  rw [inDegree_def]
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun h₁ h₂ ↦ h.eq_of_adj_right h₁ h₂

/-- A finite digraph is an out-forest if and only if it is acyclic and every vertex has indegree
at most `1`. -/
theorem isOutForest_iff_isAcyclic_and_inDegree_le_one [Fintype V] {F : Digraph V} :
    F.IsOutForest ↔ F.IsAcyclic ∧ ∀ v : V, F.inDegree v ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.isAcyclic, h.inDegree_le_one⟩, fun ⟨hacyc, hdeg⟩ ↦ ⟨hacyc, ?_⟩⟩
  intro u₁ u₂ v h₁ h₂
  have hle : (F.inNeighborSet v).ncard ≤ 1 := by simpa [inDegree_def] using hdeg v
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle h₁ h₂

/-- The empty digraph `⊥` is an out-forest. -/
@[simp] theorem isOutForest_bot : (⊥ : Digraph V).IsOutForest :=
  ⟨isAcyclic_bot, fun _ _ _ h ↦ h.elim⟩

/-- Every digraph on an empty vertex type is vacuously an out-forest. -/
theorem isOutForest_of_isEmpty [IsEmpty V] (F : Digraph V) : F.IsOutForest :=
  ⟨isAcyclic_of_isEmpty F, fun u₁ ↦ isEmptyElim u₁⟩

/-- Being an out-forest is downward closed under spanning subdigraph inclusion. -/
theorem IsOutForest.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (h : F₂.IsOutForest) :
    F₁.IsOutForest :=
  ⟨h.1.anti hle, fun _ _ _ h₁ h₂ ↦ h.2 _ _ _ (hle h₁) (hle h₂)⟩

/-- Every induced subdigraph of an out-forest is an out-forest. -/
theorem IsOutForest.induce {F : Digraph V} (h : F.IsOutForest) (S : Set V) :
    (F.induce S).IsOutForest :=
  ⟨h.1.induce S, fun _ _ _ h₁ h₂ ↦
    Subtype.ext (h.2 _ _ _ (induce_adj.mp h₁) (induce_adj.mp h₂))⟩

/-- Digraph isomorphisms preserve and reflect the out-forest property. -/
theorem Iso.isOutForest_iff {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    F.IsOutForest ↔ E.IsOutForest := by
  constructor
  · intro h
    refine ⟨φ.isAcyclic_iff.mp h.1, fun x₁ x₂ y h₁ h₂ ↦ ?_⟩
    obtain ⟨u₁, rfl⟩ := φ.surjective x₁; obtain ⟨u₂, rfl⟩ := φ.surjective x₂
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact congrArg φ (h.2 u₁ u₂ v (φ.map_rel_iff.mp h₁) (φ.map_rel_iff.mp h₂))
  · intro h
    refine ⟨φ.isAcyclic_iff.mpr h.1, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    exact φ.injective (h.2 (φ u₁) (φ u₂) (φ v) (φ.map_rel_iff.mpr h₁) (φ.map_rel_iff.mpr h₂))

/-- **Ancestor-of-child characterization**: if `F.Adj v c` in an out-forest `F`, then `u` is an
ancestor of `c` if and only if `u = c` or `u` is an ancestor of `v`. -/
theorem IsOutForest.reflTransGen_iff_of_adj {F : Digraph V} (h : F.IsOutForest) {u v c : V}
    (hvc : F.Adj v c) : ReflTransGen F.Adj u c ↔ u = c ∨ ReflTransGen F.Adj u v := by
  constructor
  · intro huc
    cases huc with
    | refl => exact .inl rfl
    | @tail w _ huw hwc => rw [h.eq_of_adj_right hwc hvc] at huw; exact .inr huw
  · rintro (rfl | huv); exacts [.refl, huv.tail hvc]

/-- **Tree-order comparable-ancestors property**: in an out-forest, any two ancestors of a common
vertex `w` are comparable under `Relation.ReflTransGen F.Adj`. -/
theorem IsOutForest.comparable_of_reflTransGen_right {F : Digraph V} (h : F.IsOutForest)
    {u v w : V} (huw : ReflTransGen F.Adj u w) (hvw : ReflTransGen F.Adj v w) :
    ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u := by
  induction huw generalizing v with
  | refl => exact .inr hvw
  | @tail x y hux hxy ih =>
    cases hvw with
    | refl => exact .inl (hux.tail hxy)
    | @tail z _ hvz hzy => rw [h.eq_of_adj_right hzy hxy] at hvz; exact ih hvz

/-- **Directed walk uniqueness**: in an out-forest, any two directed walks between the same
endpoints are equal. -/
theorem IsOutForest.eq_of_arrowWalk {F : Digraph V} (h : F.IsOutForest) {u v : V}
    (p q : TauCeti.ArrowWalk F.AdjHom u v) : p = q := by
  let _ : Quiver V := ⟨F.AdjHom⟩
  induction p with
  | nil =>
    have hlen : q.length = 0 := isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp h.isAcyclic u q
    cases q with
    | nil => rfl
    | cons _ _ => exact absurd hlen (Nat.succ_ne_zero _)
  | @cons x y p' e ih =>
    cases q with
    | nil =>
      have hlen : (p'.cons e).length = 0 :=
        isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp h.isAcyclic _ (p'.cons e)
      exact absurd hlen (Nat.succ_ne_zero _)
    | @cons z _ q' e' =>
      have hzx : z = x := h.eq_of_adj_right e'.down e.down
      subst hzx
      cases e
      cases e'
      exact congrArg (fun r ↦ TauCeti.ArrowWalk.cons r _) (ih q')

/-- In an out-forest, the type of directed walks between any two vertices is a subsingleton. -/
theorem IsOutForest.arrowWalk_subsingleton {F : Digraph V} (h : F.IsOutForest) (u v : V) :
    Subsingleton (TauCeti.ArrowWalk F.AdjHom u v) :=
  ⟨fun p q ↦ h.eq_of_arrowWalk p q⟩

/-- Once an undirected trail in the underlying simple graph of an out-forest enters a vertex along a
forward arc `(prev, x)` not repeated by the trail, every subsequent step is also a forward arc. -/
private lemma IsOutForest.reflTransGen_of_isTrail_of_adj {F : Digraph V} (h : F.IsOutForest)
    {prev x y : V} (hpx : F.Adj prev x) (p : F.toSimpleGraphInclusive.Walk x y)
    (htrail : p.IsTrail) (hnot : s(prev, x) ∉ p.edges) : ReflTransGen F.Adj x y := by
  induction p generalizing prev with
  | nil => exact .refl
  | @cons u v w huv p' ih =>
    have hnodup := htrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hne : prev ≠ v := by
      intro heq
      apply hnot.1
      rw [heq, Sym2.eq_swap]
    have hfwd : F.Adj u v := by
      rcases huv.2 with hdir | hrev
      · exact hdir
      · exact (hne (h.eq_of_adj_right hpx hrev)).elim
    exact ReflTransGen.head hfwd (ih hfwd ⟨hnodup.2⟩ hnodup.1)

/-- **Underlying forest theorem**: the inclusive underlying simple graph of any out-forest is
acyclic (an undirected forest), on an arbitrary vertex type. -/
theorem IsOutForest.isAcyclic_toSimpleGraphInclusive {F : Digraph V} (h : F.IsOutForest) :
    F.toSimpleGraphInclusive.IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hvw p' =>
    have hnodup := hc.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rcases hvw.2 with hfwd | hrev
    · have hwv : ReflTransGen F.Adj w v :=
        h.reflTransGen_of_isTrail_of_adj hfwd p' ⟨hnodup.2⟩ hnodup.1
      exact h.isAcyclic v (TransGen.head' hfwd hwv)
    · have hrev_trail : p'.reverse.IsTrail := ⟨by
        rw [SimpleGraph.Walk.edges_reverse]
        exact List.nodup_reverse.mpr hnodup.2⟩
      have hrev_not : s(w, v) ∉ p'.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
        exact hnodup.1
      have hvw' : ReflTransGen F.Adj v w :=
        h.reflTransGen_of_isTrail_of_adj hrev p'.reverse hrev_trail hrev_not
      exact h.isAcyclic w (TransGen.head' hrev hvw')

end OutForest

section RootsAndLeaves
variable {V : Type*}

/-- The set of root vertices (sources, having no incoming arcs) of a digraph `F`. -/
def rootSet (F : Digraph V) : Set V := {v | F.IsSource v}

/-- Definitional unfolding of `Digraph.rootSet`. -/
lemma rootSet_def (F : Digraph V) : F.rootSet = {v | F.IsSource v} := rfl

/-- Membership characterization for `Digraph.rootSet`. -/
@[simp, grind =] theorem mem_rootSet_iff {F : Digraph V} {v : V} : v ∈ F.rootSet ↔ F.IsSource v :=
  .rfl

/-- Every vertex is a root of the empty digraph `⊥`. -/
@[simp] theorem rootSet_bot : (⊥ : Digraph V).rootSet = Set.univ := by ext v; simp

/-- Digraph isomorphisms map `rootSet` onto `rootSet`. -/
theorem Iso.rootSet_image {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    φ '' F.rootSet = E.rootSet := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩; exact φ.isSource_iff.mpr hv
  · obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, φ.isSource_iff.mp hw, rfl⟩

/-- The set of leaf vertices (sinks, having no outgoing arcs) of a digraph `F`. -/
def leafSet (F : Digraph V) : Set V := {v | F.IsSink v}

/-- Definitional unfolding of `Digraph.leafSet`. -/
lemma leafSet_def (F : Digraph V) : F.leafSet = {v | F.IsSink v} := rfl

/-- Membership characterization for `Digraph.leafSet`. -/
@[simp, grind =] theorem mem_leafSet_iff {F : Digraph V} {v : V} : v ∈ F.leafSet ↔ F.IsSink v :=
  .rfl

/-- Every vertex is a leaf of the empty digraph `⊥`. -/
@[simp] theorem leafSet_bot : (⊥ : Digraph V).leafSet = Set.univ := by ext v; simp

/-- Digraph isomorphisms map `leafSet` onto `leafSet`. -/
theorem Iso.leafSet_image {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    φ '' F.leafSet = E.leafSet := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩; exact φ.isSink_iff.mpr hv
  · obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, φ.isSink_iff.mp hw, rfl⟩

/-- The number of leaves (sinks) of a digraph `F`, defined as `F.leafSet.ncard`. -/
noncomputable def leafCount (F : Digraph V) : ℕ := F.leafSet.ncard

/-- Definitional unfolding of `Digraph.leafCount`. -/
lemma leafCount_def (F : Digraph V) : F.leafCount = F.leafSet.ncard := rfl

/-- On a decidable sink predicate, `F.leafCount` equals `#{v : V | F.IsSink v}`. -/
theorem leafCount_eq_card_filter [Fintype V] (F : Digraph V) [DecidablePred F.IsSink] :
    F.leafCount = #{v : V | F.IsSink v} := by
  rw [leafCount_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- The leaf count of a finite digraph is at most `Fintype.card V`. -/
theorem leafCount_le_card [Fintype V] (F : Digraph V) : F.leafCount ≤ Fintype.card V := by
  classical rw [leafCount_eq_card_filter]; exact Finset.card_le_univ _

/-- In the empty digraph `⊥`, every vertex is a leaf. -/
@[simp] theorem leafCount_bot [Fintype V] : (⊥ : Digraph V).leafCount = Fintype.card V := by
  classical rw [leafCount_eq_card_filter]; simp

/-- Digraph isomorphisms preserve `leafCount`. -/
theorem Iso.leafCount_eq {W : Type*} {F : Digraph V} {E : Digraph W}
    (φ : F.Iso E) : E.leafCount = F.leafCount := by
  rw [leafCount_def, leafCount_def, ← φ.leafSet_image,
    Set.ncard_image_of_injective _ φ.injective]

/-- In any finite acyclic digraph `D`, every vertex `v` reaches at least one sink `l`. -/
theorem IsAcyclic.exists_isSink_reflTransGen [Finite V] {D : Digraph V} (h : D.IsAcyclic)
    (v : V) : ∃ l : V, D.IsSink l ∧ ReflTransGen D.Adj v l := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨h⟩
  let S : Set V := {w | ReflTransGen D.Adj v w}
  obtain ⟨l, hlS, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min S ⟨v, .refl⟩
  exact ⟨l, fun w hlw ↦ hmin w (hlS.tail hlw) (.single hlw), hlS⟩

/-- In any finite acyclic digraph `D`, every vertex `v` is reachable from at least one source
`r`. -/
theorem IsAcyclic.exists_isSource_reflTransGen [Finite V] {D : Digraph V} (h : D.IsAcyclic)
    (v : V) : ∃ r : V, D.IsSource r ∧ ReflTransGen D.Adj r v := by
  obtain ⟨r, hr, hvr⟩ := h.reverse.exists_isSink_reflTransGen v
  exact ⟨r, isSink_reverse_iff.mp hr, reflTransGen_reverse_iff.mp hvr⟩

/-- In a finite out-forest, every vertex reaches at least one leaf (sink). -/
theorem IsOutForest.exists_isSink_reflTransGen [Finite V] {F : Digraph V} (h : F.IsOutForest)
    (v : V) : ∃ l : V, F.IsSink l ∧ ReflTransGen F.Adj v l :=
  h.isAcyclic.exists_isSink_reflTransGen v

/-- **Unique reaching root**: in a finite out-forest, every vertex `v` is reachable from a unique
root (source) `r`. -/
theorem IsOutForest.existsUnique_root_reflTransGen [Finite V] {F : Digraph V} (h : F.IsOutForest)
    (v : V) : ∃! r : V, F.IsSource r ∧ ReflTransGen F.Adj r v := by
  obtain ⟨r, hr, hrv⟩ := h.isAcyclic.exists_isSource_reflTransGen v
  refine ⟨r, ⟨hr, hrv⟩, fun r' ⟨hr', hr'v⟩ ↦ ?_⟩
  rcases h.comparable_of_reflTransGen_right hr'v hrv with hr'r | hrr'
  · exact hr.eq_of_reflTransGen hr'r
  · exact (hr'.eq_of_reflTransGen hrr').symm

/-- In an out-forest, if a root `r` reaches `u` and `v` lies in the same weakly connected component
as `u`, then `r` also reaches `v`. -/
theorem IsOutForest.reflTransGen_of_isSource_of_toWCC_eq {F : Digraph V} (h : F.IsOutForest)
    {r u v : V} (hr : F.IsSource r) (hru : ReflTransGen F.Adj r u)
    (hwcc : F.toWCC u = F.toWCC v) : ReflTransGen F.Adj r v := by
  obtain ⟨p⟩ := toWCC_eq_iff_reachable.mp hwcc
  clear hwcc
  induction p with
  | nil => exact hru
  | @cons x y z hxy p' ih =>
    rcases hxy.2 with hfwd | hrev
    · exact ih (hru.tail hfwd)
    · rcases (h.reflTransGen_iff_of_adj hrev).mp hru with rfl | hry
      · exact (hr y hrev).elim
      · exact ih hry

/-- In an out-forest, two roots lying in the same weakly connected component are equal. -/
theorem IsOutForest.eq_of_isSource_of_toWCC_eq {F : Digraph V} (h : F.IsOutForest) {r₁ r₂ : V}
    (hr₁ : F.IsSource r₁) (hr₂ : F.IsSource r₂) (hwcc : F.toWCC r₁ = F.toWCC r₂) : r₁ = r₂ :=
  hr₂.eq_of_reflTransGen (h.reflTransGen_of_isSource_of_toWCC_eq hr₁ .refl hwcc)

/-- Two roots of an out-forest belong to the same weakly connected component if and only if they
are equal. -/
theorem IsOutForest.toWCC_eq_iff_of_mem_rootSet {F : Digraph V} (h : F.IsOutForest) {r₁ r₂ : V}
    (hr₁ : r₁ ∈ F.rootSet) (hr₂ : r₂ ∈ F.rootSet) : F.toWCC r₁ = F.toWCC r₂ ↔ r₁ = r₂ :=
  ⟨h.eq_of_isSource_of_toWCC_eq hr₁ hr₂, congrArg F.toWCC⟩

/-- **Unique component root**: in a finite out-forest, every weakly connected component `W`
contains a unique root `r` (which reaches every vertex in `W`). -/
theorem IsOutForest.existsUnique_root_in_wcc [Finite V] {F : Digraph V} (h : F.IsOutForest)
    (W : F.WCC) : ∃! r : V, r ∈ W.carrier ∧ F.IsSource r := by
  obtain ⟨v, hv⟩ := W.carrier_nonempty
  obtain ⟨r, ⟨hr, hrv⟩, -⟩ := h.existsUnique_root_reflTransGen v
  have hrW : r ∈ W.carrier := (toWCC_eq_of_reflTransGen hrv).trans hv
  refine ⟨r, ⟨hrW, hr⟩, fun r' ⟨hr'W, hr'⟩ ↦ ?_⟩
  exact h.eq_of_isSource_of_toWCC_eq hr' hr (hr'W.trans hrW.symm)

/-- In an out-forest, a root lying in a weakly connected component `W` reaches every vertex of `W`.
-/
theorem IsOutForest.reflTransGen_of_isSource_of_mem_carrier {F : Digraph V} (h : F.IsOutForest)
    {W : F.WCC} {r v : V} (hrW : r ∈ W.carrier) (hr : F.IsSource r) (hvW : v ∈ W.carrier) :
    ReflTransGen F.Adj r v :=
  h.reflTransGen_of_isSource_of_toWCC_eq hr .refl (hrW.trans hvW.symm)

end RootsAndLeaves

section Antichains
variable {V : Type*}

private lemma iso_reflTransGen_iff {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E)
    {u v : V} : ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen F.Adj u v := by
  constructor
  · intro h
    have hmap : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen F.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [RelIso.symm_apply_apply] using hmap h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- A subset `A : Set V` is an antichain of a digraph `F` if no two distinct vertices of `A` are
comparable under directed reachability `Relation.ReflTransGen F.Adj`. -/
def IsAntichain (F : Digraph V) (A : Set V) : Prop :=
  _root_.IsAntichain (Relation.ReflTransGen F.Adj) A

/-- Definitional unfolding of `Digraph.IsAntichain`. -/
lemma isAntichain_def (F : Digraph V) (A : Set V) :
    F.IsAntichain A = _root_.IsAntichain (Relation.ReflTransGen F.Adj) A := rfl

/-- Characterization of `Digraph.IsAntichain` via pairwise non-reachability of distinct
vertices. -/
@[grind =] theorem isAntichain_iff {F : Digraph V} {A : Set V} :
    F.IsAntichain A ↔ ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → u ≠ v → ¬ ReflTransGen F.Adj u v := .rfl

/-- Comparable elements of an antichain must be equal. -/
theorem IsAntichain.eq_of_reflTransGen {F : Digraph V} {A : Set V} (hA : F.IsAntichain A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : ReflTransGen F.Adj u v) : u = v :=
  _root_.IsAntichain.eq hA hu hv huv

/-- The empty set is an antichain of every digraph. -/
@[simp] theorem isAntichain_empty (F : Digraph V) : F.IsAntichain ∅ := _root_.IsAntichain.empty

/-- Every singleton set is an antichain of every digraph. -/
@[simp] theorem isAntichain_singleton (F : Digraph V) (v : V) : F.IsAntichain {v} :=
  _root_.IsAntichain.singleton

/-- Every subset of an antichain is an antichain. -/
theorem IsAntichain.subset {F : Digraph V} {A B : Set V} (hB : F.IsAntichain B) (hAB : A ⊆ B) :
    F.IsAntichain A := _root_.IsAntichain.subset hB hAB

/-- The set of all roots (sources) of any digraph is an antichain. -/
theorem isAntichain_rootSet (F : Digraph V) : F.IsAntichain F.rootSet :=
  fun _ _ _ hv hne huv ↦ hne (hv.eq_of_reflTransGen huv)

/-- The set of all leaves (sinks) of any digraph is an antichain. -/
theorem isAntichain_leafSet (F : Digraph V) : F.IsAntichain F.leafSet :=
  fun _ hu _ _ hne huv ↦ hne (hu.eq_of_reflTransGen huv).symm

/-- Digraph isomorphisms preserve and reflect antichains under image. -/
theorem Iso.isAntichain_image_iff {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E)
    {A : Set V} : E.IsAntichain (φ '' A) ↔ F.IsAntichain A := by
  constructor
  · intro hE u hu v hv hne huv
    exact hE ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.injective.ne hne) ((iso_reflTransGen_iff φ).mpr huv)
  · intro hF x hx y hy hne hxy
    rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
    exact hF hu hv (fun heq ↦ hne (congrArg φ heq)) ((iso_reflTransGen_iff φ).mp hxy)

/-- In an out-forest, the children `F.outNeighborSet v` of any vertex `v` form an antichain. -/
theorem IsOutForest.isAntichain_outNeighborSet {F : Digraph V} (h : F.IsOutForest) (v : V) :
    F.IsAntichain (F.outNeighborSet v) := by
  intro c₁ hc₁ c₂ hc₂ hne hc₁c₂
  rcases (h.reflTransGen_iff_of_adj hc₂).mp hc₁c₂ with rfl | hc₁v
  · exact hne rfl
  · exact h.isAcyclic v (TransGen.head' hc₁ hc₁v)

/-- In an out-forest, any antichain containing `v` is disjoint from `F.outNeighborSet v`. -/
theorem IsOutForest.disjoint_outNeighborSet_of_isAntichain {F : Digraph V} (h : F.IsOutForest)
    {A : Set V} (hA : F.IsAntichain A) {v : V} (hv : v ∈ A) : Disjoint A (F.outNeighborSet v) := by
  refine Set.disjoint_left.mpr fun u hu hvu ↦ ?_
  have heq : v = u := hA.eq_of_reflTransGen hv hu (.single hvu)
  exact h.isLoopless v (heq ▸ hvu)

/-- **Child-replacement proposition**: in an out-forest `F`, replacing a member `v` of an
antichain `A` by its set of children `F.outNeighborSet v` yields another antichain. -/
theorem IsOutForest.isAntichain_replace_children {F : Digraph V} (h : F.IsOutForest) {A : Set V}
    (hA : F.IsAntichain A) {v : V} (hv : v ∈ A) :
    F.IsAntichain ((A \ {v}) ∪ F.outNeighborSet v) := by
  intro x hx y hy hne hxy
  rcases hx with ⟨hxA, hxv⟩ | hxC <;> rcases hy with ⟨hyA, hyv⟩ | hyC
  · exact hA hxA hyA hne hxy
  · rcases (h.reflTransGen_iff_of_adj hyC).mp hxy with rfl | hxv'
    · exact hne rfl
    · exact hA hxA hv hxv hxv'
  · exact hA hv hyA (Ne.symm hyv) (ReflTransGen.head hxC hxy)
  · exact h.isAntichain_outNeighborSet v hxC hyC hne hxy

/-- **Antichain-leaf bound (`Set.ncard` form)**: in a finite out-forest, every antichain has
cardinality at most `F.leafCount`. -/
theorem IsOutForest.ncard_le_leafCount_of_isAntichain [Finite V] {F : Digraph V}
    (h : F.IsOutForest) {A : Set V} (hA : F.IsAntichain A) : A.ncard ≤ F.leafCount := by
  let f : V → V := fun v ↦ (h.exists_isSink_reflTransGen v).choose
  have hf_sink : ∀ v, F.IsSink (f v) := fun v ↦ (h.exists_isSink_reflTransGen v).choose_spec.1
  have hf_reach : ∀ v, ReflTransGen F.Adj v (f v) :=
    fun v ↦ (h.exists_isSink_reflTransGen v).choose_spec.2
  have hinj : Set.InjOn f A := by
    intro u hu v hv heq
    have hvf : ReflTransGen F.Adj v (f u) := heq ▸ hf_reach v
    rcases h.comparable_of_reflTransGen_right (hf_reach u) hvf with huv | hvu
    · exact hA.eq_of_reflTransGen hu hv huv
    · exact (hA.eq_of_reflTransGen hv hu hvu).symm
  rw [leafCount_def]
  exact Set.ncard_le_ncard_of_injOn f (fun v _ ↦ hf_sink v) hinj (Set.toFinite _)

/-- **Antichain-leaf bound (`Finset.card` form)**: in a finite out-forest, every finite antichain
has cardinality at most `F.leafCount`. -/
theorem IsOutForest.card_le_leafCount_of_isAntichain [Finite V] {F : Digraph V}
    (h : F.IsOutForest) {A : Finset V} (hA : F.IsAntichain (A : Set V)) :
    A.card ≤ F.leafCount := by
  rw [← Set.ncard_coe_finset]; exact h.ncard_le_leafCount_of_isAntichain hA

end Antichains

section HeightAndBounds
variable {V : Type*}

private lemma length_eq_zero_of_isSink {F : Digraph V} {v l : V} (hv : F.IsSink v)
    (p : TauCeti.ArrowWalk F.AdjHom v l) : p.length = 0 := by
  let _ : Quiver V := ⟨F.AdjHom⟩
  induction p with
  | nil => rfl
  | @cons u _ q e ih =>
    have hq0 : q.length = 0 := ih
    cases q with
    | nil => exact (hv _ e.down).elim
    | cons _ _ => exact absurd hq0 (Nat.succ_ne_zero _)

private lemma length_arrowWalk_le_card_of_isAcyclic [Finite V] {F : Digraph V} (h : F.IsAcyclic)
    {u v : V} (p : TauCeti.ArrowWalk F.AdjHom u v) : p.length ≤ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (h.isPath_arrowWalk p)
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨F.AdjHom⟩ u v p
  rw [Nat.card_eq_fintype_card]; omega

/-- The height of a vertex `v` in a digraph `F`, defined as the supremum of lengths of directed
walks from `v` to a sink (leaf) of `F`. On finite acyclic digraphs, the supremum is attained. -/
noncomputable def vertexHeight (F : Digraph V) (v : V) : ℕ :=
  sSup {n : ℕ | ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l), F.IsSink l ∧ p.length = n}

/-- Definitional unfolding of `Digraph.vertexHeight`. -/
lemma vertexHeight_def (F : Digraph V) (v : V) :
    F.vertexHeight v =
      sSup {n : ℕ | ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l), F.IsSink l ∧ p.length = n} :=
  rfl

/-- Every sink (leaf) has vertex height `0`. -/
theorem vertexHeight_of_isSink {F : Digraph V} {v : V} (hv : F.IsSink v) :
    F.vertexHeight v = 0 := by
  rw [vertexHeight_def]
  have hset : {n : ℕ | ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l),
      F.IsSink l ∧ p.length = n} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hn ↦ ⟨v, TauCeti.ArrowWalk.nil v, hv, hn.symm⟩⟩
    rintro ⟨_, p, -, rfl⟩; exact length_eq_zero_of_isSink hv p
  rw [hset, csSup_singleton]

/-- Every vertex of the empty digraph `⊥` has height `0`. -/
@[simp] theorem vertexHeight_bot (v : V) : (⊥ : Digraph V).vertexHeight v = 0 :=
  vertexHeight_of_isSink (isSink_bot v)

private lemma bddAbove_vertexHeight_set [Finite V] {F : Digraph V} (h : F.IsAcyclic) (v : V) :
    BddAbove {n : ℕ | ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l),
      F.IsSink l ∧ p.length = n} :=
  ⟨Nat.card V, by rintro n ⟨_, p, -, rfl⟩; exact length_arrowWalk_le_card_of_isAcyclic h p⟩

private lemma nonempty_vertexHeight_set [Finite V] {F : Digraph V} (h : F.IsAcyclic) (v : V) :
    {n : ℕ | ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l),
      F.IsSink l ∧ p.length = n}.Nonempty := by
  obtain ⟨l, hl, hvl⟩ := h.exists_isSink_reflTransGen v
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvl
  exact ⟨p.length, l, p, hl, rfl⟩

/-- In a finite acyclic digraph, the length of any directed walk from `v` to a sink is at most
`F.vertexHeight v`. -/
theorem length_le_vertexHeight_of_isSink [Finite V] {F : Digraph V} (h : F.IsAcyclic) {v l : V}
    (hl : F.IsSink l) (p : TauCeti.ArrowWalk F.AdjHom v l) : p.length ≤ F.vertexHeight v :=
  le_csSup (bddAbove_vertexHeight_set h v) ⟨l, p, hl, rfl⟩

/-- In a finite acyclic digraph, the height `F.vertexHeight v` is attained by a directed walk from
`v` to some sink `l`. -/
theorem exists_isSink_arrowWalk_length_eq_vertexHeight [Finite V] {F : Digraph V}
    (h : F.IsAcyclic) (v : V) :
    ∃ (l : V) (p : TauCeti.ArrowWalk F.AdjHom v l), F.IsSink l ∧ p.length = F.vertexHeight v :=
  Nat.sSup_mem (nonempty_vertexHeight_set h v) (bddAbove_vertexHeight_set h v)

/-- Along any arc `F.Adj u v` in a finite acyclic digraph,
`F.vertexHeight v + 1 ≤ F.vertexHeight u`. -/
theorem succ_vertexHeight_le_of_adj [Finite V] {F : Digraph V} (h : F.IsAcyclic) {u v : V}
    (huv : F.Adj u v) : F.vertexHeight v + 1 ≤ F.vertexHeight u := by
  let _ : Quiver V := ⟨F.AdjHom⟩
  obtain ⟨l, p, hl, hp⟩ := exists_isSink_arrowWalk_length_eq_vertexHeight h v
  let q : TauCeti.ArrowWalk F.AdjHom u l :=
    ((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩).comp p
  have hq : q.length = p.length + 1 := by
    change (@Quiver.Path.comp V ⟨F.AdjHom⟩ u v l
      ((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩) p).length = p.length + 1
    rw [Quiver.Path.length_comp]
    simp [Nat.add_comm]
  rw [← hp, ← hq]
  exact length_le_vertexHeight_of_isSink h hl q

/-- In a finite acyclic digraph, a vertex has height `0` if and only if it is a sink (leaf). -/
theorem vertexHeight_eq_zero_iff_isSink [Finite V] {F : Digraph V} (h : F.IsAcyclic) {v : V} :
    F.vertexHeight v = 0 ↔ F.IsSink v := by
  refine ⟨fun h0 w hvw ↦ ?_, vertexHeight_of_isSink⟩
  have hle := succ_vertexHeight_le_of_adj h hvw
  omega

/-- In a finite acyclic digraph, a vertex has positive height if and only if it is not a sink. -/
theorem vertexHeight_pos_iff_not_isSink [Finite V] {F : Digraph V} (h : F.IsAcyclic) {v : V} :
    0 < F.vertexHeight v ↔ ¬ F.IsSink v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vertexHeight_eq_zero_iff_isSink h]

/-- Digraph isomorphisms preserve vertex heights on arbitrary vertex types. -/
theorem Iso.vertexHeight_eq {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E) (v : V) :
    E.vertexHeight (φ v) = F.vertexHeight v := by
  rw [vertexHeight_def, vertexHeight_def]
  congr 1
  ext n
  constructor
  · rintro ⟨l, p, hl, rfl⟩
    let q : TauCeti.ArrowWalk F.AdjHom (φ.symm (φ v)) (φ.symm l) :=
      Hom.mapArrowWalk φ.symm.toRelEmbedding.toRelHom p
    have hv : φ.symm (φ v) = v := φ.symm_apply_apply v
    have hcast : ∀ {a b : V} (hab : a = b) (r : TauCeti.ArrowWalk F.AdjHom a (φ.symm l)),
        (hab ▸ r).length = r.length := by rintro a _ rfl _; rfl
    refine ⟨φ.symm l, hv ▸ q, ?_, ?_⟩
    · have hl' : E.IsSink (φ (φ.symm l)) := by simpa using hl
      exact φ.isSink_iff.mp hl'
    · rw [hcast hv q]
      exact Hom.length_mapArrowWalk φ.symm.toRelEmbedding.toRelHom p
  · rintro ⟨l, p, hl, rfl⟩
    exact ⟨φ l, Hom.mapArrowWalk φ.toRelEmbedding.toRelHom p, φ.isSink_iff.mpr hl,
      Hom.length_mapArrowWalk φ.toRelEmbedding.toRelHom p⟩

/-- The maximum total vertex height over all finite antichains of a digraph `F`. -/
noncomputable def antichainHeightBound (F : Digraph V) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset V, F.IsAntichain (A : Set V) ∧ ∑ v ∈ A, F.vertexHeight v = m}

/-- Definitional unfolding of `Digraph.antichainHeightBound`. -/
lemma antichainHeightBound_def (F : Digraph V) :
    F.antichainHeightBound =
      sSup {m : ℕ | ∃ A : Finset V, F.IsAntichain (A : Set V) ∧ ∑ v ∈ A, F.vertexHeight v = m} :=
  rfl

private lemma bddAbove_antichainHeightBound_set [Finite V] (F : Digraph V) :
    BddAbove {m : ℕ | ∃ A : Finset V, F.IsAntichain (A : Set V) ∧
      ∑ v ∈ A, F.vertexHeight v = m} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨∑ v : V, F.vertexHeight v, ?_⟩
  rintro m ⟨A, -, rfl⟩
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma nonempty_antichainHeightBound_set (F : Digraph V) :
    {m : ℕ | ∃ A : Finset V, F.IsAntichain (A : Set V) ∧
      ∑ v ∈ A, F.vertexHeight v = m}.Nonempty :=
  ⟨0, ∅, by simp, by simp⟩

/-- The total height of any antichain `A` is at most `F.antichainHeightBound`. -/
theorem sum_vertexHeight_le_antichainHeightBound [Finite V] {F : Digraph V} {A : Finset V}
    (hA : F.IsAntichain (A : Set V)) : ∑ v ∈ A, F.vertexHeight v ≤ F.antichainHeightBound :=
  le_csSup (bddAbove_antichainHeightBound_set F) ⟨A, hA, rfl⟩

/-- There exists an antichain `A` whose total height attains `F.antichainHeightBound`. -/
theorem exists_isAntichain_sum_vertexHeight_eq [Finite V] (F : Digraph V) :
    ∃ A : Finset V, F.IsAntichain (A : Set V) ∧
      ∑ v ∈ A, F.vertexHeight v = F.antichainHeightBound :=
  Nat.sSup_mem (nonempty_antichainHeightBound_set F) (bddAbove_antichainHeightBound_set F)

/-- The height of any single vertex `v` is at most `F.antichainHeightBound`. -/
theorem vertexHeight_le_antichainHeightBound [Finite V] (F : Digraph V) (v : V) :
    F.vertexHeight v ≤ F.antichainHeightBound := by
  simpa using sum_vertexHeight_le_antichainHeightBound (A := {v}) (by simp)

/-- Upper-bound characterization of `F.antichainHeightBound`: `F.antichainHeightBound ≤ k` if and
only if every antichain has total height at most `k`. -/
theorem antichainHeightBound_le_iff [Finite V] {F : Digraph V} {k : ℕ} :
    F.antichainHeightBound ≤ k ↔
      ∀ A : Finset V, F.IsAntichain (A : Set V) → ∑ v ∈ A, F.vertexHeight v ≤ k := by
  refine ⟨fun h A hA ↦ (sum_vertexHeight_le_antichainHeightBound hA).trans h, fun h ↦ ?_⟩
  obtain ⟨A, hA, hsum⟩ := exists_isAntichain_sum_vertexHeight_eq F
  exact hsum ▸ h A hA

/-- The empty digraph `⊥` has `antichainHeightBound = 0`. -/
@[simp] theorem antichainHeightBound_bot [Finite V] :
    (⊥ : Digraph V).antichainHeightBound = 0 :=
  Nat.eq_zero_of_le_zero (antichainHeightBound_le_iff.mpr fun _ _ ↦ by simp)

/-- Digraph isomorphisms preserve `antichainHeightBound`. -/
theorem Iso.antichainHeightBound_eq {W : Type*} {F : Digraph V}
    {E : Digraph W} (φ : F.Iso E) : E.antichainHeightBound = F.antichainHeightBound := by
  rw [antichainHeightBound_def, antichainHeightBound_def]
  congr 1
  ext m
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.map φ.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · have hcoe : ((B.map φ.symm.toEquiv.toEmbedding : Finset V) : Set V) =
          φ.symm '' (B : Set W) := by simp
      rw [hcoe]
      exact (Iso.isAntichain_image_iff φ.symm).mpr hB
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hEq := φ.vertexHeight_eq (φ.symm w)
      simpa using hEq.symm
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map φ.toEquiv.toEmbedding, ?_, ?_⟩
    · have hcoe : ((A.map φ.toEquiv.toEmbedding : Finset W) : Set W) = φ '' (A : Set V) := by simp
      rw [hcoe]
      exact (Iso.isAntichain_image_iff φ).mpr hA
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun v _ ↦ φ.vertexHeight_eq v

private lemma reflTransGen_of_mem_vertices {F : Digraph V} {u v x : V}
    (p : TauCeti.ArrowWalk F.AdjHom u v) (hx : x ∈ p.vertices) : ReflTransGen F.Adj u x := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    exact hx ▸ .refl
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hxq | rfl
    · exact ih hxq
    · exact (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩).tail e.down

private lemma not_isSink_of_mem_dropLast_vertices {F : Digraph V} {u v x : V}
    (p : TauCeti.ArrowWalk F.AdjHom u v) (hx : x ∈ p.vertices.dropLast) : ¬ F.IsSink x := by
  induction p with
  | nil => simp at hx
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hx
    have hne : TauCeti.ArrowWalk.vertices q ≠ [] := by
      intro hnil
      have hmem : w ∈ TauCeti.ArrowWalk.vertices q :=
        @Quiver.Path.end_mem_vertices V ⟨F.AdjHom⟩ u w q
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    have hlast : (TauCeti.ArrowWalk.vertices q).getLast hne = w := by
      have hget : (TauCeti.ArrowWalk.vertices q).getLast? = some w :=
        TauCeti.ArrowWalk.vertices_getLast? q
      rw [List.getLast?_eq_some_getLast hne] at hget
      exact Option.some.inj hget
    rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton, hlast] at hx
    rcases hx with hxdrop | rfl
    · exact ih hxdrop
    · exact fun hs ↦ hs z e.down

/-- For any antichain `A` of a finite out-forest `F`, the sum of heights of vertices in `A` plus
`F.leafCount` is at most `Fintype.card V`. -/
theorem IsOutForest.sum_vertexHeight_add_leafCount_le_card [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) {A : Finset V} (hA : F.IsAntichain (A : Set V)) :
    (∑ v ∈ A, F.vertexHeight v) + F.leafCount ≤ Fintype.card V := by
  classical
  let l : V → V := fun v ↦ (exists_isSink_arrowWalk_length_eq_vertexHeight h.isAcyclic v).choose
  let p : ∀ v : V, TauCeti.ArrowWalk F.AdjHom v (l v) :=
    fun v ↦ (exists_isSink_arrowWalk_length_eq_vertexHeight h.isAcyclic v).choose_spec.choose
  have hp_len : ∀ v : V, (p v).length = F.vertexHeight v :=
    fun v ↦ (exists_isSink_arrowWalk_length_eq_vertexHeight h.isAcyclic v).choose_spec.choose_spec.2
  let S : V → Finset V := fun v ↦ ((p v).vertices.dropLast).toFinset
  have hS_card : ∀ v : V, (S v).card = F.vertexHeight v := by
    intro v
    have hnodup : (p v).vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def (p v)).mp (h.isAcyclic.isPath_arrowWalk (p v))
    have hnodup_drop : (p v).vertices.dropLast.Nodup :=
      hnodup.sublist (List.dropLast_sublist _)
    have hlen : (p v).vertices.length = (p v).length + 1 :=
      @Quiver.Path.vertices_length V ⟨F.AdjHom⟩ v (l v) (p v)
    rw [List.toFinset_card_of_nodup hnodup_drop, List.length_dropLast, hlen, Nat.add_sub_cancel,
      hp_len v]
  have hS_disj : Set.PairwiseDisjoint (A : Set V) S := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr fun x hxu hxv ↦ hne ?_
    have hxu' : x ∈ (p u).vertices := List.dropLast_subset _ (List.mem_toFinset.mp hxu)
    have hxv' : x ∈ (p v).vertices := List.dropLast_subset _ (List.mem_toFinset.mp hxv)
    have hux : ReflTransGen F.Adj u x := reflTransGen_of_mem_vertices (p u) hxu'
    have hvx : ReflTransGen F.Adj v x := reflTransGen_of_mem_vertices (p v) hxv'
    rcases h.comparable_of_reflTransGen_right hux hvx with huv | hvu
    · exact hA.eq_of_reflTransGen hu hv huv
    · exact (hA.eq_of_reflTransGen hv hu hvu).symm
  let I : Finset V := A.biUnion S
  let L : Finset V := Finset.univ.filter F.IsSink
  have hIL : Disjoint I L := by
    refine Finset.disjoint_left.mpr fun x hxI hxL ↦ ?_
    obtain ⟨v, -, hxv⟩ := Finset.mem_biUnion.mp hxI
    exact not_isSink_of_mem_dropLast_vertices (p v) (List.mem_toFinset.mp hxv)
      (Finset.mem_filter.mp hxL).2
  have hI_card : I.card = ∑ v ∈ A, F.vertexHeight v := by
    rw [Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun v _ ↦ hS_card v
  have hL_card : L.card = F.leafCount := (leafCount_eq_card_filter F).symm
  calc
    (∑ v ∈ A, F.vertexHeight v) + F.leafCount = I.card + L.card := by rw [hI_card, hL_card]
    _ = (I ∪ L).card := (Finset.card_union_of_disjoint hIL).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- **Antichain height bound (additive form)**: in every finite out-forest `F`,
`F.antichainHeightBound + F.leafCount ≤ Fintype.card V`. -/
theorem IsOutForest.antichainHeightBound_add_leafCount_le_card [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) : F.antichainHeightBound + F.leafCount ≤ Fintype.card V := by
  obtain ⟨A, hA, hsum⟩ := exists_isAntichain_sum_vertexHeight_eq F
  rw [← hsum]
  exact h.sum_vertexHeight_add_leafCount_le_card hA

/-- **Antichain height bound (subtraction form)**: in every finite out-forest `F`,
`F.antichainHeightBound ≤ Fintype.card V - F.leafCount`. -/
theorem IsOutForest.antichainHeightBound_le_card_sub_leafCount [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) : F.antichainHeightBound ≤ Fintype.card V - F.leafCount :=
  Nat.le_sub_of_add_le h.antichainHeightBound_add_leafCount_le_card

end HeightAndBounds

section Witnesses

/-- The directed out-star `outStarFinThree` on `Fin 3` is an out-forest. -/
theorem isOutForest_outStarFinThree : outStarFinThree.IsOutForest := by
  refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
    simp only [outStarFinThree_adj] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hwv with | tail _ h => simp at h
    · cases hwv with | tail _ h => simp at h
  · simp only [outStarFinThree_adj] at h₁ h₂
    rcases h₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- In `outStarFinThree`, vertex `1` is a leaf (sink). -/
theorem isSink_outStarFinThree_one : outStarFinThree.IsSink 1 := by intro w h; simp at h

/-- In `outStarFinThree`, vertex `2` is a leaf (sink). -/
theorem isSink_outStarFinThree_two : outStarFinThree.IsSink 2 := by intro w h; simp at h

/-- The leaf set of `outStarFinThree` is `{1, 2}`. -/
theorem leafSet_outStarFinThree : outStarFinThree.leafSet = {1, 2} := by
  ext v
  simp only [mem_leafSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, or_self, iff_false]
    intro h; exact h 1 (by simp)
  · simpa using isSink_outStarFinThree_one
  · simpa using isSink_outStarFinThree_two

/-- `outStarFinThree` has `leafCount = 2`. -/
theorem leafCount_outStarFinThree : outStarFinThree.leafCount = 2 := by
  rw [leafCount_def, leafSet_outStarFinThree]
  have hne : (1 : Fin 3) ≠ 2 := by decide
  rw [Set.ncard_pair hne]

/-- In `outStarFinThree`, vertex `1` has height `0`. -/
theorem vertexHeight_outStarFinThree_one : outStarFinThree.vertexHeight 1 = 0 :=
  vertexHeight_of_isSink isSink_outStarFinThree_one

/-- In `outStarFinThree`, vertex `2` has height `0`. -/
theorem vertexHeight_outStarFinThree_two : outStarFinThree.vertexHeight 2 = 0 :=
  vertexHeight_of_isSink isSink_outStarFinThree_two

/-- In `outStarFinThree`, the root `0` has height `1`. -/
theorem vertexHeight_outStarFinThree_zero : outStarFinThree.vertexHeight 0 = 1 := by
  let _ : Quiver (Fin 3) := ⟨outStarFinThree.AdjHom⟩
  apply le_antisymm
  · obtain ⟨l, p, hl, hp⟩ :=
      exists_isSink_arrowWalk_length_eq_vertexHeight isOutForest_outStarFinThree.isAcyclic 0
    rw [← hp]
    cases p with
    | nil => exact (hl 1 (by simp)).elim
    | @cons u _ q e =>
      have hu0 : u = 0 := by
        have hadj := e.down
        simp only [outStarFinThree_adj] at hadj
        rcases hadj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      subst hu0
      have hq0 : q.length = 0 :=
        isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp isOutForest_outStarFinThree.isAcyclic 0 q
      change q.length + 1 ≤ 1
      omega
  · have h01 : outStarFinThree.Adj 0 1 := by simp
    have hle := succ_vertexHeight_le_of_adj isOutForest_outStarFinThree.isAcyclic h01
    rw [vertexHeight_outStarFinThree_one] at hle
    exact hle

/-- `outStarFinThree` has `antichainHeightBound = 1` (witnessing sharpness of
`antichainHeightBound + leafCount ≤ Fintype.card V`). -/
theorem antichainHeightBound_outStarFinThree : outStarFinThree.antichainHeightBound = 1 := by
  apply le_antisymm
  · have hle := isOutForest_outStarFinThree.antichainHeightBound_add_leafCount_le_card
    rw [leafCount_outStarFinThree, Fintype.card_fin] at hle
    omega
  · rw [← vertexHeight_outStarFinThree_zero]
    exact vertexHeight_le_antichainHeightBound outStarFinThree 0

/-- The directed 3-cycle `cycleFinThree` is not an out-forest (it fails acyclicity even though
every vertex has indegree `1`). -/
theorem not_isOutForest_cycleFinThree : ¬ cycleFinThree.IsOutForest := by
  intro h
  have h01 : cycleFinThree.Adj 0 1 := by simp
  have h12 : cycleFinThree.Adj 1 2 := by simp
  have h20 : cycleFinThree.Adj 2 0 := by simp
  exact h.isAcyclic 0 (((TransGen.single h01).tail h12).tail h20)

/-- The reverse of `outStarFinThree` is acyclic. -/
theorem isAcyclic_reverse_outStarFinThree : outStarFinThree.reverse.IsAcyclic :=
  isOutForest_outStarFinThree.isAcyclic.reverse

/-- The reverse of `outStarFinThree` is acyclic yet not an out-forest (vertex `0` has two
distinct in-neighbors `1` and `2`). -/
theorem not_isOutForest_reverse_outStarFinThree : ¬ outStarFinThree.reverse.IsOutForest := by
  intro h
  have h10 : outStarFinThree.reverse.Adj 1 0 := by simp
  have h20 : outStarFinThree.reverse.Adj 2 0 := by simp
  have h12 : (1 : Fin 3) = 2 := h.eq_of_adj_right h10 h20
  exact absurd h12 (by decide)

end Witnesses

end Digraph
