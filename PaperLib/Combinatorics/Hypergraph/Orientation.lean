module

public import PaperLib.Combinatorics.Hypergraph.Defs

import PaperLib.Combinatorics.Hall.Multiplicity

/-!
# Hypergraph Orientations and Degree-Preserving In-Degree Bounds

This module develops orientations of undirected set-based hypergraphs (`Hypergraph V`), vertex
in-degrees and out-degrees, handshaking identities, Hall-type lower-bound orientation existence via
`Finset.exists_pairwiseDisjoint_subset_card_eq_of_sum_le`, and the degree-division bound
`d_H(v) / k ≤ d_o^-(v)` for bounded-rank hypergraphs.

## Main declarations

- `Hypergraph.Orientation`: an orientation of `H` choosing a head vertex `head e ∈ e` for every
  hyperedge `e ∈ E(H)`.
- `Hypergraph.Orientation.head_mem_vertexSet`, `Hypergraph.nonempty_orientation_iff`,
  `Hypergraph.isEmpty_orientation_of_empty_mem`, `Hypergraph.isEmpty_orientation_iff`,
  `Hypergraph.Orientation.ofEmpty`: existence, uniqueness on edgeless hypergraphs, and empty-edge
  obstruction for hypergraph orientations.
- `Hypergraph.Orientation.indegree`, `Hypergraph.Orientation.outdegree`,
  `Hypergraph.Orientation.indegree_add_outdegree_eq_degree`,
  `Hypergraph.Orientation.indegree_le_degree`, `Hypergraph.Orientation.sum_indegree_eq_size`,
  `Hypergraph.Orientation.sum_outdegree_eq_sum_ncard_sub_one`: orientation degrees and finite
  handshaking identities.
- `Hypergraph.incEdgesSet`, `Hypergraph.incEdgeCount`, `Hypergraph.sum_degree_le_mul_incEdgeCount`:
  set-incidence hyperedge counts and the bounded-rank degree-sum bound
  `∑ v ∈ F, d_H(v) ≤ k * incEdgeCount F`.
- `Hypergraph.exists_orientation_le_indegree`, `Hypergraph.exists_orientation_le_indegree_set`,
  `Hypergraph.maxRank_le_iff_forall_ncard_le`, `Hypergraph.exists_orientation_div_le_indegree`,
  `Hypergraph.exists_orientation_div_maxRank_le_indegree`,
  `Hypergraph.IsUniform.exists_orientation_div_le_indegree`: Hall-type orientation existence and
  degree-division in-degree lower bounds.

## References

* Karolína Hylasová, Tomáš Kaiser, *Hypertree shrinking avoiding low degree vertices*,
  arXiv:2405.02049 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

/-! ### Hypergraph orientations and orientation degrees -/

section OrientationDefs

variable {V : Type*}

/-- An *orientation* of a hypergraph `H` chooses, for each hyperedge `e ∈ E(H)`, a distinguished
*head* vertex `head e ∈ e`. -/
@[ext]
structure Orientation (H : Hypergraph V) where
  /-- The head vertex assigned to each hyperedge `e ∈ E(H)`. -/
  head : E(H) → V
  /-- Every hyperedge's head vertex belongs to that hyperedge. -/
  head_mem : ∀ e : E(H), head e ∈ (e : Set V)

namespace Orientation

/-- Every head vertex assigned by an orientation of `H` lies in the vertex set `V(H)`. -/
theorem head_mem_vertexSet {H : Hypergraph V} (o : H.Orientation) (e : E(H)) :
    o.head e ∈ V(H) :=
  H.mem_vertexSet_of_mem_edgeSet e.property (o.head_mem e)

/-- The unique orientation of a hypergraph with empty hyperedge set `E(H) = ∅`. -/
def ofEmpty {H : Hypergraph V} (hE : E(H) = ∅) : H.Orientation where
  head e := False.elim (Set.eq_empty_iff_forall_notMem.mp hE e.val e.property)
  head_mem e := False.elim (Set.eq_empty_iff_forall_notMem.mp hE e.val e.property)

/-- Definitional unfolding of `Hypergraph.Orientation.ofEmpty`. -/
lemma ofEmpty_def {H : Hypergraph V} (hE : E(H) = ∅) :
    ofEmpty hE =
      ⟨fun e ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hE e.val e.property),
       fun e ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hE e.val e.property)⟩ := by rfl

/-- Any hypergraph with `E(H) = ∅` has at most one orientation. -/
theorem subsingleton_of_edgeSet_empty {H : Hypergraph V} (hE : E(H) = ∅) :
    Subsingleton H.Orientation :=
  ⟨fun o₁ o₂ ↦ by
    ext e
    exact False.elim (Set.eq_empty_iff_forall_notMem.mp hE e.val e.property)⟩

/-- Every orientation of a hypergraph with `E(H) = ∅` equals `Orientation.ofEmpty hE`. -/
theorem eq_ofEmpty {H : Hypergraph V} (hE : E(H) = ∅) (o : H.Orientation) :
    o = ofEmpty hE :=
  (subsingleton_of_edgeSet_empty hE).elim o (ofEmpty hE)

/-- The *in-degree* `o.indegree v` of a vertex `v` under an orientation `o` of `H`: the number of
hyperedges `e ∈ E(H)` whose head is `v`. -/
noncomputable def indegree {H : Hypergraph V} (o : H.Orientation) (v : V) : ℕ :=
  {e : E(H) | o.head e = v}.ncard

/-- Definitional unfolding of `Hypergraph.Orientation.indegree`. -/
lemma indegree_def {H : Hypergraph V} (o : H.Orientation) (v : V) :
    o.indegree v = {e : E(H) | o.head e = v}.ncard := by rfl

/-- The *out-degree* `o.outdegree v` of a vertex `v` under an orientation `o` of `H`: the number
of hyperedges `e ∈ E(H)` containing `v` whose head is different from `v`. -/
noncomputable def outdegree {H : Hypergraph V} (o : H.Orientation) (v : V) : ℕ :=
  {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v}.ncard

/-- Definitional unfolding of `Hypergraph.Orientation.outdegree`. -/
lemma outdegree_def {H : Hypergraph V} (o : H.Orientation) (v : V) :
    o.outdegree v = {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v}.ncard := by rfl

/-- When `E(H) = ∅`, every vertex has in-degree `0` under any orientation of `H`. -/
theorem indegree_of_edgeSet_empty {H : Hypergraph V} (hE : E(H) = ∅) (o : H.Orientation)
    (v : V) : o.indegree v = 0 := by
  have hempty : {e : E(H) | o.head e = v} = ∅ := by
    ext e
    exact absurd e.property (Set.eq_empty_iff_forall_notMem.mp hE e.val)
  rw [indegree_def, hempty, Set.ncard_empty]

/-- When `E(H) = ∅`, every vertex has out-degree `0` under any orientation of `H`. -/
theorem outdegree_of_edgeSet_empty {H : Hypergraph V} (hE : E(H) = ∅) (o : H.Orientation)
    (v : V) : o.outdegree v = 0 := by
  have hempty : {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} = ∅ := by
    ext e
    exact absurd e.property (Set.eq_empty_iff_forall_notMem.mp hE e.val)
  rw [outdegree_def, hempty, Set.ncard_empty]

/-- Every vertex outside `V(H)` has in-degree `0` under any orientation of `H`. -/
theorem indegree_eq_zero_of_notMem {H : Hypergraph V} (o : H.Orientation) {v : V}
    (hv : v ∉ V(H)) : o.indegree v = 0 := by
  have hempty : {e : E(H) | o.head e = v} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hv (o.head_mem_vertexSet e)
  rw [indegree_def, hempty, Set.ncard_empty]

/-- Every vertex outside `V(H)` has out-degree `0` under any orientation of `H`. -/
theorem outdegree_eq_zero_of_notMem {H : Hypergraph V} (o : H.Orientation) {v : V}
    (hv : v ∉ V(H)) : o.outdegree v = 0 := by
  have hempty : {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hve, -⟩
    exact hv (H.mem_vertexSet_of_mem_edgeSet e.property hve)
  rw [outdegree_def, hempty, Set.ncard_empty]

/-- At any vertex `v` with finitely many incident hyperedges, the orientation in-degree and
out-degree sum to the hypergraph degree `H.degree v`. -/
theorem indegree_add_outdegree_eq_degree {H : Hypergraph V} (o : H.Orientation) {v : V}
    (hfin : (H.incEdges v).Finite) : o.indegree v + o.outdegree v = H.degree v := by
  let S_inc : Set E(H) := {e : E(H) | v ∈ (e : Set V)}
  have himg : Subtype.val '' S_inc = H.incEdges v := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_incEdges_iff, S_inc]
    exact ⟨fun ⟨a, haE, hav, hae⟩ ↦ hae ▸ ⟨haE, hav⟩, fun ⟨heE, hve⟩ ↦ ⟨e, heE, hve, rfl⟩⟩
  have hfin_inc : S_inc.Finite :=
    (himg ▸ hfin).of_finite_image Subtype.coe_injective.injOn
  have hsub_in : {e : E(H) | o.head e = v} ⊆ S_inc := by
    intro e he
    have hev : o.head e = v := he
    change v ∈ (e : Set V)
    rw [← hev]
    exact o.head_mem e
  have hsub_out : {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} ⊆ S_inc :=
    fun _ he ↦ he.1
  have hdisj : Disjoint {e : E(H) | o.head e = v} {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hunion : {e : E(H) | o.head e = v} ∪ {e : E(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} =
      S_inc := by
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, S_inc]
    constructor
    · rintro (rfl | ⟨hve, -⟩)
      · exact o.head_mem e
      · exact hve
    · intro hve
      by_cases hhead : o.head e = v
      · exact Or.inl hhead
      · exact Or.inr ⟨hve, hhead⟩
  rw [indegree_def, outdegree_def,
    ← Set.ncard_union_eq hdisj (hfin_inc.subset hsub_in) (hfin_inc.subset hsub_out),
    hunion, ← Set.ncard_image_of_injective S_inc Subtype.coe_injective, himg, degree_def]

/-- When `V(H)` is finite, the orientation in-degree and out-degree at every vertex `v` sum to
`H.degree v`. -/
theorem indegree_add_outdegree_eq_degree_of_finite {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) (v : V) : o.indegree v + o.outdegree v = H.degree v :=
  o.indegree_add_outdegree_eq_degree (H.finite_incEdges hV v)

/-- When `v` has finitely many incident hyperedges, `o.indegree v ≤ H.degree v`. -/
theorem indegree_le_degree {H : Hypergraph V} (o : H.Orientation) {v : V}
    (hfin : (H.incEdges v).Finite) : o.indegree v ≤ H.degree v :=
  (o.indegree_add_outdegree_eq_degree hfin) ▸ Nat.le_add_right _ _

/-- When `V(H)` is finite, `o.indegree v ≤ H.degree v` for every vertex `v`. -/
theorem indegree_le_degree_of_finite {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) (v : V) : o.indegree v ≤ H.degree v :=
  o.indegree_le_degree (H.finite_incEdges hV v)

/-- When `v` has finitely many incident hyperedges, `o.outdegree v ≤ H.degree v`. -/
theorem outdegree_le_degree {H : Hypergraph V} (o : H.Orientation) {v : V}
    (hfin : (H.incEdges v).Finite) : o.outdegree v ≤ H.degree v :=
  (o.indegree_add_outdegree_eq_degree hfin) ▸ Nat.le_add_left _ _

/-- When `V(H)` is finite, `o.outdegree v ≤ H.degree v` for every vertex `v`. -/
theorem outdegree_le_degree_of_finite {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) (v : V) : o.outdegree v ≤ H.degree v :=
  o.outdegree_le_degree (H.finite_incEdges hV v)

/-- **In-degree handshaking identity (`Finset.sum`).** When `V(H)` is finite, the sum of
orientation in-degrees over `V(H)` equals the hypergraph size `H.size`. -/
theorem sum_indegree_eq_size {H : Hypergraph V} (hV : V(H).Finite) (o : H.Orientation) :
    ∑ v ∈ hV.toFinset, o.indegree v = H.size := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hE_sub : (Set.univ : Set E(H)).Finite := Set.finite_univ_iff.mpr hE.to_subtype
  let E_sub : Finset E(H) := hE_sub.toFinset
  have hind : ∀ v ∈ hV.toFinset, o.indegree v = #(E_sub.filter (fun e ↦ o.head e = v)) := by
    intro v _
    rw [indegree_def, Set.ncard_eq_toFinset_card _ (hE_sub.subset (Set.subset_univ _))]
    congr 1
    ext e
    simp [E_sub]
  have hmaps : ∀ e ∈ E_sub, o.head e ∈ hV.toFinset :=
    fun e _ ↦ hV.mem_toFinset.mpr (o.head_mem_vertexSet e)
  have hsum_part : ∑ v ∈ hV.toFinset, #(E_sub.filter (fun e ↦ o.head e = v)) = #E_sub := by
    calc
      ∑ v ∈ hV.toFinset, #(E_sub.filter (fun e ↦ o.head e = v))
          = ∑ v ∈ hV.toFinset, ∑ e ∈ E_sub with o.head e = v, 1 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_eq_sum_ones]
      _ = ∑ e ∈ E_sub, 1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)
      _ = #E_sub := by rw [Finset.card_eq_sum_ones]
  have hcard_E : #E_sub = H.size := by
    rw [← Set.ncard_eq_toFinset_card (Set.univ : Set E(H)) hE_sub,
      ← Set.ncard_image_of_injective Set.univ Subtype.coe_injective,
      Subtype.coe_image_univ, size_def]
  rw [Finset.sum_congr rfl hind, hsum_part, hcard_E]

/-- **In-degree handshaking identity (`finsum`).** When `V(H)` is finite, the finite sum of
orientation in-degrees over `V(H)` equals `H.size`. -/
theorem finsum_indegree_eq_size {H : Hypergraph V} (hV : V(H).Finite) (o : H.Orientation) :
    (∑ᶠ v ∈ V(H), o.indegree v) = H.size := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV, o.sum_indegree_eq_size hV]

/-- **Out-degree handshaking identity.** When `V(H)` is finite, the sum of orientation out-degrees
over `V(H)` equals `∑ e ∈ E(H), (e.ncard - 1)`. -/
theorem sum_outdegree_eq_sum_ncard_sub_one {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) :
    ∑ v ∈ hV.toFinset, o.outdegree v =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, (e.ncard - 1) := by
  have hdeg_split :
      ∑ v ∈ hV.toFinset, H.degree v =
        (∑ v ∈ hV.toFinset, o.indegree v) + ∑ v ∈ hV.toFinset, o.outdegree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (o.indegree_add_outdegree_eq_degree_of_finite hV v).symm
  have hedge_split :
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, e.ncard =
        (∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, (e.ncard - 1)) + H.size := by
    have hE_card :
        H.size = ∑ _e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, 1 := by
      rw [size_def, Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet hV),
        Finset.card_eq_sum_ones]
    rw [hE_card, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
    have he_pos : 0 < e.ncard :=
      (Set.ncard_pos (H.finite_of_mem_edgeSet hV heE)).mpr
        ⟨o.head ⟨e, heE⟩, o.head_mem ⟨e, heE⟩⟩
    omega
  have hshake := H.sum_degree_eq_sum_ncard hV
  rw [hdeg_split, o.sum_indegree_eq_size hV, hedge_split] at hshake
  omega

end Orientation

/-- A hypergraph `H` admits an orientation if and only if every hyperedge of `H` is nonempty. -/
theorem nonempty_orientation_iff (H : Hypergraph V) :
    Nonempty H.Orientation ↔ H.HasNonemptyEdges := by
  constructor
  · rintro ⟨o⟩ e he
    exact ⟨o.head ⟨e, he⟩, o.head_mem ⟨e, he⟩⟩
  · intro hne
    rw [hasNonemptyEdges_def] at hne
    exact ⟨⟨fun e ↦ (hne e.val e.property).choose, fun e ↦ (hne e.val e.property).choose_spec⟩⟩

/-- If `∅ ∈ E(H)`, then `H` has no orientation (`IsEmpty H.Orientation`). -/
theorem isEmpty_orientation_of_empty_mem {H : Hypergraph V} (he : ∅ ∈ E(H)) :
    IsEmpty H.Orientation :=
  ⟨fun o ↦ Set.notMem_empty _ (o.head_mem ⟨∅, he⟩)⟩

/-- A hypergraph `H` has no orientations if and only if `∅ ∈ E(H)`. -/
theorem isEmpty_orientation_iff (H : Hypergraph V) :
    IsEmpty H.Orientation ↔ ∅ ∈ E(H) := by
  rw [← not_nonempty_iff, nonempty_orientation_iff, hasNonemptyEdges_iff_empty_notMem, not_not]

end OrientationDefs

/-! ### Set-incidence hyperedge counts and bounded-rank double counting -/

section IncidentEdgeSets

variable {V : Type*}

/-- The set of hyperedges of `H` meeting a vertex subset `X : Set V`. -/
def incEdgesSet (H : Hypergraph V) (X : Set V) : Set (Set V) :=
  {e ∈ E(H) | (e ∩ X).Nonempty}

/-- Definitional unfolding of `Hypergraph.incEdgesSet`. -/
lemma incEdgesSet_def (H : Hypergraph V) (X : Set V) :
    H.incEdgesSet X = {e ∈ E(H) | (e ∩ X).Nonempty} := by rfl

/-- Membership characterization for `H.incEdgesSet X`. -/
@[simp, grind =]
theorem mem_incEdgesSet_iff {H : Hypergraph V} {X e : Set V} :
    e ∈ H.incEdgesSet X ↔ e ∈ E(H) ∧ (e ∩ X).Nonempty := Iff.rfl

/-- No hyperedges meet the empty vertex set `∅`. -/
@[simp]
theorem incEdgesSet_empty (H : Hypergraph V) : H.incEdgesSet ∅ = ∅ := by
  ext e
  simp

/-- No hyperedges meet any subset `X` in the empty hypergraph `⊥`. -/
@[simp]
theorem incEdgesSet_bot (X : Set V) : (⊥ : Hypergraph V).incEdgesSet X = ∅ := by
  ext e
  simp

/-- No hyperedges meet any subset `X` in the edgeless hypergraph `trivialOn s`. -/
@[simp]
theorem incEdgesSet_trivialOn (s X : Set V) : (trivialOn s).incEdgesSet X = ∅ := by
  ext e
  simp

/-- The hyperedges meeting a singleton `{v}` are precisely the hyperedges incident to `v`. -/
theorem incEdgesSet_singleton (H : Hypergraph V) (v : V) :
    H.incEdgesSet {v} = H.incEdges v := by
  ext e
  simp [mem_incEdges_iff]

/-- Monotonicity of `H.incEdgesSet` under vertex-subset inclusion. -/
theorem incEdgesSet_mono {H : Hypergraph V} {X Y : Set V} (hXY : X ⊆ Y) :
    H.incEdgesSet X ⊆ H.incEdgesSet Y :=
  fun _ he ↦ ⟨he.1, he.2.mono (Set.inter_subset_inter_right _ hXY)⟩

/-- Every hyperedge meeting `X` belongs to `E(H)`. -/
theorem incEdgesSet_subset_edgeSet (H : Hypergraph V) (X : Set V) :
    H.incEdgesSet X ⊆ E(H) :=
  fun _ he ↦ he.1

/-- When `V(H)` is finite, `H.incEdgesSet X` is finite for every `X : Set V`. -/
theorem finite_incEdgesSet {H : Hypergraph V} (hV : V(H).Finite) (X : Set V) :
    (H.incEdgesSet X).Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).subset (H.incEdgesSet_subset_edgeSet X)

/-- The *set-incidence hyperedge count* `H.incEdgeCount X`: the natural cardinality
`(H.incEdgesSet X).ncard` of hyperedges of `H` meeting `X`. -/
noncomputable def incEdgeCount (H : Hypergraph V) (X : Set V) : ℕ :=
  (H.incEdgesSet X).ncard

/-- Definitional unfolding of `Hypergraph.incEdgeCount`. -/
lemma incEdgeCount_def (H : Hypergraph V) (X : Set V) :
    H.incEdgeCount X = (H.incEdgesSet X).ncard := by rfl

/-- Zero hyperedges meet the empty vertex set `∅`. -/
@[simp]
theorem incEdgeCount_empty (H : Hypergraph V) : H.incEdgeCount ∅ = 0 := by
  rw [incEdgeCount_def, incEdgesSet_empty, Set.ncard_empty]

/-- The incidence count of a singleton `{v}` equals the vertex degree `H.degree v`. -/
@[simp]
theorem incEdgeCount_singleton (H : Hypergraph V) (v : V) :
    H.incEdgeCount {v} = H.degree v := by
  rw [incEdgeCount_def, incEdgesSet_singleton, degree_def]

/-- Every vertex subset has incidence count `0` in the empty hypergraph `⊥`. -/
@[simp]
theorem incEdgeCount_bot (X : Set V) : (⊥ : Hypergraph V).incEdgeCount X = 0 := by
  rw [incEdgeCount_def, incEdgesSet_bot, Set.ncard_empty]

/-- Every vertex subset has incidence count `0` in the edgeless hypergraph `trivialOn s`. -/
@[simp]
theorem incEdgeCount_trivialOn (s X : Set V) : (trivialOn s).incEdgeCount X = 0 := by
  rw [incEdgeCount_def, incEdgesSet_trivialOn, Set.ncard_empty]

/-- When `V(H)` is finite, `H.incEdgeCount` is monotone under vertex-subset inclusion. -/
theorem incEdgeCount_mono {H : Hypergraph V} (hV : V(H).Finite) {X Y : Set V} (hXY : X ⊆ Y) :
    H.incEdgeCount X ≤ H.incEdgeCount Y := by
  rw [incEdgeCount_def, incEdgeCount_def]
  exact Set.ncard_le_ncard (H.incEdgesSet_mono hXY) (H.finite_incEdgesSet hV Y)

/-- When `V(H)` is finite, `H.incEdgeCount X ≤ H.size` for every `X : Set V`. -/
theorem incEdgeCount_le_size {H : Hypergraph V} (hV : V(H).Finite) (X : Set V) :
    H.incEdgeCount X ≤ H.size := by
  rw [incEdgeCount_def, size_def]
  exact Set.ncard_le_ncard (H.incEdgesSet_subset_edgeSet X)
    (H.finite_edgeSet_of_finite_vertexSet hV)

/-- **Bounded-rank incidence double counting.** If `V(H)` is finite and every hyperedge `e ∈ E(H)`
has cardinality `e.ncard ≤ k`, then for every finite vertex subset `F : Finset V`,
`∑ v ∈ F, H.degree v ≤ k * H.incEdgeCount (F : Set V)`. -/
theorem sum_degree_le_mul_incEdgeCount {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hrank : ∀ e ∈ E(H), e.ncard ≤ k) (F : Finset V) :
    ∑ v ∈ F, H.degree v ≤ k * H.incEdgeCount (F : Set V) := by
  classical
  let E_F : Finset (Set V) := (H.finite_incEdgesSet hV (F : Set V)).toFinset
  have hdeg : ∀ v ∈ F, H.degree v = ∑ e ∈ E_F, if v ∈ e then 1 else 0 := by
    intro v hv
    rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v), ← Finset.card_filter]
    congr 1
    ext e
    simp only [Set.Finite.mem_toFinset, mem_incEdges_iff, Finset.mem_filter, mem_incEdgesSet_iff,
      E_F]
    exact ⟨fun ⟨heE, hve⟩ ↦ ⟨⟨heE, ⟨v, hve, hv⟩⟩, hve⟩, fun ⟨⟨heE, _⟩, hve⟩ ↦ ⟨heE, hve⟩⟩
  have hbound : ∀ e ∈ E_F, ∑ v ∈ F, (if v ∈ e then 1 else 0) ≤ k := by
    intro e he
    have he_mem : e ∈ H.incEdgesSet (F : Set V) := (Set.Finite.mem_toFinset _).mp he
    have heE : e ∈ E(H) := he_mem.1
    have he_fin : e.Finite := H.finite_of_mem_edgeSet hV heE
    have hsub : ((F.filter (· ∈ e) : Finset V) : Set V) ⊆ e := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact hv.2
    have hcard : #(F.filter (· ∈ e)) ≤ e.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub he_fin
    rw [← Finset.card_filter]
    exact hcard.trans (hrank e heE)
  calc
    ∑ v ∈ F, H.degree v = ∑ v ∈ F, ∑ e ∈ E_F, if v ∈ e then 1 else 0 :=
      Finset.sum_congr rfl hdeg
    _ = ∑ e ∈ E_F, ∑ v ∈ F, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ E_F, k := Finset.sum_le_sum hbound
    _ = k * H.incEdgeCount (F : Set V) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, incEdgeCount_def,
        Set.ncard_eq_toFinset_card _ (H.finite_incEdgesSet hV (F : Set V))]

end IncidentEdgeSets

/-! ### Hall orientation theorem and degree-division in-degree bounds -/

section HallOrientation

variable {V : Type*}

/-- **Hall-type orientation theorem (`Finset` form).** Let `H` have finite vertex set `V(H)` and
nonempty hyperedges, and let `f : V → ℕ` satisfy `∑ v ∈ F, f v ≤ H.incEdgeCount (F : Set V)` for
every finite subset `F ⊆ V(H)`. Then there exists an orientation `o : H.Orientation` such that
`f v ≤ o.indegree v` for every `v ∈ V(H)`. -/
theorem exists_orientation_le_indegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℕ)
    (hf : ∀ F : Finset V, (F : Set V) ⊆ V(H) → ∑ v ∈ F, f v ≤ H.incEdgeCount (F : Set V)) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ o.indegree v := by
  classical
  let S : Finset V := hV.toFinset
  let E₀ : Finset (Set V) := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
  let Avail : V → Finset (Set V) := fun v ↦ E₀.filter (v ∈ ·)
  have hhall : ∀ T ⊆ S, ∑ v ∈ T, f v ≤ #(T.biUnion Avail) := by
    intro T hTS
    have hT_sub : (T : Set V) ⊆ V(H) := by
      intro v hv
      exact hV.mem_toFinset.mp (hTS hv)
    have hEq : T.biUnion Avail = (H.finite_incEdgesSet hV (T : Set V)).toFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_incEdgesSet_iff, Set.Nonempty, Set.mem_inter_iff, Finset.mem_coe, E₀, Avail]
      exact ⟨fun ⟨v, hvT, heE, hve⟩ ↦ ⟨heE, v, hve, hvT⟩,
        fun ⟨heE, v, hve, hvT⟩ ↦ ⟨v, hvT, heE, hve⟩⟩
    rw [hEq, ← Set.ncard_eq_toFinset_card _ (H.finite_incEdgesSet hV (T : Set V)),
      ← incEdgeCount_def]
    exact hf T hT_sub
  obtain ⟨W, hdisj, hsub, hcard⟩ :=
    Finset.exists_pairwiseDisjoint_subset_card_eq_of_sum_le hhall
  let headFn : E(H) → V := fun e ↦
    if h : ∃ v ∈ S, (e : Set V) ∈ W v then h.choose else (hne e.val e.property).choose
  have hhead_mem : ∀ e : E(H), headFn e ∈ (e : Set V) := by
    intro e
    dsimp only [headFn]
    split_ifs with h
    · have hvS : h.choose ∈ S := h.choose_spec.1
      have heW : (e : Set V) ∈ W h.choose := h.choose_spec.2
      have heA : (e : Set V) ∈ Avail h.choose := hsub h.choose hvS heW
      exact (Finset.mem_filter.mp heA).2
    · exact (hne e.val e.property).choose_spec
  let o : H.Orientation := ⟨headFn, hhead_mem⟩
  refine ⟨o, fun v hv ↦ ?_⟩
  have hvS : v ∈ S := hV.mem_toFinset.mpr hv
  let E_v : Set E(H) := {e : E(H) | o.head e = v}
  have hW_sub : (W v : Set (Set V)) ⊆ Subtype.val '' E_v := by
    intro e heW
    have heA : e ∈ Avail v := hsub v hvS heW
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp heA).1
    have hex : ∃ u ∈ S, e ∈ W u := ⟨v, hvS, heW⟩
    refine ⟨⟨e, heE⟩, ?_, rfl⟩
    change (if h : ∃ u ∈ S, (e : Set V) ∈ W u then h.choose else (hne e heE).choose) = v
    split
    · next h =>
      by_contra hne_uv
      exact Finset.disjoint_left.mp (hdisj h.choose_spec.1 hvS hne_uv) h.choose_spec.2 heW
    · next h => exact absurd hex h
  have hfin_img : (Subtype.val '' E_v).Finite :=
    (H.finite_edgeSet_of_finite_vertexSet hV).subset (fun _ ⟨e, _, he⟩ ↦ he ▸ e.property)
  calc
    f v = #(W v) := (hcard v hvS).symm
    _ = (W v : Set (Set V)).ncard := (Set.ncard_coe_finset (W v)).symm
    _ ≤ (Subtype.val '' E_v).ncard := Set.ncard_le_ncard hW_sub hfin_img
    _ = E_v.ncard := Set.ncard_image_of_injective E_v Subtype.coe_injective
    _ = o.indegree v := (Orientation.indegree_def o v).symm

/-- **Hall-type orientation theorem (`Set` form).** Let `H` have finite vertex set `V(H)` and
nonempty hyperedges, and let `f : V → ℕ` satisfy `(∑ᶠ v ∈ F, f v) ≤ H.incEdgeCount F` for every
subset `F ⊆ V(H)`. Then there exists an orientation `o : H.Orientation` such that
`f v ≤ o.indegree v` for every `v ∈ V(H)`. -/
theorem exists_orientation_le_indegree_set {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℕ)
    (hf : ∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ H.incEdgeCount F) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ o.indegree v := by
  refine H.exists_orientation_le_indegree hV hne f fun F hFV ↦ ?_
  have hsum : ∑ v ∈ F, f v = ∑ᶠ v ∈ (F : Set V), f v := by
    rw [finsum_mem_eq_finite_toFinset_sum f F.finite_toSet]
    congr 1
    ext v
    simp
  rw [hsum]
  exact hf (F : Set V) hFV

/-- When `V(H)` is finite, `H.maxRank ≤ k` if and only if every hyperedge `e ∈ E(H)` satisfies
`e.ncard ≤ k`. -/
theorem maxRank_le_iff_forall_ncard_le {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ} :
    H.maxRank ≤ k ↔ ∀ e ∈ E(H), e.ncard ≤ k := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  constructor
  · intro hmax e he
    exact (H.le_maxRank_of_mem hE he).trans hmax
  · intro hle
    rw [maxRank_def]
    by_cases hne : E(H).Nonempty
    · exact csSup_le (hne.image Set.ncard) fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ hle e he
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, sSup_empty]
      exact Nat.zero_le k

/-- **Degree-division orientation theorem.** If `V(H)` is finite, `H` has nonempty hyperedges,
`1 ≤ k`, and every hyperedge `e ∈ E(H)` has cardinality `e.ncard ≤ k`, then there exists an
orientation `o : H.Orientation` such that `H.degree v / k ≤ o.indegree v` for every `v ∈ V(H)`. -/
theorem exists_orientation_div_le_indegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {k : ℕ} (hk : 1 ≤ k) (hrank : ∀ e ∈ E(H), e.ncard ≤ k) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), H.degree v / k ≤ o.indegree v := by
  refine H.exists_orientation_le_indegree hV hne (fun v ↦ H.degree v / k) fun F _ ↦ ?_
  refine Nat.le_of_mul_le_mul_left ?_ hk
  calc
    k * ∑ v ∈ F, H.degree v / k = ∑ v ∈ F, k * (H.degree v / k) := Finset.mul_sum _ _ _
    _ ≤ ∑ v ∈ F, H.degree v := Finset.sum_le_sum fun v _ ↦ Nat.mul_div_le (H.degree v) k
    _ ≤ k * H.incEdgeCount (F : Set V) := H.sum_degree_le_mul_incEdgeCount hV hrank F

/-- **Degree-division orientation theorem (`maxRank` form).** If `V(H)` is finite, `H` has
nonempty hyperedges, `1 ≤ k`, and `H.maxRank ≤ k`, then there exists an orientation
`o : H.Orientation` such that `H.degree v / k ≤ o.indegree v` for every `v ∈ V(H)`. -/
theorem exists_orientation_div_maxRank_le_indegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {k : ℕ} (hk : 1 ≤ k) (hrank : H.maxRank ≤ k) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), H.degree v / k ≤ o.indegree v :=
  H.exists_orientation_div_le_indegree hV hne hk
    ((H.maxRank_le_iff_forall_ncard_le hV).mp hrank)

/-- **Uniform-hypergraph degree-division orientation theorem.** If `V(H)` is finite and `H` is
`r`-uniform with `1 ≤ r`, then there exists an orientation `o : H.Orientation` such that
`H.degree v / r ≤ o.indegree v` for every `v ∈ V(H)`. -/
theorem IsUniform.exists_orientation_div_le_indegree {H : Hypergraph V} (hV : V(H).Finite)
    {r : ℕ} (hr : 1 ≤ r) (hu : H.IsUniform r) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), H.degree v / r ≤ o.indegree v :=
  H.exists_orientation_div_le_indegree hV (hu.hasNonemptyEdges hr) hr
    fun _ he ↦ (hu.ncard_eq he).le

end HallOrientation

end Hypergraph
