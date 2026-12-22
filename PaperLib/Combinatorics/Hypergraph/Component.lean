module

public import PaperLib.Combinatorics.Hypergraph.Defs

/-!
# Connected Components and Single-Hyperedge Merging Laws for Hypergraphs

This module develops vertex reachability `Hypergraph.VertReachable` on `V(H)`, its equivalence
with reachability in the induced primal `2`-section `H.primalGraph.induce V(H)`, connected
components `Hypergraph.componentOf` and `Hypergraph.components`, the component count
`Hypergraph.componentCount`, connectedness `Hypergraph.IsConnected`, and the single-hyperedge
component-merging laws and bounds on `H.spanningSub`.

## Main declarations

- `Hypergraph.VertReachable`, `Hypergraph.componentOf`, `Hypergraph.components`,
  `Hypergraph.componentCount`, `Hypergraph.IsConnected`: vertex reachability in `V(H)`, connected
  components, component count, connectedness, and equivalence with induced primal-graph
  reachability (`Hypergraph.primalGraph_induce_reachable_iff`,
  `Hypergraph.vertReachable_iff_primalGraph_induce_reachable`,
  `Hypergraph.isConnected_iff_componentCount_eq_one`).
- `Hypergraph.finite_components`, `Hypergraph.componentCount_spanningSub_empty`,
  `Hypergraph.componentCount_spanningSub_singleton_add_ncard`,
  `Hypergraph.componentCount_spanningSub_singleton`,
  `Hypergraph.componentCount_spanningSub_union_singleton_add_ncard`,
  `Hypergraph.componentCount_le_add_componentCount_spanningSub_union_singleton`,
  `Hypergraph.componentCount_spanningSub_union_singleton_le`,
  `Hypergraph.componentCount_spanningSub_union_singleton_eq_iff`,
  `Hypergraph.mem_components_spanningSub_singleton`,
  `Hypergraph.componentCount_spanningSub_union_singleton_eq_of_subset`: finiteness of components
  and exact single-hyperedge component-merging identities and inequalities.
- `Hypergraph.exists_isConnected_and_not_isConnected`: `[Nontrivial]` positive and negative
  connectedness witnesses on `Fin 3`.

## References

* Adam Sanitt, John Talbot, *The density Tur\'an problem for hypergraphs*, arXiv:2108.13709
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section Components

variable {V : Type*}

/-- Two vertices `u` and `v` are *reachable* in `H` if both belong to `V(H)` and `(u, v)` lies in
the reflexive-transitive closure of vertex adjacency `H.Adj`. -/
def VertReachable (H : Hypergraph V) (u v : V) : Prop :=
  u ∈ V(H) ∧ v ∈ V(H) ∧ Relation.ReflTransGen H.Adj u v

/-- Definitional unfolding of `Hypergraph.VertReachable`. -/
lemma vertReachable_def (H : Hypergraph V) (u v : V) :
    H.VertReachable u v ↔ u ∈ V(H) ∧ v ∈ V(H) ∧ Relation.ReflTransGen H.Adj u v := Iff.rfl

/-- Left vertex membership from `H.VertReachable u v`. -/
theorem VertReachable.mem_left {H : Hypergraph V} {u v : V} (h : H.VertReachable u v) :
    u ∈ V(H) := h.1

/-- Right vertex membership from `H.VertReachable u v`. -/
theorem VertReachable.mem_right {H : Hypergraph V} {u v : V} (h : H.VertReachable u v) :
    v ∈ V(H) := h.2.1

/-- Every vertex `u ∈ V(H)` is reachable from itself in `H`. -/
theorem VertReachable.refl {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) : H.VertReachable u u :=
  ⟨hu, hu, .refl⟩

/-- A vertex `u` is reachable from itself in `H` if and only if `u ∈ V(H)`. -/
@[simp, grind =]
theorem vertReachable_self_iff {H : Hypergraph V} {u : V} :
    H.VertReachable u u ↔ u ∈ V(H) :=
  ⟨VertReachable.mem_left, VertReachable.refl⟩

private lemma reflTransGen_adj_symm {H : Hypergraph V} {u v : V}
    (hrel : Relation.ReflTransGen H.Adj u v) : Relation.ReflTransGen H.Adj v u := by
  induction hrel with
  | refl => exact .refl
  | tail _ ha ih => exact (Relation.ReflTransGen.single ha.symm).trans ih

/-- Vertex reachability in `H` is symmetric. -/
@[symm]
theorem VertReachable.symm {H : Hypergraph V} {u v : V} (h : H.VertReachable u v) :
    H.VertReachable v u :=
  ⟨h.2.1, h.1, reflTransGen_adj_symm h.2.2⟩

/-- Symmetry equivalence for `Hypergraph.VertReachable`. -/
theorem vertReachable_comm {H : Hypergraph V} {u v : V} :
    H.VertReachable u v ↔ H.VertReachable v u :=
  ⟨VertReachable.symm, VertReachable.symm⟩

/-- Vertex reachability in `H` is transitive. -/
@[trans]
theorem VertReachable.trans {H : Hypergraph V} {u v w : V} (huv : H.VertReachable u v)
    (hvw : H.VertReachable v w) : H.VertReachable u w :=
  ⟨huv.1, hvw.2.1, huv.2.2.trans hvw.2.2⟩

/-- Adjacent vertices in `H` are reachable from one another in `H`. -/
theorem VertReachable.of_adj {H : Hypergraph V} {u v : V} (hadj : H.Adj u v) :
    H.VertReachable u v := by
  have ⟨_, e, he, hu, hv⟩ := hadj
  exact ⟨H.mem_vertexSet_of_mem_edgeSet he hu, H.mem_vertexSet_of_mem_edgeSet he hv, .single hadj⟩

/-- Any two vertices belonging to a common hyperedge `e ∈ E(H)` are reachable from one another. -/
theorem VertReachable.of_mem_edgeSet {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : H.VertReachable u v := by
  by_cases huv : u = v
  · subst huv; exact VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet he hu)
  · exact VertReachable.of_adj ⟨huv, e, he, hu, hv⟩

private lemma reflTransGen_adj_of_subset {H₁ H₂ : Hypergraph V} (hE : E(H₁) ⊆ E(H₂)) {u v : V}
    (hrel : Relation.ReflTransGen H₁.Adj u v) : Relation.ReflTransGen H₂.Adj u v := by
  induction hrel with
  | refl => exact .refl
  | tail _ ha ih => obtain ⟨hne, e, he, hx, hy⟩ := ha; exact ih.tail ⟨hne, e, hE he, hx, hy⟩

/-- Vertex reachability is monotone under subhypergraph inclusion. -/
theorem VertReachable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    {u v : V} (h : H₁.VertReachable u v) : H₂.VertReachable u v := by
  rw [isSubhypergraph_iff] at hsub
  exact ⟨hsub.1 h.1, hsub.1 h.2.1, reflTransGen_adj_of_subset hsub.2 h.2.2⟩

/-- Monotonicity of `VertReachable` in `E(H)` when `V(H₁) = V(H₂)` and `E(H₁) ⊆ E(H₂)`. -/
theorem VertReachable.mono_edgeSet {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) {u v : V} (h : H₁.VertReachable u v) : H₂.VertReachable u v :=
  h.of_isSubhypergraph (isSubhypergraph_iff.mpr ⟨hV.le, hE⟩)

/-- On `V(H)`, reachability in `H.primalGraph.induce V(H)` coincides with `H.VertReachable`. -/
@[simp]
theorem primalGraph_induce_reachable_iff {H : Hypergraph V} {u v : V(H)} :
    (H.primalGraph.induce V(H)).Reachable u v ↔ H.VertReachable (u : V) (v : V) := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact VertReachable.refl u.property
    | tail _ hadj ih =>
      exact ih.trans (VertReachable.of_adj (primalGraph_adj.mp (SimpleGraph.induce_adj.mp hadj)).2)
  · rintro ⟨-, -, h⟩
    have key : ∀ {x y : V} (hx : x ∈ V(H)) (hy : y ∈ V(H)), Relation.ReflTransGen H.Adj x y →
        Relation.ReflTransGen (H.primalGraph.induce V(H)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy hrel
      induction hrel with
      | refl => exact .refl
      | @tail z w _ hadj ih =>
        have ⟨hzw, e, he, hz, _⟩ := hadj
        exact (ih (H.mem_vertexSet_of_mem_edgeSet he hz)).tail
          (SimpleGraph.induce_adj.mpr (primalGraph_adj.mpr ⟨hzw, hadj⟩))
    exact key u.property v.property h

/-- Vertex reachability in `H` holds if and only if `u` and `v` lie in `V(H)` and are reachable in
`H.primalGraph.induce V(H)`. -/
theorem vertReachable_iff_primalGraph_induce_reachable {H : Hypergraph V} {u v : V} :
    H.VertReachable u v ↔ ∃ (hu : u ∈ V(H)) (hv : v ∈ V(H)),
      (H.primalGraph.induce V(H)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, primalGraph_induce_reachable_iff.mpr h⟩,
    fun ⟨_, _, hr⟩ ↦ primalGraph_induce_reachable_iff.mp hr⟩

/-- The *connected component* of a vertex `u` in `H`: `{v ∈ V(H) | H.VertReachable u v}`. -/
def componentOf (H : Hypergraph V) (u : V) : Set V := {v ∈ V(H) | H.VertReachable u v}

/-- Definitional unfolding of `Hypergraph.componentOf`. -/
lemma componentOf_def (H : Hypergraph V) (u : V) :
    H.componentOf u = {v ∈ V(H) | H.VertReachable u v} := rfl

/-- Membership characterization for the connected component `H.componentOf u`. -/
@[simp, grind =]
theorem mem_componentOf_iff {H : Hypergraph V} {u v : V} :
    v ∈ H.componentOf u ↔ H.VertReachable u v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_right, h⟩⟩

/-- Every connected component `H.componentOf u` is contained in `V(H)`. -/
theorem componentOf_subset_vertexSet (H : Hypergraph V) (u : V) : H.componentOf u ⊆ V(H) :=
  fun _ h ↦ h.1

/-- Every vertex `u ∈ V(H)` belongs to `H.componentOf u`. -/
theorem mem_componentOf_self {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) : u ∈ H.componentOf u :=
  mem_componentOf_iff.mpr (VertReachable.refl hu)

/-- `H.componentOf u` is nonempty if and only if `u ∈ V(H)`. -/
@[simp]
theorem componentOf_nonempty_iff {H : Hypergraph V} {u : V} :
    (H.componentOf u).Nonempty ↔ u ∈ V(H) :=
  ⟨fun ⟨_, hv⟩ ↦ (mem_componentOf_iff.mp hv).mem_left, fun hu ↦ ⟨u, H.mem_componentOf_self hu⟩⟩

/-- For `u ∉ V(H)`, `H.componentOf u` is empty. -/
theorem componentOf_eq_empty_of_notMem {H : Hypergraph V} {u : V} (hu : u ∉ V(H)) :
    H.componentOf u = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hu (componentOf_nonempty_iff.mp hne)

/-- For `u ∈ V(H)`, `H.componentOf u = H.componentOf v` if and only if `u` and `v` are reachable
in `H`. -/
@[simp, grind =]
theorem componentOf_eq_componentOf_iff {H : Hypergraph V} {u v : V} (hu : u ∈ V(H)) :
    H.componentOf u = H.componentOf v ↔ H.VertReachable u v := by
  refine ⟨fun heq ↦ (mem_componentOf_iff.mp (heq ▸ H.mem_componentOf_self hu)).symm, fun huv ↦ ?_⟩
  ext w; simp only [mem_componentOf_iff]
  exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

/-- Any two connected components `H.componentOf u` and `H.componentOf v` are disjoint or equal. -/
theorem disjoint_or_eq_componentOf (H : Hypergraph V) (u v : V) :
    Disjoint (H.componentOf u) (H.componentOf v) ∨ H.componentOf u = H.componentOf v := by
  rw [Set.disjoint_iff_inter_eq_empty]
  rcases (H.componentOf u ∩ H.componentOf v).eq_empty_or_nonempty with hemp | ⟨w, hwu, hwv⟩
  · exact Or.inl hemp
  · rw [mem_componentOf_iff] at hwu hwv
    exact Or.inr ((H.componentOf_eq_componentOf_iff hwu.mem_left).mpr (hwu.trans hwv.symm))

/-- Every hyperedge `e ∈ E(H)` containing `u` is contained in `H.componentOf u`. -/
theorem subset_componentOf_of_mem_edgeSet {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {u : V} (hu : u ∈ e) : e ⊆ H.componentOf u :=
  fun _ hv ↦ mem_componentOf_iff.mpr (VertReachable.of_mem_edgeSet he hu hv)

/-- The partition of `V(H)` into *connected components* of `H`. -/
def components (H : Hypergraph V) : Set (Set V) := H.componentOf '' V(H)

/-- Definitional unfolding of `Hypergraph.components`. -/
lemma components_def (H : Hypergraph V) : H.components = H.componentOf '' V(H) := rfl

/-- Membership characterization for the set of connected components `H.components`. -/
@[simp, grind =]
theorem mem_components_iff {H : Hypergraph V} {C : Set V} :
    C ∈ H.components ↔ ∃ u ∈ V(H), H.componentOf u = C := Iff.rfl

/-- For every `u ∈ V(H)`, `H.componentOf u` belongs to `H.components`. -/
theorem componentOf_mem_components {H : Hypergraph V} {u : V} (hu : u ∈ V(H)) :
    H.componentOf u ∈ H.components := Set.mem_image_of_mem H.componentOf hu

/-- Every connected component `C ∈ H.components` is nonempty. -/
theorem nonempty_of_mem_components {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    C.Nonempty := by obtain ⟨u, hu, rfl⟩ := hC; exact ⟨u, H.mem_componentOf_self hu⟩

/-- Every connected component `C ∈ H.components` is a subset of `V(H)`. -/
theorem subset_vertexSet_of_mem_components {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    C ⊆ V(H) := by obtain ⟨u, -, rfl⟩ := hC; exact H.componentOf_subset_vertexSet u

/-- If `C ∈ H.components` and `x ∈ C`, then `H.componentOf x = C`. -/
theorem componentOf_eq_of_mem_components {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components)
    {x : V} (hx : x ∈ C) : H.componentOf x = C := by
  obtain ⟨u, hu, rfl⟩ := hC
  exact ((H.componentOf_eq_componentOf_iff hu).mpr (mem_componentOf_iff.mp hx)).symm

/-- Distinct connected components of `H` are pairwise disjoint. -/
theorem pairwiseDisjoint_components (H : Hypergraph V) : H.components.PairwiseDisjoint id := by
  rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ hne
  exact (H.disjoint_or_eq_componentOf u v).resolve_right hne

/-- The connected components of `H` cover `V(H)`. -/
@[simp]
theorem sUnion_components (H : Hypergraph V) : ⋃₀ H.components = V(H) := by
  ext x; simp only [Set.mem_sUnion, mem_components_iff]
  refine ⟨?_, fun hx ↦ ⟨H.componentOf x, ⟨x, hx, rfl⟩, H.mem_componentOf_self hx⟩⟩
  rintro ⟨_, ⟨u, -, rfl⟩, hx⟩; exact H.componentOf_subset_vertexSet u hx

/-- `H.components` is empty if and only if `V(H)` is empty. -/
@[simp]
theorem components_eq_empty_iff {H : Hypergraph V} : H.components = ∅ ↔ V(H) = ∅ := by
  simp [components_def]

/-- The empty hypergraph `⊥` has no connected components. -/
@[simp]
theorem bot_components : (⊥ : Hypergraph V).components = ∅ := by simp

/-- The *component count* of `H`: `H.components.ncard` (`0` when `H.components` is infinite). -/
noncomputable def componentCount (H : Hypergraph V) : ℕ := H.components.ncard

/-- Definitional unfolding of `Hypergraph.componentCount`. -/
lemma componentCount_def (H : Hypergraph V) : H.componentCount = H.components.ncard := rfl

/-- The empty hypergraph `⊥` has component count `0`. -/
@[simp]
theorem bot_componentCount : (⊥ : Hypergraph V).componentCount = 0 := by simp [componentCount_def]

/-- In `trivialOn s`, the connected component of `u ∈ s` is `{u}`. -/
theorem trivialOn_componentOf {s : Set V} {u : V} (hu : u ∈ s) :
    (trivialOn s).componentOf u = {u} := by
  ext v
  simp only [mem_componentOf_iff, vertReachable_def, trivialOn_vertexSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hr⟩ ↦ ?_, ?_⟩
  · cases hr with
    | refl => rfl
    | tail _ hadj => obtain ⟨_, _, he, -⟩ := hadj; simp at he
  · rintro rfl; exact ⟨hu, hu, .refl⟩

/-- The connected components of `trivialOn s` are the singletons `{u}` for `u ∈ s`. -/
theorem trivialOn_components (s : Set V) :
    (trivialOn s).components = (fun u : V ↦ ({u} : Set V)) '' s := by
  ext C; simp only [mem_components_iff, trivialOn_vertexSet, Set.mem_image]
  exact ⟨fun ⟨u, hu, hC⟩ ↦ ⟨u, hu, (trivialOn_componentOf hu).symm.trans hC⟩,
    fun ⟨u, hu, hC⟩ ↦ ⟨u, hu, (trivialOn_componentOf hu).trans hC⟩⟩

/-- The edgeless hypergraph `trivialOn s` has `s.ncard` connected components. -/
@[simp]
theorem trivialOn_componentCount (s : Set V) : (trivialOn s).componentCount = s.ncard := by
  rw [componentCount_def, trivialOn_components,
    Set.ncard_image_of_injective s Set.singleton_injective]

/-- A hypergraph `H` is *connected* if `V(H)` is nonempty and every pair of vertices in `V(H)` is
mutually reachable in `H`. -/
def IsConnected (H : Hypergraph V) : Prop :=
  V(H).Nonempty ∧ ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → H.VertReachable u v

/-- Definitional unfolding of `Hypergraph.IsConnected`. -/
lemma isConnected_def (H : Hypergraph V) :
    H.IsConnected ↔ V(H).Nonempty ∧ ∀ ⦃u⦄, u ∈ V(H) → ∀ ⦃v⦄, v ∈ V(H) → H.VertReachable u v :=
  Iff.rfl

/-- A hypergraph `H` is connected if and only if `H.componentCount = 1`. -/
theorem isConnected_iff_componentCount_eq_one (H : Hypergraph V) :
    H.IsConnected ↔ H.componentCount = 1 := by
  rw [isConnected_def, componentCount_def, Set.ncard_eq_one]
  constructor
  · rintro ⟨⟨u₀, hu₀⟩, hreach⟩
    refine ⟨V(H), ?_⟩
    ext C; simp only [mem_components_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hC ↦ ⟨u₀, hu₀, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      ext v
      exact ⟨fun hv ↦ H.componentOf_subset_vertexSet u hv,
        fun hv ↦ mem_componentOf_iff.mpr (hreach hu hv)⟩
    · subst hC; ext v
      exact ⟨fun hv ↦ H.componentOf_subset_vertexSet u₀ hv,
        fun hv ↦ mem_componentOf_iff.mpr (hreach hu₀ hv)⟩
  · rintro ⟨C, hC⟩
    have hne : V(H).Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦
      (Set.singleton_nonempty C).ne_empty (hC.symm.trans (components_eq_empty_iff.mpr hemp))
    refine ⟨hne, fun u hu v hv ↦ ?_⟩
    have huC : H.componentOf u = C :=
      Set.mem_singleton_iff.mp (hC ▸ H.componentOf_mem_components hu)
    have hvC : H.componentOf v = C :=
      Set.mem_singleton_iff.mp (hC ▸ H.componentOf_mem_components hv)
    exact (H.componentOf_eq_componentOf_iff hu).mp (huC.trans hvC.symm)

end Components

section ComponentEdgeLaws

variable {V : Type*}

/-- If `V(H)` is finite, then `H.components` is finite. -/
theorem finite_components {H : Hypergraph V} (hV : V(H).Finite) : H.components.Finite :=
  hV.image H.componentOf

/-- The edgeless spanning subhypergraph `H.spanningSub ∅` has `H.order` connected components. -/
theorem componentCount_spanningSub_empty (H : Hypergraph V) :
    (H.spanningSub ∅).componentCount = H.order := by
  rw [spanningSub_empty, trivialOn_componentCount, order_def]

private lemma spanningSub_union_singleton_adj_iff {H : Hypergraph V} {S : Set (Set V)}
    {e : Set V} (he : e ∈ E(H)) {x y : V} :
    (H.spanningSub (S ∪ {e})).Adj x y ↔
      (H.spanningSub S).Adj x y ∨ (x ≠ y ∧ x ∈ e ∧ y ∈ e) := by
  simp only [Adj, mem_spanningSub_edgeSet_iff, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hxy, f, ⟨hfS | rfl, hfE⟩, hx, hy⟩
    · exact Or.inl ⟨hxy, f, ⟨hfS, hfE⟩, hx, hy⟩
    · exact Or.inr ⟨hxy, hx, hy⟩
  · rintro (⟨hxy, f, hf, hx, hy⟩ | ⟨hxy, hx, hy⟩)
    · exact ⟨hxy, f, ⟨Or.inl hf.1, hf.2⟩, hx, hy⟩
    · exact ⟨hxy, e, ⟨Or.inr rfl, he⟩, hx, hy⟩

private lemma spanningSub_union_singleton_vertReachable_iff {H : Hypergraph V} {S : Set (Set V)}
    {e : Set V} (he : e ∈ E(H)) {u v : V} :
    (H.spanningSub (S ∪ {e})).VertReachable u v ↔
      (H.spanningSub S).VertReachable u v ∨
        ((∃ w ∈ e, (H.spanningSub S).VertReachable u w) ∧
          ∃ w ∈ e, (H.spanningSub S).VertReachable v w) := by
  have hmono : ∀ {x y : V},
      (H.spanningSub S).VertReachable x y → (H.spanningSub (S ∪ {e})).VertReachable x y :=
    fun h ↦ h.mono_edgeSet (by simp) fun _ hf ↦ by
      rw [mem_spanningSub_edgeSet_iff] at hf ⊢; exact ⟨Or.inl hf.1, hf.2⟩
  constructor
  · rintro ⟨hu, hv, hrel⟩
    clear hv
    have huS : u ∈ V(H.spanningSub S) := by simpa using hu
    induction hrel with
    | refl => exact Or.inl (VertReachable.refl huS)
    | @tail x y _ hadj ih =>
      rcases (spanningSub_union_singleton_adj_iff he).mp hadj with hG | ⟨_, hxe, hye⟩
      · have hxy : (H.spanningSub S).VertReachable x y := VertReachable.of_adj hG
        rcases ih with hux | ⟨hmu, w, hw, hxw⟩
        · exact Or.inl (hux.trans hxy)
        · exact Or.inr ⟨hmu, w, hw, hxy.symm.trans hxw⟩
      · have hyS : y ∈ V(H.spanningSub S) := by simp [H.mem_vertexSet_of_mem_edgeSet he hye]
        have hmy : ∃ w ∈ e, (H.spanningSub S).VertReachable y w :=
          ⟨y, hye, VertReachable.refl hyS⟩
        rcases ih with hux | ⟨hmu, _⟩
        · exact Or.inr ⟨⟨x, hxe, hux⟩, hmy⟩
        · exact Or.inr ⟨hmu, hmy⟩
  · rintro (h | ⟨⟨w₁, hw₁, huw₁⟩, ⟨w₂, hw₂, hvw₂⟩⟩)
    · exact hmono h
    · have he' : e ∈ E(H.spanningSub (S ∪ {e})) := mem_spanningSub_edgeSet_iff.mpr ⟨Or.inr rfl, he⟩
      exact (hmono huw₁).trans
        ((VertReachable.of_mem_edgeSet he' hw₁ hw₂).trans (hmono hvw₂.symm))

private lemma components_inter_nonempty_eq_image {H : Hypergraph V} (S : Set (Set V))
    {e : Set V} (he : e ∈ E(H)) :
    {C ∈ (H.spanningSub S).components | (C ∩ e).Nonempty} =
      (H.spanningSub S).componentOf '' e := by
  ext C; simp only [Set.mem_sep_iff, Set.mem_image]
  refine ⟨fun ⟨hC, x, hxC, hxe⟩ ↦ ⟨x, hxe,
    (H.spanningSub S).componentOf_eq_of_mem_components hC hxC⟩, ?_⟩
  rintro ⟨x, hxe, rfl⟩
  have hxV : x ∈ V(H.spanningSub S) := by simp [H.mem_vertexSet_of_mem_edgeSet he hxe]
  exact ⟨(H.spanningSub S).componentOf_mem_components hxV,
    x, (H.spanningSub S).mem_componentOf_self hxV, hxe⟩

/-- **Exact component-merging law under single-hyperedge addition.** Adding a nonempty hyperedge
`e ∈ E(H)` to `H.spanningSub S` merges the connected components intersecting `e` into a single
connected component. -/
theorem componentCount_spanningSub_union_singleton_add_ncard {H : Hypergraph V}
    (hV : V(H).Finite) (S : Set (Set V)) {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub (S ∪ {e})).componentCount +
        {C ∈ (H.spanningSub S).components | (C ∩ e).Nonempty}.ncard =
      (H.spanningSub S).componentCount + 1 := by
  set G := H.spanningSub S
  set G' := H.spanningSub (S ∪ {e})
  set Ke : Set (Set V) := {C ∈ G.components | (C ∩ e).Nonempty}
  set Kn : Set (Set V) := {C ∈ G.components | ¬ (C ∩ e).Nonempty}
  set U : Set V := {v ∈ V(H) | ∃ w ∈ e, G.VertReachable v w}
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀S : w₀ ∈ V(G) := by simp [G, H.mem_vertexSet_of_mem_edgeSet he hw₀]
  have hcomp_in : ∀ {u : V}, (∃ w ∈ e, G.VertReachable u w) → G'.componentOf u = U := by
    intro u hmu; ext v
    simp only [mem_componentOf_iff, G', spanningSub_union_singleton_vertReachable_iff he, U,
      Set.mem_sep_iff]
    refine ⟨?_, fun h ↦ Or.inr ⟨hmu, h.2⟩⟩
    rintro (huv | ⟨-, w, hw, hvw⟩)
    · obtain ⟨w, hw, huw⟩ := hmu
      exact ⟨by simpa [G] using huv.mem_right, w, hw, huv.symm.trans huw⟩
    · exact ⟨by simpa [G] using hvw.mem_left, w, hw, hvw⟩
  have hcomp_out : ∀ {u : V}, ¬ (∃ w ∈ e, G.VertReachable u w) →
      G'.componentOf u = G.componentOf u := by
    intro u hnmu; ext v
    simp only [mem_componentOf_iff, G', spanningSub_union_singleton_vertReachable_iff he]
    exact ⟨fun h ↦ h.resolve_right fun h' ↦ hnmu h'.1, Or.inl⟩
  have hG'_eq : G'.components = insert U Kn := by
    ext C; simp only [mem_components_iff, G', G, spanningSub_vertexSet, Set.mem_insert_iff, Kn]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hmu : ∃ w ∈ e, G.VertReachable u w
      · exact Or.inl (hcomp_in hmu)
      · refine Or.inr ⟨⟨u, hu, (hcomp_out hmu).symm⟩, ?_⟩
        rintro ⟨w, hwC, hwe⟩
        rw [hcomp_out hmu, mem_componentOf_iff] at hwC
        exact hmu ⟨w, hwe, hwC⟩
    · rintro (rfl | ⟨⟨u, hu, rfl⟩, hneC⟩)
      · exact ⟨w₀, H.mem_vertexSet_of_mem_edgeSet he hw₀,
          hcomp_in ⟨w₀, hw₀, VertReachable.refl hw₀S⟩⟩
      · exact ⟨u, hu, hcomp_out fun ⟨w, hwe, huw⟩ ↦ hneC ⟨w, mem_componentOf_iff.mpr huw, hwe⟩⟩
  have hU_notMem : U ∉ Kn := fun hU ↦
    hU.2 ⟨w₀, ⟨H.mem_vertexSet_of_mem_edgeSet he hw₀, w₀, hw₀, VertReachable.refl hw₀S⟩, hw₀⟩
  have hG_eq : G.components = Ke ∪ Kn := by
    ext C; simp only [Ke, Kn, Set.mem_union, Set.mem_sep_iff]; tauto
  have hdisj : Disjoint Ke Kn := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hGfin : G.components.Finite := finite_components (by simpa [G] using hV)
  have hKe_fin : Ke.Finite := hGfin.subset fun _ h ↦ h.1
  have hKn_fin : Kn.Finite := hGfin.subset fun _ h ↦ h.1
  rw [componentCount_def, componentCount_def, hG'_eq, hG_eq,
    Set.ncard_insert_of_notMem hU_notMem hKn_fin, Set.ncard_union_eq hdisj hKe_fin hKn_fin]
  omega

/-- Clamping-free single-hyperedge component count identity: for `V(H)` finite and nonempty
`e ∈ E(H)`, `(H.spanningSub {e}).componentCount + e.ncard = H.order + 1`. -/
theorem componentCount_spanningSub_singleton_add_ncard {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub {e}).componentCount + e.ncard = H.order + 1 := by
  have h := H.componentCount_spanningSub_union_singleton_add_ncard hV ∅ he hne
  rw [Set.empty_union, components_inter_nonempty_eq_image ∅ he, H.componentCount_spanningSub_empty]
    at h
  have himg : (H.spanningSub ∅).componentOf '' e = (fun x : V ↦ ({x} : Set V)) '' e := by
    rw [spanningSub_empty]; ext C; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hxe, hC⟩ ↦ ⟨x, hxe,
      (trivialOn_componentOf (H.mem_vertexSet_of_mem_edgeSet he hxe)).symm.trans hC⟩,
      fun ⟨x, hxe, hC⟩ ↦ ⟨x, hxe,
        (trivialOn_componentOf (H.mem_vertexSet_of_mem_edgeSet he hxe)).trans hC⟩⟩
  rwa [himg, Set.ncard_image_of_injective e Set.singleton_injective] at h

/-- For `V(H)` finite and nonempty `e ∈ E(H)`,
`(H.spanningSub {e}).componentCount = H.order - e.ncard + 1`. -/
theorem componentCount_spanningSub_singleton {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub {e}).componentCount = H.order - e.ncard + 1 := by
  have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he hne
  have hle : e.ncard ≤ H.order :=
    order_def H ▸ Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he) hV
  omega

/-- Lower bound on `(H.spanningSub (S ∪ {e})).componentCount` when adding a nonempty hyperedge
`e ∈ E(H)`. -/
theorem componentCount_le_add_componentCount_spanningSub_union_singleton {H : Hypergraph V}
    (hV : V(H).Finite) (S : Set (Set V)) {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub S).componentCount + 1 ≤
      (H.spanningSub (S ∪ {e})).componentCount + e.ncard := by
  have h := H.componentCount_spanningSub_union_singleton_add_ncard hV S he hne
  rw [components_inter_nonempty_eq_image S he] at h
  have hle :=
    Set.ncard_image_le (f := (H.spanningSub S).componentOf) (H.finite_of_mem_edgeSet hV he)
  omega

/-- Adding a nonempty hyperedge `e ∈ E(H)` never increases the component count. -/
theorem componentCount_spanningSub_union_singleton_le {H : Hypergraph V} (hV : V(H).Finite)
    (S : Set (Set V)) {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub (S ∪ {e})).componentCount ≤ (H.spanningSub S).componentCount := by
  have h := H.componentCount_spanningSub_union_singleton_add_ncard hV S he hne
  rw [components_inter_nonempty_eq_image S he] at h
  have hpos : 0 < ((H.spanningSub S).componentOf '' e).ncard :=
    (Set.ncard_pos ((H.finite_of_mem_edgeSet hV he).image _)).mpr (hne.image _)
  omega

/-- Adding a nonempty hyperedge `e ∈ E(H)` preserves `(H.spanningSub S).componentCount` iff `e` is
contained in a single connected component of `H.spanningSub S`. -/
theorem componentCount_spanningSub_union_singleton_eq_iff {H : Hypergraph V} (hV : V(H).Finite)
    (S : Set (Set V)) {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount ↔
      ∃ C ∈ (H.spanningSub S).components, e ⊆ C := by
  have h := H.componentCount_spanningSub_union_singleton_add_ncard hV S he hne
  rw [components_inter_nonempty_eq_image S he] at h
  have h1 : (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount ↔
      ((H.spanningSub S).componentOf '' e).ncard = 1 := by omega
  rw [h1, Set.ncard_eq_one]
  obtain ⟨w₀, hw₀⟩ := hne
  constructor
  · rintro ⟨C, hC⟩
    have hw₀C : (H.spanningSub S).componentOf w₀ = C :=
      Set.mem_singleton_iff.mp (hC ▸ Set.mem_image_of_mem _ hw₀)
    have hw₀V : w₀ ∈ V(H.spanningSub S) := by simp [H.mem_vertexSet_of_mem_edgeSet he hw₀]
    refine ⟨C, hw₀C ▸ (H.spanningSub S).componentOf_mem_components hw₀V, fun x hxe ↦ ?_⟩
    have hxC : (H.spanningSub S).componentOf x = C :=
      Set.mem_singleton_iff.mp (hC ▸ Set.mem_image_of_mem _ hxe)
    have hxV : x ∈ V(H.spanningSub S) := by simp [H.mem_vertexSet_of_mem_edgeSet he hxe]
    exact hxC ▸ (H.spanningSub S).mem_componentOf_self hxV
  · rintro ⟨C, hC, heC⟩
    refine ⟨C, ?_⟩; ext D; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hxe, hD⟩ ↦ hD.symm.trans ((H.spanningSub S).componentOf_eq_of_mem_components hC
      (heC hxe)), fun hD ↦ ⟨w₀, hw₀, ((H.spanningSub S).componentOf_eq_of_mem_components hC
      (heC hw₀)).trans hD.symm⟩⟩

/-- Every connected component of `H.spanningSub {e}` (`e ∈ E(H)`) is either `e` or a singleton
`{u}` with `u ∈ V(H)`. -/
theorem mem_components_spanningSub_singleton {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {C : Set V} (hC : C ∈ (H.spanningSub {e}).components) :
    C = e ∨ ∃ u ∈ V(H), C = {u} := by
  obtain ⟨u, hu, rfl⟩ := hC
  rw [spanningSub_vertexSet] at hu
  by_cases hue : u ∈ e
  · left; ext v
    rw [mem_componentOf_iff, ← Set.empty_union {e},
      spanningSub_union_singleton_vertReachable_iff he]
    constructor
    · rintro (huv | ⟨-, w, hwe, hvw⟩)
      · rw [spanningSub_empty] at huv
        have hvu :=
          Set.mem_singleton_iff.mp (trivialOn_componentOf hu ▸ mem_componentOf_iff.mpr huv)
        exact hvu ▸ hue
      · rw [spanningSub_empty] at hvw
        have hwV : w ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hwe
        exact Set.mem_singleton_iff.mp
          (trivialOn_componentOf hwV ▸ mem_componentOf_iff.mpr hvw.symm) ▸ hwe
    · intro hve
      have hvS : v ∈ V(H.spanningSub ∅) := by simp [H.mem_vertexSet_of_mem_edgeSet he hve]
      have huS : u ∈ V(H.spanningSub ∅) := by simp [hu]
      exact Or.inr ⟨⟨u, hue, VertReachable.refl huS⟩, ⟨v, hve, VertReachable.refl hvS⟩⟩
  · right; refine ⟨u, hu, ?_⟩; ext v
    rw [mem_componentOf_iff, ← Set.empty_union {e},
      spanningSub_union_singleton_vertReachable_iff he, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (huv | ⟨⟨w, hwe, huw⟩, -⟩)
      · rw [spanningSub_empty] at huv
        exact Set.mem_singleton_iff.mp (trivialOn_componentOf hu ▸ mem_componentOf_iff.mpr huv)
      · rw [spanningSub_empty] at huw
        exact (hue (Set.mem_singleton_iff.mp
          (trivialOn_componentOf hu ▸ mem_componentOf_iff.mpr huw) ▸ hwe)).elim
    · rintro rfl; exact Or.inl (VertReachable.refl (by simp [hu]))

private lemma componentCount_spanningSub_union_empty (H : Hypergraph V) (T : Set (Set V)) :
    (H.spanningSub (T ∪ {∅})).componentCount = (H.spanningSub T).componentCount := by
  have hadj : (H.spanningSub (T ∪ {∅})).Adj = (H.spanningSub T).Adj := by
    ext x y; simp only [Adj, mem_spanningSub_edgeSet_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨hxy, f, hf, hx, hy⟩ ↦ ⟨hxy, f, ⟨Or.inl hf.1, hf.2⟩, hx, hy⟩⟩
    rintro ⟨hxy, f, ⟨hfT | rfl, hfE⟩, hx, hy⟩
    · exact ⟨hxy, f, ⟨hfT, hfE⟩, hx, hy⟩
    · simp at hx
  have hcomp : (H.spanningSub (T ∪ {∅})).components = (H.spanningSub T).components := by
    ext C; simp only [mem_components_iff, spanningSub_vertexSet]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : (H.spanningSub (T ∪ {∅})).componentOf u = (H.spanningSub T).componentOf u := by
      ext v; simp only [mem_componentOf_iff, vertReachable_def, spanningSub_vertexSet]; rw [hadj]
    rw [hc]
  rw [componentCount_def, componentCount_def, hcomp]

/-- Monotonicity of component-count preservation under single-hyperedge insertion along `B ⊆ T`. -/
theorem componentCount_spanningSub_union_singleton_eq_of_subset {H : Hypergraph V}
    (hV : V(H).Finite) {B T : Set (Set V)} (hBT : B ⊆ T) {e : Set V} (he : e ∈ E(H))
    (hB : (H.spanningSub (B ∪ {e})).componentCount = (H.spanningSub B).componentCount) :
    (H.spanningSub (T ∪ {e})).componentCount = (H.spanningSub T).componentCount := by
  rcases e.eq_empty_or_nonempty with rfl | hne
  · exact componentCount_spanningSub_union_empty H T
  · obtain ⟨C, hC, heC⟩ := (H.componentCount_spanningSub_union_singleton_eq_iff hV B he hne).mp hB
    rcases hne with ⟨w₀, hw₀⟩
    have hw₀T : w₀ ∈ V(H.spanningSub T) := by simp [H.mem_vertexSet_of_mem_edgeSet he hw₀]
    refine (H.componentCount_spanningSub_union_singleton_eq_iff hV T he ⟨w₀, hw₀⟩).mpr
      ⟨(H.spanningSub T).componentOf w₀,
        (H.spanningSub T).componentOf_mem_components hw₀T, fun x hxe ↦ ?_⟩
    have hCw₀ : (H.spanningSub B).componentOf w₀ = C :=
      (H.spanningSub B).componentOf_eq_of_mem_components hC (heC hw₀)
    have hreachB : (H.spanningSub B).VertReachable w₀ x :=
      mem_componentOf_iff.mp (hCw₀.symm ▸ heC hxe)
    refine mem_componentOf_iff.mpr (hreachB.mono_edgeSet (by simp) fun _ hf ↦ ?_)
    rw [mem_spanningSub_edgeSet_iff] at hf ⊢; exact ⟨hBT hf.1, hf.2⟩

end ComponentEdgeLaws

section NonVacuityWitnesses

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` for `Hypergraph.IsConnected`:
the `2`-edge path `{{0, 1}, {1, 2}}` on `Fin 3` is connected, whereas the single `2`-edge
`{{0, 1}}` on `Fin 3` has `2` connected components and is disconnected. -/
theorem exists_isConnected_and_not_isConnected :
    (∃ H : Hypergraph (Fin 3), E(H).Nonempty ∧ H.IsConnected) ∧
      ∃ H : Hypergraph (Fin 3), E(H).Nonempty ∧ H.HasNonemptyEdges ∧ ¬ H.IsConnected := by
  refine ⟨?_, ?_⟩
  · let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {{0, 1}, {1, 2}},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨{0, 1}, Or.inl rfl⟩, ⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have h01 : H.VertReachable 0 1 :=
      VertReachable.of_mem_edgeSet (H := H) (Or.inl rfl) (by simp) (by simp)
    have h12 : H.VertReachable 1 2 :=
      VertReachable.of_mem_edgeSet (H := H) (Or.inr rfl) (by simp) (by simp)
    have h1x : ∀ x : Fin 3, H.VertReachable 1 x := fun x ↦ by
      fin_cases x
      · exact h01.symm
      · exact VertReachable.refl (Set.mem_univ 1)
      · exact h12
    exact (h1x u).symm.trans (h1x v)
  · let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {{0, 1}},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨{0, 1}, rfl⟩, hasNonemptyEdges_iff_empty_notMem.mpr fun h ↦
      (Set.insert_nonempty (0 : Fin 3) {1}).ne_empty h.symm, ?_⟩
    rw [isConnected_iff_componentCount_eq_one]
    have h1 : H = H.spanningSub {{0, 1}} := by ext <;> simp [H]
    have hc : H.componentCount = 2 := by
      rw [h1, H.componentCount_spanningSub_singleton (Set.toFinite _) rfl ⟨0, by simp⟩]
      have ho : H.order = 3 := by simp [order_def, H]
      rw [ho, Set.ncard_pair (by decide)]
    omega

/-- Positive and negative `[Nontrivial]` separation witnesses on `Fin 3` for
`Hypergraph.VertReachable`: in the single `2`-edge hypergraph `{{0, 1}}`, vertices `0` and `1`
are mutually reachable whereas `0` and `2` are not. -/
theorem exists_vertReachable_and_not_vertReachable_fin_three :
    ∃ H : Hypergraph (Fin 3),
      E(H).Nonempty ∧ H.VertReachable 0 1 ∧ ¬ H.VertReachable 0 2 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, ⟨{0, 1}, rfl⟩,
    VertReachable.of_mem_edgeSet (H := H) rfl (by simp) (by simp), ?_⟩
  rintro ⟨-, -, hrel⟩
  have hmem : ∀ {x y : Fin 3}, Relation.ReflTransGen H.Adj x y →
      x ∈ ({0, 1} : Set (Fin 3)) → y ∈ ({0, 1} : Set (Fin 3)) := by
    intro x y hr hx
    induction hr with
    | refl => exact hx
    | tail _ hadj _ =>
      obtain ⟨_, e, he, -, hy⟩ := hadj
      have heq : e = {0, 1} := he
      exact heq ▸ hy
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hmem hrel (by simp)
  simp at h2

end NonVacuityWitnesses

end Hypergraph
