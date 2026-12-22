module

public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.Basic

/-!
# General Position Sets, Variety Invariants, and Block-Graph Collapse

This module develops the foundational theory of general position sets and their three standard
variants (total, outer, and dual general position sets) on simple graphs:

1. **$X$-positionable vertices (`SimpleGraph.IsPositionable`)**:
   equivalence between shortest-path and shortest-walk formulations, internal-vertex avoidance,
   symmetry, reflexivity, adjacency, emptiness, and antitonicity.
2. **The general position variety (`SimpleGraph.IsGeneralPositionSet`,
   `SimpleGraph.IsTotalGeneralPositionSet`, `SimpleGraph.IsOuterGeneralPositionSet`,
   `SimpleGraph.IsDualGeneralPositionSet`)**:
   empty, singleton, and subset closure properties, connections to mutual visibility and total
   mutual visibility, and implication hierarchy.
3. **Simplicial vertices and general position numbers (`SimpleGraph.simplicialVerts`,
   `SimpleGraph.simplicialNumber`, `SimpleGraph.generalPositionNumber`,
   `SimpleGraph.totalGeneralPositionNumber`, `SimpleGraph.outerGeneralPositionNumber`,
   `SimpleGraph.dualGeneralPositionNumber`)**:
   finite attainment, cardinality upper bounds, mutual-visibility bound, and variety inequalities.
4. **Isomorphism invariance**:
   transport of positionability, all four general position predicates, simplicial vertices, and all
   five numerical invariants along graph isomorphisms `G ≃g H`.
5. **Characterizations and block-graph collapse**:
   characterization of total general position sets as subsets of `G.simplicialVerts` and
   `G.totalGeneralPositionNumber = G.simplicialNumber`, characterization of dual general position
   sets via geodesic convexity of the complement, simpliciality of non-cut vertices in connected
   block graphs, and collapse of all four invariants to `G.simplicialNumber` on finite connected
   block graphs.
6. **Concrete non-vacuity and separation witnesses**:
   non-hereditary dual general position sets on `cycleGraph 5`, exact evaluation on
   `completeGraph (Fin 4)` and `pathGraph 4`, and vanishing total general position number on
   `cycleGraph 5`.

## Main declarations

- **Positionability**: `SimpleGraph.IsPositionable`, `SimpleGraph.isPositionable_def`,
  `SimpleGraph.isPositionable_iff`, `SimpleGraph.isPositionable_iff_walk`,
  `SimpleGraph.isPositionable_iff_internalVertices`, `SimpleGraph.IsPositionable.symm`,
  `SimpleGraph.isPositionable_self`, `SimpleGraph.Adj.isPositionable`,
  `SimpleGraph.isPositionable_empty`, `SimpleGraph.IsPositionable.anti`.
- **General position predicates**: `SimpleGraph.IsGeneralPositionSet`,
  `SimpleGraph.isGeneralPositionSet_def`, `SimpleGraph.isGeneralPositionSet_iff`,
  `SimpleGraph.isGeneralPositionSet_empty`, `SimpleGraph.isGeneralPositionSet_singleton`,
  `SimpleGraph.IsGeneralPositionSet.subset`,
  `SimpleGraph.IsGeneralPositionSet.isMutualVisibilitySet`,
  `SimpleGraph.IsTotalGeneralPositionSet`, `SimpleGraph.isTotalGeneralPositionSet_def`,
  `SimpleGraph.isTotalGeneralPositionSet_iff`, `SimpleGraph.isTotalGeneralPositionSet_empty`,
  `SimpleGraph.IsTotalGeneralPositionSet.subset`,
  `SimpleGraph.IsTotalGeneralPositionSet.isTotalMutualVisibilitySet`,
  `SimpleGraph.IsOuterGeneralPositionSet`, `SimpleGraph.isOuterGeneralPositionSet_def`,
  `SimpleGraph.isOuterGeneralPositionSet_iff`, `SimpleGraph.isOuterGeneralPositionSet_empty`,
  `SimpleGraph.isOuterGeneralPositionSet_singleton`,
  `SimpleGraph.IsOuterGeneralPositionSet.subset`,
  `SimpleGraph.IsTotalGeneralPositionSet.isOuterGeneralPositionSet`,
  `SimpleGraph.IsOuterGeneralPositionSet.isGeneralPositionSet`,
  `SimpleGraph.IsDualGeneralPositionSet`, `SimpleGraph.isDualGeneralPositionSet_def`,
  `SimpleGraph.isDualGeneralPositionSet_iff`, `SimpleGraph.isDualGeneralPositionSet_empty`,
  `SimpleGraph.IsTotalGeneralPositionSet.isDualGeneralPositionSet`,
  `SimpleGraph.IsDualGeneralPositionSet.isGeneralPositionSet`.
- **Simplicial & general position numbers**: `SimpleGraph.simplicialVerts`,
  `SimpleGraph.simplicialVerts_def`, `SimpleGraph.mem_simplicialVerts_iff`,
  `SimpleGraph.simplicialNumber`, `SimpleGraph.simplicialNumber_def`,
  `SimpleGraph.generalPositionNumber`, `SimpleGraph.generalPositionNumber_def`,
  `SimpleGraph.totalGeneralPositionNumber`, `SimpleGraph.totalGeneralPositionNumber_def`,
  `SimpleGraph.outerGeneralPositionNumber`, `SimpleGraph.outerGeneralPositionNumber_def`,
  `SimpleGraph.dualGeneralPositionNumber`, `SimpleGraph.dualGeneralPositionNumber_def`,
  finite attainment and upper bounds, and variety inequalities.
- **Isomorphism invariance**: `SimpleGraph.Iso.isPositionable_iff`,
  `SimpleGraph.Iso.isGeneralPositionSet_image_iff`,
  `SimpleGraph.Iso.isTotalGeneralPositionSet_image_iff`,
  `SimpleGraph.Iso.isOuterGeneralPositionSet_image_iff`,
  `SimpleGraph.Iso.isDualGeneralPositionSet_image_iff`, `SimpleGraph.Iso.simplicialVerts_image`,
  `SimpleGraph.Iso.simplicialNumber_eq`, `SimpleGraph.Iso.generalPositionNumber_eq`,
  `SimpleGraph.Iso.totalGeneralPositionNumber_eq`, `SimpleGraph.Iso.outerGeneralPositionNumber_eq`,
  `SimpleGraph.Iso.dualGeneralPositionNumber_eq`.
- **Characterizations & block-graph collapse**:
  `SimpleGraph.isTotalGeneralPositionSet_iff_subset_simplicialVerts`,
  `SimpleGraph.totalGeneralPositionNumber_eq_simplicialNumber`,
  `SimpleGraph.totalGeneralPositionNumber_eq_zero_iff_simplicialVerts_eq_empty`,
  `SimpleGraph.isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl`,
  `SimpleGraph.isDualGeneralPositionSet_of_subset_simplicialVerts`,
  `SimpleGraph.IsBlockGraph.isSimplicial_of_not_isCutVertex`,
  `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_simplicialNumber`,
  `SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber`.
- **Concrete witnesses**: `SimpleGraph.isDualGeneralPositionSet_cycleGraph_five_pair`,
  `SimpleGraph.not_isDualGeneralPositionSet_cycleGraph_five_singleton`,
  `SimpleGraph.totalGeneralPositionNumber_completeGraph_fin_four`,
  `SimpleGraph.generalPositionNumber_pathGraph_four`.

## References

* Jing Tian, Sandi Klavžar, *Variety of general position problems in graphs*, arXiv:2402.17338
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. $X$-Positionable Vertices -/

section Positionable

variable {V : Type*} {G : SimpleGraph V}

/-- Two vertices `u` and `v` are *`X`-positionable* in `G` if every shortest `u`–`v` path in `G`
meets `X` only at its endpoints `u` and `v`. -/
def IsPositionable (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  ∀ p : G.Walk u v, p.IsPath → (p.length : ℕ∞) = G.edist u v →
    ∀ x ∈ p.support, x ∈ X → x = u ∨ x = v

/-- Definitional expansion of `SimpleGraph.IsPositionable`. -/
lemma isPositionable_def (G : SimpleGraph V) (X : Set V) (u v : V) :
    G.IsPositionable X u v ↔
      ∀ p : G.Walk u v, p.IsPath → (p.length : ℕ∞) = G.edist u v →
        ∀ x ∈ p.support, x ∈ X → x = u ∨ x = v :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsPositionable`. -/
@[simp, grind =]
theorem isPositionable_iff {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ p : G.Walk u v, p.IsPath → (p.length : ℕ∞) = G.edist u v →
        ∀ x ∈ p.support, x ∈ X → x = u ∨ x = v :=
  Iff.rfl

/-- `X`-positionability along shortest simple paths is equivalent to `X`-positionability along all
shortest walks. -/
theorem isPositionable_iff_walk {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v →
        ∀ x ∈ p.support, x ∈ X → x = u ∨ x = v :=
  ⟨fun h p hlen ↦ h p (p.isPath_of_length_eq_edist hlen) hlen, fun h p _ hlen ↦ h p hlen⟩

private lemma mem_support_of_mem_internalVertices :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.internalVertices → x ∈ p.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx => by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma mem_internalVertices_of_mem_support_ne :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.support → x ≠ u → x ≠ v → x ∈ p.internalVertices
  | _, _, _, .nil, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | _, _, _, .cons _ .nil, hx, hxu, hxv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  | _, _, x, .cons (v := m) h₁ (.cons h₂ r), hx, hxu, hxv => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact (hxu rfl).elim
    · have htail_eq : (Walk.cons h₁ (Walk.cons h₂ r)).internalVertices =
          m :: (Walk.cons h₂ r).internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
      rw [htail_eq, List.mem_cons]
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (mem_internalVertices_of_mem_support_ne hx_tail hxm hxv)

private lemma mem_support_and_ne_of_mem_internalVertices_isPath {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.internalVertices) : x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hxp : x ∈ p.support := mem_support_of_mem_internalVertices hx
  have hxu : x ≠ u := by
    intro h; subst h
    rw [Walk.internalVertices_def] at hx
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  have hxv : x ≠ v := by
    intro h; subst h
    have hxrev : x ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)
  exact ⟨hxp, hxu, hxv⟩

/-- Two vertices `u` and `v` are `X`-positionable iff no shortest `u`–`v` walk contains an
internal vertex in `X`. -/
theorem isPositionable_iff_internalVertices {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → ∀ x ∈ p.internalVertices, x ∉ X := by
  rw [isPositionable_iff_walk]
  refine ⟨fun h p hlen x hx hxX ↦ ?_, fun h p hlen x hx hxX ↦ ?_⟩
  · obtain ⟨hsupp, hxu, hxv⟩ :=
      mem_support_and_ne_of_mem_internalVertices_isPath (p.isPath_of_length_eq_edist hlen) hx
    rcases h p hlen x hsupp hxX with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl
  · by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · exact absurd hxX (h p hlen x (mem_internalVertices_of_mem_support_ne hx hxu hxv))

/-- `X`-positionability is symmetric in the two endpoints. -/
@[symm]
theorem IsPositionable.symm {X : Set V} {u v : V} (h : G.IsPositionable X u v) :
    G.IsPositionable X v u := by
  rw [isPositionable_iff_walk] at h ⊢
  intro p hlen x hx hxX
  have hlen' : (p.reverse.length : ℕ∞) = G.edist u v := by
    rw [Walk.length_reverse, hlen, edist_comm]
  exact (h p.reverse hlen' x (by simpa using hx) hxX).symm

/-- Every vertex is `X`-positionable with itself for any subset `X`. -/
theorem isPositionable_self (G : SimpleGraph V) (X : Set V) (u : V) :
    G.IsPositionable X u u := by
  rw [isPositionable_iff_internalVertices]
  intro p hlen x hx
  have h0 : p.length = 0 := by simpa using hlen
  cases p with
  | nil => simp at hx
  | cons _ _ => simp at h0

/-- Adjacent vertices are `X`-positionable for any subset `X`. -/
theorem Adj.isPositionable {u v : V} (h : G.Adj u v) (X : Set V) :
    G.IsPositionable X u v := by
  rw [isPositionable_iff_internalVertices]
  intro p hlen x hx
  have h1 : p.length = 1 := by
    rw [edist_eq_one_iff_adj.mpr h] at hlen
    exact Nat.cast_injective hlen
  cases p with
  | nil => simp at h1
  | cons _ q =>
    cases q with
    | nil => simp at hx
    | cons _ _ => simp at h1

/-- Every pair of vertices is `∅`-positionable. -/
theorem isPositionable_empty (G : SimpleGraph V) (u v : V) :
    G.IsPositionable ∅ u v :=
  fun _ _ _ _ _ hx ↦ hx.elim

/-- Shrinking the vertex set `Y ⊆ X` preserves `X`-positionability. -/
theorem IsPositionable.anti {X Y : Set V} {u v : V} (hsub : Y ⊆ X)
    (h : G.IsPositionable X u v) : G.IsPositionable Y u v :=
  fun p hp hlen x hx hy ↦ h p hp hlen x hx (hsub hy)

/-- If `u` and `v` are reachable and `X`-positionable, then they are `X`-mutually visible. -/
theorem IsPositionable.isMutualVisible {X : Set V} {u v : V}
    (hr : G.Reachable u v) (h : G.IsPositionable X u v) : G.IsMutualVisible X u v := by
  obtain ⟨p, hlen⟩ := hr.exists_walk_length_eq_edist
  exact ⟨p, hlen, (isPositionable_iff_internalVertices.mp h) p hlen⟩

end Positionable

/-! ### 2. General Position Set Varieties -/

section GeneralPositionVariety

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex subset `X : Set V` is a *general position set* of `G` if every pair of vertices in
`X` is `X`-positionable. -/
def IsGeneralPositionSet (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v

/-- Definitional expansion of `SimpleGraph.IsGeneralPositionSet`. -/
lemma isGeneralPositionSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsGeneralPositionSet X ↔ ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsGeneralPositionSet`. -/
@[simp, grind =]
theorem isGeneralPositionSet_iff {X : Set V} :
    G.IsGeneralPositionSet X ↔ ∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v :=
  Iff.rfl

/-- The empty vertex set `∅` is a general position set in every simple graph. -/
theorem isGeneralPositionSet_empty (G : SimpleGraph V) : G.IsGeneralPositionSet ∅ :=
  fun _ _ hu ↦ hu.elim

/-- Every singleton vertex set is a general position set in every simple graph. -/
theorem isGeneralPositionSet_singleton (G : SimpleGraph V) (v : V) :
    G.IsGeneralPositionSet {v} := fun _ _ hu hw ↦ by
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hw]
  exact G.isPositionable_self {v} v

/-- Every pair of vertices `{u, v}` is a general position set in every simple graph. -/
theorem isGeneralPositionSet_pair (G : SimpleGraph V) (u v : V) :
    G.IsGeneralPositionSet {u, v} := by
  intro a b ha hb p _ hlen x _ hxmem
  rcases eq_or_ne a b with rfl | hab
  · cases p with
    | nil => simp_all
    | cons _ _ => simp at hlen
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hxmem with rfl | rfl <;> simp_all

/-- General position sets are downward closed under subset inclusion. -/
theorem IsGeneralPositionSet.subset {X Y : Set V} (hsub : Y ⊆ X)
    (hX : G.IsGeneralPositionSet X) : G.IsGeneralPositionSet Y :=
  fun _ _ hu hv ↦ (hX (hsub hu) (hsub hv)).anti hsub

/-- In a preconnected graph, every general position set is a mutual-visibility set. -/
theorem IsGeneralPositionSet.isMutualVisibilitySet {X : Set V}
    (hX : G.IsGeneralPositionSet X) (hG : G.Preconnected) : G.IsMutualVisibilitySet X :=
  fun u v hu hv ↦ (hX hu hv).isMutualVisible (hG u v)

/-- A vertex subset `X : Set V` is a *total general position set* of `G` if every pair of vertices
in `G` is `X`-positionable. -/
def IsTotalGeneralPositionSet (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ u v : V, G.IsPositionable X u v

/-- Definitional expansion of `SimpleGraph.IsTotalGeneralPositionSet`. -/
lemma isTotalGeneralPositionSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsTotalGeneralPositionSet X ↔ ∀ u v : V, G.IsPositionable X u v :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsTotalGeneralPositionSet`. -/
@[simp, grind =]
theorem isTotalGeneralPositionSet_iff {X : Set V} :
    G.IsTotalGeneralPositionSet X ↔ ∀ u v : V, G.IsPositionable X u v :=
  Iff.rfl

/-- The empty vertex set `∅` is a total general position set in every simple graph. -/
theorem isTotalGeneralPositionSet_empty (G : SimpleGraph V) : G.IsTotalGeneralPositionSet ∅ :=
  fun u v ↦ G.isPositionable_empty u v

/-- Total general position sets are downward closed under subset inclusion. -/
theorem IsTotalGeneralPositionSet.subset {X Y : Set V} (hsub : Y ⊆ X)
    (hX : G.IsTotalGeneralPositionSet X) : G.IsTotalGeneralPositionSet Y :=
  fun u v ↦ (hX u v).anti hsub

/-- Every total general position set is a general position set. -/
theorem IsTotalGeneralPositionSet.isGeneralPositionSet {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) : G.IsGeneralPositionSet X :=
  fun u v _ _ ↦ hX u v

/-- In a preconnected graph, every total general position set is a total mutual-visibility set. -/
theorem IsTotalGeneralPositionSet.isTotalMutualVisibilitySet {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) (hG : G.Preconnected) :
    IsTotalMutualVisibilitySet G X :=
  fun u v ↦ (hX u v).isMutualVisible (hG u v)

/-- A vertex subset `X : Set V` is an *outer general position set* of `G` if every pair of vertices
with at least one endpoint in `X` is `X`-positionable. -/
def IsOuterGeneralPositionSet (G : SimpleGraph V) (X : Set V) : Prop :=
  (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
    (∀ ⦃u v : V⦄, u ∈ X → v ∉ X → G.IsPositionable X u v)

/-- Definitional expansion of `SimpleGraph.IsOuterGeneralPositionSet`. -/
lemma isOuterGeneralPositionSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsOuterGeneralPositionSet X ↔
      (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
        (∀ ⦃u v : V⦄, u ∈ X → v ∉ X → G.IsPositionable X u v) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsOuterGeneralPositionSet`. -/
@[simp, grind =]
theorem isOuterGeneralPositionSet_iff {X : Set V} :
    G.IsOuterGeneralPositionSet X ↔
      (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
        (∀ ⦃u v : V⦄, u ∈ X → v ∉ X → G.IsPositionable X u v) :=
  Iff.rfl

/-- The empty vertex set `∅` is an outer general position set in every simple graph. -/
theorem isOuterGeneralPositionSet_empty (G : SimpleGraph V) : G.IsOuterGeneralPositionSet ∅ :=
  ⟨fun _ _ hu ↦ hu.elim, fun _ _ hu ↦ hu.elim⟩

/-- Every singleton vertex set is an outer general position set in every simple graph. -/
theorem isOuterGeneralPositionSet_singleton (G : SimpleGraph V) (v : V) :
    G.IsOuterGeneralPositionSet {v} := by
  refine ⟨G.isGeneralPositionSet_singleton v, fun u w hu _ p _ _ x _ hx ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hu hx
  exact Or.inl (hx.trans hu.symm)

/-- Outer general position sets are downward closed under subset inclusion. -/
theorem IsOuterGeneralPositionSet.subset {X Y : Set V} (hsub : Y ⊆ X)
    (hX : G.IsOuterGeneralPositionSet X) : G.IsOuterGeneralPositionSet Y := by
  have hall : ∀ ⦃u : V⦄, u ∈ X → ∀ v : V, G.IsPositionable X u v := fun u hu v ↦ by
    by_cases hv : v ∈ X
    · exact hX.1 hu hv
    · exact hX.2 hu hv
  exact ⟨fun _ _ hu hv ↦ (hall (hsub hu) _).anti hsub,
    fun _ _ hu _ ↦ (hall (hsub hu) _).anti hsub⟩

/-- Every total general position set is an outer general position set. -/
theorem IsTotalGeneralPositionSet.isOuterGeneralPositionSet {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) : G.IsOuterGeneralPositionSet X :=
  ⟨fun u v _ _ ↦ hX u v, fun u v _ _ ↦ hX u v⟩

/-- Every outer general position set is a general position set. -/
theorem IsOuterGeneralPositionSet.isGeneralPositionSet {X : Set V}
    (hX : G.IsOuterGeneralPositionSet X) : G.IsGeneralPositionSet X :=
  hX.1

/-- A vertex subset `X : Set V` is a *dual general position set* of `G` if every pair of vertices
inside `X` and every pair of vertices outside `X` is `X`-positionable. -/
def IsDualGeneralPositionSet (G : SimpleGraph V) (X : Set V) : Prop :=
  (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
    (∀ ⦃u v : V⦄, u ∉ X → v ∉ X → G.IsPositionable X u v)

/-- Definitional expansion of `SimpleGraph.IsDualGeneralPositionSet`. -/
lemma isDualGeneralPositionSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsDualGeneralPositionSet X ↔
      (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
        (∀ ⦃u v : V⦄, u ∉ X → v ∉ X → G.IsPositionable X u v) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsDualGeneralPositionSet`. -/
@[simp, grind =]
theorem isDualGeneralPositionSet_iff {X : Set V} :
    G.IsDualGeneralPositionSet X ↔
      (∀ ⦃u v : V⦄, u ∈ X → v ∈ X → G.IsPositionable X u v) ∧
        (∀ ⦃u v : V⦄, u ∉ X → v ∉ X → G.IsPositionable X u v) :=
  Iff.rfl

/-- The empty vertex set `∅` is a dual general position set in every simple graph. -/
theorem isDualGeneralPositionSet_empty (G : SimpleGraph V) : G.IsDualGeneralPositionSet ∅ :=
  ⟨fun _ _ hu ↦ hu.elim, fun u v _ _ ↦ G.isPositionable_empty u v⟩

/-- Every total general position set is a dual general position set. -/
theorem IsTotalGeneralPositionSet.isDualGeneralPositionSet {X : Set V}
    (hX : G.IsTotalGeneralPositionSet X) : G.IsDualGeneralPositionSet X :=
  ⟨fun u v _ _ ↦ hX u v, fun u v _ _ ↦ hX u v⟩

/-- Every dual general position set is a general position set. -/
theorem IsDualGeneralPositionSet.isGeneralPositionSet {X : Set V}
    (hX : G.IsDualGeneralPositionSet X) : G.IsGeneralPositionSet X :=
  hX.1

end GeneralPositionVariety

/-! ### 3. Simplicial Vertices, General Position Numbers, and Variety Inequalities -/

section GeneralPositionNumbers

variable {V : Type*} {G : SimpleGraph V}

/-- The set `G.simplicialVerts` ($\mathrm{Simp}(G)$) of simplicial vertices of `G`. -/
def simplicialVerts (G : SimpleGraph V) : Set V :=
  {v : V | G.IsSimplicial v}

/-- Definitional expansion of `SimpleGraph.simplicialVerts`. -/
lemma simplicialVerts_def (G : SimpleGraph V) :
    G.simplicialVerts = {v : V | G.IsSimplicial v} :=
  rfl

/-- Membership characterization for `SimpleGraph.simplicialVerts`. -/
@[simp, grind =]
theorem mem_simplicialVerts_iff {v : V} : v ∈ G.simplicialVerts ↔ G.IsSimplicial v :=
  Iff.rfl

/-- The *simplicial number* `G.simplicialNumber` ($s(G)$): the cardinality
`G.simplicialVerts.ncard` of the set of simplicial vertices of `G`. -/
noncomputable def simplicialNumber (G : SimpleGraph V) : ℕ :=
  G.simplicialVerts.ncard

/-- Definitional expansion of `SimpleGraph.simplicialNumber`. -/
lemma simplicialNumber_def (G : SimpleGraph V) :
    G.simplicialNumber = G.simplicialVerts.ncard :=
  rfl

/-- On a finite vertex type, `G.simplicialNumber ≤ Nat.card V`. -/
theorem simplicialNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.simplicialNumber ≤ Nat.card V := by
  rw [simplicialNumber_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma bddAbove_cardSet (G : SimpleGraph V) (P : SimpleGraph V → Set V → Prop) [Finite V] :
    BddAbove {n | ∃ S : Finset V, S.card = n ∧ P G (S : Set V)} := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, h, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_cardSet_of_empty {P : SimpleGraph V → Set V → Prop} (hempty : P G ∅) :
    {n | ∃ S : Finset V, S.card = n ∧ P G (S : Set V)}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simpa [Finset.coe_empty] using hempty⟩

private lemma card_le_sSup_cardSet [Finite V] {P : SimpleGraph V → Set V → Prop} {S : Finset V}
    (hS : P G (S : Set V)) :
    S.card ≤ sSup {n | ∃ T : Finset V, T.card = n ∧ P G (T : Set V)} :=
  le_csSup (bddAbove_cardSet G P) ⟨S, rfl, hS⟩

private lemma ncard_le_sSup_cardSet [Finite V] {P : SimpleGraph V → Set V → Prop} {S : Set V}
    (hS : P G S) :
    S.ncard ≤ sSup {n | ∃ T : Finset V, T.card = n ∧ P G (T : Set V)} := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact card_le_sSup_cardSet (by simpa using hS)

private lemma exists_ncard_eq_sSup_cardSet [Finite V] {P : SimpleGraph V → Set V → Prop}
    (hempty : P G ∅) :
    ∃ S : Set V, P G S ∧ S.ncard = sSup {n | ∃ T : Finset V, T.card = n ∧ P G (T : Set V)} := by
  obtain ⟨S, hcard, hS⟩ :=
    Nat.sSup_mem (nonempty_cardSet_of_empty hempty) (bddAbove_cardSet G P)
  exact ⟨S, hS, by rw [Set.ncard_coe_finset, hcard]⟩

private lemma sSup_cardSet_le_card [Finite V] (G : SimpleGraph V)
    (P : SimpleGraph V → Set V → Prop) :
    sSup {n | ∃ S : Finset V, S.card = n ∧ P G (S : Set V)} ≤ Nat.card V := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

private lemma sSup_cardSet_mono [Finite V] {P Q : SimpleGraph V → Set V → Prop}
    (hPQ : ∀ S : Set V, P G S → Q G S) :
    sSup {n | ∃ S : Finset V, S.card = n ∧ P G (S : Set V)} ≤
      sSup {n | ∃ S : Finset V, S.card = n ∧ Q G (S : Set V)} := by
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  exact card_le_sSup_cardSet (hPQ _ hS)

/-- The *general position number* `G.generalPositionNumber` ($\mathrm{gp}(G)$): the maximum
cardinality of a finite general position set of `G` (totalized to `0` if unbounded). -/
noncomputable def generalPositionNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsGeneralPositionSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.generalPositionNumber`. -/
lemma generalPositionNumber_def (G : SimpleGraph V) :
    G.generalPositionNumber =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsGeneralPositionSet (S : Set V)} :=
  rfl

/-- The cardinality of any finite general position set is at most `G.generalPositionNumber`. -/
theorem IsGeneralPositionSet.card_le_generalPositionNumber [Finite V] {S : Finset V}
    (hS : G.IsGeneralPositionSet (S : Set V)) : S.card ≤ G.generalPositionNumber :=
  card_le_sSup_cardSet hS

/-- On a finite vertex type, the `ncard` of any general position set is at most
`G.generalPositionNumber`. -/
theorem IsGeneralPositionSet.ncard_le_generalPositionNumber [Finite V] {S : Set V}
    (hS : G.IsGeneralPositionSet S) : S.ncard ≤ G.generalPositionNumber :=
  ncard_le_sSup_cardSet hS

/-- Every finite graph admits a general position set attaining `G.generalPositionNumber`. -/
theorem exists_isGeneralPositionSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber :=
  exists_ncard_eq_sSup_cardSet G.isGeneralPositionSet_empty

/-- On a finite vertex type, `G.generalPositionNumber ≤ Nat.card V`. -/
theorem generalPositionNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.generalPositionNumber ≤ Nat.card V :=
  sSup_cardSet_le_card G IsGeneralPositionSet

/-- On a finite preconnected graph, `G.generalPositionNumber ≤ G.mutualVisibilityNumber`. -/
theorem generalPositionNumber_le_mutualVisibilityNumber [Finite V] (G : SimpleGraph V)
    (hG : G.Preconnected) : G.generalPositionNumber ≤ mutualVisibilityNumber G := by
  rw [generalPositionNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.card_le_mutualVisibilityNumber
    (hS.isMutualVisibilitySet hG)

/-- The *total general position number* `G.totalGeneralPositionNumber`
($\mathrm{gp}_{\mathrm{t}}(G)$): the maximum cardinality of a finite total general position set
of `G` (totalized to `0` if unbounded). -/
noncomputable def totalGeneralPositionNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsTotalGeneralPositionSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.totalGeneralPositionNumber`. -/
lemma totalGeneralPositionNumber_def (G : SimpleGraph V) :
    G.totalGeneralPositionNumber =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsTotalGeneralPositionSet (S : Set V)} :=
  rfl

/-- The cardinality of any finite total general position set is at most
`G.totalGeneralPositionNumber`. -/
theorem IsTotalGeneralPositionSet.card_le_totalGeneralPositionNumber [Finite V] {S : Finset V}
    (hS : G.IsTotalGeneralPositionSet (S : Set V)) :
    S.card ≤ G.totalGeneralPositionNumber :=
  card_le_sSup_cardSet hS

/-- On a finite vertex type, the `ncard` of any total general position set is at most
`G.totalGeneralPositionNumber`. -/
theorem IsTotalGeneralPositionSet.ncard_le_totalGeneralPositionNumber [Finite V] {S : Set V}
    (hS : G.IsTotalGeneralPositionSet S) : S.ncard ≤ G.totalGeneralPositionNumber :=
  ncard_le_sSup_cardSet hS

/-- Every finite graph admits a total general position set attaining
`G.totalGeneralPositionNumber`. -/
theorem exists_isTotalGeneralPositionSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsTotalGeneralPositionSet S ∧ S.ncard = G.totalGeneralPositionNumber :=
  exists_ncard_eq_sSup_cardSet G.isTotalGeneralPositionSet_empty

/-- On a finite vertex type, `G.totalGeneralPositionNumber ≤ Nat.card V`. -/
theorem totalGeneralPositionNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.totalGeneralPositionNumber ≤ Nat.card V :=
  sSup_cardSet_le_card G IsTotalGeneralPositionSet

/-- The *outer general position number* `G.outerGeneralPositionNumber`
($\mathrm{gp}_{\mathrm{o}}(G)$): the maximum cardinality of a finite outer general position set
of `G` (totalized to `0` if unbounded). -/
noncomputable def outerGeneralPositionNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsOuterGeneralPositionSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.outerGeneralPositionNumber`. -/
lemma outerGeneralPositionNumber_def (G : SimpleGraph V) :
    G.outerGeneralPositionNumber =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsOuterGeneralPositionSet (S : Set V)} :=
  rfl

/-- The cardinality of any finite outer general position set is at most
`G.outerGeneralPositionNumber`. -/
theorem IsOuterGeneralPositionSet.card_le_outerGeneralPositionNumber [Finite V] {S : Finset V}
    (hS : G.IsOuterGeneralPositionSet (S : Set V)) :
    S.card ≤ G.outerGeneralPositionNumber :=
  card_le_sSup_cardSet hS

/-- On a finite vertex type, the `ncard` of any outer general position set is at most
`G.outerGeneralPositionNumber`. -/
theorem IsOuterGeneralPositionSet.ncard_le_outerGeneralPositionNumber [Finite V] {S : Set V}
    (hS : G.IsOuterGeneralPositionSet S) : S.ncard ≤ G.outerGeneralPositionNumber :=
  ncard_le_sSup_cardSet hS

/-- Every finite graph admits an outer general position set attaining
`G.outerGeneralPositionNumber`. -/
theorem exists_isOuterGeneralPositionSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsOuterGeneralPositionSet S ∧ S.ncard = G.outerGeneralPositionNumber :=
  exists_ncard_eq_sSup_cardSet G.isOuterGeneralPositionSet_empty

/-- On a finite vertex type, `G.outerGeneralPositionNumber ≤ Nat.card V`. -/
theorem outerGeneralPositionNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.outerGeneralPositionNumber ≤ Nat.card V :=
  sSup_cardSet_le_card G IsOuterGeneralPositionSet

/-- The *dual general position number* `G.dualGeneralPositionNumber`
($\mathrm{gp}_{\mathrm{d}}(G)$): the maximum cardinality of a finite dual general position set
of `G` (totalized to `0` if unbounded). -/
noncomputable def dualGeneralPositionNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsDualGeneralPositionSet (S : Set V)}

/-- Definitional expansion of `SimpleGraph.dualGeneralPositionNumber`. -/
lemma dualGeneralPositionNumber_def (G : SimpleGraph V) :
    G.dualGeneralPositionNumber =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsDualGeneralPositionSet (S : Set V)} :=
  rfl

/-- The cardinality of any finite dual general position set is at most
`G.dualGeneralPositionNumber`. -/
theorem IsDualGeneralPositionSet.card_le_dualGeneralPositionNumber [Finite V] {S : Finset V}
    (hS : G.IsDualGeneralPositionSet (S : Set V)) :
    S.card ≤ G.dualGeneralPositionNumber :=
  card_le_sSup_cardSet hS

/-- On a finite vertex type, the `ncard` of any dual general position set is at most
`G.dualGeneralPositionNumber`. -/
theorem IsDualGeneralPositionSet.ncard_le_dualGeneralPositionNumber [Finite V] {S : Set V}
    (hS : G.IsDualGeneralPositionSet S) : S.ncard ≤ G.dualGeneralPositionNumber :=
  ncard_le_sSup_cardSet hS

/-- Every finite graph admits a dual general position set attaining
`G.dualGeneralPositionNumber`. -/
theorem exists_isDualGeneralPositionSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsDualGeneralPositionSet S ∧ S.ncard = G.dualGeneralPositionNumber :=
  exists_ncard_eq_sSup_cardSet G.isDualGeneralPositionSet_empty

/-- On a finite vertex type, `G.dualGeneralPositionNumber ≤ Nat.card V`. -/
theorem dualGeneralPositionNumber_le_card [Finite V] (G : SimpleGraph V) :
    G.dualGeneralPositionNumber ≤ Nat.card V :=
  sSup_cardSet_le_card G IsDualGeneralPositionSet

/-- On a finite vertex type,
`G.totalGeneralPositionNumber ≤ G.outerGeneralPositionNumber`. -/
theorem totalGeneralPositionNumber_le_outerGeneralPositionNumber [Finite V] (G : SimpleGraph V) :
    G.totalGeneralPositionNumber ≤ G.outerGeneralPositionNumber :=
  sSup_cardSet_mono fun _ hS ↦ hS.isOuterGeneralPositionSet

/-- On a finite vertex type,
`G.outerGeneralPositionNumber ≤ G.generalPositionNumber`. -/
theorem outerGeneralPositionNumber_le_generalPositionNumber [Finite V] (G : SimpleGraph V) :
    G.outerGeneralPositionNumber ≤ G.generalPositionNumber :=
  sSup_cardSet_mono fun _ hS ↦ hS.isGeneralPositionSet

/-- On a finite vertex type,
`G.totalGeneralPositionNumber ≤ G.dualGeneralPositionNumber`. -/
theorem totalGeneralPositionNumber_le_dualGeneralPositionNumber [Finite V] (G : SimpleGraph V) :
    G.totalGeneralPositionNumber ≤ G.dualGeneralPositionNumber :=
  sSup_cardSet_mono fun _ hS ↦ hS.isDualGeneralPositionSet

/-- On a finite vertex type,
`G.dualGeneralPositionNumber ≤ G.generalPositionNumber`. -/
theorem dualGeneralPositionNumber_le_generalPositionNumber [Finite V] (G : SimpleGraph V) :
    G.dualGeneralPositionNumber ≤ G.generalPositionNumber :=
  sSup_cardSet_mono fun _ hS ↦ hS.isGeneralPositionSet

end GeneralPositionNumbers

/-! ### 4. Graph Isomorphism Invariance -/

section IsomorphismInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve and reflect `X`-positionability. -/
theorem Iso.isPositionable_iff (e : G ≃g H) {X : Set V} {u v : V} :
    H.IsPositionable (e '' X) (e u) (e v) ↔ G.IsPositionable X u v := by
  rw [isPositionable_iff_walk, isPositionable_iff_walk]
  refine ⟨fun h p hlen x hx hxX ↦ ?_, fun h q hlen y hy hyX ↦ ?_⟩
  · have hlen' : ((p.map e.toHom).length : ℕ∞) = H.edist (e u) (e v) := by
      rw [Walk.length_map, hlen, e.edist_eq]
    have hx' : e x ∈ (p.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hx
    rcases h (p.map e.toHom) hlen' (e x) hx' ⟨x, hxX, rfl⟩ with heq | heq
    · exact Or.inl (e.injective heq)
    · exact Or.inr (e.injective heq)
  · obtain ⟨x, hxX, rfl⟩ := hyX
    let p : G.Walk u v := (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hlen' : (p.length : ℕ∞) = G.edist u v := by
      rw [Walk.length_copy, Walk.length_map, hlen, e.edist_eq]
    have hx' : x ∈ p.support := by
      rw [Walk.support_copy, Walk.support_map, List.mem_map]
      exact ⟨e x, hy, e.symm_apply_apply x⟩
    rcases h p hlen' x hx' hxX with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Graph isomorphisms preserve and reflect general position sets under direct image. -/
theorem Iso.isGeneralPositionSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsGeneralPositionSet (e '' X) ↔ G.IsGeneralPositionSet X := by
  refine ⟨fun h u v hu hv ↦
      e.isPositionable_iff.mp (h (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)), ?_⟩
  rintro h _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact e.isPositionable_iff.mpr (h hu hv)

/-- Graph isomorphisms preserve and reflect total general position sets under direct image. -/
theorem Iso.isTotalGeneralPositionSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsTotalGeneralPositionSet (e '' X) ↔ G.IsTotalGeneralPositionSet X := by
  refine ⟨fun h u v ↦ e.isPositionable_iff.mp (h (e u) (e v)), fun h u' v' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  obtain ⟨v, rfl⟩ := e.surjective v'
  exact e.isPositionable_iff.mpr (h u v)

/-- Graph isomorphisms preserve and reflect outer general position sets under direct image. -/
theorem Iso.isOuterGeneralPositionSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsOuterGeneralPositionSet (e '' X) ↔ G.IsOuterGeneralPositionSet X := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v hu hv ↦
      e.isPositionable_iff.mp (h₁ (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)),
    fun u v hu hv ↦ e.isPositionable_iff.mp
      (h₂ (Set.mem_image_of_mem e hu) (fun hmem ↦ hv ((e.injective.mem_set_image).mp hmem)))⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact e.isPositionable_iff.mpr (h₁ hu hv)
  · rintro _ v' ⟨u, hu, rfl⟩ hv'
    obtain ⟨v, rfl⟩ := e.surjective v'
    exact e.isPositionable_iff.mpr (h₂ hu (fun hv ↦ hv' (Set.mem_image_of_mem e hv)))

/-- Graph isomorphisms preserve and reflect dual general position sets under direct image. -/
theorem Iso.isDualGeneralPositionSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsDualGeneralPositionSet (e '' X) ↔ G.IsDualGeneralPositionSet X := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v hu hv ↦
      e.isPositionable_iff.mp (h₁ (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)),
    fun u v hu hv ↦ e.isPositionable_iff.mp
      (h₂ (fun hm ↦ hu ((e.injective.mem_set_image).mp hm))
        (fun hm ↦ hv ((e.injective.mem_set_image).mp hm)))⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨?_, fun u' v' hu' hv' ↦ ?_⟩⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact e.isPositionable_iff.mpr (h₁ hu hv)
  · obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    exact e.isPositionable_iff.mpr
      (h₂ (fun hu ↦ hu' (Set.mem_image_of_mem e hu)) (fun hv ↦ hv' (Set.mem_image_of_mem e hv)))

/-- Graph isomorphisms map `G.simplicialVerts` onto `H.simplicialVerts`. -/
theorem Iso.simplicialVerts_image (e : G ≃g H) :
    e '' G.simplicialVerts = H.simplicialVerts := by
  ext w
  simp only [Set.mem_image, mem_simplicialVerts_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.isSimplicial_iff v).mpr hv
  · intro hw
    exact ⟨e.symm w, (e.isSimplicial_iff (e.symm w)).mp (by simpa using hw), e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve `simplicialNumber`. -/
theorem Iso.simplicialNumber_eq (e : G ≃g H) :
    G.simplicialNumber = H.simplicialNumber := by
  rw [simplicialNumber_def, simplicialNumber_def, ← e.simplicialVerts_image,
    Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `generalPositionNumber`. -/
theorem Iso.generalPositionNumber_eq (e : G ≃g H) :
    G.generalPositionNumber = H.generalPositionNumber := by
  rw [generalPositionNumber_def, generalPositionNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isGeneralPositionSet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isGeneralPositionSet_image_iff.mpr hT

/-- Graph isomorphisms preserve `totalGeneralPositionNumber`. -/
theorem Iso.totalGeneralPositionNumber_eq (e : G ≃g H) :
    G.totalGeneralPositionNumber = H.totalGeneralPositionNumber := by
  rw [totalGeneralPositionNumber_def, totalGeneralPositionNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isTotalGeneralPositionSet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isTotalGeneralPositionSet_image_iff.mpr hT

/-- Graph isomorphisms preserve `outerGeneralPositionNumber`. -/
theorem Iso.outerGeneralPositionNumber_eq (e : G ≃g H) :
    G.outerGeneralPositionNumber = H.outerGeneralPositionNumber := by
  rw [outerGeneralPositionNumber_def, outerGeneralPositionNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isOuterGeneralPositionSet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isOuterGeneralPositionSet_image_iff.mpr hT

/-- Graph isomorphisms preserve `dualGeneralPositionNumber`. -/
theorem Iso.dualGeneralPositionNumber_eq (e : G ≃g H) :
    G.dualGeneralPositionNumber = H.dualGeneralPositionNumber := by
  rw [dualGeneralPositionNumber_def, dualGeneralPositionNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.isDualGeneralPositionSet_image_iff.mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact e.symm.isDualGeneralPositionSet_image_iff.mpr hT

end IsomorphismInvariance

/-! ### 5. Main Characterizations and Block-Graph Collapse -/

section CharacterizationsAndCollapse

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_eq_two_and_adj_of_mem_internalVertices_shortest {u v x : V} {p : G.Walk u v}
    (hlen : (p.length : ℕ∞) = G.edist u v) (hx : x ∈ p.internalVertices) :
    ∃ a b : V, G.Adj x a ∧ G.Adj x b ∧ G.dist a b = 2 := by
  classical
  have hp : p.IsPath := p.isPath_of_length_eq_edist hlen
  obtain ⟨hxp, hxu, hxv⟩ := mem_support_and_ne_of_mem_internalVertices_isPath hp hx
  let q := p.takeUntil x hxp
  let r := p.dropUntil x hxp
  have hqnil : ¬ q.Nil := (Walk.nil_takeUntil p hxp).not.mpr hxu.symm
  have hrnil : ¬ r.Nil := Walk.not_nil_of_ne hxv
  let a := q.penultimate
  let b := r.snd
  have hadj₁ : G.Adj a x := q.adj_penultimate hqnil
  have hadj₂ : G.Adj x b := r.adj_snd hrnil
  let s : G.Walk a b := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hs_sub : s.IsSubwalk p := by
    refine ⟨q.dropLast, r.tail, ?_⟩
    rw [← Walk.append_assoc]
    have hcons : s.append r.tail = Walk.cons hadj₁ (Walk.cons hadj₂ r.tail) := rfl
    rw [hcons, r.cons_tail_eq hrnil, ← Walk.concat_append, q.concat_dropLast hadj₁]
    exact (Walk.take_spec p hxp).symm
  have hplen : p.length = G.dist u v := by rw [dist, ← hlen, ENat.toNat_natCast]
  exact ⟨a, b, hadj₁.symm, hadj₂, (length_eq_dist_of_subwalk hplen hs_sub).symm⟩

/-- A subset `X : Set V` is a total general position set of `G` if and only if every vertex in `X`
is simplicial in `G`. -/
theorem isTotalGeneralPositionSet_iff_subset_simplicialVerts {X : Set V} :
    G.IsTotalGeneralPositionSet X ↔ X ⊆ G.simplicialVerts := by
  refine ⟨fun hX x hxX ↦ ?_, fun hsub u v ↦ ?_⟩
  · rw [mem_simplicialVerts_iff, isSimplicial_iff]
    intro a ha b hb hab
    rw [mem_neighborSet] at ha hb
    by_contra hnadj
    have hed : G.edist a b = 2 :=
      edist_eq_two_iff.mpr ⟨hab, hnadj, ⟨x, ha.symm, hb.symm⟩⟩
    let p : G.Walk a b := Walk.cons ha.symm (Walk.cons hb Walk.nil)
    have hlen : (p.length : ℕ∞) = G.edist a b := by simp [p, hed]
    rcases (isPositionable_iff_walk.mp (hX a b)) p hlen x (by simp [p]) hxX with hxa | hxb
    · exact ha.ne hxa
    · exact hb.ne hxb
  · rw [isPositionable_iff_internalVertices]
    intro p hlen x hx hxX
    obtain ⟨a, b, hxa, hxb, hdist⟩ := dist_eq_two_and_adj_of_mem_internalVertices_shortest hlen hx
    have hab : a ≠ b := fun h ↦ by simp [h] at hdist
    have hnadj : ¬ G.Adj a b := fun h ↦ by simp [dist_eq_one_iff_adj.mpr h] at hdist
    exact hnadj ((isSimplicial_iff.mp (mem_simplicialVerts_iff.mp (hsub hxX))) hxa hxb hab)

/-- In any simple graph `G`, `G.totalGeneralPositionNumber = G.simplicialNumber`. -/
theorem totalGeneralPositionNumber_eq_simplicialNumber (G : SimpleGraph V) :
    G.totalGeneralPositionNumber = G.simplicialNumber := by
  rw [totalGeneralPositionNumber_def, simplicialNumber_def]
  simp only [isTotalGeneralPositionSet_iff_subset_simplicialVerts]
  by_cases hfin : G.simplicialVerts.Finite
  · obtain ⟨F, hF⟩ := hfin.exists_finset_coe
    rw [← hF, Set.ncard_coe_finset]
    refine le_antisymm (nat_sSup_le ?_) (le_csSup ?_ ⟨F, rfl, Set.Subset.rfl⟩)
    · rintro n ⟨S, rfl, hSF⟩
      exact Finset.card_le_card (Finset.coe_subset.mp hSF)
    · exact ⟨F.card, fun _ ⟨S, hcard, hSF⟩ ↦ hcard ▸ Finset.card_le_card (Finset.coe_subset.mp hSF)⟩
  · have hinf : G.simplicialVerts.Infinite := hfin
    rw [hinf.ncard]
    have huniv :
        {n | ∃ S : Finset V, S.card = n ∧ (S : Set V) ⊆ G.simplicialVerts} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨S, hsub, hcard⟩ := hinf.exists_subset_card_eq n
      exact ⟨S, hcard, hsub⟩
    rw [huniv]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ

/-- On a finite vertex type, `G.totalGeneralPositionNumber = 0` if and only if `G` has no
simplicial vertices. -/
theorem totalGeneralPositionNumber_eq_zero_iff_simplicialVerts_eq_empty [Finite V]
    (G : SimpleGraph V) :
    G.totalGeneralPositionNumber = 0 ↔ G.simplicialVerts = ∅ := by
  rw [totalGeneralPositionNumber_eq_simplicialNumber, simplicialNumber_def,
    Set.ncard_eq_zero G.simplicialVerts.toFinite]

/-- A subset `X : Set V` is a dual general position set of `G` if and only if `X` is a general
position set and its complement `Xᶜ` is geodesically convex in `G`. -/
theorem isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl {X : Set V} :
    G.IsDualGeneralPositionSet X ↔ G.IsGeneralPositionSet X ∧ IsConvexSet G Xᶜ := by
  rw [isDualGeneralPositionSet_iff, isGeneralPositionSet_iff]
  refine and_congr_right' ?_
  simp only [isPositionable_iff_walk, isConvexSet_iff, Set.mem_compl_iff]
  refine ⟨fun h u v hu hv p hlen x hx hxX ↦ ?_, fun h u v hu hv p hlen x hx hxX ↦ ?_⟩
  · rcases h hu hv p hlen x hx hxX with rfl | rfl
    · exact hu hxX
    · exact hv hxX
  · exact absurd hxX (h hu hv p hlen x hx)

/-- Every subset of `G.simplicialVerts` is a dual general position set of `G`. -/
theorem isDualGeneralPositionSet_of_subset_simplicialVerts {X : Set V}
    (h : X ⊆ G.simplicialVerts) : G.IsDualGeneralPositionSet X :=
  (isTotalGeneralPositionSet_iff_subset_simplicialVerts.mpr h).isDualGeneralPositionSet

private lemma exists_isBlock_superset_of_not_isCutVertex {B : Set V}
    (hconn : (G.induce B).Connected) (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) :=
    {C : Set V | (G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v}
  have hzorn : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hchain hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨C₀, hC₀⟩ := hcne
      obtain ⟨⟨v₀, hv₀⟩⟩ := (hcP hC₀).1.nonempty
      refine (connected_iff (G.induce (⋃₀ c))).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀, C₀, hC₀, hv₀⟩⟩⟩
      obtain ⟨C₁, hC₁, haC₁⟩ := a.property
      obtain ⟨C₂, hC₂, hbC₂⟩ := b.property
      obtain ⟨C, hCc, hC₁C, hC₂C⟩ : ∃ C ∈ c, C₁ ⊆ C ∧ C₂ ⊆ C := by
        rcases hchain.total hC₁ hC₂ with h | h
        · exact ⟨C₂, hC₂, h, Set.Subset.rfl⟩
        · exact ⟨C₁, hC₁, Set.Subset.rfl, h⟩
      have hreach := (hcP hCc).1.preconnected ⟨a.val, hC₁C haC₁⟩ ⟨b.val, hC₂C hbC₂⟩
      exact ⟨(hreach.some).map (G.induceHomOfLE (Set.subset_sUnion_of_mem hCc)).toHom⟩
    · apply not_isCutVertex_induce_of_exists_walk
      intro x hx a ha b hb hax hbx
      obtain ⟨C₁, hC₁, hxC₁⟩ := hx
      obtain ⟨C₂, hC₂, haC₂⟩ := ha
      obtain ⟨C₃, hC₃, hbC₃⟩ := hb
      obtain ⟨C₁₂, hC₁₂, h₁, h₂⟩ : ∃ C₁₂ ∈ c, C₁ ⊆ C₁₂ ∧ C₂ ⊆ C₁₂ := by
        rcases hchain.total hC₁ hC₂ with h | h
        · exact ⟨C₂, hC₂, h, Set.Subset.rfl⟩
        · exact ⟨C₁, hC₁, Set.Subset.rfl, h⟩
      obtain ⟨C, hCc, h₁₂, h₃⟩ : ∃ C ∈ c, C₁₂ ⊆ C ∧ C₃ ⊆ C := by
        rcases hchain.total hC₁₂ hC₃ with h | h
        · exact ⟨C₃, hC₃, h, Set.Subset.rfl⟩
        · exact ⟨C₁₂, hC₁₂, Set.Subset.rfl, h⟩
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne (hcP hCc).1 (hcP hCc).2
        (h₁₂ (h₂ haC₂)) (h₃ hbC₃) hax hbx
      exact ⟨p, fun y hy ↦ ⟨Set.subset_sUnion_of_mem hCc (hp y hy).1, (hp y hy).2⟩⟩
  obtain ⟨M, hBM, hmax⟩ := zorn_subset_nonempty P hzorn B ⟨hconn, hcut⟩
  exact ⟨M, isBlock_iff.mpr ⟨hmax.prop.1, hmax.prop.2,
    fun {C} hCconn hCcut hMC ↦ (hmax.eq_of_ge ⟨hCconn, hCcut⟩ hMC).symm⟩, hBM⟩

/-- In any connected block graph, every non-cut vertex is simplicial. -/
theorem IsBlockGraph.isSimplicial_of_not_isCutVertex (hConn : G.Connected) (hBG : IsBlockGraph G)
    {v : V} (hv : ¬ G.IsCutVertex v) : G.IsSimplicial v := by
  rw [isSimplicial_iff]
  intro a ha b hb hab
  rw [mem_neighborSet] at ha hb
  by_contra hnadj
  have hav : a ≠ v := ha.ne'
  have hbv : b ≠ v := hb.ne'
  obtain ⟨q, hqpath, hvq⟩ := exists_isPath_notMem_support_iff.mpr
    ((hConn.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex hv hav hbv)
  rcases q with _ | @⟨_, _, _, h₁, q'⟩
  · exact absurd rfl hab
  · let c : G.Walk v v := Walk.cons ha ((Walk.cons h₁ q').concat hb.symm)
    have hc_cyc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hqpath.concat hvq hb.symm, ?_⟩
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hvq ((Walk.cons h₁ q').fst_mem_support_of_mem_edges h)
      · exact hab (by simpa [Sym2.eq_iff, hbv.symm] using h)
    have hvc : (G.induce c.toSubgraph.verts).IsVertexConnected 2 :=
      hc_cyc.isVertexConnected_two_toSubgraph.mono fun _ _ hxy ↦
        induce_adj.mpr (c.toSubgraph.adj_sub hxy)
    obtain ⟨_, hconnC, hcutC⟩ := isVertexConnected_two_iff.mp hvc
    obtain ⟨B, hB, hcB⟩ := exists_isBlock_superset_of_not_isCutVertex hconnC hcutC
    have haB : a ∈ B := hcB (c.mem_verts_toSubgraph.mpr (by
      simp [c, Walk.support_cons, Walk.support_concat]))
    have hbB : b ∈ B := hcB (c.mem_verts_toSubgraph.mpr (by
      simp [c, Walk.support_cons, Walk.support_concat]))
    exact hnadj (hBG.isClique_of_isBlock hB haB hbB hab)

/-- Every finite connected block graph satisfies
`G.generalPositionNumber = G.simplicialNumber`. -/
theorem IsBlockGraph.generalPositionNumber_eq_simplicialNumber [Finite V]
    (hConn : G.Connected) (hBG : IsBlockGraph G) :
    G.generalPositionNumber = G.simplicialNumber := by
  refine le_antisymm ?_ ?_
  · calc G.generalPositionNumber
        ≤ mutualVisibilityNumber G :=
          G.generalPositionNumber_le_mutualVisibilityNumber hConn.preconnected
      _ = {v : V | ¬ G.IsCutVertex v}.ncard :=
          hBG.mutualVisibilityNumber_eq_ncard_nonCutVerts hConn
      _ ≤ G.simplicialVerts.ncard :=
          Set.ncard_le_ncard
            (fun _ hv ↦ IsBlockGraph.isSimplicial_of_not_isCutVertex hConn hBG hv)
            G.simplicialVerts.toFinite
      _ = G.simplicialNumber := rfl
  · rw [← G.totalGeneralPositionNumber_eq_simplicialNumber]
    exact G.totalGeneralPositionNumber_le_outerGeneralPositionNumber.trans
      G.outerGeneralPositionNumber_le_generalPositionNumber

/-- **Block-graph collapse theorem.** On any finite connected block graph `G`, all four general
position invariants coincide with `G.simplicialNumber`. -/
theorem IsBlockGraph.variety_eq_simplicialNumber [Finite V]
    (hConn : G.Connected) (hBG : IsBlockGraph G) :
    G.generalPositionNumber = G.outerGeneralPositionNumber ∧
      G.outerGeneralPositionNumber = G.dualGeneralPositionNumber ∧
      G.dualGeneralPositionNumber = G.totalGeneralPositionNumber ∧
      G.totalGeneralPositionNumber = G.simplicialNumber := by
  have h1 := G.totalGeneralPositionNumber_le_outerGeneralPositionNumber
  have h2 := G.outerGeneralPositionNumber_le_generalPositionNumber
  have h3 := G.totalGeneralPositionNumber_le_dualGeneralPositionNumber
  have h4 := G.dualGeneralPositionNumber_le_generalPositionNumber
  have htot := G.totalGeneralPositionNumber_eq_simplicialNumber
  have hgp := IsBlockGraph.generalPositionNumber_eq_simplicialNumber hConn hBG
  omega

end CharacterizationsAndCollapse

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

private def cycleGraphFiveShiftTwo : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.addRight (2 : Fin 5)
  map_rel_iff' := by simp [cycleGraph_adj]

/-- Positive dual general position witness: `{0, 1}` is a dual general position set in
`cycleGraph 5` (since its complement `{2, 3, 4}` is geodesically convex). -/
theorem isDualGeneralPositionSet_cycleGraph_five_pair :
    (cycleGraph 5).IsDualGeneralPositionSet ({0, 1} : Set (Fin 5)) := by
  rw [isDualGeneralPositionSet_iff_isGeneralPositionSet_and_isConvexSet_compl]
  refine ⟨(cycleGraph 5).isGeneralPositionSet_pair 0 1, ?_⟩
  have himg : cycleGraphFiveShiftTwo '' ({0, 1, 2} : Set (Fin 5)) =
      ({0, 1} : Set (Fin 5))ᶜ := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
      cycleGraphFiveShiftTwo]
    fin_cases x <;> decide
  rw [← himg]
  exact (PaperLib.SimpleGraph.Iso.isConvexSet_image_iff cycleGraphFiveShiftTwo).mpr
    isConvexSet_cycleGraph_five_zero_one_two

/-- Non-hereditary witness for dual general position sets: `{0} ⊆ {0, 1}` fails to be a dual
general position set in `cycleGraph 5` (since `1 - 0 - 4` is a shortest path leaving `{0}ᶜ`). -/
theorem not_isDualGeneralPositionSet_cycleGraph_five_singleton :
    ¬ (cycleGraph 5).IsDualGeneralPositionSet ({0} : Set (Fin 5)) := by
  intro h
  have h10 : (cycleGraph 5).Adj 1 0 := by decide
  have h04 : (cycleGraph 5).Adj 0 4 := by decide
  let p : (cycleGraph 5).Walk 1 4 := Walk.cons h10 (Walk.cons h04 Walk.nil)
  have hed : (cycleGraph 5).edist 1 4 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨0, h10, h04.symm⟩⟩
  have hlen : (p.length : ℕ∞) = (cycleGraph 5).edist 1 4 := by simp [p, hed]
  rcases (isPositionable_iff_walk.mp (h.2 (by decide) (by decide))) p hlen 0
      (by simp [p]) (Set.mem_singleton 0) with h01 | h04'
  · exact absurd h01 (by decide)
  · exact absurd h04' (by decide)

/-- The complete graph `completeGraph (Fin 4)` has total general position number `4`. -/
theorem totalGeneralPositionNumber_completeGraph_fin_four :
    (completeGraph (Fin 4)).totalGeneralPositionNumber = 4 := by
  rw [totalGeneralPositionNumber_eq_simplicialNumber, simplicialNumber_def]
  have hset : (completeGraph (Fin 4)).simplicialVerts = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ isSimplicial_top v
  rw [hset, Set.ncard_univ, Nat.card_fin]

/-- The `4`-vertex path graph `pathGraph 4` has general position number `2`. -/
theorem generalPositionNumber_pathGraph_four :
    (pathGraph 4).generalPositionNumber = 2 := by
  have hconn : (pathGraph 4).Connected := (isTree_pathGraph_add_one 3).connected
  have hle : (pathGraph 4).generalPositionNumber ≤ 2 := by
    simpa [mutualVisibilityNumber_pathGraph_four] using
      (pathGraph 4).generalPositionNumber_le_mutualVisibilityNumber hconn.preconnected
  have hge : 2 ≤ (pathGraph 4).generalPositionNumber := by
    simpa [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)] using
      ((pathGraph 4).isGeneralPositionSet_pair 0 3).ncard_le_generalPositionNumber
  omega

/-- The `5`-cycle `cycleGraph 5` has total general position number `0` (witnessing strict
separation `gp_t(C_5) = 0 < 2 ≤ gp(C_5)` outside block graphs). -/
theorem totalGeneralPositionNumber_cycleGraph_five :
    (cycleGraph 5).totalGeneralPositionNumber = 0 := by
  rw [totalGeneralPositionNumber_eq_zero_iff_simplicialVerts_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_simplicialVerts_iff, isSimplicial_iff] at hv
  have hadj := hv (x := v - 1) (by simp [cycleGraph_neighborSet])
    (y := v + 1) (by simp [cycleGraph_neighborSet]) (by fin_cases v <;> decide)
  fin_cases v <;> exact absurd hadj (by decide)

end ConcreteWitnesses

end SimpleGraph
