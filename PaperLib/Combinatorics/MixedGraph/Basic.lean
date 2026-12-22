module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Mixed Graphs, Loopless Digraph Duality, and Edge-Arc Decomposition

This module develops the foundational combinatorics of mixed graphs on arbitrary and finite vertex
types. A mixed graph `MixedGraph V` on a vertex type `V` consists of an undirected simple graph
`digon : SimpleGraph V` of unoriented edges (digons) together with an asymmetric binary relation
`arc : V → V → Prop` of oriented edges (arcs) that is disjoint from `digon.Adj`:

1. **Core structure, reversal, embeddings, underlying graph, and isomorphisms**:
   irreflexivity and mutual exclusivity of digons and opposing arcs (`MixedGraph.arc_irrefl`,
   `MixedGraph.ne_of_arc`, `MixedGraph.not_digon_of_arc`, `MixedGraph.disjoint_digon_arc_symm`);
   the empty mixed graph `⊥`; the arc-reversing involution `MixedGraph.reverse` and self-equivalence
   `MixedGraph.reverseEquiv`, fixed-point characterization `MixedGraph.reverse_eq_self_iff`;
   canonical embeddings `MixedGraph.ofSimpleGraph` and `MixedGraph.ofOrientedDigraph` with
   injectivity and trivial intersection `MixedGraph.ofSimpleGraph_eq_ofOrientedDigraph_iff`; the
   underlying simple graph `MixedGraph.underlyingGraph` with decidability propagation; induced
   mixed subgraphs `MixedGraph.induce`; and mixed-graph isomorphisms `MixedGraph.Iso` with
   functorial projections `MixedGraph.Iso.reverse` and `MixedGraph.Iso.toUnderlyingGraphIso`.
2. **Duality with loopless digraphs**:
   the associated digraph `MixedGraph.toDigraph` sending digons to symmetric arc pairs and arcs to
   one-way directed edges, its looplessness `MixedGraph.isLoopless_toDigraph`, recovery of
   `digon` and `underlyingGraph` via `Digraph.toSimpleGraphStrict` and
   `Digraph.toSimpleGraphInclusive`, inverse construction `MixedGraph.ofLooplessDigraph`, and the
   canonical equivalence `MixedGraph.equivLooplessDigraph` between `MixedGraph V` and
   `{D : Digraph V // D.IsLoopless}`.
3. **Edge-arc decomposition, finite counts, degrees, and degree-sum identities**:
   the canonical bijection `MixedGraph.edgeSumEquiv` partitioning the edges of `X.underlyingGraph`
   into unoriented digons and oriented arcs on arbitrary vertex types; finite edge sets and counts
   `MixedGraph.digonFinset`, `MixedGraph.arcFinset`, `MixedGraph.digonCount`,
   `MixedGraph.arcCount`, and `MixedGraph.edgeCount` satisfying
   `MixedGraph.digonCount_add_arcCount_eq_edgeCount` and `MixedGraph.arcCount_toDigraph`; digon,
   out-arc, and in-arc degrees `MixedGraph.digonDegree`, `MixedGraph.outArcDegree`, and
   `MixedGraph.inArcDegree` partitioning `MixedGraph.degree`
   (`MixedGraph.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree`) with handshaking identities
   `MixedGraph.sum_digonDegree_eq_two_mul_digonCount`, `MixedGraph.sum_outArcDegree_eq_arcCount`,
   `MixedGraph.sum_inArcDegree_eq_arcCount`, and `MixedGraph.sum_degree_eq_two_mul_edgeCount`; edge
   degree sums `MixedGraph.edgeDegreeSum` satisfying
   `MixedGraph.sum_edgeDegreeSum_eq_sum_degree_sq`; and concrete non-isomorphic benchmark witnesses
   `MixedGraph.directedTriangle` and `MixedGraph.mixedTriangle` on `Fin 3`.

## Main declarations

- `MixedGraph`, `MixedGraph.reverse`, `MixedGraph.reverse_eq_self_iff`, `MixedGraph.reverseEquiv`,
  `MixedGraph.ofSimpleGraph`, `MixedGraph.ofOrientedDigraph`,
  `MixedGraph.ofOrientedDigraph_injective`, `MixedGraph.ofSimpleGraph_eq_ofOrientedDigraph_iff`,
  `MixedGraph.underlyingGraph`, `MixedGraph.induce`, `MixedGraph.Iso`, `MixedGraph.Iso.reverse`,
  `MixedGraph.Iso.toUnderlyingGraphIso`
- `MixedGraph.toDigraph`, `MixedGraph.isLoopless_toDigraph`,
  `MixedGraph.toSimpleGraphStrict_toDigraph`, `MixedGraph.toSimpleGraphInclusive_toDigraph`,
  `MixedGraph.ofLooplessDigraph`, `MixedGraph.equivLooplessDigraph`
- `MixedGraph.edgeSumEquiv`, `MixedGraph.digonFinset`, `MixedGraph.arcFinset`,
  `MixedGraph.digonCount`, `MixedGraph.arcCount`, `MixedGraph.edgeCount`,
  `MixedGraph.digonCount_add_arcCount_eq_edgeCount`, `MixedGraph.arcCount_toDigraph`
- `MixedGraph.degree`, `MixedGraph.digonDegree`, `MixedGraph.outArcDegree`,
  `MixedGraph.inArcDegree`, `MixedGraph.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree`,
  `MixedGraph.sum_digonDegree_eq_two_mul_digonCount`, `MixedGraph.sum_outArcDegree_eq_arcCount`,
  `MixedGraph.sum_inArcDegree_eq_arcCount`, `MixedGraph.sum_degree_eq_two_mul_edgeCount`,
  `MixedGraph.edgeDegreeSum`, `MixedGraph.sum_edgeDegreeSum_eq_sum_degree_sq`
- `MixedGraph.directedTriangle`, `MixedGraph.mixedTriangle`

## References

* Omar Alomari, Mohammad Abudayah, Manal Ghanem, *The $\gamma$-Signless Laplacian Adjacency
  Matrix of Mixed Graphs*, arXiv:2205.12359 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

/-- A mixed graph on a vertex type `V`, consisting of a simple graph `digon` of unoriented edges
(digons) together with an asymmetric relation `arc` of oriented edges (arcs) that is disjoint from
`digon.Adj`. -/
@[ext]
structure MixedGraph (V : Type*) where
  /-- The simple graph of unoriented edges (digons) of the mixed graph. -/
  digon : SimpleGraph V
  /-- The binary relation of oriented edges (arcs) of the mixed graph. -/
  arc : V → V → Prop
  /-- Asymmetry of the arc relation: an oriented arc excludes the reverse arc. -/
  arc_asymm : ∀ ⦃u v : V⦄, arc u v → ¬ arc v u
  /-- Disjointness between digons and arcs: adjacent vertices in `digon` carry no arc. -/
  disjoint_digon_arc : ∀ ⦃u v : V⦄, digon.Adj u v → ¬ arc u v

namespace MixedGraph

section Basic
variable {V : Type*}

/-- The oriented arc relation of a mixed graph is irreflexive. -/
@[simp] theorem arc_irrefl (X : MixedGraph V) (v : V) : ¬ X.arc v v := fun h ↦ X.arc_asymm h h

/-- Endpoints of an oriented arc in a mixed graph are distinct. -/
theorem ne_of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) : u ≠ v :=
  fun heq ↦ X.arc_irrefl u (heq ▸ h)

/-- An oriented arc `(u, v)` in `X` excludes an unoriented digon between `u` and `v`. -/
theorem not_digon_of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) : ¬ X.digon.Adj u v :=
  fun hd ↦ X.disjoint_digon_arc hd h

/-- An oriented arc `(v, u)` in `X` excludes an unoriented digon between `u` and `v`. -/
theorem not_digon_of_arc_symm {X : MixedGraph V} {u v : V} (h : X.arc v u) : ¬ X.digon.Adj u v :=
  fun hd ↦ X.disjoint_digon_arc hd.symm h

/-- An unoriented digon between `u` and `v` in `X` excludes the reverse arc `(v, u)`. -/
theorem disjoint_digon_arc_symm {X : MixedGraph V} {u v : V} (h : X.digon.Adj u v) :
    ¬ X.arc v u := X.disjoint_digon_arc h.symm

/-- The empty mixed graph `⊥` on `V`, having neither digons nor oriented arcs. -/
instance instBot : Bot (MixedGraph V) where
  bot := ⟨⊥, fun _ _ ↦ False, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

/-- `MixedGraph V` is inhabited by the empty mixed graph `⊥`. -/
instance instInhabited : Inhabited (MixedGraph V) := ⟨⊥⟩

/-- The empty mixed graph `⊥` has empty digon graph `⊥`. -/
@[simp, grind =] theorem bot_digon : (⊥ : MixedGraph V).digon = ⊥ := rfl

/-- The empty mixed graph `⊥` has no oriented arcs. -/
@[simp, grind =] theorem bot_arc (u v : V) : (⊥ : MixedGraph V).arc u v ↔ False := .rfl

/-- Decidability of digon adjacency in `(⊥ : MixedGraph V)`. -/
instance instDecidableRelBotDigonAdj : DecidableRel (⊥ : MixedGraph V).digon.Adj :=
  fun _ _ ↦ isFalse id

/-- Decidability of the arc relation in `(⊥ : MixedGraph V)`. -/
instance instDecidableRelBotArc : DecidableRel (⊥ : MixedGraph V).arc := fun _ _ ↦ isFalse id

/-- The converse (arc-reversed) mixed graph of `X`, retaining `X.digon` while reversing the
direction of every oriented arc. -/
def reverse (X : MixedGraph V) : MixedGraph V :=
  ⟨X.digon, fun u v ↦ X.arc v u, fun _ _ h ↦ X.arc_asymm h,
    fun _ _ hd ha ↦ X.disjoint_digon_arc hd.symm ha⟩

/-- Definitional unfolding of `MixedGraph.reverse`. -/
lemma reverse_def (X : MixedGraph V) : X.reverse =
    ⟨X.digon, fun u v ↦ X.arc v u, fun _ _ h ↦ X.arc_asymm h,
      fun _ _ hd ha ↦ X.disjoint_digon_arc hd.symm ha⟩ := rfl

/-- Arc reversal preserves the digon graph of `X`. -/
@[simp, grind =] theorem reverse_digon (X : MixedGraph V) : X.reverse.digon = X.digon := rfl

/-- Oriented arcs in `X.reverse` are the reversed arcs of `X`. -/
@[simp, grind =] theorem reverse_arc (X : MixedGraph V) (u v : V) :
    X.reverse.arc u v ↔ X.arc v u := .rfl

/-- Reversing all arcs twice recovers the original mixed graph `X`. -/
@[simp, grind =] theorem reverse_reverse (X : MixedGraph V) : X.reverse.reverse = X := rfl

/-- Reversing the empty mixed graph `⊥` yields `⊥`. -/
@[simp, grind =] theorem reverse_bot : (⊥ : MixedGraph V).reverse = ⊥ := rfl

/-- Arc reversal on `MixedGraph V` is an involution. -/
theorem reverse_involutive : Involutive (reverse (V := V)) := reverse_reverse

/-- Arc reversal on `MixedGraph V` is injective. -/
theorem reverse_injective : Injective (reverse (V := V)) := reverse_involutive.injective

/-- Two mixed graphs have equal arc reversals if and only if they are equal. -/
@[simp] theorem reverse_inj {X Y : MixedGraph V} : X.reverse = Y.reverse ↔ X = Y :=
  reverse_injective.eq_iff

/-- A mixed graph is fixed by arc reversal if and only if it has no oriented arcs. -/
theorem reverse_eq_self_iff (X : MixedGraph V) : X.reverse = X ↔ ∀ u v, ¬ X.arc u v := by
  refine ⟨fun h u v ha ↦ X.arc_asymm ha (by rwa [← reverse_arc, h]), fun h ↦ ?_⟩
  ext u v; exacts [.rfl, ⟨fun hvu ↦ (h v u hvu).elim, fun huv ↦ (h u v huv).elim⟩]

/-- Arc reversal as an involutive self-equivalence of `MixedGraph V`. -/
def reverseEquiv : MixedGraph V ≃ MixedGraph V :=
  ⟨reverse, reverse, reverse_reverse, reverse_reverse⟩

/-- Applying `MixedGraph.reverseEquiv` computes `MixedGraph.reverse`. -/
@[simp, grind =] theorem reverseEquiv_apply (X : MixedGraph V) : reverseEquiv X = X.reverse := rfl

/-- Applying `MixedGraph.reverseEquiv.symm` computes `MixedGraph.reverse`. -/
@[simp, grind =] theorem reverseEquiv_symm_apply (X : MixedGraph V) :
    reverseEquiv.symm X = X.reverse := rfl

/-- `MixedGraph.reverseEquiv` is self-inverse. -/
@[simp] theorem reverseEquiv_symm : (reverseEquiv (V := V)).symm = reverseEquiv := rfl

/-- Decidability of digon adjacency in `X.reverse` from decidability on `X.digon`. -/
instance instDecidableRelReverseDigonAdj (X : MixedGraph V) [DecidableRel X.digon.Adj] :
    DecidableRel X.reverse.digon.Adj := ‹DecidableRel X.digon.Adj›

/-- Decidability of the arc relation in `X.reverse` from decidability on `X.arc`. -/
instance instDecidableRelReverseArc (X : MixedGraph V) [DecidableRel X.arc] :
    DecidableRel X.reverse.arc := fun u v ↦ ‹DecidableRel X.arc› v u

/-- Embed a simple graph `G` as a purely unoriented mixed graph with digon graph `G` and no
oriented arcs. -/
def ofSimpleGraph (G : SimpleGraph V) : MixedGraph V :=
  ⟨G, fun _ _ ↦ False, fun _ _ h ↦ h.elim, fun _ _ _ h ↦ h⟩

/-- Definitional unfolding of `MixedGraph.ofSimpleGraph`. -/
lemma ofSimpleGraph_def (G : SimpleGraph V) :
    ofSimpleGraph G = ⟨G, fun _ _ ↦ False, fun _ _ h ↦ h.elim, fun _ _ _ h ↦ h⟩ := rfl

/-- The digon graph of `ofSimpleGraph G` is `G`. -/
@[simp, grind =] theorem ofSimpleGraph_digon (G : SimpleGraph V) : (ofSimpleGraph G).digon = G :=
  rfl

/-- `ofSimpleGraph G` has no oriented arcs. -/
@[simp, grind =] theorem ofSimpleGraph_arc (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).arc u v ↔ False := .rfl

/-- Embedding the empty simple graph `⊥` yields the empty mixed graph `⊥`. -/
@[simp, grind =] theorem ofSimpleGraph_bot : ofSimpleGraph (⊥ : SimpleGraph V) = ⊥ := rfl

/-- Embedding simple graphs as digon-only mixed graphs is injective. -/
theorem ofSimpleGraph_injective : Injective (ofSimpleGraph (V := V)) :=
  fun _ _ h ↦ congrArg MixedGraph.digon h

/-- Two simple graphs induce equal mixed graphs if and only if they are equal. -/
@[simp] theorem ofSimpleGraph_inj {G₁ G₂ : SimpleGraph V} :
    ofSimpleGraph G₁ = ofSimpleGraph G₂ ↔ G₁ = G₂ := ofSimpleGraph_injective.eq_iff

/-- Purely unoriented mixed graphs `ofSimpleGraph G` are fixed by arc reversal. -/
@[simp, grind =] theorem reverse_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).reverse = ofSimpleGraph G := rfl

/-- Decidability of digon adjacency in `ofSimpleGraph G` from `G.Adj`. -/
instance instDecidableRelOfSimpleGraphDigonAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (ofSimpleGraph G).digon.Adj := ‹DecidableRel G.Adj›

/-- Decidability of the empty arc relation on `ofSimpleGraph G`. -/
instance instDecidableRelOfSimpleGraphArc (G : SimpleGraph V) :
    DecidableRel (ofSimpleGraph G).arc := fun _ _ ↦ isFalse id

/-- Embed an oriented (asymmetric) digraph `D` as a purely oriented mixed graph with no digons and
arc relation `D.Adj`. -/
def ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) : MixedGraph V :=
  ⟨⊥, D.Adj, fun _ _ huv ↦ hD.not_adj_symm huv, fun _ _ h ↦ h.elim⟩

/-- Definitional unfolding of `MixedGraph.ofOrientedDigraph`. -/
lemma ofOrientedDigraph_def (D : Digraph V) (hD : D.IsOriented) :
    ofOrientedDigraph D hD = ⟨⊥, D.Adj, fun _ _ huv ↦ hD.not_adj_symm huv, fun _ _ h ↦ h.elim⟩ :=
  rfl

/-- The digon graph of `ofOrientedDigraph D hD` is `⊥`. -/
@[simp] theorem ofOrientedDigraph_digon (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).digon = ⊥ := rfl

/-- The oriented arcs of `ofOrientedDigraph D hD` coincide with `D.Adj`. -/
@[simp] theorem ofOrientedDigraph_arc (D : Digraph V) (hD : D.IsOriented) (u v : V) :
    (ofOrientedDigraph D hD).arc u v ↔ D.Adj u v := .rfl

/-- Decidability of digon adjacency in `ofOrientedDigraph D hD`. -/
instance instDecidableRelOfOrientedDigraphDigonAdj (D : Digraph V) (hD : D.IsOriented) :
    DecidableRel (ofOrientedDigraph D hD).digon.Adj := fun _ _ ↦ isFalse id

/-- Decidability of the arc relation in `ofOrientedDigraph D hD` from `D.Adj`. -/
instance instDecidableRelOfOrientedDigraphArc (D : Digraph V) (hD : D.IsOriented)
    [DecidableRel D.Adj] : DecidableRel (ofOrientedDigraph D hD).arc := ‹DecidableRel D.Adj›

/-- Embedding the empty oriented digraph `⊥` yields the empty mixed graph `⊥`. -/
@[simp, grind =] theorem ofOrientedDigraph_bot :
    ofOrientedDigraph (⊥ : Digraph V) Digraph.isOriented_bot = ⊥ := rfl

/-- Embedding oriented digraphs as digon-free mixed graphs is injective. -/
theorem ofOrientedDigraph_injective {D₁ D₂ : Digraph V} {h₁ : D₁.IsOriented} {h₂ : D₂.IsOriented}
    (h : ofOrientedDigraph D₁ h₁ = ofOrientedDigraph D₂ h₂) : D₁ = D₂ :=
  Digraph.ext (congrArg MixedGraph.arc h)

/-- Two oriented digraphs induce equal mixed graphs if and only if they are equal. -/
@[simp] theorem ofOrientedDigraph_inj {D₁ D₂ : Digraph V} {h₁ : D₁.IsOriented}
    {h₂ : D₂.IsOriented} :
    ofOrientedDigraph D₁ h₁ = ofOrientedDigraph D₂ h₂ ↔ D₁ = D₂ :=
  ⟨ofOrientedDigraph_injective, fun h ↦ by subst h; rfl⟩

/-- An embedded simple graph and an embedded oriented digraph coincide if and only if both are
`⊥`. -/
theorem ofSimpleGraph_eq_ofOrientedDigraph_iff {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOriented) : ofSimpleGraph G = ofOrientedDigraph D hD ↔ G = ⊥ ∧ D = ⊥ := by
  refine ⟨fun h ↦ ⟨congrArg MixedGraph.digon h, ?_⟩, fun ⟨hG, hD'⟩ ↦ by subst hG hD'; rfl⟩
  ext u v; simpa using congrFun₂ (congrArg MixedGraph.arc h).symm u v

/-- The underlying undirected simple graph of a mixed graph `X`, where `u` and `v` are adjacent
whenever they are joined by a digon or by an arc in either direction. -/
def underlyingGraph (X : MixedGraph V) : SimpleGraph V :=
  ⟨fun u v ↦ X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u,
    ⟨fun _ _ h ↦ h.elim (fun hd ↦ .inl hd.symm) (fun ha ↦ .inr ha.symm)⟩,
    ⟨fun v h ↦ h.elim (X.digon.loopless.irrefl v)
      (fun ha ↦ ha.elim (X.arc_irrefl v) (X.arc_irrefl v))⟩⟩

/-- Definitional unfolding of `MixedGraph.underlyingGraph`. -/
lemma underlyingGraph_def (X : MixedGraph V) : X.underlyingGraph =
    ⟨fun u v ↦ X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u,
      ⟨fun _ _ h ↦ h.elim (fun hd ↦ .inl hd.symm) (fun ha ↦ .inr ha.symm)⟩,
      ⟨fun v h ↦ h.elim (X.digon.loopless.irrefl v)
        (fun ha ↦ ha.elim (X.arc_irrefl v) (X.arc_irrefl v))⟩⟩ := rfl

/-- Adjacency characterization in `X.underlyingGraph`. -/
@[simp, grind =] theorem underlyingGraph_adj (X : MixedGraph V) (u v : V) :
    X.underlyingGraph.Adj u v ↔ X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u := .rfl

/-- The underlying simple graph of `⊥` is `⊥`. -/
@[simp, grind =] theorem underlyingGraph_bot : (⊥ : MixedGraph V).underlyingGraph = ⊥ := by
  ext; simp

/-- The underlying simple graph of `ofSimpleGraph G` is `G`. -/
@[simp, grind =] theorem underlyingGraph_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).underlyingGraph = G := by ext; simp

/-- Arc reversal preserves the underlying simple graph of a mixed graph. -/
@[simp, grind =] theorem underlyingGraph_reverse (X : MixedGraph V) :
    X.reverse.underlyingGraph = X.underlyingGraph := by ext; simp [or_comm]

/-- The underlying simple graph of `ofOrientedDigraph D hD` is `D.toSimpleGraphInclusive`. -/
@[simp] theorem underlyingGraph_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).underlyingGraph = D.toSimpleGraphInclusive := by
  ext u v
  simp only [underlyingGraph_adj, ofOrientedDigraph_digon, SimpleGraph.bot_adj,
    ofOrientedDigraph_arc, false_or, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ ⟨h.elim hD.isLoopless.ne_of_adj fun hvu ↦ (hD.isLoopless.ne_of_adj hvu).symm, h⟩,
    fun h ↦ h.2⟩

/-- Every digon of `X` is an edge of `X.underlyingGraph`. -/
theorem digon_le_underlyingGraph (X : MixedGraph V) : X.digon ≤ X.underlyingGraph :=
  fun _ _ h ↦ .inl h

/-- Digon adjacency implies adjacency in `X.underlyingGraph`. -/
theorem adj_underlyingGraph_of_digon {X : MixedGraph V} {u v : V} (h : X.digon.Adj u v) :
    X.underlyingGraph.Adj u v := .inl h

/-- A forward arc `(u, v)` implies adjacency between `u` and `v` in `X.underlyingGraph`. -/
theorem adj_underlyingGraph_of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) :
    X.underlyingGraph.Adj u v := .inr (.inl h)

/-- A reverse arc `(v, u)` implies adjacency between `u` and `v` in `X.underlyingGraph`. -/
theorem adj_underlyingGraph_of_arc_symm {X : MixedGraph V} {u v : V} (h : X.arc v u) :
    X.underlyingGraph.Adj u v := .inr (.inr h)

/-- Decidability of adjacency in `X.underlyingGraph` from decidability of `X.digon.Adj` and
`X.arc`. -/
instance instDecidableRelUnderlyingGraphAdj (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] : DecidableRel X.underlyingGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u))

/-- The mixed subgraph of `X` induced on a vertex subset `s : Set V`. -/
def induce (X : MixedGraph V) (s : Set V) : MixedGraph s :=
  ⟨X.digon.induce s, fun u v ↦ X.arc u.val v.val, fun _ _ h ↦ X.arc_asymm h,
    fun _ _ hd ha ↦ X.disjoint_digon_arc hd ha⟩

/-- Definitional unfolding of `MixedGraph.induce`. -/
lemma induce_def (X : MixedGraph V) (s : Set V) : X.induce s =
    ⟨X.digon.induce s, fun u v ↦ X.arc u.val v.val, fun _ _ h ↦ X.arc_asymm h,
      fun _ _ hd ha ↦ X.disjoint_digon_arc hd ha⟩ := rfl

/-- The digon graph of `X.induce s` is `X.digon.induce s`. -/
@[simp, grind =] theorem induce_digon (X : MixedGraph V) (s : Set V) :
    (X.induce s).digon = X.digon.induce s := rfl

/-- Oriented arcs in `X.induce s` are the restrictions of arcs of `X` to `s`. -/
@[simp, grind =] theorem induce_arc (X : MixedGraph V) (s : Set V) (u v : s) :
    (X.induce s).arc u v ↔ X.arc u.val v.val := .rfl

/-- Inducing a mixed subgraph commutes with taking the underlying simple graph. -/
@[simp] theorem underlyingGraph_induce (X : MixedGraph V) (s : Set V) :
    (X.induce s).underlyingGraph = X.underlyingGraph.induce s := by ext; simp

/-- Inducing a mixed subgraph commutes with arc reversal. -/
@[simp] theorem reverse_induce (X : MixedGraph V) (s : Set V) :
    (X.induce s).reverse = X.reverse.induce s := rfl

/-- Decidability of the arc relation on `X.induce s` from decidability of `X.arc`. -/
instance instDecidableRelInduceArc (X : MixedGraph V) (s : Set V) [DecidableRel X.arc] :
    DecidableRel (X.induce s).arc := fun u v ↦ ‹DecidableRel X.arc› u.val v.val

/-- The underlying neighborhood of `v` decomposes into digon, outgoing-arc, and incoming-arc
neighbors. -/
theorem neighborSet_underlyingGraph (X : MixedGraph V) (v : V) :
    X.underlyingGraph.neighborSet v =
      X.digon.neighborSet v ∪ {u | X.arc v u} ∪ {u | X.arc u v} := by
  ext u; simp [SimpleGraph.mem_neighborSet, or_assoc]

end Basic

section Iso
variable {V W U : Type*}

/-- An isomorphism between mixed graphs `X` and `Y` is a bijection `V ≃ W` preserving and
reflecting both unoriented digons and oriented arcs. -/
@[ext]
structure Iso (X : MixedGraph V) (Y : MixedGraph W) extends V ≃ W where
  /-- Preservation and reflection of digon adjacency. -/
  map_digon_iff' : ∀ {u v : V}, Y.digon.Adj (toEquiv u) (toEquiv v) ↔ X.digon.Adj u v
  /-- Preservation and reflection of oriented arcs. -/
  map_arc_iff' : ∀ {u v : V}, Y.arc (toEquiv u) (toEquiv v) ↔ X.arc u v

/-- Mixed-graph isomorphisms coerce to vertex maps `V → W`. -/
instance instFunLikeIso (X : MixedGraph V) (Y : MixedGraph W) : FunLike (X.Iso Y) V W where
  coe φ := φ.toEquiv
  coe_injective := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ h; obtain rfl : e₁ = e₂ := DFunLike.coe_injective h; rfl

/-- Mixed-graph isomorphisms form an `EquivLike` family of vertex bijections `V ≃ W`. -/
instance instEquivLikeIso (X : MixedGraph V) (Y : MixedGraph W) : EquivLike (X.Iso Y) V W :=
  ⟨fun φ ↦ φ.toEquiv, fun φ ↦ φ.toEquiv.symm, fun φ ↦ φ.toEquiv.left_inv,
    fun φ ↦ φ.toEquiv.right_inv, fun _ _ h _ ↦ DFunLike.coe_injective h⟩

namespace Iso
variable {X : MixedGraph V} {Y : MixedGraph W} {Z : MixedGraph U}

/-- Coercion of `φ.toEquiv` agrees with function coercion of `φ : X.Iso Y`. -/
@[simp] theorem coe_toEquiv (φ : X.Iso Y) : (φ.toEquiv : V → W) = φ := rfl

/-- A mixed-graph isomorphism preserves and reflects digon adjacency. -/
@[simp, grind =] theorem map_digon_iff (φ : X.Iso Y) {u v : V} :
    Y.digon.Adj (φ u) (φ v) ↔ X.digon.Adj u v := φ.map_digon_iff'

/-- A mixed-graph isomorphism preserves and reflects oriented arcs. -/
@[simp, grind =] theorem map_arc_iff (φ : X.Iso Y) {u v : V} :
    Y.arc (φ u) (φ v) ↔ X.arc u v := φ.map_arc_iff'

/-- The identity isomorphism of a mixed graph `X`. -/
def refl (X : MixedGraph V) : X.Iso X := ⟨Equiv.refl V, .rfl, .rfl⟩

/-- Underlying equivalence of `Iso.refl X`. -/
@[simp] theorem refl_toEquiv (X : MixedGraph V) : (Iso.refl X).toEquiv = Equiv.refl V := rfl

/-- Evaluation of `Iso.refl X` on a vertex `v`. -/
@[simp] theorem refl_apply (X : MixedGraph V) (v : V) : Iso.refl X v = v := rfl

/-- The inverse isomorphism of `φ : X.Iso Y`. -/
def symm (φ : X.Iso Y) : Y.Iso X where
  toEquiv := φ.toEquiv.symm
  map_digon_iff' {u v} := by
    rw [← φ.map_digon_iff, ← coe_toEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_arc_iff' {u v} := by
    rw [← φ.map_arc_iff, ← coe_toEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Underlying equivalence of `φ.symm`. -/
@[simp] theorem symm_toEquiv (φ : X.Iso Y) : φ.symm.toEquiv = φ.toEquiv.symm := rfl

/-- Applying `φ.symm` after `φ` is the identity on `V`. -/
@[simp] theorem symm_apply_apply (φ : X.Iso Y) (v : V) : φ.symm (φ v) = v :=
  φ.toEquiv.symm_apply_apply v

/-- Applying `φ` after `φ.symm` is the identity on `W`. -/
@[simp] theorem apply_symm_apply (φ : X.Iso Y) (w : W) : φ (φ.symm w) = w :=
  φ.toEquiv.apply_symm_apply w

/-- Inverting a mixed-graph isomorphism twice recovers `φ`. -/
@[simp] theorem symm_symm (φ : X.Iso Y) : φ.symm.symm = φ := rfl

/-- Composition of mixed-graph isomorphisms `φ : X.Iso Y` and `ψ : Y.Iso Z`. -/
def trans (φ : X.Iso Y) (ψ : Y.Iso Z) : X.Iso Z where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_digon_iff' := (ψ.map_digon_iff).trans φ.map_digon_iff
  map_arc_iff' := (ψ.map_arc_iff).trans φ.map_arc_iff

/-- Underlying equivalence of `φ.trans ψ`. -/
@[simp] theorem trans_toEquiv (φ : X.Iso Y) (ψ : Y.Iso Z) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := rfl

/-- Evaluation of `φ.trans ψ` on a vertex `v`. -/
@[simp] theorem trans_apply (φ : X.Iso Y) (ψ : Y.Iso Z) (v : V) : (φ.trans ψ) v = ψ (φ v) := rfl

/-- A mixed-graph isomorphism induces an isomorphism of digon simple graphs. -/
def toDigonIso (φ : X.Iso Y) : X.digon ≃g Y.digon where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_digon_iff

/-- Evaluation of `φ.toDigonIso` on a vertex `v`. -/
@[simp] theorem toDigonIso_apply (φ : X.Iso Y) (v : V) : φ.toDigonIso v = φ v := rfl

/-- A mixed-graph isomorphism induces an isomorphism between the arc-reversed mixed graphs. -/
def reverse (e : X.Iso Y) : X.reverse.Iso Y.reverse where
  toEquiv := e.toEquiv
  map_digon_iff' := e.map_digon_iff
  map_arc_iff' := e.map_arc_iff

/-- Underlying equivalence of `e.reverse`. -/
@[simp] theorem reverse_toEquiv (e : X.Iso Y) : e.reverse.toEquiv = e.toEquiv := rfl

/-- Evaluation of `e.reverse` on a vertex `v`. -/
@[simp] theorem reverse_apply (e : X.Iso Y) (v : V) : e.reverse v = e v := rfl

/-- A mixed-graph isomorphism induces an isomorphism between the underlying simple graphs. -/
def toUnderlyingGraphIso (φ : X.Iso Y) : X.underlyingGraph ≃g Y.underlyingGraph where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [underlyingGraph_adj, coe_toEquiv, φ.map_digon_iff, φ.map_arc_iff]

/-- Evaluation of `φ.toUnderlyingGraphIso` on a vertex `v`. -/
@[simp] theorem toUnderlyingGraphIso_apply (φ : X.Iso Y) (v : V) :
    φ.toUnderlyingGraphIso v = φ v := rfl

end Iso
end Iso

section LooplessDigraphDuality
variable {V : Type*}

/-- The digraph associated to a mixed graph `X`, having a directed edge `(u, v)` whenever `u` and
`v` are joined by an unoriented digon in `X.digon` or by an oriented arc `(u, v)` in `X.arc`. -/
def toDigraph (X : MixedGraph V) : Digraph V where Adj u v := X.digon.Adj u v ∨ X.arc u v

/-- Definitional unfolding of `MixedGraph.toDigraph`. -/
lemma toDigraph_def (X : MixedGraph V) :
    X.toDigraph = { Adj := fun u v ↦ X.digon.Adj u v ∨ X.arc u v } := rfl

/-- Adjacency characterization in `X.toDigraph`. -/
@[simp, grind =] theorem toDigraph_adj (X : MixedGraph V) (u v : V) :
    X.toDigraph.Adj u v ↔ X.digon.Adj u v ∨ X.arc u v := .rfl

/-- Decidability of adjacency in `X.toDigraph` from `X.digon.Adj` and `X.arc`. -/
instance instDecidableRelToDigraphAdj (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] : DecidableRel X.toDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (X.digon.Adj u v ∨ X.arc u v))

/-- The digraph associated to the empty mixed graph `⊥` is `⊥`. -/
@[simp] theorem toDigraph_bot : (⊥ : MixedGraph V).toDigraph = ⊥ := by ext; simp

/-- On `ofSimpleGraph G`, `MixedGraph.toDigraph` agrees with `SimpleGraph.toDigraph`. -/
@[simp] theorem toDigraph_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).toDigraph = G.toDigraph := by ext; simp

/-- On `ofOrientedDigraph D hD`, `MixedGraph.toDigraph` recovers `D`. -/
@[simp] theorem toDigraph_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).toDigraph = D := by ext; simp

/-- Taking `toDigraph` commutes with arc reversal (`Digraph.reverse`). -/
@[simp] theorem toDigraph_reverse (X : MixedGraph V) :
    X.reverse.toDigraph = X.toDigraph.reverse := by
  ext u v
  simp only [toDigraph_adj, reverse_digon, reverse_arc, Digraph.reverse_adj]
  exact or_congr (X.digon.adj_comm u v) .rfl

/-- The digraph `X.toDigraph` associated to any mixed graph `X` is loopless. -/
theorem isLoopless_toDigraph (X : MixedGraph V) : X.toDigraph.IsLoopless :=
  Digraph.isLoopless_iff.mpr fun v h ↦ h.elim (X.digon.loopless.irrefl v) (X.arc_irrefl v)

/-- The strict underlying simple graph of `X.toDigraph` recovers the digon graph `X.digon`. -/
@[simp] theorem toSimpleGraphStrict_toDigraph (X : MixedGraph V) :
    X.toDigraph.toSimpleGraphStrict = X.digon := by
  ext u v
  simp only [Digraph.toSimpleGraphStrict, toDigraph_adj]
  refine ⟨fun ⟨_, huv, hvu⟩ ↦ ?_, fun hd ↦ ⟨hd.ne, .inl hd, .inl hd.symm⟩⟩
  rcases huv with hd | ha
  · exact hd
  · rcases hvu with hd' | ha'
    · exact (X.disjoint_digon_arc hd'.symm ha).elim
    · exact (X.arc_asymm ha ha').elim

/-- The inclusive underlying simple graph of `X.toDigraph` recovers `X.underlyingGraph`. -/
@[simp] theorem toSimpleGraphInclusive_toDigraph (X : MixedGraph V) :
    X.toDigraph.toSimpleGraphInclusive = X.underlyingGraph := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, toDigraph_adj,
    underlyingGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (hd | ha) | (hd | ha)
    · exact .inl hd
    · exact .inr (.inl ha)
    · exact .inl hd.symm
    · exact .inr (.inr ha)
  · rcases h with hd | ha | ha
    · exact ⟨hd.ne, .inl (.inl hd)⟩
    · exact ⟨X.ne_of_arc ha, .inl (.inr ha)⟩
    · exact ⟨(X.ne_of_arc ha).symm, .inr (.inr ha)⟩

/-- Construct a mixed graph from a loopless digraph `D` by taking symmetric arc pairs as digons
and one-way directed edges as oriented arcs. -/
def ofLooplessDigraph (D : Digraph V) (hD : D.IsLoopless) : MixedGraph V :=
  ⟨⟨fun u v ↦ D.Adj u v ∧ D.Adj v u, ⟨fun _ _ h ↦ h.symm⟩, ⟨fun v h ↦ hD.not_adj_self v h.1⟩⟩,
    fun u v ↦ D.Adj u v ∧ ¬ D.Adj v u, fun _ _ h₁ h₂ ↦ h₁.2 h₂.1, fun _ _ hd ha ↦ ha.2 hd.2⟩

/-- Definitional unfolding of `MixedGraph.ofLooplessDigraph`. -/
lemma ofLooplessDigraph_def (D : Digraph V) (hD : D.IsLoopless) :
    ofLooplessDigraph D hD =
      ⟨⟨fun u v ↦ D.Adj u v ∧ D.Adj v u, ⟨fun _ _ h ↦ h.symm⟩,
        ⟨fun v h ↦ hD.not_adj_self v h.1⟩⟩,
        fun u v ↦ D.Adj u v ∧ ¬ D.Adj v u, fun _ _ h₁ h₂ ↦ h₁.2 h₂.1,
        fun _ _ hd ha ↦ ha.2 hd.2⟩ := rfl

/-- The digon graph of `ofLooplessDigraph D hD` equals `D.toSimpleGraphStrict`. -/
@[simp, grind =] theorem ofLooplessDigraph_digon (D : Digraph V) (hD : D.IsLoopless) :
    (ofLooplessDigraph D hD).digon = D.toSimpleGraphStrict := by
  ext u v; exact ⟨fun h ↦ ⟨hD.ne_of_adj h.1, h⟩, fun h ↦ h.2⟩

/-- Oriented arcs of `ofLooplessDigraph D hD` are the one-way arcs `D.Adj u v ∧ ¬ D.Adj v u`. -/
@[simp, grind =] theorem ofLooplessDigraph_arc (D : Digraph V) (hD : D.IsLoopless) (u v : V) :
    (ofLooplessDigraph D hD).arc u v ↔ D.Adj u v ∧ ¬ D.Adj v u := .rfl

/-- Converting a loopless digraph `D` to a mixed graph and back recovers `D`. -/
@[simp] theorem toDigraph_ofLooplessDigraph (D : Digraph V) (hD : D.IsLoopless) :
    (ofLooplessDigraph D hD).toDigraph = D := by
  ext u v
  simp only [toDigraph_adj, ofLooplessDigraph_digon, Digraph.toSimpleGraphStrict,
    ofLooplessDigraph_arc]
  refine ⟨fun h ↦ h.elim (fun hd ↦ hd.2.1) (fun ha ↦ ha.1), fun huv ↦ ?_⟩
  by_cases hvu : D.Adj v u
  · exact .inl ⟨hD.ne_of_adj huv, huv, hvu⟩
  · exact .inr ⟨huv, hvu⟩

/-- Reconstructing a mixed graph from `X.toDigraph` recovers `X`. -/
@[simp] theorem ofLooplessDigraph_toDigraph (X : MixedGraph V) :
    ofLooplessDigraph X.toDigraph X.isLoopless_toDigraph = X := by
  ext u v
  · rw [ofLooplessDigraph_digon, toSimpleGraphStrict_toDigraph]
  · simp only [ofLooplessDigraph_arc, toDigraph_adj]
    refine ⟨fun ⟨huv, hnvu⟩ ↦ huv.resolve_left fun hd ↦ hnvu (.inl hd.symm), fun ha ↦ ⟨.inr ha, ?_⟩⟩
    rintro (hd | ha')
    · exact X.disjoint_digon_arc hd.symm ha
    · exact X.arc_asymm ha ha'

/-- Sending a mixed graph to its associated digraph is injective. -/
theorem toDigraph_injective : Injective (toDigraph (V := V)) := by
  intro X Y h
  rw [← ofLooplessDigraph_toDigraph X, ← ofLooplessDigraph_toDigraph Y]
  congr 1

/-- Two mixed graphs have equal associated digraphs if and only if they are equal. -/
@[simp] theorem toDigraph_inj {X Y : MixedGraph V} : X.toDigraph = Y.toDigraph ↔ X = Y :=
  toDigraph_injective.eq_iff

/-- Canonical bijection between mixed graphs on `V` and loopless digraphs on `V`. -/
def equivLooplessDigraph (V : Type*) : MixedGraph V ≃ {D : Digraph V // D.IsLoopless} where
  toFun X := ⟨X.toDigraph, X.isLoopless_toDigraph⟩
  invFun D := ofLooplessDigraph D.val D.property
  left_inv := ofLooplessDigraph_toDigraph
  right_inv D := Subtype.ext (toDigraph_ofLooplessDigraph D.val D.property)

/-- Forward evaluation of `equivLooplessDigraph V` on a mixed graph `X`. -/
@[simp] theorem equivLooplessDigraph_apply (X : MixedGraph V) :
    equivLooplessDigraph V X = ⟨X.toDigraph, X.isLoopless_toDigraph⟩ := rfl

/-- Underlying digraph of `equivLooplessDigraph V X`. -/
theorem coe_equivLooplessDigraph_apply (X : MixedGraph V) :
    (equivLooplessDigraph V X : Digraph V) = X.toDigraph := rfl

/-- Inverse evaluation of `equivLooplessDigraph V` on a loopless digraph `D`. -/
@[simp] theorem equivLooplessDigraph_symm_apply (D : {D : Digraph V // D.IsLoopless}) :
    (equivLooplessDigraph V).symm D = ofLooplessDigraph D.val D.property := rfl

/-- The associated digraph `X.toDigraph` is symmetric if and only if `X` has no oriented arcs. -/
theorem isSymmetric_toDigraph_iff (X : MixedGraph V) :
    X.toDigraph.IsSymmetric ↔ ∀ u v, ¬ X.arc u v := by
  rw [Digraph.isSymmetric_iff_reverse_eq, ← toDigraph_reverse, toDigraph_inj, reverse_eq_self_iff]

/-- The associated digraph `X.toDigraph` is oriented (asymmetric) if and only if `X` has no
unoriented digons. -/
theorem isOriented_toDigraph_iff (X : MixedGraph V) : X.toDigraph.IsOriented ↔ X.digon = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h u v huv hvu ↦ ?_⟩
  · ext u v; exact ⟨fun hd ↦ h (.inl hd) (.inl hd.symm), False.elim⟩
  · rw [toDigraph_adj, h] at huv hvu; exact X.arc_asymm (huv.resolve_left id) (hvu.resolve_left id)

end LooplessDigraphDuality

section EdgeDecomposition
variable {V : Type*}

/-- Canonical bijection decomposing `X.underlyingGraph.edgeSet` as the disjoint sum of the digon
edge set `X.digon.edgeSet` and the oriented arc subtype `{p : V × V // X.arc p.1 p.2}`. -/
noncomputable def edgeSumEquiv (X : MixedGraph V) :
    X.digon.edgeSet ⊕ {p : V × V // X.arc p.1 p.2} ≃ X.underlyingGraph.edgeSet :=
  Equiv.ofBijective
    (fun
      | .inl e => ⟨e.val, SimpleGraph.edgeSet_mono X.digon_le_underlyingGraph e.property⟩
      | .inr p =>
        ⟨s(p.val.1, p.val.2),
          (X.underlyingGraph.mem_edgeSet).mpr (X.adj_underlyingGraph_of_arc p.property)⟩)
    (by
      refine ⟨?_, ?_⟩
      · rintro (⟨e₁, he₁⟩ | ⟨⟨u₁, v₁⟩, ha₁⟩) (⟨e₂, he₂⟩ | ⟨⟨u₂, v₂⟩, ha₂⟩) h
        · have heq : e₁ = e₂ := Subtype.ext_iff.mp h
          exact congrArg Sum.inl (Subtype.ext heq)
        · have heq : e₁ = s(u₂, v₂) := Subtype.ext_iff.mp h
          subst heq
          exact (X.disjoint_digon_arc ((X.digon.mem_edgeSet).mp he₁) ha₂).elim
        · have heq : s(u₁, v₁) = e₂ := Subtype.ext_iff.mp h
          subst heq
          exact (X.disjoint_digon_arc ((X.digon.mem_edgeSet).mp he₂) ha₁).elim
        · rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (X.arc_asymm ha₁ ha₂).elim
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases (X.underlyingGraph.mem_edgeSet).mp he with hd | ha | ha
          · exact ⟨.inl ⟨s(u, v), (X.digon.mem_edgeSet).mpr hd⟩, rfl⟩
          · exact ⟨.inr ⟨(u, v), ha⟩, rfl⟩
          · exact ⟨.inr ⟨(v, u), ha⟩, Subtype.ext Sym2.eq_swap⟩)

/-- On the left summand `Sum.inl e`, `X.edgeSumEquiv` sends a digon edge `e` to `e.1`. -/
@[simp] theorem coe_edgeSumEquiv_inl (X : MixedGraph V) (e : X.digon.edgeSet) :
    (X.edgeSumEquiv (Sum.inl e) : Sym2 V) = e.val := rfl

/-- On the right summand `Sum.inr p`, `X.edgeSumEquiv` sends an oriented arc `p` to
`s(p.1.1, p.1.2)`. -/
@[simp] theorem coe_edgeSumEquiv_inr (X : MixedGraph V) (p : {p : V × V // X.arc p.1 p.2}) :
    (X.edgeSumEquiv (Sum.inr p) : Sym2 V) = s(p.val.1, p.val.2) := rfl

end EdgeDecomposition

section FiniteCountsAndDegrees
variable {V W : Type*} [Fintype V]

private lemma card_edgeFinset_eq_ncard (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- The finite set of unoriented digons of a finite mixed graph `X`. -/
def digonFinset (X : MixedGraph V) [DecidableRel X.digon.Adj] : Finset (Sym2 V) :=
  X.digon.edgeFinset

/-- Definitional unfolding of `MixedGraph.digonFinset`. -/
lemma digonFinset_def (X : MixedGraph V) [DecidableRel X.digon.Adj] :
    X.digonFinset = X.digon.edgeFinset := rfl

/-- Membership in `X.digonFinset` coincides with membership in `X.digon.edgeSet`. -/
@[simp] theorem mem_digonFinset (X : MixedGraph V) [DecidableRel X.digon.Adj] (e : Sym2 V) :
    e ∈ X.digonFinset ↔ e ∈ X.digon.edgeSet := SimpleGraph.mem_edgeFinset

/-- The number of unoriented digons `|E(X)|` of a finite mixed graph `X`. -/
def digonCount (X : MixedGraph V) [DecidableRel X.digon.Adj] : ℕ := X.digonFinset.card

/-- Definitional unfolding of `MixedGraph.digonCount`. -/
lemma digonCount_def (X : MixedGraph V) [DecidableRel X.digon.Adj] :
    X.digonCount = X.digonFinset.card := rfl

/-- The empty mixed graph `⊥` has `0` digons. -/
@[simp] theorem digonCount_bot : (⊥ : MixedGraph V).digonCount = 0 := by
  simp [digonCount_def, digonFinset_def]

/-- Arc reversal preserves the digon count of a mixed graph. -/
@[simp] theorem digonCount_reverse (X : MixedGraph V) [DecidableRel X.digon.Adj] :
    X.reverse.digonCount = X.digonCount := rfl

/-- On `ofSimpleGraph G`, `digonCount` agrees with `#G.edgeFinset`. -/
@[simp] theorem digonCount_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).digonCount = #G.edgeFinset := rfl

/-- The finite set of oriented arcs `{(u, v) | X.arc u v}` of a finite mixed graph `X`. -/
def arcFinset (X : MixedGraph V) [DecidableRel X.arc] : Finset (V × V) :=
  Finset.univ.filter fun p ↦ X.arc p.1 p.2

/-- Definitional unfolding of `MixedGraph.arcFinset`. -/
lemma arcFinset_def (X : MixedGraph V) [DecidableRel X.arc] :
    X.arcFinset = Finset.univ.filter fun p ↦ X.arc p.1 p.2 := rfl

/-- Membership characterization for `X.arcFinset`. -/
@[simp] theorem mem_arcFinset (X : MixedGraph V) [DecidableRel X.arc] (p : V × V) :
    p ∈ X.arcFinset ↔ X.arc p.1 p.2 := by simp [arcFinset_def]

/-- The number of oriented arcs `|E⃗(X)|` of a finite mixed graph `X`. -/
def arcCount (X : MixedGraph V) [DecidableRel X.arc] : ℕ := X.arcFinset.card

/-- Definitional unfolding of `MixedGraph.arcCount`. -/
lemma arcCount_def (X : MixedGraph V) [DecidableRel X.arc] :
    X.arcCount = X.arcFinset.card := rfl

/-- The empty mixed graph `⊥` has `0` oriented arcs. -/
@[simp] theorem arcCount_bot : (⊥ : MixedGraph V).arcCount = 0 := by
  simp [arcCount_def, arcFinset_def]

/-- `ofSimpleGraph G` has `0` oriented arcs. -/
@[simp] theorem arcCount_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).arcCount = 0 := by
  simp [arcCount_def, arcFinset_def]

/-- Arc reversal preserves the number of oriented arcs. -/
@[simp] theorem arcCount_reverse (X : MixedGraph V) [DecidableRel X.arc] :
    X.reverse.arcCount = X.arcCount := by
  rw [arcCount_def, arcCount_def]
  exact Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, by simpa using hp, by simp⟩)

/-- The total number of underlying edges `|E(Γ(X))|` of a finite mixed graph `X`. -/
def edgeCount (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] : ℕ :=
  X.underlyingGraph.edgeFinset.card

/-- Definitional unfolding of `MixedGraph.edgeCount`. -/
lemma edgeCount_def (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.edgeCount = X.underlyingGraph.edgeFinset.card := rfl

/-- The empty mixed graph `⊥` has `0` underlying edges. -/
@[simp] theorem edgeCount_bot : (⊥ : MixedGraph V).edgeCount = 0 := by
  rw [edgeCount_def, card_edgeFinset_eq_ncard, underlyingGraph_bot]; simp

/-- On `ofSimpleGraph G`, `edgeCount` agrees with `#G.edgeFinset`. -/
@[simp] theorem edgeCount_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).edgeCount = #G.edgeFinset := by
  rw [edgeCount_def, card_edgeFinset_eq_ncard, underlyingGraph_ofSimpleGraph,
    ← card_edgeFinset_eq_ncard]

/-- Arc reversal preserves the total number of underlying edges. -/
@[simp] theorem edgeCount_reverse (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] : X.reverse.edgeCount = X.edgeCount := by
  rw [edgeCount_def, edgeCount_def, card_edgeFinset_eq_ncard, card_edgeFinset_eq_ncard,
    underlyingGraph_reverse]

/-- **Edge-arc count decomposition**: in any finite mixed graph `X`, the number of digons plus the
number of oriented arcs equals the number of edges of the underlying simple graph. -/
theorem digonCount_add_arcCount_eq_edgeCount (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.digonCount + X.arcCount = X.edgeCount := by
  have hdig : X.digonCount = Fintype.card X.digon.edgeSet := by
    rw [digonCount_def, digonFinset_def, SimpleGraph.edgeFinset_card]
  have harc : X.arcCount = Fintype.card {p : V × V // X.arc p.1 p.2} := by
    rw [arcCount_def, arcFinset_def, Fintype.card_subtype]
  have hedge : X.edgeCount = Fintype.card X.underlyingGraph.edgeSet := by
    rw [edgeCount_def, SimpleGraph.edgeFinset_card]
  rw [hdig, harc, hedge, ← Fintype.card_sum]
  exact Fintype.card_congr X.edgeSumEquiv

/-- The degree of a vertex `v` in a finite mixed graph `X`, defined as its degree in the underlying
simple graph `X.underlyingGraph`. -/
def degree (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] (v : V) : ℕ :=
  X.underlyingGraph.degree v

/-- Definitional unfolding of `MixedGraph.degree`. -/
lemma degree_def (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] (v : V) :
    X.degree v = X.underlyingGraph.degree v := rfl

/-- Every vertex has degree `0` in `(⊥ : MixedGraph V)`. -/
@[simp] theorem degree_bot (v : V) : (⊥ : MixedGraph V).degree v = 0 := by
  rw [degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_bot]; simp

/-- On `ofSimpleGraph G`, `MixedGraph.degree` coincides with `SimpleGraph.degree`. -/
@[simp] theorem degree_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).degree v = G.degree v := by
  rw [degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_ofSimpleGraph,
    SimpleGraph.ncard_neighborSet]

/-- Arc reversal preserves vertex degrees in a mixed graph. -/
@[simp] theorem degree_reverse (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (v : V) : X.reverse.degree v = X.degree v := by
  rw [degree_def, degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_reverse,
    SimpleGraph.ncard_neighborSet]

/-- Mixed-graph isomorphisms preserve vertex degrees. -/
theorem Iso.degree_eq [Fintype W] {X : MixedGraph V} {Y : MixedGraph W}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc]
    (φ : X.Iso Y) (v : V) : Y.degree (φ v) = X.degree v :=
  φ.toUnderlyingGraphIso.degree_eq v

/-- **Handshaking lemma for mixed graphs**: the sum of vertex degrees equals twice the underlying
edge count `X.edgeCount`. -/
theorem sum_degree_eq_two_mul_edgeCount (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    ∑ v : V, X.degree v = 2 * X.edgeCount := by
  simp_rw [degree_def, edgeCount_def]
  exact X.underlyingGraph.sum_degrees_eq_twice_card_edges

/-- The digon degree of a vertex `v` in a finite mixed graph `X`, counting unoriented digons
incident to `v`. -/
def digonDegree (X : MixedGraph V) [DecidableRel X.digon.Adj] (v : V) : ℕ := X.digon.degree v

/-- Definitional unfolding of `MixedGraph.digonDegree`. -/
lemma digonDegree_def (X : MixedGraph V) [DecidableRel X.digon.Adj] (v : V) :
    X.digonDegree v = X.digon.degree v := rfl

/-- Arc reversal preserves digon degrees. -/
@[simp] theorem digonDegree_reverse (X : MixedGraph V) [DecidableRel X.digon.Adj] (v : V) :
    X.reverse.digonDegree v = X.digonDegree v := rfl

/-- Summing digon degrees over all vertices yields twice the digon count. -/
theorem sum_digonDegree_eq_two_mul_digonCount (X : MixedGraph V) [DecidableRel X.digon.Adj] :
    ∑ v : V, X.digonDegree v = 2 * X.digonCount :=
  X.digon.sum_degrees_eq_twice_card_edges

/-- The outgoing arc degree of a vertex `v` in a finite mixed graph `X`, counting vertices `u`
with `X.arc v u`. -/
def outArcDegree (X : MixedGraph V) [DecidableRel X.arc] (v : V) : ℕ :=
  (Finset.univ.filter (X.arc v)).card

/-- Definitional unfolding of `MixedGraph.outArcDegree`. -/
lemma outArcDegree_def (X : MixedGraph V) [DecidableRel X.arc] (v : V) :
    X.outArcDegree v = (Finset.univ.filter (X.arc v)).card := rfl

/-- The incoming arc degree of a vertex `v` in a finite mixed graph `X`, counting vertices `u`
with `X.arc u v`. -/
def inArcDegree (X : MixedGraph V) [DecidableRel X.arc] (v : V) : ℕ :=
  (Finset.univ.filter (fun u ↦ X.arc u v)).card

/-- Definitional unfolding of `MixedGraph.inArcDegree`. -/
lemma inArcDegree_def (X : MixedGraph V) [DecidableRel X.arc] (v : V) :
    X.inArcDegree v = (Finset.univ.filter (fun u ↦ X.arc u v)).card := rfl

/-- Arc reversal swaps outgoing and incoming arc degrees (`outArcDegree`). -/
@[simp] theorem outArcDegree_reverse (X : MixedGraph V) [DecidableRel X.arc] (v : V) :
    X.reverse.outArcDegree v = X.inArcDegree v := rfl

/-- Arc reversal swaps incoming and outgoing arc degrees (`inArcDegree`). -/
@[simp] theorem inArcDegree_reverse (X : MixedGraph V) [DecidableRel X.arc] (v : V) :
    X.reverse.inArcDegree v = X.outArcDegree v := rfl

/-- Summing outgoing arc degrees over all vertices yields `X.arcCount`. -/
theorem sum_outArcDegree_eq_arcCount (X : MixedGraph V) [DecidableRel X.arc] :
    ∑ v : V, X.outArcDegree v = X.arcCount := by
  let D : Digraph V := ⟨X.arc⟩
  let _ : DecidableRel D.Adj := ‹DecidableRel X.arc›
  have hout : ∀ v : V, X.outArcDegree v = D.outDegree v :=
    fun v ↦ (D.outDegree_eq_card_filter v).symm
  have harc : X.arcCount = D.arcCount := D.arcCount_eq_card_filter.symm
  simp_rw [hout, harc]; exact D.sum_outDegree_eq_arcCount

/-- Summing incoming arc degrees over all vertices yields `X.arcCount`. -/
theorem sum_inArcDegree_eq_arcCount (X : MixedGraph V) [DecidableRel X.arc] :
    ∑ v : V, X.inArcDegree v = X.arcCount := by
  rw [← arcCount_reverse, ← sum_outArcDegree_eq_arcCount]; rfl

/-- **Degree decomposition**: at every vertex `v`, `X.degree v` splits into digon, outgoing-arc,
and incoming-arc degrees. -/
theorem degree_eq_digonDegree_add_outArcDegree_add_inArcDegree (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (v : V) :
    X.degree v = X.digonDegree v + X.outArcDegree v + X.inArcDegree v := by
  have := Classical.decEq V
  rw [degree_def, ← X.underlyingGraph.card_neighborFinset_eq_degree, digonDegree_def,
    ← X.digon.card_neighborFinset_eq_degree, outArcDegree_def, inArcDegree_def]
  have hd_out : Disjoint (X.digon.neighborFinset v) (Finset.univ.filter (X.arc v)) :=
    Finset.disjoint_left.mpr fun u hd ha ↦
      X.disjoint_digon_arc ((X.digon.mem_neighborFinset v u).mp hd) (Finset.mem_filter.mp ha).2
  have hd_in : Disjoint (X.digon.neighborFinset v ∪ Finset.univ.filter (X.arc v))
      (Finset.univ.filter (fun u ↦ X.arc u v)) := by
    refine Finset.disjoint_left.mpr fun u h₁ h₂ ↦ ?_
    have huv := (Finset.mem_filter.mp h₂).2
    rcases Finset.mem_union.mp h₁ with hd | ha
    · exact X.disjoint_digon_arc_symm ((X.digon.mem_neighborFinset v u).mp hd) huv
    · exact X.arc_asymm (Finset.mem_filter.mp ha).2 huv
  rw [← Finset.card_union_of_disjoint hd_out, ← Finset.card_union_of_disjoint hd_in]
  congr 1; ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- The associated loopless digraph `X.toDigraph` has `2 * X.digonCount + X.arcCount` directed
arcs. -/
theorem arcCount_toDigraph (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.toDigraph.arcCount = 2 * X.digonCount + X.arcCount := by
  have := Classical.decEq V
  have hout : ∀ v : V, X.toDigraph.outDegree v = X.digonDegree v + X.outArcDegree v := fun v ↦ by
    rw [X.toDigraph.outDegree_eq_card_filter v, digonDegree_def,
      ← X.digon.card_neighborFinset_eq_degree, outArcDegree_def]
    have hdisj : Disjoint (X.digon.neighborFinset v) (Finset.univ.filter (X.arc v)) :=
      Finset.disjoint_left.mpr fun u hd ha ↦
        X.disjoint_digon_arc ((X.digon.mem_neighborFinset v u).mp hd) (Finset.mem_filter.mp ha).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [← X.toDigraph.sum_outDegree_eq_arcCount]
  simp_rw [hout, Finset.sum_add_distrib, sum_digonDegree_eq_two_mul_digonCount,
    sum_outArcDegree_eq_arcCount]

/-- The sum of endpoint degrees `X.degree u + X.degree v` evaluated on an unordered pair
`e : Sym2 V`. -/
def edgeDegreeSum (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ X.degree u + X.degree v, fun _ _ ↦ add_comm _ _⟩ e

/-- Definitional unfolding of `MixedGraph.edgeDegreeSum`. -/
lemma edgeDegreeSum_def (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (e : Sym2 V) :
    X.edgeDegreeSum e =
      Sym2.lift ⟨fun u v ↦ X.degree u + X.degree v, fun _ _ ↦ add_comm _ _⟩ e := rfl

/-- Evaluation of `X.edgeDegreeSum` on `s(u, v)`. -/
@[simp, grind =] theorem edgeDegreeSum_mk (X : MixedGraph V) [DecidableRel X.digon.Adj]
    [DecidableRel X.arc] (u v : V) :
    X.edgeDegreeSum s(u, v) = X.degree u + X.degree v := rfl

/-- **Edge degree-sum / second-moment identity**: summing `X.edgeDegreeSum e` over all edges `e` of
`X.underlyingGraph` equals the sum of squared vertex degrees `∑ v, X.degree v ^ 2`. -/
theorem sum_edgeDegreeSum_eq_sum_degree_sq (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    ∑ e ∈ X.underlyingGraph.edgeFinset, X.edgeDegreeSum e = ∑ v : V, X.degree v ^ 2 := by
  have := Classical.decEq V
  let G := X.underlyingGraph
  have hfst : ∑ d : G.Dart, X.degree d.fst = ∑ v : V, X.degree v ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), X.degree d.fst
          = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), X.degree v :=
            Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      _ = #{d : G.Dart | d.fst = v} * X.degree v := by simp
      _ = X.degree v * X.degree v := by rw [G.dart_fst_fiber_card_eq_degree v]; rfl
      _ = X.degree v ^ 2 := (sq (X.degree v)).symm
  have hsnd : ∑ d : G.Dart, X.degree d.snd = ∑ v : V, X.degree v ^ 2 := by
    rw [← Equiv.sum_comp SimpleGraph.Dart.symm_involutive.toPerm
      (fun d : G.Dart ↦ X.degree d.snd)]
    exact hfst
  have hdart : ∑ d : G.Dart, (X.degree d.fst + X.degree d.snd) =
      2 * ∑ e ∈ X.underlyingGraph.edgeFinset, X.edgeDegreeSum e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
      (t := X.underlyingGraph.edgeFinset)
      (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    calc
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), (X.degree d.fst + X.degree d.snd)
          = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), X.edgeDegreeSum e :=
            Finset.sum_congr rfl fun d hd ↦ by
              rw [← (Finset.mem_filter.mp hd).2]; rfl
      _ = #{d : G.Dart | d.edge = e} * X.edgeDegreeSum e := by simp
      _ = 2 * X.edgeDegreeSum e := by
            rw [G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)]
  have hsum : ∑ d : G.Dart, (X.degree d.fst + X.degree d.snd) =
      2 * ∑ v : V, X.degree v ^ 2 := by
    rw [Finset.sum_add_distrib, hfst, hsnd, two_mul]
  omega

end FiniteCountsAndDegrees

section Benchmarks

/-- The directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3` as a purely oriented mixed graph. -/
def directedTriangle : MixedGraph (Fin 3) where
  digon := ⊥
  arc u v := u + 1 = v
  arc_asymm := by decide
  disjoint_digon_arc _ _ h := h.elim

/-- Decidability of digon adjacency on `directedTriangle`. -/
instance instDecidableRelDirectedTriangleDigonAdj :
    DecidableRel directedTriangle.digon.Adj := fun _ _ ↦ isFalse id

/-- Decidability of the arc relation on `directedTriangle`. -/
instance instDecidableRelDirectedTriangleArc :
    DecidableRel directedTriangle.arc := fun u v ↦ decEq (u + 1) v

/-- `directedTriangle` has `0` digons. -/
@[simp] theorem digonCount_directedTriangle : directedTriangle.digonCount = 0 := by decide

/-- `directedTriangle` has `3` oriented arcs. -/
@[simp] theorem arcCount_directedTriangle : directedTriangle.arcCount = 3 := by decide

/-- `directedTriangle` has `3` underlying edges. -/
@[simp] theorem edgeCount_directedTriangle : directedTriangle.edgeCount = 3 := by decide

/-- The underlying simple graph of `directedTriangle` is the complete graph `⊤` on `Fin 3`. -/
@[simp] theorem underlyingGraph_directedTriangle :
    directedTriangle.underlyingGraph = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  simp only [underlyingGraph_adj, SimpleGraph.top_adj]
  change (False ∨ u + 1 = v ∨ v + 1 = u) ↔ u ≠ v
  revert u v; decide

/-- The mixed 3-cycle on `Fin 3` with unoriented digon `{0, 1}` and oriented arcs `1 → 2` and
`2 → 0`. -/
def mixedTriangle : MixedGraph (Fin 3) :=
  ⟨⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0), ⟨by decide⟩, ⟨by decide⟩⟩,
    fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0), by decide, by decide⟩

/-- Decidability of digon adjacency on `mixedTriangle`. -/
instance instDecidableRelMixedTriangleDigonAdj : DecidableRel mixedTriangle.digon.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Decidability of the arc relation on `mixedTriangle`. -/
instance instDecidableRelMixedTriangleArc : DecidableRel mixedTriangle.arc :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- `mixedTriangle` has `1` digon (`{0, 1}`). -/
@[simp] theorem digonCount_mixedTriangle : mixedTriangle.digonCount = 1 := by decide

/-- `mixedTriangle` has `2` oriented arcs (`1 → 2` and `2 → 0`). -/
@[simp] theorem arcCount_mixedTriangle : mixedTriangle.arcCount = 2 := by decide

/-- `mixedTriangle` has `3` underlying edges. -/
@[simp] theorem edgeCount_mixedTriangle : mixedTriangle.edgeCount = 3 := by decide

/-- The underlying simple graph of `mixedTriangle` is the complete graph `⊤` on `Fin 3`. -/
@[simp] theorem underlyingGraph_mixedTriangle :
    mixedTriangle.underlyingGraph = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v; simp only [underlyingGraph_adj, SimpleGraph.top_adj]
  change (((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨
    ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∨ ((v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 0))) ↔ u ≠ v
  revert u v; decide

/-- Every vertex of `directedTriangle` has degree `2`. -/
@[simp] theorem degree_directedTriangle (v : Fin 3) : directedTriangle.degree v = 2 := by
  revert v; decide

/-- Every vertex of `mixedTriangle` has degree `2`. -/
@[simp] theorem degree_mixedTriangle (v : Fin 3) : mixedTriangle.degree v = 2 := by
  revert v; decide

/-- `directedTriangle` and `mixedTriangle` are distinct mixed graphs with the same underlying
complete graph `⊤ : SimpleGraph (Fin 3)`. -/
theorem directedTriangle_ne_mixedTriangle : directedTriangle ≠ mixedTriangle := fun h ↦ by
  have h1 : directedTriangle.digon.Adj 0 1 := by rw [h]; exact .inl ⟨rfl, rfl⟩
  exact h1

end Benchmarks

end MixedGraph
