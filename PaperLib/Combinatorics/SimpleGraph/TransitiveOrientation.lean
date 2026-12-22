module

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation

/-!
# Transitive Orientations, Comparability Graphs, and Gallai's Forcing Relation

This module develops transitive orientations of simple graphs, the comparability-graph equivalence
with partial orders, Gallai's $P_3$-forcing relation on edges, and propagation of transitive edge
orientations along edge classes on arbitrary (possibly infinite) vertex types:

1. **Transitive digraphs and transitive orientations (`Digraph.IsTransitive`,
   `Digraph.IsTransitiveOrientationOf`)**:
   transitivity of directed adjacency, preservation under arc reversal and induced subgraphs,
   automatic directed acyclicity of transitive oriented digraphs, edge agreement
   `Digraph.AgreesOnEdge` between orientations of a simple graph, and the fundamental $P_3$-forcing
   implication: in any transitive orientation of `G`, an induced path `a ~ b ~ c` with
   `¬ G.Adj a c` forces `D.Adj a b ↔ D.Adj c b`.
2. **Bundled transitive orientations and comparability graphs (`SimpleGraph.TransitiveOrientation`,
   `SimpleGraph.IsComparabilityGraph`, `Order.comparabilityGraph`)**:
   the bundled structure `G.TransitiveOrientation` with `equivSubtype`, `toAcyclicOrientation`,
   arc-reversal involution `reverse` and `reverseEquiv`, uniqueness on the edgeless graph `⊥`,
   strict distinction `ρ.reverse ≠ ρ` whenever `G ≠ ⊥`, and canonical equivalence with partial
   orders via `Order.comparabilityGraph` and `SimpleGraph.TransitiveOrientation.toPartialOrder`.
3. **Gallai's forcing relation and edge classes (`SimpleGraph.ForcingAdj`,
   `SimpleGraph.SameEdgeClass`, `SimpleGraph.EdgeClass`)**:
   the $P_3$-forcing relation `G.ForcingAdj e f` on `G.edgeSet`, its equivalence closure
   `G.SameEdgeClass`, quotient `G.EdgeClass`, agreement propagation along forcing paths, and the
   cardinality bound `Nat.card G.TransitiveOrientation ≤ 2` (and exact count `2` when `G ≠ ⊥`
   and a transitive orientation exists) whenever all edges lie in a single edge class.
4. **Witnesses**:
   positive and negative benchmark witnesses on `⊤ : SimpleGraph (Fin 3)`, `pathGraph 4`, and
   `cycleGraph 5`.

## Main declarations

- `Digraph.IsTransitive`, `Digraph.isTransitive_def`, `Digraph.isTransitive_iff`,
  `Digraph.IsTransitive.isAcyclic_of_isOriented`, `Digraph.IsTransitiveOrientationOf`,
  `Digraph.isTransitiveOrientationOf_def`, `Digraph.isTransitiveOrientationOf_iff`,
  `Digraph.AgreesOnEdge`, `Digraph.IsTransitiveOrientationOf.adj_iff_of_p3`
- `SimpleGraph.TransitiveOrientation`, `SimpleGraph.TransitiveOrientation.equivSubtype`,
  `SimpleGraph.TransitiveOrientation.toAcyclicOrientation`,
  `SimpleGraph.TransitiveOrientation.reverse`, `SimpleGraph.TransitiveOrientation.reverseEquiv`,
  `SimpleGraph.TransitiveOrientation.reverse_ne_self_of_ne_bot`,
  `SimpleGraph.TransitiveOrientation.toPartialOrder`, `SimpleGraph.IsComparabilityGraph`,
  `Order.comparabilityGraph`, `Order.comparabilityGraphTransitiveOrientation`
- `SimpleGraph.ForcingAdj`, `SimpleGraph.SameEdgeClass`, `SimpleGraph.EdgeClass`,
  `Digraph.IsTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass`,
  `SimpleGraph.TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass`,
  `SimpleGraph.card_transitiveOrientation_le_two_of_forall_sameEdgeClass`,
  `SimpleGraph.card_transitiveOrientation_eq_two_of_forall_sameEdgeClass`
- `SimpleGraph.isComparabilityGraph_pathGraph_four`,
  `SimpleGraph.card_transitiveOrientation_pathGraph_four`,
  `SimpleGraph.not_isComparabilityGraph_cycleGraph_five`

## References

* Robert Brignall, Sean Mandrick, Vincent Vatter, *Chains and unique transitive orientations of
  prime graphs*, arXiv:2609.08057 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Transitive Digraphs and Transitive Orientations -/

section TransitiveDefs

variable {V : Type*}

/-- A digraph `D` is *transitive* if whenever `D.Adj a b` and `D.Adj b c`, also `D.Adj a c`. -/
def IsTransitive (D : Digraph V) : Prop :=
  ∀ ⦃a b c : V⦄, D.Adj a b → D.Adj b c → D.Adj a c

/-- Definitional unfolding of `Digraph.IsTransitive`. -/
lemma isTransitive_def (D : Digraph V) :
    D.IsTransitive = (∀ ⦃a b c : V⦄, D.Adj a b → D.Adj b c → D.Adj a c) := rfl

/-- Equivalence unfolding `Digraph.IsTransitive`. -/
@[grind =] theorem isTransitive_iff {D : Digraph V} :
    D.IsTransitive ↔ ∀ ⦃a b c : V⦄, D.Adj a b → D.Adj b c → D.Adj a c := .rfl

/-- Applying transitivity to two consecutive arcs in a transitive digraph. -/
theorem IsTransitive.trans {D : Digraph V} (h : D.IsTransitive) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) : D.Adj a c := h hab hbc

/-- The empty digraph `⊥` is transitive. -/
@[simp] theorem isTransitive_bot : (⊥ : Digraph V).IsTransitive := fun _ _ _ h _ ↦ h.elim

/-- The complete digraph `⊤` is transitive. -/
@[simp] theorem isTransitive_top : (⊤ : Digraph V).IsTransitive := fun _ _ _ _ _ ↦ trivial

/-- The converse `D.reverse` of a transitive digraph is transitive. -/
theorem IsTransitive.reverse {D : Digraph V} (h : D.IsTransitive) : D.reverse.IsTransitive :=
  fun _ _ _ hab hbc ↦ h hbc hab

/-- Arc reversal preserves and reflects transitivity. -/
@[simp] theorem isTransitive_reverse_iff {D : Digraph V} :
    D.reverse.IsTransitive ↔ D.IsTransitive :=
  ⟨fun h ↦ h.reverse, IsTransitive.reverse⟩

/-- Every induced subdigraph `D.induce S` of a transitive digraph `D` is transitive. -/
theorem IsTransitive.induce {D : Digraph V} (h : D.IsTransitive) (S : Set V) :
    (D.induce S).IsTransitive :=
  fun _ _ _ hab hbc ↦ induce_adj.mpr (h (induce_adj.mp hab) (induce_adj.mp hbc))

/-- In a transitive digraph, positive-length reachability coincides with single-arc adjacency. -/
theorem IsTransitive.transGen_iff {D : Digraph V} (h : D.IsTransitive) {u v : V} :
    TransGen D.Adj u v ↔ D.Adj u v := by
  refine ⟨fun huv ↦ ?_, TransGen.single⟩
  induction huv with
  | single hxy => exact hxy
  | tail _ hxy ih => exact h ih hxy

/-- Every transitive loopless digraph is acyclic. -/
theorem IsTransitive.isAcyclic_of_isLoopless {D : Digraph V} (h : D.IsTransitive)
    (hl : D.IsLoopless) : D.IsAcyclic :=
  fun v hv ↦ hl v (h.transGen_iff.mp hv)

/-- Every transitive oriented digraph is acyclic. -/
theorem IsTransitive.isAcyclic_of_isOriented {D : Digraph V} (h : D.IsTransitive)
    (ho : D.IsOriented) : D.IsAcyclic :=
  h.isAcyclic_of_isLoopless ho.isLoopless

/-- A digraph `D` is a *transitive orientation* of a simple graph `G` if `D` is an orientation of
`G` and `D` is transitive. -/
def IsTransitiveOrientationOf (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsOrientationOf G ∧ D.IsTransitive

/-- Definitional unfolding of `Digraph.IsTransitiveOrientationOf`. -/
lemma isTransitiveOrientationOf_def (D : Digraph V) (G : SimpleGraph V) :
    D.IsTransitiveOrientationOf G = (D.IsOrientationOf G ∧ D.IsTransitive) := rfl

/-- Equivalence unfolding `Digraph.IsTransitiveOrientationOf`. -/
@[grind =] theorem isTransitiveOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    D.IsTransitiveOrientationOf G ↔ D.IsOrientationOf G ∧ D.IsTransitive := .rfl

/-- A transitive orientation of `G` is an orientation of `G`. -/
theorem IsTransitiveOrientationOf.isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.IsOrientationOf G := h.1

/-- A transitive orientation of `G` is a transitive digraph. -/
theorem IsTransitiveOrientationOf.isTransitive {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.IsTransitive := h.2

/-- A transitive orientation of `G` is oriented (asymmetric). -/
theorem IsTransitiveOrientationOf.isOriented {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.IsOriented := h.1.isOriented

/-- A transitive orientation of `G` is loopless. -/
theorem IsTransitiveOrientationOf.isLoopless {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.IsLoopless := h.1.isLoopless

/-- Every transitive orientation of `G` is acyclic. -/
theorem IsTransitiveOrientationOf.isAcyclic {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.IsAcyclic :=
  h.2.isAcyclic_of_isOriented h.1.isOriented

/-- Every edge of `G` is oriented in at least one direction in a transitive orientation. -/
theorem IsTransitiveOrientationOf.adj_or_adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) {u v : V} (huv : G.Adj u v) : D.Adj u v ∨ D.Adj v u :=
  h.1.adj_or_adj_of_adj huv

/-- Every arc of a transitive orientation of `G` lies over an undirected edge of `G`. -/
theorem IsTransitiveOrientationOf.adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) {u v : V} (huv : D.Adj u v) : G.Adj u v :=
  h.1.adj_of_adj huv

/-- Arc reversal preserves and reflects being a transitive orientation of `G`. -/
@[simp] theorem isTransitiveOrientationOf_reverse_iff {D : Digraph V} {G : SimpleGraph V} :
    D.reverse.IsTransitiveOrientationOf G ↔ D.IsTransitiveOrientationOf G := by
  simp only [isTransitiveOrientationOf_iff, isOrientationOf_reverse_iff, isTransitive_reverse_iff]

/-- The converse of a transitive orientation of `G` is a transitive orientation of `G`. -/
theorem IsTransitiveOrientationOf.reverse {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) : D.reverse.IsTransitiveOrientationOf G :=
  isTransitiveOrientationOf_reverse_iff.mpr h

/-- The unique transitive orientation of the edgeless graph `⊥` is the empty digraph `⊥`. -/
@[simp] theorem isTransitiveOrientationOf_bot_iff {D : Digraph V} :
    D.IsTransitiveOrientationOf ⊥ ↔ D = ⊥ := by
  rw [isTransitiveOrientationOf_iff, isOrientationOf_bot_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isTransitive_bot⟩⟩

/-- Restricting a transitive orientation of `G` to `S` gives a transitive orientation of
`G.induce S`. -/
theorem IsTransitiveOrientationOf.induce {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) (S : Set V) :
    (D.induce S).IsTransitiveOrientationOf (G.induce S) :=
  ⟨h.1.induce S, h.2.induce S⟩

end TransitiveDefs

section EdgeAgreement

variable {V : Type*}

/-- Two digraphs `D₁` and `D₂` *agree on an unordered pair* `e : Sym2 V` if for every ordered
representative `e = s(u, v)`, `D₁` has an arc from `u` to `v` iff `D₂` does. -/
def AgreesOnEdge (D₁ D₂ : Digraph V) (e : Sym2 V) : Prop :=
  ∀ ⦃u v : V⦄, e = s(u, v) → (D₁.Adj u v ↔ D₂.Adj u v)

/-- Definitional unfolding of `Digraph.AgreesOnEdge`. -/
lemma agreesOnEdge_def (D₁ D₂ : Digraph V) (e : Sym2 V) :
    D₁.AgreesOnEdge D₂ e = ∀ ⦃u v : V⦄, e = s(u, v) → (D₁.Adj u v ↔ D₂.Adj u v) := rfl

/-- Equivalence unfolding `Digraph.AgreesOnEdge`. -/
@[grind =] theorem agreesOnEdge_iff {D₁ D₂ : Digraph V} {e : Sym2 V} :
    D₁.AgreesOnEdge D₂ e ↔ ∀ ⦃u v : V⦄, e = s(u, v) → (D₁.Adj u v ↔ D₂.Adj u v) := .rfl

/-- Edge agreement is reflexive. -/
@[simp] theorem agreesOnEdge_refl (D : Digraph V) (e : Sym2 V) : D.AgreesOnEdge D e :=
  fun _ _ _ ↦ Iff.rfl

/-- Edge agreement is symmetric. -/
theorem agreesOnEdge_symm {D₁ D₂ : Digraph V} {e : Sym2 V} (h : D₁.AgreesOnEdge D₂ e) :
    D₂.AgreesOnEdge D₁ e := fun _ _ heq ↦ (h heq).symm

/-- Edge agreement is transitive. -/
theorem agreesOnEdge_trans {D₁ D₂ D₃ : Digraph V} {e : Sym2 V}
    (h₁ : D₁.AgreesOnEdge D₂ e) (h₂ : D₂.AgreesOnEdge D₃ e) : D₁.AgreesOnEdge D₃ e :=
  fun _ _ heq ↦ (h₁ heq).trans (h₂ heq)

/-- For two orientations `D₁, D₂` of `G` and an edge `G.Adj u v`, `D₁` and `D₂` agree on `s(u, v)`
if and only if `D₁.Adj u v ↔ D₂.Adj u v`. -/
theorem IsOrientationOf.agreesOnEdge_mk_iff {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G) {u v : V} (huv : G.Adj u v) :
    D₁.AgreesOnEdge D₂ s(u, v) ↔ (D₁.Adj u v ↔ D₂.Adj u v) := by
  refine ⟨fun h ↦ h rfl, fun h x y hxy ↦ ?_⟩
  rcases Sym2.eq_iff.mp hxy with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
  · subst hux hvy; exact h
  · subst huy hvx
    have hadj₁ : D₁.Adj v u ↔ ¬ D₁.Adj u v :=
      ⟨h₁.isOriented.not_adj_symm, fun hn ↦ (h₁.adj_or_adj_of_adj huv).resolve_left hn⟩
    have hadj₂ : D₂.Adj v u ↔ ¬ D₂.Adj u v :=
      ⟨h₂.isOriented.not_adj_symm, fun hn ↦ (h₂.adj_or_adj_of_adj huv).resolve_left hn⟩
    rw [hadj₁, hadj₂, h]

/-- For two orientations `D₁, D₂` of `G` and an edge `e ∈ G.edgeSet`, `D₁` agrees with `D₂.reverse`
on `e` if and only if `D₁` does not agree with `D₂` on `e`. -/
theorem IsOrientationOf.agreesOnEdge_reverse_iff {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    D₁.AgreesOnEdge D₂.reverse e ↔ ¬ D₁.AgreesOnEdge D₂ e := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  have h₂rev : D₂.reverse.IsOrientationOf G := isOrientationOf_reverse_iff.mpr h₂
  rw [h₁.agreesOnEdge_mk_iff h₂rev huv, h₁.agreesOnEdge_mk_iff h₂ huv, reverse_adj]
  have h2swap : D₂.Adj v u ↔ ¬ D₂.Adj u v :=
    ⟨h₂.isOriented.not_adj_symm, fun hn ↦ (h₂.adj_or_adj_of_adj huv).resolve_left hn⟩
  rw [h2swap]
  tauto

/-- Given two orientations `D₁, D₂` of `G`, on every edge `e ∈ G.edgeSet`, `D₁` agrees either with
`D₂` or with `D₂.reverse`. -/
theorem IsOrientationOf.agreesOnEdge_or_reverse {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    D₁.AgreesOnEdge D₂ e ∨ D₁.AgreesOnEdge D₂.reverse e := by
  rw [h₁.agreesOnEdge_reverse_iff h₂ he]
  exact em _

/-- Two orientations of `G` that agree on every edge of `G` are equal. -/
theorem IsOrientationOf.eq_of_forall_agreesOnEdge {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G)
    (hall : ∀ e ∈ G.edgeSet, D₁.AgreesOnEdge D₂ e) : D₁ = D₂ := by
  ext u v
  by_cases huv : G.Adj u v
  · exact (h₁.agreesOnEdge_mk_iff h₂ huv).mp (hall s(u, v) huv)
  · exact iff_of_false (fun h ↦ huv (h₁.adj_of_adj h)) (fun h ↦ huv (h₂.adj_of_adj h))

/-- Fundamental $P_3$-forcing lemma: in any transitive orientation `D` of `G`, if `a ~ b ~ c` is an
induced path (`G.Adj a b`, `G.Adj b c`, `¬ G.Adj a c`), then `D.Adj a b ↔ D.Adj c b`. -/
theorem IsTransitiveOrientationOf.adj_iff_of_p3 {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) :
    D.Adj a b ↔ D.Adj c b := by
  constructor
  · intro hDab
    rcases h.1.adj_or_adj_of_adj hbc with hDbc | hDcb
    · exact absurd (h.1.adj_of_adj (h.2.trans hDab hDbc)) hac
    · exact hDcb
  · intro hDcb
    rcases h.1.adj_or_adj_of_adj hab with hDab | hDba
    · exact hDab
    · exact absurd (h.1.adj_of_adj (h.2.trans hDcb hDba)).symm hac

/-- Dual direction of $P_3$-forcing: under `G.Adj a b`, `G.Adj b c`, `¬ G.Adj a c`, we have
`D.Adj b a ↔ D.Adj b c`. -/
theorem IsTransitiveOrientationOf.adj_iff_of_p3_rev {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsTransitiveOrientationOf G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) :
    D.Adj b a ↔ D.Adj b c := by
  simpa only [reverse_adj] using
    (isTransitiveOrientationOf_reverse_iff.mpr h).adj_iff_of_p3 hab hbc hac

end EdgeAgreement

end Digraph

namespace SimpleGraph

/-! ### 2. Bundled Transitive Orientations and Comparability Graphs -/

/-- A *transitive orientation* of a simple graph `G`: a digraph `toDigraph` that orients every edge
of `G` in exactly one direction and is transitive. -/
@[ext]
structure TransitiveOrientation {V : Type*} (G : SimpleGraph V) where
  /-- The underlying directed graph of the orientation. -/
  toDigraph : Digraph V
  /-- Certification that `toDigraph` is an orientation of `G`. -/
  isOrientationOf : toDigraph.IsOrientationOf G
  /-- Certification that `toDigraph` is transitive. -/
  isTransitive : toDigraph.IsTransitive

namespace TransitiveOrientation

section BasicAPI

variable {V : Type*} {G : SimpleGraph V}

/-- `toDigraph` is injective on `G.TransitiveOrientation`. -/
theorem toDigraph_injective : Injective (toDigraph (G := G)) :=
  fun _ _ h ↦ TransitiveOrientation.ext h

/-- Two transitive orientations of `G` are equal iff their underlying digraphs are equal. -/
@[simp] theorem toDigraph_inj {ρ₁ ρ₂ : G.TransitiveOrientation} :
    ρ₁.toDigraph = ρ₂.toDigraph ↔ ρ₁ = ρ₂ := toDigraph_injective.eq_iff

variable (G) in
/-- Canonical equivalence between `G.TransitiveOrientation` and the subtype of transitive
digraph orientations of `G`. -/
def equivSubtype :
    G.TransitiveOrientation ≃ {D : Digraph V // D.IsTransitiveOrientationOf G} where
  toFun ρ := ⟨ρ.toDigraph, ρ.isOrientationOf, ρ.isTransitive⟩
  invFun D := ⟨D.val, D.property.1, D.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (ρ : G.TransitiveOrientation) :
    (equivSubtype G ρ : Digraph V) = ρ.toDigraph := rfl

@[simp, grind =] theorem equivSubtype_symm_apply
    (D : {D : Digraph V // D.IsTransitiveOrientationOf G}) :
    ((equivSubtype G).symm D).toDigraph = D.val := rfl

/-- Finiteness typeclass instance for `G.TransitiveOrientation` on a finite vertex type `V`. -/
noncomputable instance instFintype [Fintype V] : Fintype G.TransitiveOrientation := by
  classical exact Fintype.ofEquiv _ (equivSubtype G).symm

/-- Finiteness property of `G.TransitiveOrientation` when the vertex type `V` is finite. -/
instance instFinite [Finite V] : Finite G.TransitiveOrientation := by
  cases nonempty_fintype V; infer_instance

/-- Bundle `ρ : G.TransitiveOrientation` as an `AcyclicOrientation`. -/
def toAcyclicOrientation (ρ : G.TransitiveOrientation) : G.AcyclicOrientation where
  toDigraph := ρ.toDigraph
  isOrientationOf := ρ.isOrientationOf
  isAcyclic := ρ.isTransitive.isAcyclic_of_isOriented ρ.isOrientationOf.isOriented

@[simp] theorem toAcyclicOrientation_toDigraph (ρ : G.TransitiveOrientation) :
    ρ.toAcyclicOrientation.toDigraph = ρ.toDigraph := rfl

/-- Sending a transitive orientation to its underlying acyclic orientation is injective. -/
theorem toAcyclicOrientation_injective : Injective (toAcyclicOrientation (G := G)) :=
  fun _ _ h ↦ toDigraph_injective (congrArg AcyclicOrientation.toDigraph h)

/-- Bundled proof that `ρ.toDigraph` is a transitive orientation of `G`. -/
theorem isTransitiveOrientationOf (ρ : G.TransitiveOrientation) :
    ρ.toDigraph.IsTransitiveOrientationOf G :=
  ⟨ρ.isOrientationOf, ρ.isTransitive⟩

/-- Every directed arc `(u, v)` of `ρ.toDigraph` lies over an undirected edge of `G`. -/
theorem adj_of_toDigraph_adj (ρ : G.TransitiveOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) :
    G.Adj u v := ρ.isOrientationOf.adj_of_adj h

/-- An undirected edge `G.Adj u v` holds iff `ρ` directs it from `u` to `v` or from `v` to `u`. -/
theorem adj_iff_or_rev (ρ : G.TransitiveOrientation) {u v : V} :
    G.Adj u v ↔ ρ.toDigraph.Adj u v ∨ ρ.toDigraph.Adj v u :=
  ⟨ρ.isOrientationOf.adj_or_adj_of_adj,
    fun h ↦ h.elim ρ.adj_of_toDigraph_adj fun hvu ↦ (ρ.adj_of_toDigraph_adj hvu).symm⟩

/-- A transitive orientation never contains both `(u, v)` and `(v, u)`. -/
theorem not_adj_symm (ρ : G.TransitiveOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) :
    ¬ ρ.toDigraph.Adj v u := ρ.isOrientationOf.isOriented.not_adj_symm h

/-- Endpoints of any directed arc in `ρ.toDigraph` are distinct. -/
theorem ne_of_adj (ρ : G.TransitiveOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) : u ≠ v :=
  ρ.isOrientationOf.isLoopless.ne_of_adj h

/-- Transitivity of directed arcs in `ρ.toDigraph`. -/
theorem trans (ρ : G.TransitiveOrientation) {a b c : V}
    (hab : ρ.toDigraph.Adj a b) (hbc : ρ.toDigraph.Adj b c) : ρ.toDigraph.Adj a c :=
  ρ.isTransitive hab hbc

end BasicAPI

section Reverse

variable {V : Type*} {G : SimpleGraph V}

/-- The converse (arc-reversed) transitive orientation of `ρ`. -/
def reverse (ρ : G.TransitiveOrientation) : G.TransitiveOrientation where
  toDigraph := ρ.toDigraph.reverse
  isOrientationOf := Digraph.isOrientationOf_reverse_iff.mpr ρ.isOrientationOf
  isTransitive := ρ.isTransitive.reverse

/-- The underlying digraph of `ρ.reverse` is `ρ.toDigraph.reverse`. -/
@[simp, grind =] theorem reverse_toDigraph (ρ : G.TransitiveOrientation) :
    ρ.reverse.toDigraph = ρ.toDigraph.reverse := rfl

/-- Reversing a transitive orientation twice recovers `ρ`. -/
@[simp, grind =] theorem reverse_reverse (ρ : G.TransitiveOrientation) :
    ρ.reverse.reverse = ρ := by ext; simp

/-- Arc reversal is an involution on `G.TransitiveOrientation`. -/
theorem reverse_involutive : Involutive (reverse (G := G)) := reverse_reverse

/-- Arc reversal is injective on `G.TransitiveOrientation`. -/
theorem reverse_injective : Injective (reverse (G := G)) := reverse_involutive.injective

/-- Two transitive orientations have equal reverses if and only if they are equal. -/
@[simp] theorem reverse_inj {ρ₁ ρ₂ : G.TransitiveOrientation} :
    ρ₁.reverse = ρ₂.reverse ↔ ρ₁ = ρ₂ := reverse_injective.eq_iff

variable (G) in
/-- Arc reversal as an involutive self-equivalence on `G.TransitiveOrientation`. -/
def reverseEquiv : G.TransitiveOrientation ≃ G.TransitiveOrientation where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

@[simp, grind =] theorem reverseEquiv_apply (ρ : G.TransitiveOrientation) :
    reverseEquiv G ρ = ρ.reverse := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply (ρ : G.TransitiveOrientation) :
    (reverseEquiv G).symm ρ = ρ.reverse := rfl

@[simp] theorem reverseEquiv_symm : (reverseEquiv G).symm = reverseEquiv G := rfl

/-- Whenever `G` has at least one edge (`G ≠ ⊥`), every transitive orientation is strictly
distinct from its reversal. -/
theorem reverse_ne_self_of_ne_bot (hG : G ≠ ⊥) (ρ : G.TransitiveOrientation) :
    ρ.reverse ≠ ρ := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hG (by ext u v; simp [hnone u v])
  obtain ⟨u, v, huv⟩ := hex
  intro heq
  rcases ρ.isOrientationOf.adj_or_adj_of_adj huv with hduv | hdvu
  · have hrev : ρ.reverse.toDigraph.Adj u v := heq ▸ hduv
    exact ρ.not_adj_symm hduv hrev
  · have hrev : ρ.reverse.toDigraph.Adj v u := heq ▸ hdvu
    exact ρ.not_adj_symm hdvu hrev

/-- The edgeless graph `⊥` has a unique transitive orientation, namely `⊥`. -/
noncomputable instance instUniqueBot : Unique (⊥ : SimpleGraph V).TransitiveOrientation where
  default := ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isTransitive_bot⟩
  uniq ρ := toDigraph_injective (Digraph.isOrientationOf_bot_iff.mp ρ.isOrientationOf)

end Reverse

end TransitiveOrientation

/-- A simple graph `G` is a *comparability graph* (or *transitively orientable*) if it admits at
least one transitive orientation. -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty G.TransitiveOrientation

/-- Definitional unfolding of `SimpleGraph.IsComparabilityGraph`. -/
lemma isComparabilityGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsComparabilityGraph = Nonempty G.TransitiveOrientation := rfl

/-- Equivalence unfolding `SimpleGraph.IsComparabilityGraph`. -/
@[grind =] theorem isComparabilityGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsComparabilityGraph ↔ ∃ D : Digraph V, D.IsTransitiveOrientationOf G :=
  ⟨fun ⟨ρ⟩ ↦ ⟨ρ.toDigraph, ρ.isTransitiveOrientationOf⟩,
    fun ⟨D, hD⟩ ↦ ⟨(TransitiveOrientation.equivSubtype G).symm ⟨D, hD⟩⟩⟩

end SimpleGraph

namespace Order

/-- The *comparability graph* of a partially ordered type `P`: distinct elements `x, y : P` are
adjacent iff `x < y` or `y < x`. -/
def comparabilityGraph (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x < y ∨ y < x
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.elim (lt_irrefl _) (lt_irrefl _)

/-- Adjacency characterization for `Order.comparabilityGraph`. -/
@[simp, grind =] theorem comparabilityGraph_adj {P : Type*} [PartialOrder P] {x y : P} :
    (comparabilityGraph P).Adj x y ↔ x < y ∨ y < x := .rfl

/-- The canonical transitive orientation of `Order.comparabilityGraph P`, directing each edge
`x < y` from `x` to `y`. -/
def comparabilityGraphTransitiveOrientation (P : Type*) [PartialOrder P] :
    (comparabilityGraph P).TransitiveOrientation where
  toDigraph := ⟨fun x y ↦ x < y⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact lt_asymm
    · ext x y
      simp [Digraph.sup_adj, Digraph.reverse_adj]
  isTransitive _ _ _ := lt_trans

@[simp] theorem comparabilityGraphTransitiveOrientation_adj {P : Type*} [PartialOrder P]
    (x y : P) :
    (comparabilityGraphTransitiveOrientation P).toDigraph.Adj x y ↔ x < y := .rfl

/-- Every partial order's comparability graph is transitively orientable. -/
theorem isComparabilityGraph_comparabilityGraph (P : Type*) [PartialOrder P] :
    (comparabilityGraph P).IsComparabilityGraph :=
  ⟨comparabilityGraphTransitiveOrientation P⟩

end Order

namespace SimpleGraph

section PosetBridge

/-- The partial order on `V` induced by a transitive orientation `ρ : G.TransitiveOrientation`,
setting `x ≤ y ↔ x = y ∨ ρ.toDigraph.Adj x y`. -/
@[instance_reducible]
def TransitiveOrientation.toPartialOrder {V : Type*} {G : SimpleGraph V}
    (ρ : G.TransitiveOrientation) : PartialOrder V where
  le x y := x = y ∨ ρ.toDigraph.Adj x y
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (ρ.trans hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (ρ.not_adj_symm hab hba).elim

/-- The comparability graph of `ρ.toPartialOrder` equals `G`. -/
theorem TransitiveOrientation.comparabilityGraph_toPartialOrder {V : Type*} {G : SimpleGraph V}
    (ρ : G.TransitiveOrientation) :
    @Order.comparabilityGraph V ρ.toPartialOrder = G := by
  let _ : PartialOrder V := ρ.toPartialOrder
  ext x y
  have hlt : ∀ a b : V, a < b ↔ ρ.toDigraph.Adj a b := by
    intro a b
    rw [lt_iff_le_not_ge]
    change (a = b ∨ ρ.toDigraph.Adj a b) ∧ ¬ (b = a ∨ ρ.toDigraph.Adj b a) ↔ ρ.toDigraph.Adj a b
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun heq ↦ h2 (Or.inl heq.symm)), fun hadj ↦ ?_⟩
    exact ⟨Or.inr hadj, fun h ↦ h.elim (fun heq ↦ ρ.ne_of_adj hadj heq.symm)
      (ρ.not_adj_symm hadj)⟩
  rw [Order.comparabilityGraph_adj, hlt x y, hlt y x, ← ρ.adj_iff_or_rev]

/-- A simple graph `G` is a comparability graph if and only if there exists a partial order on `V`
whose comparability graph is `G`. -/
theorem isComparabilityGraph_iff_exists_partialOrder {V : Type*} {G : SimpleGraph V} :
    G.IsComparabilityGraph ↔
      ∃ inst : PartialOrder V, @Order.comparabilityGraph V inst = G := by
  refine ⟨fun ⟨ρ⟩ ↦ ⟨ρ.toPartialOrder, ρ.comparabilityGraph_toPartialOrder⟩,
    fun ⟨inst, hcomp⟩ ↦ ?_⟩
  subst hcomp
  exact Order.isComparabilityGraph_comparabilityGraph V

end PosetBridge

/-! ### 3. Gallai's $P_3$-Forcing Relation and Edge Classes -/

section ForcingRelation

variable {V : Type*}

/-- Gallai's one-step $P_3$-forcing relation on edges of `G`: `G.ForcingAdj e f` holds if
`e = f`, or if `e` and `f` share an endpoint `b` and the other two endpoints `a, c` are
nonadjacent (`G.Adj a b`, `G.Adj b c`, `¬ G.Adj a c`). -/
def ForcingAdj (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  e = f ∨ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧
    (e : Sym2 V) = s(a, b) ∧ (f : Sym2 V) = s(b, c)

/-- Definitional unfolding of `SimpleGraph.ForcingAdj`. -/
lemma forcingAdj_def (G : SimpleGraph V) (e f : G.edgeSet) :
    G.ForcingAdj e f = (e = f ∨ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧
      (e : Sym2 V) = s(a, b) ∧ (f : Sym2 V) = s(b, c)) := rfl

/-- Equivalence unfolding `SimpleGraph.ForcingAdj`. -/
@[grind =] theorem forcingAdj_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    G.ForcingAdj e f ↔ e = f ∨ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧
      (e : Sym2 V) = s(a, b) ∧ (f : Sym2 V) = s(b, c) := .rfl

/-- Variant of `SimpleGraph.ForcingAdj` making `a ≠ c` explicit in the induced-`P₃` witness. -/
theorem forcingAdj_iff_ne {G : SimpleGraph V} {e f : G.edgeSet} :
    G.ForcingAdj e f ↔ e = f ∨ ∃ a b c : V, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧
      (e : Sym2 V) = s(a, b) ∧ (f : Sym2 V) = s(b, c) := by
  refine ⟨fun h ↦ h.elim Or.inl fun ⟨a, b, c, hab, hbc, hac, he, hf⟩ ↦ ?_,
    fun h ↦ h.elim Or.inl fun ⟨a, b, c, _, hab, hbc, hac, he, hf⟩ ↦
      Or.inr ⟨a, b, c, hab, hbc, hac, he, hf⟩⟩
  rcases eq_or_ne a c with rfl | hne
  · exact Or.inl (Subtype.ext (he.trans (hf.trans Sym2.eq_swap).symm))
  · exact Or.inr ⟨a, b, c, hne, hab, hbc, hac, he, hf⟩

/-- `G.ForcingAdj` is reflexive. -/
@[refl, simp] theorem forcingAdj_refl (G : SimpleGraph V) (e : G.edgeSet) :
    G.ForcingAdj e e := Or.inl rfl

/-- `G.ForcingAdj` is symmetric. -/
@[symm] theorem forcingAdj_symm {G : SimpleGraph V} {e f : G.edgeSet} (h : G.ForcingAdj e f) :
    G.ForcingAdj f e := by
  rcases h with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, b, a, hbc.symm, hab.symm, fun hca ↦ hac hca.symm, hf.trans Sym2.eq_swap,
      he.trans Sym2.eq_swap⟩

/-- Symmetry equivalence for `SimpleGraph.ForcingAdj`. -/
theorem forcingAdj_comm {G : SimpleGraph V} {e f : G.edgeSet} :
    G.ForcingAdj e f ↔ G.ForcingAdj f e :=
  ⟨forcingAdj_symm, forcingAdj_symm⟩

/-- An induced $P_3$ `a ~ b ~ c` (`¬ G.Adj a c`) places `s(a, b)` and `s(b, c)` in `ForcingAdj`. -/
theorem forcingAdj_of_p3 {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) :
    G.ForcingAdj ⟨s(a, b), hab⟩ ⟨s(b, c), hbc⟩ :=
  Or.inr ⟨a, b, c, hab, hbc, hac, rfl, rfl⟩

/-- Two edges `e, f : G.edgeSet` belong to the same *edge class* of `G` if they are joined by a
finite sequence `e = e₀ ∧ e₁ ∧ ⋯ ∧ eₜ = f` under `G.ForcingAdj`. -/
def SameEdgeClass (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  Relation.EqvGen (G.ForcingAdj) e f

/-- Definitional unfolding of `SimpleGraph.SameEdgeClass`. -/
lemma sameEdgeClass_def (G : SimpleGraph V) (e f : G.edgeSet) :
    G.SameEdgeClass e f = Relation.EqvGen (G.ForcingAdj) e f := rfl

/-- Equivalence unfolding `SimpleGraph.SameEdgeClass`. -/
@[grind =] theorem sameEdgeClass_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    G.SameEdgeClass e f ↔ Relation.EqvGen (G.ForcingAdj) e f := .rfl

/-- Since `G.ForcingAdj` is already reflexive and symmetric, `G.SameEdgeClass` coincides with
`Relation.ReflTransGen (G.ForcingAdj)`. -/
theorem sameEdgeClass_iff_reflTransGen {G : SimpleGraph V} {e f : G.edgeSet} :
    G.SameEdgeClass e f ↔ Relation.ReflTransGen (G.ForcingAdj) e f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hrel => exact ReflTransGen.single hrel
    | refl _ => exact ReflTransGen.refl
    | symm _ _ _ ih =>
      clear ‹G.SameEdgeClass _ _›
      induction ih with
      | refl => exact ReflTransGen.refl
      | tail _ hstep ih' => exact .head (forcingAdj_symm hstep) ih'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with
    | refl => exact EqvGen.refl _
    | tail _ hstep ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ hstep)

/-- `SimpleGraph.SameEdgeClass` is an equivalence relation on `G.edgeSet`. -/
theorem equivalence_sameEdgeClass (G : SimpleGraph V) : Equivalence (G.SameEdgeClass) where
  refl := EqvGen.refl
  symm h := EqvGen.symm _ _ h
  trans h₁ h₂ := EqvGen.trans _ _ _ h₁ h₂

/-- `G.SameEdgeClass` is reflexive. -/
@[refl, simp] theorem sameEdgeClass_refl (G : SimpleGraph V) (e : G.edgeSet) :
    G.SameEdgeClass e e := EqvGen.refl e

/-- `G.SameEdgeClass` is symmetric. -/
@[symm] theorem sameEdgeClass_symm {G : SimpleGraph V} {e f : G.edgeSet}
    (h : G.SameEdgeClass e f) : G.SameEdgeClass f e := EqvGen.symm _ _ h

/-- `G.SameEdgeClass` is transitive. -/
@[trans] theorem sameEdgeClass_trans {G : SimpleGraph V} {e f g : G.edgeSet}
    (h₁ : G.SameEdgeClass e f) (h₂ : G.SameEdgeClass f g) : G.SameEdgeClass e g :=
  EqvGen.trans _ _ _ h₁ h₂

/-- Symmetry equivalence for `SimpleGraph.SameEdgeClass`. -/
theorem sameEdgeClass_comm {G : SimpleGraph V} {e f : G.edgeSet} :
    G.SameEdgeClass e f ↔ G.SameEdgeClass f e :=
  ⟨sameEdgeClass_symm, sameEdgeClass_symm⟩

/-- One-step forcing implies membership in the same edge class. -/
theorem ForcingAdj.sameEdgeClass {G : SimpleGraph V} {e f : G.edgeSet} (h : G.ForcingAdj e f) :
    G.SameEdgeClass e f := EqvGen.rel _ _ h

/-- The setoid on `G.edgeSet` whose equivalence classes are the edge classes of `G`. -/
def edgeClassSetoid (G : SimpleGraph V) : Setoid G.edgeSet where
  r := G.SameEdgeClass
  iseqv := G.equivalence_sameEdgeClass

/-- The quotient of `G.edgeSet` by `G.SameEdgeClass` (the type of edge classes of `G`). -/
def EdgeClass (G : SimpleGraph V) : Type _ := Quotient (G.edgeClassSetoid)

@[simp] theorem edgeClassSetoid_apply (G : SimpleGraph V) (e f : G.edgeSet) :
    G.edgeClassSetoid.r e f ↔ G.SameEdgeClass e f := .rfl

end ForcingRelation

end SimpleGraph

namespace Digraph

section ForcingPropagation

variable {V : Type*}

/-- One-step forcing propagation: if `D₁, D₂` are transitive orientations of `G` and
`G.ForcingAdj e f`, then `D₁` and `D₂` agree on `e` iff they agree on `f`. -/
theorem IsTransitiveOrientationOf.agreesOnEdge_iff_of_forcingAdj
    {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsTransitiveOrientationOf G) (h₂ : D₂.IsTransitiveOrientationOf G)
    {e f : G.edgeSet} (hef : G.ForcingAdj e f) :
    D₁.AgreesOnEdge D₂ e.val ↔ D₁.AgreesOnEdge D₂ f.val := by
  rcases hef with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩
  · rfl
  · rw [he, hf, Sym2.eq_swap (a := b) (b := c), h₁.1.agreesOnEdge_mk_iff h₂.1 hab,
      h₁.1.agreesOnEdge_mk_iff h₂.1 hbc.symm,
      IsTransitiveOrientationOf.adj_iff_of_p3 h₁ hab hbc hac,
      IsTransitiveOrientationOf.adj_iff_of_p3 h₂ hab hbc hac]

/-- Path forcing propagation: if `D₁, D₂` are transitive orientations of `G` and
`G.SameEdgeClass e f`, then `D₁` and `D₂` agree on `e` iff they agree on `f`. -/
theorem IsTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass
    {D₁ D₂ : Digraph V} {G : SimpleGraph V}
    (h₁ : D₁.IsTransitiveOrientationOf G) (h₂ : D₂.IsTransitiveOrientationOf G)
    {e f : G.edgeSet} (hef : G.SameEdgeClass e f) :
    D₁.AgreesOnEdge D₂ e.val ↔ D₁.AgreesOnEdge D₂ f.val := by
  induction hef with
  | rel _ _ hrel => exact IsTransitiveOrientationOf.agreesOnEdge_iff_of_forcingAdj h₁ h₂ hrel
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If all edges of `G` belong to the same edge class, then any two transitive orientations of `G`
are either equal or reversals of each other. -/
theorem IsTransitiveOrientationOf.eq_or_eq_reverse_of_forall_sameEdgeClass
    {G : SimpleGraph V} (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f)
    {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsTransitiveOrientationOf G) (h₂ : D₂.IsTransitiveOrientationOf G) :
    D₂ = D₁ ∨ D₂ = D₁.reverse := by
  by_cases hempty : IsEmpty G.edgeSet
  · left
    have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      exact hempty.false ⟨s(u, v), huv⟩
    subst hbot
    exact (Digraph.isTransitiveOrientationOf_bot_iff.mp h₂).trans
      (Digraph.isTransitiveOrientationOf_bot_iff.mp h₁).symm
  · obtain ⟨e₀⟩ := not_isEmpty_iff.mp hempty
    rcases h₁.1.agreesOnEdge_or_reverse h₂.1 e₀.property with hagree | hrev
    · left
      refine (h₁.1.eq_of_forall_agreesOnEdge h₂.1 fun e he ↦ ?_).symm
      exact (IsTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass h₁ h₂
        (hall e₀ ⟨e, he⟩)).mp hagree
    · right
      have h₂rev : D₂.reverse.IsTransitiveOrientationOf G :=
        Digraph.isTransitiveOrientationOf_reverse_iff.mpr h₂
      rw [← Digraph.reverse_reverse D₂, Digraph.reverse_inj]
      refine (h₁.1.eq_of_forall_agreesOnEdge h₂rev.1 fun e he ↦ ?_).symm
      exact (IsTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass h₁ h₂rev
        (hall e₀ ⟨e, he⟩)).mp hrev

end ForcingPropagation

end Digraph

namespace SimpleGraph

section SingleEdgeClassUniqueness

variable {V : Type*} {G : SimpleGraph V}

/-- Bundled-orientation forcing propagation: if `ρ₁, ρ₂ : G.TransitiveOrientation` and
`G.SameEdgeClass e f`, then `ρ₁.toDigraph` and `ρ₂.toDigraph` agree on `e` iff they agree on `f`. -/
theorem TransitiveOrientation.agreesOnEdge_iff_of_sameEdgeClass
    (ρ₁ ρ₂ : G.TransitiveOrientation) {e f : G.edgeSet} (hef : G.SameEdgeClass e f) :
    ρ₁.toDigraph.AgreesOnEdge ρ₂.toDigraph e.val ↔
      ρ₁.toDigraph.AgreesOnEdge ρ₂.toDigraph f.val :=
  Digraph.IsTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass
    ρ₁.isTransitiveOrientationOf ρ₂.isTransitiveOrientationOf hef

/-- If all edges of `G` belong to the same edge class, then any two transitive orientations of `G`
are either equal or reversals of each other. -/
theorem TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f) (ρ₁ ρ₂ : G.TransitiveOrientation) :
    ρ₂ = ρ₁ ∨ ρ₂ = ρ₁.reverse := by
  rcases Digraph.IsTransitiveOrientationOf.eq_or_eq_reverse_of_forall_sameEdgeClass hall
    ρ₁.isTransitiveOrientationOf ρ₂.isTransitiveOrientationOf with h | h
  · exact Or.inl (TransitiveOrientation.toDigraph_injective h)
  · exact Or.inr (TransitiveOrientation.toDigraph_injective h)

/-- If all edges of `G` lie in a single edge class, then `G` has finitely many (at most two)
transitive orientations. -/
theorem finite_transitiveOrientation_of_forall_sameEdgeClass
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f) : Finite G.TransitiveOrientation := by
  by_cases hne : Nonempty G.TransitiveOrientation
  · obtain ⟨ρ₀⟩ := hne
    let f : Bool → G.TransitiveOrientation := fun b ↦ if b then ρ₀ else ρ₀.reverse
    have hsurj : Surjective f := by
      intro ρ
      rcases TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass hall ρ₀ ρ with
        rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    exact Finite.of_surjective f hsurj
  · have _ : IsEmpty G.TransitiveOrientation := not_nonempty_iff.mp hne
    infer_instance

/-- If all edges of `G` lie in a single edge class, then `Nat.card G.TransitiveOrientation ≤ 2`. -/
theorem card_transitiveOrientation_le_two_of_forall_sameEdgeClass
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f) :
    Nat.card G.TransitiveOrientation ≤ 2 := by
  by_cases hne : Nonempty G.TransitiveOrientation
  · obtain ⟨ρ₀⟩ := hne
    let f : Bool → G.TransitiveOrientation := fun b ↦ if b then ρ₀ else ρ₀.reverse
    have hsurj : Surjective f := by
      intro ρ
      rcases TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass hall ρ₀ ρ with
        rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    have _ : Finite G.TransitiveOrientation :=
      finite_transitiveOrientation_of_forall_sameEdgeClass hall
    exact (Nat.card_le_card_of_surjective f hsurj).trans (by simp)
  · have _ : IsEmpty G.TransitiveOrientation := not_nonempty_iff.mp hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le 2

/-- If all edges of `G` lie in a single edge class, `G ≠ ⊥`, and `G` admits a transitive
orientation, then `G` has precisely two transitive orientations. -/
theorem card_transitiveOrientation_eq_two_of_forall_sameEdgeClass
    (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f) (hG : G ≠ ⊥)
    (ρ₀ : G.TransitiveOrientation) :
    Nat.card G.TransitiveOrientation = 2 := by
  let f : Bool → G.TransitiveOrientation := fun b ↦ if b then ρ₀ else ρ₀.reverse
  have hbij : Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ρ ↦ ?_⟩
    · cases a <;> cases b
      · rfl
      · exact absurd hab (ρ₀.reverse_ne_self_of_ne_bot hG)
      · exact absurd hab.symm (ρ₀.reverse_ne_self_of_ne_bot hG)
      · rfl
    · rcases TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass hall ρ₀ ρ with
        rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (by simp)

end SingleEdgeClassUniqueness

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` (`K₃`) is a comparability graph (equal to
`Order.comparabilityGraph (Fin 3)`), hence admits at least one transitive orientation. -/
theorem isComparabilityGraph_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsComparabilityGraph := by
  have hcomp : Order.comparabilityGraph (Fin 3) = ⊤ := by
    ext x y
    simp only [Order.comparabilityGraph_adj, top_adj]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  rw [← hcomp]
  exact Order.isComparabilityGraph_comparabilityGraph (Fin 3)

/-- Negative witness on `K₃`: `⊤ : SimpleGraph (Fin 3)` has distinct edge classes (no $P_3$
exists in a complete graph, so `s(0, 1)` and `s(1, 2)` are not in the same edge class). -/
theorem not_sameEdgeClass_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).SameEdgeClass
      ⟨s(0, 1), by decide⟩ ⟨s(1, 2), by decide⟩ := by
  have hforcing : ∀ e f : (⊤ : SimpleGraph (Fin 3)).edgeSet,
      (⊤ : SimpleGraph (Fin 3)).ForcingAdj e f → e = f := by
    intro e f hef
    rcases hef with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩
    · rfl
    · rcases eq_or_ne a c with rfl | hne
      · exact Subtype.ext (he.trans (hf.trans Sym2.eq_swap).symm)
      · exact (hac hne).elim
  have hall : ∀ e f : (⊤ : SimpleGraph (Fin 3)).edgeSet,
      (⊤ : SimpleGraph (Fin 3)).SameEdgeClass e f → e = f := by
    intro e f hsame
    rw [sameEdgeClass_iff_reflTransGen] at hsame
    induction hsame with
    | refl => rfl
    | @tail y z _ hyz ih => exact ih.trans (hforcing y z hyz)
  intro hsame
  have h01 : (s(0, 1) : Sym2 (Fin 3)) = s(1, 2) := congrArg Subtype.val (hall _ _ hsame)
  exact absurd h01 (by decide)

/-- Positive witness on `P₄`: `pathGraph 4` is a comparability graph (admitting the alternating
transitive orientation `0 → 1 ← 2 → 3`). -/
theorem isComparabilityGraph_pathGraph_four :
    (pathGraph 4).IsComparabilityGraph := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩
  refine isComparabilityGraph_iff.mpr ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      fin_cases u <;> fin_cases v <;> decide
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      fin_cases u <;> fin_cases v <;> decide
  · rw [Digraph.isTransitive_iff]
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [D]

/-- Exact orientation count witness on `P₄`: all edges of `pathGraph 4` belong to a single edge
class and `Nat.card (pathGraph 4).TransitiveOrientation = 2`. -/
theorem card_transitiveOrientation_pathGraph_four :
    Nat.card (pathGraph 4).TransitiveOrientation = 2 := by
  let e₀₁ : (pathGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁₂ : (pathGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
  let e₂₃ : (pathGraph 4).edgeSet := ⟨s(2, 3), by decide⟩
  have h₀₁₂ : (pathGraph 4).ForcingAdj e₀₁ e₁₂ :=
    forcingAdj_of_p3 (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h₁₂₃ : (pathGraph 4).ForcingAdj e₁₂ e₂₃ :=
    forcingAdj_of_p3 (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
  have hall_e₀₁ : ∀ e : (pathGraph 4).edgeSet, (pathGraph 4).SameEdgeClass e₀₁ e := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : (pathGraph 4).Adj u v := he
    have hor : s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := by
      revert huv; fin_cases u <;> fin_cases v <;> decide
    rcases hor with h | h | h
    · rw [show (⟨s(u, v), he⟩ : (pathGraph 4).edgeSet) = e₀₁ from Subtype.ext h]
    · rw [show (⟨s(u, v), he⟩ : (pathGraph 4).edgeSet) = e₁₂ from Subtype.ext h]
      exact h₀₁₂.sameEdgeClass
    · rw [show (⟨s(u, v), he⟩ : (pathGraph 4).edgeSet) = e₂₃ from Subtype.ext h]
      exact sameEdgeClass_trans h₀₁₂.sameEdgeClass h₁₂₃.sameEdgeClass
  have hall : ∀ e f : (pathGraph 4).edgeSet, (pathGraph 4).SameEdgeClass e f :=
    fun e f ↦ sameEdgeClass_trans (sameEdgeClass_symm (hall_e₀₁ e)) (hall_e₀₁ f)
  have hne : (pathGraph 4) ≠ ⊥ := by
    intro h
    have h01 : (pathGraph 4).Adj 0 1 := by decide
    rw [h] at h01
    exact h01
  obtain ⟨ρ⟩ := isComparabilityGraph_pathGraph_four
  exact card_transitiveOrientation_eq_two_of_forall_sameEdgeClass hall hne ρ

/-- Negative witness: `cycleGraph 5` (`C₅`) is not a comparability graph (every transitive
orientation would force alternating arc directions around an odd 5-cycle). -/
theorem not_isComparabilityGraph_cycleGraph_five :
    ¬ (cycleGraph 5).IsComparabilityGraph := by
  rintro ⟨ρ⟩
  have hD := ρ.isTransitiveOrientationOf
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h23 : (cycleGraph 5).Adj 2 3 := by decide
  have h34 : (cycleGraph 5).Adj 3 4 := by decide
  have h40 : (cycleGraph 5).Adj 4 0 := by decide
  have h02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
  have h13 : ¬ (cycleGraph 5).Adj 1 3 := by decide
  have h24 : ¬ (cycleGraph 5).Adj 2 4 := by decide
  have h30 : ¬ (cycleGraph 5).Adj 3 0 := by decide
  have h41 : ¬ (cycleGraph 5).Adj 4 1 := by decide
  have p1 : ρ.toDigraph.Adj 0 1 ↔ ρ.toDigraph.Adj 2 1 :=
    Digraph.IsTransitiveOrientationOf.adj_iff_of_p3 hD h01 h12 h02
  have p2 : ρ.toDigraph.Adj 1 2 ↔ ρ.toDigraph.Adj 3 2 :=
    Digraph.IsTransitiveOrientationOf.adj_iff_of_p3 hD h12 h23 h13
  have p3 : ρ.toDigraph.Adj 2 3 ↔ ρ.toDigraph.Adj 4 3 :=
    Digraph.IsTransitiveOrientationOf.adj_iff_of_p3 hD h23 h34 h24
  have p4 : ρ.toDigraph.Adj 3 4 ↔ ρ.toDigraph.Adj 0 4 :=
    Digraph.IsTransitiveOrientationOf.adj_iff_of_p3 hD h34 h40 h30
  have p5 : ρ.toDigraph.Adj 4 0 ↔ ρ.toDigraph.Adj 1 0 :=
    Digraph.IsTransitiveOrientationOf.adj_iff_of_p3 hD h40 h01 h41
  have s01 : ρ.toDigraph.Adj 1 0 ↔ ¬ ρ.toDigraph.Adj 0 1 :=
    ⟨ρ.not_adj_symm, fun hn ↦ (hD.1.adj_or_adj_of_adj h01).resolve_left hn⟩
  have s12 : ρ.toDigraph.Adj 2 1 ↔ ¬ ρ.toDigraph.Adj 1 2 :=
    ⟨ρ.not_adj_symm, fun hn ↦ (hD.1.adj_or_adj_of_adj h12).resolve_left hn⟩
  have s23 : ρ.toDigraph.Adj 3 2 ↔ ¬ ρ.toDigraph.Adj 2 3 :=
    ⟨ρ.not_adj_symm, fun hn ↦ (hD.1.adj_or_adj_of_adj h23).resolve_left hn⟩
  have s34 : ρ.toDigraph.Adj 4 3 ↔ ¬ ρ.toDigraph.Adj 3 4 :=
    ⟨ρ.not_adj_symm, fun hn ↦ (hD.1.adj_or_adj_of_adj h34).resolve_left hn⟩
  have s40 : ρ.toDigraph.Adj 0 4 ↔ ¬ ρ.toDigraph.Adj 4 0 :=
    ⟨ρ.not_adj_symm, fun hn ↦ (hD.1.adj_or_adj_of_adj h40).resolve_left hn⟩
  by_cases h : ρ.toDigraph.Adj 0 1
  · have h12' : ¬ ρ.toDigraph.Adj 1 2 := s12.mp (p1.mp h)
    have h32' : ¬ ρ.toDigraph.Adj 3 2 := fun h32 ↦ h12' (p2.mpr h32)
    have h23' : ρ.toDigraph.Adj 2 3 := (hD.1.adj_or_adj_of_adj h23).resolve_right h32'
    have h43' : ρ.toDigraph.Adj 4 3 := p3.mp h23'
    have h34' : ¬ ρ.toDigraph.Adj 3 4 := s34.mp h43'
    have h04' : ¬ ρ.toDigraph.Adj 0 4 := fun h04 ↦ h34' (p4.mpr h04)
    have h40' : ρ.toDigraph.Adj 4 0 := (hD.1.adj_or_adj_of_adj h40).resolve_right h04'
    have h10' : ρ.toDigraph.Adj 1 0 := p5.mp h40'
    exact ρ.not_adj_symm h h10'
  · have h21' : ¬ ρ.toDigraph.Adj 2 1 := fun h21 ↦ h (p1.mpr h21)
    have h12' : ρ.toDigraph.Adj 1 2 := (hD.1.adj_or_adj_of_adj h12).resolve_right h21'
    have h32' : ρ.toDigraph.Adj 3 2 := p2.mp h12'
    have h23' : ¬ ρ.toDigraph.Adj 2 3 := s23.mp h32'
    have h43' : ¬ ρ.toDigraph.Adj 4 3 := fun h43 ↦ h23' (p3.mpr h43)
    have h34' : ρ.toDigraph.Adj 3 4 := (hD.1.adj_or_adj_of_adj h34).resolve_right h43'
    have h04' : ρ.toDigraph.Adj 0 4 := p4.mp h34'
    have h40' : ¬ ρ.toDigraph.Adj 4 0 := s40.mp h04'
    have h10' : ¬ ρ.toDigraph.Adj 1 0 := fun h10 ↦ h40' (p5.mpr h10)
    exact h10' ((hD.1.adj_or_adj_of_adj h01).resolve_left h)

end Witnesses

end SimpleGraph
