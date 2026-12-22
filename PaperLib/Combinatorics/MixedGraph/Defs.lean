module

public import PaperLib.Combinatorics.MixedGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Mixed Graphs: Adjacency, Chromatic Number, Heads/Tails, and Boundary Regimes

This module extends the canonical mixed-graph carrier `MixedGraph V` from
`PaperLib.Combinatorics.MixedGraph.Basic` (`digon : SimpleGraph V` and `arc : V → V → Prop`) with
additional structural predicates, boundary-regime theorems, and finite count/degree bounds:

1. **Extensionality, mutual exclusivity, and induced compatibility**:
   adjacency extensionality (`MixedGraph.ext_adj`), pairwise mutual exclusivity of
   `X.digon.Adj u v`, `X.arc u v`, and `X.arc v u` (`MixedGraph.adj_trichotomy_exclusive`),
   edge-disjointness of `X.digon` and `(Digraph.mk X.arc).toSimpleGraphInclusive`, and induced
   compatibility lemmas (`MixedGraph.induce_bot`, `MixedGraph.induce_ofSimpleGraph`,
   `MixedGraph.induce_ofOrientedDigraph`).
2. **Symmetric adjacency, chromatic number, and head/tail predicates**:
   `MixedGraph.Adj`, `MixedGraph.chromaticNumber`, `MixedGraph.IsHead`, and `MixedGraph.IsTail`,
   with compatibility laws for `⊥`, `MixedGraph.ofSimpleGraph`, `MixedGraph.ofOrientedDigraph`,
   `MixedGraph.reverse`, and `MixedGraph.induce`.
3. **Boundary regimes and finite count/degree characterizations**:
   uniqueness `Unique (MixedGraph V)` on subsingleton vertex types
   (`MixedGraph.eq_bot_of_subsingleton`), `Nontrivial (MixedGraph V)` on nontrivial vertex types
   (`MixedGraph.exists_three_pairwise_ne`), and zero/positivity/upper-bound characterizations for
   `MixedGraph.digonCount`, `MixedGraph.arcCount`, `MixedGraph.edgeCount`,
   `MixedGraph.digonDegree`, `MixedGraph.outArcDegree`, and `MixedGraph.inArcDegree`.

## Main declarations

- `MixedGraph.ext_adj`, `MixedGraph.adj_trichotomy_exclusive`,
  `MixedGraph.disjoint_digon_toSimpleGraphInclusive`, `MixedGraph.isOrientationOf_arc`
- `MixedGraph.Adj`, `MixedGraph.chromaticNumber`, `MixedGraph.IsHead`, `MixedGraph.IsTail`
- `MixedGraph.eq_bot_of_subsingleton`, `MixedGraph.exists_three_pairwise_ne`
- `MixedGraph.digonCount_eq_zero_iff`, `MixedGraph.arcCount_eq_zero_iff`,
  `MixedGraph.edgeCount_eq_zero_iff`, `MixedGraph.edgeCount_le_choose_two`,
  `MixedGraph.outArcDegree_pos_iff_isTail`, `MixedGraph.inArcDegree_pos_iff_isHead`,
  `MixedGraph.digonDegree_pos_iff`

## References

* Nitya Mani, Edward Yu, *Tur\'an Problems for Mixed Graphs*, arXiv:2210.12888 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace MixedGraph

section ExtAndExclusivity
variable {V : Type*}

/-- Two mixed graphs on `V` are equal if and only if they have the same digon edges and the same
oriented arcs. -/
theorem ext_adj {X₁ X₂ : MixedGraph V} :
    X₁ = X₂ ↔
      (∀ u v, X₁.digon.Adj u v ↔ X₂.digon.Adj u v) ∧
        (∀ u v, X₁.arc u v ↔ X₂.arc u v) := by
  refine ⟨by rintro rfl; simp, fun ⟨hd, ha⟩ ↦ ?_⟩
  ext u v
  · exact hd u v
  · exact ha u v

/-- Pairwise mutual exclusivity of `X.digon.Adj u v`, `X.arc u v`, and `X.arc v u` on any pair
of vertices `u, v : V`. -/
theorem adj_trichotomy_exclusive (X : MixedGraph V) (u v : V) :
    ¬ (X.digon.Adj u v ∧ X.arc u v) ∧
      ¬ (X.digon.Adj u v ∧ X.arc v u) ∧
      ¬ (X.arc u v ∧ X.arc v u) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ X.disjoint_digon_arc h₁ h₂,
    fun ⟨h₁, h₂⟩ ↦ X.disjoint_digon_arc_symm h₁ h₂,
    fun ⟨h₁, h₂⟩ ↦ X.arc_asymm h₁ h₂⟩

/-- The digon simple graph `X.digon` and the orientation-forgotten arc graph
`(Digraph.mk X.arc).toSimpleGraphInclusive` are edge-disjoint. -/
theorem disjoint_digon_toSimpleGraphInclusive (X : MixedGraph V) :
    Disjoint X.digon (Digraph.mk X.arc).toSimpleGraphInclusive := by
  rw [SimpleGraph.disjoint_left]
  intro u v huv harc
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at harc
  exact harc.2.elim (X.disjoint_digon_arc huv) (X.disjoint_digon_arc_symm huv)

/-- The arc digraph `Digraph.mk X.arc` of a mixed graph `X` is an orientation of its inclusive
underlying simple graph. -/
theorem isOrientationOf_arc (X : MixedGraph V) :
    (Digraph.mk X.arc).IsOrientationOf (Digraph.mk X.arc).toSimpleGraphInclusive :=
  Digraph.isOrientationOf_iff.mpr ⟨fun _ _ h ↦ X.arc_asymm h, rfl⟩

/-- `(Digraph.mk X.arc).toSimpleGraphInclusive` is a spanning subgraph of `X.underlyingGraph`. -/
theorem toSimpleGraphInclusive_arc_le_underlyingGraph (X : MixedGraph V) :
    (Digraph.mk X.arc).toSimpleGraphInclusive ≤ X.underlyingGraph := by
  intro u v huv
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
  exact (X.underlyingGraph_adj u v).mpr (.inr huv.2)

/-- Arc reversal commutes with `MixedGraph.ofOrientedDigraph`. -/
@[simp] theorem reverse_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).reverse =
      ofOrientedDigraph D.reverse (Digraph.isOriented_reverse_iff.mpr hD) := rfl

/-- Digon adjacency in `X.induce S` is digon adjacency of the underlying vertices in `X`. -/
theorem induce_digon_adj (X : MixedGraph V) (S : Set V) (u v : S) :
    (X.induce S).digon.Adj u v ↔ X.digon.Adj u.val v.val := .rfl

/-- Inducing `(⊥ : MixedGraph V)` on `S` yields `(⊥ : MixedGraph S)`. -/
@[simp] theorem induce_bot (S : Set V) : (⊥ : MixedGraph V).induce S = ⊥ := by
  ext <;> simp

/-- Inducing `MixedGraph.ofSimpleGraph G` on `S` commutes with `SimpleGraph.induce`. -/
@[simp] theorem induce_ofSimpleGraph (G : SimpleGraph V) (S : Set V) :
    (ofSimpleGraph G).induce S = ofSimpleGraph (G.induce S) := by
  ext <;> simp

/-- Inducing `MixedGraph.ofOrientedDigraph D hD` on `S` commutes with `Digraph.induce`. -/
@[simp] theorem induce_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (S : Set V) :
    (ofOrientedDigraph D hD).induce S = ofOrientedDigraph (D.induce S) (hD.induce S) := by
  ext <;> simp

end ExtAndExclusivity

section AdjacencyAndChromaticNumber
variable {V : Type*}

/-- Two vertices `u` and `v` are adjacent in a mixed graph `X` if they are adjacent in its
underlying simple graph `X.underlyingGraph`. -/
@[expose] def Adj (X : MixedGraph V) (u v : V) : Prop :=
  X.underlyingGraph.Adj u v

/-- Definitional unfolding of `MixedGraph.Adj`. -/
lemma adj_def (X : MixedGraph V) (u v : V) : X.Adj u v = X.underlyingGraph.Adj u v := rfl

/-- Adjacency in `X` unfolds to `X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u`. -/
@[grind =] theorem adj_iff (X : MixedGraph V) (u v : V) :
    X.Adj u v ↔ X.digon.Adj u v ∨ X.arc u v ∨ X.arc v u :=
  X.underlyingGraph_adj u v

/-- Adjacency in `X` is equivalent to adjacency in `X.underlyingGraph`. -/
theorem adj_iff_underlyingGraph_adj (X : MixedGraph V) (u v : V) :
    X.Adj u v ↔ X.underlyingGraph.Adj u v := .rfl

/-- A digon edge in `X` gives adjacency in `X`. -/
theorem Adj.of_digon {X : MixedGraph V} {u v : V} (h : X.digon.Adj u v) : X.Adj u v :=
  (X.adj_iff u v).mpr (.inl h)

/-- An oriented arc `(u, v)` in `X` gives adjacency between `u` and `v` in `X`. -/
theorem Adj.of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) : X.Adj u v :=
  (X.adj_iff u v).mpr (.inr (.inl h))

/-- A reverse oriented arc `(v, u)` in `X` gives adjacency between `u` and `v` in `X`. -/
theorem Adj.of_arc_symm {X : MixedGraph V} {u v : V} (h : X.arc v u) : X.Adj u v :=
  (X.adj_iff u v).mpr (.inr (.inr h))

/-- Adjacency in a mixed graph is symmetric. -/
theorem adj_symm (X : MixedGraph V) {u v : V} (h : X.Adj u v) : X.Adj v u :=
  SimpleGraph.Adj.symm h

/-- Symmetry of mixed-graph adjacency as an equivalence. -/
theorem adj_comm (X : MixedGraph V) (u v : V) : X.Adj u v ↔ X.Adj v u :=
  X.underlyingGraph.adj_comm u v

/-- Mixed-graph adjacency is irreflexive. -/
@[simp] theorem adj_loopless (X : MixedGraph V) (v : V) : ¬ X.Adj v v :=
  X.underlyingGraph.loopless.irrefl v

/-- Adjacent vertices in a mixed graph are distinct. -/
theorem ne_of_adj (X : MixedGraph V) {u v : V} (h : X.Adj u v) : u ≠ v :=
  X.underlyingGraph.ne_of_adj h

/-- No two vertices are adjacent in `(⊥ : MixedGraph V)`. -/
@[simp] theorem not_adj_bot (u v : V) : ¬ (⊥ : MixedGraph V).Adj u v := by simp [adj_def]

/-- Adjacency in `MixedGraph.ofSimpleGraph G` coincides with adjacency in `G`. -/
@[simp] theorem adj_ofSimpleGraph (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := by simp [adj_def]

/-- Adjacency in `MixedGraph.ofOrientedDigraph D hD` holds iff `D.Adj u v ∨ D.Adj v u`. -/
@[simp] theorem adj_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (u v : V) :
    (ofOrientedDigraph D hD).Adj u v ↔ D.Adj u v ∨ D.Adj v u := by simp [adj_iff]

/-- Arc reversal preserves mixed-graph adjacency. -/
@[simp] theorem adj_reverse (X : MixedGraph V) (u v : V) :
    X.reverse.Adj u v ↔ X.Adj u v := by simp [adj_def]

/-- Mixed-graph adjacency in `X.induce S` coincides with mixed-graph adjacency in `X`. -/
@[simp] theorem induce_adj (X : MixedGraph V) (S : Set V) (u v : S) :
    (X.induce S).Adj u v ↔ X.Adj u.val v.val := by simp [adj_iff]

/-- The chromatic number of a mixed graph `X`, defined as the chromatic number of its underlying
simple graph `X.underlyingGraph` in `ℕ∞`. -/
@[expose] noncomputable def chromaticNumber (X : MixedGraph V) : ℕ∞ :=
  X.underlyingGraph.chromaticNumber

/-- Definitional unfolding of `MixedGraph.chromaticNumber`. -/
lemma chromaticNumber_def (X : MixedGraph V) :
    X.chromaticNumber = X.underlyingGraph.chromaticNumber := rfl

/-- On a nonempty vertex type `V`, the empty mixed graph `⊥` has chromatic number `1`. -/
@[simp] theorem chromaticNumber_bot [Nonempty V] : (⊥ : MixedGraph V).chromaticNumber = 1 := by
  simp [chromaticNumber_def, SimpleGraph.chromaticNumber_bot]

/-- On an empty vertex type `V`, every mixed graph has chromatic number `0`. -/
@[simp] theorem chromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (X : MixedGraph V) :
    X.chromaticNumber = 0 :=
  X.underlyingGraph.chromaticNumber_eq_zero_of_isEmpty

/-- A mixed graph has chromatic number `0` if and only if its vertex type is empty. -/
theorem chromaticNumber_eq_zero_iff (X : MixedGraph V) :
    X.chromaticNumber = 0 ↔ IsEmpty V :=
  X.underlyingGraph.chromaticNumber_eq_zero_iff

/-- `MixedGraph.ofSimpleGraph` preserves the chromatic number. -/
@[simp] theorem chromaticNumber_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).chromaticNumber = G.chromaticNumber := by simp [chromaticNumber_def]

/-- The chromatic number of `MixedGraph.ofOrientedDigraph D hD` equals that of
`D.toSimpleGraphInclusive`. -/
@[simp] theorem chromaticNumber_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).chromaticNumber = D.toSimpleGraphInclusive.chromaticNumber := by
  simp [chromaticNumber_def]

/-- Arc reversal preserves the chromatic number of a mixed graph. -/
@[simp] theorem chromaticNumber_reverse (X : MixedGraph V) :
    X.reverse.chromaticNumber = X.chromaticNumber := by simp [chromaticNumber_def]

end AdjacencyAndChromaticNumber

section HeadsAndTails
variable {V : Type*}

/-- A vertex `v` is a head vertex of a mixed graph `X` if at least one oriented arc enters `v`. -/
@[expose] def IsHead (X : MixedGraph V) (v : V) : Prop :=
  ∃ u, X.arc u v

/-- Definitional unfolding of `MixedGraph.IsHead`. -/
lemma isHead_def (X : MixedGraph V) (v : V) : X.IsHead v = ∃ u, X.arc u v := rfl

/-- `v` is a head vertex of `X` if and only if there exists `u` with `X.arc u v`. -/
@[grind =] theorem isHead_iff {X : MixedGraph V} {v : V} :
    X.IsHead v ↔ ∃ u, X.arc u v := .rfl

/-- A vertex `v` is a tail vertex of a mixed graph `X` if at least one oriented arc leaves `v`. -/
@[expose] def IsTail (X : MixedGraph V) (v : V) : Prop :=
  ∃ w, X.arc v w

/-- Definitional unfolding of `MixedGraph.IsTail`. -/
lemma isTail_def (X : MixedGraph V) (v : V) : X.IsTail v = ∃ w, X.arc v w := rfl

/-- `v` is a tail vertex of `X` if and only if there exists `w` with `X.arc v w`. -/
@[grind =] theorem isTail_iff {X : MixedGraph V} {v : V} :
    X.IsTail v ↔ ∃ w, X.arc v w := .rfl

/-- Every oriented arc `(u, v)` witnesses that `v` is a head vertex of `X`. -/
theorem IsHead.of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) : X.IsHead v :=
  ⟨u, h⟩

/-- Every oriented arc `(u, v)` witnesses that `u` is a tail vertex of `X`. -/
theorem IsTail.of_arc {X : MixedGraph V} {u v : V} (h : X.arc u v) : X.IsTail u :=
  ⟨v, h⟩

/-- `(⊥ : MixedGraph V)` has no head vertices. -/
@[simp] theorem not_isHead_bot (v : V) : ¬ (⊥ : MixedGraph V).IsHead v := by simp [isHead_iff]

/-- `(⊥ : MixedGraph V)` has no tail vertices. -/
@[simp] theorem not_isTail_bot (v : V) : ¬ (⊥ : MixedGraph V).IsTail v := by simp [isTail_iff]

/-- A purely unoriented mixed graph `MixedGraph.ofSimpleGraph G` has no head vertices. -/
@[simp] theorem not_isHead_ofSimpleGraph (G : SimpleGraph V) (v : V) :
    ¬ (ofSimpleGraph G).IsHead v := by simp [isHead_iff]

/-- A purely unoriented mixed graph `MixedGraph.ofSimpleGraph G` has no tail vertices. -/
@[simp] theorem not_isTail_ofSimpleGraph (G : SimpleGraph V) (v : V) :
    ¬ (ofSimpleGraph G).IsTail v := by simp [isTail_iff]

/-- Head vertices of `MixedGraph.ofOrientedDigraph D hD` are vertices with an incoming arc in `D`.
-/
@[simp] theorem isHead_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofOrientedDigraph D hD).IsHead v ↔ ∃ u, D.Adj u v := .rfl

/-- Tail vertices of `MixedGraph.ofOrientedDigraph D hD` are vertices with an outgoing arc in `D`.
-/
@[simp] theorem isTail_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofOrientedDigraph D hD).IsTail v ↔ ∃ w, D.Adj v w := .rfl

/-- Arc reversal exchanges head vertices with tail vertices (`X.reverse.IsHead v ↔ X.IsTail v`). -/
@[simp] theorem isHead_reverse (X : MixedGraph V) (v : V) :
    X.reverse.IsHead v ↔ X.IsTail v := .rfl

/-- Arc reversal exchanges tail vertices with head vertices (`X.reverse.IsTail v ↔ X.IsHead v`). -/
@[simp] theorem isTail_reverse (X : MixedGraph V) (v : V) :
    X.reverse.IsTail v ↔ X.IsHead v := .rfl

end HeadsAndTails

section BoundaryAndWitnesses
variable {V : Type*}

/-- On a subsingleton vertex type `V` (empty or a singleton), every mixed graph equals `⊥`. -/
theorem eq_bot_of_subsingleton [Subsingleton V] (X : MixedGraph V) : X = ⊥ := by
  ext u v
  · simp [Subsingleton.elim u v]
  · simp [Subsingleton.elim u v]

/-- `(⊥ : MixedGraph V)` is the unique mixed graph on any subsingleton vertex type `V`. -/
instance instUniqueOfSubsingleton [Subsingleton V] : Unique (MixedGraph V) where
  default := ⊥
  uniq := eq_bot_of_subsingleton

/-- On any nontrivial vertex type `V`, there exist at least three pairwise distinct mixed graphs
(`⊥`, a single digon, and a single oriented arc) supported on a pair of distinct vertices. -/
theorem exists_three_pairwise_ne [Nontrivial V] :
    ∃ (u v : V) (X₀ X₁ X₂ : MixedGraph V),
      u ≠ v ∧ X₀ ≠ X₁ ∧ X₀ ≠ X₂ ∧ X₁ ≠ X₂ ∧
        X₀ = ⊥ ∧
        (X₁.digon.Adj u v ∧ ∀ x y, ¬ X₁.arc x y) ∧
        (X₂.digon = ⊥ ∧ X₂.arc u v) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  let X₁ : MixedGraph V := ofSimpleGraph (SimpleGraph.edge u v)
  have hor : (⟨fun x y ↦ x = u ∧ y = v⟩ : Digraph V).IsOriented := by
    rw [Digraph.isOriented_iff]
    rintro x y ⟨rfl, rfl⟩ ⟨hyu, _⟩
    exact hne hyu.symm
  let X₂ : MixedGraph V := ofOrientedDigraph ⟨fun x y ↦ x = u ∧ y = v⟩ hor
  have hd₁ : X₁.digon.Adj u v := by simp [X₁, SimpleGraph.edge_adj, hne]
  have ha₂ : X₂.arc u v := ⟨rfl, rfl⟩
  refine ⟨u, v, ⊥, X₁, X₂, hne, ?_, ?_, ?_, rfl, ⟨hd₁, fun _ _ h ↦ h⟩, ⟨rfl, ha₂⟩⟩
  · intro h; exact (h ▸ hd₁ : (⊥ : MixedGraph V).digon.Adj u v)
  · intro h; exact (h ▸ ha₂ : (⊥ : MixedGraph V).arc u v)
  · intro h; exact (h ▸ ha₂ : X₁.arc u v)

/-- `MixedGraph V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (MixedGraph V) := by
  obtain ⟨_, _, X₀, X₁, _, _, h01, _⟩ := exists_three_pairwise_ne (V := V)
  exact ⟨⟨X₀, X₁, h01⟩⟩

-- Non-vacuity witness on `Fin 2` for distinct mixed graphs and `IsHead` / `IsTail`.
private theorem exists_fin_two_witnesses :
    ∃ X₀ X₁ X₂ : MixedGraph (Fin 2),
      X₀ ≠ X₁ ∧ X₀ ≠ X₂ ∧ X₁ ≠ X₂ ∧
        X₁.digon.Adj 0 1 ∧ ¬ X₁.IsHead 0 ∧ ¬ X₁.IsTail 0 ∧
        X₂.arc 0 1 ∧ X₂.IsTail 0 ∧ ¬ X₂.IsHead 0 ∧ X₂.IsHead 1 ∧ ¬ X₂.IsTail 1 := by
  have hor : (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).IsOriented := by
    rw [Digraph.isOriented_iff]
    rintro u v ⟨rfl, rfl⟩ ⟨h10, _⟩
    exact Fin.zero_ne_one h10.symm
  let X₁ : MixedGraph (Fin 2) := ofSimpleGraph ⊤
  let X₂ : MixedGraph (Fin 2) := ofOrientedDigraph ⟨fun u v ↦ u = 0 ∧ v = 1⟩ hor
  have hd₁ : X₁.digon.Adj 0 1 := Fin.zero_ne_one
  have ha₂ : X₂.arc 0 1 := ⟨rfl, rfl⟩
  refine ⟨⊥, X₁, X₂, ?_, ?_, ?_, hd₁, by simp [X₁], by simp [X₁], ha₂, ⟨1, ha₂⟩,
    ?_, ⟨0, ha₂⟩, ?_⟩
  · intro h; exact (h ▸ hd₁ : (⊥ : MixedGraph (Fin 2)).digon.Adj 0 1)
  · intro h; exact (h ▸ ha₂ : (⊥ : MixedGraph (Fin 2)).arc 0 1)
  · intro h; exact (h ▸ ha₂ : X₁.arc 0 1)
  · rintro ⟨u, -, h01⟩; exact Fin.zero_ne_one h01
  · rintro ⟨w, h10, -⟩; exact Fin.zero_ne_one h10.symm

end BoundaryAndWitnesses

section FiniteCountAndDegreeBounds
variable {V : Type*} [Fintype V]

/-- Every vertex has outgoing arc degree `0` in `(⊥ : MixedGraph V)`. -/
@[simp] theorem outArcDegree_bot (v : V) : (⊥ : MixedGraph V).outArcDegree v = 0 := by
  simp [outArcDegree_def]

/-- Every vertex has incoming arc degree `0` in `(⊥ : MixedGraph V)`. -/
@[simp] theorem inArcDegree_bot (v : V) : (⊥ : MixedGraph V).inArcDegree v = 0 := by
  simp [inArcDegree_def]

/-- Every vertex has digon degree `0` in `(⊥ : MixedGraph V)`. -/
@[simp] theorem digonDegree_bot (v : V) : (⊥ : MixedGraph V).digonDegree v = 0 := by
  simp [digonDegree_def]

/-- Every vertex has outgoing arc degree `0` in `MixedGraph.ofSimpleGraph G`. -/
@[simp] theorem outArcDegree_ofSimpleGraph (G : SimpleGraph V) (v : V) :
    (ofSimpleGraph G).outArcDegree v = 0 := by
  simp [outArcDegree_def]

/-- Every vertex has incoming arc degree `0` in `MixedGraph.ofSimpleGraph G`. -/
@[simp] theorem inArcDegree_ofSimpleGraph (G : SimpleGraph V) (v : V) :
    (ofSimpleGraph G).inArcDegree v = 0 := by
  simp [inArcDegree_def]

/-- On `ofSimpleGraph G`, `digonDegree` coincides with `SimpleGraph.degree`. -/
@[simp] theorem digonDegree_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).digonDegree v = G.degree v := rfl

/-- `MixedGraph.ofOrientedDigraph D hD` has `0` digons. -/
@[simp] theorem digonCount_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofOrientedDigraph D hD).digonCount = 0 := by
  rw [digonCount_def, digonFinset_def, Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty,
    ofOrientedDigraph_digon]

/-- The oriented arc count of `MixedGraph.ofOrientedDigraph D hD` equals `D.arcCount`. -/
@[simp] theorem arcCount_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented)
    [DecidableRel D.Adj] :
    (ofOrientedDigraph D hD).arcCount = D.arcCount := by
  rw [arcCount_def, arcFinset_def, D.arcCount_eq_card_filter]; rfl

/-- The total edge count of `MixedGraph.ofOrientedDigraph D hD` equals `D.arcCount`. -/
@[simp] theorem edgeCount_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented)
    [DecidableRel D.Adj] :
    (ofOrientedDigraph D hD).edgeCount = D.arcCount := by
  rw [← digonCount_add_arcCount_eq_edgeCount, digonCount_ofOrientedDigraph, zero_add,
    arcCount_ofOrientedDigraph]

/-- Every vertex has digon degree `0` in `MixedGraph.ofOrientedDigraph D hD`. -/
@[simp] theorem digonDegree_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofOrientedDigraph D hD).digonDegree v = 0 := by
  rw [digonDegree_def, ← SimpleGraph.ncard_neighborSet, ofOrientedDigraph_digon]; simp

/-- The outgoing arc degree of `v` in `ofOrientedDigraph D hD` equals `D.outDegree v`. -/
@[simp] theorem outArcDegree_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented)
    [DecidableRel D.Adj] (v : V) :
    (ofOrientedDigraph D hD).outArcDegree v = D.outDegree v := by
  rw [outArcDegree_def, D.outDegree_eq_card_filter]; rfl

/-- The incoming arc degree of `v` in `ofOrientedDigraph D hD` equals `D.inDegree v`. -/
@[simp] theorem inArcDegree_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented)
    [DecidableRel D.Adj] (v : V) :
    (ofOrientedDigraph D hD).inArcDegree v = D.inDegree v := by
  rw [inArcDegree_def, D.inDegree_eq_card_filter]; rfl

/-- A finite mixed graph has `0` oriented arcs if and only if its arc relation is empty. -/
theorem arcCount_eq_zero_iff {X : MixedGraph V} [DecidableRel X.arc] :
    X.arcCount = 0 ↔ ∀ u v, ¬ X.arc u v := by
  simp [arcCount_def, arcFinset_def, Finset.filter_eq_empty_iff]

/-- A finite mixed graph has positive oriented arc count if and only if it contains at least one
oriented arc. -/
theorem arcCount_pos_iff {X : MixedGraph V} [DecidableRel X.arc] :
    0 < X.arcCount ↔ ∃ u v, X.arc u v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, arcCount_eq_zero_iff]
  push Not
  rfl

/-- A finite mixed graph has `0` digons if and only if its digon graph is `⊥`. -/
theorem digonCount_eq_zero_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] :
    X.digonCount = 0 ↔ X.digon = ⊥ := by
  rw [digonCount_def, digonFinset_def, Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]

/-- A finite mixed graph has positive digon count if and only if it contains at least one digon. -/
theorem digonCount_pos_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] :
    0 < X.digonCount ↔ ∃ u v, X.digon.Adj u v := by
  rw [digonCount_def, digonFinset_def, Finset.card_pos, SimpleGraph.edgeFinset_nonempty,
    ne_eq, SimpleGraph.eq_bot_iff_forall_not_adj]
  push Not
  rfl

/-- A finite mixed graph has `0` total edges if and only if it equals `⊥`. -/
theorem edgeCount_eq_zero_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.edgeCount = 0 ↔ X = ⊥ := by
  rw [← digonCount_add_arcCount_eq_edgeCount, Nat.add_eq_zero_iff, digonCount_eq_zero_iff,
    arcCount_eq_zero_iff]
  refine ⟨fun ⟨hd, ha⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext u v
  · simp [hd]
  · simp [ha u v]

/-- A finite mixed graph has positive total edge count if and only if some pair of vertices is
adjacent. -/
theorem edgeCount_pos_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    0 < X.edgeCount ↔ ∃ u v, X.Adj u v := by
  have hpos : 0 < X.edgeCount ↔ 0 < X.digonCount ∨ 0 < X.arcCount := by
    rw [← digonCount_add_arcCount_eq_edgeCount]; omega
  rw [hpos, digonCount_pos_iff, arcCount_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨u, v, huv⟩ ↦ ⟨u, v, .of_digon huv⟩)
      fun ⟨u, v, huv⟩ ↦ ⟨u, v, .of_arc huv⟩,
    fun ⟨u, v, h⟩ ↦ ((X.adj_iff u v).mp h).elim (fun huv ↦ .inl ⟨u, v, huv⟩)
      fun ha ↦ ha.elim (fun huv ↦ .inr ⟨u, v, huv⟩) fun hvu ↦ .inr ⟨v, u, hvu⟩⟩

/-- Every mixed graph on a finite vertex type `V` has at most `(Fintype.card V).choose 2` total
edges. -/
theorem edgeCount_le_choose_two (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.edgeCount ≤ (Fintype.card V).choose 2 := by
  rw [edgeCount_def]
  exact X.underlyingGraph.card_edgeFinset_le_card_choose_two

/-- The sum of digon and oriented arc counts of `X` is at most `(Fintype.card V).choose 2`. -/
theorem digonCount_add_arcCount_le_choose_two (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    X.digonCount + X.arcCount ≤ (Fintype.card V).choose 2 := by
  rw [digonCount_add_arcCount_eq_edgeCount]
  exact X.edgeCount_le_choose_two

/-- A vertex `v` in a finite mixed graph `X` has positive outgoing arc degree iff `X.IsTail v`. -/
theorem outArcDegree_pos_iff_isTail {X : MixedGraph V} [DecidableRel X.arc] {v : V} :
    0 < X.outArcDegree v ↔ X.IsTail v := by
  simp [outArcDegree_def, Finset.card_pos, Finset.Nonempty, isTail_iff]

/-- A vertex `v` has outgoing arc degree `0` iff it is not a tail vertex. -/
theorem outArcDegree_eq_zero_iff_not_isTail {X : MixedGraph V} [DecidableRel X.arc] {v : V} :
    X.outArcDegree v = 0 ↔ ¬ X.IsTail v := by
  rw [← outArcDegree_pos_iff_isTail]; omega

/-- A vertex `v` in a finite mixed graph `X` has positive incoming arc degree iff `X.IsHead v`. -/
theorem inArcDegree_pos_iff_isHead {X : MixedGraph V} [DecidableRel X.arc] {v : V} :
    0 < X.inArcDegree v ↔ X.IsHead v := by
  simp [inArcDegree_def, Finset.card_pos, Finset.Nonempty, isHead_iff]

/-- A vertex `v` has incoming arc degree `0` iff it is not a head vertex. -/
theorem inArcDegree_eq_zero_iff_not_isHead {X : MixedGraph V} [DecidableRel X.arc] {v : V} :
    X.inArcDegree v = 0 ↔ ¬ X.IsHead v := by
  rw [← inArcDegree_pos_iff_isHead]; omega

/-- A vertex `v` in a finite mixed graph `X` has positive digon degree iff it has at least one
digon neighbor. -/
theorem digonDegree_pos_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] {v : V} :
    0 < X.digonDegree v ↔ ∃ w, X.digon.Adj v w := by
  rw [digonDegree_def, ← X.digon.card_neighborFinset_eq_degree, Finset.card_pos]
  simp [Finset.Nonempty]

/-- A vertex `v` has digon degree `0` iff it has no digon neighbors. -/
theorem digonDegree_eq_zero_iff {X : MixedGraph V} [DecidableRel X.digon.Adj] {v : V} :
    X.digonDegree v = 0 ↔ ∀ w, ¬ X.digon.Adj v w := by
  simpa [digonDegree_pos_iff] using (show X.digonDegree v = 0 ↔ ¬ 0 < X.digonDegree v by omega)

end FiniteCountAndDegreeBounds

end MixedGraph
