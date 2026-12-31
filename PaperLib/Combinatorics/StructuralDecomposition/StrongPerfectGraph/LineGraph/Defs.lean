/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TypeStar

/-!
# Appearances of a graph as a line graph

Let `J` be a graph. An appearance of `J` in `G` is a bipartite subdivision `H` of `J` together with
a set `K` of vertices of `G` such that the line graph of `H` is isomorphic to the subgraph of `G`
induced on `K`. The vertices of the line graph are the edges of `H`, so the isomorphism matches
edges of `H` with vertices of `K`. This file defines appearances and degenerate appearances,
`J`-enlargements, attachments, and the sets of edges of `H` that saturate the line graph or are
local. A vertex outside `K` is major if the edges of `H` that match its neighbours saturate the line
graph.

## Main definitions

* `IsAttachment`: a vertex of `K` with a neighbour in `F`
* `attachments`: the set of attachments of `F` in `K`
* `IsAppearance`: an appearance of `J` in `G`
* `Appears`: `J` has an appearance in `G`
* `IsBranchVertexFourCycle`: a cycle of length four through all branch-vertices
* `DegenerateK4Appearance`: degenerate line graphs of subdivisions of `K₄`
* `DegenerateAppearance`: degenerate appearances
* `NondegenerateAppearance`: appearances that are not degenerate
* `NoNondegenerateK4Appearance`: graphs with no nondegenerate appearance of `K₄`
* `IsJEnlargement`: 3-connected graphs with a proper subdivision of `J` inside
* `HasNondegenerateEnlargement`: some `J`-enlargement has a nondegenerate appearance in `G`
* `EnlargementAppearsInEither`: some `J`-enlargement appears in `G` or in its complement
* `SaturatesLineGraph`: sets of edges that miss at most one edge at each branch-vertex
* `LocalForLineGraph`: sets of edges at one branch-vertex or on one branch
* `MajorForLineGraph`: major vertices for an appearance
* `rungUnion`: the union of the chosen rungs over all edges of `J`
* `edgeImage`: the vertices of `G` that an appearance gives to a set of edges of `H`
* `vertexStar`: the clique of the line graph formed by the edges at a vertex of `H`
* `edgePreimage`: the edges of `H` whose vertices lie in a set of vertices of `G`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertex `v` is an attachment of `F` in `K`: it lies in `K` and has a neighbour in `F`. -/
@[expose] def IsAttachment {V : Type*} (G : SimpleGraph V) (F K : Set V) (v : V) : Prop :=
  v ∈ K ∧ ∃ f ∈ F, G.Adj v f

/-- The set of attachments of `F` in `K`: the vertices of `K` with a neighbour in `F`. -/
@[expose] def attachments {V : Type*} (G : SimpleGraph V) (F K : Set V) : Set V :=
  {v : V | IsAttachment G F K v}

/-- The attachments of a single vertex are its neighbours. -/
theorem attachments_singleton {V : Type*} (G : SimpleGraph V) (y : V) (K : Set V) :
    attachments G {y} K = G.neighborSet y ∩ K := by
  ext v
  constructor
  · rintro ⟨hv, _, rfl, h⟩
    exact ⟨h.symm, hv⟩
  · exact fun h => ⟨h.2, y, rfl, h.1.symm⟩

/-- The pair `(H, K)` is an appearance of `J` in `G`: `H` is a bipartite subdivision of `J`, and the
line graph of `H` is isomorphic to the subgraph of `G` induced on `K`. -/
structure IsAppearance {V U W : Type*} (G : SimpleGraph V) (J : SimpleGraph U) (H : SimpleGraph W)
    (K : Set V) : Prop where
  /-- `H` is a bipartite subdivision of `J`. -/
  isBipartiteSubdivision : IsBipartiteSubdivision J H
  /-- The line graph of `H` is isomorphic to the subgraph of `G` induced on `K`. -/
  nonempty_iso : Nonempty (H.lineGraph ≃g G.induce K)

/-- The graph `J` appears in `G`: some bipartite subdivision of `J` on a finite vertex type gives an
appearance of `J` in `G`. -/
@[expose] def Appears {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V), IsAppearance G J H K

/-- The vertices `a`, `b`, `c`, `d` form, in this order, a cycle of length four in `H` that contains
every branch-vertex of `H`. -/
structure IsBranchVertexFourCycle {W : Type*} (H : SimpleGraph W) (a b c d : W) : Prop where
  /-- The four vertices are different. -/
  nodup : [a, b, c, d].Nodup
  /-- The vertices `a` and `b` are adjacent. -/
  adj_ab : H.Adj a b
  /-- The vertices `b` and `c` are adjacent. -/
  adj_bc : H.Adj b c
  /-- The vertices `c` and `d` are adjacent. -/
  adj_cd : H.Adj c d
  /-- The vertices `d` and `a` are adjacent. -/
  adj_da : H.Adj d a
  /-- Every branch-vertex of `H` is one of the four vertices. -/
  branchVertices_subset : branchVertices H ⊆ {a, b, c, d}

/-- If a graph has at least four branch-vertices and they all lie on a cycle of length four, then
they are exactly the vertices of the cycle. -/
theorem IsBranchVertexFourCycle.branchVertices_eq {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (h : IsBranchVertexFourCycle H a b c d) (h4 : 4 ≤ (branchVertices H).ncard) :
    branchVertices H = {a, b, c, d} := by
  refine Set.eq_of_subset_of_ncard_le h.branchVertices_subset (le_trans ?_ h4) (Set.toFinite _)
  grw [Set.ncard_insert_le, Set.ncard_insert_le, Set.ncard_insert_le, Set.ncard_singleton]

/-- For a bipartite subdivision `H` of `K₄`, the line graph of `H` is degenerate: some cycle of
length four in `H` contains every branch-vertex of `H`. -/
@[expose] def DegenerateK4Appearance {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ a b c d : W, IsBranchVertexFourCycle H a b c d

/-- The appearance given by `H` is degenerate. If `J` is isomorphic to `K₄`, this means that the
line graph of `H` is degenerate as for `K₄`. If `J` is not isomorphic to `K₄`, it means that `J` and
`H` are both isomorphic to `K₃,₃`. -/
@[expose] def DegenerateAppearance {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateK4Appearance H) ∨
  (¬ Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
    Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)))

/-- The appearance given by `H` is not degenerate. -/
@[expose]
def NondegenerateAppearance {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  ¬ DegenerateAppearance J H

/-- For `J = K₄`, a degenerate appearance is exactly a degenerate appearance of the special form
`DegenerateK4Appearance`. -/
theorem degenerateAppearance_K4_iff {W : Type*} {H : SimpleGraph W} :
    DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ↔ DegenerateK4Appearance H := by
  constructor
  · rintro (⟨-, h⟩ | ⟨hn, -, -⟩)
    · exact h
    · exact absurd ⟨SimpleGraph.Iso.refl⟩ hn
  · intro h
    exact Or.inl ⟨⟨SimpleGraph.Iso.refl⟩, h⟩

/-- For `J = K₄`, an appearance is nondegenerate exactly when it is not of the special degenerate
form `DegenerateK4Appearance`. -/
theorem nondegenerateAppearance_K4_iff {W : Type*} {H : SimpleGraph W} :
    NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ↔ ¬ DegenerateK4Appearance H :=
  not_congr degenerateAppearance_K4_iff

/-- There is no nondegenerate appearance of `K₄` in `G`. -/
@[expose] def NoNondegenerateK4Appearance {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
    IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H

/-- If `K₄` does not appear in `G`, then `G` has no nondegenerate appearance of `K₄`. -/
theorem noNondegenerateK4Appearance_of_not_appears {V : Type*} {G : SimpleGraph V}
    (h : ¬ Appears G (⊤ : SimpleGraph (Fin 4))) : NoNondegenerateK4Appearance G :=
  fun ⟨n, H, K, happ, _⟩ => h ⟨n, H, K, happ⟩

/-- The graph `J'` is a `J`-enlargement: `J'` is 3-connected, and some proper subgraph of `J'` is
isomorphic to a subdivision of `J`. -/
@[expose] def IsJEnlargement {U U' : Type*} (J : SimpleGraph U) (J' : SimpleGraph U') :
    Prop :=
  J'.IsVertexConnected 3 ∧
    ∃ S : J'.Subgraph, S ≠ ⊤ ∧
      ∃ (n : ℕ) (D : SimpleGraph (Fin n)), IsSubdivision J D ∧ Nonempty (S.coe ≃g D)

/-- Some `J`-enlargement has a nondegenerate appearance in `G`. -/
@[expose] def HasNondegenerateEnlargement {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) :
    Prop :=
  ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G J' H K ∧ NondegenerateAppearance J' H

/-- Some `J`-enlargement appears in `G` or in the complement of `G`. -/
@[expose] def EnlargementAppearsInEither {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) :
    Prop :=
  ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ (Appears G J' ∨ Appears Gᶜ J')

/-- The condition `EnlargementAppearsInEither` is the same for `G` and for its complement. -/
theorem enlargementAppearsInEither_compl {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} :
    EnlargementAppearsInEither Gᶜ J ↔ EnlargementAppearsInEither G J := by
  simp only [EnlargementAppearsInEither, compl_compl, or_comm]

/-- In an appearance, two vertices of `K` are adjacent exactly when their edges of `H` are different
and share an end. -/
theorem adj_iff_edges_meet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {e f : H.edgeSet} :
    G.Adj (φ e) (φ f) ↔ (e : Sym2 W) ≠ f ∧ ∃ w, w ∈ (e : Sym2 W) ∧ w ∈ (f : Sym2 W) :=
  (φ.map_adj_iff.trans SimpleGraph.lineGraph_adj_iff_exists).trans
    (and_congr_left' (not_congr Subtype.ext_iff))

/-- The set `X` of edges of `H` saturates the line graph of `H`: at every branch-vertex of `H`, at
most one incident edge lies outside `X`. -/
@[expose] def SaturatesLineGraph {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∀ v ∈ branchVertices H, (H.incidenceSet v \ X).Subsingleton

/-- Some branch-vertex `b` of `H` meets every edge of `X`, so `X` is a set of edges at `b`. -/
@[expose] def EdgesAtBranchVertex {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ b ∈ branchVertices H, X ⊆ H.incidenceSet b

/-- Some branch of `H` contains every edge of `X`. -/
@[expose] def EdgesInBranch {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∃ q : List W, IsBranch H q ∧ X ⊆ trackEdges q

/-- The set `X` of edges of `H` is local: it lies inside the set of edges at some branch-vertex, or
inside the edge set of some branch of `H`. -/
@[expose] def LocalForLineGraph {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  EdgesAtBranchVertex H X ∨ EdgesInBranch H X

/-- A subset of a local set of edges is local. -/
theorem LocalForLineGraph.mono {W : Type*} {H : SimpleGraph W} {X Y : Set (Sym2 W)}
    (h : LocalForLineGraph H Y) (hXY : X ⊆ Y) : LocalForLineGraph H X :=
  h.imp (fun ⟨v, hv, hY⟩ => ⟨v, hv, hXY.trans hY⟩) fun ⟨q, hq, hY⟩ => ⟨q, hq, hXY.trans hY⟩

/-- The edges of `H` whose vertices under the appearance `φ` lie in `X`. -/
@[expose] def edgePreimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (X : Set V) : Set (Sym2 W) :=
  {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (φ ⟨e, he⟩ : V) ∈ X}

/-- The vertex `v` is major for the appearance given by `φ`: it lies outside `K`, and the edges of
`H` that `φ` sends to neighbours of `v` saturate the line graph of `H`. -/
@[expose] def MajorForLineGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (v : V) : Prop :=
  v ∉ K ∧ SaturatesLineGraph H (edgePreimage φ (G.neighborSet v))

/-- The union of the vertex sets of the chosen rungs `R u v`, over all edges `uv` of `J`. This is
the set on which a choice of rungs forms a line graph. -/
@[expose] def rungUnion {V : Type*} {U : Type*} (J : SimpleGraph U) (R : U → U → List V) : Set V :=
  ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}

/-- A vertex lies in `rungUnion J R` exactly when it lies on the chosen rung of some edge of `J`. -/
theorem mem_rungUnion {V U : Type*} {J : SimpleGraph U} {R : U → U → List V} {x : V} :
    x ∈ rungUnion J R ↔ ∃ u v : U, J.Adj u v ∧ x ∈ R u v := by
  simp only [rungUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Every vertex of an appearance of `H` is the image of an edge of `H`. -/
theorem exists_edge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {x : V} (hx : x ∈ K) :
    ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), x = (φ ⟨e, he⟩ : V) := by
  refine ⟨(φ.symm ⟨x, hx⟩).val, (φ.symm ⟨x, hx⟩).property, ?_⟩
  exact (congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)).symm

/-- Distinct edges of `H` go to distinct vertices of `K` under the appearance isomorphism `φ`. -/
theorem edge_eq_of_apply_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (h : (φ ⟨e, he⟩ : V) = (φ ⟨f, hf⟩ : V)) : e = f :=
  congrArg Subtype.val (φ.injective (Subtype.ext h))

/-- Equal edges of `H` go to the same vertex of `K` under the appearance isomorphism `φ`. -/
theorem apply_eq_of_edge_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (h : e = f) : (φ ⟨e, he⟩ : V) = (φ ⟨f, hf⟩ : V) := by
  subst h
  rfl

/-- The vertices of `G` that the appearance `φ` gives to the edges of `H` in `S`. -/
@[expose] def edgeImage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (S : Set (Sym2 W)) : Set V :=
  {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ S ∧ x = (φ ⟨e, he⟩ : V)}

/-- The vertex of an edge `e` lies in `edgeImage φ S` exactly when `e` lies in `S`. -/
theorem apply_mem_edgeImage_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {S : Set (Sym2 W)} {e : Sym2 W} (he : e ∈ H.edgeSet) :
    (φ ⟨e, he⟩ : V) ∈ edgeImage φ S ↔ e ∈ S := by
  constructor
  · rintro ⟨f, hf, hfS, heq⟩
    exact edge_eq_of_apply_eq φ he hf heq ▸ hfS
  · exact fun h => ⟨e, he, h, rfl⟩

/-- The clique of `L(H)` formed by the edges of `H` at `c`, as a set of vertices of `G`. -/
@[expose] def vertexStar {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (c : W) : Set V :=
  edgeImage φ (H.incidenceSet c)

/-- The vertex of an edge `e` lies in the clique at `c` exactly when `e` contains `c`. -/
theorem apply_mem_vertexStar_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {c : W} {e : Sym2 W} (he : e ∈ H.edgeSet) :
    (φ ⟨e, he⟩ : V) ∈ vertexStar φ c ↔ c ∈ e :=
  (apply_mem_edgeImage_iff he).trans (and_iff_right he)

/-- Every vertex of the clique at `c` is given to an edge from `c` to some vertex `y`. -/
theorem exists_eq_apply_of_mem_vertexStar {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} {c : W} {x : V} (hx : x ∈ vertexStar φ c) :
    ∃ (y : W) (hy : s(c, y) ∈ H.edgeSet), x = φ ⟨s(c, y), hy⟩ := by
  obtain ⟨e, he, ⟨-, hce⟩, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hce
  exact ⟨y, he, rfl⟩

/-- The edges given to `X` lie in `S` exactly when the vertices of `X` in the appearance are given
by edges in `S`. -/
theorem edgePreimage_subset_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {X : Set V} {S : Set (Sym2 W)} :
    edgePreimage φ X ⊆ S ↔ X ∩ K ⊆ edgeImage φ S := by
  constructor
  · rintro h x ⟨hxX, hxK⟩
    obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
    exact ⟨e, he, h ⟨he, hxX⟩, rfl⟩
  · rintro h e ⟨he, heX⟩
    exact (apply_mem_edgeImage_iff he).mp (h ⟨heX, (φ ⟨e, he⟩).property⟩)

/-- The vertices given to a set of edges lie in the vertex set `K` of the appearance. -/
theorem edgeImage_subset {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {S : Set (Sym2 W)} : edgeImage φ S ⊆ K := by
  rintro x ⟨e, he, _, rfl⟩
  exact (φ ⟨e, he⟩).property

/-- The clique at a vertex lies in the vertex set `K` of the appearance. -/
theorem vertexStar_subset {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {c : W} : vertexStar φ c ⊆ K :=
  edgeImage_subset

/-- The vertices given to a union of two sets of edges are those given to one of them. -/
theorem edgeImage_union {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (S T : Set (Sym2 W)) :
    edgeImage φ (S ∪ T) = edgeImage φ S ∪ edgeImage φ T := by
  ext x
  constructor
  · rintro ⟨e, he, heS | heT, rfl⟩
    · exact Or.inl ⟨e, he, heS, rfl⟩
    · exact Or.inr ⟨e, he, heT, rfl⟩
  · rintro (⟨e, he, heS, rfl⟩ | ⟨e, he, heT, rfl⟩)
    · exact ⟨e, he, Or.inl heS, rfl⟩
    · exact ⟨e, he, Or.inr heT, rfl⟩

/-- Disjoint sets of edges are given disjoint sets of vertices. -/
theorem disjoint_edgeImage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {S T : Set (Sym2 W)} (hST : Disjoint S T) :
    Disjoint (edgeImage φ S) (edgeImage φ T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, heS, rfl⟩ heT
  exact Set.disjoint_left.mp hST heS ((apply_mem_edgeImage_iff he).mp heT)

/-- A vertex of the appearance is given by an edge of `edgePreimage φ X` exactly when it lies in
`X`. -/
theorem mem_edgeImage_edgePreimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {X : Set V} {x : V} (hx : x ∈ K) :
    x ∈ edgeImage φ (edgePreimage φ X) ↔ x ∈ X := by
  obtain ⟨e, he, rfl⟩ := exists_edge φ hx
  rw [apply_mem_edgeImage_iff he]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

/-- The set `edgePreimage φ X` consists of edges of `H`. -/
theorem edgePreimage_subset_edgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} {X : Set V} : edgePreimage φ X ⊆ H.edgeSet :=
  fun _ ⟨he, _⟩ => he

/-- The attachments of a single vertex `y` are given by the edges whose vertices are neighbours of
`y`. -/
theorem edgePreimage_attachments_singleton {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) (y : V) :
    edgePreimage φ (attachments G {y} K) = edgePreimage φ (G.neighborSet y) := by
  rw [attachments_singleton]
  exact Set.ext fun e => exists_congr fun he => and_iff_left (φ ⟨e, he⟩).property

/-! ### Examples -/

section Examples

/-- In the complete graph on `0, 1, 2`, the vertex `1` is an attachment of `{0}` in `{1, 2}`. -/
example : IsAttachment (⊤ : SimpleGraph (Fin 3)) {0} {1, 2} 1 := ⟨by simp, 0, rfl, by simp⟩

/-- The complete bipartite graph whose sides are the first `m` vertices and the last `n` vertices.
-/
private def bipartiteWitness (m n : ℕ) : SimpleGraph (Fin (m + n)) :=
  SimpleGraph.fromRel fun x y => x.val < m ∧ m ≤ y.val

private instance (m n : ℕ) : DecidableRel (bipartiteWitness m n).Adj := fun x y => by
  unfold bipartiteWitness; infer_instance

private def bipartiteWitnessIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g bipartiteWitness m n where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    rintro (a | a) (b | b)
    all_goals
      rw [bipartiteWitness, SimpleGraph.fromRel_adj, completeBipartiteGraph_adj]
      grind [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The graph `K₃,₄` is a bipartite subdivision of itself, so it appears in its line graph. -/
private theorem isAppearance_bipartiteWitness : IsAppearance (bipartiteWitness 3 4).lineGraph
    (bipartiteWitness 3 4) (bipartiteWitness 3 4) Set.univ :=
  ⟨⟨isSubdivision_self _, (SimpleGraph.IsBipartite.completeBipartiteGraph _ _).of_hom
    (bipartiteWitnessIso 3 4).symm.toHom⟩, ⟨(SimpleGraph.induceUnivIso _).symm⟩⟩

/-- The graph `K₃,₄` appears in its own line graph. -/
example : Appears (bipartiteWitness 3 4).lineGraph (bipartiteWitness 3 4) :=
  ⟨7, _, _, isAppearance_bipartiteWitness⟩

/-- The graph `K₃,₄` has seven vertices, so it is neither `K₄` nor `K₃,₃`. -/
private theorem nondegenerateAppearance_bipartiteWitness :
    NondegenerateAppearance (bipartiteWitness 3 4) (bipartiteWitness 3 4) := by
  rintro (⟨⟨e⟩, -⟩ | ⟨-, ⟨e⟩, -⟩) <;> simpa using Fintype.card_congr e.toEquiv

/-- The graph `K₃,₄` is a `K₃,₃`-enlargement. It is 3-connected, and `K₃,₃` is the subgraph without
the last vertex. -/
private theorem isJEnlargement_bipartiteWitness :
    IsJEnlargement (bipartiteWitness 3 3) (bipartiteWitness 3 4) := by
  let f : (bipartiteWitness 3 3).Copy (bipartiteWitness 3 4) :=
    ⟨⟨Fin.castSucc, by decide +revert⟩, Fin.castSucc_injective 6⟩
  refine ⟨(bipartiteWitnessIso 3 4).isVertexConnected_iff.mpr
    (isVertexConnected_completeBipartiteGraph (by norm_num) (by simp) (by simp; norm_num)),
    f.toSubgraph, fun h => ?_, 6, _, isSubdivision_self _, ⟨f.isoToSubgraph.symm⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, f x = Fin.last 6 := by
    simpa using (h ▸ trivial : Fin.last 6 ∈ f.toSubgraph.verts)
  exact x.castSucc_ne_last hx

/-- The line graph of `K₃,₄` contains a nondegenerate appearance of a `K₃,₃`-enlargement. -/
example : HasNondegenerateEnlargement (bipartiteWitness 3 4).lineGraph (bipartiteWitness 3 3) :=
  ⟨7, _, isJEnlargement_bipartiteWitness, 7, _, _, isAppearance_bipartiteWitness,
    nondegenerateAppearance_bipartiteWitness⟩

/-- The graph `K₃,₄` is a `K₃,₃`-enlargement, and it appears in its own line graph. -/
example : EnlargementAppearsInEither (bipartiteWitness 3 4).lineGraph (bipartiteWitness 3 3) :=
  ⟨7, _, isJEnlargement_bipartiteWitness, Or.inl ⟨7, _, _, isAppearance_bipartiteWitness⟩⟩

/-- The cycle `0, 1, 2, 3` with a path `0, 4, 2` and a path `1, 5, 3`. This is a bipartite
subdivision of `K₄`. -/
private def degenerateWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (4, 2), (1, 5), (5, 3)]

private instance : DecidableRel degenerateWitness.Adj := fun x y => by
  unfold degenerateWitness; infer_instance

/-- The cycle `0, 1, 2, 3` contains the four branch-vertices, so the graph is degenerate for `K₄`.
-/
private theorem degenerateK4Appearance_degenerateWitness :
    DegenerateK4Appearance degenerateWitness := by
  refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, fun v hv => ?_⟩
  rw [mem_branchVertices_iff, Set.ncard_eq_toFinset_card'] at hv
  revert v
  decide

/-- Any appearance of `K₄` with the subdivision `degenerateWitness` is degenerate. -/
example : DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) degenerateWitness :=
  Or.inl ⟨⟨.refl⟩, degenerateK4Appearance_degenerateWitness⟩

/-- The complete graph on five vertices has no appearance of `K₄`, since `K₄` has six edges. -/
example : NoNondegenerateK4Appearance (⊤ : SimpleGraph (Fin 5)) := by
  refine noNondegenerateK4Appearance_of_not_appears fun ⟨n, H, K, happ⟩ => ?_
  obtain ⟨φ⟩ := happ.nonempty_iso
  have h₁ := happ.isBipartiteSubdivision.1.edgeSet_ncard_le
  have h₂ : K.ncard ≤ 5 := by simpa using Set.ncard_le_card K
  have h₃ : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  have h₄ := Set.ncard_congr' φ.toEquiv
  omega

/-- In `K₄`, all edges but one saturate the line graph. -/
example : SaturatesLineGraph (⊤ : SimpleGraph (Fin 4))
    ((⊤ : SimpleGraph (Fin 4)).edgeSet \ {s(0, 1)}) := fun _ _ =>
  Set.subsingleton_singleton.anti fun _ he => by_contra fun h => he.2 ⟨he.1.1, h⟩

/-- In `K₄`, the edges `01` and `02` are local, since they contain the branch-vertex `0`. -/
example : LocalForLineGraph (⊤ : SimpleGraph (Fin 4)) {s(0, 1), s(0, 2)} := by
  refine Or.inl ⟨0, mem_branchVertices_of_three_adj (a := 1) (b := 2) (c := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rintro e (rfl | rfl) <;> simp [SimpleGraph.incidenceSet]

/-- Let `G` consist of the line graph of `H` and one more vertex that is adjacent to all other
vertices. Then this vertex is major. -/
example {W : Type*} (H : SimpleGraph W) :
    ∃ (G : SimpleGraph (H.edgeSet ⊕ Unit)) (φ : H.lineGraph ≃g G.induce (Set.range Sum.inl)),
      MajorForLineGraph G H (Set.range Sum.inl) φ (Sum.inr ()) := by
  let G := (H.lineGraph ⊕g (⊥ : SimpleGraph Unit)) ⊔ completeBipartiteGraph _ _
  let f : H.lineGraph ↪g G := ⟨⟨Sum.inl, Sum.inl_injective⟩, by simp [G]⟩
  exact ⟨G, f.isoInduceRange, by simp, fun _ _ _ he =>
    absurd ⟨he.1.1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ he.2⟩

end Examples

end PaperLib.PerfectGraph
