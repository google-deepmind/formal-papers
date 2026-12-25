/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.StartEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33MinusEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33Model
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Definitions for statement 6.1

Let `L(H)` be an appearance in a Berge graph `G` of a 3-connected graph `J`, where `H` is a
subdivision of `J` with branch map `ι` and tracks `T`. Statement 6.1 is about an anticonnected set
of major vertices whose complete vertices do not saturate `L(H)`. A minimal set of this kind is an
antipath `Q`, and it splits the edges of `H` that matter into three classes `X`, `X₁` and `X₂`. This
file names these objects and the configurations that occur in the proof.

The edges of `H` at a branch-vertex `ι u` are the first edges of the tracks `T u v`. So most
configurations are described by the graph `J`, the lengths of the tracks, and the class in which
each track starts.

## Main definitions

* `StartsIn`: the track from `u` to `v` starts with an edge of a given set
* `IsSplit`: two different tracks from `u` do not start in the class `X`
* `IsSquare`, `HasPlainSquare`: four vertices of `J` with tracks of length one between consecutive
  ones, and the squares that lead to the last two outcomes of statement 6.1
* `EdgeClasses`: the three classes of edges of a bipartite subdivision of a 3-connected graph
* `OddClasses`, `EvenClasses`: the three classes when the antipath is odd or even
* `HasK33Matchings`: the configuration of the odd case with `J = K₃,₃`
* `IsEvenGap`: an even track without edges in `S` between two edges in `S`
* `IsK4Cross`, `IsK33Cross`: the exceptional configurations of the even case
* `completeEdges`, `extraEdges`: the edges given by complete vertices, and those that become
  complete when a vertex is left out
* `MajorAntipath`: the antipath `Q` with everything that is known about it
* `SeesFourCycle`: the neighbours of a vertex among the edges of a four-cycle through the
  branch-vertices and the third edges at its vertices
* `FourCyclePair`: the condition on two vertices in the last outcome of statement 6.1

The examples at the end of the file show that all these conditions can be met.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {U V W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}

/-! ### Tracks of length one and the first edges of tracks -/

/-- The track from `u` to `v` of a subdivision of `J` starts with an edge of `S`. -/
@[expose] def StartsIn (J : SimpleGraph U) (ι : U → W) (T : U → U → List W) (S : Set (Sym2 W))
    (u v : U) : Prop :=
  J.Adj u v ∧ startEdge ι T u v ∈ S

/-- The tracks from `u` split: those to the two different vertices `v` and `w` do not start in
`X`. -/
@[grind cases]
structure IsSplit (J : SimpleGraph U) (ι : U → W) (T : U → U → List W) (X : Set (Sym2 W))
    (u v w : U) : Prop where
  /-- The track from `u` to `v` does not start in `X`. -/
  left : StartsIn J ι T Xᶜ u v
  /-- The track from `u` to `w` does not start in `X`. -/
  right : StartsIn J ι T Xᶜ u w
  /-- The two tracks are different. -/
  ne : v ≠ w

/-- The two tracks can be exchanged. -/
theorem IsSplit.symm {ι : U → W} {T : U → U → List W} {X : Set (Sym2 W)} {u v w : U}
    (h : IsSplit J ι T X u v w) : IsSplit J ι T X u w v :=
  ⟨h.right, h.left, h.ne.symm⟩

/-- The graph `J` of a subdivision with tracks `T` has only the four different vertices `a`, `b`,
`c` and `d`, and the tracks `T a b`, `T b c`, `T c d` and `T d a` have length one. So the images of
these vertices form a 4-cycle of the subdivision. -/
structure IsSquare (T : U → U → List W) (a b c d : U) : Prop where
  /-- The four vertices are different. -/
  nodup : [a, b, c, d].Nodup
  /-- There are no other vertices. -/
  cover : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d
  /-- The track `T a b` has length one. -/
  length_ab : pathLength (T a b) = 1
  /-- The track `T b c` has length one. -/
  length_bc : pathLength (T b c) = 1
  /-- The track `T c d` has length one. -/
  length_cd : pathLength (T c d) = 1
  /-- The track `T d a` has length one. -/
  length_da : pathLength (T d a) = 1

/-- The four vertices of `J` form a square of tracks of length one, and the two diagonal tracks both
have length two or both have no edge in `X`. -/
@[expose] def HasPlainSquare (T : U → U → List W) (X : Set (Sym2 W)) : Prop :=
  ∃ a b c d, IsSquare T a b c d ∧ (pathLength (T a c) = 2 ∧ pathLength (T b d) = 2 ∨
    Disjoint X (trackEdges (T a c) ∪ trackEdges (T b d)))

/-! ### The three classes of edges -/

/-- The graph `H` is a bipartite subdivision of the 3-connected graph `J`, with branch map `ι` and
tracks `T`. The sets `X`, `X₁` and `X₂` of edges are disjoint, both `X ∪ X₁` and `X ∪ X₂` saturate
the line graph of `H`, and `X` does not. -/
structure EdgeClasses (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W) (T : U → U → List W)
    (X X₁ X₂ : Set (Sym2 W)) : Prop where
  /-- The graph `J` is 3-connected. -/
  threeConnected : J.IsVertexConnected 3
  /-- The branch map `ι` and the tracks `T` make `H` a subdivision of `J`. -/
  subdivision : IsSubdivisionWith J H ι T
  /-- The graph `H` is bipartite. -/
  isBipartite : H.IsBipartite
  /-- The members of the three sets are edges of `H`. -/
  subset : X ∪ X₁ ∪ X₂ ⊆ H.edgeSet
  /-- The sets `X` and `X₁` are disjoint. -/
  disjoint₁ : Disjoint X X₁
  /-- The sets `X` and `X₂` are disjoint. -/
  disjoint₂ : Disjoint X X₂
  /-- The sets `X₁` and `X₂` are disjoint. -/
  disjoint : Disjoint X₁ X₂
  /-- At each branch-vertex at most one edge lies outside `X ∪ X₁`. -/
  saturates₁ : SaturatesLineGraph H (X ∪ X₁)
  /-- At each branch-vertex at most one edge lies outside `X ∪ X₂`. -/
  saturates₂ : SaturatesLineGraph H (X ∪ X₂)
  /-- At some branch-vertex two edges lie outside `X`. -/
  not_saturates : ¬ SaturatesLineGraph H X

/-! ### The odd case -/

/-- The three classes of edges when the antipath of statement 6.1 is odd. These are statements (2)
and (3) in the proof of statement 6.1. -/
structure OddClasses (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W) (T : U → U → List W)
    (X X₁ X₂ : Set (Sym2 W)) : Prop extends EdgeClasses J H ι T X X₁ X₂ where
  /-- No four-cycle through a branch-vertex `ι u` has its edges at `ι u` in `X₁` and `X₂` and its
  other two edges in `X`. -/
  no_four_cycle : ∀ u x y z, s(ι u, x) ∈ X₁ → s(ι u, z) ∈ X₂ → s(x, y) ∈ X → s(y, z) ∉ X
  /-- If an edge of `X₁` meets an edge of `X₂`, then every edge of `X` meets one of the two. -/
  meets : ∀ e₁ ∈ X₁, ∀ e₂ ∈ X₂, MeetEdges e₁ e₂ → ∀ e ∈ X, MeetEdges e e₁ ∨ MeetEdges e e₂

/-- The graph `J` is `K₃,₃`, all tracks have length one, and each of the three classes is a perfect
matching: the edge in row `i` and column `j` lies in `X`, `X₁` or `X₂` when `j - i` is `0`, `1`
or `2`. -/
@[expose] def HasK33Matchings (J : SimpleGraph U) (ι : U → W) (T : U → U → List W)
    (X X₁ X₂ : Set (Sym2 W)) : Prop :=
  ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J, ∀ i j,
    pathLength (T (g (Sum.inl i)) (g (Sum.inr j))) = 1 ∧
      StartsIn J ι T (![X, X₁, X₂] (j - i)) (g (Sum.inl i)) (g (Sum.inr j))

/-! ### The even case -/

/-- The track `M` from `x` to `y` has positive even length and no edge in `S`, and it is followed at
both ends by an edge in `S`: the edges `ax` and `yc`, where `a` and `c` are different and not on
`M`. -/
structure IsEvenGap (H : SimpleGraph W) (S : Set (Sym2 W)) (M : List W) (x y a c : W) : Prop where
  /-- The list `M` is a track from `x` to `y`. -/
  track : IsTrackFrom H M x y
  /-- The length of `M` is even. -/
  even : Even (pathLength M)
  /-- The length of `M` is not zero. -/
  ne : x ≠ y
  /-- No edge of `M` lies in `S`. -/
  disjoint : Disjoint S (trackEdges M)
  /-- The edge before `M` lies in `S`. -/
  first : s(a, x) ∈ S
  /-- The edge after `M` lies in `S`. -/
  last : s(y, c) ∈ S
  /-- The other end of the edge before `M` is not on `M`. -/
  first_notMem : a ∉ M
  /-- The other end of the edge after `M` is not on `M`. -/
  last_notMem : c ∉ M
  /-- These two other ends are different. -/
  ends_ne : a ≠ c

/-- The three classes of edges when the antipath of statement 6.1 is even. -/
structure EvenClasses (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W) (T : U → U → List W)
    (X X₁ X₂ : Set (Sym2 W)) : Prop extends EdgeClasses J H ι T X X₁ X₂ where
  /-- Every edge of `X₁` meets every edge of `X₂`. -/
  meets : ∀ e₁ ∈ X₁, ∀ e₂ ∈ X₂, MeetEdges e₁ e₂
  /-- No track with four edges has its end edges in `X` and its two middle edges in `X₁` and `X₂`.
  -/
  no_alternating : ∀ a x z y c, [a, x, z, y, c].Nodup → s(a, x) ∈ X → s(x, z) ∈ X₁ →
    s(z, y) ∈ X₂ → s(y, c) ∉ X
  /-- An even track with no edge in `S` between two edges in `S` meets every edge of `S`. -/
  hits : ∀ S, S = X ∨ S = X ∪ X₁ ∨ S = X ∪ X₂ → ∀ M x y a c, IsEvenGap H S M x y a c →
    ∀ f ∈ S, ∃ z ∈ M, z ∈ f

/-- The vertices `a, b, c, d` of `K₄` form a square of tracks of length one, the track from `b` to
`d` has length two, and exactly the tracks from `a`, `b` and `d` to `c` start in `X`. -/
structure IsK4Cross (J : SimpleGraph U) (ι : U → W) (T : U → U → List W) (X : Set (Sym2 W))
    (a b c d : U) : Prop extends IsSquare T a b c d where
  /-- The track `T b d` has length two. -/
  length_bd : pathLength (T b d) = 2
  /-- The track from `b` to `a` does not start in `X`. -/
  compl_ba : StartsIn J ι T Xᶜ b a
  /-- The track from `d` to `a` does not start in `X`. -/
  compl_da : StartsIn J ι T Xᶜ d a
  /-- The track from `b` to `d` does not start in `X`. -/
  compl_bd : StartsIn J ι T Xᶜ b d
  /-- The track from `d` to `b` does not start in `X`. -/
  compl_db : StartsIn J ι T Xᶜ d b
  /-- The track from `b` to `c` starts in `X`. -/
  startsIn_bc : StartsIn J ι T X b c
  /-- The track from `d` to `c` starts in `X`. -/
  startsIn_dc : StartsIn J ι T X d c
  /-- The track from `a` to `c` starts in `X`. -/
  startsIn_ac : StartsIn J ι T X a c

/-- All tracks of the subdivision of `K₃,₃` have length one, except that the track in row `2` and
column `2` can have any odd length. Of the others, those in row `2` or column `2` start in `X`, and
the four remaining ones do not. -/
structure IsK33Cross (J : SimpleGraph U) (ι : U → W) (T : U → U → List W) (X : Set (Sym2 W))
    (g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J) : Prop where
  /-- All tracks but the last one have length one. -/
  length_eq_one : ∀ i j, ¬ (i = 2 ∧ j = 2) → pathLength (T (g (Sum.inl i)) (g (Sum.inr j))) = 1
  /-- The last track has odd length. -/
  length_odd : pathLength (T (g (Sum.inl 2)) (g (Sum.inr 2))) % 2 = 1
  /-- The other tracks in the last row and in the last column start in `X`, and the remaining four
  do not. -/
  startsIn : ∀ i j, ¬ (i = 2 ∧ j = 2) →
    StartsIn J ι T (if i = 2 ∨ j = 2 then X else Xᶜ) (g (Sum.inl i)) (g (Sum.inr j))

/-! ### The antipath -/

/-- The edges of `H` whose vertices under the appearance `φ` are `Z`-complete. -/
@[expose] def completeEdges (φ : H.lineGraph ≃g G.induce K) (Z : Set V) : Set (Sym2 W) :=
  edgePreimage φ {v | VertexComplete G v Z}

/-- The edges of `H` whose vertices under the appearance `φ` are complete to `Z` without `y`, but
not to `Z`. -/
@[expose] def extraEdges (φ : H.lineGraph ≃g G.induce K) (Z : Set V) (y : V) : Set (Sym2 W) :=
  completeEdges φ (Z \ {y}) \ completeEdges φ Z

/-- The setup for the proof of statement 6.1. The graph `H` is a bipartite subdivision of the
3-connected graph `J` with branch map `ι` and tracks `T`, and `φ` gives the appearance of its line
graph in the Berge graph `G`. The list `Q` is an antipath from `y₁` to `y₂` whose vertices are
major. The vertices complete to `Q` do not saturate `L(H)`, but they do when `y₁` or `y₂` is left
out of `Q`. -/
structure MajorAntipath (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K) (ι : U → W)
    (T : U → U → List W) (Q : List V) (y₁ y₂ : V) : Prop where
  /-- The graph `G` is Berge. -/
  isBerge : IsBerge G
  /-- The graph `J` is 3-connected. -/
  threeConnected : J.IsVertexConnected 3
  /-- The graph `H` is a subdivision of `J` with branch map `ι` and tracks `T`. -/
  subdivision : IsSubdivisionWith J H ι T
  /-- The graph `H` is bipartite. -/
  isBipartite : H.IsBipartite
  /-- The list `Q` is an antipath of `G` from `y₁` to `y₂`. -/
  antipath : IsAntipathFrom G Q y₁ y₂
  /-- Every vertex of `Q` is major. -/
  major : ∀ y ∈ Q, MajorForLineGraph G H K φ y
  /-- The complete edges for `Q` do not saturate `L(H)`. -/
  not_saturates : ¬ SaturatesLineGraph H (completeEdges φ {y | y ∈ Q})
  /-- The complete edges for `Q` without one of its ends saturate `L(H)`. -/
  saturates : ∀ y, y = y₁ ∨ y = y₂ → SaturatesLineGraph H (completeEdges φ ({y | y ∈ Q} \ {y}))

/-! ### The last outcome -/

/-- The edges `q` and `r` are the third edges of `H` at the vertices `v₃` and `v₄` of the four-cycle
`v₁v₂v₃v₄`. The neighbours of `y` in `L(H)` are `v₁v₂`, `v₂v₃`, `v₄v₁`, `q`, `r` and possibly
`v₃v₄`. -/
structure SeesFourCycle (φ : H.lineGraph ≃g G.induce K) (y : V) (v₁ v₂ v₃ v₄ : W)
    (q r : Sym2 W) : Prop where
  /-- The third edge at `v₃` is `q`. -/
  third₃ : H.incidenceSet v₃ = {s(v₂, v₃), s(v₃, v₄), q}
  /-- The third edge at `v₄` is `r`. -/
  third₄ : H.incidenceSet v₄ = {s(v₃, v₄), s(v₄, v₁), r}
  /-- The vertex `y` sees these five edges. -/
  sees : {s(v₁, v₂), s(v₂, v₃), s(v₄, v₁), q, r} ⊆ edgePreimage φ (G.neighborSet y)
  /-- The vertex `y` sees no other edge except possibly `v₃v₄`. -/
  sees_only : edgePreimage φ (G.neighborSet y) ⊆
    {s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, v₁), q, r}

/-- The condition on the vertices `y` and `y'` in the last outcome of statement 6.1. The
branch-vertices of `H` lie on a four-cycle with edges `a, b, c, d` in order. The edges `p`, `q`, `r`
and `s` are the third edges at the common ends of `a, b`, of `b, c`, of `c, d` and of `d, a`. The
neighbours of `y` in `L(H)` are `a, b, d, q, r` and possibly `c`, and the neighbours of `y'` in
`L(H)` are `b, c, d, p, s` and possibly `a`. The second condition is the first one for the cycle
that starts at the opposite vertex. -/
@[expose] def FourCyclePair (φ : H.lineGraph ≃g G.induce K) (y y' : V) : Prop :=
  ∃ (v₁ v₂ v₃ v₄ : W) (p q r s : Sym2 W), IsBranchVertexFourCycle H v₁ v₂ v₃ v₄ ∧
    SeesFourCycle φ y v₁ v₂ v₃ v₄ q r ∧ SeesFourCycle φ y' v₃ v₄ v₁ v₂ s p

/-! ### Examples on `K₃,₃`

The graph `K₃,₃` is a subdivision of itself in which each track is a single edge. -/

private theorem isVertexConnected_k33Model : k33Model.IsVertexConnected 3 :=
  k33ModelIso.isVertexConnected_iff.mpr k33_three_connected

/-- A set of edges saturates the line graph of `K₃,₃` when each vertex has at most one edge that is
not in the set. -/
private theorem saturates_k33_iff {S : Set (Sym2 (Fin 6))} :
    SaturatesLineGraph k33Model S ↔
      ∀ v a b, k33Model.Adj v a → k33Model.Adj v b → s(v, a) ∉ S → s(v, b) ∉ S → a = b := by
  constructor
  · intro h v a b ha hb haS hbS
    exact Sym2.congr_right.mp (h v (mem_branchVertices_iff.mpr
      (isVertexConnected_k33Model.three_le_ncard_neighborSet v))
      ⟨⟨ha, Sym2.mem_mk_left _ _⟩, haS⟩ ⟨⟨hb, Sym2.mem_mk_left _ _⟩, hbS⟩)
  · rintro h v - _ ⟨⟨ha, a, rfl⟩, haS⟩ _ ⟨⟨hb, b, rfl⟩, hbS⟩
    exact Sym2.congr_right.mpr (h v a b ha hb haS hbS)

private theorem edgeClasses_k33 {X X₁ X₂ : Set (Sym2 (Fin 6))}
    (hX : ∀ e ∈ X ∪ X₁ ∪ X₂, e ∈ k33Model.edgeSet)
    (hd : ∀ e, (e ∈ X → e ∉ X₁ ∧ e ∉ X₂) ∧ (e ∈ X₁ → e ∉ X₂))
    (h₁ : SaturatesLineGraph k33Model (X ∪ X₁)) (h₂ : SaturatesLineGraph k33Model (X ∪ X₂))
    (hn : ¬ SaturatesLineGraph k33Model X) :
    EdgeClasses k33Model k33Model id (fun u v => [u, v]) X X₁ X₂ where
  threeConnected := isVertexConnected_k33Model
  subdivision := isSubdivisionWith_self _
  isBipartite := ⟨k33ModelColoring⟩
  subset := hX
  disjoint₁ := Set.disjoint_left.mpr fun e he => ((hd e).1 he).1
  disjoint₂ := Set.disjoint_left.mpr fun e he => ((hd e).1 he).2
  disjoint := Set.disjoint_left.mpr fun e => (hd e).2
  saturates₁ := h₁
  saturates₂ := h₂
  not_saturates := hn

/-- The edges of `K₃,₃` at the vertices `2` and `5`. They form the class `X` in the even case. -/
private abbrev crossEdges : Set (Sym2 (Fin 6)) := {s(2, 3), s(2, 4), s(2, 5), s(0, 5), s(1, 5)}

/-- In the odd case the three classes are three perfect matchings of `K₃,₃`. -/
example : OddClasses k33Model k33Model id (fun u v => [u, v]) {s(0, 3), s(1, 4), s(2, 5)}
    {s(0, 4), s(1, 5), s(2, 3)} {s(0, 5), s(1, 3), s(2, 4)} where
  toEdgeClasses := edgeClasses_k33 (by decide) (by decide) (saturates_k33_iff.mpr (by decide))
    (saturates_k33_iff.mpr (by decide)) (mt saturates_k33_iff.mp (by decide))
  no_four_cycle := by decide
  meets := by unfold MeetEdges DisjointEdges; decide

/-- The same three matchings, where the two sides of `K₃,₃` go to `0, 1, 2` and `3, 4, 5`. -/
example : HasK33Matchings (completeBipartiteGraph (Fin 3) (Fin 3)) finSumFinEquiv
    (fun u v => [finSumFinEquiv u, finSumFinEquiv v]) {s(0, 3), s(1, 4), s(2, 5)}
    {s(0, 4), s(1, 5), s(2, 3)} {s(0, 5), s(1, 3), s(2, 4)} := by
  refine ⟨.refl, fun i j => ⟨rfl, by simp, ?_⟩⟩
  fin_cases i <;> fin_cases j <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- All tracks of `K₃,₃` are single edges, and the edges in `X` are those at `2` and `5`. These are
the edges in the last row and in the last column. -/
example : IsK33Cross (completeBipartiteGraph (Fin 3) (Fin 3)) finSumFinEquiv
    (fun u v => [finSumFinEquiv u, finSumFinEquiv v]) crossEdges .refl where
  length_eq_one _ _ _ := rfl
  length_odd := rfl
  startsIn i j _ := by
    refine ⟨by simp, ?_⟩
    split_ifs <;> revert i j <;> decide

/-- The list `0, 4, 2` is an even track without edges of the matching `03, 14, 25`, between the
edges `03` and `25` of this matching. -/
example : IsEvenGap k33Model {s(0, 3), s(1, 4), s(2, 5)} [0, 4, 2] 0 2 3 5 where
  track := isTrackFrom_triple (by decide) (by decide) (by decide)
  even := ⟨1, rfl⟩
  ne := by decide
  disjoint := by
    rw [trackEdges_triple]
    exact Set.disjoint_left.mpr (by decide)
  first := by decide
  last := by decide
  first_notMem := by decide
  last_notMem := by decide
  ends_ne := by decide

/-- The class `X` consists of the edges at the vertices `2` and `5`. The four other edges form a
four-cycle, and its two pairs of opposite edges are the classes `X₁` and `X₂`. -/
example : EvenClasses k33Model k33Model id (fun u v => [u, v]) crossEdges {s(0, 3), s(1, 4)}
    {s(0, 4), s(1, 3)} where
  toEdgeClasses := edgeClasses_k33 (by decide) (by decide) (saturates_k33_iff.mpr (by decide))
    (saturates_k33_iff.mpr (by decide)) (mt saturates_k33_iff.mp (by decide))
  meets := by unfold MeetEdges DisjointEdges; decide
  no_alternating a x z y c h hax hxz hzy hyc := by
    have key : ∀ x z y, s(x, z) ∈ ({s(0, 3), s(1, 4)} : Set (Sym2 (Fin 6))) →
        s(z, y) ∈ ({s(0, 4), s(1, 3)} : Set (Sym2 (Fin 6))) →
        ∀ a c, s(a, x) ∈ crossEdges → s(y, c) ∈ crossEdges → a = c := by decide
    simp [key x z y hxz hzy a c hax hyc] at h
  hits := by
    -- there are no even gaps
    rintro S hS M x y a c ⟨hM, heven, hne, hd, hax, hyc, -, -, hac⟩ f -
    exfalso
    have hedge : ∀ e ∈ trackEdges M, e ∈ k33Model.edgeSet ∧ e ∉ S := fun e he =>
      ⟨hM.isTrackList.trackEdges_subset_edgeSet he, Set.disjoint_right.mp hd he⟩
    rcases hS with rfl | hS
    · -- the ends of a gap for `X` are on the same side, so `a = c`
      have key : ∀ x a, ∀ e ∈ k33Model.edgeSet, e ∉ crossEdges → x ∈ e → s(a, x) ∈ crossEdges →
          a = if x.val < 3 then 5 else 2 := by decide
      have h2 := hM.two_le_length_iff.mpr hne
      obtain ⟨e, he, hxe⟩ := exists_mem_trackEdges_of_mem h2 (List.mem_of_head? hM.head?_eq)
      obtain ⟨f, hf, hyf⟩ := exists_mem_trackEdges_of_mem h2 (List.mem_of_getLast? hM.getLast?_eq)
      have hside := (hM.even_pathLength_iff (SimpleGraph.Coloring.mk (G := k33Model)
        (fun v => decide (v.val < 3)) (by decide))).mp heven
      have hx := key x a e (hedge e he).1 (hedge e he).2 hxe hax
      have hy := key y c f (hedge f hf).1 (hedge f hf).2 hyf (Sym2.eq_swap ▸ hyc)
      have hxy : x.val < 3 ↔ y.val < 3 := decide_eq_decide.mp hside
      exact hac (hx.trans (by simp only [hxy, hy]))
    · -- a gap has two consecutive edges outside `S`, but the other two sets saturate
      have hsat : ∀ v a b, k33Model.Adj v a → k33Model.Adj v b → s(v, a) ∉ S → s(v, b) ∉ S →
          a = b := by
        rcases hS with rfl | rfl <;> decide
      obtain ⟨⟨-, hnd, -⟩, hx, hy⟩ := hM
      match M with
      | [] => simp at hx
      | [_] => simp_all
      | [_, _] => simp [pathLength] at heven
      | u :: v :: w :: l =>
        have h₁ := hedge s(u, v) (by simp [trackEdges_cons_cons])
        have h₂ := hedge s(v, w) (by simp [trackEdges_cons_cons])
        rw [Sym2.eq_swap] at h₁
        have := hsat v u w h₁.1 h₂.1 h₁.2 h₂.2
        simp_all

/-- The complement of the graph on the cells of a board with three rows and four columns, where two
cells are adjacent when they share a row or a column. This graph is the complement of the line graph
of `K₃,₄`. -/
private abbrev boardCompl : SimpleGraph (Fin 3 × Fin 4) :=
  ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 4)))ᶜ

private instance : DecidableRel boardCompl.Adj := fun p q =>
  decidable_of_iff (p.1 ≠ q.1 ∧ p.2 ≠ q.2) (by
    simp only [SimpleGraph.compl_adj, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, Prod.ext_iff,
      ne_eq]
    tauto)

private instance (l : List (Fin 3 × Fin 4)) :
    DecidablePred (· ∈ {p | VertexComplete boardCompl p {q | q ∈ l}}) := fun p =>
  inferInstanceAs (Decidable (∀ q ∈ l, boardCompl.Adj p q))

private instance (l : List (Fin 3 × Fin 4)) (y : Fin 3 × Fin 4) :
    DecidablePred (· ∈ {p | VertexComplete boardCompl p ({q | q ∈ l} \ {y})}) := fun p =>
  inferInstanceAs (Decidable (∀ q, q ∈ l ∧ q ≠ y → boardCompl.Adj p q))

/-- The line graph of `K₃,₃` is isomorphic to its complement, so it embeds into the complement of
the line graph of `K₃,₄`. The edge `uv` with `u < v` goes to row `v - u` and column `u + v`, both
modulo three. -/
private def boardEmbedding : k33Model.lineGraph ↪g boardCompl where
  toFun e := Sym2.lift ⟨fun u v => (Fin.ofNat 3 (max u.val v.val - min u.val v.val),
    Fin.ofNat 4 ((u.val + v.val) % 3)), by decide⟩ e.val
  inj' := by decide
  map_rel_iff' {e f} := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    revert e f
    decide

private theorem saturates_board_iff {Z : Set (Fin 3 × Fin 4)} :
    SaturatesLineGraph k33Model (edgePreimage boardEmbedding.isoInduceRange Z) ↔
      ∀ v a (ha : k33Model.Adj v a), boardEmbedding ⟨s(v, a), ha⟩ ∉ Z →
        ∀ b (hb : k33Model.Adj v b), boardEmbedding ⟨s(v, b), hb⟩ ∉ Z → a = b := by
  refine saturates_k33_iff.trans ⟨fun h v a ha haZ b hb hbZ => ?_, fun h v a b ha hb haZ hbZ => ?_⟩
  exacts [h v a b ha hb (fun ⟨_, h⟩ => haZ h) fun ⟨_, h⟩ => hbZ h,
    h v a ha (fun h => haZ ⟨ha, h⟩) b hb fun h => hbZ ⟨hb, h⟩]

/-- The antipath consists of two cells of the last column. Each of them misses the three edges whose
cells lie in its row. At each vertex of `K₃,₃` there is one edge for each row, so one cell of the
antipath misses only one edge there, and both together miss two. -/
example : MajorAntipath k33Model boardEmbedding.isoInduceRange id (fun u v => [u, v])
    [(1, 3), (2, 3)] (1, 3) (2, 3) where
  isBerge := (isBerge_rookGraph _ _).compl
  threeConnected := isVertexConnected_k33Model
  subdivision := isSubdivisionWith_self _
  isBipartite := ⟨k33ModelColoring⟩
  antipath := isPathFrom_pair (by decide)
  major y hy := by
    refine ⟨?_, saturates_board_iff.mpr ?_⟩ <;> revert y <;> decide
  not_saturates := mt saturates_board_iff.mp (by decide)
  saturates := by
    rintro _ (rfl | rfl) <;> exact saturates_board_iff.mpr (by decide)

/-! ### Examples on `K₄` -/

/-- `K₃,₃` without an edge is a subdivision of `K₄`. The four tracks of length one form a square. -/
private theorem isSquare_k4 : IsSquare k33MinusEdgeTrack 0 1 2 3 where
  nodup := by decide
  cover := by decide
  length_ab := rfl
  length_bc := rfl
  length_cd := rfl
  length_da := rfl

/-- The two diagonal tracks of this square have length two, so the class `X` can be empty. -/
example : HasPlainSquare k33MinusEdgeTrack ∅ := ⟨0, 1, 2, 3, isSquare_k4, .inl ⟨rfl, rfl⟩⟩

/-- The track `0, 5, 1` from the first to the third vertex of `K₄` starts with the edge `05`. -/
example : StartsIn ⊤ ![0, 3, 1, 4] k33MinusEdgeTrack {s(0, 5)} 0 2 := ⟨by decide, by decide⟩

/-- The two other tracks from the first vertex of `K₄` do not start with this edge. -/
example : IsSplit ⊤ ![0, 3, 1, 4] k33MinusEdgeTrack {s(0, 5)} 0 1 3 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

/-- The class `X` consists of the first edges of the three tracks to the third vertex of `K₄`, which
is the vertex `1` of `K₃,₃`. -/
example : IsK4Cross ⊤ ![0, 3, 1, 4] k33MinusEdgeTrack {s(3, 1), s(4, 1), s(0, 5)} 0 1 2 3 where
  toIsSquare := isSquare_k4
  length_bd := rfl
  compl_ba := ⟨by decide, by decide⟩
  compl_da := ⟨by decide, by decide⟩
  compl_bd := ⟨by decide, by decide⟩
  compl_db := ⟨by decide, by decide⟩
  startsIn_bc := ⟨by decide, by decide⟩
  startsIn_dc := ⟨by decide, by decide⟩
  startsIn_ac := ⟨by decide, by decide⟩

/-- The line graph of `K₄` together with vertices that are adjacent to all its vertices. These new
vertices are the diagonal elements of `Sym2 (Fin 4)`. -/
private def k4Cone : SimpleGraph (Sym2 (Fin 4)) where
  Adj e f := e ≠ f ∧ (¬ e.IsDiag ∨ ¬ f.IsDiag) ∧ (e.IsDiag ∨ f.IsDiag ∨ ∃ v, v ∈ e ∧ v ∈ f)
  symm := ⟨fun e f => by grind⟩
  loopless := ⟨fun e h => h.1 rfl⟩

private def k4ConeIso : (⊤ : SimpleGraph (Fin 4)).lineGraph ≃g
    k4Cone.induce (⊤ : SimpleGraph (Fin 4)).edgeSet where
  toEquiv := .refl _
  map_rel_iff' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩
    have he' := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
    have hf' := SimpleGraph.not_isDiag_of_mem_edgeSet _ hf
    simp [k4Cone, SimpleGraph.lineGraph_adj_iff_exists, he', hf']

/-- A diagonal element `y` sees all edges of `K₄`. In particular it sees the edges of each
four-cycle and the two diagonals. -/
private theorem seesFourCycle_k4 {y : Sym2 (Fin 4)} (hy : y.IsDiag) {v₁ v₂ v₃ v₄ : Fin 4}
    (h : [v₁, v₂, v₃, v₄].Nodup) :
    SeesFourCycle k4ConeIso y v₁ v₂ v₃ v₄ s(v₁, v₃) s(v₂, v₄) := by
  have hsees : edgePreimage k4ConeIso (k4Cone.neighborSet y) =
      (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    refine Set.Subset.antisymm (fun e he => he.1) fun e he => ⟨he, ?_⟩
    have he' := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
    exact ⟨fun h : y = e => he' (h ▸ hy), .inr he', .inl hy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e
    revert v₁ v₂ v₃ v₄ e
    decide
  · ext e
    revert v₁ v₂ v₃ v₄ e
    decide
  · rw [hsees]
    intro e
    revert v₁ v₂ v₃ v₄ e
    decide
  · rw [hsees]
    intro e
    revert v₁ v₂ v₃ v₄ e
    decide

/-- Two of the new vertices see all edges of `K₄`, and the four vertices of `K₄` form the cycle. -/
example : FourCyclePair k4ConeIso s(0, 0) s(1, 1) :=
  ⟨0, 1, 2, 3, s(3, 1), s(0, 2), s(1, 3), s(2, 0),
    ⟨by decide, by decide, by decide, by decide, by decide, fun v _ => (by decide : ∀ v, _) v⟩,
    seesFourCycle_k4 (by decide) (by decide), seesFourCycle_k4 (by decide) (by decide)⟩

end PaperLib.PerfectGraph
