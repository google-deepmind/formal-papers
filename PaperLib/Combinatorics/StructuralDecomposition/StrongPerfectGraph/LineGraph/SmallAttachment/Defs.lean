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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33MinusEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Definitions for paths with small attachments

Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph `G`, given by an isomorphism
`φ` from the line graph of `H`. Let `F` be a connected set outside the appearance that contains no
major vertex and whose attachments are not local. The small attachment theorem finds a path `P` in
`F` that attaches to the appearance in one of a few ways, and each of these ways gives another
appearance. This file names the possible outcomes, the hypotheses in the cases of the proof, and the
paths and cycles of the appearance that the proof closes into holes.

## Main definitions

* `BranchAlternatives`: the four ways a path can attach to a branch
* `PathAttachmentOutcome`: the outcomes for a path with fixed ends
* `NonlocalPathOutcome`: some path in a set has one of these outcomes
* `IsNonlocalAttachmentPath`: the hypotheses on a path with nonlocal attachments
* `SplitAttachmentPath`: these hypotheses together with two sets that contain the attachments of `P`
  without `p₂` and without `p₁`
* `StarBranchContext`, `StarStarContext`: the two sets are a clique and a rung, or two cliques
* `seenNeighbours`: the other ends of the edges at a vertex of `H` that a vertex of `G` sees
* `PathCompletion`: a path of the appearance that closes into a hole through `P`
* `TrackCycle`: three tracks that form a cycle
* `CycleWithPath`: a cycle together with a path attached to it at a vertex

The examples at the end of the file show that all these conditions can be met.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}

/-! ### Outcomes for a path -/

/-- The four ways in which a path `P` from `p₁` to `p₂` can attach to a branch carried by the path
`R` from `r₁` to `r₂`, where `N₁` and `N₂` are the cliques at the two ends of the branch. These are
the patterns in the second outcome of `PathAttachmentOutcome`. -/
abbrev BranchAlternatives (G : SimpleGraph V) (K N₁ N₂ : Set V)
    (R : List V) (r₁ r₂ : V) (P : List V) (p₁ p₂ : V) : Prop :=
  ((∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧
    (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
  ((∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
    (Even (pathLength P) ↔ Even (pathLength R))) ∨
  (p₁ = p₂ ∧ (∀ x ∈ (N₁ ∪ N₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
    (∀ y ∈ K, G.Adj p₁ y → y ∈ N₁ ∪ N₂ ∪ {z : V | z ∈ R}) ∧
    Even (pathLength R)) ∨
  (r₁ = r₂ ∧ (∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂})) ∧
    Even (pathLength P))

/-- The outcomes for an induced path `P` from `p₁` to `p₂` outside the appearance `L(H)`. Either
there are two vertices `c₁, c₂` not in a common branch such that `p₁` is complete to the clique at
`c₁`, `p₂` is complete to the clique at `c₂`, and these are the only edges from `P` to the
appearance. Or there is a branch from `b₁` to `b₂` with rung `R` meeting the end cliques in `r₁` and
`r₂`, and `P` attaches to the end cliques and `R` in one of the four ways of `BranchAlternatives`,
each of which allows a rung replacement. -/
@[expose] def PathAttachmentOutcome (φ : H.lineGraph ≃g G.induce K) (P : List V) (p₁ p₂ : V) :
    Prop :=
  (∃ c₁ c₂ : W,
      (¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
      (∀ x ∈ vertexStar φ c₁, G.Adj p₁ x) ∧ (∀ x ∈ vertexStar φ c₂, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
        (x = p₁ ∧ y ∈ vertexStar φ c₁) ∨ (x = p₂ ∧ y ∈ vertexStar φ c₂))) ∨
  (∃ (b₁ b₂ : W) (q : List W) (R : List V) (r₁ r₂ : V),
      b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧
      IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
      IsPathList G R ∧
      {x : V | x ∈ R} = edgeImage φ (trackEdges q) ∧
      vertexStar φ b₁ ∩ {x : V | x ∈ R} = {r₁} ∧ vertexStar φ b₂ ∩ {x : V | x ∈ R} = {r₂} ∧
      BranchAlternatives G K (vertexStar φ b₁) (vertexStar φ b₂) R r₁ r₂ P p₁ p₂)

/-- The outcome of the result on paths with nonlocal attachments, for a set `F` outside the
appearance `L(H)`. There is an induced path in `F` for which `PathAttachmentOutcome` holds. -/
@[expose] def NonlocalPathOutcome (φ : H.lineGraph ≃g G.induce K) (F : Set V) : Prop :=
  ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
    PathAttachmentOutcome φ P p₁ p₂

/-! ### The hypotheses on the path -/

/-- The standing hypotheses on a path `P` with two different ends `p₁` and `p₂` that lies outside an
appearance and has attachments that are not local. -/
structure IsNonlocalAttachmentPath (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K)
    (P : List V) (p₁ p₂ : V) : Prop where
  /-- The graph `G` is Berge. -/
  isBerge : IsBerge G
  /-- The graph `J` is 3-connected. -/
  isVertexConnected : J.IsVertexConnected 3
  /-- The graph `H` is a bipartite subdivision of `J`. -/
  isBipartiteSubdivision : IsBipartiteSubdivision J H
  /-- The path misses the appearance. -/
  notMem : ∀ x ∈ P, x ∉ K
  /-- The attachments of the path are not local. -/
  not_local : ¬ LocalForLineGraph H (edgePreimage φ (attachments G {x | x ∈ P} K))
  /-- The list `P` is an induced path from `p₁` to `p₂`. -/
  isPathFrom : IsPathFrom G P p₁ p₂
  /-- The two ends of the path differ. -/
  ends_ne : p₁ ≠ p₂

/-- The hypotheses `IsNonlocalAttachmentPath` hold, the attachments of `P` without `p₂` lie in `A₁`,
and those of `P` without `p₁` lie in `A₂`. -/
structure SplitAttachmentPath (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K) (P : List V)
    (p₁ p₂ : V) (A₁ A₂ : Set V) : Prop extends IsNonlocalAttachmentPath J φ P p₁ p₂ where
  /-- The attachments of `P` without `p₂` lie in `A₁`. -/
  first : attachments G ({x | x ∈ P} \ {p₂}) K ⊆ A₁
  /-- The attachments of `P` without `p₁` lie in `A₂`. -/
  last : attachments G ({x | x ∈ P} \ {p₁}) K ⊆ A₂

/-- The hypotheses of the branch-vertex and branch case, stated in `G`: the path hypotheses hold,
`c` is a branch-vertex, `q` is a branch, the attachments of `P` without `p₂` lie in the clique at
`c`, and those of `P` without `p₁` lie in the rung of `q`. -/
structure StarBranchContext (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K) (P : List V)
    (p₁ p₂ : V) (c : W) (q : List W) : Prop
    extends SplitAttachmentPath J φ P p₁ p₂ (vertexStar φ c) (edgeImage φ (trackEdges q)) where
  /-- The vertex `c` is a branch-vertex. -/
  star : c ∈ branchVertices H
  /-- The list `q` is a branch. -/
  branch : IsBranch H q

/-- The hypotheses of the case of two cliques, stated in `G`: the path hypotheses hold, the
attachments of `P` without `p₂` lie in the clique at `c₁`, and those of `P` without `p₁` lie in the
clique at `c₂`. -/
structure StarStarContext (J : SimpleGraph U) (φ : H.lineGraph ≃g G.induce K) (P : List V)
    (p₁ p₂ : V) (c₁ c₂ : W) : Prop
    extends SplitAttachmentPath J φ P p₁ p₂ (vertexStar φ c₁) (vertexStar φ c₂) where
  /-- The vertex `c₁` is a branch-vertex. -/
  star₁ : c₁ ∈ branchVertices H
  /-- The vertex `c₂` is a branch-vertex. -/
  star₂ : c₂ ∈ branchVertices H

/-- The other ends of the edges at `c` whose vertices in the appearance are adjacent to `p`. -/
@[expose] def seenNeighbours (φ : H.lineGraph ≃g G.induce K) (p : V) (c : W) : Set W :=
  {y : W | ∃ hy : s(c, y) ∈ H.edgeSet, G.Adj p (φ ⟨s(c, y), hy⟩)}

/-! ### Paths of the appearance that close holes -/

/-- A path `S` of the appearance from `a₁` to `a₂`, where `p₁` is adjacent to `a₁` and to no other
vertex of `S`, `p₂` is adjacent to `a₂` and to no other vertex of `S`, and `S` avoids the set `E`.
-/
structure PathCompletion (G : SimpleGraph V) (K E : Set V) (p₁ p₂ : V) (S : List V) (a₁ a₂ : V) :
    Prop where
  /-- The list `S` is an induced path from `a₁` to `a₂`. -/
  path : IsPathFrom G S a₁ a₂
  /-- The path `S` lies in the appearance. -/
  subset_K : ∀ x ∈ S, x ∈ K
  /-- The vertex `p₁` is adjacent to `a₁`. -/
  adj₁ : G.Adj p₁ a₁
  /-- The vertex `p₂` is adjacent to `a₂`. -/
  adj₂ : G.Adj p₂ a₂
  /-- The vertex `p₁` has no other neighbour on `S`. -/
  only₁ : ∀ x ∈ S, G.Adj p₁ x → x = a₁
  /-- The vertex `p₂` has no other neighbour on `S`. -/
  only₂ : ∀ x ∈ S, G.Adj p₂ x → x = a₂
  /-- The path `S` avoids `E`. -/
  avoid : ∀ x ∈ S, x ∉ E
  /-- The two ends of `S` differ. -/
  ends_ne : a₁ ≠ a₂

/-- The tracks `D₁` from `w` to `a`, `D₂` from `w` to `b` and `q` from `a` to `b` form a cycle: any
two of them meet only in their common end. -/
structure TrackCycle (H : SimpleGraph W) (D₁ D₂ q : List W) (w a b : W) : Prop where
  /-- The track `D₁` goes from `w` to `a`. -/
  first : IsTrackFrom H D₁ w a
  /-- The track `D₂` goes from `w` to `b`. -/
  second : IsTrackFrom H D₂ w b
  /-- The track `q` goes from `a` to `b`. -/
  base : IsTrackFrom H q a b
  /-- The tracks `D₁` and `D₂` meet only in `w`. -/
  meet : ∀ z ∈ D₁, z ∈ D₂ → z = w
  /-- The tracks `D₁` and `q` meet only in `a`. -/
  meet_first : ∀ z ∈ D₁, z ∈ q → z = a
  /-- The tracks `D₂` and `q` meet only in `b`. -/
  meet_second : ∀ z ∈ D₂, z ∈ q → z = b
  /-- The vertex `w` is not on `q`. -/
  notMem : w ∉ q

/-- The tracks `D₁`, `D₂` and `q` form a cycle, and `R` is a path from `t` to `p` outside the rungs
of the cycle. The first vertex `t` sees the two edges of the cycle at `w`, the last vertex `p` sees
no edge of `D₁` and `D₂`, and the only other edges from `R` to the cycle are edges from `p` to the
rung of `q`. -/
structure CycleWithPath (φ : H.lineGraph ≃g G.induce K) (D₁ D₂ q : List W) (w a b : W)
    (R : List V) (t p : V) : Prop
    extends TrackCycle H D₁ D₂ q w a b where
  /-- The path `R` goes from `t` to `p`. -/
  path : IsPathFrom G R t p
  /-- The path has at least one edge. -/
  ends_ne : t ≠ p
  /-- The path avoids the rungs of the cycle. -/
  disjoint : ∀ x ∈ R, x ∉ edgeImage φ (trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q)
  /-- Apart from `p`, only `t` sees the cycle, and `t` sees exactly the edges at `w`. -/
  adj_iff : ∀ x ∈ R, x ≠ p → ∀ (e : Sym2 W) (he : e ∈ H.edgeSet),
    e ∈ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q → (G.Adj x (φ ⟨e, he⟩) ↔ x = t ∧ w ∈ e)
  /-- The vertex `p` sees no edge of `D₁` and `D₂`. -/
  last_not_adj : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges D₁ ∪ trackEdges D₂ →
    ¬ G.Adj p (φ ⟨e, he⟩)

/-! ### Examples

The graph `K₃,₃` without an edge is a subdivision of `K₄`. It lies in `K₄,₄`, so the line graph of
`K₄,₄` contains an appearance of `K₄`. The vertices of this line graph are the cells of the `4 × 4`
board. The appearance consists of the cells in the first three rows and columns except the cell
`(2, 2)`. In the last row and the last column there are paths that attach to it. -/

/-- The graph on the cells of the `4 × 4` board where two cells are adjacent when they share a row
or a column. -/
private abbrev board : SimpleGraph (Fin 4 × Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))

private instance : DecidableRel board.Adj := fun x y =>
  decidable_of_iff (x.1 ≠ y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1)
    (by rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj])

/-- The appearance of `K₄` in the line graph of `K₄,₄`. The edge `uv` with `u < v` goes to the cell
in row `u` and column `v - 3`. -/
private def boardEmbedding : (k33ModelMinus (2, 2)).lineGraph ↪g board where
  toFun e := Sym2.lift ⟨fun u v =>
    (Fin.ofNat 4 (min u.val v.val), Fin.ofNat 4 (max u.val v.val - 3)), by decide⟩ e.val
  inj' := by decide
  map_rel_iff' {e f} := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    revert e f
    decide

private noncomputable abbrev boardIso : (k33ModelMinus (2, 2)).lineGraph ≃g
    board.induce (Set.range boardEmbedding) :=
  boardEmbedding.isoInduceRange

private instance (S : Set (Sym2 (Fin 6))) [DecidablePred (· ∈ S)] :
    DecidablePred (· ∈ edgeImage boardIso S) := fun x => inferInstanceAs (Decidable
  (∃ (e : Sym2 (Fin 6)) (he : e ∈ (k33ModelMinus (2, 2)).edgeSet), e ∈ S ∧
    x = boardEmbedding ⟨e, he⟩))

/-- If each edge of the appearance whose cell sees a vertex of `P` other than `y` lies in `S`, then
the attachments of `P` without `y` are vertices given to edges in `S`. -/
private theorem attachments_subset_edgeImage {P : List (Fin 4 × Fin 4)} {y : Fin 4 × Fin 4}
    {S : Set (Sym2 (Fin 6))} (h : ∀ e : (k33ModelMinus (2, 2)).edgeSet, ∀ x ∈ P, x ≠ y →
      board.Adj (boardEmbedding e) x → e.val ∈ S) :
    attachments board ({x | x ∈ P} \ {y}) (Set.range boardEmbedding) ⊆ edgeImage boardIso S := by
  rintro _ ⟨⟨e, rfl⟩, x, ⟨hx, hxy⟩, hex⟩
  exact ⟨e, e.property, h e x hx hxy hex, rfl⟩

private theorem isVertexConnected_k4 : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
  norm_num

/-- A path in the last row and column has attachments that are not local if it sees the cells of the
three edges at the vertex `0` and the cell of the edge `15`. -/
private theorem isNonlocalAttachmentPath_board {P : List (Fin 4 × Fin 4)} {p₁ p₂ : Fin 4 × Fin 4}
    (hP : IsPathFrom board P p₁ p₂) (hne : p₁ ≠ p₂) (hK : ∀ x ∈ P, x ∉ Set.range boardEmbedding)
    (h : ∀ e : (k33ModelMinus (2, 2)).edgeSet, e.val ∈ [s(0, 3), s(0, 4), s(0, 5), s(1, 5)] →
      ∃ x ∈ P, board.Adj (boardEmbedding e) x) :
    IsNonlocalAttachmentPath (⊤ : SimpleGraph (Fin 4)) boardIso P p₁ p₂ where
  isBerge := isBerge_rookGraph _ _
  isVertexConnected := isVertexConnected_k4
  isBipartiteSubdivision := ⟨⟨_, _, isSubdivisionWith_k33ModelMinus⟩,
    ⟨k33ModelColoring.comp (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))⟩⟩
  notMem := hK
  not_local := by
    have hX : ∀ e (he : e ∈ (k33ModelMinus (2, 2)).edgeSet),
        e ∈ [s(0, 3), s(0, 4), s(0, 5), s(1, 5)] → e ∈ edgePreimage boardIso
          (attachments board {x | x ∈ P} (Set.range boardEmbedding)) :=
      fun e he hmem => ⟨he, ⟨⟨e, he⟩, rfl⟩, h ⟨e, he⟩ hmem⟩
    have h₁ := hX s(0, 3) (by decide) (by simp)
    have h₂ := hX s(0, 4) (by decide) (by simp)
    rintro (⟨v, -, hv⟩ | ⟨q, hq, hXq⟩)
    · have h₃ := (hv (hX s(1, 5) (by decide) (by simp))).2
      replace h₁ := (hv h₁).2
      replace h₂ := (hv h₂).2
      clear hv
      revert v
      decide
    · have hq2 : 2 ≤ q.length := by
        obtain ⟨i, hi, -⟩ := hXq h₁
        omega
      obtain ⟨u, v, huv, hE⟩ := isSubdivisionWith_k33ModelMinus.exists_trackEdges_eq_of_isBranch
        isVertexConnected_k4.three_le_ncard_neighborSet hq hq2
      replace h₁ := hE.subset (hXq h₁)
      replace h₂ := hE.subset (hXq h₂)
      clear hE hX hXq
      fin_cases u <;> fin_cases v <;>
        simp_all [k33MinusEdgeTrack, trackEdges_cons_cons, trackEdges_singleton]
  isPathFrom := hP
  ends_ne := hne

private theorem mem_branchVertices_board {v : Fin 6} (hv : v = 0 ∨ v = 1) :
    v ∈ branchVertices (k33ModelMinus (2, 2)) := by
  refine mem_branchVertices_of_three_adj (a := 3) (b := 4) (c := 5) ?_ ?_ ?_
    (by decide) (by decide) (by decide) <;> revert v <;> decide

/-- The path `(0, 3), (1, 3)` sees the cells of the first two rows. -/
private theorem starStarContext_board : StarStarContext (⊤ : SimpleGraph (Fin 4)) boardIso
    [(0, 3), (1, 3)] (0, 3) (1, 3) 0 1 where
  toIsNonlocalAttachmentPath := isNonlocalAttachmentPath_board
    (isPathFrom_pair (by decide)) (by decide) (by decide) (by decide)
  first := attachments_subset_edgeImage (by decide)
  last := attachments_subset_edgeImage (by decide)
  star₁ := mem_branchVertices_board (.inl rfl)
  star₂ := mem_branchVertices_board (.inr rfl)

private theorem isBranch_board : IsBranch (k33ModelMinus (2, 2)) [0, 5, 1] :=
  isBranch_of_isSubdivisionWith isVertexConnected_k4.three_le_ncard_neighborSet
    isSubdivisionWith_k33ModelMinus (u := 0) (v := 2) (by decide)

/-- The path `(0, 3), (3, 3), (3, 2)` sees the cells of the first row and of the third column. The
two cells of the third column are the rung of the branch `0, 5, 1`. -/
example : StarBranchContext (⊤ : SimpleGraph (Fin 4)) boardIso [(0, 3), (3, 3), (3, 2)] (0, 3)
    (3, 2) 0 [0, 5, 1] where
  toIsNonlocalAttachmentPath := isNonlocalAttachmentPath_board
    ⟨isPathList_of_two_edges (by decide) (by decide) (by decide) (by decide), rfl, rfl⟩
    (by decide) (by decide) (by decide)
  first := attachments_subset_edgeImage (by decide)
  last := attachments_subset_edgeImage (by rw [trackEdges_triple]; decide)
  star := mem_branchVertices_board (.inl rfl)
  branch := isBranch_board

/-- The path `(0, 3), (1, 3)` attaches to the branch `0, 5, 1` in the second way: it sees the cells
at the two ends of the branch. -/
example : NonlocalPathOutcome boardIso {(0, 3), (1, 3)} := by
  refine ⟨[(0, 3), (1, 3)], (0, 3), (1, 3), isPathFrom_pair (by decide), by simp, .inr
    ⟨0, 1, [0, 5, 1], [(0, 2), (1, 2)], (0, 2), (1, 2), mem_branchVertices_board (.inl rfl),
      mem_branchVertices_board (.inr rfl), isBranch_board,
      isTrackFrom_triple (by decide) (by decide) (by decide),
      isPathList_pair (by decide), ?_, ?_, ?_, .inr (.inl ⟨?_, ?_, ?_, by decide⟩)⟩⟩
  · ext x
    rw [trackEdges_triple]
    revert x
    decide
  · ext x
    rw [vertexStar]
    revert x
    decide
  · ext x
    rw [vertexStar]
    revert x
    decide
  · rw [vertexStar]
    decide
  · rw [vertexStar]
    decide
  · rw [vertexStar, vertexStar]
    decide

/-- The cells `(0, 0)` and `(1, 0)` of the appearance complete the path `(0, 3), (1, 3)`. Each cell
of one of the two paths sees exactly one cell of the other. -/
example : PathCompletion board (Set.range boardEmbedding) ∅ (0, 3) (1, 3) [(0, 0), (1, 0)] (0, 0)
    (1, 0) where
  path := isPathFrom_pair (by decide)
  subset_K := by decide
  adj₁ := by decide
  adj₂ := by decide
  only₁ := by decide
  only₂ := by decide
  avoid := by simp
  ends_ne := by decide

/-- The path `(0, 3), (1, 3)` is attached to the cycle `0, 3, 1, 4` at the vertex `0`. -/
example : CycleWithPath boardIso [0, 3] [0, 4] [3, 1, 4] 0 3 4 [(0, 3), (1, 3)] (0, 3) (1, 3) where
  first := isTrackFrom_pair (by decide)
  second := isTrackFrom_pair (by decide)
  base := isTrackFrom_triple (by decide) (by decide) (by decide)
  meet := by decide
  meet_first := by decide
  meet_second := by decide
  notMem := by decide
  path := isPathFrom_pair (by decide)
  ends_ne := by decide
  disjoint x hx h := starStarContext_board.notMem x hx (edgeImage_subset h)
  adj_iff x hx hx' e he h := by
    rw [trackEdges_pair, trackEdges_pair, trackEdges_triple] at h
    obtain rfl := (List.mem_pair.mp hx).resolve_right hx'
    clear hx hx'
    revert e
    decide
  last_not_adj e he h := by
    rw [trackEdges_pair, trackEdges_pair] at h
    revert e
    decide

end PaperLib.PerfectGraph
