/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CrossedCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# Transitions between the ends of a path off a wheel

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `R` be a path from `f` to `g` off the
rim with no `Y`-complete vertex. A transition is a path of the rim whose first vertex is adjacent to
`f`, whose last vertex is adjacent to `g`, and that has no other edges to `R`. So a transition and
`R` form a hole. This file shows how two transitions can lie on the rim.

If the ends of a transition have opposite wheel parity, then its only `Y`-complete vertices are the
ends of one edge. Two disjoint transitions with adjacent first ends give an odd hole or a long
prism, and two disjoint transitions with no edges between them contradict the theorem on crossing
paths.

## Main definitions

* `WheelPath`: a wheel with a colouring for its parity, and a path off the rim
* `Transition`: a path of the rim that forms a hole with this path

## Main results

* `Transition.even_length_add`: the parity of the number of vertices of a transition
* `Transition.exists_edge`: the `Y`-complete vertices of a transition
* `Transition.false_of_same_ends`: two transitions with the same ends that cover the rim
* `Transition.false_of_adj`: two disjoint transitions with adjacent first ends
* `Transition.false_of_disjoint`: two disjoint transitions with ends of opposite parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {R T T' : List V}
  {f g s t s' t' : V}

/-- This structure collects the hypotheses of most lemmas in the proof of statement 16.2. The pair
`(C, Y)` is a wheel in a graph of the class `F₆`, with a parity colouring `π` of the rim, and `R` is
a path from `f` to `g` with at least one edge, off the rim and with no `Y`-complete vertex. -/
structure WheelPath (G : SimpleGraph V) (C : List V) (Y : Set V) (π : V → ℕ) (R : List V)
    (f g : V) : Prop where
  /-- The graph is in the class `F₆`. -/
  inF6 : InF6 G
  /-- The pair `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- The function `π` is a parity colouring of the rim. -/
  isParityColouring : IsParityColouring G C Y π
  /-- The list `R` is a path from `f` to `g`. -/
  isPathFrom : IsPathFrom G R f g
  /-- The two ends of `R` are different. -/
  ne : f ≠ g
  /-- No vertex of `R` is on the rim. -/
  notMem : ∀ x ∈ R, x ∉ C
  /-- No vertex of `R` is `Y`-complete. -/
  not_vertexComplete : ∀ x ∈ R, ¬ VertexComplete G x Y

/-- The list `T` is a path of the rim `C` from `s` to `t`, and the only edges between `T` and the
path `R` from `f` to `g` are `fs` and `gt`. -/
structure Transition (G : SimpleGraph V) (C R : List V) (f g : V) (T : List V) (s t : V) :
    Prop where
  /-- The list `T` is a path from `s` to `t`. -/
  isPathFrom : IsPathFrom G T s t
  /-- Every vertex of `T` is on the rim. -/
  subset : ∀ x ∈ T, x ∈ C
  /-- The only edges between `R` and `T` are `fs` and `gt`. -/
  adj_iff : JoinedAtEnds G R f g T s t

namespace WheelPath

variable (h : WheelPath G C Y π R f g)
include h

/-- The path can be read in the other direction. -/
theorem reverse : WheelPath G C Y π R.reverse g f where
  __ := h
  isPathFrom := h.isPathFrom.reverse
  ne := h.ne.symm
  notMem x hx := h.notMem x (List.mem_reverse.mp hx)
  not_vertexComplete x hx := h.not_vertexComplete x (List.mem_reverse.mp hx)

/-- The rim is a hole. -/
theorem isHoleList : IsHoleList G C := h.isWheel.isHoleList

/-- The rim has at least five vertices. -/
theorem five_le_length : 5 ≤ C.length := Nat.le_of_succ_le h.isWheel.six_le_length

/-- Two adjacent rim vertices have different colours exactly when they are both `Y`-complete. -/
theorem ne_iff_edgeComplete (hs : s ∈ C) (ht : t ∈ C) (hadj : G.Adj s t) :
    π s ≠ π t ↔ EdgeComplete G Y s t :=
  h.isParityColouring.edge_iff s hs t ht hadj

end WheelPath

/-- An edge between two disjoint paths of a hole joins an end of one to an end of the other. -/
private theorem mem_ends_of_adj (hC : IsHoleList G C) (hT : IsPathFrom G T s t)
    (hTC : ∀ x ∈ T, x ∈ C) (hT' : IsPathFrom G T' s' t') (hTC' : ∀ x ∈ T', x ∈ C)
    (hdisj : ∀ x ∈ T, x ∉ T') {x y : V} (hx : x ∈ T) (hy : y ∈ T') (hxy : G.Adj x y) :
    (x = s ∨ x = t) ∧ (y = s' ∨ y = t') := by
  constructor <;> by_contra! hne
  · exact not_adj_interior_of_mem (Or.inr hC) hT.isPathList hTC (hTC' y hy)
      (fun hyT => hdisj y hyT hy) (hT.mem_interior_iff.mpr ⟨hx, hne⟩) hxy.symm
  · exact not_adj_interior_of_mem (Or.inr hC) hT'.isPathList hTC' (hTC x hx) (hdisj x hx)
      (hT'.mem_interior_iff.mpr ⟨hy, hne⟩) hxy

/-- Let `T` be a path of a hole with distinct ends. Then its first vertex `s` has at most one
neighbour on the hole outside `T`, since one of its two neighbours is on `T`. -/
private theorem eq_of_adj_first (hC : IsHoleList G C) (hT : IsPathFrom G T s t)
    (hTC : ∀ x ∈ T, x ∈ C) (hst : s ≠ t) {x y : V} (hx : x ∈ C) (hxT : x ∉ T) (hy : y ∈ C)
    (hyT : y ∉ T) (hsx : G.Adj s x) (hsy : G.Adj s y) : x = y := by
  have hs := hT.ends_mem.1
  obtain ⟨u, hu, hsu⟩ := hT.isPathList.exists_adj_mem (hT.two_le_length_of_ends_ne hst) hs
  by_contra hne
  rcases hC.eq_or_eq_of_adj (hTC s hs) hx hy (hTC u hu) hsx hsy hsu hne with rfl | rfl
  exacts [hxT hu, hyT hu]

/-- Let `T` and `T'` be disjoint paths of a hole whose first vertices are adjacent, and suppose the
ends of `T` are distinct. Then the only other possible edge between them joins their last
vertices. -/
private theorem eq_and_eq_or_of_adj (hC : IsHoleList G C) (hT : IsPathFrom G T s t)
    (hTC : ∀ x ∈ T, x ∈ C) (hT' : IsPathFrom G T' s' t') (hTC' : ∀ x ∈ T', x ∈ C) (hst : s ≠ t)
    (hdisj : ∀ x ∈ T, x ∉ T') (hss : G.Adj s s') {x y : V} (hx : x ∈ T) (hy : y ∈ T')
    (hxy : G.Adj x y) : (x = s ∧ y = s') ∨ (x = t ∧ y = t') := by
  have hs := hT.ends_mem.1
  have hs' := hT'.ends_mem.1
  have hdisj' : ∀ y ∈ T', y ∉ T := fun y hy hyT => hdisj y hyT hy
  obtain ⟨rfl | rfl, rfl | rfl⟩ := mem_ends_of_adj hC hT hTC hT' hTC' hdisj hx hy hxy
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, eq_of_adj_first hC hT hTC hst (hTC' y hy) (hdisj' y hy) (hTC' s' hs')
      (hdisj' s' hs') hxy hss⟩
  · exact Or.inr ⟨rfl, by_contra fun hne => hst (eq_of_adj_first hC hT' hTC' hne (hTC s hs)
      (hdisj s hs) (hTC x hx) (hdisj x hx) hss.symm hxy.symm)⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A path of the rim from a neighbour of `f` to a neighbour of `g` with no other edges to `R` is a
transition. -/
theorem Transition.of_adj (hT : IsPathFrom G T s t) (hTC : ∀ x ∈ T, x ∈ C) (hs : G.Adj f s)
    (ht : G.Adj g t) (hR : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y → (x = f ∧ y = s) ∨ (x = g ∧ y = t)) :
    Transition G C R f g T s t :=
  ⟨hT, hTC, fun x hx y hy => ⟨hR x hx y hy, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption⟩⟩

namespace Transition

variable (h : WheelPath G C Y π R f g) (hT : Transition G C R f g T s t)

include hT in
/-- A transition and the path `R` can both be read in the other direction. -/
theorem reverse : Transition G C R.reverse g f T.reverse t s where
  isPathFrom := hT.isPathFrom.reverse
  subset x hx := hT.subset x (List.mem_reverse.mp hx)
  adj_iff := hT.adj_iff.reverse

include h hT

/-- The last vertex of a transition is a neighbour of `g`. -/
theorem adj_right : G.Adj g t :=
  (hT.adj_iff g h.isPathFrom.ends_mem.2 t hT.isPathFrom.ends_mem.2).mpr (Or.inr ⟨rfl, rfl⟩)

/-- A transition has no vertex on `R`. -/
private theorem notMem : ∀ x ∈ T, x ∉ R := fun x hx hxR => h.notMem x hxR (hT.subset x hx)

/-- A transition with distinct ends and the path `R` form a hole. -/
private theorem isHoleList (hst : s ≠ t) : IsHoleList G (T ++ R.reverse) :=
  hT.isPathFrom.isHoleList_append_reverse h.isPathFrom (hT.notMem h) hT.adj_iff.symm
    (Nat.add_le_add (hT.isPathFrom.two_le_length_of_ends_ne hst)
      (h.isPathFrom.two_le_length_of_ends_ne h.ne))

/-- A transition with distinct ends has as many vertices as `R`, up to parity. -/
theorem even_length_add (hst : s ≠ t) : Even (T.length + R.length) := by
  simpa using h.inF6.isBerge.even_of_isHoleList (hT.isHoleList h hst)

/-- If the ends of a transition have opposite wheel parity, then the only `Y`-complete vertices of
the transition are the ends of one edge. -/
theorem exists_edge [Finite V] (hst : π s ≠ π t) :
    ∃ c d, {w | w ∈ T ∧ VertexComplete G w Y} = {c, d} ∧ G.Adj c d := by
  -- the hole and the transition have the same `Y`-complete vertices
  have hmem : ∀ w, VertexComplete G w Y → (w ∈ T ↔ w ∈ T ++ R.reverse) := fun w hwY =>
    ⟨List.mem_append_left _, fun hw => (List.mem_append.mp hw).resolve_right fun hw =>
      h.not_vertexComplete w (List.mem_reverse.mp hw) hwY⟩
  have hodd := (h.isParityColouring.ne_iff_odd hT.isPathFrom hT.subset).mp hst
  rw [listCompleteEdges_congr hmem] at hodd
  obtain ⟨-, c, d, hcd, -, hadj⟩ := exactly_one_yEdge_of_odd h.inF6.isBerge
    h.isWheel.anticonnected (hT.isHoleList h (ne_of_apply_ne π hst)) hodd
  exact ⟨c, d, (Set.ext fun w => and_congr_left (hmem w)).trans hcd, hadj⟩

/-- If the ends of a transition have opposite wheel parity and some vertex `v` of the transition is
`Y`-complete, then the only other `Y`-complete vertex of the transition is a neighbour of `v`. -/
theorem exists_adj_of_vertexComplete [Finite V] (hst : π s ≠ π t) {v : V} (hv : v ∈ T)
    (hvY : VertexComplete G v Y) :
    ∃ e ∈ T, G.Adj v e ∧ ∀ w ∈ T, (VertexComplete G w Y ↔ w = v ∨ w = e) := by
  obtain ⟨c, d, hcd, hadj⟩ := hT.exists_edge h hst
  have hiff : ∀ w ∈ T, (VertexComplete G w Y ↔ w = c ∨ w = d) := fun w hw =>
    (and_iff_right hw).symm.trans (Set.ext_iff.mp hcd w)
  have hc : c ∈ T := (hcd.superset (Or.inl rfl)).1
  have hd : d ∈ T := (hcd.superset (Or.inr rfl)).1
  rcases (hiff v hv).mp hvY with rfl | rfl
  exacts [⟨d, hd, hadj, hiff⟩, ⟨c, hc, hadj.symm, fun w hw => (hiff w hw).trans or_comm⟩]

/-- Suppose two transitions from `s` to `t` cover the rim, and `s` and `t` have opposite wheel
parity. Then no common vertex is `Y`-complete. Otherwise each of them has only one other
`Y`-complete vertex, so the rim has at most three. -/
private theorem not_vertexComplete_of_mem [Finite V] (hT' : Transition G C R f g T' s t)
    (hst : π s ≠ π t) (hcover : ∀ x ∈ C, x ∈ T ∨ x ∈ T') {v : V} (hv : v ∈ T) (hv' : v ∈ T') :
    ¬ VertexComplete G v Y := by
  intro hvY
  obtain ⟨e, -, -, he⟩ := hT.exists_adj_of_vertexComplete h hst hv hvY
  obtain ⟨e', -, -, he'⟩ := hT'.exists_adj_of_vertexComplete h hst hv' hvY
  obtain ⟨w, hw, hwY, hwv, hwe, hwe'⟩ := h.isWheel.exists_vertexComplete_ne v e e'
  rcases hcover w hw with hw | hw
  exacts [((he w hw).mp hwY).elim hwv hwe, ((he' w hw).mp hwY).elim hwv hwe']

/-- Suppose the ends `s` and `t` of a transition have opposite wheel parity, are not adjacent and
are not `Y`-complete. Then the interior of the transition is a path with at least two vertices. Its
only `Y`-complete vertices are the ends of an edge, and its only edges to the path `s-R-t` join its
first vertex to `s` and its last vertex to `t`. -/
private theorem exists_side [Finite V] (hst : π s ≠ π t) (hadj : ¬ G.Adj s t)
    (hsY : ¬ VertexComplete G s Y) (htY : ¬ VertexComplete G t Y) :
    ∃ q r, IsPathFrom G (interior T) q r ∧ 2 ≤ (interior T).length ∧
      JoinedAtEnds G (s :: (R ++ [t])) s t (interior T) q r ∧
      ∃ c d, {w | w ∈ interior T ∧ VertexComplete G w Y} = {c, d} ∧ G.Adj c d := by
  have hne := ne_of_apply_ne π hst
  obtain ⟨hs, ht⟩ := hT.isPathFrom.ends_mem
  obtain ⟨q, r, hqr, hq, hr⟩ :=
    hT.isPathFrom.exists_interior_ends (hT.isPathFrom.three_le_length_of_not_adj hne hadj)
  have hmem := fun y => hT.isPathFrom.mem_interior_iff (x := y)
  obtain ⟨c, d, hcd, hcdG⟩ := hT.exists_edge h hst
  have hcd' : {w | w ∈ interior T ∧ VertexComplete G w Y} = {c, d} :=
    (Set.ext fun w => and_congr_left fun hwY => ⟨fun hw => interior_subset hw, fun hw =>
      (hmem w).mpr ⟨hw, fun he => hsY (he ▸ hwY), fun he => htY (he ▸ hwY)⟩⟩).trans hcd
  refine ⟨q, r, hqr, two_le_length_of_mem_ne (hcd'.superset (Or.inl rfl)).1
    (hcd'.superset (Or.inr rfl)).1 hcdG.ne, fun x hx y hy => ?_, c, d, hcd', hcdG⟩
  rcases mem_cons_append_singleton.mp hx with rfl | hx | rfl
  · simp [hq y hy, hne]
  · obtain ⟨hyT, hys, hyt⟩ := (hmem y).mp hy
    have hxs : x ≠ s := fun he => h.notMem x hx (he ▸ hT.subset s hs)
    have hxt : x ≠ t := fun he => h.notMem x hx (he ▸ hT.subset t ht)
    simp [hT.adj_iff x hx y hyT, hys, hyt, hxs, hxt]
  · simp [hr y hy, hne.symm]

/-- The two paths of the rim between two nonadjacent vertices of opposite wheel parity are not both
transitions. If one of the two ends is `Y`-complete, then the rim has at most three `Y`-complete
vertices. Otherwise the rim and the path through `R` between these two vertices form a crossed
cycle. -/
theorem false_of_same_ends [Finite V] (hT' : Transition G C R f g T' s t) (hst : π s ≠ π t)
    (hadj : ¬ G.Adj s t) (hcover : ∀ x ∈ C, x ∈ T ∨ x ∈ T')
    (hmeet : ∀ x ∈ T, x ∈ T' → x = s ∨ x = t) : False := by
  have hne := ne_of_apply_ne π hst
  obtain ⟨hs, ht⟩ := hT.isPathFrom.ends_mem
  obtain ⟨hs', ht'⟩ := hT'.isPathFrom.ends_mem
  obtain ⟨hf, hg⟩ := h.isPathFrom.ends_mem
  have hsY := hT.not_vertexComplete_of_mem h hT' hst hcover hs hs'
  have htY := hT.not_vertexComplete_of_mem h hT' hst hcover ht ht'
  have hP : IsPathFrom G (s :: (R ++ [t])) s t := h.isPathFrom.cons_concat
    ((hT.adj_iff.symm s hs f hf).mpr (Or.inl ⟨rfl, rfl⟩))
    ((hT.adj_iff.symm t ht g hg).mpr (Or.inr ⟨rfl, rfl⟩))
    hadj hne
    (fun x hx hxf hsx => by simpa [hxf, hne] using (hT.adj_iff.symm s hs x hx).mp hsx)
    (fun x hx hxg htx => by simpa [hxg, hne.symm] using (hT.adj_iff.symm t ht x hx).mp htx)
  obtain ⟨_, _, hQ, h2, hadj₁, c, d, hcd, hcdG⟩ := hT.exists_side h hst hadj hsY htY
  obtain ⟨_, _, hQ', h2', hadj₂, c', d', hcd', hcdG'⟩ := hT'.exists_side h hst hadj hsY htY
  obtain ⟨w, hw, hwY⟩ := crossing_path_hits_yComplete h.inF6
    ⟨hP, hQ, hQ', hne, h2, h2', hadj₁, hadj₂, fun x hx y hy => by
      obtain ⟨hxT, hxs, hxt⟩ := hT.isPathFrom.mem_interior_iff.mp hx
      exact not_adj_interior_of_mem (Or.inr h.isHoleList) hT'.isPathFrom.isPathList hT'.subset
        (hT.subset x hxT) (fun hxT' => (hmeet x hxT hxT').elim hxs hxt) hy⟩
    h.isWheel.anticonnected hcd hcdG hcd' hcdG'
  rcases mem_cons_append_singleton.mp hw with rfl | hw | rfl
  exacts [hsY hwY, h.not_vertexComplete w hw hwY, htY hwY]

variable (hT' : Transition G C R f g T' s' t')
include hT'

/-- There are no two disjoint transitions with distinct ends whose first vertices are adjacent. If
their last vertices are not adjacent, then the two transitions form a path of odd length whose ends
are both adjacent to `g`. Otherwise the two transitions and `R` form a long prism. -/
theorem false_of_adj (hst : s ≠ t) (hst' : s' ≠ t') (hdisj : ∀ x ∈ T, x ∉ T')
    (hss : G.Adj s s') : False := by
  have hC := h.isHoleList
  have hedge := fun {x y : V} => eq_and_eq_or_of_adj (x := x) (y := y) hC hT.isPathFrom hT.subset
    hT'.isPathFrom hT'.subset hst hdisj hss
  obtain ⟨hs, ht⟩ := hT.isPathFrom.ends_mem
  obtain ⟨hs', ht'⟩ := hT'.isPathFrom.ends_mem
  have hg := h.isPathFrom.ends_mem.2
  by_cases htt : G.Adj t t'
  · refine h.inF6.not_isLongPrism ⟨_, _, _, isPrism_of_paths hst hst' h.ne hT.isPathFrom
      hT'.isPathFrom h.isPathFrom (fun x hx y hy => ⟨hedge hx hy, ?_⟩) hT.adj_iff.symm
      hT'.adj_iff.symm, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
    · by_contra! hlen
      have h1 := hT.isPathFrom.adj_ends_iff.mpr
        ((hlen 0).antisymm (hT.isPathFrom.one_le_pathLength_of_ends_ne hst))
      have h2 := hT'.isPathFrom.adj_ends_iff.mpr
        ((hlen 1).antisymm (hT'.isPathFrom.one_le_pathLength_of_ends_ne hst'))
      exact hC.no_four_cycle h.five_le_length (hT.subset _ hs) (hT.subset _ ht)
        (hT'.subset _ ht') (hT'.subset _ hs') (fun he => hdisj _ hs (he ▸ ht'))
        (fun he => hdisj _ ht (he ▸ hs')) h1 htt h2.symm hss.symm
  · have hP := hT.isPathFrom.reverse.append hT'.isPathFrom
      (fun x hx => hdisj x (List.mem_reverse.mp hx)) fun x hx y hy =>
        ⟨fun hxy => (hedge (List.mem_reverse.mp hx) hy hxy).resolve_right
          fun he => htt (he.1 ▸ he.2 ▸ hxy), fun he => he.1 ▸ he.2 ▸ hss⟩
    have heven := even_pathLength_of_common_neighbour h.inF6.isBerge hP htt
      (hT.adj_right h) (hT'.adj_right h) fun x hx hgx => by
        obtain ⟨hx, hxt, hxt'⟩ := hP.mem_interior_iff.mp hx
        rcases List.mem_append.mp hx with hx | hx
        · simpa [h.ne.symm, hxt] using (hT.adj_iff g hg x (List.mem_reverse.mp hx)).mp hgx
        · simpa [h.ne.symm, hxt'] using (hT'.adj_iff g hg x hx).mp hgx
    have h1 := hT.even_length_add h hst
    have h2 := hT'.even_length_add h hst'
    have h3 := hT.isPathFrom.isPathList.length_pos
    rw [pathLength, List.length_append, List.length_reverse] at heven
    rw [Nat.even_iff] at *
    omega

/-- There are no two disjoint transitions whose ends have opposite wheel parity, unless the first
vertex of one is adjacent to the last vertex of the other. If there are no edges between them, then
they form a crossed cycle with `R`, and `R` contains no `Y`-complete vertex. -/
theorem false_of_disjoint [Finite V] (hst : π s ≠ π t) (hst' : π s' ≠ π t')
    (hdisj : ∀ x ∈ T, x ∉ T') (hs : ¬ G.Adj s t') (ht : ¬ G.Adj t s') : False := by
  have hne := ne_of_apply_ne π hst
  have hne' := ne_of_apply_ne π hst'
  by_cases hss : G.Adj s s'
  · exact hT.false_of_adj h hT' hne hne' hdisj hss
  by_cases htt : G.Adj t t'
  · exact hT.reverse.false_of_adj h.reverse hT'.reverse hne.symm hne'.symm
      (by simpa using hdisj) htt
  obtain ⟨c, d, hcd, hadj⟩ := hT.exists_edge h hst
  obtain ⟨c', d', hcd', hadj'⟩ := hT'.exists_edge h hst'
  obtain ⟨w, hw, hwY⟩ := crossing_path_hits_yComplete h.inF6 ⟨h.isPathFrom, hT.isPathFrom,
    hT'.isPathFrom, h.ne, hT.isPathFrom.two_le_length_of_ends_ne hne,
    hT'.isPathFrom.two_le_length_of_ends_ne hne', hT.adj_iff, hT'.adj_iff, fun x hx y hy hxy => by
      obtain ⟨rfl | rfl, rfl | rfl⟩ := mem_ends_of_adj h.isHoleList hT.isPathFrom hT.subset
        hT'.isPathFrom hT'.subset hdisj hx hy hxy <;> contradiction⟩
    h.isWheel.anticonnected hcd hadj hcd' hadj'
  exact h.not_vertexComplete w hw hwY

end Transition

/-! ### Example -/

section Example

/-- The graph of the example below: the hole `0, 1, 2, 3` together with the edge `45`, where `4` is
adjacent to `0` and `5` is adjacent to `1`. -/
private def transitionWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b => (a.val < 4 ∧ b.val = (a.val + 1) % 4) ∨ (a = 4 ∧ b = 5) ∨
    (a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)

private instance : DecidableRel transitionWitness.Adj := fun a b => by
  unfold transitionWitness; infer_instance

/-- The rim path `0-1` is a transition for the path `4-5`. -/
example : Transition transitionWitness [0, 1, 2, 3] [4, 5] 4 5 [0, 1] 0 1 where
  isPathFrom := isPathFrom_pair (by decide)
  subset := by decide
  adj_iff := by unfold JoinedAtEnds; decide

end Example

end PaperLib.PerfectGraph
