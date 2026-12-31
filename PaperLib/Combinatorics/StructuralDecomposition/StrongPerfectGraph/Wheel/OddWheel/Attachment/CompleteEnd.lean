/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.RimArm
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteTriple
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke

/-!
# Three consecutive complete vertices at the first end

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `R` be a path from `f` to `g` off the
rim. Suppose `z` and its two rim neighbours are `Y`-complete, `z` is adjacent to `f` and to no other
vertex of `R`, and `g` has a rim neighbour outside these three vertices. This file shows that the
two rim neighbours of `z` cannot both be joined to `g` by a side path.

For the proof, walk along the rim from a neighbour `p` of `g` to a `Y`-complete vertex `q`, outside
the three vertices. The path from `z` through `R`, `p` and `q` and the path from a side path through
`g`, `p` and `q` both have `Y`-complete ends, and their lengths have different parity. This is
impossible when the walk stays away from the side path. So the walk touches both side paths. But
then `q` is the only `Y`-complete rim vertex outside the three vertices, and the rim has an odd
number of `Y`-complete edges.

## Main definitions

* `CompleteEnd`: the assumptions on `z`
* `SidePath`: a path from a rim neighbour of `z` to `g`

## Main results

* `RimArm.sidePath`: an arm of the rim that gives a side path
* `CompleteEnd.false_of_sidePaths`: there are no two side paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ}
  {R T P T' P' D : List V} {f g z a b p q : V}

/-- This structure collects the hypotheses of one case of statement 16.2. The rim vertex `z` and its
rim neighbours are `Y`-complete, and `f` is the only neighbour of `z` on the path `R`. Every other
rim neighbour of `R` has wheel parity opposite to `z`, and if it is not adjacent to `z`, then `g` is
its only neighbour on `R`. -/
structure CompleteEnd (G : SimpleGraph V) (C : List V) (Y : Set V) (π : V → ℕ) (R : List V)
    (f g z : V) : Prop extends WheelPath G C Y π R f g where
  /-- The vertex `z` is on the rim. -/
  mem : z ∈ C
  /-- The vertex `z` is `Y`-complete. -/
  vertexComplete : VertexComplete G z Y
  /-- The rim neighbours of `z` are `Y`-complete. -/
  vertexComplete_of_adj : ∀ x ∈ C, G.Adj z x → VertexComplete G x Y
  /-- The only neighbour of `z` on `R` is `f`. -/
  adj_iff : ∀ x ∈ R, (G.Adj x z ↔ x = f)
  /-- Every rim neighbour of `R` other than `z` has a colour different from that of `z`. -/
  ne_of_adj : ∀ x ∈ R, ∀ c ∈ C, G.Adj x c → c = z ∨ π c ≠ π z
  /-- A rim neighbour of a vertex of `R` other than `g` is `z` or a neighbour of `z`. -/
  adj_of_adj : ∀ x ∈ R, x ≠ g → ∀ c ∈ C, G.Adj x c → c = z ∨ G.Adj z c

/-- This structure collects the properties of a path `P` from a rim neighbour `a` of `z` to `g` that
are used in this file. Every vertex of `P` is on a rim path `T` through `a` or is a vertex of `R`
other than `f`. The length of `P` has the same parity as the length of `R`, and `a` is the only
`Y`-complete vertex of `T`. -/
structure SidePath (G : SimpleGraph V) (C : List V) (Y : Set V) (R : List V) (f g z a : V)
    (T P : List V) : Prop where
  /-- The list `T` is a path. -/
  isPathList : IsPathList G T
  /-- The vertex `a` is a neighbour of `z`. -/
  adj : G.Adj z a
  /-- The vertex `a` is on `T`. -/
  mem : a ∈ T
  /-- Every vertex of `T` is a rim vertex other than `z`. -/
  subset : ∀ x ∈ T, x ∈ C ∧ x ≠ z
  /-- The only `Y`-complete vertex of `T` is `a`. -/
  eq_of_vertexComplete : ∀ x ∈ T, VertexComplete G x Y → x = a
  /-- The list `P` is a path from `a` to `g`. -/
  isPathFrom : IsPathFrom G P a g
  /-- Every vertex of `P` is on `T` or is a vertex of `R` other than `f`. -/
  mem_or : ∀ x ∈ P, x ∈ T ∨ x ∈ R ∧ x ≠ f
  /-- The numbers of vertices of `P` and `R` have the same parity. -/
  even_length_add : Even (P.length + R.length)

/-- Let `z` be `Y`-complete, and suppose an arm at `z`, extended by `z`, is a transition with ends
of opposite wheel parity. Then the arm followed by `g` is a side path. -/
theorem RimArm.sidePath [Finite V] (hT : RimArm G C g z a p T) (hz : IsRimNeighbours G C z a b)
    (h : WheelPath G C Y π R f g) (hzT : Transition G C R f g (z :: T) z p) (hzp : π z ≠ π p)
    (hzY : VertexComplete G z Y) : SidePath G C Y R f g z a T (T ++ [g]) where
  isPathList := hT.isPathFrom.isPathList
  adj := hz.adj_left
  mem := hT.isPathFrom.ends_mem.1
  subset x hx := ⟨hT.subset x hx, ne_of_mem_of_not_mem hx hT.notMem⟩
  eq_of_vertexComplete x hx := (hT.vertexComplete_iff hz h hzT hzp hzY x hx).mp
  isPathFrom := by
    have hg := h.isPathFrom.ends_mem.2
    exact hT.isPathFrom.concat hT.adj_last (fun hgT => h.notMem g hg (hT.subset g hgT))
      fun x hx hxp hgx => hxp ((hT.adj_iff x hx).mp hgx)
  mem_or x hx := (List.mem_append.mp hx).imp_right fun hx => by
    rw [List.mem_singleton.mp hx]
    exact ⟨h.isPathFrom.ends_mem.2, h.ne.symm⟩
  even_length_add := by simpa using hzT.even_length_add h (ne_of_apply_ne π hzp)

namespace WheelPath

variable (h : WheelPath G C Y π R f g)
include h

/-- Some `Y`-complete rim vertex other than `z` has the colour of `z`: some `Y`-complete edge avoids
`z`, and its ends have different colours. -/
private theorem exists_vertexComplete_eq (z : V) :
    ∃ u ∈ C, VertexComplete G u Y ∧ u ≠ z ∧ π u = π z := by
  obtain ⟨u, hu, v, hv, huz, hvz, huv⟩ := h.isWheel.exists_edgeComplete_ne z
  by_cases hπ : π u = π z
  · exact ⟨u, hu, huv.2.1, huz, hπ⟩
  · refine ⟨v, hv, huv.2.2, hvz, by_contra fun hπ' => ?_⟩
    exact (h.ne_iff_edgeComplete hu hv huv.1).mpr huv (h.isParityColouring.eq_of_ne hπ hπ')

/-- If the ends of a rim path have different colours and no other vertex of the path is
`Y`-complete, then the ends are adjacent, since the path has a `Y`-complete edge. -/
private theorem adj_of_ne {s t : V} (hD : IsPathFrom G D s t) (hDC : ∀ x ∈ D, x ∈ C)
    (hDY : ∀ x ∈ D, VertexComplete G x Y → x = s ∨ x = t) (hst : π s ≠ π t) : G.Adj s t := by
  by_contra hadj
  rw [h.isParityColouring.ne_iff_odd hD hDC, listCompleteEdges_eq_empty_of_not_adj hDY hadj] at hst
  simp at hst

/-- Suppose the rim vertex `z` and its rim neighbours `a` and `b` are `Y`-complete. Then for every
`q` there is a `Y`-complete rim vertex other than `z`, `a`, `b` and `q`. Otherwise `q` has the
colour of `z`, so its colour differs from the colours of `a` and `b`. The rim path from `q` to `b`
that avoids `z` and `a` shows that `q` is adjacent to `b`. In the same way `q` is adjacent to `a`,
so `z`, `a`, `q` and `b` form a cycle. -/
private theorem exists_vertexComplete_ne (ht : IsCompleteTriple G C Y a z b) (q : V) :
    ∃ v ∈ C, VertexComplete G v Y ∧ v ≠ z ∧ v ≠ a ∧ v ≠ b ∧ v ≠ q := by
  by_contra! hall
  have hz := ht.toIsRimNeighbours
  have hC := h.isHoleList
  have hza := (h.ne_iff_edgeComplete hz.mem hz.left_mem hz.adj_left).mpr
    ⟨hz.adj_left, ht.vertexComplete_middle, ht.vertexComplete_left⟩
  have hzb := (h.ne_iff_edgeComplete hz.mem hz.right_mem hz.adj_right).mpr
    ⟨hz.adj_right, ht.vertexComplete_middle, ht.vertexComplete_right⟩
  obtain ⟨u, hu, huY, huz, hπu⟩ := h.exists_vertexComplete_eq z
  have hua : u ≠ a := fun he => hza (he ▸ hπu.symm)
  have hub : u ≠ b := fun he => hzb (he ▸ hπu.symm)
  obtain rfl := hall u hu huY huz hua hub
  have key : ∀ {a b : V}, IsRimNeighbours G C z a b → u ≠ a → π z ≠ π b →
      (∀ x ∈ C, VertexComplete G x Y → x ≠ z → x ≠ a → x ≠ b → x = u) → G.Adj u b := by
    intro a b hz hua hzb hall
    obtain ⟨L, hL, -, hLC, -⟩ := hz.exists_path_avoiding hC
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hLC u).mpr ⟨hu, huz⟩)
    refine h.adj_of_ne (hL.drop hk)
      (fun x hx => ((hLC x).mp (List.mem_of_mem_drop hx)).1) (fun x hx hxY => ?_) (hπu.trans_ne hzb)
    obtain ⟨hxC, hxz⟩ := (hLC x).mp (List.mem_of_mem_drop hx)
    have hxa : x ≠ a := fun he => hL.notMem_drop_head (hL.pos_of_getElem_ne hk hua) (he ▸ hx)
    exact or_iff_not_imp_right.mpr (hall x hxC hxY hxz hxa)
  exact hC.no_four_cycle h.five_le_length hz.mem hz.left_mem hu hz.right_mem huz.symm hz.ne
    hz.adj_left (key hz.symm hub hza fun x hx hxY hxz hxb hxa => hall x hx hxY hxz hxa hxb).symm
    (key hz hua hzb hall) hz.adj_right.symm

end WheelPath

/-- This structure collects the properties of the walk along the rim in this proof. The list `D` is
a rim path from `p` to `q` that contains neither `z` nor a neighbour of `z`. It is a spoke for `g`,
so `p` is its only neighbour of `g`, and `q` is its only `Y`-complete vertex. -/
private structure FarPath (G : SimpleGraph V) (C : List V) (Y : Set V) (g z p q : V) (D : List V) :
    Prop extends IsSpoke G Y g D p q where
  subset : ∀ x ∈ D, x ∈ C ∧ x ≠ z ∧ ¬ G.Adj z x

namespace CompleteEnd

variable (h : CompleteEnd G C Y π R f g z)
include h

/-- Let `Q` be a path from `u` to `g` such that every vertex of `Q` is on `R` or has no contact with
`D`. Then `Q` followed by `D` is a path. If `u` is the only `Y`-complete vertex of `Q`, then only
the ends of the longer path are `Y`-complete. -/
private theorem isPathFrom_append {Q : List V} {u : V} (hD : FarPath G C Y g z p q D)
    (hQ : IsPathFrom G Q u g) (hQD : ∀ x ∈ Q, x ∈ R ∨ ∀ y ∈ D, x ≠ y ∧ ¬ G.Adj x y)
    (hQY : ∀ x ∈ Q, VertexComplete G x Y → x = u) :
    IsPathFrom G (Q ++ D) u q ∧ ∀ w ∈ interior (Q ++ D), ¬ VertexComplete G w Y := by
  have hQD' : IsPathFrom G (Q ++ D) u q := by
    refine hQ.append hD.isPathFrom (fun x hx hxD => ?_) fun x hx y hy => ⟨fun hxy => ?_, ?_⟩
    · exact (hQD x hx).elim (fun hxR => h.notMem x hxR (hD.subset x hxD).1)
        fun hxD' => (hxD' x hxD).1 rfl
    · have hxR := (hQD x hx).resolve_right fun hxD => (hxD y hy).2 hxy
      obtain ⟨hyC, hyz, hzy⟩ := hD.subset y hy
      obtain rfl : x = g := by_contra fun hxg => (h.adj_of_adj x hxR hxg y hyC hxy).elim hyz hzy
      exact ⟨rfl, (hD.adj_iff y hy).mp hxy⟩
    · rintro ⟨rfl, rfl⟩
      exact hD.adj
  exact ⟨hQD', hQD'.not_vertexComplete_interior_of_only_ends fun w hw hwY =>
    (List.mem_append.mp hw).imp (fun hw => hQY w hw hwY)
      fun hw => (hD.vertexComplete_iff w hw).mp hwY⟩

/-- The path `z-R` followed by `D` has even length. Otherwise it has length three and every
`Y`-complete vertex has a neighbour on `R`, since only its ends are `Y`-complete. But some
`Y`-complete rim vertex other than `z` has the colour of `z`. -/
private theorem even_length_add_of_farPath [Finite V] (hD : FarPath G C Y g z p q D) :
    Even (R.length + D.length) := by
  have hq := hD.isPathFrom.ends_mem.2
  have hzR : z ∉ R := fun hzR => h.notMem z hzR h.mem
  obtain ⟨hB, hBY⟩ := h.isPathFrom_append hD (h.isPathFrom.cons_of_seesOnly ⟨hzR,
      fun x hx => (G.adj_comm z x).trans (h.adj_iff x hx)⟩)
    (List.forall_mem_cons.mpr ⟨Or.inr fun y hy => ⟨(hD.subset y hy).2.1.symm, (hD.subset y hy).2.2⟩,
      fun x hx => Or.inl hx⟩) fun x hx hxY =>
      (List.mem_cons.mp hx).resolve_right fun hxR => h.not_vertexComplete x hxR hxY
  have hRlen := h.isPathFrom.two_le_length_of_ends_ne h.ne
  have hDlen := hD.isPathFrom.isPathList.length_pos
  have hlen : R.length + D.length = pathLength (z :: R ++ D) := by
    rw [pathLength, List.length_append, List.length_cons]
    omega
  have hY := h.isWheel.anticonnected
  rw [hlen]
  by_contra hodd
  have hD1 : D.length = 1 := by
    by_contra hne
    exact hodd (even_pathLength_of_complete_ends h.inF6.toInF5 hB (by omega) hY hBY
      h.vertexComplete hD.complete)
  -- a `Y`-complete vertex with the colour of `z` has no neighbour on `R`
  obtain ⟨u, hu, huY, huz, hπ⟩ := h.exists_vertexComplete_eq z
  obtain ⟨w, hw, huw⟩ := exists_interior_adj_of_odd_path h.inF6.isBerge hB
    (Nat.not_even_iff_odd.mp hodd) (by omega) hY hBY h.vertexComplete hD.complete huY
  obtain ⟨hw, hwz, hwq⟩ := hB.mem_interior_iff.mp hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (h.ne_of_adj w ((List.mem_cons.mp hw).resolve_left hwz) u hu huw.symm).elim huz
      fun hne => hne hπ
  · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hD1
    exact hwq ((List.mem_singleton.mp hw).trans (List.mem_singleton.mp hq).symm)

/-- Suppose the rim part `T` of a side path has no common vertex with `D` and no edge to `D`. Then
the side path followed by `D` has even length, since only its ends are `Y`-complete and `z` has no
neighbour inside it. -/
private theorem even_pathLength_append [Finite V] (hP : SidePath G C Y R f g z a T P)
    (hD : FarPath G C Y g z p q D) (hTD : ∀ x ∈ T, ∀ y ∈ D, x ≠ y ∧ ¬ G.Adj x y) :
    Even (pathLength (P ++ D)) := by
  have haC := (hP.subset a hP.mem).1
  have hY : ∀ x ∈ P, VertexComplete G x Y → x = a := fun x hx hxY =>
    hP.eq_of_vertexComplete x ((hP.mem_or x hx).resolve_right fun hxR =>
      h.not_vertexComplete x hxR.1 hxY) hxY
  obtain ⟨hA, hAY⟩ := h.isPathFrom_append hD hP.isPathFrom
    (fun x hx => (hP.mem_or x hx).symm.imp And.left (hTD x)) hY
  have hPlen := hP.isPathFrom.two_le_length_of_ends_ne
    (ne_of_mem_of_not_mem haC (h.notMem g h.isPathFrom.ends_mem.2))
  have hDlen := hD.isPathFrom.isPathList.length_pos
  refine even_pathLength_of_no_interior_adj h.inF6.isBerge hA
    (by rw [pathLength, List.length_append]; omega) h.isWheel.anticonnected hAY
    (h.vertexComplete_of_adj a haC hP.adj)
    hD.complete h.vertexComplete fun w hw hzw => ?_
  obtain ⟨hw, hwa, -⟩ := hA.mem_interior_iff.mp hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases hP.mem_or w hw with hwT | hwR
    · exact hwa (hY w hw (h.vertexComplete_of_adj w (hP.subset w hwT).1 hzw))
    · exact hwR.2 ((h.adj_iff w hwR.1).mp hzw.symm)
  · exact (hD.subset w hw).2.2 hzw

/-- The path `D` and the rim part `T` of a side path form a connected set. Otherwise they have no
common vertex and no edge between them, so the side path followed by `D` has even length. But the
path `z-R` followed by `D` also has even length, which contradicts the parity of the side path. -/
private theorem connectedSet_union_sidePath [Finite V] (hP : SidePath G C Y R f g z a T P)
    (hD : FarPath G C Y g z p q D) : ConnectedSet G ({x | x ∈ T} ∪ {x | x ∈ D}) := by
  have hunion := hP.isPathList.connectedSet_setOf_mem.union
    hD.isPathFrom.isPathList.connectedSet_setOf_mem
  by_contra hcon
  have h1 := h.even_pathLength_append hP hD fun x hx y hy =>
    ⟨fun he => hcon (hunion (Or.inl ⟨x, hx, he ▸ hy⟩)),
      fun hxy => hcon (hunion (Or.inr ⟨x, hx, y, hy, hxy⟩))⟩
  have h2 := h.even_length_add_of_farPath hD
  have h3 := hP.even_length_add
  have h4 := hD.isPathFrom.isPathList.length_pos
  rw [pathLength, List.length_append] at h1
  rw [Nat.even_iff] at *
  omega

/-- Suppose `g` has a rim neighbour other than `z` that is not adjacent to `z`. Then the two rim
neighbours of `z` do not both have side paths. Otherwise some rim path `D` from a neighbour of `g`
to a `Y`-complete vertex `q` touches the rim parts of both side paths. So every rim vertex other
than `z` is on one of these three paths, and `q` is the only `Y`-complete rim vertex other than `z`
and its neighbours. -/
theorem false_of_sidePaths [Finite V] (hz : IsRimNeighbours G C z a b)
    (hP : SidePath G C Y R f g z a T P) (hP' : SidePath G C Y R f g z b T' P')
    (hg : ∃ x ∈ C, G.Adj g x ∧ x ≠ z ∧ ¬ G.Adj z x) : False := by
  have hC := h.isHoleList
  obtain ⟨x, hx, hgx, hxz, hzx⟩ := hg
  obtain ⟨y, hy, hyY, hyz, hya, hyb⟩ := h.isWheel.exists_vertexComplete_ne z a b
  have hxzab : x ∉ ({z, a, b} : Set V) := by
    rintro (rfl | rfl | rfl)
    exacts [hxz rfl, hzx hz.adj_left, hzx hz.adj_right]
  -- the rim without `z` and its neighbours is connected
  obtain ⟨D, p, q, hD, hDC, hDg, hDY⟩ := (hz.isFrame_rim hC
    h.five_le_length).connectedSet.exists_path_between (L := G.Adj g) (R := (VertexComplete G · Y))
    ⟨x, ⟨hx, hxzab⟩, hgx⟩ ⟨y, ⟨hy, by simp [hyz, hya, hyb]⟩, hyY⟩
  have hD : FarPath G C Y g z p q D := ⟨⟨hD, hDg, hDY⟩, fun v hv => ⟨(hDC v hv).1,
    fun he => (hDC v hv).2 (Or.inl he),
    fun hzv => (hDC v hv).2 (Or.inr (hz.eq_or_eq v (hDC v hv).1 hzv))⟩⟩
  have hp := hD.isPathFrom.ends_mem.1
  obtain ⟨w, hw, hwY, hwz, hwa, hwb, hwq⟩ := h.exists_vertexComplete_ne
    ⟨hz, h.vertexComplete_of_adj a hz.left_mem hz.adj_left, h.vertexComplete,
      h.vertexComplete_of_adj b hz.right_mem hz.adj_right⟩ q
  have hvD : ∀ v ∈ D, v ∈ C ∧ v ≠ z := fun v hv => ⟨(hD.subset v hv).1, (hD.subset v hv).2.1⟩
  have hconn := (h.connectedSet_union_sidePath hP hD).union
    (h.connectedSet_union_sidePath hP' hD) (Or.inl ⟨p, Or.inr hp, Or.inr hp⟩)
  rcases hz.mem_of_connectedSet hC hconn
    (fun v hv => hv.elim (·.elim (hP.subset v) (hvD v)) (·.elim (hP'.subset v) (hvD v)))
    (Or.inl (Or.inl hP.mem)) (Or.inr (Or.inl hP'.mem)) hw hwz with (hw | hw) | hw | hw
  exacts [hwa (hP.eq_of_vertexComplete w hw hwY), hwq ((hD.vertexComplete_iff w hw).mp hwY),
    hwb (hP'.eq_of_vertexComplete w hw hwY), hwq ((hD.vertexComplete_iff w hw).mp hwY)]

end CompleteEnd

section Example

/-- The graph of the example below: the hole `0, 1, 2, 3, 4, 5` with the path `6-7`, where `6` is
adjacent to `0` and `7` is adjacent to `3`, and with the vertex `8`, which is adjacent to `0`, `1`
and `5`. -/
private def sideWitness : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b => (a.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ b = 7) ∨
    (a = 6 ∧ b = 0) ∨ (a = 7 ∧ b = 3) ∨ (a = 8 ∧ (b = 0 ∨ b = 1 ∨ b = 5))

private instance : DecidableRel sideWitness.Adj := fun a b => by
  unfold sideWitness; infer_instance

/-- Walk along the hole from the neighbour `1` of `0` to the neighbour `3` of `7`. The path
`1-2-3-7` is a side path at `0`, since `1` is the only neighbour of `8` on the rim path `1-2-3`. -/
example : SidePath sideWitness [0, 1, 2, 3, 4, 5] {8} [6, 7] 6 7 0 1 [1, 2, 3] [1, 2, 3, 7] where
  isPathList := (IsPathFrom.cons_of_seesOnly (isPathFrom_pair (u := 2) (v := 3)
    (by decide)) ⟨by decide, by decide⟩).isPathList
  adj := by decide
  mem := by decide
  subset := by decide
  eq_of_vertexComplete := by simp only [vertexComplete_singleton]; decide
  isPathFrom := IsPathFrom.cons_of_seesOnly (IsPathFrom.cons_of_seesOnly
    (isPathFrom_pair (by decide)) ⟨by decide, by decide⟩) ⟨by decide, by decide⟩
  mem_or := by decide
  even_length_add := by decide

end Example

end PaperLib.PerfectGraph
