/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Parity of complete edges

Let `X` be an anticonnected set in a Berge graph, let `P` be a path or hole, and let `Q` be a
subpath with `X`-complete ends. Then the number of `X`-complete edges of `Q` has the parity of the
length of `Q`, or the ends of `Q` are the only `X`-complete vertices of `P`. For a hole, the number
of complete edges is even, or there are exactly two complete vertices and they are adjacent.

## Main results

* `completeEdge_parity`: the parity statement
* `odd_ncard_listCompleteEdges_of_no_interior_adj`: an odd path with complete ends has an odd number
  of complete edges when a complete vertex misses its interior
* `even_completeEdges_of_three`, `even_completeEdges_of_not_adj`: with three complete vertices, or
  two nonadjacent ones, a hole has an even number of complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X : Set V} {p q : List V}

/-- Let `q` be a path inside a path or hole `p`, with `X`-complete ends `a` and `b`. Then the number
of `X`-complete edges of `q` has the parity of the length of `q`, or `a` and `b` are the only
`X`-complete vertices of `p`. -/
private theorem completeEdge_parity_or_only_ends [Finite V] (hG : IsBerge G)
    (hX : AnticonnectedSet G X) (hp : IsPathList G p ∨ IsHoleList G p) (hqp : ∀ x ∈ q, x ∈ p)
    {a b : V} (hq : IsPathFrom G q a b) (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    (listCompleteEdges G X q).ncard % 2 = pathLength q % 2 ∨
      ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b := by
  refine (completeEdge_parity_or_exists_interior_adj hG hX hq ha hb).imp_right fun h w hw hwX => ?_
  by_contra! hne
  obtain ⟨hwi, x, hx, hwx⟩ := h.2 w hwX
  exact not_adj_interior_of_mem hp hq.isPathList hqp hw
    (fun hwq => hwi (hq.mem_interior_iff.mpr ⟨hwq, hne⟩)) hx hwx

/-- The two paths inside a hole between two nonadjacent vertices together have all edges of the
hole, and they have no common edge. -/
private theorem ncard_listCompleteEdges_eq_add [Finite V] {C P Q : List V} (hC : IsHoleList G C)
    {u v : V}
    (hP : IsPathFrom G P u v) (hQ : IsPathFrom G Q u v) (hadj : ¬ G.Adj u v)
    (hmem : ∀ x, x ∈ C ↔ x ∈ P ∨ x ∈ Q) (hPQ : ∀ x ∈ P, x ∈ Q → x = u ∨ x = v) :
    (listCompleteEdges G X C).ncard =
      (listCompleteEdges G X P).ncard + (listCompleteEdges G X Q).ncard := by
  have hends : ∀ x, x = u ∨ x = v → x ∈ P ∧ x ∈ Q := by
    rintro x (rfl | rfl)
    exacts [⟨hP.ends_mem.1, hQ.ends_mem.1⟩, ⟨hP.ends_mem.2, hQ.ends_mem.2⟩]
  -- an edge of the hole has both ends on the same path
  have hedge : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → x ∈ P → y ∉ P → x ∈ Q := by
    intro x _ y hy hxy hx hyP
    by_contra hxQ
    exact not_adj_interior_of_mem (Or.inr hC) hP.isPathList (fun z hz => (hmem z).mpr (Or.inl hz))
      hy hyP (hP.mem_interior_iff.mpr ⟨hx, not_or.mp fun h => hxQ (hends x h).2⟩) hxy.symm
  rw [← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, y, hy, rfl, hE⟩
      by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
      · exact Or.inl ⟨x, hxP, y, hyP, rfl, hE⟩
      · exact Or.inr ⟨x, hedge x hx y hy hE.1 hxP hyP, y, ((hmem y).mp hy).resolve_left hyP,
          rfl, hE⟩
      · exact Or.inr ⟨x, ((hmem x).mp hx).resolve_left hxP, y, hedge y hy x hx hE.1.symm hyP hxP,
          rfl, hE⟩
      · exact Or.inr ⟨x, ((hmem x).mp hx).resolve_left hxP, y, ((hmem y).mp hy).resolve_left hyP,
          rfl, hE⟩
    · exact listCompleteEdges_subset fun x hx _ _ _ => (hmem x).mpr (Or.inl hx)
    · exact listCompleteEdges_subset fun x hx _ _ _ => (hmem x).mpr (Or.inr hx)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, y, hy, rfl, hE⟩ ⟨x', hx', y', hy', he, -⟩
    have hQ' : x ∈ Q ∧ y ∈ Q := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hx', hy'⟩, ⟨hy', hx'⟩]
    rcases hPQ x hx hQ'.1 with rfl | rfl <;> rcases hPQ y hy hQ'.2 with rfl | rfl
    exacts [G.irrefl hE.1, hadj hE.1, hadj hE.1.symm, G.irrefl hE.1]

/-- Let `G` be Berge, let `X` be anticonnected, and let `C` be a hole. If `C` has two distinct
nonadjacent `X`-complete vertices, then it has an even number of `X`-complete edges. -/
theorem even_completeEdges_of_not_adj [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {C : List V} (hC : IsHoleList G C)
    {u v : V} (hu : u ∈ C ∧ VertexComplete G u X) (hv : v ∈ C ∧ VertexComplete G v X)
    (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    Even (listCompleteEdges G X C).ncard := by
  obtain ⟨P, hP, hPC⟩ := hC.exists_path_of_mem hu.1 hv.1
  obtain ⟨Q, hQ, hmem, hPQ, hlen⟩ := hC.exists_complementary_path hP hPC huv hadj
  have hparity : ∀ {q : List V}, IsPathFrom G q u v → (∀ x ∈ q, x ∈ C) →
      (listCompleteEdges G X q).ncard % 2 = pathLength q % 2 ∨ listCompleteEdges G X C = ∅ :=
    fun hq hqC => (completeEdge_parity_or_only_ends hG hX (Or.inr hC) hqC hq hu.2 hv.2).imp_right
      fun h => listCompleteEdges_eq_empty_of_not_adj h hadj
  rcases hparity hP hPC with h | h
  · rcases hparity hQ fun x hx => (hmem x).mpr (Or.inr hx) with h' | h'
    · have := Nat.even_iff.mp (hG.even_of_isHoleList hC)
      rw [ncard_listCompleteEdges_eq_add hC hP hQ hadj hmem hPQ, Nat.even_iff]
      omega
    · simp [h']
  · simp [h]

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path or hole. For every
path `Q` inside `P` from `a` to `b` with `a` and `b` `X`-complete, the number of `X`-complete edges
of `Q` has the same parity as the length of `Q`, or `a` and `b` are the only `X`-complete vertices
of `P`. Also, if `P` is a hole, then it has an even number of `X`-complete edges, or exactly two
`X`-complete vertices and they are adjacent. This is statement 2.3 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem completeEdge_parity [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : AnticonnectedSet G X) (p : List V) :
    (∀ (q : List V) (a b : V), (IsPathList G p ∨ IsHoleList G p) → (∀ x ∈ q, x ∈ p) →
        IsPathFrom G q a b → VertexComplete G a X → VertexComplete G b X →
        ((listCompleteEdges G X q).ncard % 2 = pathLength q % 2 ∨
          ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b)) ∧
    (IsHoleList G p →
      (Even (listCompleteEdges G X p).ncard ∨
        ∃ a b : V, {w : V | w ∈ p ∧ VertexComplete G w X} = {a, b} ∧ a ≠ b ∧ G.Adj a b)) := by
  refine ⟨fun q a b hp hqp hq ha hb => completeEdge_parity_or_only_ends hG hX hp hqp hq ha hb,
    fun hC => ?_⟩
  by_cases h : ∃ u v : V, (u ∈ p ∧ VertexComplete G u X) ∧ (v ∈ p ∧ VertexComplete G v X) ∧
      u ≠ v ∧ ¬ G.Adj u v
  · obtain ⟨u, v, hu, hv, huv, hadj⟩ := h
    exact Or.inl (even_completeEdges_of_not_adj hG hX hC hu hv huv hadj)
  push Not at h
  rcases (listCompleteEdges G X p).eq_empty_or_nonempty with he | ⟨_, u, hu, v, hv, rfl, huv⟩
  · simp [he]
  -- a third `X`-complete vertex would form a triangle with `u` and `v`
  refine Or.inr ⟨u, v, Set.Subset.antisymm (fun w hw => ?_) (Set.insert_subset ⟨hu, huv.2.1⟩
    (Set.singleton_subset_iff.mpr ⟨hv, huv.2.2⟩)), huv.1.ne, huv.1⟩
  by_contra hne
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  exact hC.no_triangle hw.1 hu hv (h w u hw ⟨hu, huv.2.1⟩ hne.1) huv.1
    (h w v hw ⟨hv, huv.2.2⟩ hne.2)

/-- Let `G` be Berge and let `X` be anticonnected. Then a path of even length whose ends are
`X`-complete has an even number of `X`-complete edges. -/
theorem even_ncard_listCompleteEdges_of_even [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {a b : V} (hp : IsPathFrom G p a b)
    (heven : Even (pathLength p)) (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    Even (listCompleteEdges G X p).ncard := by
  rcases completeEdge_parity_or_exists_interior_adj hG hX hp ha hb with h | h
  · rwa [Nat.even_iff, h, ← Nat.even_iff]
  · exact absurd heven (Nat.not_even_iff_odd.mpr h.1)

/-- Let `G` be Berge, let `X` be anticonnected, and let `p` be an induced path of odd length whose
ends are `X`-complete. If some `X`-complete vertex has no neighbour in the interior of `p`, then `p`
has an odd number of `X`-complete edges. -/
theorem odd_ncard_listCompleteEdges_of_no_interior_adj [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p)) (ha : VertexComplete G a X)
    (hb : VertexComplete G b X) {z : V} (hz : VertexComplete G z X)
    (hzp : ∀ w ∈ interior p, ¬ G.Adj z w) : Odd (listCompleteEdges G X p).ncard := by
  rcases completeEdge_parity_or_exists_interior_adj hG hX hp ha hb with h | h
  · rwa [Nat.odd_iff, h, ← Nat.odd_iff]
  · obtain ⟨w, hw, hzw⟩ := (h.2 z hz).2
    exact absurd hzw (hzp w hw)

/-- Let `G` be Berge, let `X` be anticonnected, and let `C` be a hole. If `C` has at least
three `X`-complete vertices, then it has an even number of `X`-complete edges. -/
theorem even_completeEdges_of_three [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {C : List V} (hC : IsHoleList G C)
    {u v w : V} (hu : u ∈ C ∧ VertexComplete G u X) (hv : v ∈ C ∧ VertexComplete G v X)
    (hw : w ∈ C ∧ VertexComplete G w X) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Even (listCompleteEdges G X C).ncard := by
  refine ((completeEdge_parity G hG X hX C).2 hC).resolve_right ?_
  rintro ⟨a, b, hab, -, -⟩
  rcases hab.subset hu with rfl | rfl <;> rcases hab.subset hv with rfl | rfl <;>
    rcases hab.subset hw with rfl | rfl <;> contradiction

end PaperLib.PerfectGraph
