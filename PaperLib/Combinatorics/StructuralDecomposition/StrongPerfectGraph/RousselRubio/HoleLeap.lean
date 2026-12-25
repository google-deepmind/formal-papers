/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.TypeStar

/-!
# Leaps for holes

A leap for a hole `C` at its edge `uv` is defined as a leap for the path that is left when the edge
`uv` is deleted from the graph and `C` is read from `v` to `u`. This file says what such a leap
looks like in the graph itself.

Every hole with an edge `uv` can be read as `u-v-M`, where `M` lists the other vertices. In this
form a leap `a, b` gives the path `a-M-b`, the vertex `a` sees only the first vertex of `M` and `b`
sees only the last one. For a hole that is written in some other way, `IsLeapForHole.exists_path`
and `IsLeapForHole.exists_neighbours` state the same facts without reference to the order.

## Main results

* `IsLeapForHole.isPathFrom`: the path between the two vertices of a leap
* `IsLeapForHole.adj_iff`: the neighbours of the two vertices of a leap on the rest of the hole
* `not_isLeapForHole_swap`: the order of `u` and `v` is determined by the hole
* `IsLeapForHole.exists_path`, `IsLeapForHole.exists_neighbours`: the same facts for any hole list
* `IsLeapForHole.false_of_common_neighbour`: a leap with a common neighbour gives an odd hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {c M : List V} {u v a b : V}

/-! ### Leaps after deleting an edge -/

/-- Let `a, b` be a leap for a path `p` of `G \ uv` that contains `u` and `v`. Then `a` and `b` have
the same neighbours on `p` in `G` as in `G \ uv`. -/
private theorem IsLeapForPath.of_deleteEdges {p : List V}
    (h : IsLeapForPath (G.deleteEdges {s(u, v)}) p a b) (hu : u ∈ p) (hv : v ∈ p) :
    (∀ (i : ℕ) (hi : i < p.length),
        G.Adj a (p[i]'hi) ↔ i = 0 ∨ i = 1 ∨ i = p.length - 1) ∧
      ∀ (i : ℕ) (hi : i < p.length),
        G.Adj b (p[i]'hi) ↔ i = 0 ∨ i = p.length - 2 ∨ i = p.length - 1 := by
  obtain ⟨ha, hb⟩ := h.notMem
  obtain ⟨-, -, -, -, hA, hB⟩ := h
  have hau : a ≠ u := fun he => ha (he ▸ hu)
  have hav : a ≠ v := fun he => ha (he ▸ hv)
  have hbu : b ≠ u := fun he => hb (he ▸ hu)
  have hbv : b ≠ v := fun he => hb (he ▸ hv)
  exact ⟨fun i hi => (deleteEdges_adj_iff_of_ne hau hav).symm.trans (hA i hi),
    fun i hi => (deleteEdges_adj_iff_of_ne hbu hbv).symm.trans (hB i hi)⟩

/-- Let `a, b` be a leap for a path `p` of `G \ uv` from `v` to `u`. Then replacing the ends of `p`
by `a` and `b` gives a path of `G`. -/
private theorem IsLeapForPath.isPathFrom_of_deleteEdges {p : List V}
    (h : IsLeapForPath (G.deleteEdges {s(u, v)}) p a b)
    (hhead : p.head? = some v) (hlast : p.getLast? = some u) :
    IsPathFrom G (a :: (interior p ++ [b])) a b := by
  have hp : IsPathFrom (G.deleteEdges {s(u, v)}) p v u := ⟨h.isPathList, hhead, hlast⟩
  have hends := hp.ends_mem
  obtain ⟨ha, hb⟩ := h.notMem
  have huv : ∀ w ∈ a :: (interior p ++ [b]), w ≠ u ∧ w ≠ v := by
    intro w hw
    rcases mem_cons_append_singleton.mp hw with rfl | hw | rfl
    · exact ⟨fun he => ha (he ▸ hends.2), fun he => ha (he ▸ hends.1)⟩
    · exact (hp.mem_interior_iff.mp hw).2.symm
    · exact ⟨fun he => hb (he ▸ hends.2), fun he => hb (he ▸ hends.1)⟩
  exact ⟨(isPathList_congr fun x hx _ _ => deleteEdges_adj_iff_of_ne (huv x hx).1 (huv x hx).2).mp
    h.isPathFrom.isPathList, h.isPathFrom.head?_eq, h.isPathFrom.getLast?_eq⟩

/-! ### Reading a hole from another vertex -/

/-- A leap for a rotation of `c` is a leap for `c`. -/
private theorem IsLeapForHole.of_rotate {k : ℕ} (h : IsLeapForHole G (c.rotate k) u v a b) :
    IsLeapForHole G c u v a b := by
  obtain ⟨hC, i, hhead, hlast, hlp⟩ := h
  obtain ⟨m, hm⟩ : c.rotate k ~r c := List.IsRotated.symm ⟨k, rfl⟩
  rw [List.rotate_rotate] at hhead hlast hlp
  exact ⟨hm ▸ hC.rotate m, k + i, hhead, hlast, hlp⟩

/-- A leap for the hole `w-M-u` is a leap for the same hole read as `u-w-M`. -/
private theorem IsLeapForHole.of_concat {w x y : V}
    (h : IsLeapForHole G (w :: (M ++ [u])) x y a b) : IsLeapForHole G (u :: w :: M) x y a b :=
  .of_rotate (k := 1) (by rwa [List.rotate_cons_succ, List.rotate_zero, List.cons_append])

/-- A rotation of a list with no repeated entry is determined by its first entry. -/
private theorem rotate_eq_rotate_of_head {H : List V} (hnd : H.Nodup) {i j : ℕ}
    (hj : j < H.length) {w : V} (hhead : (H.rotate i).head? = some w) (hjw : H[j] = w) :
    H.rotate i = H.rotate j := by
  have hi : i % H.length < H.length := Nat.mod_lt _ (by omega)
  rw [← List.rotate_mod, List.head?_rotate hi, ← hjw, List.getElem?_eq_getElem hi, Option.some_inj,
    hnd.getElem_inj_iff] at hhead
  rw [← List.rotate_mod, hhead]

/-- In the hole `u-v-M`, the vertex `v` comes right after `u`. So a leap at the edge joining them
has `u` as the last vertex of its path and `v` as the first one, and not the other way round. -/
theorem not_isLeapForHole_swap : ¬ IsLeapForHole G (u :: v :: M) v u a b := by
  rintro ⟨hC, i, hhead, hlast, -⟩
  have hlen := hC.four_le_length
  rw [rotate_eq_rotate_of_head hC.nodup (j := 0) (by omega) hhead rfl, List.rotate_zero] at hlast
  have hidx := hC.nodup.getElem_inj_iff.mp (show _ = (u :: v :: M)[1]'(by omega) from
    getElem_last_of_getLast? hlast (by omega))
  omega

/-! ### Leaps for a hole `u-v-M` -/

/-- A leap for the hole `u-v-M` at `uv` is a leap for the path `v-M-u` of `G \ uv`. -/
private theorem IsLeapForHole.isLeapForPath (h : IsLeapForHole G (u :: v :: M) u v a b) :
    IsLeapForPath (G.deleteEdges {s(u, v)}) (v :: (M ++ [u])) a b := by
  obtain ⟨hC, i, hhead, -, hlp⟩ := h
  rwa [rotate_eq_rotate_of_head hC.nodup (j := 1) (by simp) hhead rfl, List.rotate_cons_succ,
    List.rotate_zero, List.cons_append] at hlp

/-- If `a, b` is a leap for the hole `u-v-M` at `uv`, then `a-M-b` is a path. -/
theorem IsLeapForHole.isPathFrom (h : IsLeapForHole G (u :: v :: M) u v a b) :
    IsPathFrom G (a :: (M ++ [b])) a b := by
  have hR := h.isLeapForPath.isPathFrom_of_deleteEdges rfl (List.getLast?_concat (l := v :: M))
  rwa [interior, List.tail_cons, List.dropLast_concat] at hR

/-- If `a, b` is a leap for the hole `u-v-M` at `uv`, and `M` is a path from `m` to `n`, then the
only neighbour of `a` on `M` is `m`, and the only neighbour of `b` on `M` is `n`. -/
theorem IsLeapForHole.adj_iff {m n : V} (h : IsLeapForHole G (u :: v :: M) u v a b)
    (hhead : M.head? = some m) (hlast : M.getLast? = some n) :
    (∀ w ∈ M, G.Adj a w ↔ w = m) ∧ ∀ w ∈ M, G.Adj b w ↔ w = n :=
  ⟨h.isPathFrom.adj_head_iff_of_cons_concat hhead, h.isPathFrom.adj_last_iff_of_cons_concat hlast⟩

/-! ### Leaps for any hole -/

/-- The two vertices of a leap for a hole are distinct. -/
theorem IsLeapForHole.ne (h : IsLeapForHole G c u v a b) : a ≠ b := by
  obtain ⟨-, _, -, -, hleap⟩ := h
  exact hleap.ne

/-- Neither vertex of a leap for a hole is on the hole. -/
theorem IsLeapForHole.notMem (h : IsLeapForHole G c u v a b) : a ∉ c ∧ b ∉ c := by
  obtain ⟨-, i, -, -, hlp⟩ := h
  simpa only [List.mem_rotate] using hlp.notMem

/-- Every leap for a hole at the edge `uv` can be seen as a leap for the same hole, read as
`u-v-M`. -/
private theorem IsLeapForHole.exists_cons_cons (h : IsLeapForHole G c u v a b) :
    ∃ M : List V, IsLeapForHole G (u :: v :: M) u v a b ∧ (u :: v :: M) ~r c := by
  obtain ⟨hC, i, hhead, hlast, hlp⟩ := h
  have hp : IsPathFrom (G.deleteEdges {s(u, v)}) (c.rotate i) v u := ⟨hlp.isPathList, hhead, hlast⟩
  have hlen : (c.rotate i).length = c.length := List.length_rotate ..
  have h4 := hC.four_le_length
  have heq := hp.eq_cons_interior_append
    (hp.ends_ne (by rw [pathLength]; omega))
  refine ⟨interior (c.rotate i), .of_concat ?_, ?_⟩
  · rw [← heq]
    exact ⟨hC.rotate i, 0, by rwa [List.rotate_zero], by rwa [List.rotate_zero],
      by rwa [List.rotate_zero]⟩
  · refine List.IsRotated.trans ⟨1, ?_⟩ (List.IsRotated.symm ⟨i, rfl⟩)
    rw [List.rotate_cons_succ, List.rotate_zero, List.cons_append]
    exact heq.symm

/-- If `a, b` is a leap for the hole `c` at its edge `uv`, then there is a path from `a` to `b`
whose interior vertices are the vertices of `c` other than `u` and `v`. -/
theorem IsLeapForHole.exists_path (h : IsLeapForHole G c u v a b) :
    ∃ M : List V, IsPathFrom G (a :: (M ++ [b])) a b ∧ c.length = M.length + 2 ∧
      ∀ w, w ∈ M ↔ w ∈ c ∧ w ≠ u ∧ w ≠ v := by
  obtain ⟨M, hM, hrot⟩ := h.exists_cons_cons
  refine ⟨M, hM.isPathFrom, by rw [← hrot.perm.length_eq]; rfl, fun w => ?_⟩
  have hnd := hM.isHoleList.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [← hrot.mem_iff, List.mem_cons, List.mem_cons]
  constructor
  · intro hw
    exact ⟨Or.inr (Or.inr hw), fun he => hnd.1.2 (he ▸ hw), fun he => hnd.2.1 (he ▸ hw)⟩
  · rintro ⟨hw, hwu, hwv⟩
    exact (hw.resolve_left hwu).resolve_left hwv

/-- The two vertices of a leap for a hole are nonadjacent. -/
theorem IsLeapForHole.not_adj (h : IsLeapForHole G c u v a b) : ¬ G.Adj a b := by
  obtain ⟨M, hP, hlen, -⟩ := h.exists_path
  have h4 := h.isHoleList.four_le_length
  exact hP.not_adj_of_two_le_pathLength (by rw [pathLength_cons_append_singleton]; omega)

/-- Let `a, b` be a leap for the hole `c` at its edge `uv`. Then `a` has exactly three neighbours on
`c`, which are `u`, `v` and the neighbour `s ≠ u` of `v`. In the same way, the neighbours of `b` on
`c` are `u`, `v` and the neighbour `t ≠ v` of `u`. The vertices `s` and `t` are distinct. -/
theorem IsLeapForHole.exists_neighbours (h : IsLeapForHole G c u v a b) :
    ∃ s ∈ c, ∃ t ∈ c, s ≠ t ∧ (G.Adj v s ∧ s ≠ u) ∧ (G.Adj u t ∧ t ≠ v) ∧
      (∀ w ∈ c, G.Adj a w ↔ w = u ∨ w = v ∨ w = s) ∧
      ∀ w ∈ c, G.Adj b w ↔ w = u ∨ w = v ∨ w = t := by
  obtain ⟨M, hM, hrot⟩ := h.exists_cons_cons
  have h4 := hM.isHoleList.four_le_length
  have hMlen : 2 ≤ M.length := by simpa only [List.length_cons, Nat.reduceLeDiff] using h4
  have hMne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨s, hs⟩ : ∃ s, M.head? = some s := ⟨_, List.head?_eq_some_head hMne⟩
  obtain ⟨t, ht⟩ : ∃ t, M.getLast? = some t := ⟨_, List.getLast?_eq_some_getLast hMne⟩
  have hsM := List.mem_of_mem_head? hs
  have htM := List.mem_of_mem_getLast? ht
  have hnd := hM.isHoleList.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, huM⟩, hvM, hMnd⟩ := hnd
  have hst : s ≠ t := by
    rw [← getElem_zero_of_head? hs (by omega), ← getElem_last_of_getLast? ht (by omega)]
    exact fun he => by have := hMnd.getElem_inj_iff.mp he; omega
  -- the neighbours of `u` and `v` on the hole
  have hlp := hM.isLeapForPath
  have hP : IsPathFrom (G.deleteEdges {s(u, v)}) (v :: (M ++ [u])) v u :=
    ⟨hlp.isPathList, rfl, List.getLast?_concat (l := v :: M)⟩
  have hvs := (SimpleGraph.deleteEdges_adj.mp ((hP.adj_head_iff_of_cons_concat hs s hsM).mpr rfl)).1
  have hut := (SimpleGraph.deleteEdges_adj.mp ((hP.adj_last_iff_of_cons_concat ht t htM).mpr rfl)).1
  -- both vertices of the leap see `u` and `v`
  have hlen : (v :: (M ++ [u])).length = M.length + 2 := by simp
  obtain ⟨hA, hB⟩ := hlp.of_deleteEdges hP.ends_mem.2 hP.ends_mem.1
  have hlast := hP.getElem_last
  have hav : G.Adj a v := (hA 0 (by omega)).mpr (Or.inl rfl)
  have hau : G.Adj a u := hlast ▸ (hA _ (by omega)).mpr (Or.inr (Or.inr rfl))
  have hbv : G.Adj b v := (hB 0 (by omega)).mpr (Or.inl rfl)
  have hbu : G.Adj b u := hlast ▸ (hB _ (by omega)).mpr (Or.inr (Or.inr rfl))
  have hmem : ∀ w, w ∈ c ↔ w = u ∨ w = v ∨ w ∈ M := fun w => by
    rw [← hrot.mem_iff, List.mem_cons, List.mem_cons]
  obtain ⟨haM, hbM⟩ := hM.adj_iff hs ht
  refine ⟨s, (hmem s).mpr (Or.inr (Or.inr hsM)), t, (hmem t).mpr (Or.inr (Or.inr htM)), hst,
    ⟨hvs, fun he => huM (he ▸ hsM)⟩, ⟨hut, fun he => hvM (he ▸ htM)⟩, fun w hw => ⟨fun hadj => ?_,
    ?_⟩, fun w hw => ⟨fun hadj => ?_, ?_⟩⟩
  · exact ((hmem w).mp hw).imp_right (·.imp_right fun hwM => (haM w hwM).mp hadj)
  · rintro (rfl | rfl | rfl)
    exacts [hau, hav, (haM _ hsM).mpr rfl]
  · exact ((hmem w).mp hw).imp_right (·.imp_right fun hwM => (hbM w hwM).mp hadj)
  · rintro (rfl | rfl | rfl)
    exacts [hbu, hbv, (hbM _ htM).mpr rfl]

/-- In a Berge graph the two vertices `a, b` of a leap for a hole `c` have no common neighbour that
has no neighbour on `c`. Otherwise this neighbour closes an odd hole with the path from `a` to
`b`. -/
theorem IsLeapForHole.false_of_common_neighbour (hG : IsBerge G) (h : IsLeapForHole G c u v a b)
    {x : V} (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : ∀ z ∈ c, ¬ G.Adj x z) : False := by
  obtain ⟨M, hP, hlen, hM⟩ := h.exists_path
  have hP2 := even_pathLength_of_common_neighbour hG hP h.not_adj hxa hxb fun w hw =>
    hxc w ((hM w).mp (by rwa [interior_cons_append_singleton] at hw)).1
  have hc2 := hG.even_of_isHoleList h.isHoleList
  rw [pathLength_cons_append_singleton, Nat.even_iff] at hP2
  rw [hlen, Nat.even_iff] at hc2
  omega

end PaperLib.PerfectGraph
