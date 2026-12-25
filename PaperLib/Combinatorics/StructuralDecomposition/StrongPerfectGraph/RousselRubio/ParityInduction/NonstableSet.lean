/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import Mathlib.Tactic.TypeStar

/-!
# The parity count for a set that is not stable

Let `G` be Berge, let `T` be an anticonnected set that is not stable, and let `P` be an odd path of
length more than one whose two ends are `T`-complete and whose interior vertices are not. Suppose
that every proper anticonnected subset `S` of `T` satisfies the parity count: the number of
`S`-complete edges of `P` is odd. This file shows that `P` has length three and its two interior
vertices are joined by an odd antipath with interior in `T`.

Let `Q` be a longest antipath in `T`, and let `u` and `v` be its ends. Deleting `u` or `v` from `T`
leaves an anticonnected set, and so does deleting both when `Q` is odd. So there are a
`T \ {u}`-complete edge and a `T \ {v}`-complete edge of `P`. They have no common end, since no
interior vertex is `T`-complete. If `Q` is even, these two edges and `Q` give an odd antihole. If
`Q` is odd, the three counts show that some edge `xy` of `P` is `T \ {u, v}`-complete but neither
`T \ {u}`-complete nor `T \ {v}`-complete. Then one end misses only `u`, the other misses only `v`,
and `x-Q-y` is the antipath we want.

## Main results

* `hasShortAntipath_of_not_stable`: the case of a set that is not stable

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {T : Set V} {P Q : List V} {r s u v : V}

/-! ### Longest antipaths inside `T` -/

/-- `Q` is an antipath from `u` to `v` inside `T`. -/
private structure IsAntipathIn (G : SimpleGraph V) (T : Set V) (Q : List V) (u v : V) : Prop where
  /-- The list `Q` is an antipath from `u` to `v`. -/
  isAntipathFrom : IsAntipathFrom G Q u v
  /-- The vertices of `Q` are in `T`. -/
  mem : ∀ x ∈ Q, x ∈ T

private theorem IsAntipathIn.reverse (hQ : IsAntipathIn G T Q u v) :
    IsAntipathIn G T Q.reverse v u :=
  ⟨hQ.isAntipathFrom.reverse, fun x hx => hQ.mem x (List.mem_reverse.mp hx)⟩

private theorem IsAntipathIn.ends_mem (hQ : IsAntipathIn G T Q u v) : u ∈ T ∧ v ∈ T :=
  hQ.isAntipathFrom.ends_mem.imp (hQ.mem u) (hQ.mem v)

/-- If the antipath is odd, then a vertex that is complete to `T \ {u}` is not the first vertex
`u`, which misses the second vertex of the antipath. -/
private theorem IsAntipathIn.ne_first (hQ : IsAntipathIn G T Q u v) (hodd : Odd (pathLength Q))
    {x : V} (hx : VertexComplete G x (T \ {u})) : x ≠ u := by
  rintro rfl
  have hlen := hQ.isAntipathFrom.isPathList.length_eq_pathLength_add_one
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨w, hw, hxw⟩ := hQ.isAntipathFrom.isPathList.exists_adj_mem (by omega)
    hQ.isAntipathFrom.ends_mem.1
  exact hxw.2 (hx w ⟨hQ.mem w hw, hxw.1.symm⟩)

/-- `Q` is an antipath from `u` to `v` inside `T`, and no antipath inside `T` is longer. -/
private structure LongestAntipathIn (G : SimpleGraph V) (T : Set V) (Q : List V) (u v : V) :
    Prop extends IsAntipathIn G T Q u v where
  /-- No antipath inside `T` is longer than `Q`. -/
  pathLength_le : ∀ (R : List V) (c d : V), IsAntipathFrom G R c d → (∀ x ∈ R, x ∈ T) →
    pathLength R ≤ pathLength Q

private theorem exists_longest_antipath [Finite V] (hT : T.Nonempty) :
    ∃ (Q : List V) (u v : V), LongestAntipathIn G T Q u v := by
  have := Fintype.ofFinite V
  obtain ⟨t, ht⟩ := hT
  obtain ⟨Q, ⟨u, v, hQ, hQT⟩, hmax⟩ := exists_max_nat
    (fun Q : List V => ∃ u v, IsAntipathFrom G Q u v ∧ ∀ x ∈ Q, x ∈ T) pathLength (Fintype.card V)
    (fun Q ⟨_, _, hQ, _⟩ => (Nat.sub_le _ _).trans hQ.nodup.length_le_card)
    ⟨[t], t, t, ⟨isPathList_singleton Gᶜ t, rfl, rfl⟩, by simpa using ht⟩
  exact ⟨Q, u, v, ⟨hQ, hQT⟩, fun R c d hR hRT => hmax R ⟨c, d, hR, hRT⟩⟩

private theorem LongestAntipathIn.reverse (hQ : LongestAntipathIn G T Q u v) :
    LongestAntipathIn G T Q.reverse v u :=
  ⟨hQ.toIsAntipathIn.reverse, fun R c d hR hRT =>
    (hQ.pathLength_le R c d hR hRT).trans_eq (pathLength_reverse Q).symm⟩

/-- Deleting an end `u` of a longest antipath `Q` from an anticonnected set `T` leaves an
anticonnected set. A vertex whose only connection to `Q - u` in `Ḡ[T]` goes through `u` would make
`Q` longer. -/
private theorem LongestAntipathIn.anticonnectedSet_sdiff_end (hT : AnticonnectedSet G T)
    (hQ : LongestAntipathIn G T Q u v) (huv : u ≠ v) : AnticonnectedSet G (T \ {u}) := by
  obtain ⟨⟨hQp, hQT⟩, hmax⟩ := hQ
  obtain ⟨-, hvQ⟩ := hQp.ends_mem
  have hreach : ∀ x ∈ Q, x ≠ u → ReachableIn Gᶜ (T \ {u}) x v := fun x hx hxu =>
    ConnectedSet.reachableIn (C := {z | z ∈ Q} \ {u}) hQp.connectedSet_sdiff_first
      (fun y hy => ⟨hQT y hy.1, hy.2⟩) ⟨hx, hxu⟩ ⟨hvQ, huv.symm⟩
  refine connectedSet_of_reachableIn (b := v) fun a ha => ?_
  rcases (ConnectedSet.reachableIn hT subset_rfl ha.1 (hQT v hvQ)).sdiff_or_exists_adj ha.2 with
    h | ⟨c, hac, d, hd, hcd⟩
  · exact h
  rw [Set.mem_singleton_iff.mp hd] at hcd
  obtain ⟨hcT, hcu⟩ := hac.mem_right
  by_cases hcQ : c ∈ Q
  · exact hac.trans (hreach c hcQ hcu)
  by_cases hcx : ∃ x ∈ Q, x ≠ u ∧ Gᶜ.Adj c x
  · obtain ⟨x, hxQ, hxu, hcx⟩ := hcx
    have hcx' : ReachableIn Gᶜ (T \ {u}) c x := .of_adj ⟨hcT, hcu⟩ ⟨hQT x hxQ, hxu⟩ hcx
    exact hac.trans (hcx'.trans (hreach x hxQ hxu))
  · have hle := hmax (c :: Q) c v
      (IsPathFrom.cons hQp hcd hcQ fun x hx hxu h => hcx ⟨x, hx, hxu, h⟩)
      (List.forall_mem_cons.mpr ⟨hcT, hQT⟩)
    have hlen := hQp.isPathList.length_eq_pathLength_add_one
    rw [pathLength_cons] at hle
    omega

/-- Let `G` be Berge, and let `Q` be a longest antipath in an anticonnected set `T`, with ends `u`
and `v`. If `Q` is odd, then `T \ {u, v}` is anticonnected. Otherwise some component `C` of
`Ḡ[T \ {u, v}]` misses `Q`, and an antipath from `u` to `v` through `C` forms an antihole with `Q`.
It is odd, or it contains a longer antipath than `Q`. -/
private theorem LongestAntipathIn.anticonnectedSet_sdiff_ends (hG : IsBerge G)
    (hT : AnticonnectedSet G T) (hQ : LongestAntipathIn G T Q u v) (hodd : Odd (pathLength Q))
    (h2 : 2 ≤ pathLength Q) : AnticonnectedSet G (T \ {u, v}) := by
  obtain ⟨⟨hQp, hQT⟩, hmax⟩ := id hQ
  have huv : u ≠ v := hQp.ends_ne (by omega)
  have hlen := hQp.isPathList.length_eq_pathLength_add_one
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨huQ, hvQ⟩ := hQp.ends_mem
  have hint : ∀ x ∈ interior Q, x ∈ T \ {u, v} := fun x hx => by
    obtain ⟨hxQ, hxu, hxv⟩ := hQp.mem_interior_iff.mp hx
    exact ⟨hQT x hxQ, by simp [hxu, hxv]⟩
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (interior_ne_nil (p := Q) (by omega))
  refine connectedSet_of_reachableIn (b := q) fun a ha => by_contra fun haq => ?_
  obtain ⟨C, hC, haC⟩ := exists_isComponent_mem Gᶜ (T \ {u, v}) ha
  have hQC : ∀ x ∈ interior Q, x ∉ C := fun x hx hxC =>
    haq ((hC.connectedSet.reachableIn hC.subset haC hxC).trans
      (hQp.isPathList.connectedSet_interior.reachableIn hint hx hq))
  -- each end of `Q` has a neighbour in `C`, since deleting the other end does not disconnect `Ḡ[T]`
  have hnbr : ∀ x y : V, ({x, y} : Set V) = {u, v} → x ≠ y → x ∈ T → AnticonnectedSet G (T \ {y}) →
      ∃ f ∈ C, Gᶜ.Adj x f := by
    intro x y hxy hne hxT hTy
    have hCy : C ⊆ T \ {y} := fun z hz =>
      ⟨(hC.subset hz).1, fun h => (hC.subset hz).2 (hxy ▸ Or.inr h)⟩
    have hxC : x ∉ C := fun h => (hC.subset h).2 (hxy ▸ Or.inl rfl)
    obtain ⟨c, -, hcC, d, hd, hdC, hcd⟩ := (ConnectedSet.reachableIn hTy subset_rfl (hCy haC)
      ⟨hxT, hne⟩).exists_adj_of_mem_of_notMem haC hxC
    have hdx : d = x := by_contra fun h => hdC (hC.mem_of_adj hcC
      ⟨hd.1, hxy ▸ fun hd' => hd'.elim h hd.2⟩ hcd)
    exact ⟨c, hcC, hdx ▸ hcd.symm⟩
  obtain ⟨R, hR, hRC⟩ := hC.connectedSet.exists_path_interior_in (G := Gᶜ)
    (hnbr u v rfl huv (hQT u huQ) (hQ.reverse.anticonnectedSet_sdiff_end hT huv.symm))
    (hnbr v u (Set.pair_comm v u) huv.symm (hQT v hvQ) (hQ.anticonnectedSet_sdiff_end hT huv))
  have hR3 := hR.three_le_length_of_not_adj huv (hQp.not_adj_of_two_le_pathLength h2)
  have hRlen := hR.isPathList.length_eq_pathLength_add_one
  obtain ⟨hhole, hholelen⟩ := hQp.isHoleList_append_interior_reverse (G := Gᶜ) hR (by omega)
    (fun x hx hxR => hQC x hx (hRC x hxR))
    fun x hx y hy hxy => hQC x hx (hC.mem_of_adj (hRC y hy) (hint x hx) hxy.symm)
  have hle := hmax _ _ _ hhole.isPathFrom_tail fun x hx => by
    rcases List.mem_append.mp (List.mem_of_mem_tail hx) with h | h
    exacts [hQT x h, (hC.subset (hRC x (List.mem_reverse.mp h))).1]
  have heven := hG.even_of_isHoleList_compl hhole
  rw [pathLength, List.length_tail] at hle
  obtain ⟨m, hm⟩ := heven
  omega

/-! ### The case of an even antipath -/

/-- Let `u` and `v` be different vertices of `T`, and suppose that no interior vertex of `P` is
`T`-complete. Then a `T \ {u}`-complete edge and a `T \ {v}`-complete edge of `P` have no common
end. -/
private theorem lt_or_lt_of_mem_edgeCompleteIndices (hP : IsPathList G P) (h3 : 3 ≤ pathLength P)
    (hint : ∀ z ∈ interior P, ¬ VertexComplete G z T) (hu : u ∈ T) (huv : u ≠ v) {i j : ℕ}
    (hi : i ∈ edgeCompleteIndices G (T \ {u}) P) (hj : j ∈ edgeCompleteIndices G (T \ {v}) P) :
    i + 1 < j ∨ j + 1 < i := by
  have hlen := hP.length_eq_pathLength_add_one
  have hi' := edgeCompleteIndices_lt hi
  have hj' := edgeCompleteIndices_lt hj
  obtain ⟨hi0, hi1⟩ := (hP.mem_edgeCompleteIndices_iff hi').mp hi
  obtain ⟨hj0, hj1⟩ := (hP.mem_edgeCompleteIndices_iff hj').mp hj
  have hnot : ∀ (k : ℕ) (hk : k < P.length), 1 ≤ k → k + 2 ≤ P.length →
      VertexComplete G P[k] (T \ {u}) → ¬ VertexComplete G P[k] (T \ {v}) :=
    fun k hk h1 h2 hku hkv =>
      hint _ (getElem_mem_interior h1 h2) (hku.of_diff_singleton (hkv u ⟨hu, huv⟩))
  by_contra h
  have hcases : i = j ∨ i + 1 = j ∨ j + 1 = i := by omega
  rcases hcases with h | h | h
  · subst h
    by_cases h0 : i = 0
    · subst h0
      exact hnot 1 (by omega) le_rfl (by omega) hi1 hj1
    · exact hnot i _ (by omega) (by omega) hi0 hj0
  · subst h
    exact hnot (i + 1) _ (by omega) (by omega) hi1 hj0
  · subst h
    exact hnot (j + 1) _ (by omega) (by omega) hi0 hj1

/-- An even antipath in `T` from `u` to `v` does not occur together with a `T \ {u}`-complete edge
of `P` that comes before a `T \ {v}`-complete edge. An interior vertex of `P` that misses only `u`
in `T` and one that misses only `v` are adjacent, since otherwise they close the antipath to an odd
antihole. So `P` has length three, and then all its vertices together close it to an odd antihole.
-/
private theorem false_of_even_antipath (hG : IsBerge G) (hP : IsPathWithCompleteEnds G T P r s)
    (hint : ∀ z ∈ interior P, ¬ VertexComplete G z T) (hQ : IsAntipathIn G T Q u v)
    (huv : u ≠ v) (heven : Even (pathLength Q)) {i j : ℕ}
    (hi : i ∈ edgeCompleteIndices G (T \ {u}) P) (hj : j ∈ edgeCompleteIndices G (T \ {v}) P)
    (hij : i + 1 < j) : False := by
  have hj' := edgeCompleteIndices_lt hj
  obtain ⟨hi0, hi1⟩ := (hP.isPathList.mem_edgeCompleteIndices_iff (by omega)).mp hi
  obtain ⟨hj0, hj1⟩ := (hP.isPathList.mem_edgeCompleteIndices_iff hj').mp hj
  have hmiss : ∀ (k : ℕ) (hk : k < P.length) (t : V), 1 ≤ k → k + 2 ≤ P.length →
      VertexComplete G P[k] (T \ {t}) → ¬ G.Adj P[k] t := fun k hk t h1 h2 h =>
    mt h.of_diff_singleton (hint _ (getElem_mem_interior h1 h2))
  have hadj : ∀ (k l : ℕ) (hk : k < P.length) (hl : l < P.length), 1 ≤ k → k + 1 < l →
      l + 2 ≤ P.length → VertexComplete G P[k] (T \ {u}) → ¬ VertexComplete G P[l] (T \ {v}) :=
    fun k l hk hl h1 hkl h2 hku hlv => Nat.not_odd_iff_even.mpr heven
      (odd_pathLength_of_nonadjacent_missing_ends hG hQ.isAntipathFrom hQ.mem huv hku hlv
        (hmiss k hk u h1 (by omega) hku) (hmiss l hl v (by omega) h2 hlv)
        (hP.isPathList.not_adj_of_gap hk hl (by omega) (by omega)))
  have h1 : ¬ i + 2 < j := fun h => hadj (i + 1) j _ _ (by omega) h (by omega) hi1 hj0
  have h2 : ¬ 1 ≤ i := fun h => hadj i j _ _ h hij (by omega) hi0 hj0
  have h3 : ¬ j + 3 ≤ P.length := fun h => hadj (i + 1) (j + 1) _ _ (by omega) (by omega) h hi1 hj1
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 2 := by omega
  -- so `P` is `a-b-c-d`, and `b-d-a-c` is an antipath
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp (by omega : P.length = 4)
  have h := even_add_pathLength_of_antipaths_missing_ends hG hQ.reverse.isAntipathFrom
    hQ.reverse.mem (R := [b, d, a, c])
    ⟨hP.isPathList.compl_four, rfl, rfl⟩ (fun z hz => by
      rcases List.mem_pair.mp hz with rfl | rfl
      exacts [hP.complete_getElem_last, hP.complete_getElem_zero])
    hj0 hi1 (hmiss 2 (by simp) v (by omega) (by simp) hj0)
    (hmiss 1 (by simp) u le_rfl (by simp) hi1) (by simp)
  rw [pathLength_reverse] at h
  exact absurd ((Nat.even_add.mp h).mp heven) (by decide : ¬ Even 3)

/-! ### The case of an odd antipath -/

/-- Let `Q` be an odd antipath in `T` from `u` to `v`, and let `P[l]P[l + 1]` be an edge of `P` such
that `P[l]` misses only `u` in `T` and `P[l + 1]` misses only `v`. Then `P` has length three and
`P[l]-Q-P[l + 1]` is an odd antipath between its interior vertices. Here `P` has length three
because each end of `P`, being `T`-complete, is adjacent to `P[l]` or to `P[l + 1]`. -/
private theorem hasShortAntipath_of_missing_ends (hG : IsBerge G)
    (hP : IsPathWithCompleteEnds G T P r s) (hQ : IsAntipathIn G T Q u v)
    (hodd : Odd (pathLength Q)) {l : ℕ}
    (hl : l + 1 < P.length) (hx : VertexComplete G P[l] (T \ {u}))
    (hy : VertexComplete G P[l + 1] (T \ {v})) (hxu : ¬ G.Adj P[l] u) (hyv : ¬ G.Adj P[l + 1] v) :
    HasShortAntipath G T P := by
  obtain ⟨huT, hvT⟩ := hQ.ends_mem
  have hxne : P[l] ≠ u := hQ.ne_first hodd hx
  have hyne : P[l + 1] ≠ v := hQ.reverse.ne_first (by rwa [pathLength_reverse]) hy
  have hxy := hP.isPathList.adj_succ hl
  have hend : ∀ (k : ℕ) (hk : k < P.length), VertexComplete G P[k] T →
      (k + 1 = l ∨ l + 1 = k) ∨ k + 1 = l + 1 ∨ l + 1 + 1 = k := by
    intro k hk hkT
    rw [← hP.adj_iff hk (Nat.lt_of_succ_lt hl), ← hP.adj_iff hk hl]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_adjacent_missing_ends hG
      hQ.isAntipathFrom hQ.mem hx hy hxu hyv hxy hkT h1 h2)
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hxu (hP.complete_getElem_zero u huT)
  have hln : l + 1 ≠ P.length - 1 := fun h =>
    hyv (getElem_congr_idx (c := P) h ▸ hP.complete_getElem_last v hvT)
  have h1 := hend 0 (by omega) hP.complete_getElem_zero
  have h2 := hend (P.length - 1) (by omega) hP.complete_getElem_last
  obtain rfl : l = 1 := by omega
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp (by omega : P.length = 4)
  refine ⟨rfl, b, c, rfl, b :: (Q ++ [c]), hQ.isAntipathFrom.cons_concat
    ⟨hxne, hxu⟩ ⟨hyne, hyv⟩ (fun h => h.2 hxy) hxy.ne
    (fun x hxQ hne h => h.2 (hx x ⟨hQ.mem x hxQ, hne⟩))
    fun x hxQ hne h => h.2 (hy x ⟨hQ.mem x hxQ, hne⟩),
    odd_pathLength_cons_append_singleton b c hodd, ?_⟩
  rw [interior_cons_append_singleton]
  exact hQ.mem

/-- A vertex that is complete to `T \ {u, v}` and adjacent to `v` is complete to `T \ {u}`. -/
private theorem vertexComplete_sdiff_left {w : V} (h : VertexComplete G w (T \ {u, v}))
    (hv : G.Adj w v) : VertexComplete G w (T \ {u}) :=
  VertexComplete.of_diff_singleton (x := v) (by rw [Set.sdiff_sdiff]; exact h) hv

/-- A vertex that is complete to `T \ {u, v}` and adjacent to `u` is complete to `T \ {v}`. -/
private theorem vertexComplete_sdiff_right {w : V} (h : VertexComplete G w (T \ {u, v}))
    (hu : G.Adj w u) : VertexComplete G w (T \ {v}) :=
  vertexComplete_sdiff_left (Set.pair_comm u v ▸ h) hu

/-- Let `Q` be an odd antipath in `T` from `u` to `v`. If some edge of `P` is
`T \ {u, v}`-complete, but neither `T \ {u}`-complete nor `T \ {v}`-complete, then `P` has length
three and its interior vertices are joined by an odd antipath through `T`. -/
private theorem hasShortAntipath_of_third_edge (hG : IsBerge G)
    (hP : IsPathWithCompleteEnds G T P r s) (hQ : IsAntipathIn G T Q u v) (h2 : 2 ≤ pathLength Q)
    (hodd : Odd (pathLength Q)) {l : ℕ} (hl : l ∈ edgeCompleteIndices G (T \ {u, v}) P)
    (hlu : l ∉ edgeCompleteIndices G (T \ {u}) P) (hlv : l ∉ edgeCompleteIndices G (T \ {v}) P) :
    HasShortAntipath G T P := by
  have hl' := edgeCompleteIndices_lt hl
  obtain ⟨hx, hy⟩ := (hP.isPathList.mem_edgeCompleteIndices_iff hl').mp hl
  obtain ⟨huT, hvT⟩ := hQ.ends_mem
  have huv := adj_of_not_compl_adj (hQ.isAntipathFrom.ends_ne (by omega))
    (hQ.isAntipathFrom.not_adj_of_two_le_pathLength h2)
  -- a vertex of `P` that is `T \ {u, v}`-complete is adjacent to `u` or to `v`
  have hor : ∀ w ∈ P, VertexComplete G w (T \ {u, v}) → G.Adj w u ∨ G.Adj w v := by
    intro w hw hwT
    by_contra h
    obtain ⟨hwu, hwv⟩ := not_or.mp h
    refine Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_witness hG huv hwT hwu hwv
      hQ.isAntipathFrom fun x hx => ?_)
    obtain ⟨hxQ, hxu, hxv⟩ := hQ.isAntipathFrom.mem_interior_iff.mp hx
    exact ⟨hQ.mem x hxQ, by simp [hxu, hxv]⟩
  have hx' := hor _ (List.getElem_mem _) hx
  have hy' := hor _ (List.getElem_mem _) hy
  -- the two ends of the edge are not both adjacent to `v`, and not both adjacent to `u`
  have hnv : G.Adj P[l] v → ¬ G.Adj P[l + 1] v := fun h1 h2 =>
    hlu ((hP.isPathList.mem_edgeCompleteIndices_iff hl').mpr
      ⟨vertexComplete_sdiff_left hx h1, vertexComplete_sdiff_left hy h2⟩)
  have hnu : G.Adj P[l] u → ¬ G.Adj P[l + 1] u := fun h1 h2 =>
    hlv ((hP.isPathList.mem_edgeCompleteIndices_iff hl').mpr
      ⟨vertexComplete_sdiff_right hx h1, vertexComplete_sdiff_right hy h2⟩)
  by_cases hxu : G.Adj P[l] u
  · have hyv := hy'.resolve_left (hnu hxu)
    exact hasShortAntipath_of_missing_ends hG hP hQ.reverse (by rwa [pathLength_reverse])
      hl' (vertexComplete_sdiff_right hx hxu) (vertexComplete_sdiff_left hy hyv)
      (fun h => hnv h hyv) (hnu hxu)
  · have hxv := hx'.resolve_left hxu
    exact hasShortAntipath_of_missing_ends hG hP hQ hodd hl'
      (vertexComplete_sdiff_left hx hxv) (vertexComplete_sdiff_right hy (hy'.resolve_right
        (hnv hxv))) hxu (hnv hxv)

/-! ### The main case -/

/-- Let `G` be Berge, and let `T` be an anticonnected set that is not stable. Let `P` be an odd path
of length at least two with `T`-complete ends and no `T`-complete interior vertex. If for every
proper anticonnected subset `S` of `T` the number of `S`-complete edges of `P` has the same parity
as the length of `P`, then `P` has length three and its interior vertices are joined by an odd
antipath with interior in `T`. -/
theorem hasShortAntipath_of_not_stable [Finite V] (hG : IsBerge G) (hT : AnticonnectedSet G T)
    (hstable : ¬ T.Pairwise fun x y => ¬ G.Adj x y) (hP : IsPathWithCompleteEnds G T P r s)
    (hodd : Odd (pathLength P)) (h2 : 2 ≤ pathLength P)
    (hint : ∀ z ∈ interior P, ¬ VertexComplete G z T)
    (hsub : ∀ S ⊂ T, AnticonnectedSet G S →
      (edgeCompleteIndices G S P).ncard % 2 = pathLength P % 2) :
    HasShortAntipath G T P := by
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ T, ∃ y ∈ T, G.Adj x y := by
    by_contra h
    exact hstable fun x hx y hy _ hxy => h ⟨x, hx, y, hy, hxy⟩
  -- a longest antipath in `T` has length at least two, since `T` contains an edge
  obtain ⟨Q, u, v, hQ⟩ := exists_longest_antipath (G := G) ⟨x, hx⟩
  have hQ2 : 2 ≤ pathLength Q := by
    obtain ⟨p, hp, hpT⟩ := hT.exists_isPathFrom (G := Gᶜ) hx hy
    have h3 := hp.three_le_length_of_not_adj hxy.ne fun h => h.2 hxy
    have hle := hQ.pathLength_le p x y hp hpT
    have hlen := hp.isPathList.length_eq_pathLength_add_one
    omega
  have huv : u ≠ v := hQ.isAntipathFrom.ends_ne (by omega)
  obtain ⟨huQ, hvQ⟩ := hQ.isAntipathFrom.ends_mem
  have huT := hQ.mem u huQ
  have hvT := hQ.mem v hvQ
  have hA := hsub (T \ {u}) (Set.sdiff_singleton_ssubset.mpr huT)
    (hQ.anticonnectedSet_sdiff_end hT huv)
  have hB := hsub (T \ {v}) (Set.sdiff_singleton_ssubset.mpr hvT)
    (hQ.reverse.anticonnectedSet_sdiff_end hT huv.symm)
  rw [Nat.odd_iff.mp hodd] at hA hB
  have hsep : ∀ i ∈ edgeCompleteIndices G (T \ {u}) P, ∀ j ∈ edgeCompleteIndices G (T \ {v}) P,
      i + 1 < j ∨ j + 1 < i := fun i hi j hj =>
    lt_or_lt_of_mem_edgeCompleteIndices hP.isPathList (by obtain ⟨k, hk⟩ := hodd; omega) hint huT
      huv hi hj
  rcases Nat.even_or_odd (pathLength Q) with heven | hQodd
  · obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero
      (by omega : (edgeCompleteIndices G (T \ {u}) P).ncard ≠ 0)
    obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero
      (by omega : (edgeCompleteIndices G (T \ {v}) P).ncard ≠ 0)
    rcases hsep i hi j hj with h | h
    · exact (false_of_even_antipath hG hP hint hQ.toIsAntipathIn huv heven hi hj h).elim
    · exact (false_of_even_antipath hG hP hint hQ.reverse.toIsAntipathIn
        huv.symm (by rwa [pathLength_reverse]) hj hi h).elim
  · have hS := hsub (T \ {u, v}) ⟨Set.sdiff_subset, fun h => (h huT).2 (Or.inl rfl)⟩
      (hQ.anticonnectedSet_sdiff_ends hG hT hQodd hQ2)
    rw [Nat.odd_iff.mp hodd] at hS
    -- the two disjoint sets of edges have an even number of edges together
    obtain ⟨l, hl, hlu, hlv⟩ : ∃ l ∈ edgeCompleteIndices G (T \ {u, v}) P,
        l ∉ edgeCompleteIndices G (T \ {u}) P ∧ l ∉ edgeCompleteIndices G (T \ {v}) P := by
      by_contra h
      have heq : edgeCompleteIndices G (T \ {u, v}) P =
          edgeCompleteIndices G (T \ {u}) P ∪ edgeCompleteIndices G (T \ {v}) P :=
        Set.Subset.antisymm
          (fun l hl => or_iff_not_imp_left.mpr fun h1 => by_contra fun h2 => h ⟨l, hl, h1, h2⟩)
          (Set.union_subset
            (edgeCompleteIndices_anti fun x hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩)
            (edgeCompleteIndices_anti fun x hx => ⟨hx.1, fun h => hx.2 (Or.inr h)⟩))
      have hdisj : Disjoint (edgeCompleteIndices G (T \ {u}) P)
          (edgeCompleteIndices G (T \ {v}) P) := Set.disjoint_left.mpr fun i hi hi' => by
        have := hsep i hi i hi'
        omega
      rw [heq, Set.ncard_union_eq hdisj finite_edgeCompleteIndices finite_edgeCompleteIndices] at hS
      omega
    exact hasShortAntipath_of_third_edge hG hP hQ.toIsAntipathIn hQ2 hQodd hl hlu hlv

end PaperLib.PerfectGraph
