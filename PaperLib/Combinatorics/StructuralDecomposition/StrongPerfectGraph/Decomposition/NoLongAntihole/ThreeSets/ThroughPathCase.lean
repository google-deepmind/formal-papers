/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CommonNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.OddPathCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.UniqueEndsParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import Mathlib.Tactic.TypeStar

/-!
# Three complete sets and a through-path

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be anticonnected sets that are pairwise complete. Let `F`
be a set with no vertex complete to two of them. Suppose a path `P` in `F` joins the unique
`X₁`-complete vertex of `F` to the unique `X₂`-complete vertex and contains an `X₃`-complete vertex.
This file shows that this cannot happen. The path `P` and its two subpaths before the first and
after the last `X₃`-complete vertex have odd length, so the subpath between the first and the last
`X₃`-complete vertex has odd length. By the result on odd paths with complete ends, `P` has an
`X₃`-complete edge `cd`. For `i = 1, 2`, some `xᵢ ∈ Xᵢ` is nonadjacent to `c` and `d`. The rest of
`P` with `x₁` and `x₂` contains a path from the vertex before `c` to the vertex after `d`, which
passes through `x₁` or `x₂`. This path closes with `c` and `d` into a hole of length at least six
with a further `X₃`-complete vertex, which gives an odd wheel or a vertex adjacent to three
consecutive vertices of the hole. Both are impossible in `F₁₁`.

## Main results

* `false_of_throughPath`: a through-path cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `X, Y, Z` be anticonnected and pairwise complete, and let `P` be a path from `a` to `b ≠ a`
whose only `X`-complete vertex is `a` and whose only `Y`-complete vertex is `b`. If `P` contains a
`Z`-complete vertex, but `a` and `b` are not `Z`-complete, then two consecutive internal vertices of
`P` are `Z`-complete. -/
private theorem exists_vertexComplete_of_unique_ends [Finite V] (hG : InF11 G) {X Y Z : Set V}
    (hX : AnticonnectedSet G X) (hY : AnticonnectedSet G Y) (hZ : AnticonnectedSet G Z)
    (hXY : G.IsCompleteBetween X Y) (hXZ : G.IsCompleteBetween X Z)
    (hYZ : G.IsCompleteBetween Y Z) {P : List V} {a b : V} (hP : IsPathFrom G P a b) (hab : a ≠ b)
    (hXP : ∀ w ∈ P, (VertexComplete G w X ↔ w = a))
    (hYP : ∀ w ∈ P, (VertexComplete G w Y ↔ w = b)) (ha : ¬ VertexComplete G a Z)
    (hb : ¬ VertexComplete G b Z) (hZP : ∃ w ∈ P, VertexComplete G w Z) :
    ∃ (m : ℕ) (hm : m + 3 < P.length),
      VertexComplete G P[m + 1] Z ∧ VertexComplete G P[m + 2] Z := by
  obtain ⟨k, hkmin⟩ := exists_isLeast_positions hZP
  obtain ⟨m, hmmax⟩ := exists_isGreatest_positions hZP
  obtain ⟨hleft, hleftZ⟩ := hP.take_of_isLeast hkmin
  obtain ⟨hright, hrightZ⟩ := hP.drop_of_isGreatest hmmax
  obtain ⟨hk, hkZ⟩ := hkmin.1
  obtain ⟨hm, hmZ⟩ := hmmax.1
  have hkm := hkmin.2 hmmax.1
  have h₁ := odd_pathLength_of_unique_ends hG hX hZ hXZ hleft (fun h => ha (h ▸ hkZ))
    (fun w hw => hXP w (List.mem_of_mem_take hw)) hleftZ
  have h₂ := odd_pathLength_of_unique_ends hG hZ hY hYZ.symm hright (fun h => hb (h ▸ hmZ))
    hrightZ fun w hw => hYP w (List.mem_of_mem_drop hw)
  have h := odd_pathLength_of_unique_ends hG hX hY hXY hP hab hXP hYP
  have hodd : Odd (pathLength ((P.drop k).take (m - k + 1))) := by
    simp only [pathLength.eq_1, List.length_take, List.length_drop, Nat.odd_iff] at h h₁ h₂ ⊢
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := exists_edgeComplete_of_odd_path hG
    (hP.isPathList.isPathFrom_slice hkm hm) hodd hZ hkZ hmZ
  obtain ⟨t, ht, htZ, htZ'⟩ : ∃ (t : ℕ) (ht : t + 1 < P.length),
      VertexComplete G P[t] Z ∧ VertexComplete G P[t + 1] Z := by
    obtain ⟨t, ht, ⟨h, h'⟩ | ⟨h, h'⟩⟩ :=
      hP.isPathList.exists_index_of_adj (List.mem_of_mem_drop (List.mem_of_mem_take hc))
        (List.mem_of_mem_drop (List.mem_of_mem_take hd)) hcd.1
    exacts [⟨t, ht, h ▸ hcd.2.1, h' ▸ hcd.2.2⟩, ⟨t, ht, h ▸ hcd.2.2, h' ▸ hcd.2.1⟩]
  -- the ends of `P` are not `Z`-complete, so the two vertices are internal
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (hP.pos_of_getElem_ne (by omega) fun h => ha (h ▸ htZ)).ne'
  exact ⟨m, hP.succ_lt_of_getElem_ne ht fun h => hb (h ▸ htZ'), htZ, htZ'⟩

/-- Let `c` and `d` be the vertices in positions `m + 1` and `m + 2` of a path `P` from `a` to `b`,
and let `x₁` and `x₂` be adjacent vertices, both nonadjacent to `c` and `d`, such that `x₁` sees `a`
and `x₂` sees `b`. Then some path `R` runs from the vertex before `c` to the vertex after `d` and
contains `x₁` or `x₂`. It avoids `c` and `d`, and each of `c` and `d` has only one neighbour on it,
the end next to it on `P`. The path `R` is found in the connected set formed by the two remaining
parts of `P` with `x₁` and `x₂`. It contains `x₁` or `x₂`, since there is no edge between the two
parts. -/
private theorem exists_path_around_edge {P : List V} {a b x₁ x₂ : V} (hP : IsPathFrom G P a b)
    {m : ℕ} (hm : m + 3 < P.length) (hx₁P : x₁ ∉ P) (hx₂P : x₂ ∉ P) (hx : G.Adj x₁ x₂)
    (hax : G.Adj a x₁) (hbx : G.Adj b x₂) (hcx₁ : ¬ G.Adj P[m + 1] x₁) (hcx₂ : ¬ G.Adj P[m + 1] x₂)
    (hdx₁ : ¬ G.Adj P[m + 2] x₁) (hdx₂ : ¬ G.Adj P[m + 2] x₂) :
    ∃ R : List V, IsPathFrom G R P[m] P[m + 3] ∧ (x₁ ∈ R ∨ x₂ ∈ R) ∧
      (∀ w ∈ R, w ∈ P ∨ w = x₁ ∨ w = x₂) ∧ P[m + 1] ∉ R ∧ P[m + 2] ∉ R ∧
      (∀ w ∈ R, (G.Adj P[m + 1] w ↔ w = P[m])) ∧ ∀ w ∈ R, (G.Adj P[m + 2] w ↔ w = P[m + 3]) := by
  have hL := hP.take_succ (k := m) (by omega)
  have hM := hP.drop hm
  have hS : ConnectedSet G
      (({w | w ∈ P.take (m + 1)} ∪ {x₁}) ∪ ({w | w ∈ P.drop (m + 3)} ∪ {x₂})) :=
    ConnectedSet.union
      (hL.isPathList.connectedSet_setOf_mem.union_singleton ⟨a, hL.ends_mem.1, hax.symm⟩)
      (hM.isPathList.connectedSet_setOf_mem.union_singleton ⟨b, hM.ends_mem.2, hbx.symm⟩)
      (Or.inr ⟨x₁, Or.inr rfl, x₂, Or.inr rfl, hx⟩)
  obtain ⟨R, hR, hRS⟩ := hS.exists_isPathFrom
    (Or.inl (Or.inl hL.ends_mem.2)) (Or.inr (Or.inl hM.ends_mem.1))
  have hRmem : ∀ w ∈ R, (∃ (t : ℕ) (ht : t < P.length), (t ≤ m ∨ m + 3 ≤ t) ∧ P[t] = w) ∨
      w = x₁ ∨ w = x₂ := by
    intro w hw
    rcases hRS w hw with (h | h) | (h | h)
    · obtain ⟨t, ht, htm, h⟩ := mem_take_succ_iff_exists_getElem.mp h
      exact Or.inl ⟨t, ht, Or.inl htm, h⟩
    · exact Or.inr (Or.inl h)
    · obtain ⟨t, ht, htm, h⟩ := mem_drop_iff_exists_le_getElem.mp h
      exact Or.inl ⟨t, ht, Or.inr htm, h⟩
    · exact Or.inr (Or.inr h)
  -- `R` avoids `c` and `d`, and each of them has only one neighbour on `R`
  have hedge : ∀ (r s : ℕ) (hr : r < P.length) (hs : s < P.length),
      r = m + 1 ∧ s = m ∨ r = m + 2 ∧ s = m + 3 → ¬ G.Adj P[r] x₁ → ¬ G.Adj P[r] x₂ →
        P[r] ∉ R ∧ ∀ w ∈ R, (G.Adj P[r] w ↔ w = P[s]) := by
    refine fun r s hr hs hrs h₁ h₂ => ⟨fun h => ?_, fun w hw => ?_⟩
    · rcases hRmem _ h with ⟨t, ht, htm, h⟩ | h | h
      · have := hP.nodup.getElem_inj_iff.mp h
        omega
      · exact hx₁P (h ▸ List.getElem_mem _)
      · exact hx₂P (h ▸ List.getElem_mem _)
    · rcases hRmem w hw with ⟨t, ht, htm, rfl⟩ | rfl | rfl
      · rw [hP.adj_iff _ ht, hP.nodup.getElem_inj_iff]
        omega
      · exact iff_of_false h₁ fun h => hx₁P (h ▸ List.getElem_mem _)
      · exact iff_of_false h₂ fun h => hx₂P (h ▸ List.getElem_mem _)
  obtain ⟨hcR, hcR'⟩ := hedge _ _ _ _ (Or.inl ⟨rfl, rfl⟩) hcx₁ hcx₂
  obtain ⟨hdR, hdR'⟩ := hedge _ _ _ _ (Or.inr ⟨rfl, rfl⟩) hdx₁ hdx₂
  refine ⟨R, hR, ?_, fun w hw => ?_, hcR, hdR, hcR', hdR'⟩
  · by_contra! hxR
    -- an edge of `R` leaves the part of `P` up to position `m`
    obtain ⟨w, hwR, hw, w', hw'R, hw', hadj⟩ :=
      (hR.isPathList.connectedSet_setOf_mem.reachableIn subset_rfl
        hR.ends_mem.1 hR.ends_mem.2).exists_adj_of_mem_of_notMem
        (C := {w | w ∈ P.take (m + 1)}) hL.ends_mem.2 fun h => by
          obtain ⟨t, ht, htm, h⟩ := mem_take_succ_iff_exists_getElem.mp h
          have := hP.nodup.getElem_inj_iff.mp h
          omega
    obtain ⟨s, hs, hsm, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hw
    rcases hRmem w' hw'R with ⟨t, ht, htm, rfl⟩ | rfl | rfl
    · have := (hP.adj_iff hs ht).mp hadj
      exact hw' (mem_take_succ_iff_exists_getElem.mpr ⟨t, ht, by omega, rfl⟩)
    · exact hxR.1 hw'R
    · exact hxR.2 hw'R
  · exact (hRmem w hw).imp_left fun ⟨t, ht, _, h⟩ => h ▸ List.getElem_mem ht

/-- Let `G` be in `F₁₁`, let `X 0, X 1, X 2` be anticonnected and pairwise complete, and let `F` be
disjoint from them. If no vertex of `F` is complete to two of them, then `F` is not a through-path
for the sets of `X i`-complete vertices. -/
theorem false_of_throughPath [Finite V] (hG : InF11 G) {X : Fin 3 → Set V}
    (hXa : ∀ i, AnticonnectedSet G (X i)) (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j))
    {F : Set V} (hFX : ∀ w ∈ F, ∀ i, w ∉ X i)
    (hno : ∀ w ∈ F, ∀ i j, i ≠ j → VertexComplete G w (X i) → ¬ VertexComplete G w (X j))
    {i j k : Fin 3} {P : List V} {a b : V}
    (hF : IsThroughPath G F (fun i => {w | VertexComplete G w (X i)}) i j k P a b) : False := by
  obtain ⟨hij, hik, hjk, hP, hPF, ha, hb, haF, hbF, hPk⟩ := hF
  obtain ⟨haP, hbP⟩ := hP.ends_mem
  have hak := hno a (hPF a haP) i k hik ha
  have hbk := hno b (hPF b hbP) j k hjk hb
  -- the vertices in positions `m + 1` and `m + 2` are `X k`-complete
  obtain ⟨m, hm, htZ, htZ'⟩ := exists_vertexComplete_of_unique_ends hG (hXa i) (hXa j) (hXa k)
    (hXc i j hij) (hXc i k hik) (hXc j k hjk) hP (fun h => hno a (hPF a haP) i j hij ha (h ▸ hb))
    (fun w hw => ⟨haF w (hPF w hw), fun h => h ▸ ha⟩)
    (fun w hw => ⟨hbF w (hPF w hw), fun h => h ▸ hb⟩) hak hbk hPk
  have hPX : ∀ l, l ≠ k → ∀ w ∈ P, VertexComplete G w (X k) → ¬ VertexComplete G w (X l) :=
    fun l hl w hw => hno w (hPF w hw) k l hl.symm
  have hadj := hP.isPathList.adj_succ (i := m + 1) (by omega)
  have hx : ∀ l l', l ≠ k → l' ≠ k → l ≠ l' →
      ∃ x ∈ X l, ¬ G.Adj P[m + 1] x ∧ ¬ G.Adj P[m + 2] x := fun l l' hl hl' hll' =>
    exists_common_nonneighbour hG (hXa l) (hXa l') (hXc l l' hll') hadj
      (hPX l hl _ (List.getElem_mem _) htZ) (hPX l hl _ (List.getElem_mem _) htZ')
      (hPX l' hl' _ (List.getElem_mem _) htZ) (hPX l' hl' _ (List.getElem_mem _) htZ')
  obtain ⟨x₁, hx₁, hcx₁, hdx₁⟩ := hx i j hik hjk hij
  obtain ⟨x₂, hx₂, hcx₂, hdx₂⟩ := hx j i hjk hik hij.symm
  obtain ⟨R, hR, hxR, hRP, hcR, hdR, hcR', hdR'⟩ := exists_path_around_edge hP hm
    (fun h => hFX _ (hPF _ h) i hx₁) (fun h => hFX _ (hPF _ h) j hx₂) (hXc i j hij hx₁ hx₂)
    (ha x₁ hx₁) (hb x₂ hx₂) hcx₁ hcx₂ hdx₁ hdx₂
  -- `R` closes with the edge into a hole of length at least six
  have hR3 : 3 ≤ R.length := hR.three_le_length_of_not_adj
    (hP.isPathList.ne_of_ne_index _ _ (by omega))
    (hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega))
  have hhole := hR.isHoleList_of_two_attachments (by rw [pathLength.eq_1]; omega) hadj
    ⟨hcR, hcR'⟩ ⟨hdR, hdR'⟩
  have h6 : 6 ≤ (P[m + 2] :: P[m + 1] :: R).length := by
    obtain ⟨n, hn⟩ := hG.isBerge.even_of_isHoleList hhole
    simp only [List.length_cons] at hn ⊢
    omega
  -- the neighbours of the edge on the hole are not `X k`-complete
  obtain ⟨z, hz⟩ : (X k).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h => hak (by simp [VertexComplete, h])
  obtain ⟨hmz, hmz'⟩ := not_adj_ends_of_two_attachments hG.toInF10 hR hR3 hadj hcR' hdR'
    (htZ z hz).symm (htZ' z hz).symm
  -- so the ends of the edge are the only `X k`-complete vertices of the hole
  have hCX : ∀ w ∈ P[m + 2] :: P[m + 1] :: R, w ∉ X k := by
    intro w hw hwk
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hFX _ (hPF _ (List.getElem_mem _)) k hwk
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hFX _ (hPF _ (List.getElem_mem _)) k hwk
    rcases hRP w hw with h | rfl | rfl
    · exact hFX _ (hPF _ h) k hwk
    · exact Set.disjoint_left.mp (hXc i k hik).disjoint hx₁ hwk
    · exact Set.disjoint_left.mp (hXc j k hjk).disjoint hx₂ hwk
  have hnbr : ∀ w ∈ P[m + 2] :: P[m + 1] :: R, (G.Adj w P[m + 1] ∨ G.Adj w P[m + 2]) →
      VertexComplete G w (X k) → w = P[m + 1] ∨ w = P[m + 2] := by
    intro w hw hadjw hwZ
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr rfl
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl rfl
    rcases hadjw with h | h
    · exact (hmz ((hcR' w hw).mp h.symm ▸ (hwZ z hz).symm)).elim
    · exact (hmz' ((hdR' w hw).mp h.symm ▸ (hwZ z hz).symm)).elim
  have honly := only_two_complete hG.isBerge hG.not_isOddWheel hhole h6 (hXa k) hCX
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hadj htZ htZ' hnbr
  -- but `x₁` or `x₂` is another one
  have hxP : ∀ l, l ≠ k → ∀ x ∈ X l, x ∉ R := fun l hl x hx hxR =>
    (honly x (by simp [hxR]) fun y hy => hXc l k hl hx hy).elim
      (fun h => hFX _ (hPF _ (List.getElem_mem _)) l (h ▸ hx))
      fun h => hFX _ (hPF _ (List.getElem_mem _)) l (h ▸ hx)
  exact hxR.elim (hxP i hik x₁ hx₁) (hxP j hjk x₂ hx₂)

end PaperLib.PerfectGraph
