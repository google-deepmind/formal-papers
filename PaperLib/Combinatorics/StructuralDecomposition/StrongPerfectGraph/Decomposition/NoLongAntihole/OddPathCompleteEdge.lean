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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# Odd paths between complete vertices have a complete edge

Let `G` be in `F₁₁`, let `X` be anticonnected, and let `P` be a path of odd length whose ends are
`X`-complete. This file shows that some edge of `P` is `X`-complete. This strengthens the result on
odd paths with complete ends, which also allows `P` to have length three. In that case write `P` as
`p₁-p₂-p₃-p₄`. An odd antipath of length at least three joins `p₂` and `p₃` with interior in `X`,
and together with `p₁` and `p₄` it closes into an antihole of length more than four. This is
impossible in `F₁₁`.

## Main results

* `exists_edgeComplete_of_odd_path`: some edge is complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- A four-vertex induced path `[p1, p2, p3, p4]` whose ends are `X`-complete cannot have an odd
antipath `Q` from `p2` to `p3` with interior in `X` inside an `InF11` graph. -/
private theorem false_of_four_path_and_odd_antipath {G : SimpleGraph V} (hG : InF11 G)
    {X : Set V} {p1 p2 p3 p4 : V} {Q : List V}
    (hpl : IsPathList G [p1, p2, p3, p4])
    (hp1c : VertexComplete G p1 X) (hp4c : VertexComplete G p4 X)
    (hQ : IsAntipathFrom G Q p2 p3) (hQodd : Odd (pathLength Q))
    (hQint : ∀ w ∈ interior Q, w ∈ X) : False := by
  have hadj : ∀ (i j : ℕ) (hi : i < 4) (hj : j < 4),
      G.Adj ([p1, p2, p3, p4][i]'hi) ([p1, p2, p3, p4][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) :=
    fun i j hi hj => hpl.adj_iff hi hj
  have e01 : G.Adj p1 p2 := (hadj 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
  have e12 : G.Adj p2 p3 := (hadj 1 2 (by omega) (by omega)).mpr (Or.inl rfl)
  have e23 : G.Adj p3 p4 := (hadj 2 3 (by omega) (by omega)).mpr (Or.inl rfl)
  have n02 : ¬ G.Adj p1 p3 := fun h => by have := (hadj 0 2 (by omega) (by omega)).mp h; omega
  have n03 : ¬ G.Adj p1 p4 := fun h => by have := (hadj 0 3 (by omega) (by omega)).mp h; omega
  have n13 : ¬ G.Adj p2 p4 := fun h => by have := (hadj 1 3 (by omega) (by omega)).mp h; omega
  have hnd4 : ([p1, p2, p3, p4] : List V).Nodup := hpl.nodup
  have d02 : p1 ≠ p3 := by rintro rfl; simp at hnd4
  have d03 : p1 ≠ p4 := by rintro rfl; simp at hnd4
  have d13 : p2 ≠ p4 := by rintro rfl; simp at hnd4
  have d01 : p1 ≠ p2 := by rintro rfl; simp at hnd4
  have d23 : p3 ≠ p4 := by rintro rfl; simp at hnd4
  have hQ' : IsPathFrom Gᶜ Q p2 p3 := hQ
  have hQ1 : pathLength Q ≠ 1 := fun h1 => (isPathFrom_ends_adj_of_length_one hQ' h1).2 e12
  have hQ3 : 3 ≤ pathLength Q := by rcases hQodd with ⟨m, hm⟩; omega
  have hQmem : ∀ w ∈ Q, w = p2 ∨ w = p3 ∨ w ∈ X := fun w hw => by
    by_cases hw2 : w = p2
    · exact Or.inl hw2
    by_cases hw3 : w = p3
    · exact Or.inr (Or.inl hw3)
    · exact Or.inr (Or.inr (hQint w ((mem_interior_iff_of_pathFrom hQ').mpr ⟨hw, hw2, hw3⟩)))
  have hp1Q : p1 ∉ Q := fun hw => by
    rcases hQmem p1 hw with h | h | h
    · exact d01 h
    · exact d02 h
    · exact G.irrefl (hp1c p1 h)
  have hp4Q : p4 ∉ Q := fun hw => by
    rcases hQmem p4 hw with h | h | h
    · exact d13 h.symm
    · exact d23 h.symm
    · exact G.irrefl (hp4c p4 h)
  have hhole : IsHoleList Gᶜ (p1 :: p4 :: Q) :=
    isHoleList_of_path_add_two_vertices hQ' (by omega)
      ⟨d13.symm, fun h => n13 h.symm⟩ ⟨d02, n02⟩ ⟨d03.symm, fun h => n03 h.symm⟩
      hp4Q hp1Q (fun h => h.2 e23.symm) (fun h => h.2 e01)
      (fun x hx h => h.2 (hp4c x (hQint x hx))) (fun x hx h => h.2 (hp1c x (hQint x hx)))
  have h4 := hG.2 (p1 :: p4 :: Q) hhole
  rw [length_cons_cons_eq_pathLength_add_three p4 p1 hQ'.isPathList.ne_nil] at h4
  omega

/-- Let `G` be in `F₁₁`, let `X` be anticonnected, and let `P` be a path of odd length whose ends
are `X`-complete. Then some edge of `P` is `X`-complete. This is statement 24.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_edgeComplete_of_odd_path [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (P : List V) (u v : V) (hP : IsPathFrom G P u v) (hodd : Odd (pathLength P))
    (X : Set V) (hX : AnticonnectedSet G X)
    (huX : VertexComplete G u X) (hvX : VertexComplete G v X) :
    ∃ a ∈ P, ∃ b ∈ P, EdgeComplete G X a b := by
  classical
  by_contra hcon
  have hpl : IsPathList G P := hP.isPathList
  have hlenP : 2 ≤ P.length := by
    have h1 := pathLength.eq_1 P; have h2 := path_length_pos hpl; rcases hodd with ⟨k, hk⟩; omega
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hP0 : (P[0]'h0lt) = u := getElem_zero_of_head? hP.head?_eq h0lt
  have hPn : (P[P.length - 1]'hnlt) = v := getElem_last_of_getLast? hP.getLast?_eq h0lt
  have hXP : X ⊆ {w : V | w ∈ P}ᶜ := fun x hxX hxP => by
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxP
    have hux := (hpl.adj_iff h0lt hk).mp (by rw [hP0, hkx]; exact huX x hxX)
    have hvx := (hpl.adj_iff hnlt hk).mp (by rw [hPn, hkx]; exact hvX x hxX)
    have hpe := pathLength.eq_1 P; rcases hodd with ⟨m, hm⟩; omega
  rcases complete_edge_or_short_of_odd_path G hG.inF10.inF9.inF8.inF7.inF6.inF5 P u v hP hodd
      X hXP hX huX hvX with h1 | ⟨hlen3, c, d, hcd, Q, hQ, hQodd, hQint⟩
  · exact hcon h1
  have hP4 : P.length = 4 := by have := pathLength.eq_1 P; omega
  obtain ⟨p1, p2, p3, p4, hPeq⟩ := length_eq_four hP4
  subst hPeq
  have hcp2 : p2 = c ∧ p3 = d := by simpa [interior] using hcd
  obtain ⟨rfl, rfl⟩ := hcp2
  have hu1 : u = p1 := (by simpa using hP.head?_eq : p1 = u).symm
  have hv4 : v = p4 := (by simpa using hP.getLast?_eq : p4 = v).symm
  exact false_of_four_path_and_odd_antipath hG hpl (hu1 ▸ huX) (hv4 ▸ hvX) hQ hQodd hQint

end PaperLib.PerfectGraph
