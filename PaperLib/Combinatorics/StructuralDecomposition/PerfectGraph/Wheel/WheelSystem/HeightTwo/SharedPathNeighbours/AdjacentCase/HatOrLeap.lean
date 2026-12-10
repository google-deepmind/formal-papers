/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No hat and no leap

In the case where `x₂` is adjacent to `y`, the only `Y ∪ {x₂}`-complete vertices of the hole `z-P`
are `z` and `x₀`. The result on holes with exactly two adjacent complete vertices gives a hat or a
leap. This file rules out both when every hub vertex has a neighbour in the interior of `P`.

## Main results

* `false_of_hat_or_leap`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Two rotations of a duplicate-free list that have the same head are equal. -/
private theorem rotate_index_eq {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have hij : i % H.length = j :=
    hnd.getElem_inj_iff.mp ((Option.some.inj hhead).trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

omit [DecidableEq V] [Fintype V] in
/-- At the cut edge `zx₀`, one vertex of a leap has no neighbour in the interior of `P`. -/
private theorem leap_misses_interior [Finite V] {G : SimpleGraph V} {P : List V} {z x₀ x₁ a b : V}
    (hP : IsPathFrom G P x₀ x₁) (hlen : 3 ≤ P.length)
    (hb : b ∉ z :: P)
    (hl : IsLeapForHole G (z :: P) z x₀ a b ∨
      IsLeapForHole G (z :: P) x₀ z a b) :
    ∀ w ∈ interior P, ¬ G.Adj b w := by
  classical
  have := Fintype.ofFinite V
  have hp0 := getElem_zero_of_head? hP.2.1 (by omega)
  have hx₀P := mem_of_head?_eq_some hP.2.1
  have hbz : b ≠ z := fun h => hb (by simp [h])
  have hbx₀ : b ≠ x₀ := fun h => hb (by simp [h, hx₀P])
  rcases hl with hl | hl
  · obtain ⟨hC, i, hhd, hlast, hpath, hpathlen, hab, hnab, hAa, hBb⟩ := hl
    have hrot : (z :: P).rotate i = P ++ [z] := by
      rw [rotate_index_eq hC.2.1 (j := 1) (by simp only [List.length_cons]; omega) hhd
        (by simpa using hp0)]
      simp
    rw [hrot] at hBb
    intro w hw hadj
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hP.1 hw
    have hedge : (G.deleteEdges {s(z, x₀)}).Adj b (P[k]'hk) := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨by rwa [hkw], ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨he, _⟩ | ⟨he, _⟩)
      · exact hbz he
      · exact hbx₀ he
    have he := (hBb k (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)).mp
      (by rw [List.getElem_append_left hk]; exact hedge)
    simp only [List.length_append, List.length_cons, List.length_nil] at he
    omega
  · obtain ⟨hC, i, hhd, hlast, _⟩ := hl
    have hrot := rotate_index_eq hC.2.1 (j := 0) (by simp) hhd (by simp)
    rw [hrot, List.rotate_zero] at hlast
    have hn : 0 < (z :: P).length := by simp
    have hlast' := getElem_last_of_getLast? hlast hn
    have hhead' : (z :: P)[1]'(by simp only [List.length_cons]; omega) = x₀ := by simpa using hp0
    have he := hC.2.1.getElem_inj_iff.mp (hlast'.trans hhead'.symm)
    simp only [List.length_cons] at he
    omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and `S` anticonnected. Let `P` be a path from `x₀` to `x₁` with at least five
vertices such that `z-P` is a hole off `S`. Suppose `z` and `x₀` are adjacent and `S`-complete, and
are the only `S`-complete vertices of the hole. If every vertex of `S` has a neighbour in the
interior of `P`, then we get a contradiction. -/
theorem false_of_hat_or_leap [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {S : Set V}
    (hS : AnticonnectedSet G S) {P : List V} {z x₀ x₁ : V}
    (hP : IsPathFrom G P x₀ x₁) (hC : IsHoleList G (z :: P)) (hlen : 5 ≤ P.length)
    (hdisj : ∀ w ∈ z :: P, w ∉ S) (hzx : G.Adj z x₀)
    (hzS : VertexComplete G z S) (hxS : VertexComplete G x₀ S)
    (honly : ∀ w ∈ z :: P, VertexComplete G w S → w = z ∨ w = x₀)
    (hnb : ∀ s ∈ S, ∃ w ∈ interior P, G.Adj s w) : False := by
  classical
  have := Fintype.ofFinite V
  have hxP := mem_of_head?_eq_some hP.2.1
  rcases hat_or_leap_of_complete_edge G hG S hS (z :: P) hC hdisj
      (by simp only [holeLength, List.length_cons]; omega) z x₀ (by simp)
      (by simp [hxP]) hzx hzS hxS honly with ⟨s, hs, hh⟩ | ⟨a, ha, b, hb, hl⟩
  · obtain ⟨_, _, _, _, _, _, hhat⟩ := hh
    obtain ⟨w, hw, hsw⟩ := hnb s hs
    have hwP := interior_subset hw
    have hwz : w ≠ z := fun he => (List.nodup_cons.mp hC.2.1).1 (he ▸ hwP)
    have hwx := ((mem_interior_iff_of_pathFrom hP).mp hw).2.1
    exact hhat w (by simp [hwP]) hwz hwx hsw
  · obtain ⟨w, hw, hbw⟩ := hnb b hb
    exact leap_misses_interior hP (by omega) (fun h => hdisj b h hb) hl w hw hbw

end PaperLib.PerfectGraph
