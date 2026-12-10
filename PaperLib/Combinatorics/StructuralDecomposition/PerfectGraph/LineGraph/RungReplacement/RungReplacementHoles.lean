/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementLinkage
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Odd holes from an even rung

This file shows that an even rung together with two adjacent outside vertices forms an odd hole when
the two vertices see only opposite ends of the rung. It is used twice in the rung replacement
theorem for prisms.

## Main results

* `top_adj_rung`: a top triangle vertex meets another rung only at its top end
* `even_rung_hole_absurd`: the holes that rule out a bad neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A top triangle vertex meets another rung only at its top end. -/
theorem top_adj_rung [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    a i ∉ R j ∧ ∀ x ∈ R j, (G.Adj (a i) x ↔ x = a j) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hA, hB, hAB, hp, hc⟩ := formPrism_family.mp h
  have hai : a i ∈ R i := mem_of_head?_eq_some (hp i).2.1
  refine ⟨fun hx => FormPrism.paths_disjoint h hij hai hx, ?_⟩
  intro x hx
  rw [hc i j hij _ hai x hx]
  simp [hAB i i]

omit [DecidableEq V] [Fintype V] in
/-- In a Berge graph, let `P` be an even path from `a` to `b` of length at least two, let `x` be
adjacent on `P` only to `a`, and let `y` be adjacent to `x` and `b` but to no other vertex of `P`.
This is impossible, since `y-x-P-y` would be an odd hole. -/
theorem even_rung_hole_absurd [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {P : List V} {a b x y : V} (hP : IsPathFrom G P a b)
    (heven : Even (pathLength P)) (hlen : 2 ≤ pathLength P)
    (hx : x ∉ P) (hxadj : ∀ z ∈ P, G.Adj x z ↔ z = a)
    (hyx : G.Adj y x) (hyb : G.Adj y b)
    (hytrim : ∀ z ∈ P.dropLast, ¬ G.Adj y z) : False := by
  classical
  have := Fintype.ofFinite V
  have hlen' : 3 ≤ P.length := by dsimp [pathLength] at hlen; omega
  have hab : a ≠ b := by
    intro he
    have hpos : 0 < P.length := by omega
    have h0 := getElem_zero_of_head? hP.head?_eq hpos
    have hn := getElem_last_of_getLast? hP.getLast?_eq hpos
    have hind := hP.nodup.getElem_inj_iff.mp (h0.trans (he.trans hn.symm))
    omega
  have ha : a ∈ P := mem_of_head?_eq_some hP.head?_eq
  have hb : b ∈ P := mem_of_getLast?_eq_some hP.getLast?_eq
  have hy : y ∉ P := by
    intro hyp
    have he : y = a := (hxadj y hyp).mp hyx.symm
    exact ends_nonadj hP hlen' (he ▸ hyb)
  have hhole : IsHoleList G (y :: x :: P) := by
    refine isHoleList_of_path_add_two_vertices hP (by omega)
      ((hxadj a ha).mpr rfl) hyb hyx.symm hx hy ?_ ?_ ?_ ?_
    · exact fun hxb => hab ((hxadj b hb).mp hxb).symm
    · exact hytrim a ((mem_dropLast hP).mpr ⟨ha, hab⟩)
    · intro z hz hxz
      have hz' := (mem_interior_iff_of_pathFrom hP).mp hz
      exact hz'.2.1 ((hxadj z hz'.1).mp hxz)
    · intro z hz
      have hz' := (mem_interior_iff_of_pathFrom hP).mp hz
      exact hytrim z ((mem_dropLast hP).mpr ⟨hz'.1, hz'.2.2⟩)
  have he := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_cons, Nat.even_iff] at he
  simp only [pathLength, Nat.even_iff] at heven
  omega

end PaperLib.PerfectGraph
