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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# A linkage in the rung replacement argument

This file uses the path linkage lemma for triangles on three paths of a prism. It shows that a
vertex missing two top vertices cannot see both the first rung and the extended third rung.

## Main results

* `no_neighbor_before_end`: a vertex missing two top vertices has no neighbour before the end of the
  new rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A vertex lies on a path with its last vertex dropped exactly when it lies on the path and is not
the last vertex. -/
theorem mem_dropLast {G : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom G P a b) : x ∈ P.dropLast ↔ x ∈ P ∧ x ≠ b := by
  have he : P.getLast hP.ne_nil = b := Option.some.inj
    ((List.getLast?_eq_some_getLast hP.ne_nil).symm.trans hP.getLast?_eq)
  rw [mem_dropLast_iff hP.nodup hP.ne_nil, he]

omit [Fintype V] [DecidableEq V] in
/-- The two ends of an induced path with at least three vertices are not adjacent. -/
theorem ends_nonadj {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hlen : 3 ≤ P.length) : ¬ G.Adj a b := by
  have h := path_ends_not_adj hP.isPathList hlen
  rwa [getElem_zero_of_head? hP.head?_eq (by omega),
    getElem_last_of_getLast? hP.getLast?_eq (by omega)] at h

omit [DecidableEq V] [Fintype V] in
private theorem link_extended [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    (hlen : 3 ≤ (R 1).length) (y : V) (hya : G.Adj y (a 1))
    (hy0 : ∃ x ∈ (R 0).dropLast, G.Adj y x)
    (hy2 : (∃ x ∈ R 2, G.Adj y x) ∨ G.Adj y (b 1)) :
    VertexCanBeLinkedOntoTriangle G y (a 0) (a 1) (a 2) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hA, hB, hAB, hp, hc⟩ := formPrism_family.mp h
  have ha (i : Fin 3) : a i ∈ R i := mem_of_head?_eq_some (hp i).2.1
  have hb (i : Fin 3) : b i ∈ R i := mem_of_getLast?_eq_some (hp i).2.2
  have hd (i j : Fin 3) (hij : i ≠ j) {x : V} (hi : x ∈ R i) (hj : x ∈ R j) :
      False := FormPrism.paths_disjoint h hij hi hj
  have htrim (x : V) (hx : x ∈ (R 0).dropLast) : x ∈ R 0 ∧ x ≠ b 0 :=
    (mem_dropLast (hp 0)).mp hx
  have hlen0 := FormPrism.two_le_length h 0
  have hpath0 : IsPathList G (R 0).dropLast := by
    rw [List.dropLast_eq_take]
    exact isPathList_take (hp 0).1 (by omega)
  have hhead0 : (R 0).dropLast.head? = some (a 0) := by
    rw [List.head?_dropLast, ite_eq_left (by omega)]
    exact (hp 0).2.1
  have hpath2 : IsPathFrom G (R 2 ++ [b 1]) (a 2) (b 1) := by
    refine isPathFrom_concat (hp 2) (hB 1 2 (by decide)) ?_ ?_
    · exact fun hx => hd 1 2 (by decide) (hb 1) hx
    · intro x hx hxb hbx
      rcases (hc 1 2 (by decide) _ (hb 1) x hx).mp hbx with hh | hh
      · exact hAB 1 1 hh.1.symm
      · exact hxb hh.2
  have hmid : ¬ G.Adj (a 1) (b 1) := ends_nonadj (hp 1) hlen
  refine ⟨(R 0).dropLast, [a 1], R 2 ++ [b 1],
    ⟨hpath0, isPathList_singleton G _, hpath2.isPathList⟩,
    ⟨?_, ?_, ?_⟩, ⟨Or.inl hhead0, Or.inl rfl, Or.inl hpath2.head?_eq⟩,
    ⟨?_, ?_, ?_⟩, hy0, ⟨a 1, by simp, hya⟩, ?_⟩
  · intro x hx hx1
    have he : x = a 1 := by simpa using hx1
    exact hd 0 1 (by decide) (htrim x hx).1 (he ▸ ha 1)
  · intro x hx hx2
    rcases List.mem_append.mp hx2 with hx2 | hx2
    · exact hd 0 2 (by decide) (htrim x hx).1 hx2
    · have he : x = b 1 := by simpa using hx2
      exact hd 0 1 (by decide) (htrim x hx).1 (he ▸ hb 1)
  · intro x hx hx2
    have he : x = a 1 := by simpa using hx
    subst x
    rcases List.mem_append.mp hx2 with hx2 | hx2
    · exact hd 1 2 (by decide) (ha 1) hx2
    · exact hAB 1 1 (by simpa using hx2)
  · intro x hx z hz
    have he : z = a 1 := by simpa using hz
    subst z
    rw [hc 0 1 (by decide) x (htrim x hx).1 _ (ha 1)]
    simp [(htrim x hx).2]
  · intro x hx z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [hc 0 2 (by decide) x (htrim x hx).1 z hz]
      simp [(htrim x hx).2]
    · have he : z = b 1 := by simpa using hz
      subst z
      rw [hc 0 1 (by decide) x (htrim x hx).1 _ (hb 1)]
      simp [(htrim x hx).2, (hAB 1 1).symm, (hAB 2 1).symm]
  · intro x hx z hz
    have he : x = a 1 := by simpa using hx
    subst x
    rcases List.mem_append.mp hz with hz | hz
    · rw [hc 1 2 (by decide) _ (ha 1) z hz]
      simp [hAB 1 1]
    · have he : z = b 1 := by simpa using hz
      subst z
      simp [hmid, (hAB 2 1).symm]
  · rcases hy2 with ⟨x, hx, hyx⟩ | hyb
    · exact ⟨x, List.mem_append_left _ hx, hyx⟩
    · exact ⟨b 1, by simp, hyb⟩

omit [DecidableEq V] [Fintype V] in
/-- In a prism in a Berge graph, a vertex adjacent to the second top vertex but not to the first or
third, with a neighbour in the third rung or at the second bottom vertex, has no neighbour in the
first rung before its last vertex. -/
theorem no_neighbor_before_end [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (hlen : 3 ≤ (R 1).length)
    {y : V} (hy0 : ¬ G.Adj y (a 0)) (hy1 : G.Adj y (a 1))
    (hy2 : ¬ G.Adj y (a 2))
    (hyb : (∃ x ∈ R 2, G.Adj y x) ∨ G.Adj y (b 1)) :
    ∀ x ∈ (R 0).dropLast, ¬ G.Adj y x := by
  classical
  have := Fintype.ofFinite V
  intro x hx hyx
  have hlink := link_extended h hlen y hy1 ⟨x, hx, hyx⟩ hyb
  rcases adj_two_of_linked_onto_triangle G hG y _ _ _ hlink with hh | hh | hh
  · exact hy0 hh.1
  · exact hy0 hh.1
  · exact hy2 hh.2

end PaperLib.PerfectGraph
