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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Odd holes and links onto triangles

This file gives three arguments used when the branch is a single edge. First, let `st` be an edge of
a bipartite graph `H`, and let `X` be a set of edges that agrees, apart from `st`, with the set of
edges at `s` or `t`. Then every other vertex is incident with at most one edge of `X`, since two
would make a triangle. Second, let three paths `P`, `Q` and `C` end at the vertices `a`, `b` and `c`
of a triangle, with no other edges between them. Let `t` have no neighbours on `Q` and `C`, and let
`y` be adjacent to `t` and to vertices of `Q` and `C`, but not to `a` and not to both `b` and `c`.
Then `t` has no neighbour on `P`, since otherwise `y` could be linked onto the triangle, against the
result on linking a vertex onto a triangle. Third, if `P` and `Q` are paths whose lengths have even
sum, then a cycle `y-t-z-P-Q-y` of the right shape is an odd hole, so it cannot occur in a Berge
graph.

## Main results

* `outside_stars_subsingleton`: other vertices meet `X` at most once
* `no_neighbor_of_triangle_link`: no neighbour on the first path
* `short_case_hole_absurd`: the odd hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- For a one-edge branch, no third vertex can have two incident edges in the union
of its end-stars. Two such edges would make a triangle in the bipartite graph. -/
theorem outside_stars_subsingleton {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) {s t v : W} (hst : H.Adj s t)
    (hvs : v ≠ s) (hvt : v ≠ t) {X : Set (Sym2 W)}
    (hX : X \ {s(s, t)} = (incidentEdges H s ∪ incidentEdges H t) \ {s(s, t)}) :
    (incidentEdges H v ∩ X).Subsingleton := by
  intro e he f hf
  have classify : ∀ e ∈ incidentEdges H v ∩ X, e = s(v, s) ∨ e = s(v, t) := by
    intro e he
    have hne : e ≠ s(s, t) := by
      intro h
      have hv := he.1.2
      rw [h, Sym2.mem_iff] at hv
      exact hv.elim hvs hvt
    have hh : e ∈ X \ {s(s, t)} := ⟨he.2, hne⟩
    rw [hX] at hh
    rcases hh.1 with hs | ht
    · exact Or.inl ((Sym2.mem_and_mem_iff hvs).mp ⟨he.1.2, hs.2⟩)
    · exact Or.inr ((Sym2.mem_and_mem_iff hvt).mp ⟨he.1.2, ht.2⟩)
  rcases classify e he with rfl | rfl <;> rcases classify f hf with rfl | rfl
  · rfl
  · exact (no_triangle_of_bipartite hbip
      (show H.Adj v s from he.1.1) hst (show H.Adj v t from hf.1.1)).elim
  · exact (no_triangle_of_bipartite hbip
      (show H.Adj v s from hf.1.1) hst (show H.Adj v t from he.1.1)).elim
  · rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, and let `P`, `Q` and `C` be disjoint paths, where `P` ends at `a`, `Q` starts
at `b` and `C` starts at `c`, and the only edges between them are `ab`, `ac` and `bc`. Let `t` lie
off `Q` and `C` with no neighbours on them, and let `y` be adjacent to `t`, to some vertex of `Q`
and to some vertex of `C`. If `y` is not adjacent to `a` and not adjacent to both `b` and `c`, then
`t` has no neighbour on `P`. -/
theorem no_neighbor_of_triangle_link [Finite V]
    (hG : IsBerge G) {P Q C : List V} {a b c t y : V}
    (hP : IsPathList G P) (hQ : IsPathList G Q) (hC : IsPathList G C)
    (ha : P.getLast? = some a) (hb : Q.head? = some b) (hc : C.head? = some c)
    (hdPQ : ∀ x ∈ P, x ∉ Q) (hdPC : ∀ x ∈ P, x ∉ C)
    (hdQC : ∀ x ∈ Q, x ∉ C)
    (hPQ : ∀ x ∈ P, ∀ z ∈ Q, G.Adj x z ↔ x = a ∧ z = b)
    (hPC : ∀ x ∈ P, ∀ z ∈ C, G.Adj x z ↔ x = a ∧ z = c)
    (hQC : ∀ x ∈ Q, ∀ z ∈ C, G.Adj x z ↔ x = b ∧ z = c)
    (htQ : t ∉ Q) (htC : t ∉ C)
    (htantiQ : ∀ x ∈ Q, ¬ G.Adj t x) (htantiC : ∀ x ∈ C, ¬ G.Adj t x)
    (hyt : G.Adj y t) (hyQ : ∃ x ∈ Q, G.Adj y x)
    (hyC : ∃ x ∈ C, G.Adj y x)
    (hya : ¬ G.Adj y a) (hybc : ¬ (G.Adj y b ∧ G.Adj y c)) :
    ∀ x ∈ P, ¬ G.Adj t x := by
  classical
  have := Fintype.ofFinite V
  intro x hx htx
  have hconn := connectedSet_union_singleton
    (connectedSet_setOf_mem_of_isPathList hP) ⟨x, hx, htx⟩
  obtain ⟨L, hL, hsub⟩ := exists_isPathFrom_of_connected hconn
    (show t ∈ {x | x ∈ P} ∪ {t} from Or.inr rfl)
    (show a ∈ {x | x ∈ P} ∪ {t} from Or.inl (mem_of_getLast?_eq_some ha))
  have haP := mem_of_getLast?_eq_some ha
  have hbQ := mem_of_head?_eq_some hb
  have hcC := mem_of_head?_eq_some hc
  have hlink : VertexCanBeLinkedOntoTriangle G y a b c := by
    refine ⟨L, Q, C, ⟨hL.1, hQ, hC⟩, ?_,
      ⟨Or.inr hL.2.2, Or.inl hb, Or.inl hc⟩, ?_,
      ⟨⟨t, mem_of_head?_eq_some hL.2.1, hyt⟩, hyQ, hyC⟩⟩
    · refine ⟨?_, ?_, hdQC⟩
      · intro z hz
        rcases hsub z hz with hzP | rfl
        · exact hdPQ z hzP
        · exact htQ
      · intro z hz
        rcases hsub z hz with hzP | rfl
        · exact hdPC z hzP
        · exact htC
    · refine ⟨?_, ?_, hQC⟩
      · intro z hz w hw
        constructor
        · intro hzw
          rcases hsub z hz with hzP | rfl
          · exact (hPQ z hzP w hw).mp hzw
          · exact (htantiQ w hw hzw).elim
        · rintro ⟨hz, hwz⟩
          rw [hz, hwz]
          exact (hPQ a haP b hbQ).mpr ⟨rfl, rfl⟩
      · intro z hz w hw
        constructor
        · intro hzw
          rcases hsub z hz with hzP | rfl
          · exact (hPC z hzP w hw).mp hzw
          · exact (htantiC w hw hzw).elim
        · rintro ⟨hz, hwz⟩
          rw [hz, hwz]
          exact (hPC a haP c hcC).mpr ⟨rfl, rfl⟩
  rcases adj_two_of_linked_onto_triangle G hG y a b c hlink with h | h | h
  · exact hya h.1
  · exact hya h.1
  · exact hybc h

omit [Fintype V] [DecidableEq V] in
/-- Let `G` be Berge, and let `P` from `p₀` to `p₁` and `Q` from `q₀` to `q₁` be disjoint paths
whose only edge between them is `p₁q₀`. Let `y`, `t` and `z` lie off `P` and `Q`, where `y` is
adjacent to `t`, `t` is adjacent to `z`, and `y` is not adjacent to `z`. Suppose `y` has no
neighbour on `P` and only the neighbour `q₁` on `Q`, `t` has no neighbours on `P` or `Q`, and `z`
has only the neighbour `p₀` on `P` and none on `Q`. If the lengths of `P` and `Q` have even sum,
then we get a contradiction, since `y-t-z-P-Q-y` is an odd hole. -/
theorem short_case_hole_absurd
    (hG : IsBerge G) {P Q : List V} {p₀ p₁ q₀ q₁ y t z : V}
    (hP : IsPathFrom G P p₀ p₁) (hQ : IsPathFrom G Q q₀ q₁)
    (hdPQ : ∀ x ∈ P, x ∉ Q)
    (hPQ : ∀ x ∈ P, ∀ w ∈ Q, G.Adj x w ↔ x = p₁ ∧ w = q₀)
    (hyP : ∀ x ∈ P, ¬ G.Adj y x)
    (hyQ : ∀ x ∈ Q, G.Adj y x ↔ x = q₁)
    (htP : ∀ x ∈ P, ¬ G.Adj t x)
    (htQ : ∀ x ∈ Q, ¬ G.Adj t x)
    (hzP : ∀ x ∈ P, G.Adj z x ↔ x = p₀)
    (hzQ : ∀ x ∈ Q, ¬ G.Adj z x)
    (hyout : y ∉ P ∧ y ∉ Q) (htout : t ∉ P ∧ t ∉ Q)
    (hzout : z ∉ P ∧ z ∉ Q)
    (hyt : G.Adj y t) (htz : G.Adj t z) (hyz : ¬ G.Adj y z)
    (hpar : Even (pathLength P + pathLength Q)) : False := by
  have hp₀ := mem_of_head?_eq_some hP.head?_eq
  have hp₁ := mem_of_getLast?_eq_some hP.getLast?_eq
  have hzp : G.Adj z p₀ := (hzP p₀ hp₀).mpr rfl
  have hzpath : IsPathFrom G (z :: P) z p₁ :=
    isPathFrom_cons hP hzp hzout.1
      (fun x hx hne hadj => hne ((hzP x hx).mp hadj))
  have htpath : IsPathFrom G (t :: z :: P) t p₁ := by
    apply isPathFrom_cons hzpath htz
    · simpa only [List.mem_cons, not_or] using And.intro htz.ne htout.1
    · intro x hx hne
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hne rfl).elim
      · exact htP x hx
  have hyne : y ≠ z := by
    intro h
    exact hyP p₀ hp₀ (h.symm ▸ hzp)
  have hypath : IsPathFrom G (y :: t :: z :: P) y p₁ := by
    apply isPathFrom_cons htpath hyt
    · simp only [List.mem_cons, not_or]
      exact ⟨hyt.ne, hyne, hyout.1⟩
    · intro x hx hne
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hne rfl).elim
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hyz
      · exact hyP x hx
  have hole : IsHoleList G ((y :: t :: z :: P) ++ Q) := by
    apply glue_hole hypath hQ
    · intro x hx hxQ
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hyout.2 hxQ
      rcases List.mem_cons.mp hx with rfl | hx
      · exact htout.2 hxQ
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hzout.2 hxQ
      · exact hdPQ x hx hxQ
    · intro x hx w hw
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hyQ w hw]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact (hyout.1 (h.symm ▸ hp₁)).elim
          · exact h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact iff_of_false (htQ w hw) (by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact htout.1 (h.symm ▸ hp₁)
          · exact hyt.ne h.symm)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact iff_of_false (hzQ w hw) (by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hzout.1 (h.symm ▸ hp₁)
          · exact hyne h.symm)
      · rw [hPQ x hx w hw]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact (hyout.1 (h ▸ hx)).elim
    · have hplen := path_length_pos hP.isPathList
      have hqlen := path_length_pos hQ.isPathList
      simp only [List.length_cons]
      omega
  have hev := hG.even_of_isHoleList hole
  have hplen := path_length_pos hP.isPathList
  have hqlen := path_length_pos hQ.isPathList
  simp only [holeLength, List.length_append, List.length_cons, Nat.even_iff] at hev
  simp only [pathLength, Nat.even_iff] at hpar
  omega

end PaperLib.PerfectGraph
