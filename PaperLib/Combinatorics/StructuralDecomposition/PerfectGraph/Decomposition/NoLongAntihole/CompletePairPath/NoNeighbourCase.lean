/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.NoLongAntihole.NoCompleteNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The case with no neighbour on the path

Let `G` be in `F₁₁`, and let `X` and `Y` be disjoint and complete to each other, with `X`
anticonnected and `Y` nonempty. Let `Q` be a path from `z` to `p₁` with second vertex `q`,
avoiding `X`, whose ends are `X`-complete and whose internal vertices are not. Suppose `z` and `q`
are `Y`-complete, while `p₁` is adjacent to neither of them. This file shows that this cannot
happen. A vertex of `Y` is
`X`-complete and adjacent to the first two vertices of `Q`, and the path has at least four vertices.
This is excluded by the result that in `F₁₁` no such vertex exists for a path whose only
`X`-complete vertices are its ends.

## Main results

* `false_of_yComplete_first_edge`: the configuration cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₁₁`, let `X` and `Y` be disjoint and complete to each other, with `X`
anticonnected and `Y` nonempty. Let `Q` be a path from `z` to `p₁` with second vertex `q`,
avoiding `X`, such that `z` and `p₁` are `X`-complete and no internal vertex is. Suppose `z` and
`p₁` lie outside `Y`, `z` and `q` are `Y`-complete, and `p₁` is adjacent to neither `z` nor `q`.
Then we get a contradiction. -/
theorem false_of_yComplete_first_edge
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF11 G)
    (X Y : Set V)
    (hX : AnticonnectedSet G X)
    (hYne : Y.Nonempty) (hXY : Disjoint X Y)
    (hcomp : G.IsCompleteBetween X Y)
    (Q : List V) (z p₁ q : V)
    (hQ : IsPathFrom G Q z p₁)
    (hsnd : Q.tail.head? = some q)
    (hQX : ∀ w ∈ Q, w ∉ X)
    (hzXcomp : VertexComplete G z X)
    (hp₁Xcomp : VertexComplete G p₁ X)
    (hint : ∀ w ∈ interior Q, ¬ VertexComplete G w X)
    (hzY : z ∉ Y) (hp₁Y : p₁ ∉ Y)
    (hzYcomp : VertexComplete G z Y)
    (hqYcomp : VertexComplete G q Y)
    (hzp₁ : ¬ G.Adj z p₁) (hqp₁ : ¬ G.Adj q p₁) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hqtail : q ∈ Q.tail := List.mem_of_mem_head? hsnd
  have htailpos : 0 < Q.tail.length := List.length_pos_of_mem hqtail
  have hQlen2 : 2 ≤ Q.length := by
    simp only [List.length_tail] at htailpos
    omega
  have hQpos : 0 < Q.length := by omega
  have hQ0 : Q[0]'hQpos = z :=
    getElem_zero_of_head? hQ.2.1 hQpos
  have hQ1 : Q[1]'(by omega) = q := by
    have h := hsnd
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)] at h
    have h' : Q.tail[0]'(by rw [List.length_tail]; omega) = q := Option.some_inj.mp h
    rw [← h']
    simp [List.getElem_tail]
  have hQlast : Q[Q.length - 1]'(by omega) = p₁ :=
    getElem_last_of_getLast? hQ.2.2 hQpos
  have hQlen4 : 4 ≤ Q.length := by
    by_contra hlen
    have hcases : Q.length = 2 ∨ Q.length = 3 := by omega
    rcases hcases with hlen2 | hlen3
    · have hqeq : q = p₁ := by
        rw [← hQ1, ← hQlast]
        congr 1
        omega
      have hzq : G.Adj z q := by
        rw [← hQ0, ← hQ1]
        exact (path_adj_iff hQ.1 (by omega)
            (by omega)).mpr
          (Or.inl rfl)
      exact hzp₁ (hqeq ▸ hzq)
    · have hlast2 : Q[2]'(by omega) = p₁ := by
        rw [← hQlast]
        congr 1
        omega
      have hqend : G.Adj q p₁ := by
        rw [← hQ1, ← hlast2]
        exact (path_adj_iff hQ.1 (by omega)
            (by omega)).mpr
          (Or.inl rfl)
      exact hqp₁ hqend
  obtain ⟨y, hyY⟩ := hYne
  have hyX : y ∉ X := by
    intro hyX
    exact Set.disjoint_left.mp hXY hyX hyY
  have hyXcomp : VertexComplete G y X := by
    intro x hx
    exact (hcomp hx hyY).symm
  have hyQ : y ∉ Q := by
    intro hyQ
    by_cases hyz : y = z
    · exact hzY (hyz ▸ hyY)
    by_cases hyp₁ : y = p₁
    · exact hp₁Y (hyp₁ ▸ hyY)
    exact hint y
      ((mem_interior_iff_of_pathFrom hQ).mpr
        ⟨hyQ, hyz, hyp₁⟩) hyXcomp
  exact (not_exists_complete_adj_first_edge
    G hG X hX Q z q p₁ hQ.1 hQX hQlen4 hQ.2.1 hsnd hQ.2.2
    hzXcomp hp₁Xcomp hint)
    ⟨y, hyX, hyQ, hyXcomp, (hzYcomp y hyY).symm, (hqYcomp y hyY).symm⟩

end PaperLib.PerfectGraph
