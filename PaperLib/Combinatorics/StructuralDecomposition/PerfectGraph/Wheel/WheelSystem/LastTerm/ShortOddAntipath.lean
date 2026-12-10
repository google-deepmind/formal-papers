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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# An odd antipath from a short path

Let `z-a-b-c` be a path whose ends are `X`-complete and whose internal vertices are not. The result
on odd paths with complete ends gives an odd antipath between `a` and `b` with interior in `X`. The
step on return paths uses this twice.

## Main results

* `exists_odd_antipath_of_four_vertex_path`: the antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₅` and `X` anticonnected. Let `z-a-b-c` be a path off `X` with `z` and `c`
`X`-complete and `a` and `b` not. Then there is an odd antipath of length at least three between `a`
and `b` with interior in `X`. Its length is at least three because `a` and `b` are adjacent. -/
theorem exists_odd_antipath_of_four_vertex_path [Finite V] {G : SimpleGraph V} (hG : InF5 G) {X :
    Set V}
    (hX : AnticonnectedSet G X) {z a b c : V}
    (hza : G.Adj z a) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : ¬ G.Adj a c) (hzb : ¬ G.Adj z b) (hzc : ¬ G.Adj z c)
    (hzbne : z ≠ b) (hzcne : z ≠ c) (hacne : a ≠ c)
    (hzX : VertexComplete G z X) (hcX : VertexComplete G c X)
    (haX : ¬ VertexComplete G a X) (hbX : ¬ VertexComplete G b X)
    (hzmem : z ∉ X) (hamem : a ∉ X) (hbmem : b ∉ X) (hcmem : c ∉ X) :
    ∃ Q : List V, IsAntipathFrom G Q a b ∧ Odd (pathLength Q) ∧ 3 ≤ pathLength Q ∧
      ∀ u ∈ interior Q, u ∈ X := by
  have := Fintype.ofFinite V
  classical
  have hzane : z ≠ a := hza.ne
  have habne : a ≠ b := hab.ne
  have hbcne : b ≠ c := hbc.ne
  have hP1 : IsPathFrom G [c] c c := ⟨isPathList_singleton G c, rfl, rfl⟩
  have hP2 : IsPathFrom G [b, c] b c := by
    refine isPathFrom_cons hP1 hbc (by simp [hbcne]) ?_
    intro w hw hwc
    simp only [List.mem_singleton] at hw
    exact absurd hw hwc
  have hP3 : IsPathFrom G [a, b, c] a c := by
    refine isPathFrom_cons hP2 hab (by simp [habne, hacne]) ?_
    intro w hw hwb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hwb
    · exact hac
  have hP4 : IsPathFrom G [z, a, b, c] z c := by
    refine isPathFrom_cons hP3 hza (by simp [hzane, hzbne, hzcne]) ?_
    intro w hw hwa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl hwa
    · exact hzb
    · exact hzc
  have hodd : Odd (pathLength ([z, a, b, c] : List V)) := ⟨1, rfl⟩
  have hXP : X ⊆ {v : V | v ∈ ([z, a, b, c] : List V)}ᶜ := by
    intro u hu hmem
    simp only [Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hzmem hu
    · exact hamem hu
    · exact hbmem hu
    · exact hcmem hu
  rcases complete_edge_or_short_of_odd_path G hG [z, a, b, c] z c hP4 hodd X
      hXP hX
      hzX hcX with ⟨u, hu, v, hv, hedge⟩ | ⟨h3, cc, dd, hcd, Q, hQ, hQodd, hQint⟩
  · exfalso
    have hcomp : ∀ w ∈ ([z, a, b, c] : List V), VertexComplete G w X → w = z ∨ w = c := by
      intro w hw hwc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hwc haX
      · exact absurd hwc hbX
      · exact Or.inr rfl
    rcases hcomp u hu hedge.2.1 with he | he <;> rcases hcomp v hv hedge.2.2 with he' | he'
    · exact G.irrefl (he ▸ he' ▸ hedge.1)
    · exact hzc (he ▸ he' ▸ hedge.1)
    · exact hzc (he ▸ he' ▸ hedge.1).symm
    · exact G.irrefl (he ▸ he' ▸ hedge.1)
  · have hint : interior ([z, a, b, c] : List V) = [a, b] := rfl
    rw [hint] at hcd
    have hca : cc = a := by injection hcd with h1 h2; exact h1.symm
    have hdb : dd = b := by
      injection hcd with h1 h2; injection h2 with h3 h4; exact h3.symm
    rw [hca, hdb] at hQ
    refine ⟨Q, hQ, hQodd, ?_, hQint⟩
    have hQpos : 0 < Q.length := path_length_pos hQ.1
    by_contra hcon
    have hQ2 : Q.length = 2 := by
      obtain ⟨dd', hdd'⟩ := hQodd
      have := pathLength.eq_1 Q
      omega
    have hd0 : Q[0]'(by omega) = a := getElem_zero_of_head? hQ.2.1 (by omega)
    have hd1 : Q[1]'(by omega) = b := by
      have hh := getElem_last_of_getLast? hQ.2.2 (show 0 < Q.length by omega)
      rw [getElem_congr_idx Q (show 1 < Q.length by omega)
        (show Q.length - 1 < Q.length by omega) (by omega)]
      exact hh
    have hadjc := path_adj_succ hQ.1 (i := 0) (by omega)
    rw [hd0, getElem_congr_idx Q (show 0 + 1 < Q.length by omega)
      (show 1 < Q.length by omega) rfl, hd1] at hadjc
    exact (SimpleGraph.compl_adj .. |>.mp hadjc).2 hab

end PaperLib.PerfectGraph
