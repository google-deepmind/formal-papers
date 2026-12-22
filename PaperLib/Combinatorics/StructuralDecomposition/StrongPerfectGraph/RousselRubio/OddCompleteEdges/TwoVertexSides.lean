/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# The set `X` has at least two vertices

If `X` had one vertex `x`, then `z-x-p₁-⋯-pₙ` would be an odd path of length at least five between
`Y`-complete vertices with no `Y`-complete internal vertex. The theorem on odd paths with complete
ends rules this out.

## Main results

* `not_subsingleton_X`: `X` has two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Then `X` has at least two vertices. -/
theorem not_subsingleton_X [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁)) :
    ¬ c.X.Subsingleton := by
  classical
  have hp₁ := List.mem_of_mem_head? c.core.isPathFrom.head?_eq
  have hpₙ := List.mem_of_mem_getLast? c.core.isPathFrom.getLast?_eq
  have hends : c.core.p₁ ≠ c.core.pₙ :=
    isPathFrom_ends_ne c.core.isPathFrom (Nat.le_of_lt c.core.one_lt_pathLength)
  have hpₙY : VertexComplete G c.core.pₙ c.Y := (c.core.vertexComplete_Y_iff _ hpₙ).mpr rfl
  have hXne : c.X.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hcX : VertexComplete G c.core.pₙ c.X := by simp [he, VertexComplete]
    exact hends ((hfirst _ hpₙ).mp hcX).symm
  have hYne : c.Y.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hcY : VertexComplete G c.core.p₁ c.Y := by simp [he, VertexComplete]
    exact hends ((c.core.vertexComplete_Y_iff _ hp₁).mp hcY)
  intro hsmall
  obtain ⟨x, hxX⟩ := hXne
  have hXeq : c.X = {x} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hxX, fun v hv => hsmall hv hxX⟩
  have hxY : x ∉ c.Y := by
    intro hx
    have hpₙX : VertexComplete G c.core.pₙ c.X := by
      intro v hv
      have hvx := hsmall hv hxX
      simpa [hvx] using hpₙY x hx
    exact hends ((hfirst _ hpₙ).mp hpₙX).symm
  have hd : Disjoint c.X c.Y := by
    rw [hXeq, Set.disjoint_singleton_left]
    exact hxY
  have hxnot : ¬ VertexComplete G x c.Y := by
    intro hxcomp
    have hanti : Gᶜ.IsAntiCompleteBetween c.X c.Y := by
      intro v hv w hw hadj
      have hvx := hsmall hv hxX
      have hn := ((SimpleGraph.compl_adj G v w).mp hadj).2
      apply hn
      simpa [hvx] using hxcomp w hw
    exact (not_connectedSet_union_and_components_of_anticomplete
      Gᶜ c.X c.Y hd ⟨x, hxX⟩ hYne hanti).1 c.anticonnectedSet_union
  have hxp : x ∉ c.core.p := fun h => c.core.notMem_X x h hxX
  have hxp₁ : G.Adj x c.core.p₁ := (c.core.vertexComplete_p₁ x hxX).symm
  have hother : ∀ w ∈ c.core.p, w ≠ c.core.p₁ → ¬ G.Adj x w := by
    intro w hw hne hadj
    apply hne
    apply (hfirst w hw).mp
    intro v hv
    have hvx := hsmall hv hxX
    simpa [hvx] using hadj.symm
  have hxpPath := isPathFrom_cons c.core.isPathFrom hxp₁ hxp hother
  have hzx : G.Adj z x := c.vertexComplete_z x (Or.inl hxX)
  have hzp : z ∉ x :: c.core.p := by
    simp only [List.mem_cons, not_or]
    exact ⟨hzx.ne, c.core.z_notMem⟩
  have hzother : ∀ w ∈ x :: c.core.p, w ≠ x → ¬ G.Adj z w := by
    intro w hw hne
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · exact c.core.vertexAnticomplete_z w hw
  have hpath := isPathFrom_cons hxpPath hzx hzp hzother
  have hlen : pathLength (z :: x :: c.core.p) = pathLength c.core.p + 2 := by
    have hpos := path_length_pos c.core.isPathFrom.isPathList
    simp only [pathLength, List.length_cons]
    omega
  have hodd : Odd (pathLength (z :: x :: c.core.p)) := by
    rw [hlen]
    exact c.core.odd_pathLength.add_even (by decide)
  have hout : c.Y ⊆ {w | w ∈ z :: x :: c.core.p}ᶜ := by
    intro w hw hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact c.z_notMem_union (Or.inr hw)
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hxY hw
    · exact c.core.notMem_Y w hmem hw
  have hcomplete : ∀ w ∈ z :: x :: c.core.p,
      VertexComplete G w c.Y → w = z ∨ w = c.core.pₙ := by
    intro w hw hc
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl rfl
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hxnot hc).elim
    · exact Or.inr ((c.core.vertexComplete_Y_iff w hw).mp hc)
  rcases complete_edge_or_short_of_odd_path G hG.1.1
      (z :: x :: c.core.p) z c.core.pₙ hpath hodd c.Y hout c.anticonnectedSet_Y
      (fun w hw => c.vertexComplete_z w (Or.inr hw)) hpₙY with he | he
  · obtain ⟨u, hu, v, hv, hadj, huc, hvc⟩ := he
    rcases hcomplete u hu huc with rfl | rfl <;>
      rcases hcomplete v hv hvc with rfl | rfl
    · exact G.irrefl hadj
    · exact c.core.vertexAnticomplete_z _ hpₙ hadj
    · exact c.core.vertexAnticomplete_z _ hpₙ hadj.symm
    · exact G.irrefl hadj
  · have hlong := c.core.one_lt_pathLength
    omega

end PaperLib.PerfectGraph
