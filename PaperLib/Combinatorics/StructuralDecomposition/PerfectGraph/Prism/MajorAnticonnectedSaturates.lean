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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.MinimalAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.NoShortestAntipath
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Anticonnected sets of major vertices of a prism

This file shows that if every vertex of an anticonnected set `Y` is major for a prism with long
paths, then at least two vertices of each triangle are `Y`-complete. It is used to transfer
dominance between related prisms.

## Main results

* `saturatesPrism_of_major_anticonnected`: two vertices of each triangle are complete to an
  anticonnected set of major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge, let `Y` be anticonnected, and let three paths of length more than one in `G \
Y` form a prism with triangles `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}`. If every vertex of `Y` has at
least two neighbours in each triangle, then at least two vertices of each triangle are `Y`-complete.
-/
theorem saturatesPrism_of_major_anticonnected [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (Y :
    Set V)
    (hY : AnticonnectedSet G Y)
    (a b : Fin 3 → V) (P₁ P₂ P₃ : List V)
    (hprism : FormPrism G a b P₁ P₂ P₃)
    (hP₁ : ∀ v ∈ P₁, v ∉ Y) (hP₂ : ∀ v ∈ P₂, v ∉ Y) (hP₃ : ∀ v ∈ P₃, v ∉ Y)
    (hlen₁ : 1 < pathLength P₁) (hlen₂ : 1 < pathLength P₂) (hlen₃ : 1 < pathLength P₃)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y) :
    SaturatesPrism a b {v : V | VertexComplete G v Y} := by
  have := Fintype.ofFinite V
  classical
  by_contra hunsaturated
  let P : Fin 3 → List V := ![P₁, P₂, P₃]
  have hprismP : FormPrism G a b (P 0) (P 1) (P 2) := by
    simpa [P] using hprism
  have hPoutside : ∀ i v, v ∈ P i → v ∉ Y := by
    intro i v hv
    fin_cases i
    · exact hP₁ v (by simpa [P] using hv)
    · exact hP₂ v (by simpa [P] using hv)
    · exact hP₃ v (by simpa [P] using hv)
  have hPlength : ∀ i, 1 < pathLength (P i) := by
    intro i
    fin_cases i
    · simpa [P] using hlen₁
    · simpa [P] using hlen₂
    · simpa [P] using hlen₃
  rcases exists_minimal_antipath_of_unsaturated_major
      G Y a b P hY hprismP hPoutside hPlength hYmajor hunsaturated with
    ⟨σ, swapped, α, β, R, q, Q, hforward, hreverse, hprismR, hRoutside,
      hRlength, hYmajorR, hQshape, hQantipath, hqY, hα0, hα1, hminimal⟩
  exact false_of_shortest_major_antipath
    G hG Y α β R q Q hprismR hRoutside hRlength hYmajorR hQshape hQantipath
      hqY hα0 hminimal

end PaperLib.PerfectGraph
