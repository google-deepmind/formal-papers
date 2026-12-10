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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.FirstMissInterior
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.ShorterAntipath
import Mathlib.Tactic.TypeStar

/-!
# The third triangle vertex and a shortest antipath

This file studies a shortest antipath through major vertices of a prism, from `α 0` to `α 1`. It
shows that the third vertex `α 2` of the triangle is complete to the interior of the antipath.
Otherwise the first interior vertex it misses gives a shorter antipath of the same kind.

## Main results

* `vertexComplete_third_of_shortest_antipath`: `α 2` is complete to the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `Y` be a set of major vertices of a prism off its rungs. Let `Q` be an antipath from `α 0`
to `α 1` with interior `q` in `Y`, where neither end is `Y`-complete, and suppose `Q` is a shortest
antipath with interior in `Y` between two vertices of one triangle that are not `Y`-complete. Then
`α 2` is complete to `q`. -/
theorem vertexComplete_third_of_shortest_antipath
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (Y : Set V)
    (α β : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hprism : FormPrism G α β (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G α β y)
    (hQshape : Q = α 0 :: (q ++ [α 1]))
    (hQantipath : IsAntipathFrom G Q (α 0) (α 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    (hα0 : ¬ VertexComplete G (α 0) Y)
    (hminimal : ∀ (u v : V) (S : List V),
      u ≠ v →
      ((u ∈ ({α 0, α 1, α 2} : Set V) ∧ v ∈ ({α 0, α 1, α 2} : Set V)) ∨
        (u ∈ ({β 0, β 1, β 2} : Set V) ∧ v ∈ ({β 0, β 1, β 2} : Set V))) →
      ¬ VertexComplete G u Y →
      ¬ VertexComplete G v Y →
      IsAntipathFrom G S u v →
      (∀ x ∈ interior S, x ∈ Y) →
      pathLength Q ≤ pathLength S) :
    VertexComplete G (α 2) {x : V | x ∈ q} := by
  have := Fintype.ofFinite V
  classical
  intro x hxq
  by_contra hxmiss
  obtain ⟨j, hj, hjpos, hjplus, hjmiss, hfirst⟩ :=
    exists_first_miss_interior G Y α β q Q x
      hYmajor hQshape hQantipath hqY hxq hxmiss
  obtain ⟨haTri, -, -, -, -, hR2path, -⟩ := hprism
  have ha0a2 : G.Adj (α 0) (α 2) := haTri 0 2 (by decide)
  have ha2memR2 : α 2 ∈ R 2 := List.mem_of_mem_head? hR2path.2.1
  have ha2notY : α 2 ∉ Y := hRoutside 2 (α 2) ha2memR2
  obtain ⟨hS, hSint, ha2notcomplete, hSshort⟩ :=
    shorter_antipath_of_first_miss G Y (α 0) (α 1) (α 2) q Q j
      hQshape hQantipath ha0a2 ha2notY hqY hj hjplus hjmiss hfirst
  have hmin := hminimal (α 0) (α 2) (α 0 :: (q.take (j + 1) ++ [α 2])) ha0a2.ne
    (Or.inl ⟨Set.mem_insert (α 0) _,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton (α 2)))⟩)
    hα0 ha2notcomplete hS hSint
  exact (not_lt_of_ge hmin) hSshort

end PaperLib.PerfectGraph
