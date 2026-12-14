/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# An end vertex misses the interior

When the result on paths between two complete sets is applied, its second outcome also gives that
one of the two rim vertices misses the interior of `T`. The last vertex of the middle path is
`Y`-complete, while the interior of `T` has no `Y`-complete vertex.

## Main results

* `vertexAnticomplete_interior_of_path_extension`: the end misses the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The last vertex of a path `a :: (L ++ [b])` is anticomplete to `L.dropLast`. -/
private theorem last_anticomplete_dropLast {a b : V} {L : List V}
    (hp : IsPathList G (a :: (L ++ [b]))) :
    VertexAnticomplete G b {v : V | v ∈ L.dropLast} := by
  intro v hv hadj
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have hiL : i + 1 < L.length := by
    simp only [List.length_dropLast] at hi
    omega
  have hlen : (a :: (L ++ [b])).length = L.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have heq : (a :: (L ++ [b]))[i + 1]'(by omega) = v := by
    rw [List.getElem_cons_succ, List.getElem_append_left (by omega)]
    rw [List.getElem_dropLast] at hiv
    exact hiv
  have hlast : (a :: (L ++ [b]))[L.length + 1]'(by omega) = b := by
    rw [List.getElem_cons_succ, List.getElem_concat_length rfl]
  have h := (hp.adj_iff (i := L.length + 1) (j := i + 1)
    (by omega) (by omega)).mp (by rwa [hlast, heq])
  omega

/-- Let `P` be a list with at least two vertices whose last vertex `pₙ` is `Y`-complete. Suppose the
interior of `T` lies in the tail of `P` and has no `Y`-complete vertex. If `a-P.tail-b` is a path,
then `b` has no neighbour in the interior of `T`. -/
theorem vertexAnticomplete_interior_of_path_extension {a b pn : V} {P T : List V} {Y : Set V}
    (hlong : 2 ≤ P.length) (hlast : P.getLast? = some pn)
    (hpn : VertexComplete G pn Y)
    (hcontains : ∀ v ∈ interior T, v ∈ P.tail)
    (hnc : ∀ v ∈ interior T, ¬ VertexComplete G v Y)
    (hp : IsPathList G (a :: (P.tail ++ [b]))) :
    VertexAnticomplete G b {v : V | v ∈ interior T} := by
  intro v hv
  apply last_anticomplete_dropLast hp v
  apply List.mem_dropLast_of_mem_of_ne_getLast? (hcontains v hv)
  rw [List.getLast?_tail, ite_eq_right (by omega), hlast]
  intro heq
  exact hnc v hv (Option.some_injective _ heq ▸ hpn)

end PaperLib.PerfectGraph
