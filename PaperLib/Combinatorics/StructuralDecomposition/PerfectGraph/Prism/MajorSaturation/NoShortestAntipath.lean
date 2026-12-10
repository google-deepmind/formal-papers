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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorSaturation.AntipathOnHole
import Mathlib.Tactic.TypeStar

/-!
# No shortest antipath through major vertices

Let `Y` be a set of major vertices of a prism in a Berge graph. This file shows that there is no
antipath between two triangle vertices, with interior in `Y` and both ends not `Y`-complete, that is
shortest among all such antipaths. It is used to show that an anticonnected set of major vertices
saturates a prism.

## Main results

* `false_of_shortest_major_antipath`: no such antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with a prism whose rungs have length more than one, and let `Y` be a set of
major vertices off the rungs. Let `Q` be an antipath from `α 0` to `α 1` with interior `q` in `Y`,
where neither end is `Y`-complete, and suppose `Q` is a shortest antipath with interior in `Y`
between two vertices of one triangle that are not `Y`-complete. Then we have a contradiction. -/
theorem false_of_shortest_major_antipath
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (Y : Set V)
    (alpha beta : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hRlength : ∀ i, 1 < pathLength (R i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    (halpha0 : ¬ VertexComplete G (alpha 0) Y)
    (hminimal : ∀ (u v : V) (S : List V),
      u ≠ v →
      ((u ∈ ({alpha 0, alpha 1, alpha 2} : Set V) ∧
          v ∈ ({alpha 0, alpha 1, alpha 2} : Set V)) ∨
        (u ∈ ({beta 0, beta 1, beta 2} : Set V) ∧
          v ∈ ({beta 0, beta 1, beta 2} : Set V))) →
      ¬ VertexComplete G u Y →
      ¬ VertexComplete G v Y →
      IsAntipathFrom G S u v →
      (∀ x ∈ interior S, x ∈ Y) →
      pathLength Q ≤ pathLength S) :
    False :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  false_of_shortest_major_antipath_of_hole G hG Y alpha beta R q Q
    hprism hRoutside hRlength hYmajor hQ hQantipath hqY halpha0 hminimal

end PaperLib.PerfectGraph
