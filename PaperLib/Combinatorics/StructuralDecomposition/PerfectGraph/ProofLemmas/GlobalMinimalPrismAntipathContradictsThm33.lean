/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.GlobalMinimalPrismAntipathThirdTriangleVertexComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.GlobalMinimalPrismAntipathOppositeTriangleCompleteAndEven
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.GlobalMinimalPrismAntipathThm33Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S03.Thm_3_3

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Prisms.SPGT

theorem GlobalMinimalPrismAntipathContradictsThm33
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : Berge G) (Y : Set V)
    (alpha beta : Fin 3 → V) (R : Fin 3 → List V) (q Q : List V)
    (hprism : FormPrism G alpha beta (R 0) (R 1) (R 2))
    (hRoutside : ∀ i v, v ∈ R i → v ∉ Y)
    (hRlength : ∀ i, 1 < pathLength (R i))
    (hYmajor : ∀ y ∈ Y, MajorForPrism G alpha beta y)
    (hQ : Q = alpha 0 :: (q ++ [alpha 1]))
    (hQantipath : IsAntipathFrom G Q (alpha 0) (alpha 1))
    (hqY : ∀ x ∈ q, x ∈ Y)
    (halpha0 : ¬ VertexComplete G (alpha 0) Y)
    (halpha1 : ¬ VertexComplete G (alpha 1) Y)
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
  globalMinimalPrismAntipathContradictionCore G hG Y alpha beta R q Q
    hprism hRoutside hRlength hYmajor hQ hQantipath hqY halpha0 halpha1 hminimal

end PaperLib.PerfectGraph.ProofLemmas
