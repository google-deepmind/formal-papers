/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.LineGraphOrDecomposition
import Mathlib.Tactic.TypeStar

/-!
# Appearances with no larger enlargement

Let `J` be 3-connected with no `J`-enlargement that has a nondegenerate appearance in a Berge graph
`G`. Then an appearance of `J` in `G` is all of `G`, or `G` admits a proper 2-join, or `G` admits a
balanced skew partition. A degenerate appearance is allowed only for `K₃,₃` under an extra condition
on the complement.

## Main results

* `eq_lineGraph_or_proper2Join_or_balancedSkewPartition_of_no_enlargement`: the three outcomes for
  an appearance with no larger enlargement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `J` be 3-connected, such that no `J`-enlargement has a nondegenerate
appearance in `G`. Let `L(H₀)` be an appearance of `J` in `G`, and if it is degenerate assume that
`H₀` and `J` are `K₃,₃` and no `J`-enlargement appears in the complement of `G`. Then `G` is
isomorphic to `L(H₀)`, or `H₀` is not `K₃,₃` and `G` admits a proper 2-join, or `G` admits a
balanced skew partition. This is statement 5.4 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem eq_lineGraph_or_proper2Join_or_balancedSkewPartition_of_no_enlargement [Finite V] (G :
    SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (hnoenl : ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')),
      IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (happ : IsAppearance G J H₀ K₀)
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J J' ∧ Appears Gᶜ J') :
    Nonempty (G ≃g H₀.lineGraph) ∨
    (¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ AdmitsProper2Join G) ∨
    AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  exact lineGraph_or_proper2Join_or_balancedSkewPartition (U := Fin m) G hG J hJ hnoenl n H₀
      K₀
    happ hdeg

end PaperLib.PerfectGraph
