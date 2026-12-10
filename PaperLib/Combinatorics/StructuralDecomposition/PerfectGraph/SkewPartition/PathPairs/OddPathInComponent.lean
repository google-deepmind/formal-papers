/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.MixedParity
import Mathlib.Tactic.TypeStar

/-!
# Moving an odd path into another component

Let `(A, B)` be a skew partition that is not loose. If two vertices of `B` are joined by an odd path
with interior in `A`, then they are joined by an odd path with interior in any chosen component of
`A`. Both vertices have neighbours in that component, and the parity is fixed by the theorem on
paths of both parities.

## Main results

* `exists_odd_path_in_component`: the odd path in the component

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge and `(A, B)` a skew partition that is not loose. If `u, v ∈ B` are joined by an
odd path with interior in `A`, then for every component `A'` of `A`, they are joined by an odd path
with interior in `A'`. -/
theorem exists_odd_path_in_component [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    {Q : List V} (hQ : IsPathFrom G Q u v)
    (hQint : ∀ x ∈ interior Q, x ∈ A) (hQodd : Odd (pathLength Q))
    {A' : Set V} (hA' : IsComponent G A A') :
    ∃ R : List V, IsPathFrom G R u v ∧ (∀ x ∈ interior R, x ∈ A') ∧
      Odd (pathLength R) := by
  classical
  have := Fintype.ofFinite V
  have hnb : ∀ b ∈ B, ∀ C : Set V, IsComponent G A C → ∃ x ∈ C, G.Adj b x := by
    intro b hb C hC
    by_contra hcon
    push Not at hcon
    exact hnl ⟨hAB, Or.inl ⟨b, hb, C, hC, fun x hx => hcon x hx⟩⟩
  obtain ⟨R, hR, hRint⟩ := exists_path_interior_subset
    hA'.2.1 (hnb u hu A' hA') (hnb v hv A' hA')
  refine ⟨R, hR, hRint, ?_⟩
  by_contra hodd
  exact hnl (isLoose_and_balanced_of_mixed_parity G hG A B hAB
    (Or.inl ⟨u, v, Q, R, hu, hv, hQ, hQint, hQodd, hR,
      fun x hx => hA'.1 (hRint x hx), Nat.not_odd_iff_even.mp hodd⟩)).1

end PaperLib.PerfectGraph
