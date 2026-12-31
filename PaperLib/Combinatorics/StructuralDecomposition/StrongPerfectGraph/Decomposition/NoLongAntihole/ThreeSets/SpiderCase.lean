/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.UniqueEndsParity
import Mathlib.Tactic.TypeStar

/-!
# Three complete sets and a spider

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be anticonnected sets that are pairwise complete. Suppose
a set `F` is a spider for the sets of `Xᵢ`-complete vertices: three legs `Pᵢ` run from the unique
`Xᵢ`-complete vertex `vᵢ` of `F` to a common centre `u`, with no edges between different legs away
from `u`. This file shows that this cannot happen. For `i ≠ j`, the union of two legs is a path from
`vᵢ` to `vⱼ` whose only `Xᵢ`-complete and `Xⱼ`-complete vertices are its ends, so it has odd length.
So the lengths of any two legs have odd sum, which is impossible for three legs.

## Main results

* `false_of_spider`: a spider cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₁₁`, and let `X 0, X 1, X 2` be anticonnected and pairwise complete. Then no set
`F` is a spider for the sets of `X i`-complete vertices. -/
theorem false_of_spider [Finite V] (hG : InF11 G) {X : Fin 3 → Set V}
    (hXa : ∀ i, AnticonnectedSet G (X i)) (hXc : ∀ i j, i ≠ j → G.IsCompleteBetween (X i) (X j))
    {F : Set V} {v : Fin 3 → V} {u : V} {P : Fin 3 → List V}
    (hF : IsSpider G F (fun i => {w | VertexComplete G w (X i)}) v u P) : False := by
  obtain ⟨hv, hvF, huv, hP, hPF, hanti⟩ := hF
  have hodd : ∀ i j, i ≠ j → Odd (pathLength (P i) + pathLength (P j)) := by
    intro i j hij
    -- the union of two legs is a path
    have hPj := (hP j).reverse
    have hQ := (hP i).append_tail hPj
      (fun x hx hx' => by_contra fun hxu =>
        (hanti i j hij x hx x (List.mem_reverse.mp hx') hxu hxu).1 rfl)
      fun x hx hxu y hy hyu => (hanti i j hij x hx y (List.mem_reverse.mp hy) hxu hyu).2
    have hQF : ∀ w ∈ P i ++ (P j).reverse.tail, w ∈ F := fun w hw =>
      (List.mem_append.mp hw).elim (hPF i w) fun hw =>
        hPF j w (List.mem_reverse.mp (List.mem_of_mem_tail hw))
    have hne := (hanti i j hij _ (hP i).ends_mem.1 _ (hP j).ends_mem.1 (huv i).symm (huv j).symm).1
    have := odd_pathLength_of_unique_ends hG (hXa i) (hXa j) (hXc i j hij) hQ hne
      (fun w hw => ⟨hvF i w (hQF w hw), fun h => h ▸ hv i⟩)
      fun w hw => ⟨hvF j w (hQF w hw), fun h => h ▸ hv j⟩
    have hi := (hP i).isPathList.length_pos
    rwa [pathLength.eq_1, List.length_append, List.length_tail, List.length_reverse,
      show (P i).length + ((P j).length - 1) - 1 = pathLength (P i) + pathLength (P j) by
        simp only [pathLength.eq_1]; omega] at this
  have h₀₁ := hodd 0 1 (by decide)
  have h₀₂ := hodd 0 2 (by decide)
  have h₁₂ := hodd 1 2 (by decide)
  rw [Nat.odd_iff] at h₀₁ h₀₂ h₁₂
  omega

end PaperLib.PerfectGraph
