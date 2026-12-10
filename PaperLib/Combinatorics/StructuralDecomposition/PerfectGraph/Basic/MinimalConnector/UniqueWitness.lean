/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A deletable witness is the only one

Let `F` be a smallest connected set meeting each of three sets `N₀`, `N₁`, `N₂`, with chosen
distinct vertices `vᵢ ∈ F ∩ Nᵢ`. This file shows that if `F` stays connected after deleting `vᵢ`,
then `vᵢ` is the only vertex of `F` in `Nᵢ`. Otherwise the smaller set would still meet all three
sets.

## Main results

* `eq_witness_of_connected_delete`: `vᵢ` is the only vertex in `Nᵢ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `F` be a smallest connected set meeting `N₀`, `N₁` and `N₂`, with distinct vertices `vⱼ ∈ F
∩ Nⱼ`. If `F \ {vᵢ}` is connected, then every vertex of `F` in `Nᵢ` equals `vᵢ`. -/
theorem eq_witness_of_connected_delete
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ j : Fin 3, ∃ x ∈ S, x ∈ N j) → F.ncard ≤ S.ncard)
    (i : Fin 3) (hconnected : ConnectedSet G (F \ {v i})) :
    ∀ w ∈ F, w ∈ N i → w = v i := by
  have := Fintype.ofFinite V
  classical
  intro w hwF hwN
  by_contra hwi
  have hmeet : ∀ j : Fin 3, ∃ x ∈ F \ {v i}, x ∈ N j := by
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨w, ⟨hwF, by simpa using hwi⟩, hwN⟩
    · exact ⟨v j, ⟨(hv j).1, by simpa using hpair j i hji⟩, (hv j).2⟩
  have hcard : F.ncard ≤ (F \ {v i}).ncard :=
    hmin (F \ {v i}) Set.sdiff_subset hconnected hmeet
  have heq : F \ {v i} = F :=
    Set.eq_of_subset_of_ncard_le Set.sdiff_subset hcard
  have hmem : v i ∈ F \ {v i} := by
    rw [heq]
    exact (hv i).1
  exact hmem.2 (by simp)

end PaperLib.PerfectGraph
