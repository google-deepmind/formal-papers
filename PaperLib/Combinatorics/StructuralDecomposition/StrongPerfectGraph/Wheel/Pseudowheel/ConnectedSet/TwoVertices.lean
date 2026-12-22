/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.CoveringSubpath
import Mathlib.Tactic.TypeStar

/-!
# A bad set has at least two vertices

The single vertex step is the case of one vertex. So a connected set without a covering subpath
cannot have only one vertex. It cannot be empty either, since the empty set has no attachments.

## Main results

* `two_le_ncard_of_not_hasCoveringSubpath`: at least two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. If a connected set `F` off `X ∪ Y` and `P`, with no `Y`-complete vertex, has no covering
subpath, then `F` has at least two vertices. -/
theorem two_le_ncard_of_not_hasCoveringSubpath [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : IsAttachingSet G X Y P F) (hne : ¬ HasCoveringSubpath G X Y P p₁ pₙ F) :
    2 ≤ F.ncard := by
  by_contra hlt
  have hp₁P : p₁ ∈ P := List.mem_of_mem_head? hhead
  obtain ⟨s, t, hst⟩ := List.append_of_mem hp₁P
  have hinfix : [p₁] <:+: P := ⟨s, t, by rw [hst]; simp⟩
  have hint : ∀ w ∈ interior [p₁], ¬ VertexComplete G w Y := by
    intro w hw
    simp [interior] at hw
  refine hne ?_
  rcases (by omega : F.ncard = 0 ∨ F.ncard = 1) with h0 | h1
  · -- the empty set has no attachment and no `X`-complete vertex, so `P' = p₁` serves
    have hFe : F = ∅ := (Set.ncard_eq_zero (Set.toFinite F)).mp h0
    subst hFe
    refine ⟨[p₁], isPathList_singleton G p₁, hinfix, ?_, hint, ?_⟩
    · intro w hw
      obtain ⟨-, f, hf, -⟩ := hw
      exact absurd hf (Set.notMem_empty f)
    · rintro ⟨f, hf, -⟩
      exact absurd hf (Set.notMem_empty f)
  · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    have hv : v ∈ ({v} : Set V) := rfl
    obtain ⟨hvXY, hvP⟩ := hF.1 v hv
    have hvY := hF.2.2 v hv
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ :=
      exists_covering_subpath_of_vertex G hG X Y P p₁ pₙ hopt hhead hlast v
        hvXY hvP hvY
    refine ⟨q, hq1, hq2, ?_, hq4, ?_⟩
    · intro w hw
      obtain ⟨hwP, f, hf, hadj⟩ := hw
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact hq3 w hwP hadj.symm
    · rintro ⟨f, hf, hfX⟩
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact hq5 hfX

end PaperLib.PerfectGraph
