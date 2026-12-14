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
import Mathlib.Tactic.TypeStar

/-!
# Complete edges lie before the last complete vertex

An `X`-complete edge has both ends `X`-complete. So if `pₘ` is the last `X`-complete vertex of `P`,
every `X`-complete edge of `P` is an edge of the initial segment `p₁-⋯-pₘ`.

## Main results

* `completeEdges_eq_take_of_last_complete`: the complete edges lie in the prefix

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Membership of `p[i]` in the prefix `p.take (m + 1)` when `i ≤ m`. -/
theorem getElem_mem_take (p : List V) {i m : ℕ} (hi : i < p.length) (him : i ≤ m) :
    (p[i]'hi) ∈ p.take (m + 1) := by
  have hlt : i < (p.take (m + 1)).length := by
    rw [List.length_take]; omega
  have heq : (p.take (m + 1))[i]'hlt = p[i]'hi := by
    simp only [List.getElem_take]
  exact heq ▸ List.getElem_mem hlt

/-- If every `X`-complete vertex of `p` has index at most `m`, then the `X`-complete edges of `p`
are the same as those of `p.take (m + 1)`. -/
theorem completeEdges_eq_take_of_last_complete (G : SimpleGraph V) (X : Set V) (p : List V)
    (m : ℕ)
    (hmax : ∀ (k : ℕ) (hk : k < p.length), VertexComplete G (p[k]'hk) X → k ≤ m) :
    {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}
      = {e : Sym2 V | ∃ u ∈ p.take (m + 1), ∃ v ∈ p.take (m + 1),
          e = s(u, v) ∧ EdgeComplete G X u v} := by
  ext e
  constructor
  · rintro ⟨u, hu, v, hv, rfl, hE⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨_, getElem_mem_take p hi (hmax i hi hE.2.1),
      _, getElem_mem_take p hj (hmax j hj hE.2.2), rfl, hE⟩
  · rintro ⟨u, hu, v, hv, rfl, hE⟩
    exact ⟨u, List.take_subset _ _ hu, v, List.take_subset _ _ hv, rfl, hE⟩

end PaperLib.PerfectGraph
