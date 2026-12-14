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
# The last complete vertex

If the first vertex of a nonempty list is `X`-complete, then the list has an `X`-complete vertex of
largest index.

## Main results

* `exists_max_complete_index`: the largest index

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If the first vertex of a nonempty list `p` is `X`-complete, then there is an index `m` such that
`p[m]` is `X`-complete and every `X`-complete vertex of `p` has index at most `m`. -/
theorem exists_max_complete_index (G : SimpleGraph V) (X : Set V) (p : List V)
    (hpos : 0 < p.length) (h0 : VertexComplete G (p[0]'hpos) X) :
    ∃ m : ℕ, ∃ hm : m < p.length,
      VertexComplete G (p[m]'hm) X ∧
      ∀ (k : ℕ) (hk : k < p.length), VertexComplete G (p[k]'hk) X → k ≤ m := by
  classical
  set P : ℕ → Prop := fun k => ∃ h : k < p.length, VertexComplete G (p[k]'h) X with hPdef
  set s : Finset ℕ := (Finset.range p.length).filter P with hsdef
  have hmem_iff : ∀ k : ℕ, k ∈ s ↔ (k < p.length ∧ P k) := by
    intro k
    rw [hsdef, Finset.mem_filter, Finset.mem_range]
  have h0s : (0 : ℕ) ∈ s := (hmem_iff 0).mpr ⟨hpos, ⟨hpos, h0⟩⟩
  have hne : s.Nonempty := ⟨0, h0s⟩
  have hmax := s.max'_mem hne
  obtain ⟨hlt, hlt', hc⟩ := (hmem_iff _).mp hmax
  refine ⟨s.max' hne, hlt, hc, ?_⟩
  intro k hk hck
  exact Finset.le_max' s k ((hmem_iff k).mpr ⟨hk, ⟨hk, hck⟩⟩)

end PaperLib.PerfectGraph
