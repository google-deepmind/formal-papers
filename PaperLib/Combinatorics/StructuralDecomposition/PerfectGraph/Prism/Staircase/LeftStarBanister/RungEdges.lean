/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.TypeStar

/-!
# Edges between a path and a rung

If `f₁a₂` is an edge, no other vertex of the path sees `a₂`, the rest of the rung lies in `B ∪ C`,
only `f_k` can have a neighbour in `B ∪ C`, and `f_k` has no neighbour on the rung, then `f₁a₂` is
the only edge between the path and the rung.

## Main results

* `adj_rung_iff_of_unique_attachments`: the only edge is `f₁a₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `f₁` be adjacent to `a₂`, and let no other vertex of `f` be adjacent to `a₂`. Suppose every
vertex of `R₂` other than `a₂` lies in `B ∪ C`, only `f_k` can have a neighbour in `B ∪ C`, and
`f_k` has no neighbour in `R₂`. Then a vertex `u` of `f` and a vertex `v` of `R₂` are adjacent if
and only if `u = f₁` and `v = a₂`. -/
theorem adj_rung_iff_of_unique_attachments {V : Type*}
    (G : SimpleGraph V) (B C : Set V) (f R₂ : List V) (f₁ fk a₂ : V)
    (hf₁a₂ : G.Adj f₁ a₂)
    (hNoTailA₂ : ∀ u ∈ f, u ≠ f₁ → ¬ G.Adj u a₂)
    (hR₂BC : ∀ v ∈ R₂, v ≠ a₂ → v ∈ B ∪ C)
    (hattuniq : ∀ u ∈ f, (∃ y ∈ B ∪ C, G.Adj u y) → u = fk)
    (hfkNoR₂ : ∀ v ∈ R₂, ¬ G.Adj fk v) :
    ∀ u ∈ f, ∀ v ∈ R₂, (G.Adj u v ↔ (u = f₁ ∧ v = a₂)) := by
  intro u hu v hv
  constructor
  · intro huv
    by_cases hva₂ : v = a₂
    · subst v
      refine ⟨?_, rfl⟩
      by_contra huf₁
      exact hNoTailA₂ u hu huf₁ huv
    · have hvBC := hR₂BC v hv hva₂
      have hufk := hattuniq u hu ⟨v, hvBC, huv⟩
      subst u
      exact (hfkNoR₂ v hv huv).elim
  · rintro ⟨rfl, rfl⟩
    exact hf₁a₂

end PaperLib.PerfectGraph
