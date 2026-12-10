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
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A maximal set with the same properties

Let `X` and `Y` be disjoint with `X` anticonnected and complete to `Y`. Let `p` be a path avoiding
`X ∪ Y` whose only `X`-complete vertex is `p₁`, and let `z ∉ X` be complete to `X ∪ Y`. This file
finds a set `S` with the same properties as `X` that is maximal among such sets. Working with a
maximal set lets the later argument enlarge `X` when it finds a suitable vertex.

## Main results

* `exists_maximal_admissible_set`: a maximal set exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `X` and `Y` be disjoint, with `X` anticonnected and complete to `Y`. Let `p` avoid `X ∪ Y`
with `p₁` its only `X`-complete vertex, and let `z ∉ X` be complete to `X ∪ Y`. Then some set `S`
has the same properties: it is anticonnected, disjoint from `Y` and complete to it, `p` avoids `S ∪
Y`, `p₁` is the only `S`-complete vertex of `p`, `z ∉ S`, and `z` is complete to `S ∪ Y`. Moreover,
every set containing `S` with all these properties equals `S`. -/
theorem exists_maximal_admissible_set
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (X Y : Set V) (p : List V) (p₁ z : V)
    (hX : AnticonnectedSet G X)
    (hXY : Disjoint X Y) (hcomp : G.IsCompleteBetween X Y)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hzX : z ∉ X) (hzcomp : VertexComplete G z (X ∪ Y)) :
    ∃ S : Set V,
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ G.IsCompleteBetween S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y) ∧
      ∀ T : Set V, S ⊆ T →
        AnticonnectedSet G T →
        Disjoint T Y → G.IsCompleteBetween T Y →
        (∀ w ∈ p, w ∉ T ∪ Y) →
        (∀ w ∈ p, (VertexComplete G w T ↔ w = p₁)) →
        z ∉ T → VertexComplete G z (T ∪ Y) →
        T = S := by
  have := Fintype.ofFinite V
  classical
  let admissible : Set (Set V) :=
    {S |
      AnticonnectedSet G S ∧
      Disjoint S Y ∧ G.IsCompleteBetween S Y ∧
      (∀ w ∈ p, w ∉ S ∪ Y) ∧
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      z ∉ S ∧ VertexComplete G z (S ∪ Y)}
  have hXmem : X ∈ admissible := by
    exact ⟨hX, hXY, hcomp, hpXY, hXuniq, hzX, hzcomp⟩
  obtain ⟨S, hXS, hmax⟩ :=
    Set.Finite.exists_le_maximal (Set.toFinite admissible) hXmem
  rcases hmax.1 with ⟨hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp⟩
  refine ⟨S, hSanti, hSY, hScomp, hpS, hSuniq, hzS, hzScomp, ?_⟩
  intro T hST hTanti hTY hTcomp hpT hTuniq hzT hzTcomp
  have hTmem : T ∈ admissible :=
    ⟨hTanti, hTY, hTcomp, hpT, hTuniq, hzT, hzTcomp⟩
  exact Set.Subset.antisymm (hmax.2 hTmem hST) hST

end PaperLib.PerfectGraph
