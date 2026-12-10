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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import Mathlib.Tactic.TypeStar

/-!
# Maximality forces a nonadjacency

Let `X, Y, p, p₁, z` be as in the setting of a maximal set: `X` is anticonnected and complete to
`Y`, `p₁` is the only `X`-complete vertex of `p`, and `z ∉ X` is complete to `X ∪ Y`. Suppose `X` is
maximal among the sets containing it with these properties, and `z` has no neighbour in `p`. This
file shows that a neighbour `q` of `z` outside `X` that is `Y`-complete but not `X`-complete is not
adjacent to `p₁`. Otherwise adding `q` to `X` would give a larger set with the same properties.

## Main results

* `not_adj_of_maximal_admissible`: the nonadjacency

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `X` be anticonnected, disjoint from `Y` and complete to it, let `p` avoid `X ∪ Y` with `p₁ ∈
p` its only `X`-complete vertex, and let `z ∉ X` be complete to `X ∪ Y`. Suppose every set
containing `X` with these properties equals `X`, and `z` has no neighbour in `p`. If `q` is adjacent
to `z`, lies outside `X`, is not `X`-complete, and is `Y`-complete, then `q` is not adjacent to
`p₁`. -/
theorem not_adj_of_maximal_admissible
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (X Y : Set V) (p : List V) (p₁ z q : V)
    (hX : AnticonnectedSet G X)
    (hXY : Disjoint X Y) (hcomp : G.IsCompleteBetween X Y)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hp₁ : p₁ ∈ p)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hzX : z ∉ X) (hzcomp : VertexComplete G z (X ∪ Y))
    (hmax : ∀ S : Set V, X ⊆ S →
      AnticonnectedSet G S →
      Disjoint S Y → G.IsCompleteBetween S Y →
      (∀ w ∈ p, w ∉ S ∪ Y) →
      (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) →
      z ∉ S → VertexComplete G z (S ∪ Y) →
      S = X)
    (hzp : ∀ w ∈ p, ¬ G.Adj z w)
    (hzq : G.Adj z q)
    (hqX : q ∉ X) (hqnotcomp : ¬ VertexComplete G q X)
    (hqY : VertexComplete G q Y) :
    ¬ G.Adj q p₁ := by
  classical
  have := Fintype.ofFinite V
  intro hqp₁
  have hqnotp : q ∉ p := by
    intro hqp
    exact hzp q hqp hzq
  have hqnotY : q ∉ Y := by
    intro hqYmem
    exact G.irrefl (hqY q hqYmem)
  have hSanti : AnticonnectedSet G (X ∪ {q}) := by
    have hex : ∃ x ∈ X, ¬ G.Adj q x := by
      by_contra hnone
      apply hqnotcomp
      intro x hx
      by_contra hqx
      exact hnone ⟨x, hx, hqx⟩
    obtain ⟨x, hx, hqx⟩ := hex
    exact connectedSet_union_singleton
      (G := Gᶜ) hX ⟨x, hx, ⟨by rintro rfl; exact hqX hx, hqx⟩⟩
  have hSY : Disjoint (X ∪ {q}) Y := by
    rw [Set.disjoint_left]
    intro v hvS hvY
    rcases hvS with hvX | hvq
    · exact Set.disjoint_left.mp hXY hvX hvY
    · exact hqnotY (Set.mem_singleton_iff.mp hvq ▸ hvY)
  have hScomp : G.IsCompleteBetween (X ∪ {q}) Y := by
    intro v hvS y hy
    rcases hvS with hvX | hvq
    · exact hcomp hvX hy
    · exact Set.mem_singleton_iff.mp hvq ▸ hqY y hy
  have hpSY : ∀ w ∈ p, w ∉ (X ∪ {q}) ∪ Y := by
    intro w hw hmem
    rcases hmem with hwS | hwY
    · rcases hwS with hwX | hwq
      · exact hpXY w hw (Or.inl hwX)
      · exact hqnotp (Set.mem_singleton_iff.mp hwq ▸ hw)
    · exact hpXY w hw (Or.inr hwY)
  have hSuniq : ∀ w ∈ p, (VertexComplete G w (X ∪ {q}) ↔ w = p₁) := by
    intro w hw
    constructor
    · intro hwS
      exact (hXuniq w hw).mp (fun x hx => hwS x (Or.inl hx))
    · rintro rfl
      intro v hvS
      rcases hvS with hvX | hvq
      · exact (hXuniq w hw).mpr rfl v hvX
      · exact Set.mem_singleton_iff.mp hvq ▸ hqp₁.symm
  have hzS : z ∉ X ∪ {q} := by
    intro hzmem
    rcases hzmem with hzmem | hzqeq
    · exact hzX hzmem
    · exact G.irrefl (Set.mem_singleton_iff.mp hzqeq ▸ hzq)
  have hzScomp : VertexComplete G z ((X ∪ {q}) ∪ Y) := by
    intro v hv
    rcases hv with hvS | hvY
    · rcases hvS with hvX | hvq
      · exact hzcomp v (Or.inl hvX)
      · exact Set.mem_singleton_iff.mp hvq ▸ hzq
    · exact hzcomp v (Or.inr hvY)
  have heq : X ∪ {q} = X :=
    hmax (X ∪ {q}) Set.subset_union_left hSanti hSY hScomp hpSY hSuniq hzS hzScomp
  have hqmem : q ∈ X ∪ {q} := Or.inr rfl
  rw [heq] at hqmem
  exact hqX hqmem

end PaperLib.PerfectGraph
