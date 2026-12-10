/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchExternalEdge
import Mathlib.Tactic.TypeStar

/-!
# Closing a path of the appearance into a hole

The two-clique case ends by taking a path of the appearance whose ends are neighbours of `p₁` and
`p₂`, and closing it into a hole through `P`. This file gives the general gluing lemma, the data of
such a path, and the step from two such paths of opposite parity to two holes of different parity.

## Main definitions

* `PathCompletion`: a path of the appearance that closes into a hole through `P`

## Main results

* `hole_of_two_paths`: two paths joined only at their ends form a hole
* `isHoleList_of_pathCompletion`: a completion gives a hole
* `holes_of_pathCompletions`: two completions of opposite parity give holes of different parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ : Fin n}

/-! ## Gluing -/

/-- Two vertex-disjoint paths whose only edges between them join first end to first end and
last end to last end close into a hole. -/
theorem hole_of_two_paths {S Q : List V} {a₁ a₂ q₁ q₂ : V}
    (hS : IsPathFrom G S a₁ a₂) (hQ : IsPathFrom G Q q₁ q₂)
    (hdisj : ∀ x ∈ S, x ∉ Q)
    (hcross : ∀ x ∈ S, ∀ y ∈ Q, (G.Adj x y ↔ (x = a₂ ∧ y = q₂) ∨ (x = a₁ ∧ y = q₁)))
    (hlen : 4 ≤ S.length + Q.length) :
    IsHoleList G (S ++ Q.reverse) := by
  refine glue_hole hS (isPathFrom_reverse hQ) ?_ ?_ ?_
  · intro x hx hmem
    exact hdisj x hx (List.mem_reverse.mp hmem)
  · intro x hx y hy
    exact hcross x hx y (List.mem_reverse.mp hy)
  · simpa using hlen

/-! ## Two geometric facts -/

/-- A star of `H` is a clique of `G`: two distinct edges of `H` at a common vertex are adjacent
vertices of the line graph. -/
theorem star_adj (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d)) (d : Fin n)
    {x y : V} (hx : x ∈ N d) (hy : y ∈ N d) (hxy : x ≠ y) : G.Adj x y := by
  rw [hstar d] at hx hy
  obtain ⟨e, he, hed, rfl⟩ := hx
  obtain ⟨f, hf, hfd, rfl⟩ := hy
  have hef : (⟨e, he⟩ : H.edgeSet) ≠ ⟨f, hf⟩ := by
    intro hcon
    exact hxy (congrArg (fun z : H.edgeSet => (φ z : V)) hcon)
  exact φ.map_rel_iff.mpr (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, d, hed.2, hfd.2⟩)

/-- A vertex of the appearance off the rung of a branch from `c₁` to `c₂` that is adjacent to a
vertex of the rung shares with it the clique at `c₁` or the clique at `c₂`. -/
theorem mem_end_star_of_adj_rung [Finite V] (hstar : ∀ d : Fin n, N d = edgeImage φ
    (incidentEdges H d))
    {q : List (Fin n)} (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
    {x y : V} (hxK : x ∈ K) (hxR : x ∉ edgeImage φ (trackEdges q))
    (hy : y ∈ edgeImage φ (trackEdges q)) (hadj : G.Adj x y) :
    (x ∈ N c₁ ∧ y ∈ N c₁) ∨ (x ∈ N c₂ ∧ y ∈ N c₂) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨e, he, rfl⟩ := exists_edge (φ := φ) hxK
  obtain ⟨f, hf, hfq, rfl⟩ := hy
  have heq : e ∉ trackEdges q := fun hc => hxR ⟨e, he, hc, rfl⟩
  have hL : H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := φ.map_rel_iff.mp hadj
  obtain ⟨-, w, hwe, hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hL
  have hw := external_edge_meets_branch_only_at_ends hq hfrom hfq he heq
    hwe hwf
  rcases hw with rfl | rfl
  · exact Or.inl ⟨by rw [hstar w]; exact ⟨e, he, ⟨he, hwe⟩, rfl⟩,
      by rw [hstar w]; exact ⟨f, hf, ⟨hf, hwf⟩, rfl⟩⟩
  · exact Or.inr ⟨by rw [hstar w]; exact ⟨e, he, ⟨he, hwe⟩, rfl⟩,
      by rw [hstar w]; exact ⟨f, hf, ⟨hf, hwf⟩, rfl⟩⟩

/-! ## Completion via `F` -/

/-- A path `S` of the appearance from `a₁` to `a₂`, where `p₁` is adjacent to `a₁` and to no other
vertex of `S`, `p₂` is adjacent to `a₂` and to no other vertex of `S`, and `S` avoids the set `E`.
-/
structure PathCompletion (G : SimpleGraph V) (K E : Set V) (p₁ p₂ : V) (S : List V) (a₁ a₂ : V) :
    Prop where
  path : IsPathFrom G S a₁ a₂
  subK : ∀ x ∈ S, x ∈ K
  adj₁ : G.Adj p₁ a₁
  adj₂ : G.Adj p₂ a₂
  only₁ : ∀ x ∈ S, G.Adj p₁ x → x = a₁
  only₂ : ∀ x ∈ S, G.Adj p₂ x → x = a₂
  avoid : ∀ x ∈ S, x ∉ E
  ends_ne : a₁ ≠ a₂

variable (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

omit h in
/-- A completion has at least two vertices, since its two ends are different. -/
private theorem two_le_completion {E : Set V} {S : List V} {a₁ a₂ : V}
    (hc : PathCompletion G K E p₁ p₂ S a₁ a₂) : 2 ≤ S.length := by
  have h0 : 0 < S.length := path_length_pos hc.path.1
  by_contra hcon
  have h1 : S.length = 1 := by omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
  subst hx
  have e₁ : x = a₁ := by simpa using hc.path.2.1
  have e₂ : x = a₂ := by simpa using hc.path.2.2
  exact hc.ends_ne (e₁ ▸ e₂ ▸ rfl)

/-- A completion `S` closes into the hole `S ++ P.reverse`. -/
theorem isHoleList_of_pathCompletion {S : List V} {a₁ a₂ : V}
    (hc : PathCompletion G K (N c₁ ∩ N c₂) p₁ p₂ S a₁ a₂) :
    IsHoleList G (S ++ P.reverse) := by
  have hFK : F ⊆ Kᶜ := h.ready.subset_compl
  refine hole_of_two_paths hc.path (StarStarContext.isPathFrom_ends h) ?_ ?_ ?_
  · intro x hx hxP
    have hxF : x ∈ F := by rw [← StarStarContext.vertexSet_eq h]; exact hxP
    exact hFK hxF (hc.subK x hx)
  · intro x hx y hy
    constructor
    · intro hadj
      by_cases hy₁ : y = p₁
      · exact Or.inr ⟨hc.only₁ x hx (hy₁ ▸ hadj.symm), hy₁⟩
      by_cases hy₂ : y = p₂
      · exact Or.inl ⟨hc.only₂ x hx (hy₂ ▸ hadj.symm), hy₂⟩
      · exact absurd (StarStarContext.mid_adj_mem h hy hy₁ hy₂ (hc.subK x hx) hadj.symm)
          (hc.avoid x hx)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hc.adj₂.symm
      · exact hc.adj₁.symm
  · have := two_le_completion hc
    have := StarStarContext.two_le_length h
    omega

/-- Two completions whose numbers of vertices have different parity give two holes of different
parity. -/
theorem holes_of_pathCompletions {S₁ S₂ : List V} {a₁ a₂ b₁ b₂ : V}
    (hc₁ : PathCompletion G K (N c₁ ∩ N c₂) p₁ p₂ S₁ a₁ a₂)
    (hc₂ : PathCompletion G K (N c₁ ∩ N c₂) p₁ p₂ S₂ b₁ b₂)
    (hpar : S₁.length % 2 ≠ S₂.length % 2) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  refine ⟨S₁ ++ P.reverse, S₂ ++ P.reverse, isHoleList_of_pathCompletion h hc₁,
      isHoleList_of_pathCompletion h hc₂,
    ?_⟩
  simp only [List.length_append, List.length_reverse]
  omega

end PaperLib.PerfectGraph
