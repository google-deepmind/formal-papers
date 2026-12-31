/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry

/-!
# A path from a left-star to a neighbour of `B ∪ C`

Let `F` be a connected set outside the strip that contains a left-star and has a neighbour in
`B ∪ C`. Take a minimal connected subset of `F` with these two properties, or with the same two
properties after exchanging `A` and `B`. It is the vertex set of a path. Its first vertex is the
only left-star, and its last vertex is the only one with a neighbour in `B ∪ C`. If the last vertex
is a right-star, then by minimality the path is a banister.

## Main definitions

* `LeftStarPath`: such a path with no right-star

## Main results

* `exists_banister_or_leftStarPath`: the set `F` contains a banister or such a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (the proof of 12.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {f : List V} {f₁ fk : V}

/-- The path `f` from `f₁` to `f_k` lies outside the strip. The vertex `f₁` is its only left-star,
`f_k` is its only vertex with a neighbour in `B ∪ C`, and it has no right-star. -/
structure LeftStarPath (G : SimpleGraph V) (A C B : Set V) (f : List V) (f₁ fk : V) : Prop where
  /-- The path goes from `f₁` to `f_k`. -/
  isPathFrom : IsPathFrom G f f₁ fk
  /-- The path avoids the strip. -/
  notMem : ∀ x ∈ f, x ∉ A ∪ B ∪ C
  /-- Only `f₁` is a left-star. -/
  isLeftStar_iff : ∀ x ∈ f, IsLeftStar G A C B x ↔ x = f₁
  /-- Only `f_k` has a neighbour in `B ∪ C`. -/
  adj_right_iff : ∀ x ∈ f, (∃ y ∈ B ∪ C, G.Adj x y) ↔ x = fk
  /-- No vertex of the path is a right-star. -/
  not_isRightStar : ∀ x ∈ f, ¬ IsRightStar G A C B x

/-- The set `D` contains a left-star and has a neighbour in `B ∪ C`. -/
private def StarAttached (G : SimpleGraph V) (A C B D : Set V) : Prop :=
  (∃ u ∈ D, IsLeftStar G A C B u) ∧ ∃ x ∈ D, ∃ y ∈ B ∪ C, G.Adj x y

/-- A minimal connected set with a left-star and a neighbour in `B ∪ C` contains a banister or is a
path as in `LeftStarPath`. -/
private theorem banister_or_leftStarPath_of_minimal (hB : B.Nonempty) {D : Set V}
    (hout : ∀ x ∈ D, x ∉ A ∪ B ∪ C)
    (hD : Minimal (fun D => ConnectedSet G D ∧ (StarAttached G A C B D ∨ StarAttached G B C A D)) D)
    (h : StarAttached G A C B D) : ∃ (f : List V) (f₁ fk : V), (∀ x ∈ f, x ∈ D) ∧
      (IsBanister G A C B f₁ f fk ∨ LeftStarPath G A C B f f₁ fk) := by
  obtain ⟨⟨u, hu, huA⟩, x, hx, hxB⟩ := h
  obtain ⟨p, hp, hpD⟩ := hD.prop.1.exists_isPathFrom hu hx
  obtain ⟨f, f₁, fk, hf, hfp, hL, hR⟩ := hp.exists_subpath_between (L := IsLeftStar G A C B)
    (R := fun x => ∃ y ∈ B ∪ C, G.Adj x y) huA hxB
  have hfD : ∀ z ∈ f, z ∈ D := fun z hz => hpD z (hfp z hz)
  obtain ⟨hf₁f, hfkf⟩ := hf.ends_mem
  have hf₁ := (hL f₁ hf₁f).2 rfl
  refine ⟨f, f₁, fk, hfD, ?_⟩
  by_cases hstar : ∃ x ∈ f, IsRightStar G A C B x
  swap
  · exact Or.inr ⟨hf, fun z hz => hout z (hfD z hz), hL, hR, by simpa using hstar⟩
  -- A right-star of the path is its last vertex.
  obtain ⟨z, hz, hzB⟩ := hstar
  obtain ⟨b, hb⟩ := hB
  obtain rfl := (hR z hz).1 ⟨b, Or.inl hb, hzB.complete b hb⟩
  have hne : f₁ ≠ z := fun he => hf₁.anticomplete b (Or.inl hb) (he ▸ hzB.complete b hb)
  refine Or.inl (hf.isBanister hne (fun z hz => hout z (hfD z hz)) hf₁.complete hzB.complete
    (fun x hx y hy hxy => by_contra fun hxf => ?_) fun x hx y hy hxy => (hR x hx).1 ⟨y, hy, hxy⟩)
  -- Otherwise the path without `f₁` would be a smaller set.
  exact (hD.le_of_le ⟨hf.connectedSet_sdiff_first, Or.inr ⟨⟨z, ⟨hz, hne.symm⟩,
    isRightStar_swap.mp hzB⟩, x, ⟨hx, hxf⟩, y, hy, hxy⟩⟩ (fun w hw => hfD w hw.1)
    (hfD f₁ hf₁f)).2 rfl

/-- Let `F` be a connected set outside a strip with `A` and `B` nonempty. If `F` contains a
left-star and has a neighbour in `B ∪ C`, then it contains a banister or a path as in
`LeftStarPath`, possibly after exchanging `A` and `B`. -/
theorem exists_banister_or_leftStarPath [Finite V] (hA : A.Nonempty) (hB : B.Nonempty) {F : Set V}
    (hF : ∀ x ∈ F, x ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hstar : ∃ u ∈ F, IsLeftStar G A C B u) (hadj : ∃ x ∈ F, ∃ y ∈ B ∪ C, G.Adj x y) :
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v) ∨
      ∃ (f : List V) (f₁ fk : V), (∀ x ∈ f, x ∈ F) ∧
        (LeftStarPath G A C B f f₁ fk ∨ LeftStarPath G B C A f f₁ fk) := by
  obtain ⟨D, hDF, hD⟩ := exists_minimal_le_of_wellFoundedLT
    (fun D => ConnectedSet G D ∧ (StarAttached G A C B D ∨ StarAttached G B C A D)) F
    ⟨hFconn, Or.inl ⟨hstar, hadj⟩⟩
  have hout : ∀ x ∈ D, x ∉ A ∪ B ∪ C := fun x hx => hF x (hDF hx)
  rcases hD.prop.2 with h | h
  · obtain ⟨f, f₁, fk, hfD, hf | hf⟩ := banister_or_leftStarPath_of_minimal hB hout hD h
    exacts [Or.inl ⟨f₁, fk, f, fun w hw => hDF (hfD w hw), hf⟩,
      Or.inr ⟨f, f₁, fk, fun w hw => hDF (hfD w hw), Or.inl hf⟩]
  · obtain ⟨f, f₁, fk, hfD, hf | hf⟩ := banister_or_leftStarPath_of_minimal hA
      (by simpa only [Set.union_comm B A] using hout) (by simpa only [or_comm] using hD) h
    exacts [Or.inl ⟨fk, f₁, f.reverse, fun w hw => hDF (hfD w (List.mem_reverse.mp hw)),
      hf.swap⟩, Or.inr ⟨f, f₁, fk, fun w hw => hDF (hfD w hw), Or.inr hf⟩]

/-! ### Examples -/

/-- Let `A = {0}`, `B = {1, 4}` and `C = ∅` in the path `0-2-3-1` with one more vertex `4`. The path
`2-3` starts at a left-star, and `3` sees `1` and not `4`. -/
example : LeftStarPath (SimpleGraph.fromRel fun x y : Fin 5 => (x, y) ∈ [(0, 2), (2, 3), (3, 1)])
    {0} ∅ {1, 4} [2, 3] 2 3 := by
  refine ⟨isPathFrom_pair (by decide), by decide, fun x hx => ⟨fun h => ?_, ?_⟩, by decide,
    fun x hx h => ?_⟩
  · exact (List.mem_pair.mp hx).resolve_right fun he => absurd (he ▸ h.complete 0 rfl) (by decide)
  · rintro rfl
    exact ⟨by decide, by unfold VertexComplete; decide, by unfold VertexAnticomplete; decide⟩
  · rcases List.mem_pair.mp hx with rfl | rfl <;>
      exact absurd (h.complete 4 (by simp)) (by decide)

end PaperLib.PerfectGraph
